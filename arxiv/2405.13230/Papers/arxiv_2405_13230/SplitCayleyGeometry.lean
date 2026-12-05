module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v3, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.SplitCayleyHexagon
public import PaperLib.Combinatorics.Configuration.GeneralizedHexagon

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generalized Hexagon Geometry and $G_2(2)$ Stabilizer of $\mathcal{H}(2)$

Example `\label{ex:DezasplitCayleyhexagon}` (`lines 483–490`) of Crnković, De Boeck, Pavese,
and Švob, *$q$-Analogs of divisible design graphs and Deza graphs*
(`main.tex`), formalized under standard Lean axioms
(`{propext, Classical.choice, Quot.sound}`).

We prove that the split Cayley hexagon model `splitCayleyGraph` forms a generalized hexagon of
order `(2, 2)` (`isMetricGeneralizedHexagonOfOrder_splitCayleyGraph`), characterize Levi distance
`2` (`edist_leviGraph_splitCayleyGraph_eq_two_iff`) and the distance `< 4` hyperplane property
(`edist_leviGraph_splitCayleyGraph_lt_four_mem_hyperplane`), and compute the exact orders of its
stabilizers in $\mathrm{GL}(6, 2)$ and $\mathrm{PGL}(6, 2)$
(`natCard_stabilizerGL_splitCayleyGraph`, `natCard_stabilizerPGL_splitCayleyGraph`, both `12096`,
corresponding to $G_2(2)$).

## Main declarations

- `Papers.arxiv_2405_13230.edist_leviGraph_splitCayleyGraph_eq_two_iff`,
  `Papers.arxiv_2405_13230.edist_leviGraph_splitCayleyGraph_lt_four_mem_hyperplane`,
  `Papers.arxiv_2405_13230.isMetricGeneralizedHexagonOfOrder_splitCayleyGraph`: Levi-graph metric
  characterizations and generalized hexagon of order `(2, 2)`.
- `Papers.arxiv_2405_13230.natCard_stabilizerGL_splitCayleyGraph`,
  `Papers.arxiv_2405_13230.natCard_stabilizerPGL_splitCayleyGraph`: exact stabilizer orders
  `|G₂(2)| = 12096` in $\mathrm{GL}(6, 2)$ and $\mathrm{PGL}(6, 2)$.

## Source correspondence

- `main.tex`:
  - Example `\label{ex:DezasplitCayleyhexagon}` (`lines 483–490`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph
open scoped Matrix Papers.arxiv_2405_13230

section GeneralizedHexagonGeometry

private lemma exists_symp_ne_zero (X : Vertex (ZMod 2) (Fin 6 → ZMod 2)) :
    ∃ Y : Vertex (ZMod 2) (Fin 6 → ZMod 2), splitCayleySymplecticForm X Y ≠ 0 := by
  obtain ⟨e, he0, hes, -, -⟩ := exists_g2_vertex_equiv X
  have hf0 : (![0, 0, 0, 1, 0, 0] : Fin 6 → ZMod 2) ≠ 0 := by decide
  have hef0 : e ![0, 0, 0, 1, 0, 0] ≠ 0 := fun h ↦ hf0 (e.injective (by simp at h))
  refine ⟨lineVertex (ZMod 2) hef0, ?_⟩
  rw [splitCayleySymplecticForm_def, nonzeroVec6_mapVertex_e0 he0,
    nonzeroVec6EquivVertex_symm_lineVertex hef0, hes, splitCayleySympVec_expand, e0Vec6_def]
  simp

private lemma leviGraph_step2 {A : Vertex (ZMod 2) (Fin 6 → ZMod 2)}
    {u v : Vertex (ZMod 2) (Fin 6 → ZMod 2) ⊕
      {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph}}
    (a0 : (Configuration.leviGraph (Vertex (ZMod 2) (Fin 6 → ZMod 2))
      {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph}).Adj (Sum.inl A) u)
    (a1 : (Configuration.leviGraph (Vertex (ZMod 2) (Fin 6 → ZMod 2))
      {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph}).Adj u v) :
    ∃ (l : {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph})
      (B : Vertex (ZMod 2) (Fin 6 → ZMod 2)),
      u = Sum.inr l ∧ v = Sum.inl B ∧ A.1 ≤ l.1 ∧ B.1 ≤ l.1 := by
  rcases u with _ | l
  · exact absurd a0 Configuration.not_leviGraph_adj_inl_inl
  · rcases v with B | _
    · exact ⟨l, B, rfl, rfl,
        mem_splitCayleyEdge_iff.mp (Configuration.leviGraph_adj_inl_inr.mp a0),
        mem_splitCayleyEdge_iff.mp (Configuration.leviGraph_adj_inr_inl.mp a1)⟩
    · exact absurd a1 Configuration.not_leviGraph_adj_inr_inr

private lemma leviGraph_edist_two_of_adj {X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)}
    (hadj : Adj splitCayleyGraph X Y) :
    (Configuration.leviGraph (Vertex (ZMod 2) (Fin 6 → ZMod 2))
      {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph}).edist
      (Sum.inl X) (Sum.inl Y) = 2 := by
  let l : {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph} :=
    ⟨X.1 ⊔ Y.1, hadj.sup_mem⟩
  let w : (Configuration.leviGraph (Vertex (ZMod 2) (Fin 6 → ZMod 2))
      {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph}).Walk
      (Sum.inl X) (Sum.inl Y) :=
    .cons (Configuration.leviGraph_adj_inl_inr.mpr
        (mem_splitCayleyEdge_iff.mpr (le_sup_left : X.1 ≤ l.1)))
      (.cons ((Configuration.leviGraph_adj_inr_inl (l := l)).mpr
        (mem_splitCayleyEdge_iff.mpr (le_sup_right : Y.1 ≤ l.1))) .nil)
  refine le_antisymm (w.edist_le.trans (by simp [w])) (le_iInf fun p ↦ ?_)
  obtain ⟨m, hm⟩ := Configuration.even_length_walk_leviGraph_inl_inl p
  have hne0 : p.length ≠ 0 := fun h0 ↦
    hadj.ne (Sum.inl.inj (SimpleGraph.Walk.eq_of_length_eq_zero h0))
  have hp2 : 2 ≤ p.length := by omega
  exact Nat.cast_le.mpr hp2

/-- Distance `2` in the Levi graph of `splitCayleyGraph` characterizes adjacency. -/
theorem edist_leviGraph_splitCayleyGraph_eq_two_iff
    {X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)} :
    (Configuration.leviGraph (Vertex (ZMod 2) (Fin 6 → ZMod 2))
      {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph}).edist
      (Sum.inl X) (Sum.inl Y) = 2 ↔ Adj splitCayleyGraph X Y := by
  refine ⟨fun hed ↦ ?_, leviGraph_edist_two_of_adj⟩
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hed
  rcases p with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ <;> simp at hp
  obtain ⟨l, Y', rfl, hY, ha', hb'⟩ := leviGraph_step2 ha hb
  have hY' : Y' = Y := (Sum.inl.inj hY).symm; subst Y'
  have hne : X ≠ Y := fun h ↦ by subst h; simp at hed
  exact adj_iff.mpr ⟨hne, (Submodule.eq_of_le_of_finrank_eq (sup_le ha' hb')
    ((finrank_sup_vertex hne).trans
      (isSubspaceGraph_splitCayleyGraph.finrank_eq l.2).symm)) ▸ l.2⟩

private lemma leviGraph_edist_le_four_of_symp_eq_zero
    {X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)} (hsymp : splitCayleySymplecticForm X Y = 0) :
    (Configuration.leviGraph (Vertex (ZMod 2) (Fin 6 → ZMod 2))
      {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph}).edist
      (Sum.inl X) (Sum.inl Y) ≤ 4 := by
  by_cases hXY : X = Y
  · subst hXY; simp
  · obtain ⟨Z, hZX, hZY⟩ := Set.nonempty_of_ncard_ne_zero (by
      rw [commonNeighbors_splitCayleyGraph_of_symplectic_eq_zero hXY hsymp]; decide)
    let l₁ : {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph} :=
      ⟨X.1 ⊔ Z.1, (simpleGraph_adj.mp hZX).sup_mem⟩
    let l₂ : {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph} :=
      ⟨Z.1 ⊔ Y.1, (simpleGraph_adj.mp hZY).symm.sup_mem⟩
    let w : (Configuration.leviGraph (Vertex (ZMod 2) (Fin 6 → ZMod 2))
        {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph}).Walk
        (Sum.inl X) (Sum.inl Y) :=
      .cons (Configuration.leviGraph_adj_inl_inr.mpr
          (mem_splitCayleyEdge_iff.mpr (le_sup_left : X.1 ≤ l₁.1)))
        (.cons ((Configuration.leviGraph_adj_inr_inl (l := l₁)).mpr
            (mem_splitCayleyEdge_iff.mpr (le_sup_right : Z.1 ≤ l₁.1)))
          (.cons (Configuration.leviGraph_adj_inl_inr.mpr
              (mem_splitCayleyEdge_iff.mpr (le_sup_left : Z.1 ≤ l₂.1)))
            (.cons ((Configuration.leviGraph_adj_inr_inl (l := l₂)).mpr
              (mem_splitCayleyEdge_iff.mpr (le_sup_right : Y.1 ≤ l₂.1))) .nil)))
    exact w.edist_le.trans (by simp [w])

private lemma exists_symp_perp_in_subspace (X : Vertex (ZMod 2) (Fin 6 → ZMod 2))
    {U : Submodule (ZMod 2) (Fin 6 → ZMod 2)} (hU : 2 ≤ Module.finrank (ZMod 2) U) :
    ∃ Q : Vertex (ZMod 2) (Fin 6 → ZMod 2), Q.1 ≤ U ∧ splitCayleySymplecticForm X Q = 0 := by
  let H_X := sympPerpSubspace (nonzeroVec6EquivVertex.symm X).1
  have hmeet : 1 ≤ Module.finrank (ZMod 2) ↥(U ⊓ H_X) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U H_X
    have hsup_le : Module.finrank (ZMod 2) ↥(U ⊔ H_X) ≤ 6 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U ⊔ H_X)
    have hHX : 5 ≤ Module.finrank (ZMod 2) H_X :=
      finrank_sympPerpSubspace_ge (nonzeroVec6EquivVertex.symm X).1
    omega
  have hbot : U ⊓ H_X ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hmeet; omega
  obtain ⟨q, hq_mem, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  refine ⟨lineVertex (ZMod 2) hq0, (lineVertex_le_iff_mem hq0).mpr hq_mem.1, ?_⟩
  rw [splitCayleySymplecticForm_def, nonzeroVec6EquivVertex_symm_lineVertex hq0]
  exact (mem_sympPerpSubspace_iff _ _).mp hq_mem.2

/-- Points at Levi distance `< 4` from `X` in `splitCayleyGraph` lie in the hyperplane
`{Y | splitCayleySymplecticForm X Y = 0}`. -/
theorem edist_leviGraph_splitCayleyGraph_lt_four_mem_hyperplane
    {X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)}
    (hlt : (Configuration.leviGraph (Vertex (ZMod 2) (Fin 6 → ZMod 2))
      {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph}).edist
      (Sum.inl X) (Sum.inl Y) < 4) :
    splitCayleySymplecticForm X Y = 0 := by
  by_cases hXY : X = Y
  · subst hXY; exact splitCayleySymplecticForm_self X
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top (lt_of_lt_of_le hlt le_top).ne
    have hlt_len : p.length < 4 := by
      have : (p.length : ℕ∞) < (4 : ℕ) := hp.symm ▸ hlt; exact Nat.cast_lt.mp this
    obtain ⟨m, hm⟩ := Configuration.even_length_walk_leviGraph_inl_inl p
    have hp0 : p.length ≠ 0 :=
      fun h0 ↦ hXY (Sum.inl.inj (SimpleGraph.Walk.eq_of_length_eq_zero h0))
    have hp2 : p.length = 2 := by omega
    exact symp_eq_zero_of_adj (edist_leviGraph_splitCayleyGraph_eq_two_iff.mp
      (by rw [← hp]; simp [hp2]))

private lemma splitCayley_hegirth_ge
    (hpl : Configuration.PartialLinear (Vertex (ZMod 2) (Fin 6 → ZMod 2))
      {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph}) :
    12 ≤ (Configuration.leviGraph (Vertex (ZMod 2) (Fin 6 → ZMod 2))
      {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph}).egirth := by
  let P := Vertex (ZMod 2) (Fin 6 → ZMod 2)
  let L := {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph}
  let G := Configuration.leviGraph P L
  have line_third_pt : ∀ {A B : P} {l : L}, l.1 = A.1 ⊔ B.1 → A ≠ B → ∃ W : P,
      W ≠ A ∧ W ≠ B ∧ W.1 ≤ l.1 ∧ W ∈ (simpleGraph splitCayleyGraph).commonNeighbors A B :=
    fun {A B l} hl hAB ↦ by
      have hl2 : Module.finrank (ZMod 2) l.1 = 2 :=
        isSubspaceGraph_splitCayleyGraph.finrank_eq l.2
      have hnc : ({Z : P | Z.1 ≤ l.1}).ncard = 3 := by
        rw [ncard_vertex_le, ZMod.card, hl2]; decide
      have h_ne : ({Z : P | Z.1 ≤ l.1} \ {A, B}).Nonempty := by
        by_contra hem; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hem
        have hle := Set.ncard_le_ncard hem (Set.toFinite _)
        have h2le : ({A, B} : Set P).ncard ≤ 2 := (Set.ncard_insert_le A {B}).trans (by simp)
        omega
      obtain ⟨W, hWl, hWn⟩ := h_ne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hWn
      exact ⟨W, hWn.1, hWn.2, hWl,
        simpleGraph_adj.mpr (adj_iff.mpr ⟨Ne.symm hWn.1,
          (Submodule.eq_of_le_of_finrank_eq (sup_le (hl ▸ le_sup_left) hWl)
            ((finrank_sup_vertex (Ne.symm hWn.1)).trans hl2.symm)) ▸ l.2⟩),
        simpleGraph_adj.mpr (adj_iff.mpr ⟨Ne.symm hWn.2,
          (Submodule.eq_of_le_of_finrank_eq (sup_le (hl ▸ le_sup_right) hWl)
            ((finrank_sup_vertex (Ne.symm hWn.2)).trans hl2.symm)) ▸ l.2⟩)⟩
  rw [SimpleGraph.le_egirth]; intro u w hw
  suffices hpt : ∀ (X₀ : P) (c : G.Walk (Sum.inl X₀) (Sum.inl X₀)), c.IsCycle → 12 ≤ c.length by
    rcases u with X₀ | l₀
    · exact Nat.cast_le.mpr (hpt X₀ w hw)
    · rcases w with _ | ⟨hadj0, w'⟩
      · exact absurd hw.three_le_length (by simp)
      · rename_i v₁; rcases v₁ with X₀ | _
        · have hmem : Sum.inl X₀ ∈ (SimpleGraph.Walk.cons hadj0 w').support := by simp
          exact Nat.cast_le.mpr ((SimpleGraph.Walk.length_rotate _ _ hmem) ▸
            hpt X₀ _ (hw.rotate hmem))
        · exact absurd hadj0 Configuration.not_leviGraph_adj_inr_inr
  intro X₀ c hc
  have h6 : 6 ≤ c.length := Nat.cast_le.mp
    ((Configuration.six_le_egirth_leviGraph_iff_partialLinear.mpr hpl).trans hc.egirth_le_length :
      ((6 : ℕ) : ℕ∞) ≤ (c.length : ℕ∞))
  obtain ⟨m, hm⟩ := Configuration.even_length_walk_leviGraph_inl_inl c
  have line_adj : ∀ {A B : P} {l : L}, A.1 ≤ l.1 → B.1 ≤ l.1 → A ≠ B →
      Adj splitCayleyGraph A B ∧ l.1 = A.1 ⊔ B.1 := fun {A B l} hAl hBl hAB ↦
    let hl2 := isSubspaceGraph_splitCayleyGraph.finrank_eq l.2
    ⟨adj_iff.mpr ⟨hAB, (Submodule.eq_of_le_of_finrank_eq (sup_le hAl hBl)
      ((finrank_sup_vertex hAB).trans hl2.symm)) ▸ l.2⟩,
      (Submodule.eq_of_le_of_finrank_eq (sup_le hAl hBl)
        ((finrank_sup_vertex hAB).trans hl2.symm)).symm⟩
  have hne6 : c.length ≠ 6 := by
    intro hlen
    rcases c with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
      simp at hlen
    obtain ⟨l0, X1, rfl, rfl, h0a, h1a⟩ := leviGraph_step2 a0 a1
    obtain ⟨l1, X2, rfl, rfl, h1b, h2b⟩ := leviGraph_step2 a2 a3
    obtain ⟨l2, X0', rfl, h0eq, h2c, h0c⟩ := leviGraph_step2 a4 a5
    have hX0' : X0' = X₀ := (Sum.inl.inj h0eq).symm; subst X0'; have hnd := hc.support_nodup
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have h01 : X₀ ≠ X1 := fun h ↦ by rw [h] at hnd; simp at hnd
    have h12 : X1 ≠ X2 := fun h ↦ by rw [h] at hnd; simp at hnd
    have h20 : X2 ≠ X₀ := fun h ↦ by rw [h] at hnd; simp at hnd
    have hl01 : l0 ≠ l1 := fun h ↦ by rw [h] at hnd; simp at hnd
    obtain ⟨hA01, hl0⟩ := line_adj h0a h1a h01; obtain ⟨hA12, -⟩ := line_adj h1b h2b h12
    obtain ⟨hA20, -⟩ := line_adj h2c h0c h20
    obtain ⟨W, -, -, hWl0, hWcn⟩ := line_third_pt hl0 h01
    have hX2W : X2 = W := (Set.ncard_le_one_iff (Set.toFinite _)).mp
      (commonNeighbors_splitCayleyGraph_of_adj hA01).le
      ⟨simpleGraph_adj.mpr hA20.symm, simpleGraph_adj.mpr hA12⟩ hWcn
    exact hl01 (hpl.eq_of_ne_point h12
      (mem_splitCayleyEdge_iff.mpr h1a) (mem_splitCayleyEdge_iff.mpr (hX2W ▸ hWl0))
      (mem_splitCayleyEdge_iff.mpr h1b) (mem_splitCayleyEdge_iff.mpr h2b))
  have hne8 : c.length ≠ 8 := by
    intro hlen
    rcases c with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ |
        ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    obtain ⟨l0, X1, rfl, rfl, h0a, h1a⟩ := leviGraph_step2 a0 a1
    obtain ⟨l1, X2, rfl, rfl, h1b, h2b⟩ := leviGraph_step2 a2 a3
    obtain ⟨l2, X3, rfl, rfl, h2c, h3c⟩ := leviGraph_step2 a4 a5
    obtain ⟨l3, X0', rfl, h0eq, h3d, h0d⟩ := leviGraph_step2 a6 a7
    have hX0' : X0' = X₀ := (Sum.inl.inj h0eq).symm; subst X0'; have hnd := hc.support_nodup
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have h01 : X₀ ≠ X1 := fun h ↦ by rw [h] at hnd; simp at hnd
    have h12 : X1 ≠ X2 := fun h ↦ by rw [h] at hnd; simp at hnd
    have h23 : X2 ≠ X3 := fun h ↦ by rw [h] at hnd; simp at hnd
    have h30 : X3 ≠ X₀ := fun h ↦ by rw [h] at hnd; simp at hnd
    have h02 : X₀ ≠ X2 := fun h ↦ by rw [h] at hnd; simp at hnd
    have h13 : X1 ≠ X3 := fun h ↦ by rw [h] at hnd; simp at hnd
    obtain ⟨hA01, -⟩ := line_adj h0a h1a h01; obtain ⟨hA12, -⟩ := line_adj h1b h2b h12
    obtain ⟨hA23, -⟩ := line_adj h2c h3c h23; obtain ⟨hA30, -⟩ := line_adj h3d h0d h30
    have hcn : ((simpleGraph splitCayleyGraph).commonNeighbors X₀ X2).ncard ≤ 1 := by
      have h := commonNeighbors_splitCayleyGraph h02
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; rcases h with h0 | h1 <;> omega
    exact h13 ((Set.ncard_le_one_iff (Set.toFinite _)).mp hcn
      ⟨simpleGraph_adj.mpr hA01, simpleGraph_adj.mpr hA12.symm⟩
      ⟨simpleGraph_adj.mpr hA30.symm, simpleGraph_adj.mpr hA23⟩)
  have hne10 : c.length ≠ 10 := by
    intro hlen
    rcases c with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ |
        ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    obtain ⟨l0, X1, rfl, rfl, h0a, h1a⟩ := leviGraph_step2 a0 a1
    obtain ⟨l1, X2, rfl, rfl, h1b, h2b⟩ := leviGraph_step2 a2 a3
    obtain ⟨l2, X3, rfl, rfl, h2c, h3c⟩ := leviGraph_step2 a4 a5
    obtain ⟨l3, X4, rfl, rfl, h3d, h4d⟩ := leviGraph_step2 a6 a7
    obtain ⟨l4, X0', rfl, h0eq, h4e, h0e⟩ := leviGraph_step2 a8 a9
    have hX0' : X0' = X₀ := (Sum.inl.inj h0eq).symm; subst X0'; have hnd := hc.support_nodup
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have h01 : X₀ ≠ X1 := fun h ↦ by rw [h] at hnd; simp at hnd
    have h12 : X1 ≠ X2 := fun h ↦ by rw [h] at hnd; simp at hnd
    have h23 : X2 ≠ X3 := fun h ↦ by rw [h] at hnd; simp at hnd
    have h34 : X3 ≠ X4 := fun h ↦ by rw [h] at hnd; simp at hnd
    have h40 : X4 ≠ X₀ := fun h ↦ by rw [h] at hnd; simp at hnd
    have h02 : X₀ ≠ X2 := fun h ↦ by rw [h] at hnd; simp at hnd
    have hl01 : l0 ≠ l1 := fun h ↦ by rw [h] at hnd; simp at hnd
    have hl12 : l1 ≠ l2 := fun h ↦ by rw [h] at hnd; simp at hnd
    obtain ⟨hA01, hl0⟩ := line_adj h0a h1a h01; obtain ⟨hA12, hl1⟩ := line_adj h1b h2b h12
    obtain ⟨hA23, hl2⟩ := line_adj h2c h3c h23; obtain ⟨hA34, -⟩ := line_adj h3d h4d h34
    obtain ⟨hA40, -⟩ := line_adj h4e h0e h40
    let H0 := sympPerpSubspace (nonzeroVec6EquivVertex.symm X₀).1
    have hperp_cn : ∀ {B C : P},
        Adj splitCayleyGraph X₀ C → Adj splitCayleyGraph B C → B.1 ≤ H0 := fun h0C hBC ↦ by
      have hpos : 0 < ((simpleGraph splitCayleyGraph).commonNeighbors X₀ _).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, simpleGraph_adj.mpr h0C, simpleGraph_adj.mpr hBC⟩
      rw [vertex_le_iff_nonzeroVec6_mem]; by_contra hnz
      rw [mem_sympPerpSubspace_iff, ← splitCayleySymplecticForm_def] at hnz
      have := commonNeighbors_splitCayleyGraph_of_symplectic_ne_zero hnz
      omega
    have hX2_perp := hperp_cn hA01 hA12.symm; have hX3_perp := hperp_cn hA40.symm hA34
    have hX1_perp : X1.1 ≤ H0 := by
      rw [vertex_le_iff_nonzeroVec6_mem, mem_sympPerpSubspace_iff,
        ← splitCayleySymplecticForm_def]
      exact symp_eq_zero_of_adj hA01
    have hnadj02 : ¬ Adj splitCayleyGraph X₀ X2 := fun hadj02 ↦ by
      obtain ⟨W, -, -, hWl, hWcn⟩ := line_third_pt (l := ⟨X₀.1 ⊔ X2.1, hadj02.sup_mem⟩) rfl h02
      have hX1W := (Set.ncard_le_one_iff (Set.toFinite _)).mp
        (commonNeighbors_splitCayleyGraph_of_adj hadj02).le
        ⟨simpleGraph_adj.mpr hA01, simpleGraph_adj.mpr hA12.symm⟩ hWcn
      have hsup02 : l0.1 = X₀.1 ⊔ X2.1 := Submodule.eq_of_le_of_finrank_eq
        (hl0 ▸ sup_le le_sup_left (hX1W ▸ hWl))
        ((isSubspaceGraph_splitCayleyGraph.finrank_eq l0.2).trans (finrank_sup_vertex h02).symm)
      exact hl01 (hpl.eq_of_ne_point h12 (mem_splitCayleyEdge_iff.mpr h1a)
        (mem_splitCayleyEdge_iff.mpr ((le_sup_right : X2.1 ≤ X₀.1 ⊔ X2.1).trans hsup02.symm.le))
        (mem_splitCayleyEdge_iff.mpr h1b) (mem_splitCayleyEdge_iff.mpr h2b))
    have hnle : ¬ isRegular_splitCayleyGraph.nhdSubspace X2 ≤ H0 := fun hle ↦
      hnadj02 (isRegular_splitCayleyGraph.adj_iff_ne_and_le_nhdSubspace.mpr
        ⟨h02, (nhdSubspace_le_sympPerp_iff X2 X₀).mp hle⟩)
    have hlt_sup : l1.1 < l1.1 ⊔ l2.1 := lt_of_le_of_ne le_sup_left fun h ↦ hl12 (Subtype.ext
      (Submodule.eq_of_le_of_finrank_eq (h ▸ le_sup_right)
        ((isSubspaceGraph_splitCayleyGraph.finrank_eq l2.2).trans
          (isSubspaceGraph_splitCayleyGraph.finrank_eq l1.2).symm)).symm)
    have hsub : l1.1 ⊔ l2.1 ≤ isRegular_splitCayleyGraph.nhdSubspace X2 := sup_le
      (hl1 ▸ sup_le (isRegular_splitCayleyGraph.adj_iff_ne_and_le_nhdSubspace.mp hA12.symm).2
        (isRegular_splitCayleyGraph.le_nhdSubspace_self X2))
      (hl2 ▸ sup_le (isRegular_splitCayleyGraph.le_nhdSubspace_self X2)
        (isRegular_splitCayleyGraph.adj_iff_ne_and_le_nhdSubspace.mp hA23).2)
    have hfin3 : Module.finrank (ZMod 2) ↥(l1.1 ⊔ l2.1) = 3 := by
      have hst : Module.finrank (ZMod 2) ↥l1.1 < Module.finrank (ZMod 2) ↥(l1.1 ⊔ l2.1) :=
        Submodule.finrank_strictMono hlt_sup
      have hle : Module.finrank (ZMod 2) ↥(l1.1 ⊔ l2.1) ≤
          Module.finrank (ZMod 2) ↥(isRegular_splitCayleyGraph.nhdSubspace X2) :=
        Submodule.finrank_mono hsub
      rw [isSubspaceGraph_splitCayleyGraph.finrank_eq l1.2] at hst
      rw [isRegular_splitCayleyGraph.finrank_nhdSubspace X2] at hle
      omega
    have hnhd_eq : isRegular_splitCayleyGraph.nhdSubspace X2 = l1.1 ⊔ l2.1 :=
      (Submodule.eq_of_le_of_finrank_eq hsub
        (hfin3.trans (isRegular_splitCayleyGraph.finrank_nhdSubspace X2).symm)).symm
    exact hnle (hnhd_eq ▸ sup_le
      (hl1 ▸ sup_le hX1_perp hX2_perp) (hl2 ▸ sup_le hX2_perp hX3_perp))
  omega

/-- The split Cayley hexagon $\mathcal{H}(2)$ forms a generalized hexagon of order `(2, 2)` on
`Vertex (ZMod 2) (Fin 6 → ZMod 2)` and `{e // e ∈ splitCayleyGraph}`. -/
theorem isMetricGeneralizedHexagonOfOrder_splitCayleyGraph :
    Configuration.IsMetricGeneralizedHexagonOfOrder (Vertex (ZMod 2) (Fin 6 → ZMod 2))
      {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph} 2 2 := by
  let P := Vertex (ZMod 2) (Fin 6 → ZMod 2)
  let L := {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph}
  let G := Configuration.leviGraph P L
  have hpl : Configuration.PartialLinear P L := by
    rw [Configuration.partialLinear_iff]; intro p₁ p₂ l₁ l₂ h11 h21 h12 h22
    rw [mem_splitCayleyEdge_iff] at h11 h21 h12 h22
    by_contra hnot; push Not at hnot; obtain ⟨hp, hl⟩ := hnot
    exact hl (Subtype.ext ((Submodule.eq_of_le_of_finrank_eq (sup_le h11 h21)
      ((finrank_sup_vertex hp).trans
        (isSubspaceGraph_splitCayleyGraph.finrank_eq l₁.2).symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq (sup_le h12 h22) ((finrank_sup_vertex hp).trans
        (isSubspaceGraph_splitCayleyGraph.finrank_eq l₂.2).symm))))
  have h_pt_line_le5 : ∀ (X : P) (l : L), G.edist (Sum.inl X) (Sum.inr l) ≤ 5 := fun X l ↦ by
    obtain ⟨Q, hQl, hXQ⟩ := exists_symp_perp_in_subspace X
      (by rw [isSubspaceGraph_splitCayleyGraph.finrank_eq l.2])
    exact (SimpleGraph.edist_triangle (G := G) (u := Sum.inl X) (v := Sum.inl Q)
      (w := Sum.inr l)).trans (add_le_add (leviGraph_edist_le_four_of_symp_eq_zero hXQ)
        ((Configuration.leviGraph_adj_inl_inr (l := l)).mpr
          (mem_splitCayleyEdge_iff.mpr hQl)).toWalk.edist_le)
  have hediam_le : G.ediam ≤ 6 := by
    rw [SimpleGraph.ediam_le_iff]; rintro (X | l₁) (Y | l₂)
    · by_cases hsymp : splitCayleySymplecticForm X Y = 0
      · exact (leviGraph_edist_le_four_of_symp_eq_zero hsymp).trans (by decide)
      · obtain ⟨Q, hQY, hXQ⟩ := exists_symp_perp_in_subspace X
          (by rw [isRegular_splitCayleyGraph.finrank_nhdSubspace Y]; decide)
        have hneQY : Q ≠ Y := fun h ↦ hsymp (by rw [← h]; exact hXQ)
        have hadjQY := (isRegular_splitCayleyGraph.adj_iff_ne_and_le_nhdSubspace.mpr
          ⟨hneQY.symm, hQY⟩).symm
        exact (SimpleGraph.edist_triangle (G := G) (u := Sum.inl X) (v := Sum.inl Q)
          (w := Sum.inl Y)).trans (add_le_add (leviGraph_edist_le_four_of_symp_eq_zero hXQ)
            (leviGraph_edist_two_of_adj hadjQY).le)
    · exact (h_pt_line_le5 X l₂).trans (by decide)
    · rw [SimpleGraph.edist_comm]; exact (h_pt_line_le5 Y l₁).trans (by decide)
    · have hbot : l₁.1 ≠ ⊥ := fun h ↦ by
        have := isSubspaceGraph_splitCayleyGraph.finrank_eq l₁.2
        rw [h, finrank_bot] at this; omega
      obtain ⟨p, hp_mem, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have h1 : G.edist (Sum.inr l₁) (Sum.inl (lineVertex (ZMod 2) hp0)) ≤ 1 :=
        ((Configuration.leviGraph_adj_inr_inl (l := l₁)).mpr
          (mem_splitCayleyEdge_iff.mpr ((lineVertex_le_iff_mem hp0).mpr hp_mem))).toWalk.edist_le
      exact (SimpleGraph.edist_triangle (G := G) (u := Sum.inr l₁)
        (v := Sum.inl (lineVertex (ZMod 2) hp0)) (w := Sum.inr l₂)).trans
        (add_le_add h1 (h_pt_line_le5 _ l₂))
  have hconn : G.Connected := by
    have : Nonempty (P ⊕ L) := ⟨Sum.inl (lineVertex (ZMod 2) e0Vec6_ne_zero)⟩
    exact G.connected_of_ediam_ne_top (lt_of_le_of_lt hediam_le (by decide)).ne
  have hediam_eq : G.ediam = 6 := by
    refine le_antisymm hediam_le ?_
    obtain ⟨Y₀, hY₀⟩ := exists_symp_ne_zero (lineVertex (ZMod 2) e0Vec6_ne_zero)
    have h6 : 6 ≤ G.edist (Sum.inl (lineVertex (ZMod 2) e0Vec6_ne_zero)) (Sum.inl Y₀) := by
      refine le_iInf fun p ↦ ?_
      obtain ⟨m, hm⟩ := Configuration.even_length_walk_leviGraph_inl_inl p
      have hne0 : p.length ≠ 0 := fun h0 ↦ hY₀ (by
        have heq := Sum.inl.inj (SimpleGraph.Walk.eq_of_length_eq_zero h0)
        rw [← heq]; exact splitCayleySymplecticForm_self _)
      have hne2 : p.length ≠ 2 := fun h2 ↦ hY₀ (symp_eq_zero_of_adj
        (edist_leviGraph_splitCayleyGraph_eq_two_iff.mp (by
          refine le_antisymm (p.edist_le.trans (by simp [h2])) (le_iInf fun q ↦ ?_)
          obtain ⟨k, hk⟩ := Configuration.even_length_walk_leviGraph_inl_inl q
          have hq0 : q.length ≠ 0 := fun h0 ↦ hY₀ (by
            have heq := Sum.inl.inj (SimpleGraph.Walk.eq_of_length_eq_zero h0)
            rw [← heq]; exact splitCayleySymplecticForm_self _)
          have hq2 : 2 ≤ q.length := by omega
          exact Nat.cast_le.mpr hq2)))
      have hne4 : p.length ≠ 4 := fun h4 ↦ by
        rcases p with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at h4
        obtain ⟨l₁, Z, rfl, rfl, hX1, hZ1⟩ := leviGraph_step2 a0 a1
        obtain ⟨l₂, Y', rfl, hY, hZ2, hY2⟩ := leviGraph_step2 a2 a3
        have hY' : Y' = Y₀ := (Sum.inl.inj hY).symm; subst Y'
        have hnadj : ¬ Adj splitCayleyGraph (lineVertex (ZMod 2) e0Vec6_ne_zero) Y₀ :=
          fun hadj ↦ hY₀ (symp_eq_zero_of_adj hadj)
        have hl1_2 := isSubspaceGraph_splitCayleyGraph.finrank_eq l₁.2
        have hl2_2 := isSubspaceGraph_splitCayleyGraph.finrank_eq l₂.2
        have hne0' : lineVertex (ZMod 2) e0Vec6_ne_zero ≠ Z := fun h ↦ hnadj (by
          subst Z; exact adj_iff.mpr
            ⟨fun h' ↦ hY₀ (by rw [← h']; exact splitCayleySymplecticForm_self _),
            (Submodule.eq_of_le_of_finrank_eq (sup_le hZ2 hY2) ((finrank_sup_vertex (fun h' ↦
              hY₀ (by rw [← h']; exact splitCayleySymplecticForm_self _))).trans
              hl2_2.symm)) ▸ l₂.2⟩)
        have hZX : Adj splitCayleyGraph (lineVertex (ZMod 2) e0Vec6_ne_zero) Z := adj_iff.mpr
          ⟨hne0', (Submodule.eq_of_le_of_finrank_eq (sup_le hX1 hZ1)
            ((finrank_sup_vertex hne0').trans hl1_2.symm)) ▸ l₁.2⟩
        have hZY : Adj splitCayleyGraph Y₀ Z := adj_iff.mpr
          ⟨fun h ↦ hnadj (by subst Z; exact hZX),
          (Submodule.eq_of_le_of_finrank_eq (sup_le hY2 hZ2)
            ((finrank_sup_vertex (fun h ↦ hnadj (by subst Z; exact hZX))).trans
              hl2_2.symm)) ▸ l₂.2⟩
        have hcn := commonNeighbors_splitCayleyGraph_of_symplectic_ne_zero hY₀
        have hpos : 0 < ((simpleGraph splitCayleyGraph).commonNeighbors
            (lineVertex (ZMod 2) e0Vec6_ne_zero) Y₀).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr
            ⟨Z, simpleGraph_adj.mpr hZX, simpleGraph_adj.mpr hZY⟩
        omega
      have hp6 : 6 ≤ p.length := by omega
      exact Nat.cast_le.mpr hp6
    exact h6.trans SimpleGraph.edist_le_ediam
  have hline_reg : Configuration.IsLineRegular P L 3 := by
    rw [Configuration.isLineRegular_iff]; refine ⟨fun _ ↦ Subtype.finite, fun l ↦ ?_⟩
    have hmem : {X : P | X ∈ l} = {X : P | X.1 ≤ l.1} := by ext X; exact mem_splitCayleyEdge_iff
    change Nat.card ({X : P | X ∈ l} : Set P) = 3
    rw [Nat.card_coe_set_eq, hmem, ncard_vertex_le, ZMod.card,
      isSubspaceGraph_splitCayleyGraph.finrank_eq l.2]
    decide
  have hpt_reg : Configuration.IsPointRegular P L 3 := by
    rw [Configuration.isPointRegular_iff]; refine ⟨fun _ ↦ Subtype.finite, fun X ↦ ?_⟩
    change Nat.card {l : L // X ∈ l} = 3
    let S := {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) //
      X.1 ≤ e ∧ e ≤ isRegular_splitCayleyGraph.nhdSubspace X ∧ Module.finrank (ZMod 2) e = 2}
    have heq : {l : L // X ∈ l} ≃ S :=
      { toFun := fun l ↦
          let hl2 := isSubspaceGraph_splitCayleyGraph.finrank_eq l.1.2
          let hXl := mem_splitCayleyEdge_iff.mp l.2
          ⟨l.1.1, hXl, (isRegular_splitCayleyGraph.mem_iff_le_nhdSubspace hl2 hXl).mp l.1.2, hl2⟩
        invFun := fun e ↦ ⟨⟨e.1,
          (isRegular_splitCayleyGraph.mem_iff_le_nhdSubspace e.2.2.2 e.2.1).mpr e.2.2.1⟩,
          mem_splitCayleyEdge_iff.mpr e.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq]
    have hS : Nat.card {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) //
        X.1 ≤ e ∧ e ≤ isRegular_splitCayleyGraph.nhdSubspace X ∧
          Module.finrank (ZMod 2) e = Module.finrank (ZMod 2) X.1 + 1} = 3 := by
      rw [Submodule.natCard_le_and_le_and_finrank_eq
        (isRegular_splitCayleyGraph.le_nhdSubspace_self X) 1,
        Nat.card_zmod, isRegular_splitCayleyGraph.finrank_nhdSubspace X, X.2]; decide
    simpa [S, X.2] using hS
  have hegirth_le : G.egirth ≤ 12 := by
    have hv : ∀ i : Fin 6, (Pi.single i (1 : ZMod 2) : Fin 6 → ZMod 2) ≠ 0 :=
      fun i h ↦ by have := congrFun h i; simp at this
    have hsingle_inj : ∀ {i j : Fin 6},
        (Pi.single i (1 : ZMod 2) : Fin 6 → ZMod 2) = Pi.single j 1 → i = j := by
      intro i j hij; by_contra hne; have := congrFun hij i; simp [hne] at this
    let P_ : Fin 6 → P := fun i ↦ lineVertex (ZMod 2) (hv i)
    have hP_inj : Function.Injective P_ := fun i j hij ↦ by
      rw [lineVertex_eq_iff_zmod_two] at hij; exact hsingle_inj hij
    have mkAdj : ∀ i j : Fin 6, splitCayleyPairRelB (Pi.single i 1) (Pi.single j 1) = true →
        i ≠ j → Adj splitCayleyGraph (P_ i) (P_ j) := fun i j hrel hij ↦
      adj_splitCayleyGraph_iff.mpr ⟨fun h ↦ hij (hP_inj h), by
        simpa [P_, nonzeroVec6EquivVertex_symm_lineVertex] using
          (splitCayleyPairRelB_iff _ _).mp hrel⟩
    have a05 := mkAdj 0 5 (by decide) (by decide); have a51 := mkAdj 5 1 (by decide) (by decide)
    have a13 := mkAdj 1 3 (by decide) (by decide); have a32 := mkAdj 3 2 (by decide) (by decide)
    have a24 := mkAdj 2 4 (by decide) (by decide); have a40 := mkAdj 4 0 (by decide) (by decide)
    let L0 : L := ⟨(P_ 0).1 ⊔ (P_ 5).1, a05.sup_mem⟩
    let L1 : L := ⟨(P_ 5).1 ⊔ (P_ 1).1, a51.sup_mem⟩
    let L2 : L := ⟨(P_ 1).1 ⊔ (P_ 3).1, a13.sup_mem⟩
    let L3 : L := ⟨(P_ 3).1 ⊔ (P_ 2).1, a32.sup_mem⟩
    let L4 : L := ⟨(P_ 2).1 ⊔ (P_ 4).1, a24.sup_mem⟩
    let L5 : L := ⟨(P_ 4).1 ⊔ (P_ 0).1, a40.sup_mem⟩
    have hL_ne : ∀ (a b c d : Fin 6) (hab : Adj splitCayleyGraph (P_ a) (P_ b))
        (hcd : Adj splitCayleyGraph (P_ c) (P_ d)) (x : Fin 6), (x = a ∨ x = b) → x ≠ c →
        x ≠ d → (⟨(P_ a).1 ⊔ (P_ b).1, hab.sup_mem⟩ : L) ≠
          ⟨(P_ c).1 ⊔ (P_ d).1, hcd.sup_mem⟩ :=
      fun a b c d _ _ x hx hxc hxd heq ↦ by
        have hle : (P_ x).1 ≤ (P_ c).1 ⊔ (P_ d).1 := by
          rcases hx with rfl | rfl
          · exact (le_sup_left : (P_ _).1 ≤ _).trans (congrArg Subtype.val heq).le
          · exact (le_sup_right : (P_ _).1 ≤ _).trans (congrArg Subtype.val heq).le
        rcases Submodule.mem_sup.mp ((lineVertex_le_iff_mem (hv x)).mp hle) with
          ⟨y, hy, z, hz, hyz⟩
        rcases (mem_lineVertex_iff_zmod_two (hv c)).mp hy with rfl | rfl <;>
          rcases (mem_lineVertex_iff_zmod_two (hv d)).mp hz with rfl | rfl
        · have := congrFun hyz x; simp at this
        · exact hxd (hsingle_inj (by simpa using hyz.symm))
        · exact hxc (hsingle_inj (by simpa using hyz.symm))
        · have := congrFun hyz x; simp [hxc, hxd] at this
    let w : G.Walk (Sum.inl (P_ 0)) (Sum.inl (P_ 0)) :=
      .cons (Configuration.leviGraph_adj_inl_inr.mpr
          (mem_splitCayleyEdge_iff.mpr (le_sup_left : (P_ 0).1 ≤ L0.1)))
      (.cons ((Configuration.leviGraph_adj_inr_inl (l := L0)).mpr
          (mem_splitCayleyEdge_iff.mpr (le_sup_right : (P_ 5).1 ≤ L0.1)))
      (.cons (Configuration.leviGraph_adj_inl_inr.mpr
          (mem_splitCayleyEdge_iff.mpr (le_sup_left : (P_ 5).1 ≤ L1.1)))
      (.cons ((Configuration.leviGraph_adj_inr_inl (l := L1)).mpr
          (mem_splitCayleyEdge_iff.mpr (le_sup_right : (P_ 1).1 ≤ L1.1)))
      (.cons (Configuration.leviGraph_adj_inl_inr.mpr
          (mem_splitCayleyEdge_iff.mpr (le_sup_left : (P_ 1).1 ≤ L2.1)))
      (.cons ((Configuration.leviGraph_adj_inr_inl (l := L2)).mpr
          (mem_splitCayleyEdge_iff.mpr (le_sup_right : (P_ 3).1 ≤ L2.1)))
      (.cons (Configuration.leviGraph_adj_inl_inr.mpr
          (mem_splitCayleyEdge_iff.mpr (le_sup_left : (P_ 3).1 ≤ L3.1)))
      (.cons ((Configuration.leviGraph_adj_inr_inl (l := L3)).mpr
          (mem_splitCayleyEdge_iff.mpr (le_sup_right : (P_ 2).1 ≤ L3.1)))
      (.cons (Configuration.leviGraph_adj_inl_inr.mpr
          (mem_splitCayleyEdge_iff.mpr (le_sup_left : (P_ 2).1 ≤ L4.1)))
      (.cons ((Configuration.leviGraph_adj_inr_inl (l := L4)).mpr
          (mem_splitCayleyEdge_iff.mpr (le_sup_right : (P_ 4).1 ≤ L4.1)))
      (.cons (Configuration.leviGraph_adj_inl_inr.mpr
          (mem_splitCayleyEdge_iff.mpr (le_sup_left : (P_ 4).1 ≤ L5.1)))
      (.cons ((Configuration.leviGraph_adj_inr_inl (l := L5)).mpr
          (mem_splitCayleyEdge_iff.mpr (le_sup_right : (P_ 0).1 ≤ L5.1)))
        .nil)))))))))))
    have hw : w.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, by simp [w]⟩
      rw [SimpleGraph.Walk.support_tail_of_not_nil _ (by simp [w])]
      simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Sum.inr.injEq,
        Sum.inl.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, not_false_eq_true, true_and, hP_inj.ne_iff]
      exact ⟨⟨hL_ne 0 5 5 1 a05 a51 0 (Or.inl rfl) (by decide) (by decide),
        hL_ne 0 5 1 3 a05 a13 0 (Or.inl rfl) (by decide) (by decide),
        hL_ne 0 5 3 2 a05 a32 0 (Or.inl rfl) (by decide) (by decide),
        hL_ne 0 5 2 4 a05 a24 0 (Or.inl rfl) (by decide) (by decide),
        hL_ne 0 5 4 0 a05 a40 5 (Or.inr rfl) (by decide) (by decide)⟩, by decide,
        ⟨hL_ne 5 1 1 3 a51 a13 5 (Or.inl rfl) (by decide) (by decide),
         hL_ne 5 1 3 2 a51 a32 5 (Or.inl rfl) (by decide) (by decide),
         hL_ne 5 1 2 4 a51 a24 5 (Or.inl rfl) (by decide) (by decide),
         hL_ne 5 1 4 0 a51 a40 5 (Or.inl rfl) (by decide) (by decide)⟩, by decide,
        ⟨hL_ne 1 3 3 2 a13 a32 1 (Or.inl rfl) (by decide) (by decide),
         hL_ne 1 3 2 4 a13 a24 1 (Or.inl rfl) (by decide) (by decide),
         hL_ne 1 3 4 0 a13 a40 1 (Or.inl rfl) (by decide) (by decide)⟩, by decide,
        ⟨hL_ne 3 2 2 4 a32 a24 3 (Or.inl rfl) (by decide) (by decide),
         hL_ne 3 2 4 0 a32 a40 3 (Or.inl rfl) (by decide) (by decide)⟩, by decide,
        hL_ne 2 4 4 0 a24 a40 2 (Or.inl rfl) (by decide) (by decide), by decide⟩
    exact hw.egirth_le_length.trans (by simp [w])
  rw [Configuration.isMetricGeneralizedHexagonOfOrder_iff,
    Configuration.isMetricGeneralizedHexagon_iff]
  exact ⟨⟨hconn, hediam_eq, le_antisymm hegirth_le (splitCayley_hegirth_ge hpl)⟩, by decide,
    by decide, hline_reg, hpt_reg⟩

end GeneralizedHexagonGeometry

section G2StabilizerOrder

private structure BitMat6 where
  (r0 r1 r2 r3 r4 r5 : Fin 64)
  deriving DecidableEq

private def BitMat6.toFun (m : BitMat6) : Fin 6 → Fin 64
  | 0 => m.r0 | 1 => m.r1 | 2 => m.r2 | 3 => m.r3 | 4 => m.r4 | 5 => m.r5

private def bitOneMat : BitMat6 := ⟨1, 2, 4, 8, 16, 32⟩

private def BitMat6.vecMul (v : Fin 64) (m : BitMat6) : Fin 64 :=
  ⟨(if v.1 % 2 = 1 then m.r0.1 else 0) ^^^
    ((if (v.1 / 2) % 2 = 1 then m.r1.1 else 0) ^^^
    ((if (v.1 / 4) % 2 = 1 then m.r2.1 else 0) ^^^
    ((if (v.1 / 8) % 2 = 1 then m.r3.1 else 0) ^^^
    ((if (v.1 / 16) % 2 = 1 then m.r4.1 else 0) ^^^
    (if (v.1 / 32) % 2 = 1 then m.r5.1 else 0))))), by
    have hlt : ∀ {a b : ℕ}, a < 64 → b < 64 → a ^^^ b < 64 := fun ha hb ↦ by
      simpa using Nat.xor_lt_two_pow (n := 6) ha hb
    exact hlt (by split_ifs <;> simp [m.r0.2]) (hlt (by split_ifs <;> simp [m.r1.2])
      (hlt (by split_ifs <;> simp [m.r2.2]) (hlt (by split_ifs <;> simp [m.r3.2])
      (hlt (by split_ifs <;> simp [m.r4.2]) (by split_ifs <;> simp [m.r5.2])))))⟩

private def BitMat6.mul (a b : BitMat6) : BitMat6 :=
  ⟨BitMat6.vecMul a.r0 b, BitMat6.vecMul a.r1 b, BitMat6.vecMul a.r2 b,
    BitMat6.vecMul a.r3 b, BitMat6.vecMul a.r4 b, BitMat6.vecMul a.r5 b⟩

private def bitToMatrix6 (B : Fin 6 → Fin 64) : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  fun i ↦ vec6Equiv.symm (B i)

private lemma matrix6ToBit_bitToMatrix6 (B : Fin 6 → Fin 64) :
    matrix6ToBit (bitToMatrix6 B) = B := by
  ext i; exact congrArg Fin.val (vec6Equiv.apply_symm_apply (B i))

private lemma BitMat6.toFun_inj {a b : BitMat6} (h : a.toFun = b.toFun) : a = b := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  have h3 := congrFun h 3; have h4 := congrFun h 4; have h5 := congrFun h 5
  cases a; cases b; simp only [BitMat6.toFun] at h0 h1 h2 h3 h4 h5; simp [*]

private lemma BitMat6.vecMul_eq (v : Fin 64) (m : BitMat6) :
    m.vecMul v = bitVec6Mul v m.toFun := by
  apply Fin.ext; rw [bitVec6Mul_val]; rfl

private lemma BitMat6.mul_eq (a b : BitMat6) :
    (a.mul b).toFun = bitMatMul6 a.toFun b.toFun := by
  ext i; fin_cases i <;> rw [bitMatMul6_apply] <;> exact congrArg Fin.val (BitMat6.vecMul_eq _ b)

private lemma matrix6ToBit_one :
    matrix6ToBit (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) = bitOneMat.toFun := by
  ext i; fin_cases i <;> decide

private def bitAt (k : Fin 64) (i : ℕ) : ℕ := (k.1 / 2 ^ i) % 2

private def pairRelBit6 (x y : Fin 64) : Bool :=
  let x0 := bitAt x 0; let x1 := bitAt x 1; let x2 := bitAt x 2
  let x3 := bitAt x 3; let x4 := bitAt x 4; let x5 := bitAt x 5
  let y0 := bitAt y 0; let y1 := bitAt y 1; let y2 := bitAt y 2
  let y3 := bitAt y 3; let y4 := bitAt y 4; let y5 := bitAt y 5
  let a := x0 * x3 + x1 * x4 + x2 * x5
  let b := y0 * y3 + y1 * y4 + y2 * y5
  (a * b + (x0 * y3 + x1 * y4 + x2 * y5)) % 2 == 0 &&
  (a * b + (x3 * y0 + x4 * y1 + x5 * y2)) % 2 == 0 &&
  (a * y0 + b * x0 + (x4 * y5 + x5 * y4)) % 2 == 0 &&
  (a * y1 + b * x1 + (x5 * y3 + x3 * y5)) % 2 == 0 &&
  (a * y2 + b * x2 + (x3 * y4 + x4 * y3)) % 2 == 0 &&
  (a * y3 + b * x3 + (x1 * y2 + x2 * y1)) % 2 == 0 &&
  (a * y4 + b * x4 + (x2 * y0 + x0 * y2)) % 2 == 0 &&
  (a * y5 + b * x5 + (x0 * y1 + x1 * y0)) % 2 == 0

private lemma natCast_bitAt_vec6Equiv (x : Fin 6 → ZMod 2) (i : Fin 6) :
    ((bitAt (vec6Equiv x) i.1 : ℕ) : ZMod 2) = x i := by
  change (((vec6Equiv x).1 / 2 ^ i.1) % 2 : ℕ) = x i
  rw [← vec6Equiv_symm_apply (vec6Equiv x) i, vec6Equiv.symm_apply_apply]

private lemma pairRelBit6_iff (x y : Fin 6 → ZMod 2) :
    pairRelBit6 (vec6Equiv x) (vec6Equiv y) = true ↔ splitCayleyPairRel x y := by
  have hc (z : Fin 6 → ZMod 2) :
      ((bitAt (vec6Equiv z) 0 : ℕ) : ZMod 2) = z 0 ∧
      ((bitAt (vec6Equiv z) 1 : ℕ) : ZMod 2) = z 1 ∧
      ((bitAt (vec6Equiv z) 2 : ℕ) : ZMod 2) = z 2 ∧
      ((bitAt (vec6Equiv z) 3 : ℕ) : ZMod 2) = z 3 ∧
      ((bitAt (vec6Equiv z) 4 : ℕ) : ZMod 2) = z 4 ∧
      ((bitAt (vec6Equiv z) 5 : ℕ) : ZMod 2) = z 5 :=
    ⟨natCast_bitAt_vec6Equiv z 0, natCast_bitAt_vec6Equiv z 1, natCast_bitAt_vec6Equiv z 2,
      natCast_bitAt_vec6Equiv z 3, natCast_bitAt_vec6Equiv z 4, natCast_bitAt_vec6Equiv z 5⟩
  rw [splitCayleyPairRel_iff_coords]
  simp only [pairRelBit6, Bool.and_eq_true, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero,
    ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, and_assoc]
  rw [(hc x).1, (hc x).2.1, (hc x).2.2.1, (hc x).2.2.2.1, (hc x).2.2.2.2.1, (hc x).2.2.2.2.2,
    (hc y).1, (hc y).2.1, (hc y).2.2.1, (hc y).2.2.2.1, (hc y).2.2.2.2.1, (hc y).2.2.2.2.2]

private lemma splitCayleyPairRel_zero_left' (y : Fin 6 → ZMod 2) : splitCayleyPairRel 0 y := by
  rw [splitCayleyPairRel_iff_coords]; simp

private lemma splitCayleyPairRel_zero_right' (x : Fin 6 → ZMod 2) : splitCayleyPairRel x 0 := by
  rw [splitCayleyPairRel_iff_coords]; simp

private lemma splitCayleyPairRel_self' (x : Fin 6 → ZMod 2) : splitCayleyPairRel x x := by
  rw [splitCayleyPairRel_def]; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [zmod_two_mul_self]; exact zmod_two_add_self _
  · rw [zmod_two_mul_self, dotProduct_comm]; exact zmod_two_add_self _
  · rw [cross3_self, add_zero, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  · rw [cross3_self, add_zero, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

private lemma stabilizerGL_of_preserves_pairRel (g : GL (Fin 6) (ZMod 2))
    (hg : ∀ x y : Fin 6 → ZMod 2,
      splitCayleyPairRel (x ᵥ* g.1) (y ᵥ* g.1) ↔ splitCayleyPairRel x y) :
    g ∈ stabilizerGL splitCayleyGraph := by
  rw [mem_stabilizerGL_iff]
  have himg : ∀ V : Submodule (ZMod 2) (Fin 6 → ZMod 2),
      V.map (rowEquiv g).toLinearMap ∈ splitCayleyGraph ↔ V ∈ splitCayleyGraph := fun V ↦ by
    simp only [mem_splitCayleyGraph_iff, LinearEquiv.finrank_map_eq, and_congr_right_iff]
    intro _
    exact ⟨fun hV p hp q hq ↦ (hg p q).mp (hV _ (Submodule.mem_map_of_mem hp) _
      (Submodule.mem_map_of_mem hq)),
      fun hV _ ⟨p, hp, hp'⟩ _ ⟨q, hq, hq'⟩ ↦ hp' ▸ hq' ▸ (hg p q).mpr (hV p hp q hq)⟩
  ext U; simp only [Set.mem_image]
  refine ⟨?_, fun hU ↦ ⟨U.map (rowEquiv g).symm.toLinearMap, ?_, by ext z; simp⟩⟩
  · rintro ⟨V, hV, rfl⟩; exact (himg V).mpr hV
  · have heq : (U.map (rowEquiv g).symm.toLinearMap).map (rowEquiv g).toLinearMap = U := by
      ext z; simp
    rw [← himg (U.map (rowEquiv g).symm.toLinearMap), heq]; exact hU

private lemma preserves_pairRel_of_mem_stabilizerGL {g : GL (Fin 6) (ZMod 2)}
    (hg : g ∈ stabilizerGL splitCayleyGraph) (x y : Fin 6 → ZMod 2) :
    splitCayleyPairRel (x ᵥ* g.1) (y ᵥ* g.1) ↔ splitCayleyPairRel x y := by
  by_cases hx : x = 0
  · subst hx; simp [Matrix.zero_vecMul, splitCayleyPairRel_zero_left']
  by_cases hy : y = 0
  · subst hy; simp [Matrix.zero_vecMul, splitCayleyPairRel_zero_right']
  by_cases hxy : x = y
  · subst hxy; simp [splitCayleyPairRel_self']
  have hgx : rowEquiv g x ≠ 0 := fun h ↦ hx ((rowEquiv g).injective (by simpa using h))
  have hgy : rowEquiv g y ≠ 0 := fun h ↦ hy ((rowEquiv g).injective (by simpa using h))
  let iso := simpleGraphIsoOfLinearEquiv (rowEquiv g) (mem_stabilizerGL_iff.mp hg)
  have hX : mapVertex (rowEquiv g) (lineVertex (ZMod 2) hx) = lineVertex (ZMod 2) hgx :=
    Subtype.ext (by simp [coe_mapVertex, coe_lineVertex, Submodule.map_span])
  have hY : mapVertex (rowEquiv g) (lineVertex (ZMod 2) hy) = lineVertex (ZMod 2) hgy :=
    Subtype.ext (by simp [coe_mapVertex, coe_lineVertex, Submodule.map_span])
  have hadj : Adj splitCayleyGraph (lineVertex (ZMod 2) hgx) (lineVertex (ZMod 2) hgy) ↔
      Adj splitCayleyGraph (lineVertex (ZMod 2) hx) (lineVertex (ZMod 2) hy) := by
    rw [← hX, ← hY, ← simpleGraph_adj, ← simpleGraph_adj,
      ← simpleGraphIsoOfLinearEquiv_apply (rowEquiv g) (mem_stabilizerGL_iff.mp hg),
      ← simpleGraphIsoOfLinearEquiv_apply (rowEquiv g) (mem_stabilizerGL_iff.mp hg)]
    exact iso.map_rel_iff
  rw [adj_splitCayleyGraph_iff, adj_splitCayleyGraph_iff,
    nonzeroVec6EquivVertex_symm_lineVertex hgx, nonzeroVec6EquivVertex_symm_lineVertex hgy,
    nonzeroVec6EquivVertex_symm_lineVertex hx, nonzeroVec6EquivVertex_symm_lineVertex hy,
    ne_eq, ne_eq, lineVertex_eq_iff_zmod_two, lineVertex_eq_iff_zmod_two] at hadj
  have hgxy : x ᵥ* g.1 ≠ y ᵥ* g.1 := fun h ↦ hxy ((rowEquiv g).injective (by simpa using h))
  simp only [rowEquiv_apply] at hadj
  exact ⟨fun h ↦ (hadj.mp ⟨hgxy, h⟩).2, fun h ↦ (hadj.mpr ⟨hxy, h⟩).2⟩

private def g1Bit : BitMat6 := ⟨1, 4, 2, 8, 32, 16⟩
private def g2Bit : BitMat6 := ⟨1, 6, 4, 8, 16, 48⟩
private def g3Bit : BitMat6 := ⟨1, 18, 4, 12, 16, 33⟩

private def g1Mat : Matrix (Fin 6) (Fin 6) (ZMod 2) := bitToMatrix6 g1Bit.toFun
private def g2Mat : Matrix (Fin 6) (Fin 6) (ZMod 2) := bitToMatrix6 g2Bit.toFun
private def g3Mat : Matrix (Fin 6) (Fin 6) (ZMod 2) := bitToMatrix6 g3Bit.toFun

private lemma g1Mat_mul_self : g1Mat * g1Mat = 1 := matrix6ToBit_injective (by
  rw [matrix6ToBit_mul, g1Mat, matrix6ToBit_bitToMatrix6, ← BitMat6.mul_eq, matrix6ToBit_one]
  exact congrArg BitMat6.toFun (by decide : g1Bit.mul g1Bit = bitOneMat))

private lemma g2Mat_mul_self : g2Mat * g2Mat = 1 := matrix6ToBit_injective (by
  rw [matrix6ToBit_mul, g2Mat, matrix6ToBit_bitToMatrix6, ← BitMat6.mul_eq, matrix6ToBit_one]
  exact congrArg BitMat6.toFun (by decide : g2Bit.mul g2Bit = bitOneMat))

private lemma g3Mat_mul_self : g3Mat * g3Mat = 1 := matrix6ToBit_injective (by
  rw [matrix6ToBit_mul, g3Mat, matrix6ToBit_bitToMatrix6, ← BitMat6.mul_eq, matrix6ToBit_one]
  exact congrArg BitMat6.toFun (by decide : g3Bit.mul g3Bit = bitOneMat))

private def g1GL : GL (Fin 6) (ZMod 2) := ⟨g1Mat, g1Mat, g1Mat_mul_self, g1Mat_mul_self⟩
private def g2GL : GL (Fin 6) (ZMod 2) := ⟨g2Mat, g2Mat, g2Mat_mul_self, g2Mat_mul_self⟩
private def g3GL : GL (Fin 6) (ZMod 2) := ⟨g3Mat, g3Mat, g3Mat_mul_self, g3Mat_mul_self⟩

private lemma g1Mat_eq : g1Mat =
    ![![1,0,0,0,0,0], ![0,0,1,0,0,0], ![0,1,0,0,0,0],
      ![0,0,0,1,0,0], ![0,0,0,0,0,1], ![0,0,0,0,1,0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma g2Mat_eq : g2Mat =
    ![![1,0,0,0,0,0], ![0,1,1,0,0,0], ![0,0,1,0,0,0],
      ![0,0,0,1,0,0], ![0,0,0,0,1,0], ![0,0,0,0,1,1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma g3Mat_eq : g3Mat =
    ![![1,0,0,0,0,0], ![0,1,0,0,1,0], ![0,0,1,0,0,0],
      ![0,0,1,1,0,0], ![0,0,0,0,1,0], ![1,0,0,0,0,1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma g1Mat_vecMul (x : Fin 6 → ZMod 2) :
    x ᵥ* g1Mat = ![x 0, x 2, x 1, x 3, x 5, x 4] := by
  rw [g1Mat_eq]; ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six]

private lemma g2Mat_vecMul (x : Fin 6 → ZMod 2) :
    x ᵥ* g2Mat = ![x 0, x 1, x 1 + x 2, x 3, x 4 + x 5, x 5] := by
  rw [g2Mat_eq]; ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six]

private lemma g3Mat_vecMul (x : Fin 6 → ZMod 2) :
    x ᵥ* g3Mat = ![x 0 + x 5, x 1, x 2 + x 3, x 3, x 4 + x 1, x 5] := by
  rw [g3Mat_eq]; ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six]; ring

private lemma g1GL_pairRel (x y : Fin 6 → ZMod 2) :
    splitCayleyPairRel (x ᵥ* g1GL.1) (y ᵥ* g1GL.1) ↔ splitCayleyPairRel x y := by
  change splitCayleyPairRel (x ᵥ* g1Mat) (y ᵥ* g1Mat) ↔ splitCayleyPairRel x y
  suffices h : ∀ p q, splitCayleyPairRel p q → splitCayleyPairRel (p ᵥ* g1Mat) (q ᵥ* g1Mat) from
    ⟨fun hxy ↦ by
      have h' := h _ _ hxy
      rwa [Matrix.vecMul_vecMul, g1Mat_mul_self, Matrix.vecMul_one,
        Matrix.vecMul_vecMul, g1Mat_mul_self, Matrix.vecMul_one] at h', h x y⟩
  intro p q hpq; rw [splitCayleyPairRel_iff_coords] at hpq ⊢
  rcases hpq with ⟨h1, h2, c0, c1, c2, d0, d1, d2⟩
  rw [g1Mat_vecMul p, g1Mat_vecMul q]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination c0,
    by linear_combination c2, by linear_combination c1, by linear_combination d0,
    by linear_combination d2, by linear_combination d1⟩

private lemma g2GL_pairRel (x y : Fin 6 → ZMod 2) :
    splitCayleyPairRel (x ᵥ* g2GL.1) (y ᵥ* g2GL.1) ↔ splitCayleyPairRel x y := by
  change splitCayleyPairRel (x ᵥ* g2Mat) (y ᵥ* g2Mat) ↔ splitCayleyPairRel x y
  suffices h : ∀ p q, splitCayleyPairRel p q → splitCayleyPairRel (p ᵥ* g2Mat) (q ᵥ* g2Mat) from
    ⟨fun hxy ↦ by
      have h' := h _ _ hxy
      rwa [Matrix.vecMul_vecMul, g2Mat_mul_self, Matrix.vecMul_one,
        Matrix.vecMul_vecMul, g2Mat_mul_self, Matrix.vecMul_one] at h', h x y⟩
  intro p q hpq; rw [splitCayleyPairRel_iff_coords] at hpq ⊢
  rcases hpq with ⟨h1, h2, c0, c1, c2, d0, d1, d2⟩
  rw [g2Mat_vecMul p, g2Mat_vecMul q]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hdp : p 0 * p 3 + p 1 * (p 4 + p 5) + (p 1 + p 2) * p 5 =
      p 0 * p 3 + p 1 * p 4 + p 2 * p 5 := by linear_combination zmod_two_add_self (p 1 * p 5)
  have hdq : q 0 * q 3 + q 1 * (q 4 + q 5) + (q 1 + q 2) * q 5 =
      q 0 * q 3 + q 1 * q 4 + q 2 * q 5 := by linear_combination zmod_two_add_self (q 1 * q 5)
  rw [hdp, hdq]
  exact ⟨by linear_combination h1 + zmod_two_add_self (p 1 * q 5),
    by linear_combination h2 + zmod_two_add_self (p 5 * q 1),
    by linear_combination c0 + zmod_two_add_self (p 5 * q 5),
    by linear_combination c1, by linear_combination c1 + c2,
    by linear_combination d0 + zmod_two_add_self (p 1 * q 1),
    by linear_combination d1 + d2, by linear_combination d2⟩

private lemma g3GL_pairRel (x y : Fin 6 → ZMod 2) :
    splitCayleyPairRel (x ᵥ* g3GL.1) (y ᵥ* g3GL.1) ↔ splitCayleyPairRel x y := by
  change splitCayleyPairRel (x ᵥ* g3Mat) (y ᵥ* g3Mat) ↔ splitCayleyPairRel x y
  suffices h : ∀ p q, splitCayleyPairRel p q → splitCayleyPairRel (p ᵥ* g3Mat) (q ᵥ* g3Mat) from
    ⟨fun hxy ↦ by
      have h' := h _ _ hxy
      rwa [Matrix.vecMul_vecMul, g3Mat_mul_self, Matrix.vecMul_one,
        Matrix.vecMul_vecMul, g3Mat_mul_self, Matrix.vecMul_one] at h', h x y⟩
  intro p q hpq; rw [splitCayleyPairRel_iff_coords] at hpq ⊢
  rcases hpq with ⟨h1, h2, c0, c1, c2, d0, d1, d2⟩
  rw [g3Mat_vecMul p, g3Mat_vecMul q]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hdp : (p 0 + p 5) * p 3 + p 1 * (p 4 + p 1) + (p 2 + p 3) * p 5 =
      p 0 * p 3 + p 1 * p 4 + p 2 * p 5 + p 1 := by
    linear_combination zmod_two_mul_self (p 1) + zmod_two_add_self (p 3 * p 5)
  have hdq : (q 0 + q 5) * q 3 + q 1 * (q 4 + q 1) + (q 2 + q 3) * q 5 =
      q 0 * q 3 + q 1 * q 4 + q 2 * q 5 + q 1 := by
    linear_combination zmod_two_mul_self (q 1) + zmod_two_add_self (q 3 * q 5)
  have hpq1 := zmod_two_add_self (p 1 * q 1)
  have hz13 := zmod_two_add_self (p 1 * q 3); have hz31 := zmod_two_add_self (p 3 * q 1)
  have hz15 := zmod_two_add_self (p 1 * q 5); have hz51 := zmod_two_add_self (p 5 * q 1)
  have h2z : (2 : ZMod 2) = 0 := by decide
  rw [hdp, hdq]
  refine ⟨by linear_combination h1 + c1 + hpq1, by linear_combination h2 + c1 + hpq1,
    by linear_combination c0 + d2 + hz15 + hz51, by linear_combination c1 + hpq1,
    by linear_combination c2 + d0 + hz13 + hz31,
    by linear_combination d0 + hz13 + hz31, ?_, by linear_combination d2 + hz15 + hz51⟩
  have hsum0 : ((p 0 * p 3 + p 1 * p 4 + p 2 * p 5) * q 4 +
      (q 0 * q 3 + q 1 * q 4 + q 2 * q 5) * p 4 + (p 2 * q 0 + p 0 * q 2)) +
    ((p 0 * p 3 + p 1 * p 4 + p 2 * p 5) * q 1 +
      (q 0 * q 3 + q 1 * q 4 + q 2 * q 5) * p 1 + (p 5 * q 3 + p 3 * q 5)) +
    ((p 0 * p 3 + p 1 * p 4 + p 2 * p 5) * (q 0 * q 3 + q 1 * q 4 + q 2 * q 5) +
      (p 0 * q 3 + p 1 * q 4 + p 2 * q 5)) +
    ((p 0 * p 3 + p 1 * p 4 + p 2 * p 5) * (q 0 * q 3 + q 1 * q 4 + q 2 * q 5) +
      (p 3 * q 0 + p 4 * q 1 + p 5 * q 2)) = 0 := by rw [d1, c1, h1, h2]; ring
  rw [← hsum0]; ring_nf; simp [h2z]

private def pointStabE0 : Subgroup (stabilizerGL splitCayleyGraph) where
  carrier := {g | e0Vec6 ᵥ* g.1.1 = e0Vec6}
  one_mem' := by simp [Matrix.vecMul_one]
  mul_mem' {a b} ha hb := by
    change e0Vec6 ᵥ* (a.1 * b.1).1 = e0Vec6
    change e0Vec6 ᵥ* a.1.1 = e0Vec6 at ha
    change e0Vec6 ᵥ* b.1.1 = e0Vec6 at hb
    rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.vecMul_vecMul, ha, hb]
  inv_mem' {a} ha := by
    change e0Vec6 ᵥ* (a.1⁻¹).1 = e0Vec6
    change e0Vec6 ᵥ* a.1.1 = e0Vec6 at ha
    have h := congrArg (· ᵥ* (a.1⁻¹).1) ha
    rw [Matrix.vecMul_vecMul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one] at h
    exact h.symm

private def g1Pt : pointStabE0 :=
  ⟨⟨g1GL, stabilizerGL_of_preserves_pairRel g1GL g1GL_pairRel⟩, by
    change e0Vec6 ᵥ* g1Mat = e0Vec6
    rw [g1Mat_vecMul]; ext i; fin_cases i <;> rfl⟩

private def g2Pt : pointStabE0 :=
  ⟨⟨g2GL, stabilizerGL_of_preserves_pairRel g2GL g2GL_pairRel⟩, by
    change e0Vec6 ᵥ* g2Mat = e0Vec6
    rw [g2Mat_vecMul]; ext i; fin_cases i <;> rfl⟩

private def g3Pt : pointStabE0 :=
  ⟨⟨g3GL, stabilizerGL_of_preserves_pairRel g3GL g3GL_pairRel⟩, by
    change e0Vec6 ᵥ* g3Mat = e0Vec6
    rw [g3Mat_vecMul]; ext i; fin_cases i <;> rfl⟩

private def genPt : Fin 3 → pointStabE0
  | 0 => g1Pt | 1 => g2Pt | 2 => g3Pt

private def genBit : Fin 3 → BitMat6
  | 0 => g1Bit | 1 => g2Bit | 2 => g3Bit

private def matToBit6 (g : pointStabE0) : BitMat6 :=
  ⟨vec6Equiv (g.1.1.1 0), vec6Equiv (g.1.1.1 1), vec6Equiv (g.1.1.1 2),
    vec6Equiv (g.1.1.1 3), vec6Equiv (g.1.1.1 4), vec6Equiv (g.1.1.1 5)⟩

private lemma matToBit6_toFun (g : pointStabE0) :
    (matToBit6 g).toFun = matrix6ToBit g.1.1.1 := by
  ext i; fin_cases i <;> rfl

private lemma matToBit6_injective : Function.Injective matToBit6 := fun a b h ↦ by
  apply Subtype.ext; apply Subtype.ext; apply Matrix.GeneralLinearGroup.ext
  have h' : matrix6ToBit a.1.1.1 = matrix6ToBit b.1.1.1 := by
    rw [← matToBit6_toFun a, ← matToBit6_toFun b, h]
  have h'' := matrix6ToBit_injective h'
  intro i j; exact congrFun (congrFun h'' i) j

private lemma matToBit6_one : matToBit6 1 = bitOneMat := BitMat6.toFun_inj (by
  rw [matToBit6_toFun]; exact matrix6ToBit_one)

private lemma matToBit6_mul (a b : pointStabE0) :
    matToBit6 (a * b) = (matToBit6 a).mul (matToBit6 b) := BitMat6.toFun_inj (by
  rw [matToBit6_toFun, BitMat6.mul_eq, matToBit6_toFun, matToBit6_toFun]
  exact matrix6ToBit_mul a.1.1.1 b.1.1.1)

private lemma matToBit6_genPt (i : Fin 3) : matToBit6 (genPt i) = genBit i := by
  fin_cases i <;> apply BitMat6.toFun_inj <;> rw [matToBit6_toFun] <;>
    first | exact matrix6ToBit_bitToMatrix6 g1Bit.toFun |
      exact matrix6ToBit_bitToMatrix6 g2Bit.toFun |
      exact matrix6ToBit_bitToMatrix6 g3Bit.toFun

private def stabRow : Fin 12 → List BitMat6
  | 0 => [⟨1,4,2,8,32,16⟩, ⟨1,20,34,9,32,16⟩, ⟨1,4,3,24,32,16⟩, ⟨1,20,35,25,32,16⟩,
    ⟨1,5,2,40,32,16⟩, ⟨1,21,34,41,32,16⟩, ⟨1,5,3,56,32,16⟩, ⟨1,21,35,57,32,16⟩,
    ⟨1,4,18,12,33,16⟩, ⟨1,20,51,13,33,16⟩, ⟨1,4,19,28,33,16⟩, ⟨1,20,50,29,33,16⟩,
    ⟨1,21,51,44,33,16⟩, ⟨1,5,18,45,33,16⟩, ⟨1,21,50,60,33,16⟩, ⟨1,5,19,61,33,16⟩]
  | 1 => [⟨1,4,6,8,48,16⟩, ⟨1,20,54,9,48,16⟩, ⟨1,4,7,24,48,16⟩, ⟨1,20,55,25,48,16⟩,
    ⟨1,5,7,40,48,16⟩, ⟨1,21,55,41,48,16⟩, ⟨1,5,6,56,48,16⟩, ⟨1,21,54,57,48,16⟩,
    ⟨1,4,22,12,49,16⟩, ⟨1,20,39,13,49,16⟩, ⟨1,4,23,28,49,16⟩, ⟨1,20,38,29,49,16⟩,
    ⟨1,21,38,44,49,16⟩, ⟨1,5,23,45,49,16⟩, ⟨1,21,39,60,49,16⟩, ⟨1,5,22,61,49,16⟩]
  | 2 => [⟨1,36,2,10,32,17⟩, ⟨1,53,34,11,32,17⟩, ⟨1,53,35,26,32,17⟩, ⟨1,36,3,27,32,17⟩,
    ⟨1,37,2,42,32,17⟩, ⟨1,52,34,43,32,17⟩, ⟨1,52,35,58,32,17⟩, ⟨1,37,3,59,32,17⟩,
    ⟨1,52,50,14,33,17⟩, ⟨1,37,19,15,33,17⟩, ⟨1,37,18,30,33,17⟩, ⟨1,52,51,31,33,17⟩,
    ⟨1,36,19,46,33,17⟩, ⟨1,53,50,47,33,17⟩, ⟨1,53,51,62,33,17⟩, ⟨1,36,18,63,33,17⟩]
  | 3 => [⟨1,52,6,14,48,17⟩, ⟨1,37,54,15,48,17⟩, ⟨1,37,55,30,48,17⟩, ⟨1,52,7,31,48,17⟩,
    ⟨1,36,55,46,48,17⟩, ⟨1,53,7,47,48,17⟩, ⟨1,53,6,62,48,17⟩, ⟨1,36,54,63,48,17⟩,
    ⟨1,36,38,10,49,17⟩, ⟨1,53,23,11,49,17⟩, ⟨1,53,22,26,49,17⟩, ⟨1,36,39,27,49,17⟩,
    ⟨1,37,39,42,49,17⟩, ⟨1,52,22,43,49,17⟩, ⟨1,52,23,58,49,17⟩, ⟨1,37,38,59,49,17⟩]
  | 4 => [⟨1,2,4,8,16,32⟩, ⟨1,34,20,9,16,32⟩, ⟨1,3,4,24,16,32⟩, ⟨1,35,20,25,16,32⟩,
    ⟨1,2,5,40,16,32⟩, ⟨1,34,21,41,16,32⟩, ⟨1,3,5,56,16,32⟩, ⟨1,35,21,57,16,32⟩,
    ⟨1,2,36,10,17,32⟩, ⟨1,34,53,11,17,32⟩, ⟨1,35,53,26,17,32⟩, ⟨1,3,36,27,17,32⟩,
    ⟨1,2,37,42,17,32⟩, ⟨1,34,52,43,17,32⟩, ⟨1,35,52,58,17,32⟩, ⟨1,3,37,59,17,32⟩]
  | 5 => [⟨1,2,6,8,48,32⟩, ⟨1,34,54,9,48,32⟩, ⟨1,3,7,24,48,32⟩, ⟨1,35,55,25,48,32⟩,
    ⟨1,2,7,40,48,32⟩, ⟨1,34,55,41,48,32⟩, ⟨1,3,6,56,48,32⟩, ⟨1,35,54,57,48,32⟩,
    ⟨1,2,38,10,49,32⟩, ⟨1,34,23,11,49,32⟩, ⟨1,35,22,26,49,32⟩, ⟨1,3,39,27,49,32⟩,
    ⟨1,2,39,42,49,32⟩, ⟨1,34,22,43,49,32⟩, ⟨1,35,23,58,49,32⟩, ⟨1,3,38,59,49,32⟩]
  | 6 => [⟨1,18,4,12,16,33⟩, ⟨1,51,20,13,16,33⟩, ⟨1,19,4,28,16,33⟩, ⟨1,50,20,29,16,33⟩,
    ⟨1,51,21,44,16,33⟩, ⟨1,18,5,45,16,33⟩, ⟨1,50,21,60,16,33⟩, ⟨1,19,5,61,16,33⟩,
    ⟨1,50,52,14,17,33⟩, ⟨1,19,37,15,17,33⟩, ⟨1,18,37,30,17,33⟩, ⟨1,51,52,31,17,33⟩,
    ⟨1,19,36,46,17,33⟩, ⟨1,50,53,47,17,33⟩, ⟨1,51,53,62,17,33⟩, ⟨1,18,36,63,17,33⟩]
  | 7 => [⟨1,50,6,14,48,33⟩, ⟨1,19,54,15,48,33⟩, ⟨1,18,55,30,48,33⟩, ⟨1,51,7,31,48,33⟩,
    ⟨1,19,55,46,48,33⟩, ⟨1,50,7,47,48,33⟩, ⟨1,51,6,62,48,33⟩, ⟨1,18,54,63,48,33⟩,
    ⟨1,18,22,12,49,33⟩, ⟨1,51,39,13,49,33⟩, ⟨1,19,23,28,49,33⟩, ⟨1,50,38,29,49,33⟩,
    ⟨1,51,38,44,49,33⟩, ⟨1,18,23,45,49,33⟩, ⟨1,50,39,60,49,33⟩, ⟨1,19,22,61,49,33⟩]
  | 8 => [⟨1,6,4,8,16,48⟩, ⟨1,54,20,9,16,48⟩, ⟨1,7,4,24,16,48⟩, ⟨1,55,20,25,16,48⟩,
    ⟨1,7,5,40,16,48⟩, ⟨1,55,21,41,16,48⟩, ⟨1,6,5,56,16,48⟩, ⟨1,54,21,57,16,48⟩,
    ⟨1,6,52,14,17,48⟩, ⟨1,54,37,15,17,48⟩, ⟨1,55,37,30,17,48⟩, ⟨1,7,52,31,17,48⟩,
    ⟨1,55,36,46,17,48⟩, ⟨1,7,53,47,17,48⟩, ⟨1,6,53,62,17,48⟩, ⟨1,54,36,63,17,48⟩]
  | 9 => [⟨1,6,2,8,32,48⟩, ⟨1,54,34,9,32,48⟩, ⟨1,7,3,24,32,48⟩, ⟨1,55,35,25,32,48⟩,
    ⟨1,7,2,40,32,48⟩, ⟨1,55,34,41,32,48⟩, ⟨1,6,3,56,32,48⟩, ⟨1,54,35,57,32,48⟩,
    ⟨1,6,50,14,33,48⟩, ⟨1,54,19,15,33,48⟩, ⟨1,55,18,30,33,48⟩, ⟨1,7,51,31,33,48⟩,
    ⟨1,55,19,46,33,48⟩, ⟨1,7,50,47,33,48⟩, ⟨1,6,51,62,33,48⟩, ⟨1,54,18,63,33,48⟩]
  | 10 => [⟨1,22,4,12,16,49⟩, ⟨1,39,20,13,16,49⟩, ⟨1,23,4,28,16,49⟩, ⟨1,38,20,29,16,49⟩,
    ⟨1,38,21,44,16,49⟩, ⟨1,23,5,45,16,49⟩, ⟨1,39,21,60,16,49⟩, ⟨1,22,5,61,16,49⟩,
    ⟨1,38,36,10,17,49⟩, ⟨1,23,53,11,17,49⟩, ⟨1,22,53,26,17,49⟩, ⟨1,39,36,27,17,49⟩,
    ⟨1,39,37,42,17,49⟩, ⟨1,22,52,43,17,49⟩, ⟨1,23,52,58,17,49⟩, ⟨1,38,37,59,17,49⟩]
  | 11 => [⟨1,38,2,10,32,49⟩, ⟨1,23,34,11,32,49⟩, ⟨1,22,35,26,32,49⟩, ⟨1,39,3,27,32,49⟩,
    ⟨1,39,2,42,32,49⟩, ⟨1,22,34,43,32,49⟩, ⟨1,23,35,58,32,49⟩, ⟨1,38,3,59,32,49⟩,
    ⟨1,22,18,12,33,49⟩, ⟨1,39,51,13,33,49⟩, ⟨1,23,19,28,33,49⟩, ⟨1,38,50,29,33,49⟩,
    ⟨1,38,51,44,33,49⟩, ⟨1,23,18,45,33,49⟩, ⟨1,39,50,60,33,49⟩, ⟨1,22,19,61,33,49⟩]

private def stabInfoRow : Fin 12 → List (Fin 14 × Fin 12 × Fin 16 × Fin 3)
  | 0 => [(1,4,0,0), (12,0,9,2), (11,4,4,0), (8,1,3,1), (11,0,13,2), (8,0,12,2), (7,0,15,2),
    (8,0,14,2), (2,0,0,2), (11,4,9,0), (12,0,2,2), (9,0,3,2), (7,4,10,0), (10,1,15,1),
    (7,1,12,1), (6,4,15,0)]
  | 1 => [(2,0,0,1), (11,1,9,2), (10,5,4,0), (7,5,5,0), (8,1,13,2), (7,1,12,2), (10,1,15,2),
    (9,5,7,0), (3,1,0,2), (10,5,9,0), (11,1,2,2), (8,1,3,2), (6,5,10,0), (7,0,15,1),
    (8,0,12,1), (9,5,15,0)]
  | 2 => [(2,6,0,0), (9,2,11,2), (7,2,8,2), (10,3,3,1), (12,2,15,2), (11,6,3,0), (7,3,4,1),
    (6,2,12,2), (6,3,8,1), (11,2,3,2), (3,2,0,2), (8,6,13,0), (5,6,10,0), (8,2,6,2),
    (12,2,5,2), (11,3,13,1)]
  | 3 => [(3,2,0,1), (10,3,11,2), (6,3,8,2), (9,7,5,0), (6,7,2,0), (7,3,14,2), (11,3,13,2),
    (12,2,5,1), (5,7,8,0), (10,3,3,2), (4,3,0,2), (9,2,11,1), (11,7,10,0), (10,7,11,0),
    (6,2,12,1), (7,3,4,2)]
  | 4 => [(0,4,0,0), (11,6,1,2), (12,0,4,0), (9,8,3,1), (10,6,5,2), (9,6,4,2), (8,6,7,2),
    (9,6,6,2), (3,0,8,0), (10,6,11,2), (6,6,8,2), (11,8,11,1), (13,6,15,2), (10,0,11,0),
    (6,8,12,1), (5,6,12,2)]
  | 5 => [(3,1,0,0), (12,1,1,0), (9,1,4,0), (8,1,5,0), (9,7,13,2), (6,7,12,2), (9,7,15,2),
    (8,7,14,2), (4,1,8,0), (9,7,3,2), (5,7,0,2), (8,9,11,1), (12,7,7,2), (9,1,11,0),
    (7,9,12,1), (8,7,4,2)]
  | 6 => [(1,4,0,2), (10,2,1,0), (13,4,2,2), (10,4,3,2), (8,2,2,0), (9,10,7,1), (8,10,4,1),
    (7,2,7,0), (5,10,8,1), (12,4,11,2), (4,4,8,2), (9,2,13,0), (4,2,10,0), (7,4,14,2),
    (11,4,13,2), (12,10,13,1)]
  | 7 => [(4,11,0,1), (9,5,11,2), (5,5,8,2), (8,3,5,0), (7,3,2,0), (8,5,14,2), (10,5,13,2),
    (11,11,5,1), (4,5,0,2), (11,3,9,0), (10,5,2,2), (9,5,3,2), (5,3,10,0), (8,11,15,1),
    (7,11,12,1), (8,3,15,0)]
  | 8 => [(1,4,0,1), (10,10,1,2), (11,9,4,0), (8,9,5,0), (9,10,5,2), (8,10,4,2), (9,10,7,2),
    (8,9,7,0), (4,4,8,1), (11,10,11,2), (5,10,8,2), (10,9,13,0), (5,9,10,0), (6,10,14,2),
    (12,10,13,2), (11,4,13,1)]
  | 9 => [(2,8,0,0), (11,8,1,0), (10,8,4,0), (9,8,5,0), (10,11,13,2), (7,11,12,2), (8,11,15,2),
    (7,11,14,2), (5,5,8,1), (10,11,3,2), (4,11,0,2), (7,8,13,0), (6,8,10,0), (9,11,6,2),
    (11,11,5,2), (10,5,13,1)]
  | 10 => [(2,8,0,2), (9,11,1,0), (12,8,2,2), (9,8,3,2), (7,11,2,0), (8,6,7,1), (9,6,4,1),
    (8,11,7,0), (4,11,8,0), (11,8,11,2), (5,8,8,2), (10,6,11,1), (12,11,10,0), (11,11,11,0),
    (5,6,12,1), (6,8,12,2)]
  | 11 => [(3,10,0,0), (8,9,11,2), (6,9,8,2), (9,7,3,1), (11,9,15,2), (10,10,3,0), (8,7,4,1),
    (7,9,12,2), (3,9,0,2), (12,10,9,0), (11,9,2,2), (10,9,3,2), (6,10,10,0), (9,7,15,1),
    (6,7,12,1), (7,10,15,0)]

private lemma stabRow_len (r : Fin 12) : (stabRow r).length = 16 := by fin_cases r <;> rfl
private lemma stabInfoRow_len (r : Fin 12) : (stabInfoRow r).length = 16 := by fin_cases r <;> rfl

private def stabMat (r : Fin 12) (c : Fin 16) : BitMat6 :=
  (stabRow r)[c.1]'(by rw [stabRow_len]; exact c.2)

private def stabInfo (r : Fin 12) (c : Fin 16) : Fin 14 × Fin 12 × Fin 16 × Fin 3 :=
  (stabInfoRow r)[c.1]'(by rw [stabInfoRow_len]; exact c.2)

private def rowBucket (m : BitMat6) : ℕ :=
  match m.r5.1, m.r4.1 / 16 with
  | 16, 2 => 0 | 16, 3 => 1 | 17, 2 => 2 | 17, 3 => 3
  | 32, 1 => 4 | 32, 3 => 5 | 33, 1 => 6 | 33, 3 => 7
  | 48, 1 => 8 | 48, 2 => 9 | 49, 1 => 10 | 49, 2 => 11
  | _, _ => 12

private lemma stabMat_bucket (r : Fin 12) (c : Fin 16) :
    rowBucket (stabMat r c) = r.1 := by
  revert r c; decide

private lemma stabRow_nodup (r : Fin 12) : (stabRow r).Nodup := by
  revert r; decide

private lemma stabMat_injective :
    Function.Injective (fun p : Fin 12 × Fin 16 ↦ stabMat p.1 p.2) := by
  rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ hpq
  dsimp only at hpq
  have hr : r₁ = r₂ := Fin.ext (by
    rw [← stabMat_bucket r₁ c₁, ← stabMat_bucket r₂ c₂, hpq])
  subst hr
  have hc := List.nodup_iff_injective_getElem.mp (stabRow_nodup r₁)
    (a₁ := ⟨c₁.1, by rw [stabRow_len]; exact c₁.2⟩)
    (a₂ := ⟨c₂.1, by rw [stabRow_len]; exact c₂.2⟩) hpq
  exact Prod.ext rfl (Fin.ext (Fin.mk.inj hc))

private lemma stabInfo_step (r : Fin 12) (c : Fin 16) :
    let (d, pr, pc, gi) := stabInfo r c
    if d = 0 then stabMat r c = bitOneMat
    else (stabInfo pr pc).1.1 + 1 = d.1 ∧ stabMat r c = (stabMat pr pc).mul (genBit gi) := by
  revert r c; decide

private lemma exists_pointStab_of_stabMat (r : Fin 12) (c : Fin 16) :
    ∃ g : pointStabE0, matToBit6 g = stabMat r c := by
  have hd : ∀ d : ℕ, ∀ r c, (stabInfo r c).1.1 = d →
      ∃ g : pointStabE0, matToBit6 g = stabMat r c := by
    intro d
    induction d with
    | zero =>
      intro r c hrc
      have hs := stabInfo_step r c
      dsimp only at hs
      have hd0 : (stabInfo r c).1 = 0 := Fin.ext hrc
      simp only [hd0, ↓reduceIte] at hs
      exact ⟨1, matToBit6_one.trans hs.symm⟩
    | succ d ih =>
      intro r c hrc
      have hs := stabInfo_step r c
      dsimp only at hs
      have hne0 : (stabInfo r c).1 ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; omega
      simp only [hne0, ↓reduceIte] at hs
      obtain ⟨hdp, hmul⟩ := hs
      obtain ⟨gp, hgp⟩ := ih (stabInfo r c).2.1 (stabInfo r c).2.2.1
        (Nat.succ_injective (hdp.trans hrc))
      refine ⟨gp * genPt (stabInfo r c).2.2.2, ?_⟩
      rw [matToBit6_mul, hgp, matToBit6_genPt, ← hmul]
  exact hd (stabInfo r c).1.1 r c rfl

private def stabContains (m : BitMat6) : Bool :=
  let b := rowBucket m
  if h : b < 12 then (stabRow ⟨b, h⟩).contains m else false

private lemma mem_range_stabMat_of_stabContains {m : BitMat6} (hm : stabContains m = true) :
    ∃ p : Fin 12 × Fin 16, stabMat p.1 p.2 = m := by
  by_cases h : rowBucket m < 12
  · simp only [stabContains, h, ↓reduceDIte, List.contains_iff_mem, List.mem_iff_getElem] at hm
    obtain ⟨i, hi, him⟩ := hm
    exact ⟨(⟨rowBucket m, h⟩, ⟨i, by rwa [stabRow_len] at hi⟩), him⟩
  · simp only [stabContains, h, ↓reduceDIte] at hm
    exact absurd hm Bool.false_ne_true

private def pi1List : List (Fin 64) := [16, 17, 32, 33, 48, 49]

private def piOff1List (x : Fin 64) : List (Fin 64) :=
  (List.finRange 64).filter fun z ↦ z ≠ 0 && !pairRelBit6 1 z && pairRelBit6 x z

private def commonPiList (a b : Fin 64) : List (Fin 64) :=
  (List.finRange 64).filter fun z ↦ z ≠ 0 && pairRelBit6 a z && pairRelBit6 b z

private lemma mem_pi1List_of_pairRel (x : Fin 64) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hrel : pairRelBit6 1 x = true) : x ∈ pi1List := by
  revert x hx0 hx1 hrel; decide

private lemma exhaust_check :
    pi1List.all (fun y4 ↦
      (pi1List.filter (fun y5 ↦ y5 ≠ y4 && y5 ≠ bitAdd6 1 y4)).all (fun y5 ↦
        (piOff1List y5).all (fun y1 ↦
          (piOff1List y4).all (fun y2 ↦
            pairRelBit6 y1 y2 ||
              (commonPiList y1 y2).all (fun y3 ↦
                stabContains ⟨1, y1, y2, y3, y4, y5⟩))))) = true := by
  decide

private lemma mem_stab_of_pointStab (g : pointStabE0) :
    ∃ p : Fin 12 × Fin 16, stabMat p.1 p.2 = matToBit6 g := by
  let y : Fin 6 → Fin 64 := fun i ↦ vec6Equiv (g.1.1.1 i)
  have hy_row : ∀ i : Fin 6, g.1.1.1 i = Pi.single i 1 ᵥ* g.1.1.1 := fun i ↦ by
    change g.1.1.1.row i = Pi.single i 1 ᵥ* g.1.1.1
    exact (Matrix.single_one_vecMul i g.1.1.1).symm
  have hy_row_eq : ∀ i : Fin 6, g.1.1.1 i = rowEquiv g.1.1 (Pi.single i 1) := fun i ↦ by
    rw [rowEquiv_apply]; exact hy_row i
  have hy0 : y 0 = 1 := by
    have he0 : (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) = e0Vec6 := by decide
    have hfix : g.1.1.1 0 = e0Vec6 := by
      rw [hy_row 0, he0]; exact g.2
    simp only [y, hfix]; decide
  have hy_ne0 : ∀ i : Fin 6, y i ≠ 0 := fun i h ↦ by
    have h0 : g.1.1.1 i = 0 := (vec6Equiv_eq_zero_iff _).mp h
    rw [hy_row_eq] at h0
    have hs : (Pi.single i (1 : ZMod 2) : Fin 6 → ZMod 2) = 0 :=
      (rowEquiv g.1.1).injective (by simpa using h0)
    have := congrFun hs i; simp at this
  have hy_inj : Function.Injective y := fun i j hij ↦ by
    have hij' : g.1.1.1 i = g.1.1.1 j := vec6Equiv.injective hij
    rw [hy_row_eq, hy_row_eq] at hij'
    have hs := (rowEquiv g.1.1).injective hij'
    by_contra hne; have := congrFun hs i; simp [hne] at this
  have hy_rel : ∀ i j : Fin 6,
      pairRelBit6 (y i) (y j) = pairRelBit6 (vec6Equiv (Pi.single i 1))
        (vec6Equiv (Pi.single j 1)) := fun i j ↦ by
    apply Bool.eq_iff_iff.mpr
    dsimp only [y]; rw [hy_row i, hy_row j]
    simp only [pairRelBit6_iff]
    exact preserves_pairRel_of_mem_stabilizerGL g.1.2 (Pi.single i 1) (Pi.single j 1)
  have hy4_mem : y 4 ∈ pi1List := mem_pi1List_of_pairRel (y 4) (hy_ne0 4)
    (fun h ↦ by have := hy_inj (h.trans hy0.symm); simp at this)
    (by rw [← hy0, hy_rel 0 4]; decide)
  have hy5_mem : y 5 ∈ pi1List := mem_pi1List_of_pairRel (y 5) (hy_ne0 5)
    (fun h ↦ by have := hy_inj (h.trans hy0.symm); simp at this)
    (by rw [← hy0, hy_rel 0 5]; decide)
  have hy5_ne4 : y 5 ≠ y 4 := fun h ↦ by have := hy_inj h; simp at this
  have hy5_ne_add : y 5 ≠ bitAdd6 1 (y 4) := fun h ↦ by
    have h1 : (1 : Fin 64) = y 0 := hy0.symm
    rw [h1] at h
    have hadd : g.1.1.1 5 = g.1.1.1 0 + g.1.1.1 4 := by
      apply vec6Equiv.injective; simpa [y, vec6Equiv_add] using h
    rw [hy_row_eq, hy_row_eq, hy_row_eq, ← map_add] at hadd
    have hs := (rowEquiv g.1.1).injective hadd
    have := congrFun hs 5; simp at this
  have hy1_mem : y 1 ∈ piOff1List (y 5) := by
    simp only [piOff1List, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, ne_eq]
    refine ⟨⟨hy_ne0 1, ?_⟩, ?_⟩
    · rw [← hy0, hy_rel 0 1]; decide
    · rw [hy_rel 5 1]; decide
  have hy2_mem : y 2 ∈ piOff1List (y 4) := by
    simp only [piOff1List, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, ne_eq]
    refine ⟨⟨hy_ne0 2, ?_⟩, ?_⟩
    · rw [← hy0, hy_rel 0 2]; decide
    · rw [hy_rel 4 2]; decide
  have hy12_false : pairRelBit6 (y 1) (y 2) = false := by rw [hy_rel 1 2]; decide
  have hy3_mem : y 3 ∈ commonPiList (y 1) (y 2) := by
    simp only [commonPiList, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq, ne_eq]
    refine ⟨⟨hy_ne0 3, ?_⟩, ?_⟩
    · rw [hy_rel 1 3]; decide
    · rw [hy_rel 2 3]; decide
  have hex := List.all_eq_true.mp exhaust_check (y 4) hy4_mem
  have hy5_filt : y 5 ∈ pi1List.filter (fun z ↦ z ≠ y 4 && z ≠ bitAdd6 1 (y 4)) :=
    List.mem_filter.mpr ⟨hy5_mem, by simp [hy5_ne4, hy5_ne_add]⟩
  have hex5 := List.all_eq_true.mp hex (y 5) hy5_filt
  have hex1 := List.all_eq_true.mp hex5 (y 1) hy1_mem
  have hex2 := List.all_eq_true.mp hex1 (y 2) hy2_mem
  rw [hy12_false, Bool.false_or] at hex2
  have hex3 := List.all_eq_true.mp hex2 (y 3) hy3_mem
  have hmat : matToBit6 g = ⟨1, y 1, y 2, y 3, y 4, y 5⟩ := by
    apply BitMat6.toFun_inj; ext i; fin_cases i <;> simp [matToBit6, y, hy0]
  rw [hmat]
  exact mem_range_stabMat_of_stabContains hex3

private lemma natCard_pointStabE0 : Nat.card pointStabE0 = 192 := by
  have heq : pointStabE0 ≃ Fin 12 × Fin 16 :=
    { toFun := fun g ↦ (mem_stab_of_pointStab g).choose
      invFun := fun p ↦ (exists_pointStab_of_stabMat p.1 p.2).choose
      left_inv := fun g ↦ matToBit6_injective
        ((exists_pointStab_of_stabMat _ _).choose_spec.trans
          (mem_stab_of_pointStab g).choose_spec)
      right_inv := fun p ↦ stabMat_injective
        ((mem_stab_of_pointStab _).choose_spec.trans
          (exists_pointStab_of_stabMat p.1 p.2).choose_spec) }
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- The stabilizer of `splitCayleyGraph` in $\mathrm{GL}(6, 2)$ has order `12096` ($|G_2(2)|$). -/
theorem natCard_stabilizerGL_splitCayleyGraph :
    Nat.card (stabilizerGL splitCayleyGraph) = 12096 := by
  let e0Pt := lineVertex (ZMod 2) e0Vec6_ne_zero
  have hfix : ∀ g : stabilizerGL splitCayleyGraph,
      mapVertex (rowEquiv g.1) e0Pt = e0Pt ↔ g ∈ pointStabE0 := fun g ↦ by
    refine ⟨fun h ↦ ?_, fun hg ↦ ?_⟩
    · have hm : rowEquiv g.1 e0Vec6 ∈ e0Pt.1 := by
        rw [← h, coe_mapVertex, coe_lineVertex]
        exact Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
      rw [coe_lineVertex, mem_span_singleton_zmod_two] at hm
      exact hm.resolve_left fun h0 ↦ e0Vec6_ne_zero ((rowEquiv g.1).injective (by simpa using h0))
    · apply Subtype.ext
      rw [coe_mapVertex, coe_lineVertex, Submodule.map_span, Set.image_singleton,
        LinearEquiv.coe_coe, rowEquiv_apply, hg]
  have hrep : ∀ X : Vertex (ZMod 2) (Fin 6 → ZMod 2),
      ∃ u : stabilizerGL splitCayleyGraph, mapVertex (rowEquiv u.1) e0Pt = X := fun X ↦ by
    obtain ⟨e, he0, -, -, heimg, -⟩ := exists_g2_vertex_equiv X
    obtain ⟨u, hu, -⟩ := linearEquiv_iff_exists_rowEquiv e
    refine ⟨⟨u, mem_stabilizerGL_iff.mpr (hu ▸ heimg)⟩, ?_⟩
    simpa [hu] using he0
  let rep : Vertex (ZMod 2) (Fin 6 → ZMod 2) → stabilizerGL splitCayleyGraph :=
    fun X ↦ (hrep X).choose
  have hrep_spec : ∀ X, mapVertex (rowEquiv (rep X).1) e0Pt = X :=
    fun X ↦ (hrep X).choose_spec
  have hmap_mul : ∀ (a b : stabilizerGL splitCayleyGraph) (X : Vertex (ZMod 2) (Fin 6 → ZMod 2)),
      mapVertex (rowEquiv (a * b).1) X =
        mapVertex (rowEquiv b.1) (mapVertex (rowEquiv a.1) X) := fun a b X ↦ by
    apply Subtype.ext; ext z
    simp [coe_mapVertex, ← Matrix.vecMul_vecMul]
  have hmap_inv : ∀ (a : stabilizerGL splitCayleyGraph) (X : Vertex (ZMod 2) (Fin 6 → ZMod 2)),
      mapVertex (rowEquiv (a⁻¹).1) (mapVertex (rowEquiv a.1) X) = X := fun a X ↦ by
    rw [← hmap_mul a a⁻¹ X, mul_inv_cancel]
    apply Subtype.ext; simp [coe_mapVertex, rowEquiv_one]
  let φ : stabilizerGL splitCayleyGraph ≃
      Vertex (ZMod 2) (Fin 6 → ZMod 2) × pointStabE0 :=
    { toFun := fun g ↦
        let X := mapVertex (rowEquiv g.1) e0Pt
        (X, ⟨g * (rep X)⁻¹, (hfix (g * (rep X)⁻¹)).mp (by
          rw [hmap_mul g (rep X)⁻¹ e0Pt]
          have hXg : mapVertex (rowEquiv g.1) e0Pt = mapVertex (rowEquiv (rep X).1) e0Pt :=
            (hrep_spec X).symm
          rw [hXg]
          exact hmap_inv (rep X) e0Pt)⟩)
      invFun := fun p ↦ p.2.1 * rep p.1
      left_inv := fun g ↦ by simp
      right_inv := fun p ↦ by
        rcases p with ⟨X, h⟩
        have hX : mapVertex (rowEquiv (h.1 * rep X).1) e0Pt = X := by
          rw [hmap_mul, (hfix h.1).mpr h.2, hrep_spec X]
        ext1
        · exact hX
        · apply Subtype.ext; dsimp only; rw [hX, mul_inv_cancel_right] }
  rw [Nat.card_congr φ, Nat.card_prod, natCard_vertex, ZMod.card, Module.finrank_fin_fun,
    natCard_pointStabE0]
  have hq : qBinom 2 6 1 = 63 := by decide
  rw [hq]

/-- The stabilizer of `splitCayleyGraph` in $\mathrm{PGL}(6, 2)$ has order `12096`
($|G_2(2)|$). -/
theorem natCard_stabilizerPGL_splitCayleyGraph :
    Nat.card (stabilizerPGL splitCayleyGraph) = 12096 :=
  (natCard_stabilizerPGL splitCayleyGraph).trans natCard_stabilizerGL_splitCayleyGraph

end G2StabilizerOrder

end Papers.arxiv_2405_13230
