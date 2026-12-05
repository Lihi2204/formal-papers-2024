module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Chen, Stefanie Gerke, Gregory Gutin,
   Hui Lei, Heis Parker-Cox, Yacong Zhou, "On the $k$-anti-traceability Conjecture",
   arXiv:2403.19312, https://arxiv.org/abs/2403.19312v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.AntiTraceable
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Tactic.FinCases

/-!
# Extremal Constructions, the Exceptional Graph $T_4$, and Minimum Total Degree Bounds

This module formalizes the foundational constructions, examples, and degree observations from
Bin Chen, Stefanie Gerke, Gregory Gutin, Hui Lei, Heis Parker-Cox, and Yacong Zhou,
*On the $k$-anti-traceability Conjecture* (`arXiv:2403.19312v1`):

1. **The exceptional $4$-vertex oriented graph $T_4$**:
   `graphT4 : Digraph (Fin 4)` with source `0` dominating `{1, 2, 3}`, non-adjacent middle
   vertices `1` and `2` each dominating sink `3`, together with proofs that `graphT4` is oriented,
   `3`-anti-traceable, anti-traceable (`[1, 0, 3, 2]`), has no Hamiltonian anti-directed cycle,
   and is isomorphic to the extended transitive tournament `T[I_1, I_2, I_3]` with part sizes
   `1, 2, 1`.
2. **Independent-set and tournament join construction**:
   `indepSetTournamentJoin r m T : Digraph (Fin r ⊕ Fin m)` joining an independent set of size `r`
   and a digraph `T` on `Fin m` with all arcs directed from `Fin m` to `Fin r`, together with
   orientation, non-adjacency on `Fin r`, and exact independence number `r` of its underlying
   simple graph when `T` is a tournament (`1 ≤ m`) or `m = 0`.
3. **Minimum total degree lower bound for $k$-anti-traceable oriented graphs**:
   `minTotalDegree_ge_of_isKAntiTraceable` proving that every $k$-anti-traceable oriented graph on
   `V` (`2 ≤ k`) has minimum total degree at least `Fintype.card V + 1 - k`.

All proofs rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_19312.graphT4`
- `Papers.arxiv_2403_19312.isOriented_graphT4`
- `Papers.arxiv_2403_19312.isKAntiTraceable_graphT4_three`
- `Papers.arxiv_2403_19312.isAntiTraceable_graphT4`
- `Papers.arxiv_2403_19312.not_hasAntiDirectedHamiltonCycle_graphT4`
- `Papers.arxiv_2403_19312.iso_compose_graphT4`
- `Papers.arxiv_2403_19312.indepSetTournamentJoin`
- `Papers.arxiv_2403_19312.isOriented_indepSetTournamentJoin`
- `Papers.arxiv_2403_19312.indepSetTournamentJoin_no_adj_left`
- `Papers.arxiv_2403_19312.indepSetTournamentJoin_independent_left`
- `Papers.arxiv_2403_19312.indepNum_indepSetTournamentJoin`
- `Papers.arxiv_2403_19312.minTotalDegree_ge_of_isKAntiTraceable`

## Source correspondence

- `main.tex:136–158` (`Observation obs:order4`, `Figure fig:t4`): `graphT4`,
  `isOriented_graphT4`, `iso_compose_graphT4`, `isKAntiTraceable_graphT4_three`,
  `isAntiTraceable_graphT4`, `not_hasAntiDirectedHamiltonCycle_graphT4`.
- `main.tex:78–80` (independent-set and tournament join family): `indepSetTournamentJoin`,
  `isOriented_indepSetTournamentJoin`, `indepSetTournamentJoin_no_adj_left`,
  `indepSetTournamentJoin_independent_left`, `indepNum_indepSetTournamentJoin`.
- `main.tex:297` (minimum total degree bound for $k$-anti-traceable oriented graphs):
  `card_add_one_le_minTotalDegree_add_of_isKAntiTraceable`,
  `minTotalDegree_ge_of_isKAntiTraceable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_19312

open Finset Digraph

/-! ### Section 1: The 4-Vertex Oriented Graph $T_4$ -/

/-- The 4-vertex oriented graph $T_4$, where vertex `0` dominates `1`, `2`, and `3`, while `1` and
`2` each dominate `3`, with no arc between `1` and `2`. -/
def graphT4 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)

/-- Definitional unfolding of `graphT4`. -/
theorem graphT4_def :
    graphT4 =
      ⟨fun u v ↦ (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)⟩ := by
  rfl

/-- Adjacency characterization for `graphT4`. -/
@[simp, grind =] theorem graphT4_adj (u v : Fin 4) :
    graphT4.Adj u v ↔ (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3) := by
  rfl

/-- Decidability of adjacency in `graphT4`. -/
instance instDecidableRelGraphT4Adj : DecidableRel graphT4.Adj := fun u v ↦
  decidable_of_iff _ (graphT4_adj u v).symm

/-- The digraph `graphT4` is an oriented (asymmetric) graph. -/
theorem isOriented_graphT4 : graphT4.IsOriented := by
  intro u v huv hvu
  rw [graphT4_adj] at huv hvu
  fin_cases u <;> fin_cases v <;> simp_all

/-- The oriented graph `graphT4` is isomorphic to the extended transitive tournament composition
`T[I_1, I_2, I_3]` with independent-set part sizes `1, 2, 1`. -/
theorem iso_compose_graphT4 :
    Nonempty (graphT4.Iso ((ofLinearOrder (inferInstance : LinearOrder (Fin 3))).compose
      fun i : Fin 3 ↦ (⊥ : Digraph (Fin (if i = 1 then 2 else 1))))) := by
  let α : Fin 3 → Type := fun i ↦ Fin (if i = 1 then 2 else 1)
  let toFun : Fin 4 → Σ i : Fin 3, α i
    | 0 => ⟨0, ⟨0, by decide⟩⟩
    | 1 => ⟨1, ⟨0, by decide⟩⟩
    | 2 => ⟨1, ⟨1, by decide⟩⟩
    | 3 => ⟨2, ⟨0, by decide⟩⟩
  let invFun : (Σ i : Fin 3, α i) → Fin 4
    | ⟨0, _⟩ => 0
    | ⟨1, ⟨0, _⟩⟩ => 1
    | ⟨1, ⟨1, _⟩⟩ => 2
    | ⟨2, _⟩ => 3
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun u ↦ by fin_cases u <;> rfl
    right_inv := by
      rintro ⟨i, x⟩
      fin_cases i <;> fin_cases x <;> rfl
    map_rel_iff' := by
      intro u v
      fin_cases u <;> fin_cases v <;>
        simp [toFun, compose_def, ofLinearOrder_adj] }⟩

/-- The oriented graph `graphT4` is `3`-anti-traceable. -/
theorem isKAntiTraceable_graphT4_three : graphT4.IsKAntiTraceable 3 := by
  refine ⟨by decide, fun S hS ↦ ?_⟩
  have hcompl : #(univ \ S) = 1 := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS]
  obtain ⟨x, hx⟩ := card_eq_one.mp hcompl
  have hS_eq : S = univ.erase x := by
    ext y
    have hmem : y ∈ univ \ S ↔ y = x := by rw [hx, mem_singleton]
    simp only [mem_sdiff, mem_univ, true_and] at hmem
    simp only [mem_erase, mem_univ, and_true]
    exact ⟨fun hy hyx ↦ hmem.mpr hyx hy, fun hyx ↦ Decidable.byContradiction (hyx ∘ hmem.mp)⟩
  subst hS_eq
  rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath]
  have hcard : Fintype.card ((univ.erase x : Finset (Fin 4)) : Set (Fin 4)) = 3 :=
    (Fintype.card_coe (univ.erase x)).trans (by
      rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin])
  rw [hcard]
  fin_cases x
  · refine ⟨[⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩],
      ⟨by simp, by decide, true, ?_⟩, rfl⟩
    simp [induce_adj]
  · refine ⟨[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩],
      ⟨by simp, by decide, true, ?_⟩, rfl⟩
    simp [induce_adj]
  · refine ⟨[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩],
      ⟨by simp, by decide, true, ?_⟩, rfl⟩
    simp [induce_adj]
  · refine ⟨[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩],
      ⟨by simp, by decide, false, ?_⟩, rfl⟩
    simp [induce_adj]

/-- The oriented graph `graphT4` is anti-traceable, witnessed by the Hamiltonian anti-directed
path `[1, 0, 3, 2]` (`0 → 1`, `0 → 3`, `2 → 3`). -/
theorem isAntiTraceable_graphT4 : graphT4.IsAntiTraceable := by
  rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath]
  refine ⟨[1, 0, 3, 2], ⟨by simp, by decide, false, ?_⟩, by decide⟩
  simp [graphT4_adj]

private lemma outDegree_graphT4_one : graphT4.outDegree 1 = 1 := by
  rw [outDegree_eq_card_filter]
  have h : (univ.filter fun w : Fin 4 ↦ graphT4.Adj 1 w) = {3} := by
    ext w; fin_cases w <;> simp [graphT4_adj]
  rw [h, card_singleton]

private lemma inDegree_graphT4_one : graphT4.inDegree 1 = 1 := by
  rw [inDegree_eq_card_filter]
  have h : (univ.filter fun u : Fin 4 ↦ graphT4.Adj u 1) = {0} := by
    ext u; fin_cases u <;> simp [graphT4_adj]
  rw [h, card_singleton]

/-- The oriented graph `graphT4` has no Hamiltonian anti-directed cycle, because vertex `1` has
both out-degree `1` and in-degree `1`. -/
theorem not_hasAntiDirectedHamiltonCycle_graphT4 : ¬ graphT4.HasAntiDirectedHamiltonCycle := by
  intro hcyc
  have hdeg := hcyc.two_le_outDegree_or_inDegree 1
  rw [outDegree_graphT4_one, inDegree_graphT4_one] at hdeg
  omega

/-! ### Section 2: Independent-Set and Tournament Join Construction -/

/-- The oriented join `indepSetTournamentJoin r m T` on `Fin r ⊕ Fin m`, where `Fin r` forms an
independent set, `Fin m` induces `T`, and every vertex `Sum.inr y` in `Fin m` dominates every
vertex `Sum.inl x` in `Fin r`. -/
def indepSetTournamentJoin (r m : ℕ) (T : Digraph (Fin m)) : Digraph (Fin r ⊕ Fin m) where
  Adj u v :=
    match u, v with
    | .inr _, .inl _ => True
    | .inr y₁, .inr y₂ => T.Adj y₁ y₂
    | .inl _, _ => False

/-- Definitional unfolding of `indepSetTournamentJoin`. -/
theorem indepSetTournamentJoin_def (r m : ℕ) (T : Digraph (Fin m)) :
    indepSetTournamentJoin r m T =
      ⟨fun u v ↦
        match u, v with
        | .inr _, .inl _ => True
        | .inr y₁, .inr y₂ => T.Adj y₁ y₂
        | .inl _, _ => False⟩ := by
  rfl

/-- Adjacency characterization for `indepSetTournamentJoin r m T`. -/
@[grind =] theorem indepSetTournamentJoin_adj (r m : ℕ) (T : Digraph (Fin m))
    (u v : Fin r ⊕ Fin m) :
    (indepSetTournamentJoin r m T).Adj u v ↔
      (∃ y : Fin m, ∃ x : Fin r, u = .inr y ∧ v = .inl x) ∨
        (∃ y₁ y₂ : Fin m, u = .inr y₁ ∧ v = .inr y₂ ∧ T.Adj y₁ y₂) := by
  rcases u with x | y <;> rcases v with x' | y'
  · simp [indepSetTournamentJoin_def]
  · simp [indepSetTournamentJoin_def]
  · simp [indepSetTournamentJoin_def]
  · simp [indepSetTournamentJoin_def]

/-- No arc in `indepSetTournamentJoin r m T` starts in the `Fin r` summand. -/
@[simp, grind =] theorem indepSetTournamentJoin_adj_inl_left_iff (r m : ℕ) (T : Digraph (Fin m))
    (x : Fin r) (v : Fin r ⊕ Fin m) :
    (indepSetTournamentJoin r m T).Adj (.inl x) v ↔ False := by
  rw [indepSetTournamentJoin_def]

/-- No arc in `indepSetTournamentJoin r m T` starts at `Sum.inl x`. -/
theorem indepSetTournamentJoin_adj_inl_left (r m : ℕ) (T : Digraph (Fin m))
    (x : Fin r) (v : Fin r ⊕ Fin m) :
    ¬ (indepSetTournamentJoin r m T).Adj (.inl x) v := by
  simp

/-- Every vertex in `Fin m` dominates every vertex in `Fin r` in
`indepSetTournamentJoin r m T`. -/
@[simp, grind =] theorem indepSetTournamentJoin_adj_inr_inl_iff (r m : ℕ) (T : Digraph (Fin m))
    (y : Fin m) (x : Fin r) :
    (indepSetTournamentJoin r m T).Adj (.inr y) (.inl x) ↔ True := by
  rw [indepSetTournamentJoin_def]

/-- Every `Sum.inr y` has an arc to every `Sum.inl x` in `indepSetTournamentJoin r m T`. -/
theorem indepSetTournamentJoin_adj_inr_inl (r m : ℕ) (T : Digraph (Fin m))
    (y : Fin m) (x : Fin r) :
    (indepSetTournamentJoin r m T).Adj (.inr y) (.inl x) := by
  simp

/-- Internal adjacency on the `Fin m` summand of `indepSetTournamentJoin r m T` agrees with
`T`. -/
@[simp, grind =] theorem indepSetTournamentJoin_adj_inr_inr (r m : ℕ) (T : Digraph (Fin m))
    (y₁ y₂ : Fin m) :
    (indepSetTournamentJoin r m T).Adj (.inr y₁) (.inr y₂) ↔ T.Adj y₁ y₂ := by
  rfl

/-- Decidability of adjacency in `indepSetTournamentJoin r m T` from `[DecidableRel T.Adj]`. -/
instance instDecidableRelIndepSetTournamentJoinAdj (r m : ℕ) (T : Digraph (Fin m))
    [DecidableRel T.Adj] : DecidableRel (indepSetTournamentJoin r m T).Adj := fun u v ↦
  match u, v with
  | .inl x, v => isFalse (indepSetTournamentJoin_adj_inl_left r m T x v)
  | .inr y, .inl x => isTrue (indepSetTournamentJoin_adj_inr_inl r m T y x)
  | .inr y₁, .inr y₂ => decidable_of_iff (T.Adj y₁ y₂)
      (indepSetTournamentJoin_adj_inr_inr r m T y₁ y₂).symm

/-- If `T` is oriented, then `indepSetTournamentJoin r m T` is oriented. -/
theorem isOriented_indepSetTournamentJoin {r m : ℕ} {T : Digraph (Fin m)} (hT : T.IsOriented) :
    (indepSetTournamentJoin r m T).IsOriented := by
  rintro (x₁ | y₁) (x₂ | y₂) h₁ h₂
  · exact indepSetTournamentJoin_adj_inl_left r m T x₁ (.inl x₂) h₁
  · exact indepSetTournamentJoin_adj_inl_left r m T x₁ (.inr y₂) h₁
  · exact indepSetTournamentJoin_adj_inl_left r m T x₂ (.inr y₁) h₂
  · rw [indepSetTournamentJoin_adj_inr_inr] at h₁ h₂
    exact hT h₁ h₂

/-- No two vertices in the `Fin r` part of `indepSetTournamentJoin r m T` are adjacent in either
direction. -/
theorem indepSetTournamentJoin_no_adj_left (r m : ℕ) (T : Digraph (Fin m)) (x₁ x₂ : Fin r) :
    ¬ (indepSetTournamentJoin r m T).Adj (.inl x₁) (.inl x₂) ∧
      ¬ (indepSetTournamentJoin r m T).Adj (.inl x₂) (.inl x₁) :=
  ⟨indepSetTournamentJoin_adj_inl_left r m T x₁ (.inl x₂),
    indepSetTournamentJoin_adj_inl_left r m T x₂ (.inl x₁)⟩

/-- The left summand `Sum.inl '' Set.univ` is an independent set of cardinality `r` in the
underlying simple graph of `indepSetTournamentJoin r m T`. -/
theorem indepSetTournamentJoin_independent_left (r m : ℕ) (T : Digraph (Fin m)) :
    (indepSetTournamentJoin r m T).toSimpleGraphInclusive.IsIndepSet
        (Sum.inl '' (Set.univ : Set (Fin r))) ∧
      (Sum.inl '' (Set.univ : Set (Fin r)) : Set (Fin r ⊕ Fin m)).ncard = r := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x₁, -, rfl⟩ _ ⟨x₂, -, rfl⟩ _ hadj
    rw [toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h1 | h2
    · exact indepSetTournamentJoin_adj_inl_left r m T x₁ (.inl x₂) h1
    · exact indepSetTournamentJoin_adj_inl_left r m T x₂ (.inl x₁) h2
  · rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]

/-- When `T` is a tournament and `1 ≤ r`, the underlying simple graph of
`indepSetTournamentJoin r m T` has independence number `r`. -/
theorem indepNum_indepSetTournamentJoin {r m : ℕ} (hr : 1 ≤ r) {T : Digraph (Fin m)}
    (hT : T.IsTournament) :
    (indepSetTournamentJoin r m T).toSimpleGraphInclusive.indepNum = r := by
  let G := (indepSetTournamentJoin r m T).toSimpleGraphInclusive
  let X : Finset (Fin r ⊕ Fin m) := univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hX_coe : (X : Set (Fin r ⊕ Fin m)) = Sum.inl '' (Set.univ : Set (Fin r)) := by
    ext v; simp [X]
  have hX_indep : G.IsIndepSet (X : Set (Fin r ⊕ Fin m)) := by
    rw [hX_coe]; exact (indepSetTournamentJoin_independent_left r m T).1
  have hX_card : #X = r := by simp [X]
  refine G.maximumIndepSet_card_eq_indepNum X ⟨hX_indep, fun S hS ↦ ?_⟩ |>.symm.trans hX_card
  by_cases hYr : ∃ y : Fin m, Sum.inr y ∈ S
  · obtain ⟨y, hy⟩ := hYr
    have hsub : S ⊆ {Sum.inr y} := by
      intro v hv
      rw [mem_singleton]
      by_contra hne
      have hne' : Sum.inr y ≠ v := Ne.symm hne
      have hadj : G.Adj v (Sum.inr y) := by
        rw [SimpleGraph.adj_comm]
        refine ⟨hne', ?_⟩
        cases v with
        | inl x => exact .inl (indepSetTournamentJoin_adj_inr_inl r m T y x)
        | inr y' =>
          have hyy' : y ≠ y' := fun heq ↦ hne (congrArg Sum.inr heq.symm)
          rcases hT.adj_or_adj hyy' with h1 | h2
          · exact .inl ((indepSetTournamentJoin_adj_inr_inr r m T y y').mpr h1)
          · exact .inr ((indepSetTournamentJoin_adj_inr_inr r m T y' y).mpr h2)
      exact hS hv hy hne hadj
    exact (card_le_card hsub).trans (by rw [card_singleton, hX_card]; exact hr)
  · push Not at hYr
    have hsub : S ⊆ X := by
      intro v hv
      cases v with
      | inl x => simp [X]
      | inr y => exact (hYr y hv).elim
    exact card_le_card hsub

/-! ### Section 3: Minimum Total Degree of $k$-Anti-Traceable Oriented Graphs -/

/-- Every `k`-anti-traceable oriented graph (`2 ≤ k`) has minimum total degree at least
`Fintype.card V + 1 - k` (in additive form: `Fintype.card V + 1 ≤ D.minTotalDegree + k`). -/
theorem card_add_one_le_minTotalDegree_add_of_isKAntiTraceable {V : Type*} [Fintype V]
    {D : Digraph V} {k : ℕ} (hk : 2 ≤ k) (hO : D.IsOriented) (hK : D.IsKAntiTraceable k) :
    Fintype.card V + 1 ≤ D.minTotalDegree + k := by
  classical
  have hcard : k ≤ Fintype.card V := hK.1
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  suffices hforall : ∀ v : V, Fintype.card V + 1 - k ≤ D.totalDegree v by
    have hmin : Fintype.card V + 1 - k ≤ D.minTotalDegree := le_minTotalDegree_iff.mpr hforall
    omega
  intro v
  by_contra hlt
  push Not at hlt
  let outF : Finset V := univ.filter fun u ↦ D.Adj v u
  let inF : Finset V := univ.filter fun u ↦ D.Adj u v
  let nbrs : Finset V := outF ∪ inF
  let nonNbrs : Finset V := (univ.erase v).filter fun u ↦ ¬ D.Adj v u ∧ ¬ D.Adj u v
  have hdisj : Disjoint outF inF :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hO.not_adj_symm h1 h2
  have hdeg : D.totalDegree v = #nbrs := by
    rw [totalDegree_def, outDegree_eq_card_filter, inDegree_eq_card_filter,
      card_union_of_disjoint hdisj]
  have hv_not_nbr : v ∉ nbrs := by
    simp only [nbrs, outF, inF, mem_union, mem_filter, mem_univ, true_and, not_or]
    exact ⟨hO.isLoopless.not_adj_self v, hO.isLoopless.not_adj_self v⟩
  have hpart : nonNbrs ∪ nbrs = univ.erase v := by
    ext u
    simp only [nonNbrs, nbrs, outF, inF, mem_union, mem_filter, mem_erase, mem_univ, true_and]
    by_cases huv : u = v
    · subst huv
      have hl : ¬ D.Adj u u := hO.isLoopless.not_adj_self u
      tauto
    · tauto
  have hdisj_part : Disjoint nonNbrs nbrs := by
    refine Finset.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    simp only [nonNbrs, mem_filter] at hu1
    simp only [nbrs, outF, inF, mem_union, mem_filter, mem_univ, true_and] at hu2
    rcases hu2 with h1 | h2
    · exact hu1.2.1 h1
    · exact hu1.2.2 h2
  have hsum : #nonNbrs + #nbrs = Fintype.card V - 1 := by
    rw [← card_union_of_disjoint hdisj_part, hpart, card_erase_of_mem (mem_univ v), card_univ]
  have hnonNbrs_ge : k - 1 ≤ #nonNbrs := by omega
  obtain ⟨U, hU_sub, hU_card⟩ := exists_subset_card_eq hnonNbrs_ge
  have hvU : v ∉ U := fun hv ↦ (mem_erase.mp (mem_filter.mp (hU_sub hv)).1).1 rfl
  let S : Finset V := insert v U
  have hS_card : #S = k := by
    rw [card_insert_of_notMem hvU, hU_card]
    omega
  have hat := hK.2 S hS_card
  rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath] at hat
  obtain ⟨P, hP, hlen⟩ := hat
  have hS_fintype : Fintype.card (S : Set V) = k :=
    (Fintype.card_coe S).trans hS_card
  have hlen_eq : P.length = k := hlen.trans hS_fintype
  let v' : (S : Set V) := ⟨v, mem_coe.mpr (mem_insert_self v U)⟩
  have hv'_mem : v' ∈ P := by
    by_contra hnot
    have hsubP : P.toFinset ⊆ univ.erase v' := fun x hx ↦
      mem_erase.mpr ⟨fun hxv ↦ hnot (hxv ▸ List.mem_toFinset.mp hx), mem_univ x⟩
    have hcardP : #P.toFinset ≤ #(univ.erase v') := card_le_card hsubP
    rw [List.toFinset_card_of_nodup hP.nodup, hlen_eq, card_erase_of_mem (mem_univ v'),
      card_univ, hS_fintype] at hcardP
    omega
  have hiso : ∀ y : (S : Set V), ¬ (D.induce (S : Set V)).Adj v' y ∧
      ¬ (D.induce (S : Set V)).Adj y v' := by
    intro y
    rw [induce_adj, induce_adj]
    rcases mem_insert.mp (mem_coe.mp y.2) with hy_eq | hyU
    · rw [hy_eq]
      exact ⟨hO.isLoopless.not_adj_self v, hO.isLoopless.not_adj_self v⟩
    · exact (mem_filter.mp (hU_sub hyU)).2
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hv'_mem
  obtain ⟨b, hb⟩ := hP.2.2
  rw [isAlternatingDirs_iff_forall_getElem] at hb
  by_cases hi0 : i = 0
  · subst hi0
    have hstep := hb 0 (by omega)
    cases hdir : (b ^^ decide (0 % 2 = 1))
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte, hi_eq] at hstep
      exact (hiso P[1]).2 hstep
    · simp only [hdir, ↓reduceIte, hi_eq] at hstep
      exact (hiso P[1]).1 hstep
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hstep := hb j (by omega)
    cases hdir : (b ^^ decide (j % 2 = 1))
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte, hi_eq] at hstep
      exact (hiso P[j]).1 hstep
    · simp only [hdir, ↓reduceIte, hi_eq] at hstep
      exact (hiso P[j]).2 hstep

/-- Every `k`-anti-traceable oriented graph (`2 ≤ k`) has minimum total degree at least
`Fintype.card V + 1 - k`. -/
theorem minTotalDegree_ge_of_isKAntiTraceable {V : Type*} [Fintype V] {D : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hO : D.IsOriented) (hK : D.IsKAntiTraceable k) :
    Fintype.card V + 1 - k ≤ D.minTotalDegree := by
  have h := card_add_one_le_minTotalDegree_add_of_isKAntiTraceable hk hO hK
  omega

end Papers.arxiv_2403_19312
