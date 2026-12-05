module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A lift of chromatic
   symmetric functions to NSym", arXiv:2410.04669 (arXiv:2410.04669v1),
   https://arxiv.org/abs/2410.04669. Original paper copyright (c) 2024 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04669.ChromaticNSym

/-!
# Worked Construction Examples (`arXiv:2410.04669v1`)

This module formalizes the worked digraph construction examples from Section 3.1 ("Construction and
well-definedness") of John M. Campbell, *"A lift of chromatic symmetric functions to
$\textsf{NSym}$"* (`arXiv:2410.04669v1`):

1. **Errata component witness**: `errataFinTwoDigraph_componentFinsets_empty`, confirming that
   $S = \emptyset$ in `errataFinTwoDigraph` yields `{0}` and `{1}`.
2. **Example 2 (`\label{examplereversed}`, `main.tex:307-339`)**: `ex2Digraph`, `ex2ArcSubset`,
   `ex2_lambda`, and `ex2_td`.
3. **Example 4 (`main.tex:435-450`)**: `ex4_alphaComp`, verifying $\alpha(S) = (1, 3)$.
4. **Example 3 (`\label{ex2ndcycle}`, `main.tex:360-392`)**: `ex3Digraph`, `ex3ArcSubset`, and
   `ex3_componentTuple`.
5. **Example 5 (`main.tex:488-526`)**: `ex5RelabelOrder`, `ex5_componentTuple`, and
   `ex5_alphaComp`, witnessing Theorem 1 under relabeling.

## Main declarations

- `Papers.arxiv_2410_04669.errataFinTwoDigraph_componentFinsets_empty`
- `Papers.arxiv_2410_04669.ex2Digraph`, `Papers.arxiv_2410_04669.ex2ArcSubset`,
  `Papers.arxiv_2410_04669.ex2_td`, `Papers.arxiv_2410_04669.ex2_lambda`
- `Papers.arxiv_2410_04669.reachStep4`, `Papers.arxiv_2410_04669.reachStep4_def`,
  `Papers.arxiv_2410_04669.componentFinsets_spanning_eq4`
- `Papers.arxiv_2410_04669.ex4_alphaComp`
- `Papers.arxiv_2410_04669.ex3Digraph`, `Papers.arxiv_2410_04669.ex3ArcSubset`,
  `Papers.arxiv_2410_04669.ex3_componentTuple`
- `Papers.arxiv_2410_04669.ex5RelabelOrder`,
  `Papers.arxiv_2410_04669.ex5_componentTuple`,
  `Papers.arxiv_2410_04669.ex5_alphaComp`

## Source correspondence

- `main.tex` (`arXiv:2410.04669v1`), Section 3.1:
  - Example 2 (`\label{examplereversed}`, `main.tex:307-339`): `ex2Digraph`, `ex2_lambda`, `ex2_td`.
  - Example 3 (`\label{ex2ndcycle}`, `main.tex:360-392`): `ex3Digraph`, `ex3_componentTuple`.
  - Example 4 (`main.tex:435-450`): `ex4_alphaComp`.
  - Example 5 (`main.tex:488-526`): `ex5RelabelOrder`, `ex5_componentTuple`, `ex5_alphaComp`.
-/

public section

namespace Papers.arxiv_2410_04669

open Digraph Finset

section WorkedExamples

/-- For `errataFinTwoDigraph` with empty arc subset $S = \emptyset$, the connected components of the
spanning subgraph are precisely `{0}` and `{1}`. -/
theorem errataFinTwoDigraph_componentFinsets_empty :
    componentFinsets (spanningSimpleGraph (∅ : Finset (Fin 2 × Fin 2))) = {{0}, {1}} := by
  let H := spanningSimpleGraph (∅ : Finset (Fin 2 × Fin 2))
  have hreach : ∀ u v : Fin 2, H.Reachable u v ↔ u = v := fun u v ↦ by
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => rfl
      | @cons a b c hab _ _ =>
        exfalso
        have h := (spanningSimpleGraph_adj (∅ : Finset (Fin 2 × Fin 2)) a b).mp hab
        simp at h
    · rintro rfl; exact SimpleGraph.Reachable.refl u
  ext C
  rw [mem_componentFinsets_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨c, hc⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h u =>
      have hCu : C = {u} := by
        ext v
        have hvC : v ∈ C ↔ (v : Fin 2) ∈ (C : Set (Fin 2)) := Iff.rfl
        rw [hvC, hc, SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq, hreach, Finset.mem_singleton, eq_comm]
      have hu : u = 0 ∨ u = 1 := by omega
      rcases hu with rfl | rfl <;> simp [hCu]
  · rintro (rfl | rfl)
    · refine ⟨H.connectedComponentMk 0, ?_⟩
      ext v
      dsimp only [H]
      rw [Finset.mem_coe, Finset.mem_singleton, SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, hreach, eq_comm]
    · refine ⟨H.connectedComponentMk 1, ?_⟩
      ext v
      dsimp only [H]
      rw [Finset.mem_coe, Finset.mem_singleton, SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, hreach, eq_comm]

/-- **Example 2** (`\label{examplereversed}`, `main.tex:307-339`): the 4-vertex digraph on `Fin 4`
(with vertices labeled $v_1, v_2, v_3, v_4$ mapped to $0, 1, 2, 3$) having arcs
$v_1 \to v_2$, $v_3 \to v_1$, $v_2 \to v_4$, and $v_3 \to v_4$. -/
@[expose] def ex2Digraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

/-- Decidable adjacency instance for `ex2Digraph`. -/
instance instDecidableRelEx2DigraphAdj : DecidableRel ex2Digraph.Adj :=
  inferInstanceAs <| DecidableRel fun u v : Fin 4 ↦
    (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

/-- The highlighted arc subset $S = \{(v_1, v_2), (v_2, v_4)\}$ in Example 2 and Example 4. -/
def ex2ArcSubset : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 3)}

/-- **Example 2** (`main.tex:337-339`): $\mathrm{td}\{v_1, v_2, v_4\} = -2$ and
$\mathrm{td}\{v_3\} = 2$. -/
theorem ex2_td :
    subsetTotalDegree ex2Digraph ({0, 1, 3} : Finset (Fin 4)) = -2 ∧
      subsetTotalDegree ex2Digraph ({2} : Finset (Fin 4)) = 2 := by
  have hd : ∀ v : Fin 4,
      (ex2Digraph.outDegree v : ℤ) - (ex2Digraph.inDegree v : ℤ) =
        ((Finset.univ.filter fun w : Fin 4 ↦ ex2Digraph.Adj v w).card : ℤ) -
          ((Finset.univ.filter fun u : Fin 4 ↦ ex2Digraph.Adj u v).card : ℤ) := fun v ↦ by
    rw [outDegree_eq_card_filter, inDegree_eq_card_filter]
  have hS : ∀ A : Finset (Fin 4), subsetTotalDegree ex2Digraph A =
      ∑ v ∈ A, (((Finset.univ.filter fun w : Fin 4 ↦ ex2Digraph.Adj v w).card : ℤ) -
        ((Finset.univ.filter fun u : Fin 4 ↦ ex2Digraph.Adj u v).card : ℤ)) := fun A ↦ by
    rw [subsetTotalDegree_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ hd v
  rw [hS, hS]
  constructor <;> decide

/-- Computable reachability step for concrete `Fin 4` digraph examples. -/
def reachStep4 (S : Finset (Fin 4 × Fin 4)) (A : Finset (Fin 4)) : Finset (Fin 4) :=
  A ∪ Finset.univ.filter fun y ↦ ∃ x ∈ A, ((x, y) ∈ S ∨ (y, x) ∈ S) ∧ x ≠ y

/-- Definitional expansion of `reachStep4`. -/
theorem reachStep4_def (S : Finset (Fin 4 × Fin 4)) (A : Finset (Fin 4)) :
    reachStep4 S A =
      A ∪ Finset.univ.filter fun y ↦ ∃ x ∈ A, ((x, y) ∈ S ∨ (y, x) ∈ S) ∧ x ≠ y := (rfl)

private lemma mem_reachFinset4_iff (S : Finset (Fin 4 × Fin 4)) (u v : Fin 4) :
    v ∈ (reachStep4 S)^[4] {u} ↔ (spanningSimpleGraph S).Reachable u v := by
  let H := spanningSimpleGraph S
  have hsub : ∀ A : Finset (Fin 4), A ⊆ reachStep4 S A := fun A x hx ↦
    Finset.mem_union_left _ hx
  have hmono : ∀ A B : Finset (Fin 4), A ⊆ B → reachStep4 S A ⊆ reachStep4 S B :=
    fun A B hAB y hy ↦ by
      rcases Finset.mem_union.mp hy with hyA | hyF
      · exact Finset.mem_union_left _ (hAB hyA)
      · obtain ⟨_, x, hxA, hS, hne⟩ := Finset.mem_filter.mp hyF
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y, x, hAB hxA, hS, hne⟩)
  have hiter : ∀ k : ℕ, (reachStep4 S)^[k] {u} ⊆ (reachStep4 S)^[k + 1] {u} := by
    intro k; induction k with
    | zero => exact hsub {u}
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hmono _ _ ih
  constructor
  · intro hv
    have hsound : ∀ k : ℕ, ∀ y ∈ (reachStep4 S)^[k] {u}, H.Reachable u y := by
      intro k; induction k with
      | zero =>
        intro y hy; rw [Function.iterate_zero_apply, Finset.mem_singleton] at hy; subst hy
        exact SimpleGraph.Reachable.refl y
      | succ k ih =>
        intro y hy; rw [Function.iterate_succ_apply'] at hy
        rcases Finset.mem_union.mp hy with hy_prev | hy_new
        · exact ih y hy_prev
        · obtain ⟨_, x, hx, hS, hne⟩ := Finset.mem_filter.mp hy_new
          have hadj : H.Adj x y := (spanningSimpleGraph_adj S x y).mpr ⟨hS, hne⟩
          exact (ih x hx).trans hadj.reachable
    exact hsound 4 v hv
  · intro hreach
    let R4 := (reachStep4 S)^[4] {u}
    have hclosed : reachStep4 S R4 = R4 := by
      by_contra hne
      have h_strict : ∀ k < 4, (reachStep4 S)^[k] {u} ⊂ (reachStep4 S)^[k + 1] {u} := by
        intro k hk
        refine ssubset_of_subset_of_ne (hiter k) fun heq ↦ hne ?_
        have hfix : ∀ m : ℕ, (reachStep4 S)^[k + m] {u} = (reachStep4 S)^[k] {u} := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            rw [← Nat.add_assoc, Function.iterate_succ_apply' (reachStep4 S) (k + m) {u}, ihm,
              ← Function.iterate_succ_apply' (reachStep4 S) k {u}, heq]
        have h4 : R4 = (reachStep4 S)^[k] {u} := by
          change (reachStep4 S)^[4] {u} = _
          have hfx := hfix (4 - k)
          rwa [show k + (4 - k) = 4 by omega] at hfx
        change reachStep4 S R4 = R4
        rw [h4, ← Function.iterate_succ_apply' (reachStep4 S) k {u}, heq]
      have c0 : 1 ≤ ({u} : Finset (Fin 4)).card := by simp
      have c1 := Finset.card_lt_card (h_strict 0 (by omega))
      have c2 := Finset.card_lt_card (h_strict 1 (by omega))
      have c3 := Finset.card_lt_card (h_strict 2 (by omega))
      have c4 := Finset.card_lt_card (h_strict 3 (by omega))
      have hlt0 : 1 < ((reachStep4 S)^[1] {u}).card := c0.trans_lt c1
      have hlt1 : 2 < ((reachStep4 S)^[2] {u}).card := by
        simpa [Nat.succ_eq_add_one] using Nat.lt_of_le_of_lt hlt0 c2
      have hlt2 : 3 < ((reachStep4 S)^[3] {u}).card := by
        simpa [Nat.succ_eq_add_one] using Nat.lt_of_le_of_lt hlt1 c3
      have hlt3 : 4 < ((reachStep4 S)^[4] {u}).card := by
        simpa [Nat.succ_eq_add_one] using Nat.lt_of_le_of_lt hlt2 c4
      have cub : ((reachStep4 S)^[4] {u}).card ≤ 4 :=
        (Finset.card_le_univ _).trans (by simp)
      omega
    obtain ⟨w⟩ := hreach
    have hw : ∀ {x y : Fin 4} (p : H.Walk x y), x ∈ R4 → y ∈ R4 := by
      intro x y p; induction p with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro ha; apply ih; rw [← hclosed]
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, ha, (spanningSimpleGraph_adj S a b).mp hab⟩)
    exact hw w (hiter 3 (hiter 2 (hiter 1 (hiter 0 (Finset.mem_singleton_self u)))))

/-- Computable description of `componentFinsets (spanningSimpleGraph S)` on `Fin 4`. -/
theorem componentFinsets_spanning_eq4 (S : Finset (Fin 4 × Fin 4)) :
    componentFinsets (spanningSimpleGraph S) =
      (Finset.univ : Finset (Fin 4)).image (fun u ↦ (reachStep4 S)^[4] {u}) := by
  ext C
  simp only [mem_componentFinsets_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h u =>
      refine ⟨u, ?_⟩
      ext v
      have hvC : v ∈ C ↔ (v : Fin 4) ∈ (C : Set (Fin 4)) := Iff.rfl
      rw [mem_reachFinset4_iff, hvC, hc]
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact SimpleGraph.reachable_comm
  · rintro ⟨u, rfl⟩
    refine ⟨(spanningSimpleGraph S).connectedComponentMk u, ?_⟩
    ext v
    simp only [Finset.mem_coe, mem_reachFinset4_iff, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact SimpleGraph.reachable_comm

/-- **Example 2** (`main.tex:336-338`): the component partition $\lambda(S')$ for `ex2ArcSubset`
is $(3, 1)$. -/
theorem ex2_lambda :
    (SimpleGraph.componentPartition (spanningSimpleGraph ex2ArcSubset)).parts = {3, 1} := by
  rw [← map_card_componentFinsets_eq_partition, componentFinsets_spanning_eq4, ex2ArcSubset]
  decide

private lemma tupleCompLe_list_eq {V : Type*} [Fintype V] [LinearOrder V]
    {S : Finset (V × V)} (L : List (Finset V))
    (hperm : L.Perm (componentFinsets (spanningSimpleGraph S)).toList)
    (hpair : L.Pairwise tupleCompLe) :
    componentTuple S = L := by
  classical
  rw [componentTuple_def]
  exact ((@Finset.sort_perm_toList (Finset V) _ tupleCompLe (Classical.decRel _)
      isTrans_tupleCompLe stdAntisymm_tupleCompLe stdTotal_tupleCompLe).trans
      hperm.symm).eq_of_pairwise
    (fun _ _ _ _ hab hba ↦ tupleCompLe_antisymm hab hba)
    (@Finset.pairwise_sort (Finset V) _ tupleCompLe (Classical.decRel _)
      isTrans_tupleCompLe stdAntisymm_tupleCompLe stdTotal_tupleCompLe)
    hpair

private lemma compLe_alpha_eq4 (D : Digraph (Fin 4))
    {S : Finset (Fin 4 × Fin 4)} (L : List (Finset (Fin 4)))
    (hperm : L.Perm (componentFinsets (spanningSimpleGraph S)).toList)
    (hpair : L.Pairwise (compLe D))
    (r : List ℕ+) (hr : r.map PNat.val = L.map Finset.card) :
    alphaComp D S = r := by
  classical
  let sList := @Finset.sort (Finset (Fin 4)) (componentFinsets (spanningSimpleGraph S)) (compLe D)
    (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D)
  have hsPerm : sList.Perm L :=
    (@Finset.sort_perm_toList (Finset (Fin 4)) (componentFinsets (spanningSimpleGraph S))
      (compLe D) (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D)
      (stdTotal_compLe D)).trans hperm.symm
  have hsPair : sList.Pairwise (compLe D) :=
    @Finset.pairwise_sort (Finset (Fin 4)) (componentFinsets (spanningSimpleGraph S)) (compLe D)
      (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D)
  have hlistEq : sList = L :=
    hsPerm.eq_of_pairwise (fun _ _ _ _ ↦ compLe_antisymm D) hsPair hpair
  have hmap : (alphaComp D S).map PNat.val = r.map PNat.val := by
    rw [map_val_alphaComp D S]
    change sList.map Finset.card = r.map PNat.val
    rw [hlistEq, hr]
  exact List.map_injective_iff.mpr PNat.coe_injective hmap

/-- **Example 4** (`main.tex:435-450`): for `ex2Digraph` and `ex2ArcSubset`, $\alpha(S) = (1, 3)$.
-/
theorem ex4_alphaComp : alphaComp ex2Digraph ex2ArcSubset = [(1 : ℕ+), 3] := by
  have hcomp : componentFinsets (spanningSimpleGraph ex2ArcSubset) = {{0, 1, 3}, {2}} := by
    rw [componentFinsets_spanning_eq4, ex2ArcSubset]
    decide
  have hperm : ([({2} : Finset (Fin 4)), {0, 1, 3}]).Perm
      (componentFinsets (spanningSimpleGraph ex2ArcSubset)).toList := by
    rw [hcomp]
    have hmem : ({2} : Finset (Fin 4)) ∉ ({{0, 1, 3}} : Finset (Finset (Fin 4))) := by decide
    have hcons : ({{2}, {0, 1, 3}} : Finset (Finset (Fin 4))).toList.Perm
        [{2}, {0, 1, 3}] := by
      refine (Finset.toList_insert hmem).trans ?_
      simp
    have hsw : ({{0, 1, 3}, {2}} : Finset (Finset (Fin 4))) = {{2}, {0, 1, 3}} := by decide
    rw [hsw]
    exact hcons.symm
  have hpair : ([({2} : Finset (Fin 4)), {0, 1, 3}]).Pairwise (compLe ex2Digraph) := by
    refine List.Pairwise.cons ?_
      (List.Pairwise.cons (fun _ h ↦ absurd h (by simp)) List.Pairwise.nil)
    intro C hC
    rw [List.mem_singleton.mp hC, compLe_def, compRel_def]
    refine Or.inl (Or.inl ?_)
    rw [ex2_td.1, ex2_td.2]
    omega
  exact compLe_alpha_eq4 ex2Digraph [{2}, {0, 1, 3}] hperm hpair [(1 : ℕ+), 3] (by decide)

/-- **Example 3** (`\label{ex2ndcycle}`, `main.tex:360-392`): the 4-vertex digraph on `Fin 4`
with arcs $v_1 \to v_2$, $v_1 \to v_3$, $v_2 \to v_4$, and $v_4 \to v_3$. -/
def ex3Digraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 2)

/-- Decidable adjacency instance for `ex3Digraph`. -/
instance instDecidableRelEx3DigraphAdj : DecidableRel ex3Digraph.Adj :=
  inferInstanceAs <| DecidableRel fun u v : Fin 4 ↦
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 2)

/-- The highlighted arc subset $S = \{(v_1, v_3)\}$ in Example 3 and Example 5. -/
def ex3ArcSubset : Finset (Fin 4 × Fin 4) := {(0, 2)}

private lemma ex3_comp_sets :
    componentFinsets (spanningSimpleGraph ex3ArcSubset) = {{0, 2}, {3}, {1}} := by
  rw [componentFinsets_spanning_eq4, ex3ArcSubset]
  decide

private lemma ex3_td_zero :
    subsetTotalDegree ex3Digraph ({0, 2} : Finset (Fin 4)) = 0 ∧
      subsetTotalDegree ex3Digraph ({3} : Finset (Fin 4)) = 0 ∧
      subsetTotalDegree ex3Digraph ({1} : Finset (Fin 4)) = 0 := by
  have hd : ∀ v : Fin 4,
      (ex3Digraph.outDegree v : ℤ) - (ex3Digraph.inDegree v : ℤ) =
        ((Finset.univ.filter fun w : Fin 4 ↦ ex3Digraph.Adj v w).card : ℤ) -
          ((Finset.univ.filter fun u : Fin 4 ↦ ex3Digraph.Adj u v).card : ℤ) := fun v ↦ by
    rw [outDegree_eq_card_filter, inDegree_eq_card_filter]
  have hS : ∀ A : Finset (Fin 4), subsetTotalDegree ex3Digraph A =
      ∑ v ∈ A, (((Finset.univ.filter fun w : Fin 4 ↦ ex3Digraph.Adj v w).card : ℤ) -
        ((Finset.univ.filter fun u : Fin 4 ↦ ex3Digraph.Adj u v).card : ℤ)) := fun A ↦ by
    rw [subsetTotalDegree_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ hd v
  rw [hS, hS, hS]
  refine ⟨by decide, by decide, by decide⟩

private lemma ex3_comp_perm :
    ([({0, 2} : Finset (Fin 4)), {3}, {1}]).Perm
      (componentFinsets (spanningSimpleGraph ex3ArcSubset)).toList := by
  rw [ex3_comp_sets]
  have h1 : ({{0, 2}, {3}, {1}} : Finset (Finset (Fin 4))).toList.Perm
      [{0, 2}, {3}, {1}] := by
    refine (Finset.toList_insert (a := ({0, 2} : Finset (Fin 4))) (s := {{3}, {1}})
      (by decide)).trans ?_
    refine List.Perm.cons _ ?_
    refine (Finset.toList_insert (a := ({3} : Finset (Fin 4))) (s := {{1}})
      (by decide)).trans ?_
    simp
  exact h1.symm

private lemma tupleCompLe_pair3 {V : Type*} [LinearOrder V]
    (a b c : Finset V) (ha : b.card < a.card ∧ c.card < a.card)
    (hbc : b.card = c.card ∧ subsetLexLt c b) :
    ([a, b, c]).Pairwise tupleCompLe := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons (fun _ h ↦ absurd h (by simp)) List.Pairwise.nil))
  · intro C hC
    rw [tupleCompLe_def]
    rcases List.mem_cons.mp hC with rfl | hC'
    · exact Or.inl ha.1
    · rw [List.mem_singleton.mp hC']; exact Or.inl ha.2
  · intro C hC
    rw [List.mem_singleton.mp hC, tupleCompLe_def]
    exact Or.inr ⟨hbc.1, Or.inr hbc.2⟩

/-- **Example 3** (`\label{ex2ndcycle}`, `main.tex:390-392`): under $v_1 < v_2 < v_3 < v_4$,
the component tuple is $(\{v_1, v_3\}, \{v_4\}, \{v_2\})$. -/
theorem ex3_componentTuple :
    componentTuple ex3ArcSubset = [({0, 2} : Finset (Fin 4)), {3}, {1}] := by
  have hpair := tupleCompLe_pair3 ({0, 2} : Finset (Fin 4)) {3} {1} ⟨by decide, by decide⟩
    ⟨by decide, by
      rw [subsetLexLt_def, Finset.sort_singleton, Finset.sort_singleton]
      exact List.Lex.rel (by decide)⟩
  exact tupleCompLe_list_eq [{0, 2}, {3}, {1}] ex3_comp_perm hpair

/-- The relabeled linear order
$v_3 \blacktriangleleft v_4 \blacktriangleleft v_1 \blacktriangleleft v_2$ used in Example 5
(`main.tex:516-517`): `(w₁, w₂, w₃, w₄) = (v₃, v₄, v₁, v₂)` maps `2 ↦ 0, 3 ↦ 1, 0 ↦ 2, 1 ↦ 3`. -/
@[instance_reducible] def ex5RelabelOrder : LinearOrder (Fin 4) :=
  LinearOrder.lift' (fun v : Fin 4 ↦ (v + 2 : Fin 4)) (fun a b h ↦ by
    revert a b h
    decide)

/-- **Example 5** (`main.tex:519-524`): under the relabeled ordering
$v_3 \blacktriangleleft v_4 \blacktriangleleft v_1 \blacktriangleleft v_2$ (`ex5RelabelOrder`),
the component tuple of `ex3Digraph` induced by `ex3ArcSubset` is
$(\{v_1, v_3\}, \{v_2\}, \{v_4\})$. -/
theorem ex5_componentTuple :
    @componentTuple (Fin 4) _ ex5RelabelOrder ex3ArcSubset =
      [({0, 2} : Finset (Fin 4)), {1}, {3}] := by
  have hperm : ([({0, 2} : Finset (Fin 4)), {1}, {3}]).Perm
      (componentFinsets (spanningSimpleGraph ex3ArcSubset)).toList :=
    (List.Perm.cons ({0, 2} : Finset (Fin 4))
      (List.Perm.swap ({3} : Finset (Fin 4)) {1} [])).trans ex3_comp_perm
  have hlex : @subsetLexLt (Fin 4) ex5RelabelOrder ({3} : Finset (Fin 4)) {1} := by
    let _ := ex5RelabelOrder
    rw [subsetLexLt_def, Finset.sort_singleton, Finset.sort_singleton]
    exact List.Lex.rel (show (3 + 2 : Fin 4) < 1 + 2 by decide)
  have hpair := @tupleCompLe_pair3 (Fin 4) ex5RelabelOrder ({0, 2} : Finset (Fin 4)) {1} {3}
    ⟨by decide, by decide⟩ ⟨by decide, hlex⟩
  exact @tupleCompLe_list_eq (Fin 4) _ ex5RelabelOrder ex3ArcSubset [{0, 2}, {1}, {3}]
    hperm hpair

/-- **Example 5** (`main.tex:488-526`): for `ex3Digraph` and `ex3ArcSubset`, both the standard
ordering $v_1 < v_2 < v_3 < v_4$ (`ex3_componentTuple`) and the relabeled ordering
$v_3 \blacktriangleleft v_4 \blacktriangleleft v_1 \blacktriangleleft v_2$ (`ex5_componentTuple`)
produce the same composition $\alpha(S) = (2, 1, 1)$. -/
theorem ex5_alphaComp :
    alphaComp ex3Digraph ex3ArcSubset = [(2 : ℕ+), 1, 1] ∧
      @alphaComp (Fin 4) _ ex5RelabelOrder ex3Digraph ex3ArcSubset =
        [(2 : ℕ+), 1, 1] := by
  have hpair1 : ([({0, 2} : Finset (Fin 4)), {3}, {1}]).Pairwise (compLe ex3Digraph) := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons (fun _ h ↦ absurd h (by simp)) List.Pairwise.nil))
    · intro C hC
      rw [compLe_def, compRel_def]
      rcases List.mem_cons.mp hC with rfl | hC'
      · exact Or.inl (Or.inr (Or.inl ⟨ex3_td_zero.1.trans ex3_td_zero.2.1.symm, by decide⟩))
      · rw [List.mem_singleton.mp hC']
        exact Or.inl (Or.inr (Or.inl ⟨ex3_td_zero.1.trans ex3_td_zero.2.2.symm, by decide⟩))
    · intro C hC
      rw [List.mem_singleton.mp hC, compLe_def, compRel_def]
      refine Or.inl (Or.inr (Or.inr ⟨ex3_td_zero.2.1.trans ex3_td_zero.2.2.symm, by decide, ?_⟩))
      rw [subsetLexLt_def, Finset.sort_singleton, Finset.sort_singleton]
      exact List.Lex.rel (by decide)
  have h1 : alphaComp ex3Digraph ex3ArcSubset = [(2 : ℕ+), 1, 1] :=
    compLe_alpha_eq4 ex3Digraph [{0, 2}, {3}, {1}] ex3_comp_perm hpair1 [(2 : ℕ+), 1, 1] (by decide)
  have h2 : @alphaComp (Fin 4) _ ex5RelabelOrder ex3Digraph
      ex3ArcSubset = [(2 : ℕ+), 1, 1] :=
    (alphaComp_eq_of_linearOrder ex3Digraph ex3ArcSubset ex5RelabelOrder inferInstance).trans h1
  exact ⟨h1, h2⟩

end WorkedExamples

end Papers.arxiv_2410_04669
