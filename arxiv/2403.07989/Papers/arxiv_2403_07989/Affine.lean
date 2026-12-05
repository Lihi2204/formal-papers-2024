module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adenbaum, Jennifer Elder, Pamela E.
   Harris, J. Carlos Martínez Mori, "Boolean intervals in the weak Bruhat order of a finite
   Coxeter group", arXiv:2403.07989, https://arxiv.org/abs/2403.07989. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07989.GraphIndepCount
public import Papers.arxiv_2403_07989.WeakBooleanInterval

import TauCeti.Combinatorics.SimpleGraph.PathGraph
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Boolean Intervals Above an Element in Affine Coxeter Groups

This module formalizes under standard Lean axioms Section 4 of Adenbaum, Elder, Harris, and
Martínez Mori (`arXiv:2403.07989v1`), specializing the local enumeration of Boolean intervals in
the right weak order above a fixed lower endpoint `v` to the affine Coxeter groups of types
$\tilde{A}_n$ (`2 ≤ n`), $\tilde{B}_n$ (`3 ≤ n`), $\tilde{C}_n$ (`2 ≤ n`), and $\tilde{D}_n$
(`4 ≤ n`) defined via their Coxeter diagrams on `Fin (n + 1)` following Humphreys, Section 2.5.

Each result is proved both polymorphically for an arbitrary Coxeter system
`cs : CoxeterSystem (affineXCoxeterMatrix n) W` and specialized to the canonical diagram Coxeter
system `affineXCoxeterSystem n := (affineXCoxeterMatrix n).toCoxeterSystem`.

## Main declarations

* Type $\tilde{A}_n$: `affineACoxeterMatrix`, `affineACoxeterSystem`, `affineACoxeterMatrix_graph`,
  `affineA_natCard_booleanAbove_of_ne_one`, `affineA_natCard_booleanAbove_finprod_of_ne_one`,
  `affineA_natCard_booleanAbove_one`.
* Type $\tilde{B}_n$: `affineBCoxeterMatrix`, `affineBCoxeterSystem`, `affineBCoxeterGraphIsoTypeD`,
  `affineB_natCard_booleanAbove`, `affineB_natCard_booleanAbove_finprod`.
* Type $\tilde{C}_n$: `affineCCoxeterMatrix`, `affineCCoxeterSystem`, `affineCCoxeterMatrix_graph`,
  `affineC_natCard_booleanAbove`, `affineC_natCard_booleanAbove_finprod`.
* Type $\tilde{D}_n$: `affineDCoxeterMatrix`, `affineDCoxeterSystem`,
  `indepTotalCard_affineDCoxeterGraph`, `affineD_ncard_hasDegThreeVertex_le_two`,
  `affineD_natCard_booleanAbove_of_ne_one`, `affineD_natCard_booleanAbove_finprod_of_ne_one`,
  `affineD_exists_degThreePair_booleanAbove_of_ne_one`, `affineD_natCard_booleanAbove_one`.

## Source correspondence

* Section 4, Figure 7 & Corollary 4.1 (`main.tex:754–803`):
  `affineACoxeterMatrix`, `affineA_natCard_booleanAbove_of_ne_one`,
  `affineA_natCard_booleanAbove_finprod_of_ne_one`, `affineA_natCard_booleanAbove_one`.
* Section 4, Figure 8 & Corollary 4.2 (`main.tex:804–848`):
  `affineBCoxeterMatrix`, `affineBCoxeterGraphIsoTypeD`, `affineB_natCard_booleanAbove`,
  `affineB_natCard_booleanAbove_finprod`.
* Section 4, Figure 9 & Corollary 4.3 (`main.tex:849–892`):
  `affineCCoxeterMatrix`, `affineCCoxeterMatrix_graph`, `affineC_natCard_booleanAbove`,
  `affineC_natCard_booleanAbove_finprod`.
* Section 4, Figure 10 & Corollary 4.4 (`main.tex:893–942`):
  `affineDCoxeterMatrix`, `indepTotalCard_affineDCoxeterGraph`,
  `affineD_ncard_hasDegThreeVertex_le_two`, `affineD_natCard_booleanAbove_of_ne_one`,
  `affineD_exists_degThreePair_booleanAbove_of_ne_one`, `affineD_natCard_booleanAbove_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_07989

/-! ### General local bridge lemmas -/

private def induceUnivIso {V : Type*} (G : SimpleGraph V) : G.induce (Set.univ : Set V) ≃g G :=
  { toFun := Subtype.val, invFun := fun v ↦ ⟨v, trivial⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
private def induceCongrIso {V : Type*} (G : SimpleGraph V) {U₁ U₂ : Set V} (h : U₁ = U₂) :
    G.induce U₁ ≃g G.induce U₂ :=
  { toFun := fun u ↦ ⟨u.1, h ▸ u.2⟩, invFun := fun u ↦ ⟨u.1, h.symm ▸ u.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
private def induceImageIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (U : Set V₁) : G₁.induce U ≃g G₂.induce (e '' U) :=
  { toFun := fun u ↦ ⟨e u.1, u.1, u.2, rfl⟩
    invFun := fun v ↦ ⟨e.symm v.1, by obtain ⟨x, hx, hxe⟩ := v.2; simpa [← hxe] using hx⟩
    left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp
    map_rel_iff' := fun {_ _} ↦ e.map_adj_iff }
private theorem natCard_isBooleanAbove_eq_indepTotalCard {B W : Type*} [Finite B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (v : W) :
    Nat.card {w : W // IsBooleanRightWeakInterval cs v w} =
      indepTotalCard (M.graph.induce {s : B | s ∉ rightDescentSet cs v}) := by
  rw [natCard_isBooleanRightWeakInterval_above_eq, indepTotalCard_def]; rfl
private theorem natCard_rightWeakLE_booleanAbove_eq_indepTotalCard {B W : Type*} [Finite B]
    [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (v : W) :
    Nat.card {w : W // cs.RightWeakLE v w ∧ IsBooleanRightWeakInterval cs v w} =
      indepTotalCard (M.graph.induce {s : B | s ∉ rightDescentSet cs v}) := by
  rw [natCard_booleanRightWeakAbove_eq, indepTotalCard_def]; rfl
private theorem natCard_isBooleanAbove_one_eq_indepTotalCard {B W : Type*} [Finite B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    Nat.card {w : W // IsBooleanRightWeakInterval cs 1 w} = indepTotalCard M.graph := by
  rw [natCard_isBooleanAbove_eq_indepTotalCard]
  exact (indepTotalCard_congr (induceCongrIso M.graph (by simp))).trans
    (indepTotalCard_congr (induceUnivIso M.graph))
private theorem natCard_rightWeakLE_booleanAbove_one_eq_indepTotalCard {B W : Type*} [Finite B]
    [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    Nat.card {w : W // cs.RightWeakLE 1 w ∧ IsBooleanRightWeakInterval cs 1 w} =
      indepTotalCard M.graph := by
  rw [natCard_rightWeakLE_booleanAbove_eq_indepTotalCard]
  exact (indepTotalCard_congr (induceCongrIso M.graph (by simp))).trans
    (indepTotalCard_congr (induceUnivIso M.graph))
private theorem compl_rightDescentSet_ne_univ_of_ne_one {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {v : W} (hv : v ≠ 1) :
    {s : B | s ∉ rightDescentSet cs v} ≠ Set.univ := by
  obtain ⟨s, hs⟩ := Set.nonempty_iff_ne_empty.mpr (mt (rightDescentSet_eq_empty_iff cs).mp hv)
  exact fun huniv ↦ (show s ∈ {t : B | t ∉ rightDescentSet cs v} from huniv ▸ trivial) hs
private theorem rightDescentSet_simple_eq_singleton {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (s : B) :
    rightDescentSet cs (cs.simple s) = {s} := by
  ext t; rw [mem_rightDescentSet_iff_length_add_one, cs.length_simple, Set.mem_singleton_iff]
  refine ⟨fun hlen ↦ ?_, fun h ↦ h ▸ by rw [cs.simple_mul_simple_self, cs.length_one]⟩
  have hmul : cs.simple s * cs.simple t = 1 := cs.length_eq_zero_iff.mp (by omega)
  have heq := congrArg (cs.simple s * ·) hmul
  rw [← mul_assoc, cs.simple_mul_simple_self, one_mul, mul_one] at heq
  exact cs.simple_injective heq

/-! ### Section 4.1: Affine Type $\tilde{A}_n$ -/

/-- Coxeter matrix of affine type $\tilde{A}_n$ on `Fin (n + 1)`. For `2 ≤ n`, adjacent vertices
along `SimpleGraph.cycleGraph (n + 1)` have entry `3` and non-adjacent distinct vertices have
entry `2` (for `n = 1`, the unique off-diagonal entry is `0`, encoding $\tilde{A}_1 = I_2(\infty)$
in Mathlib's `CoxeterMatrix` convention). -/
def affineACoxeterMatrix (n : ℕ) : CoxeterMatrix (Fin (n + 1)) where
  M := Matrix.of fun i j : Fin (n + 1) ↦
    if i = j then 1 else if n = 1 then 0
    else if (SimpleGraph.cycleGraph (n + 1)).Adj i j then 3 else 2
  isSymm := by
    unfold Matrix.IsSymm; ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [hij, Ne.symm hij, ↓reduceIte]
      by_cases hn1 : n = 1
      · simp [hn1]
      · by_cases hadj : (SimpleGraph.cycleGraph (n + 1)).Adj i j
        · simp [hn1, hadj, hadj.symm]
        · simp [hn1, hadj, show ¬ (SimpleGraph.cycleGraph (n + 1)).Adj j i from fun h ↦ hadj h.symm]
  diagonal _ := by simp
  off_diagonal _ _ hij := by simp only [Matrix.of_apply, hij, ↓reduceIte]; split_ifs <;> decide

/-- Canonical diagram Coxeter system of affine type $\tilde{A}_n$ on
`(affineACoxeterMatrix n).Group`. -/
def affineACoxeterSystem (n : ℕ) :
    CoxeterSystem (affineACoxeterMatrix n) (affineACoxeterMatrix n).Group :=
  (affineACoxeterMatrix n).toCoxeterSystem

/-- Explicit entry formula for `affineACoxeterMatrix n`. -/
theorem affineACoxeterMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    affineACoxeterMatrix n i j = if i = j then 1 else if n = 1 then 0
      else if (SimpleGraph.cycleGraph (n + 1)).Adj i j then 3 else 2 := by rfl

/-- For `2 ≤ n`, `affineACoxeterMatrix n` assigns `1` on the diagonal, `3` on edges of
`SimpleGraph.cycleGraph (n + 1)`, and `2` on non-adjacent distinct pairs. -/
theorem affineACoxeterMatrix_apply_of_two_le {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n + 1)) :
    affineACoxeterMatrix n i j =
      if i = j then 1 else if (SimpleGraph.cycleGraph (n + 1)).Adj i j then 3 else 2 := by
  simp [affineACoxeterMatrix_apply, show n ≠ 1 by omega]

/-- The Coxeter graph of `affineACoxeterMatrix n` is `SimpleGraph.cycleGraph (n + 1)`. -/
@[simp]
theorem affineACoxeterMatrix_graph (n : ℕ) :
    (affineACoxeterMatrix n).graph = SimpleGraph.cycleGraph (n + 1) := by
  ext i j; rw [CoxeterMatrix.graph_adj, affineACoxeterMatrix_apply]
  rcases n with _ | _ | k
  · exact ⟨fun h ↦ False.elim (h.1 (Fin.ext (by omega))),
      fun h ↦ False.elim (SimpleGraph.cycleGraph_one_adj h)⟩
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, SimpleGraph.cycleGraph_two_eq_top]
  · by_cases hij : i = j
    · subst hij; simp
    · by_cases hadj : (SimpleGraph.cycleGraph (k + 3)).Adj i j <;> simp [hij, hadj]

/-- Polymorphic non-identity local Boolean-interval count in type $\tilde{A}_n$ (`Finset.prod`
form): for `2 ≤ n` and `v ≠ 1`, the number of Boolean right weak intervals `[v, w]` equals
`∏ c, Nat.fib (Nat.card c + 2)` over the connected components of the subgraph induced on the
complement of `rightDescentSet cs v`. -/
theorem affineA_natCard_booleanAbove_of_ne_one {n : ℕ} (hn : 2 ≤ n) {W : Type*} [Group W]
    (cs : CoxeterSystem (affineACoxeterMatrix n) W) {v : W} (hv : v ≠ 1)
    [Fintype ((affineACoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent] :
    Nat.card {w : W // IsBooleanRightWeakInterval cs v w} =
      ∏ c : ((affineACoxeterMatrix n).graph.induce
          {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  rw [natCard_isBooleanAbove_eq_indepTotalCard]
  have hU := compl_rightDescentSet_ne_univ_of_ne_one cs hv
  let H := (affineACoxeterMatrix n).graph.induce {s : Fin (n + 1) | s ∉ rightDescentSet cs v}
  have hacyc : H.IsAcyclic := by
    change ((affineACoxeterMatrix n).graph.induce _).IsAcyclic; rw [affineACoxeterMatrix_graph]
    exact isAcyclic_induce_cycleGraph_of_ne_univ (by omega) hU
  have hdeg : ∀ u : {s : Fin (n + 1) // s ∉ rightDescentSet cs v}, (H.neighborSet u).ncard ≤ 2 := by
    intro u
    have hsub : Subtype.val '' H.neighborSet u ⊆ (SimpleGraph.cycleGraph (n + 1)).neighborSet u.1 :=
      fun _ ⟨y, hy, hyx⟩ ↦ hyx ▸ by
        have hy' : (affineACoxeterMatrix n).graph.Adj u.1 y.1 := hy
        rwa [affineACoxeterMatrix_graph] at hy'
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine (Set.ncard_le_ncard hsub).trans ?_
    rcases n with _ | k
    · omega
    · rw [SimpleGraph.cycleGraph_neighborSet]; exact (Set.ncard_insert_le _ _).trans (by simp)
  exact indepTotalCard_eq_prod_fib_of_isAcyclic_of_degree_le_two hacyc hdeg

/-- Polymorphic non-identity local Boolean-interval count in type $\tilde{A}_n$ (`finprod` form). -/
theorem affineA_natCard_booleanAbove_finprod_of_ne_one {n : ℕ} (hn : 2 ≤ n) {W : Type*} [Group W]
    (cs : CoxeterSystem (affineACoxeterMatrix n) W) {v : W} (hv : v ≠ 1) :
    Nat.card {w : W // IsBooleanRightWeakInterval cs v w} =
      ∏ᶠ c : ((affineACoxeterMatrix n).graph.induce
          {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  let H := (affineACoxeterMatrix n).graph.induce {s : Fin (n + 1) | s ∉ rightDescentSet cs v}
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ := Fintype.ofFinite H.ConnectedComponent
  rw [affineA_natCard_booleanAbove_of_ne_one hn cs hv, finprod_eq_prod_of_fintype]

/-- Explicit `RightWeakLE`-qualified non-identity local Boolean-interval count in $\tilde{A}_n$. -/
theorem affineA_natCard_rightWeakLE_booleanAbove_of_ne_one {n : ℕ} (hn : 2 ≤ n) {W : Type*}
    [Group W] (cs : CoxeterSystem (affineACoxeterMatrix n) W) {v : W} (hv : v ≠ 1)
    [Fintype ((affineACoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent] :
    Nat.card {w : W // cs.RightWeakLE v w ∧ IsBooleanRightWeakInterval cs v w} =
      ∏ c : ((affineACoxeterMatrix n).graph.induce
          {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  rw [natCard_rightWeakLE_booleanAbove_eq_indepTotalCard,
    ← natCard_isBooleanAbove_eq_indepTotalCard, affineA_natCard_booleanAbove_of_ne_one hn cs hv]

/-- Polymorphic identity Boolean-interval count in type $\tilde{A}_n$ (`2 ≤ n`). -/
theorem affineA_natCard_booleanAbove_one {n : ℕ} (hn : 2 ≤ n) {W : Type*} [Group W]
    (cs : CoxeterSystem (affineACoxeterMatrix n) W) :
    Nat.card {w : W // IsBooleanRightWeakInterval cs 1 w} = Nat.lucas (n + 1) := by
  rw [natCard_isBooleanAbove_one_eq_indepTotalCard, affineACoxeterMatrix_graph]
  exact indepTotalCard_cycleGraph (by omega)

/-- Explicit `RightWeakLE`-qualified identity Boolean-interval count in type $\tilde{A}_n$. -/
theorem affineA_natCard_rightWeakLE_booleanAbove_one {n : ℕ} (hn : 2 ≤ n) {W : Type*} [Group W]
    (cs : CoxeterSystem (affineACoxeterMatrix n) W) :
    Nat.card {w : W // cs.RightWeakLE 1 w ∧ IsBooleanRightWeakInterval cs 1 w} =
      Nat.lucas (n + 1) := by
  rw [natCard_rightWeakLE_booleanAbove_one_eq_indepTotalCard, affineACoxeterMatrix_graph]
  exact indepTotalCard_cycleGraph (by omega)

/-- Specialization of the non-identity local Boolean-interval count to `affineACoxeterSystem n`. -/
theorem affineACoxeterSystem_natCard_booleanAbove_of_ne_one {n : ℕ} (hn : 2 ≤ n)
    {v : (affineACoxeterMatrix n).Group} (hv : v ≠ 1)
    [Fintype ((affineACoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet (affineACoxeterSystem n) v}).ConnectedComponent] :
    Nat.card {w : (affineACoxeterMatrix n).Group //
        IsBooleanRightWeakInterval (affineACoxeterSystem n) v w} =
      ∏ c : ((affineACoxeterMatrix n).graph.induce
          {s : Fin (n + 1) | s ∉ rightDescentSet (affineACoxeterSystem n) v}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) :=
  affineA_natCard_booleanAbove_of_ne_one hn (affineACoxeterSystem n) hv

/-- Specialization of the non-identity `finprod` count to `affineACoxeterSystem n`. -/
theorem affineACoxeterSystem_natCard_booleanAbove_finprod_of_ne_one {n : ℕ} (hn : 2 ≤ n)
    {v : (affineACoxeterMatrix n).Group} (hv : v ≠ 1) :
    Nat.card {w : (affineACoxeterMatrix n).Group //
        IsBooleanRightWeakInterval (affineACoxeterSystem n) v w} =
      ∏ᶠ c : ((affineACoxeterMatrix n).graph.induce
          {s : Fin (n + 1) | s ∉ rightDescentSet (affineACoxeterSystem n) v}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) :=
  affineA_natCard_booleanAbove_finprod_of_ne_one hn (affineACoxeterSystem n) hv

/-- Specialization of the identity Boolean-interval count to `affineACoxeterSystem n`. -/
theorem affineACoxeterSystem_natCard_booleanAbove_one {n : ℕ} (hn : 2 ≤ n) :
    Nat.card {w : (affineACoxeterMatrix n).Group //
        IsBooleanRightWeakInterval (affineACoxeterSystem n) 1 w} = Nat.lucas (n + 1) :=
  affineA_natCard_booleanAbove_one hn (affineACoxeterSystem n)

/-! ### Section 4.2: Affine Type $\tilde{B}_n$ -/

/-- Coxeter matrix of affine type $\tilde{B}_n$ on `Fin (n + 1)`. For `3 ≤ n`, fork leaves `0` and
`1` commute (`M 0 1 = 2`) and each has entry `3` with branch vertex `2`, consecutive spine pairs
`2, 3, ..., n - 1` have entry `3`, the right end bond `(n - 1, n)` has entry `4`, and all other
distinct pairs have entry `2`. -/
def affineBCoxeterMatrix (n : ℕ) : CoxeterMatrix (Fin (n + 1)) where
  M := Matrix.of fun i j : Fin (n + 1) ↦
    if i = j then 1
    else if ((i : ℕ) + 1 = n ∧ (j : ℕ) = n) ∨ ((j : ℕ) + 1 = n ∧ (i : ℕ) = n) then 4
    else if ((i : ℕ) = 0 ∧ (j : ℕ) = 2) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = 2) ∨
        (1 ≤ (i : ℕ) ∧ 1 ≤ (j : ℕ) ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))
      then 3 else 2
  isSymm := by
    unfold Matrix.IsSymm; ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [hij, Ne.symm hij, ↓reduceIte]
      have h4s : (((j : ℕ) + 1 = n ∧ (i : ℕ) = n) ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) = n)) ↔
          (((i : ℕ) + 1 = n ∧ (j : ℕ) = n) ∨ ((j : ℕ) + 1 = n ∧ (i : ℕ) = n)) := Or.comm
      have h3s : (((j : ℕ) = 0 ∧ (i : ℕ) = 2) ∨ ((i : ℕ) = 0 ∧ (j : ℕ) = 2) ∨
            (1 ≤ (j : ℕ) ∧ 1 ≤ (i : ℕ) ∧ ((j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ)))) ↔
          (((i : ℕ) = 0 ∧ (j : ℕ) = 2) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = 2) ∨
            (1 ≤ (i : ℕ) ∧ 1 ≤ (j : ℕ) ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))) :=
        ⟨fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h
             | .inr (.inr ⟨a, b, c⟩) => .inr (.inr ⟨b, a, c.symm⟩),
         fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h
             | .inr (.inr ⟨a, b, c⟩) => .inr (.inr ⟨b, a, c.symm⟩)⟩
      simp only [h4s, h3s]
  diagonal _ := by simp
  off_diagonal _ _ hij := by simp only [Matrix.of_apply, hij, ↓reduceIte]; split_ifs <;> decide

/-- Canonical diagram Coxeter system of affine type $\tilde{B}_n$. -/
def affineBCoxeterSystem (n : ℕ) :
    CoxeterSystem (affineBCoxeterMatrix n) (affineBCoxeterMatrix n).Group :=
  (affineBCoxeterMatrix n).toCoxeterSystem

/-- Explicit entry formula for `affineBCoxeterMatrix n`. -/
theorem affineBCoxeterMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    affineBCoxeterMatrix n i j =
      if i = j then 1
      else if ((i : ℕ) + 1 = n ∧ (j : ℕ) = n) ∨ ((j : ℕ) + 1 = n ∧ (i : ℕ) = n) then 4
      else if ((i : ℕ) = 0 ∧ (j : ℕ) = 2) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = 2) ∨
          (1 ≤ (i : ℕ) ∧ 1 ≤ (j : ℕ) ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))
        then 3 else 2 := by rfl

/-- Adjacency characterization of `(affineBCoxeterMatrix n).graph` for `3 ≤ n`. -/
theorem affineBCoxeterGraph_adj {n : ℕ} (hn : 3 ≤ n) {i j : Fin (n + 1)} :
    (affineBCoxeterMatrix n).graph.Adj i j ↔
      ((i : ℕ) = 0 ∧ (j : ℕ) = 2) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = 2) ∨
        (1 ≤ (i : ℕ) ∧ 1 ≤ (j : ℕ) ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ))) := by
  rw [CoxeterMatrix.graph_adj, affineBCoxeterMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, false_iff]
    rintro (h | h | ⟨_, _, h⟩) <;> omega
  · simp only [hij, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
    split_ifs with h4 h3
    · refine ⟨fun _ ↦ ?_, fun _ ↦ by decide⟩
      rcases h4 with h | h <;> exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
    · exact ⟨fun _ ↦ h3, fun _ ↦ by decide⟩
    · exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ False.elim (h3 h)⟩

/-- For `3 ≤ n`, omitting edge weights identifies `(affineBCoxeterMatrix n).graph` with the finite
type-$D_{n+1}$ Coxeter graph `(typeDCoxeterMatrix (n + 1)).graph`. -/
def affineBCoxeterGraphIsoTypeD {n : ℕ} (hn : 3 ≤ n) :
    (affineBCoxeterMatrix n).graph ≃g (typeDCoxeterMatrix (n + 1)).graph where
  toFun i := ⟨i.val, i.isLt.trans_eq (typeDNumGen_eq_self (n := n + 1) (by omega)).symm⟩
  invFun j := ⟨j.val, j.isLt.trans_eq (typeDNumGen_eq_self (n := n + 1) (by omega))⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := fun {i j} ↦ by rw [typeDCoxeterGraph_adj, affineBCoxeterGraph_adj hn]; rfl

/-- Polymorphic local Boolean-interval count in type $\tilde{B}_n$ (`Finset.prod` form): for
`3 ≤ n` and any `v : W`, the number of Boolean right weak intervals `[v, w]` equals
`typeDSeq (degThreeCompCard H)` times the product of `Nat.fib (Nat.card c + 2)` over all
non-degree-`3` connected components of `H := (affineBCoxeterMatrix n).graph.induce ...`. -/
theorem affineB_natCard_booleanAbove {n : ℕ} (hn : 3 ≤ n) {W : Type*} [Group W]
    (cs : CoxeterSystem (affineBCoxeterMatrix n) W) (v : W)
    [Fintype ((affineBCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent]
    [DecidablePred (HasDegThreeVertex ((affineBCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet cs v}))] :
    Nat.card {w : W // IsBooleanRightWeakInterval cs v w} =
      typeDSeq (degThreeCompCard ((affineBCoxeterMatrix n).graph.induce
          {s : Fin (n + 1) | s ∉ rightDescentSet cs v})) *
        ∏ c ∈ Finset.univ.filter (fun c : ((affineBCoxeterMatrix n).graph.induce
              {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent ↦
            ¬ HasDegThreeVertex ((affineBCoxeterMatrix n).graph.induce
              {s : Fin (n + 1) | s ∉ rightDescentSet cs v}) c),
          Nat.fib (Nat.card c + 2) := by
  rw [natCard_isBooleanAbove_eq_indepTotalCard]
  let U : Set (Fin (n + 1)) := {s : Fin (n + 1) | s ∉ rightDescentSet cs v}
  let e := induceImageIso (affineBCoxeterGraphIsoTypeD hn) U
  let H₁ := (affineBCoxeterMatrix n).graph.induce U
  let H₂ := (typeDCoxeterMatrix (n + 1)).graph.induce (affineBCoxeterGraphIsoTypeD hn '' U)
  have : Finite H₂.ConnectedComponent :=
    Finite.of_surjective H₂.connectedComponentMk Quot.exists_rep
  let _ : Fintype H₂.ConnectedComponent := Fintype.ofFinite H₂.ConnectedComponent
  let _ : DecidablePred (HasDegThreeVertex H₂) := Classical.decPred _
  change indepTotalCard H₁ = typeDSeq (degThreeCompCard H₁) *
    ∏ c ∈ Finset.univ.filter (fun c : H₁.ConnectedComponent ↦ ¬ HasDegThreeVertex H₁ c),
      Nat.fib (Nat.card c + 2)
  rw [indepTotalCard_congr e, indepTotalCard_induce_typeDCoxeterGraph (n + 1),
    degThreeCompCard_congr e]
  congr 1; symm
  rw [Finset.prod_filter, Finset.prod_filter, ← e.connectedComponentEquiv.prod_comp]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  have hiff := hasDegThreeVertex_connectedComponentEquiv_iff e c
  have hcard : Nat.card c = Nat.card (e.connectedComponentEquiv c) :=
    Nat.card_congr (c.isoEquivSupp e)
  by_cases hc : HasDegThreeVertex H₁ c
  · have hc2 := hiff.mpr hc; simp only [hc, hc2, not_true_eq_false, ↓reduceIte]
  · have hc2 := mt hiff.mp hc; simp only [hc, hc2, not_false_eq_true, ↓reduceIte, hcard]

/-- Polymorphic local Boolean-interval count in type $\tilde{B}_n$ (`finprod` form). -/
theorem affineB_natCard_booleanAbove_finprod {n : ℕ} (hn : 3 ≤ n) {W : Type*} [Group W]
    (cs : CoxeterSystem (affineBCoxeterMatrix n) W) (v : W) :
    Nat.card {w : W // IsBooleanRightWeakInterval cs v w} =
      typeDSeq (degThreeCompCard ((affineBCoxeterMatrix n).graph.induce
          {s : Fin (n + 1) | s ∉ rightDescentSet cs v})) *
        ∏ᶠ (c : ((affineBCoxeterMatrix n).graph.induce
            {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent)
          (_ : ¬ HasDegThreeVertex ((affineBCoxeterMatrix n).graph.induce
            {s : Fin (n + 1) | s ∉ rightDescentSet cs v}) c),
          Nat.fib (Nat.card c + 2) := by
  let H := (affineBCoxeterMatrix n).graph.induce {s : Fin (n + 1) | s ∉ rightDescentSet cs v}
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ := Fintype.ofFinite H.ConnectedComponent
  let _ : DecidablePred (HasDegThreeVertex H) := Classical.decPred _
  rw [affineB_natCard_booleanAbove hn cs v]; congr 1
  change (∏ c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ ¬ HasDegThreeVertex H c),
      Nat.fib (Nat.card c + 2)) =
    ∏ᶠ (c : H.ConnectedComponent) (_ : ¬ HasDegThreeVertex H c), Nat.fib (Nat.card c + 2)
  rw [Finset.prod_filter, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [finprod_eq_dif]; split_ifs <;> rfl

/-- Explicit `RightWeakLE`-qualified local Boolean-interval count in type $\tilde{B}_n$. -/
theorem affineB_natCard_rightWeakLE_booleanAbove {n : ℕ} (hn : 3 ≤ n) {W : Type*} [Group W]
    (cs : CoxeterSystem (affineBCoxeterMatrix n) W) (v : W)
    [Fintype ((affineBCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent]
    [DecidablePred (HasDegThreeVertex ((affineBCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet cs v}))] :
    Nat.card {w : W // cs.RightWeakLE v w ∧ IsBooleanRightWeakInterval cs v w} =
      typeDSeq (degThreeCompCard ((affineBCoxeterMatrix n).graph.induce
          {s : Fin (n + 1) | s ∉ rightDescentSet cs v})) *
        ∏ c ∈ Finset.univ.filter (fun c : ((affineBCoxeterMatrix n).graph.induce
              {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent ↦
            ¬ HasDegThreeVertex ((affineBCoxeterMatrix n).graph.induce
              {s : Fin (n + 1) | s ∉ rightDescentSet cs v}) c),
          Nat.fib (Nat.card c + 2) := by
  rw [natCard_rightWeakLE_booleanAbove_eq_indepTotalCard,
    ← natCard_isBooleanAbove_eq_indepTotalCard, affineB_natCard_booleanAbove hn cs v]

/-- Specialization of the local Boolean-interval count to `affineBCoxeterSystem n`
(`Finset.prod` form). -/
theorem affineBCoxeterSystem_natCard_booleanAbove {n : ℕ} (hn : 3 ≤ n)
    (v : (affineBCoxeterMatrix n).Group)
    [Fintype ((affineBCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet (affineBCoxeterSystem n) v}).ConnectedComponent]
    [DecidablePred (HasDegThreeVertex ((affineBCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet (affineBCoxeterSystem n) v}))] :
    Nat.card {w : (affineBCoxeterMatrix n).Group //
        IsBooleanRightWeakInterval (affineBCoxeterSystem n) v w} =
      typeDSeq (degThreeCompCard ((affineBCoxeterMatrix n).graph.induce
          {s : Fin (n + 1) | s ∉ rightDescentSet (affineBCoxeterSystem n) v})) *
        ∏ c ∈ Finset.univ.filter (fun c : ((affineBCoxeterMatrix n).graph.induce
              {s : Fin (n + 1) |
                s ∉ rightDescentSet (affineBCoxeterSystem n) v}).ConnectedComponent ↦
            ¬ HasDegThreeVertex ((affineBCoxeterMatrix n).graph.induce
              {s : Fin (n + 1) | s ∉ rightDescentSet (affineBCoxeterSystem n) v}) c),
          Nat.fib (Nat.card c + 2) :=
  affineB_natCard_booleanAbove hn (affineBCoxeterSystem n) v

/-- Specialization of the local Boolean-interval count to `affineBCoxeterSystem n`
(`finprod` form). -/
theorem affineBCoxeterSystem_natCard_booleanAbove_finprod {n : ℕ} (hn : 3 ≤ n)
    (v : (affineBCoxeterMatrix n).Group) :
    Nat.card {w : (affineBCoxeterMatrix n).Group //
        IsBooleanRightWeakInterval (affineBCoxeterSystem n) v w} =
      typeDSeq (degThreeCompCard ((affineBCoxeterMatrix n).graph.induce
          {s : Fin (n + 1) | s ∉ rightDescentSet (affineBCoxeterSystem n) v})) *
        ∏ᶠ (c : ((affineBCoxeterMatrix n).graph.induce
            {s : Fin (n + 1) | s ∉ rightDescentSet (affineBCoxeterSystem n) v}).ConnectedComponent)
          (_ : ¬ HasDegThreeVertex ((affineBCoxeterMatrix n).graph.induce
            {s : Fin (n + 1) | s ∉ rightDescentSet (affineBCoxeterSystem n) v}) c),
          Nat.fib (Nat.card c + 2) :=
  affineB_natCard_booleanAbove_finprod hn (affineBCoxeterSystem n) v

/-! ### Section 4.3: Affine Type $\tilde{C}_n$ -/

/-- Coxeter matrix of affine type $\tilde{C}_n$ on `Fin (n + 1)`. For `2 ≤ n`, the two end bonds
`(0, 1)` and `(n - 1, n)` carry entry `4`, interior consecutive bonds carry entry `3`, and all
non-consecutive distinct pairs carry entry `2`. -/
def affineCCoxeterMatrix (n : ℕ) : CoxeterMatrix (Fin (n + 1)) where
  M := Matrix.of fun i j : Fin (n + 1) ↦
    if i = j then 1
    else if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = 1) ∨
        ((i : ℕ) + 1 = n ∧ (j : ℕ) = n) ∨ ((j : ℕ) + 1 = n ∧ (i : ℕ) = n) then 4
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 3 else 2
  isSymm := by
    unfold Matrix.IsSymm; ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [hij, Ne.symm hij, ↓reduceIte]
      have h4s : (((j : ℕ) = 0 ∧ (i : ℕ) = 1) ∨ ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨
            ((j : ℕ) + 1 = n ∧ (i : ℕ) = n) ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) = n)) ↔
          (((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = 1) ∨
            ((i : ℕ) + 1 = n ∧ (j : ℕ) = n) ∨ ((j : ℕ) + 1 = n ∧ (i : ℕ) = n)) :=
        ⟨fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h
             | .inr (.inr (.inl h)) => .inr (.inr (.inr h))
             | .inr (.inr (.inr h)) => .inr (.inr (.inl h)),
         fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h
             | .inr (.inr (.inl h)) => .inr (.inr (.inr h))
             | .inr (.inr (.inr h)) => .inr (.inr (.inl h))⟩
      have h3s : ((j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ)) ↔
          ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := Or.comm
      simp only [h4s, h3s]
  diagonal _ := by simp
  off_diagonal _ _ hij := by simp only [Matrix.of_apply, hij, ↓reduceIte]; split_ifs <;> decide

/-- Canonical diagram Coxeter system of affine type $\tilde{C}_n$. -/
def affineCCoxeterSystem (n : ℕ) :
    CoxeterSystem (affineCCoxeterMatrix n) (affineCCoxeterMatrix n).Group :=
  (affineCCoxeterMatrix n).toCoxeterSystem

/-- Explicit entry formula for `affineCCoxeterMatrix n`. -/
theorem affineCCoxeterMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    affineCCoxeterMatrix n i j =
      if i = j then 1
      else if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = 1) ∨
          ((i : ℕ) + 1 = n ∧ (j : ℕ) = n) ∨ ((j : ℕ) + 1 = n ∧ (i : ℕ) = n) then 4
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 3 else 2 := by rfl

/-- Omitting edge weights, `(affineCCoxeterMatrix n).graph` is `SimpleGraph.pathGraph (n + 1)`. -/
@[simp] theorem affineCCoxeterMatrix_graph (n : ℕ) :
    (affineCCoxeterMatrix n).graph = SimpleGraph.pathGraph (n + 1) := by
  ext i j; rw [CoxeterMatrix.graph_adj, SimpleGraph.pathGraph_adj, affineCCoxeterMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
    split_ifs with h4 h3
    · exact ⟨fun _ ↦ by rcases h4 with h | h | h | h <;> omega, fun _ ↦ by decide⟩
    · exact ⟨fun _ ↦ h3, fun _ ↦ by decide⟩
    · exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ False.elim (h3 h)⟩

/-- Polymorphic local Boolean-interval count in type $\tilde{C}_n$ (`Finset.prod` form): for all
`n : ℕ` (in particular `2 ≤ n`) and any `v : W`, the number of Boolean right weak intervals
`[v, w]` equals `∏ c, Nat.fib (Nat.card c + 2)` over the connected components of the induced
subgraph on `{s | s ∉ rightDescentSet cs v}`. -/
theorem affineC_natCard_booleanAbove {n : ℕ} {W : Type*} [Group W]
    (cs : CoxeterSystem (affineCCoxeterMatrix n) W) (v : W)
    [Fintype ((affineCCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent] :
    Nat.card {w : W // IsBooleanRightWeakInterval cs v w} =
      ∏ c : ((affineCCoxeterMatrix n).graph.induce
          {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  rw [natCard_isBooleanAbove_eq_indepTotalCard]
  let U : Set (Fin (n + 1)) := {s : Fin (n + 1) | s ∉ rightDescentSet cs v}
  have hacyc : ((affineCCoxeterMatrix n).graph.induce U).IsAcyclic := by
    rw [affineCCoxeterMatrix_graph]; exact (SimpleGraph.isAcyclic_pathGraph (n + 1)).induce U
  have hdeg : ∀ u : U, (((affineCCoxeterMatrix n).graph.induce U).neighborSet u).ncard ≤ 2 := by
    intro u
    have hsub : Subtype.val '' ((affineCCoxeterMatrix n).graph.induce U).neighborSet u ⊆
        (SimpleGraph.cycleGraph (n + 1)).neighborSet u.1 := fun _ ⟨y, hy, hyx⟩ ↦ hyx ▸ by
      have hy' : (affineCCoxeterMatrix n).graph.Adj u.1 y.1 := hy
      rw [affineCCoxeterMatrix_graph] at hy'; exact SimpleGraph.pathGraph_le_cycleGraph hy'
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine (Set.ncard_le_ncard hsub).trans ?_
    rcases n with _ | m
    · simp [SimpleGraph.cycleGraph_one_eq_bot]
    · rw [SimpleGraph.cycleGraph_neighborSet]; exact (Set.ncard_insert_le _ _).trans (by simp)
  exact indepTotalCard_eq_prod_fib_of_isAcyclic_of_degree_le_two hacyc hdeg

/-- Polymorphic local Boolean-interval count in type $\tilde{C}_n$ (`finprod` form). -/
theorem affineC_natCard_booleanAbove_finprod {n : ℕ} {W : Type*} [Group W]
    (cs : CoxeterSystem (affineCCoxeterMatrix n) W) (v : W) :
    Nat.card {w : W // IsBooleanRightWeakInterval cs v w} =
      ∏ᶠ c : ((affineCCoxeterMatrix n).graph.induce
          {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  let H := (affineCCoxeterMatrix n).graph.induce {s : Fin (n + 1) | s ∉ rightDescentSet cs v}
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ := Fintype.ofFinite H.ConnectedComponent
  rw [affineC_natCard_booleanAbove cs v, finprod_eq_prod_of_fintype]

/-- Explicit `RightWeakLE`-qualified local Boolean-interval count in type $\tilde{C}_n$. -/
theorem affineC_natCard_rightWeakLE_booleanAbove {n : ℕ} {W : Type*} [Group W]
    (cs : CoxeterSystem (affineCCoxeterMatrix n) W) (v : W)
    [Fintype ((affineCCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent] :
    Nat.card {w : W // cs.RightWeakLE v w ∧ IsBooleanRightWeakInterval cs v w} =
      ∏ c : ((affineCCoxeterMatrix n).graph.induce
          {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  rw [natCard_rightWeakLE_booleanAbove_eq_indepTotalCard,
    ← natCard_isBooleanAbove_eq_indepTotalCard, affineC_natCard_booleanAbove cs v]

/-- Specialization of the local Boolean-interval count to `affineCCoxeterSystem n`. -/
theorem affineCCoxeterSystem_natCard_booleanAbove {n : ℕ} (v : (affineCCoxeterMatrix n).Group)
    [Fintype ((affineCCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet (affineCCoxeterSystem n) v}).ConnectedComponent] :
    Nat.card {w : (affineCCoxeterMatrix n).Group //
        IsBooleanRightWeakInterval (affineCCoxeterSystem n) v w} =
      ∏ c : ((affineCCoxeterMatrix n).graph.induce
          {s : Fin (n + 1) | s ∉ rightDescentSet (affineCCoxeterSystem n) v}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) :=
  affineC_natCard_booleanAbove (affineCCoxeterSystem n) v

/-- Specialization of the `finprod` local count to `affineCCoxeterSystem n`. -/
theorem affineCCoxeterSystem_natCard_booleanAbove_finprod {n : ℕ}
    (v : (affineCCoxeterMatrix n).Group) :
    Nat.card {w : (affineCCoxeterMatrix n).Group //
        IsBooleanRightWeakInterval (affineCCoxeterSystem n) v w} =
      ∏ᶠ c : ((affineCCoxeterMatrix n).graph.induce
          {s : Fin (n + 1) | s ∉ rightDescentSet (affineCCoxeterSystem n) v}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) :=
  affineC_natCard_booleanAbove_finprod (affineCCoxeterSystem n) v

/-! ### Section 4.4: Affine Type $\tilde{D}_n$ -/

/-- Disjoint union of two simple graphs `G₁` and `G₂` on `V₁ ⊕ V₂`, used to decompose proper
induced subgraphs of `(affineDCoxeterMatrix n).graph` across a deleted spine vertex. -/
def affineDSumGraph {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj
    | Sum.inl x₁, Sum.inl x₂ => G₁.Adj x₁ x₂
    | Sum.inr y₁, Sum.inr y₂ => G₂.Adj y₁ y₂
    | Sum.inl _, Sum.inr _ => False
    | Sum.inr _, Sum.inl _ => False
  symm := ⟨by rintro (x₁ | y₁) (x₂ | y₂) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun | .inl x, h => G₁.loopless.irrefl x h | .inr y, h => G₂.loopless.irrefl y h⟩

/-- Adjacency characterization of `affineDSumGraph` on left summand vertices. -/
@[simp] theorem affineDSumGraph_adj_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x₁ x₂ : V₁} :
    (affineDSumGraph G₁ G₂).Adj (Sum.inl x₁) (Sum.inl x₂) ↔ G₁.Adj x₁ x₂ := by rfl

/-- Adjacency characterization of `affineDSumGraph` on right summand vertices. -/
@[simp] theorem affineDSumGraph_adj_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {y₁ y₂ : V₂} :
    (affineDSumGraph G₁ G₂).Adj (Sum.inr y₁) (Sum.inr y₂) ↔ G₂.Adj y₁ y₂ := by rfl

private def affineDSumSwapIso {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    affineDSumGraph G₁ G₂ ≃g affineDSumGraph G₂ G₁ :=
  { toEquiv := Equiv.sumComm V₁ V₂, map_rel_iff' := by rintro (x₁ | y₁) (x₂ | y₂) <;> rfl }

private theorem walk_affineDSumGraph_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {a z : V₁ ⊕ V₂} (p : (affineDSumGraph G₁ G₂).Walk a z) :
    ∀ {x : V₁}, a = Sum.inl x → ∃ x' : V₁, z = Sum.inl x' ∧ G₁.Reachable x x' := by
  induction p with
  | nil => exact fun hx ↦ ⟨_, hx, .rfl⟩
  | @cons _ v _ hadj _ ih =>
    rintro x rfl; cases v with
    | inl x₁ => obtain ⟨x', rfl, hr⟩ := ih rfl
                exact ⟨x', rfl, (show G₁.Adj x x₁ from hadj).reachable.trans hr⟩
    | inr _ => exact False.elim hadj

private theorem walk_affineDSumGraph_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {a z : V₁ ⊕ V₂} (p : (affineDSumGraph G₁ G₂).Walk a z) :
    ∀ {y : V₂}, a = Sum.inr y → ∃ y' : V₂, z = Sum.inr y' ∧ G₂.Reachable y y' := by
  induction p with
  | nil => exact fun hy ↦ ⟨_, hy, .rfl⟩
  | @cons _ v _ hadj _ ih =>
    rintro y rfl; cases v with
    | inl _ => exact False.elim hadj
    | inr y₁ => obtain ⟨y', rfl, hr⟩ := ih rfl
                exact ⟨y', rfl, (show G₂.Adj y y₁ from hadj).reachable.trans hr⟩

private theorem reachable_affineDSumGraph_inl_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {x₁ x₂ : V₁} :
    (affineDSumGraph G₁ G₂).Reachable (Sum.inl x₁) (Sum.inl x₂) ↔ G₁.Reachable x₁ x₂ :=
  ⟨fun ⟨p⟩ ↦ let ⟨_, hx', hr⟩ := walk_affineDSumGraph_inl p rfl; Sum.inl.inj hx' ▸ hr,
   fun ⟨q⟩ ↦ ⟨q.map ⟨Sum.inl, fun h ↦ h⟩⟩⟩

private theorem reachable_affineDSumGraph_inr_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {y₁ y₂ : V₂} :
    (affineDSumGraph G₁ G₂).Reachable (Sum.inr y₁) (Sum.inr y₂) ↔ G₂.Reachable y₁ y₂ :=
  ⟨fun ⟨p⟩ ↦ let ⟨_, hy', hr⟩ := walk_affineDSumGraph_inr p rfl; Sum.inr.inj hy' ▸ hr,
   fun ⟨q⟩ ↦ ⟨q.map ⟨Sum.inr, fun h ↦ h⟩⟩⟩

private def sumGraphConnectedComponentEquiv {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) :
    G₁.ConnectedComponent ⊕ G₂.ConnectedComponent ≃
      (affineDSumGraph G₁ G₂).ConnectedComponent where
  toFun
    | Sum.inl c₁ => Quot.lift (fun x ↦ (affineDSumGraph G₁ G₂).connectedComponentMk (Sum.inl x))
        (fun _ _ h ↦ SimpleGraph.ConnectedComponent.sound (reachable_affineDSumGraph_inl_iff.mpr h))
        c₁
    | Sum.inr c₂ => Quot.lift (fun y ↦ (affineDSumGraph G₁ G₂).connectedComponentMk (Sum.inr y))
        (fun _ _ h ↦ SimpleGraph.ConnectedComponent.sound (reachable_affineDSumGraph_inr_iff.mpr h))
        c₂
  invFun := Quot.lift
    (fun | Sum.inl x => Sum.inl (G₁.connectedComponentMk x)
         | Sum.inr y => Sum.inr (G₂.connectedComponentMk y))
    (by rintro (x₁ | y₁) (x₂ | y₂) h
        · exact congrArg Sum.inl
            (SimpleGraph.ConnectedComponent.sound (reachable_affineDSumGraph_inl_iff.mp h))
        · exact False.elim (Sum.inl_ne_inr (walk_affineDSumGraph_inl h.some rfl).choose_spec.1.symm)
        · exact False.elim (Sum.inl_ne_inr (walk_affineDSumGraph_inr h.some rfl).choose_spec.1)
        · exact congrArg Sum.inr
            (SimpleGraph.ConnectedComponent.sound (reachable_affineDSumGraph_inr_iff.mp h)))
  left_inv := fun | .inl c₁ => c₁.ind fun _ ↦ rfl | .inr c₂ => c₂.ind fun _ ↦ rfl
  right_inv := Quot.ind (by rintro (x | y) <;> rfl)

private def sumGraphCompInlIso {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (c₁ : G₁.ConnectedComponent) :
    (sumGraphConnectedComponentEquiv G₁ G₂ (Sum.inl c₁)).toSimpleGraph ≃g c₁.toSimpleGraph := by
  have hmem : ∀ z : V₁ ⊕ V₂,
      z ∈ sumGraphConnectedComponentEquiv G₁ G₂ (Sum.inl c₁) ↔ ∃ x ∈ c₁, z = Sum.inl x := by
    refine c₁.ind fun x₀ z ↦ ?_
    change (affineDSumGraph G₁ G₂).connectedComponentMk z =
        (affineDSumGraph G₁ G₂).connectedComponentMk (Sum.inl x₀) ↔
      ∃ x, G₁.connectedComponentMk x = G₁.connectedComponentMk x₀ ∧ z = Sum.inl x
    cases z with
    | inl x =>
      simp only [SimpleGraph.ConnectedComponent.eq, reachable_affineDSumGraph_inl_iff]
      exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨_, h, heq⟩ ↦ (Sum.inl.inj heq).symm ▸ h⟩
    | inr y =>
      exact ⟨fun h ↦ False.elim (Sum.inl_ne_inr
        (walk_affineDSumGraph_inr (SimpleGraph.ConnectedComponent.exact h).some rfl).choose_spec.1),
        fun ⟨_, _, hz⟩ ↦ False.elim (Sum.inl_ne_inr hz.symm)⟩
  exact
    { toFun := fun u ↦ match hu : u.1 with
        | Sum.inl x => ⟨x, let ⟨_, hx', hzx⟩ := (hmem _).mp (hu ▸ u.2); Sum.inl.inj hzx ▸ hx'⟩
        | Sum.inr _ => False.elim
            (let ⟨_, _, hz⟩ := (hmem _).mp (hu ▸ u.2); Sum.inl_ne_inr hz.symm)
      invFun := fun x ↦ ⟨Sum.inl x.1, (hmem _).mpr ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun ⟨z, hz⟩ ↦ by obtain ⟨_, _, rfl⟩ := (hmem z).mp hz; rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u₁ u₂} ↦ by
        obtain ⟨x₁, _, h₁⟩ := (hmem u₁.1).mp u₁.2; obtain ⟨x₂, _, h₂⟩ := (hmem u₂.1).mp u₂.2
        rcases u₁ with ⟨z₁, _⟩; rcases u₂ with ⟨z₂, _⟩
        dsimp only at h₁ h₂; subst h₁; subst h₂; rfl }

private def isoCompToSimpleGraph {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (c : G₁.ConnectedComponent) :
    c.toSimpleGraph ≃g (e.connectedComponentEquiv c).toSimpleGraph :=
  { toEquiv := c.isoEquivSupp e, map_rel_iff' := fun {_ _} ↦ e.map_adj_iff }
private def compEqIso {V : Type*} {G : SimpleGraph V} {c₁ c₂ : G.ConnectedComponent}
    (h : c₁ = c₂) : c₁.toSimpleGraph ≃g c₂.toSimpleGraph :=
  { toFun := fun u ↦ ⟨u.1, h ▸ u.2⟩, invFun := fun u ↦ ⟨u.1, h.symm ▸ u.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
private def sumGraphCompInrIso {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (c₂ : G₂.ConnectedComponent) :
    (sumGraphConnectedComponentEquiv G₁ G₂ (Sum.inr c₂)).toSimpleGraph ≃g c₂.toSimpleGraph := by
  have heq : (affineDSumSwapIso G₁ G₂).connectedComponentEquiv
      (sumGraphConnectedComponentEquiv G₁ G₂ (Sum.inr c₂)) =
      sumGraphConnectedComponentEquiv G₂ G₁ (Sum.inl c₂) := c₂.ind fun _ ↦ rfl
  exact (isoCompToSimpleGraph (affineDSumSwapIso G₁ G₂) _).trans
    ((compEqIso heq).trans (sumGraphCompInlIso G₂ G₁ c₂))
private theorem hasDegThreeVertex_iff_of_toSimpleGraphIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {c₁ : G₁.ConnectedComponent} {c₂ : G₂.ConnectedComponent}
    (e : c₁.toSimpleGraph ≃g c₂.toSimpleGraph) :
    HasDegThreeVertex G₁ c₁ ↔ HasDegThreeVertex G₂ c₂ := by
  rw [hasDegThreeVertex_iff_toSimpleGraph, hasDegThreeVertex_iff_toSimpleGraph]
  have himg (x : c₁) : c₂.toSimpleGraph.neighborSet (e x) = e '' c₁.toSimpleGraph.neighborSet x :=
    Set.ext fun y ↦ ⟨fun h ↦ ⟨e.symm y, e.map_adj_iff.mp (by simpa using h), by simp⟩,
      fun ⟨z, hz, hze⟩ ↦ hze ▸ e.map_adj_iff.mpr hz⟩
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨e x, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨e.symm y, ?_⟩⟩
  · rwa [himg, Set.ncard_image_of_injective _ e.injective]
  · have hy' := himg (e.symm y); rw [e.apply_symm_apply] at hy'
    rwa [← Set.ncard_image_of_injective _ e.injective, ← hy']
private theorem indepTotalCard_split_vertex {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    indepTotalCard G = indepTotalCard (G.induce ({v}ᶜ : Set V)) +
      indepTotalCard (G.induce (({v} ∪ G.neighborSet v)ᶜ : Set V)) := by
  classical
  rw [indepTotalCard_def, indepTotalCard_def, indepTotalCard_def, ← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun ⟨I, hI⟩ ↦
        if v ∈ I then
          Sum.inr ⟨Subtype.val ⁻¹' I, fun _ hx _ hy hne ↦ hI hx hy (Subtype.coe_ne_coe.mpr hne)⟩
        else
          Sum.inl ⟨Subtype.val ⁻¹' I, fun _ hx _ hy hne ↦ hI hx hy (Subtype.coe_ne_coe.mpr hne)⟩
      invFun
        | Sum.inl ⟨J, hJ⟩ => ⟨Subtype.val '' J, by
            rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
            exact hJ hx hy (fun h ↦ hne (congrArg Subtype.val h))⟩
        | Sum.inr ⟨J, hJ⟩ => ⟨insert v (Subtype.val '' J), by
            rintro a (rfl | ⟨x, hx, rfl⟩) b (rfl | ⟨y, hy, rfl⟩) hab hadj
            · exact hab rfl
            · exact y.2 (Or.inr hadj)
            · exact x.2 (Or.inr hadj.symm)
            · exact hJ hx hy (fun h ↦ hab (congrArg Subtype.val h)) hadj⟩
      left_inv := fun ⟨I, hI⟩ ↦ by
        dsimp only; split_ifs with hv
        · apply Subtype.ext; ext z; simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_preimage]
          refine ⟨by rintro (rfl | ⟨_, hu, rfl⟩) <;> assumption, fun hz ↦ ?_⟩
          exact (eq_or_ne z v).elim Or.inl fun hzv ↦
            Or.inr ⟨⟨z, fun h ↦ h.elim hzv (hI hv hz hzv.symm)⟩, hz, rfl⟩
        · apply Subtype.ext; ext z; simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨_, hu, huz⟩ ↦ huz ▸ hu, fun hz ↦ ⟨⟨z, fun h ↦ hv (h ▸ hz)⟩, hz, rfl⟩⟩
      right_inv
        | Sum.inl ⟨J, _⟩ => by
          have hv : v ∉ Subtype.val '' J := fun ⟨u, _, h⟩ ↦ u.2 h
          simp only [hv, ↓reduceIte, Sum.inl.injEq]
          exact Subtype.ext (Set.preimage_image_eq J Subtype.val_injective)
        | Sum.inr ⟨J, _⟩ => by
          simp only [Set.mem_insert v _, ↓reduceIte, Sum.inr.injEq]; apply Subtype.ext; ext u
          simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_image, Subtype.coe_inj,
            exists_eq_right]
          exact ⟨fun h ↦ h.resolve_left fun huv ↦ u.2 (Or.inl huv), Or.inr⟩ }

/-- Coxeter matrix of affine type $\tilde{D}_n$ on `Fin (n + 1)`. For `4 ≤ n`, left fork leaves
`0, 1` commute (`M 0 1 = 2`) and have entry `3` with `2`, right fork leaves `n - 1, n` commute
(`M (n - 1) n = 2`) and have entry `3` with `n - 2`, consecutive spine pairs `i, i + 1` with
`2 ≤ i` and `i + 2 ≤ n` have entry `3`, and all other distinct pairs have entry `2`. -/
def affineDCoxeterMatrix (n : ℕ) : CoxeterMatrix (Fin (n + 1)) where
  M := Matrix.of fun i j : Fin (n + 1) ↦
    if i = j then 1
    else if (((i : ℕ) ≤ 1 ∧ (j : ℕ) = 2) ∨ ((j : ℕ) ≤ 1 ∧ (i : ℕ) = 2)) ∨
        (4 ≤ n ∧ ((((i : ℕ) + 1 = n ∨ (i : ℕ) = n) ∧ (j : ℕ) + 2 = n) ∨
          (((j : ℕ) + 1 = n ∨ (j : ℕ) = n) ∧ (i : ℕ) + 2 = n))) ∨
        (2 ≤ (i : ℕ) ∧ 2 ≤ (j : ℕ) ∧ (i : ℕ) + 2 ≤ n ∧ (j : ℕ) + 2 ≤ n ∧
          ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))
      then 3 else 2
  isSymm := by
    unfold Matrix.IsSymm; ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [hij, Ne.symm hij, ↓reduceIte]
      have h1s : (((j : ℕ) ≤ 1 ∧ (i : ℕ) = 2) ∨ ((i : ℕ) ≤ 1 ∧ (j : ℕ) = 2)) ↔
          (((i : ℕ) ≤ 1 ∧ (j : ℕ) = 2) ∨ ((j : ℕ) ≤ 1 ∧ (i : ℕ) = 2)) := Or.comm
      have h2s : ((((j : ℕ) + 1 = n ∨ (j : ℕ) = n) ∧ (i : ℕ) + 2 = n) ∨
            (((i : ℕ) + 1 = n ∨ (i : ℕ) = n) ∧ (j : ℕ) + 2 = n)) ↔
          ((((i : ℕ) + 1 = n ∨ (i : ℕ) = n) ∧ (j : ℕ) + 2 = n) ∨
            (((j : ℕ) + 1 = n ∨ (j : ℕ) = n) ∧ (i : ℕ) + 2 = n)) := Or.comm
      have h3s : (2 ≤ (j : ℕ) ∧ 2 ≤ (i : ℕ) ∧ (j : ℕ) + 2 ≤ n ∧ (i : ℕ) + 2 ≤ n ∧
            ((j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ))) ↔
          (2 ≤ (i : ℕ) ∧ 2 ≤ (j : ℕ) ∧ (i : ℕ) + 2 ≤ n ∧ (j : ℕ) + 2 ≤ n ∧
            ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ))) :=
        ⟨fun ⟨a, b, c, d, e⟩ ↦ ⟨b, a, d, c, e.symm⟩,
         fun ⟨a, b, c, d, e⟩ ↦ ⟨b, a, d, c, e.symm⟩⟩
      simp only [h1s, h2s, h3s]
  diagonal _ := by simp
  off_diagonal _ _ hij := by simp only [Matrix.of_apply, hij, ↓reduceIte]; split_ifs <;> decide

/-- Canonical diagram Coxeter system of affine type $\tilde{D}_n$. -/
def affineDCoxeterSystem (n : ℕ) :
    CoxeterSystem (affineDCoxeterMatrix n) (affineDCoxeterMatrix n).Group :=
  (affineDCoxeterMatrix n).toCoxeterSystem

/-- Explicit entry formula for `affineDCoxeterMatrix n`. -/
theorem affineDCoxeterMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    affineDCoxeterMatrix n i j =
      if i = j then 1
      else if (((i : ℕ) ≤ 1 ∧ (j : ℕ) = 2) ∨ ((j : ℕ) ≤ 1 ∧ (i : ℕ) = 2)) ∨
          (4 ≤ n ∧ ((((i : ℕ) + 1 = n ∨ (i : ℕ) = n) ∧ (j : ℕ) + 2 = n) ∨
            (((j : ℕ) + 1 = n ∨ (j : ℕ) = n) ∧ (i : ℕ) + 2 = n))) ∨
          (2 ≤ (i : ℕ) ∧ 2 ≤ (j : ℕ) ∧ (i : ℕ) + 2 ≤ n ∧ (j : ℕ) + 2 ≤ n ∧
            ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))
        then 3 else 2 := by rfl

/-- Adjacency characterization of `(affineDCoxeterMatrix n).graph` for `4 ≤ n`. -/
theorem affineDCoxeterGraph_adj {n : ℕ} (hn : 4 ≤ n) {i j : Fin (n + 1)} :
    (affineDCoxeterMatrix n).graph.Adj i j ↔
      (((i : ℕ) ≤ 1 ∧ (j : ℕ) = 2) ∨ ((j : ℕ) ≤ 1 ∧ (i : ℕ) = 2)) ∨
        ((((i : ℕ) + 1 = n ∨ (i : ℕ) = n) ∧ (j : ℕ) + 2 = n) ∨
          (((j : ℕ) + 1 = n ∨ (j : ℕ) = n) ∧ (i : ℕ) + 2 = n)) ∨
        (2 ≤ (i : ℕ) ∧ 2 ≤ (j : ℕ) ∧ (i : ℕ) + 2 ≤ n ∧ (j : ℕ) + 2 ≤ n ∧
          ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ))) := by
  rw [CoxeterMatrix.graph_adj, affineDCoxeterMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, false_iff]
    rintro ((h | h) | (h | h) | ⟨_, _, _, _, h⟩) <;> omega
  · simp only [hij, ne_eq, not_false_eq_true, true_and, ↓reduceIte, hn]
    split_ifs with h3
    · exact ⟨fun _ ↦ h3, fun _ ↦ by decide⟩
    · exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ False.elim (h3 h)⟩

private theorem affineDRev_adj_imp {n : ℕ} (hn : 4 ≤ n) {i j : Fin (n + 1)}
    (hadj : (affineDCoxeterMatrix n).graph.Adj i j) :
    (affineDCoxeterMatrix n).graph.Adj (Fin.revPerm i) (Fin.revPerm j) := by
  rw [affineDCoxeterGraph_adj hn] at hadj ⊢; simp only [Fin.revPerm_apply, Fin.val_rev]
  have hi := i.isLt; have hj := j.isLt
  rcases hadj with (h | h) | (h | h) | ⟨h1, h2, h3, h4, h5 | h5⟩
  · exact Or.inr (Or.inl (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inl (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, Or.inr (by omega)⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩)

private def affineDRevIso {n : ℕ} (hn : 4 ≤ n) :
    (affineDCoxeterMatrix n).graph ≃g (affineDCoxeterMatrix n).graph :=
  { toEquiv := Fin.revPerm
    map_rel_iff' := fun {_ _} ↦ ⟨fun h ↦ by simpa using affineDRev_adj_imp hn h,
      affineDRev_adj_imp hn⟩ }

private def swapRightVal (n x : ℕ) : ℕ := if x + 1 = n then n else if x = n then n - 1 else x

private def affineDSwapRightEquiv {n : ℕ} (hn : 4 ≤ n) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun i := ⟨swapRightVal n i.val, by unfold swapRightVal; have := i.isLt; split_ifs <;> omega⟩
  invFun i := ⟨swapRightVal n i.val, by unfold swapRightVal; have := i.isLt; split_ifs <;> omega⟩
  left_inv i := by ext; dsimp only [swapRightVal]; have := i.isLt; split_ifs <;> omega
  right_inv i := by ext; dsimp only [swapRightVal]; have := i.isLt; split_ifs <;> omega

@[simp] private theorem affineDSwapRightEquiv_val {n : ℕ} (hn : 4 ≤ n) (i : Fin (n + 1)) :
    (affineDSwapRightEquiv hn i : ℕ) = swapRightVal n (i : ℕ) := rfl

private theorem affineDSwapRight_adj_imp {n : ℕ} (hn : 4 ≤ n) {i j : Fin (n + 1)}
    (hadj : (affineDCoxeterMatrix n).graph.Adj i j) :
    (affineDCoxeterMatrix n).graph.Adj (affineDSwapRightEquiv hn i)
      (affineDSwapRightEquiv hn j) := by
  rw [affineDCoxeterGraph_adj hn] at hadj ⊢
  rw [affineDSwapRightEquiv_val, affineDSwapRightEquiv_val]
  have hfix (x : ℕ) (hx : x + 2 ≤ n) : swapRightVal n x = x := by
    unfold swapRightVal; split_ifs <;> omega
  have hleaf (x : ℕ) (hx : x + 1 = n ∨ x = n) :
      swapRightVal n x + 1 = n ∨ swapRightVal n x = n := by unfold swapRightVal; split_ifs <;> omega
  rcases hadj with (h | h) | (h | h) | ⟨h1, h2, h3, h4, h5⟩
  · rw [hfix i.val (by omega), hfix j.val (by omega)]; exact Or.inl (Or.inl h)
  · rw [hfix i.val (by omega), hfix j.val (by omega)]; exact Or.inl (Or.inr h)
  · rw [hfix j.val (by omega)]; exact Or.inr (Or.inl (Or.inl ⟨hleaf i.val h.1, h.2⟩))
  · rw [hfix i.val (by omega)]; exact Or.inr (Or.inl (Or.inr ⟨hleaf j.val h.1, h.2⟩))
  · rw [hfix i.val h3, hfix j.val h4]; exact Or.inr (Or.inr ⟨h1, h2, h3, h4, h5⟩)

private def affineDSwapRightLeavesIso {n : ℕ} (hn : 4 ≤ n) :
    (affineDCoxeterMatrix n).graph ≃g (affineDCoxeterMatrix n).graph where
  toEquiv := affineDSwapRightEquiv hn
  map_rel_iff' := fun {i j} ↦
    ⟨fun h ↦ by
      have h' := affineDSwapRight_adj_imp hn h
      have hi : affineDSwapRightEquiv hn (affineDSwapRightEquiv hn i) = i :=
        (affineDSwapRightEquiv hn).left_inv i
      have hj : affineDSwapRightEquiv hn (affineDSwapRightEquiv hn j) = j :=
        (affineDSwapRightEquiv hn).left_inv j
      rwa [hi, hj] at h', affineDSwapRight_adj_imp hn⟩

private def affineDPrefixIsoTypeD {n k : ℕ} (hn : 4 ≤ n) (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n ∨ k = n) :
    ((affineDCoxeterMatrix n).graph.induce {x : Fin (n + 1) | (x : ℕ) < k}) ≃g
      (typeDCoxeterMatrix k).graph where
  toFun u := ⟨u.1.val, u.2.trans_eq (typeDNumGen_eq_self hk2).symm⟩
  invFun j := ⟨⟨j.val, by have := j.isLt.trans_eq (typeDNumGen_eq_self hk2); omega⟩,
    j.isLt.trans_eq (typeDNumGen_eq_self hk2)⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := fun {u₁ u₂} ↦ by
    change (typeDCoxeterMatrix k).graph.Adj
        ⟨u₁.1.val, u₁.2.trans_eq (typeDNumGen_eq_self hk2).symm⟩
        ⟨u₂.1.val, u₂.2.trans_eq (typeDNumGen_eq_self hk2).symm⟩ ↔
      (affineDCoxeterMatrix n).graph.Adj u₁.1 u₂.1
    rw [typeDCoxeterGraph_adj_iff_fork_or_tail, affineDCoxeterGraph_adj hn]
    have h1 : (u₁.1 : ℕ) < k := u₁.2; have h2 : (u₂.1 : ℕ) < k := u₂.2; dsimp only; constructor
    · rintro (hf1 | hf2 | ⟨ht1, ht2, ht3⟩)
      · exact Or.inl (Or.inl ⟨by omega, hf1.2⟩)
      · exact Or.inl (Or.inr ⟨by omega, hf2.2⟩)
      · rcases hkn with hle | rfl
        · exact Or.inr (Or.inr ⟨ht1, ht2, by omega, by omega, ht3⟩)
        · rcases ht3 with hab | hba
          · by_cases hy : (u₂.1 : ℕ) + 2 ≤ k
            · exact Or.inr (Or.inr ⟨ht1, ht2, by omega, hy, Or.inl hab⟩)
            · exact Or.inr (Or.inl (Or.inr ⟨Or.inl (by omega), by omega⟩))
          · by_cases hx : (u₁.1 : ℕ) + 2 ≤ k
            · exact Or.inr (Or.inr ⟨ht1, ht2, hx, by omega, Or.inr hba⟩)
            · exact Or.inr (Or.inl (Or.inl ⟨Or.inl (by omega), by omega⟩))
    · rintro ((hf1 | hf2) | (hr1 | hr2) | ⟨hs1, hs2, _, _, hs5⟩)
      · exact Or.inl ⟨by omega, hf1.2⟩
      · exact Or.inr (Or.inl ⟨by omega, hf2.2⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, Or.inr (by omega)⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, Or.inl (by omega)⟩)
      · exact Or.inr (Or.inr ⟨hs1, hs2, hs5⟩)

/-- For `4 ≤ n`, the total number of independent vertex subsets of `(affineDCoxeterMatrix n).graph`
is `typeDSeq n + 2 * typeDSeq (n - 2)`. -/
theorem indepTotalCard_affineDCoxeterGraph {n : ℕ} (hn : 4 ≤ n) :
    indepTotalCard (affineDCoxeterMatrix n).graph = typeDSeq n + 2 * typeDSeq (n - 2) := by
  let G := (affineDCoxeterMatrix n).graph
  rw [indepTotalCard_split_vertex G (Fin.last n)]
  have h1_set : ({Fin.last n}ᶜ : Set (Fin (n + 1))) = {x : Fin (n + 1) | (x : ℕ) < n} := by
    ext x; have := x.isLt
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_last,
      Set.mem_ofPred_eq]; omega
  have h1 : indepTotalCard (G.induce ({Fin.last n}ᶜ : Set (Fin (n + 1)))) = typeDSeq n := by
    rw [indepTotalCard_congr (induceCongrIso G h1_set),
      indepTotalCard_congr (affineDPrefixIsoTypeD hn (by omega) (Or.inr rfl)),
      indepTotalCard_typeDCoxeterGraph]
  let R : Set (Fin (n + 1)) := ({Fin.last n} ∪ G.neighborSet (Fin.last n))ᶜ
  have hmemR (x : Fin (n + 1)) : x ∈ R ↔ (x : ℕ) < n - 2 ∨ (x : ℕ) + 1 = n := by
    have hx := x.isLt
    simp only [R, G, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
      SimpleGraph.mem_neighborSet, affineDCoxeterGraph_adj hn, Fin.ext_iff, Fin.val_last]
    refine ⟨fun hnot ↦ ?_, ?_⟩
    · by_cases hlt : (x : ℕ) < n - 2
      · exact Or.inl hlt
      · have : (x : ℕ) ≠ n := fun h ↦ hnot (Or.inl h)
        have : (x : ℕ) + 2 ≠ n := fun h ↦
          hnot (Or.inr (Or.inr (Or.inl (Or.inl ⟨Or.inr trivial, h⟩))))
        exact Or.inr (by omega)
    · rintro (hlt | heq) (hxn | (h | h) | (h | h) | h) <;> omega
  let rLeaf : R := ⟨⟨n - 1, by omega⟩, (hmemR _).mpr (Or.inr (by dsimp only; omega))⟩
  have hleaf_iso : (G.induce R).neighborSet rLeaf = ∅ := by
    ext u; simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    intro hadj
    have hadj' := (affineDCoxeterGraph_adj hn).mp (show G.Adj rLeaf.1 u.1 from hadj)
    have huR := (hmemR u.1).mp u.2; dsimp only [rLeaf] at hadj'
    rcases hadj' with (h | h) | (h | h) | h <;> omega
  have hrem_iso :
      ((G.induce R).induce ({rLeaf}ᶜ : Set R)) ≃g G.induce {x : Fin (n + 1) | (x : ℕ) < n - 2} :=
    { toFun := fun w ↦ ⟨w.1.1, ((hmemR w.1.1).mp w.1.2).resolve_right fun heq ↦
        w.2 (Subtype.ext (Fin.ext (by dsimp only [rLeaf]; omega)))⟩
      invFun := fun z ↦ ⟨⟨z.1, (hmemR z.1).mpr (Or.inl z.2)⟩, fun h ↦ by
        have hz : (z.1 : ℕ) < n - 2 := z.2; have heq := congrArg (fun u : R ↦ (u.1 : ℕ)) h
        dsimp only [rLeaf] at heq; omega⟩
      left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl, map_rel_iff' := Iff.rfl }
  have h2 : indepTotalCard (G.induce R) = 2 * typeDSeq (n - 2) := by
    rw [indepTotalCard_split_vertex (G.induce R) rLeaf, hleaf_iso, Set.union_empty,
      indepTotalCard_congr hrem_iso,
      indepTotalCard_congr (affineDPrefixIsoTypeD hn (by omega) (Or.inl (by omega))),
      indepTotalCard_typeDCoxeterGraph]; omega
  rw [h1, h2]

/-- Deleting a spine vertex `x₀` (`2 ≤ x₀` and `x₀ + 2 ≤ n`) splits
`(affineDCoxeterMatrix n).graph.induce U` into the disjoint union of an induced subgraph of
`(typeDCoxeterMatrix x₀).graph` and an induced subgraph of
`(typeDCoxeterMatrix (n - x₀)).graph`. -/
theorem affineD_induce_iso_sum_typeD_of_notMem_spine {n : ℕ} (hn : 4 ≤ n)
    {U : Set (Fin (n + 1))} {x₀ : Fin (n + 1)} (hx₀U : x₀ ∉ U)
    (hx₀_lo : 2 ≤ (x₀ : ℕ)) (hx₀_hi : (x₀ : ℕ) + 2 ≤ n) :
    ∃ (U₁ : Set (Fin (typeDNumGen (x₀ : ℕ))))
      (U₂ : Set (Fin (typeDNumGen (n - (x₀ : ℕ))))),
      Nonempty (((affineDCoxeterMatrix n).graph.induce U) ≃g
        affineDSumGraph ((typeDCoxeterMatrix (x₀ : ℕ)).graph.induce U₁)
          ((typeDCoxeterMatrix (n - (x₀ : ℕ))).graph.induce U₂)) := by
  let k := (x₀ : ℕ)
  let eL := affineDPrefixIsoTypeD (n := n) (k := k) hn hx₀_lo (Or.inl hx₀_hi)
  let eR := affineDPrefixIsoTypeD (n := n) (k := n - k) hn (by omega) (Or.inl (by omega))
  let U₁ : Set (Fin (typeDNumGen k)) := {y | (eL.symm y).1 ∈ U}
  let U₂ : Set (Fin (typeDNumGen (n - k))) := {y | Fin.revPerm (eR.symm y).1 ∈ U}
  have hne_k (u : U) : (u.1 : ℕ) ≠ k := fun heq ↦ hx₀U ((Fin.ext heq : u.1 = x₀) ▸ u.2)
  have hrev_lt (u : U) (hgt : k < (u.1 : ℕ)) : (Fin.revPerm u.1 : ℕ) < n - k := by
    have := u.1.isLt; change (Fin.rev u.1 : ℕ) < n - k; rw [Fin.val_rev]; omega
  have hno_cross (a b : Fin (n + 1)) (ha : (a : ℕ) < k) (hb : k < (b : ℕ))
      (hadj : (affineDCoxeterMatrix n).graph.Adj a b) : False := by
    rw [affineDCoxeterGraph_adj hn] at hadj; rcases hadj with (h | h) | (h | h) | h <;> omega
  let fwd : U → U₁ ⊕ U₂ := fun u ↦
    if hlt : (u.1 : ℕ) < k then Sum.inl ⟨eL ⟨u.1, hlt⟩, by simp [U₁]⟩
    else Sum.inr ⟨eR ⟨Fin.revPerm u.1, hrev_lt u (lt_of_le_of_ne (not_lt.mp hlt) (hne_k u).symm)⟩,
      by simp [U₂]⟩
  let bwd : U₁ ⊕ U₂ → U
    | Sum.inl v₁ => ⟨(eL.symm v₁.1).1, v₁.2⟩
    | Sum.inr v₂ => ⟨Fin.revPerm (eR.symm v₂.1).1, v₂.2⟩
  let eqv : U ≃ U₁ ⊕ U₂ :=
    { toFun := fwd, invFun := bwd
      left_inv := fun u ↦ by dsimp only [fwd, bwd]; split_ifs <;> { ext; simp }
      right_inv
        | Sum.inl v₁ => by
          have hlt : ((eL.symm v₁.1).1 : ℕ) < k := (eL.symm v₁.1).2
          dsimp only [fwd, bwd]; split_ifs
          exact congrArg Sum.inl (Subtype.ext (eL.apply_symm_apply v₁.1))
        | Sum.inr v₂ => by
          have hlt_r : ((eR.symm v₂.1).1 : ℕ) < n - k := (eR.symm v₂.1).2
          have hnlt : ¬ ((Fin.revPerm (eR.symm v₂.1).1 : ℕ) < k) := by
            have := (eR.symm v₂.1).1.isLt
            change ¬ ((Fin.rev (eR.symm v₂.1).1 : ℕ) < k); rw [Fin.val_rev]; omega
          dsimp only [fwd, bwd]; split_ifs; exact congrArg Sum.inr (Subtype.ext (by simp)) }
  refine ⟨U₁, U₂, ⟨{
    toEquiv := eqv
    map_rel_iff' := fun {u₁ u₂} ↦ by
      change (affineDSumGraph _ _).Adj (fwd u₁) (fwd u₂) ↔ _; dsimp only [fwd]
      split_ifs with h1 h2 h2'
      · rw [affineDSumGraph_adj_inl]; exact eL.map_adj_iff
      · exact ⟨False.elim, hno_cross u₁.1 u₂.1 h1 (lt_of_le_of_ne (not_lt.mp h2) (hne_k u₂).symm)⟩
      · exact ⟨False.elim, fun h ↦
          hno_cross u₂.1 u₁.1 h2' (lt_of_le_of_ne (not_lt.mp h1) (hne_k u₁).symm) h.symm⟩
      · rw [affineDSumGraph_adj_inr]; exact eR.map_adj_iff.trans (affineDRevIso hn).map_adj_iff }⟩⟩
private def induceSubPrefixIso {V : Type*} (G : SimpleGraph V) {S U : Set V} (hUS : U ⊆ S) :
    G.induce U ≃g (G.induce S).induce {z : S | z.1 ∈ U} :=
  { toFun := fun u ↦ ⟨⟨u.1, hUS u.2⟩, u.2⟩, invFun := fun w ↦ ⟨w.1.1, w.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- Deleting any of the four leaves (`x₀ ≤ 1` or `n ≤ x₀ + 1`) embeds
`(affineDCoxeterMatrix n).graph.induce U` as an induced subgraph of
`(typeDCoxeterMatrix n).graph`. -/
theorem affineD_induce_iso_typeD_of_notMem_leaf {n : ℕ} (hn : 4 ≤ n)
    {U : Set (Fin (n + 1))} {x₀ : Fin (n + 1)} (hx₀U : x₀ ∉ U)
    (hx₀_leaf : (x₀ : ℕ) ≤ 1 ∨ n ≤ (x₀ : ℕ) + 1) :
    ∃ U' : Set (Fin (typeDNumGen n)),
      Nonempty (((affineDCoxeterMatrix n).graph.induce U) ≃g
        (typeDCoxeterMatrix n).graph.induce U') := by
  have last_case {W₀ : Set (Fin (n + 1))} (hlast : Fin.last n ∉ W₀) :
      ∃ U' : Set (Fin (typeDNumGen n)),
        Nonempty (((affineDCoxeterMatrix n).graph.induce W₀) ≃g
          (typeDCoxeterMatrix n).graph.induce U') := by
    have hsub : W₀ ⊆ {x : Fin (n + 1) | (x : ℕ) < n} := fun x hxW ↦ by
      rw [Set.mem_ofPred_eq]; have := x.isLt
      have : (x : ℕ) ≠ n := fun hxn ↦ hlast ((Fin.ext hxn : x = Fin.last n) ▸ hxW); omega
    let eP := affineDPrefixIsoTypeD (n := n) (k := n) hn (by omega) (Or.inr rfl)
    exact ⟨eP '' {z | z.1 ∈ W₀}, ⟨(induceSubPrefixIso _ hsub).trans (induceImageIso eP _)⟩⟩
  have right_case {V₀ : Set (Fin (n + 1))} {y₀ : Fin (n + 1)} (hy₀ : y₀ ∉ V₀)
      (hright : n ≤ (y₀ : ℕ) + 1) :
      ∃ U' : Set (Fin (typeDNumGen n)),
        Nonempty (((affineDCoxeterMatrix n).graph.induce V₀) ≃g
          (typeDCoxeterMatrix n).graph.induce U') := by
    have := y₀.isLt
    rcases eq_or_ne (y₀ : ℕ) n with hy_eq | hy_ne
    · exact last_case ((Fin.ext hy_eq : y₀ = Fin.last n) ▸ hy₀)
    · let φ := affineDSwapRightLeavesIso hn
      have hnot_last : Fin.last n ∉ φ '' V₀ := fun ⟨z, hzV, hze⟩ ↦ by
        have hswap_last : φ y₀ = Fin.last n := by
          ext; change swapRightVal n y₀.val = n; unfold swapRightVal; split_ifs <;> omega
        exact hy₀ (φ.injective (hze.trans hswap_last.symm) ▸ hzV)
      obtain ⟨U', ⟨e'⟩⟩ := last_case hnot_last
      exact ⟨U', ⟨(induceImageIso φ V₀).trans e'⟩⟩
  rcases hx₀_leaf with hleft | hright
  · let ψ := affineDRevIso hn
    have hnot : ψ x₀ ∉ ψ '' U := fun ⟨_, hzU, hze⟩ ↦ hx₀U (ψ.injective hze ▸ hzU)
    have hpsi_right : n ≤ (ψ x₀ : ℕ) + 1 := by
      change n ≤ (Fin.rev x₀ : ℕ) + 1; rw [Fin.val_rev]; omega
    obtain ⟨U', ⟨e'⟩⟩ := right_case hnot hpsi_right
    exact ⟨U', ⟨(induceImageIso ψ U).trans e'⟩⟩
  · exact right_case hx₀U hright

private theorem affineD_induce_iso_sum_two_typeD_of_ne_univ {n : ℕ} (hn : 4 ≤ n)
    {U : Set (Fin (n + 1))} (hU : U ≠ Set.univ) :
    ∃ (m₁ m₂ : ℕ) (U₁ : Set (Fin (typeDNumGen m₁))) (U₂ : Set (Fin (typeDNumGen m₂))),
      Nonempty (((affineDCoxeterMatrix n).graph.induce U) ≃g
        affineDSumGraph ((typeDCoxeterMatrix m₁).graph.induce U₁)
          ((typeDCoxeterMatrix m₂).graph.induce U₂)) := by
  obtain ⟨x₀, hx₀U⟩ : ∃ x₀ : Fin (n + 1), x₀ ∉ U := by
    by_contra! hall; exact hU (Set.eq_univ_of_forall hall)
  by_cases hspine : 2 ≤ (x₀ : ℕ) ∧ (x₀ : ℕ) + 2 ≤ n
  · obtain ⟨U₁, U₂, ⟨e⟩⟩ := affineD_induce_iso_sum_typeD_of_notMem_spine hn hx₀U hspine.1 hspine.2
    exact ⟨(x₀ : ℕ), n - (x₀ : ℕ), U₁, U₂, ⟨e⟩⟩
  · obtain ⟨U₁, ⟨e₁⟩⟩ := affineD_induce_iso_typeD_of_notMem_leaf hn hx₀U (by omega)
    exact ⟨n, 0, U₁, ∅, ⟨e₁.trans
      { toFun := Sum.inl
        invFun | Sum.inl x => x | Sum.inr y => False.elim (Set.notMem_empty y.1 y.2)
        left_inv := fun _ ↦ rfl
        right_inv | Sum.inl _ => rfl | Sum.inr y => False.elim (Set.notMem_empty y.1 y.2)
        map_rel_iff' := Iff.rfl }⟩⟩

private theorem affineD_comp_iso_typeD_comp {n : ℕ} (hn : 4 ≤ n) {U : Set (Fin (n + 1))}
    (hU : U ≠ Set.univ) (c : ((affineDCoxeterMatrix n).graph.induce U).ConnectedComponent) :
    ∃ (m : ℕ) (U' : Set (Fin (typeDNumGen m)))
      (c' : ((typeDCoxeterMatrix m).graph.induce U').ConnectedComponent)
      (_ : c.toSimpleGraph ≃g c'.toSimpleGraph),
      (HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce U) c ↔
        HasDegThreeVertex ((typeDCoxeterMatrix m).graph.induce U') c') ∧
      Nat.card c = Nat.card c' := by
  obtain ⟨m₁, m₂, U₁, U₂, ⟨e⟩⟩ := affineD_induce_iso_sum_two_typeD_of_ne_univ hn hU
  let H₁ := (typeDCoxeterMatrix m₁).graph.induce U₁
  let H₂ := (typeDCoxeterMatrix m₂).graph.induce U₂
  have hiffS := (hasDegThreeVertex_connectedComponentEquiv_iff e c).symm
  obtain ⟨c₁ | c₂, hs⟩ := (sumGraphConnectedComponentEquiv H₁ H₂).surjective
    (e.connectedComponentEquiv c)
  · let tail := (compEqIso hs.symm).trans (sumGraphCompInlIso H₁ H₂ c₁)
    let iso := (isoCompToSimpleGraph e c).trans tail
    exact ⟨m₁, U₁, c₁, iso, hiffS.trans (hasDegThreeVertex_iff_of_toSimpleGraphIso tail),
      Nat.card_congr iso.toEquiv⟩
  · let tail := (compEqIso hs.symm).trans (sumGraphCompInrIso H₁ H₂ c₂)
    let iso := (isoCompToSimpleGraph e c).trans tail
    exact ⟨m₂, U₂, c₂, iso, hiffS.trans (hasDegThreeVertex_iff_of_toSimpleGraphIso tail),
      Nat.card_congr iso.toEquiv⟩

private theorem ncard_set_le_one_of_subsingleton_subtype {α : Type*} {P : α → Prop}
    [Subsingleton {x : α // P x}] : {x : α | P x}.ncard ≤ 1 := by
  by_cases hne : {x : α | P x}.Nonempty
  · obtain ⟨a, ha⟩ := hne
    have hsing : {x : α | P x} = {a} := Set.ext fun b ↦
      ⟨fun hb ↦ congrArg Subtype.val (Subsingleton.elim (⟨b, hb⟩ : {x // P x}) ⟨a, ha⟩),
       fun h ↦ h ▸ ha⟩
    rw [hsing, Set.ncard_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; omega

/-- Every proper induced subgraph `H := (affineDCoxeterMatrix n).graph.induce U` (`4 ≤ n`,
`U ≠ Set.univ`) has at most two connected components containing a vertex of degree `3`. -/
theorem affineD_ncard_hasDegThreeVertex_le_two {n : ℕ} (hn : 4 ≤ n)
    {U : Set (Fin (n + 1))} (hU : U ≠ Set.univ) :
    {c : ((affineDCoxeterMatrix n).graph.induce U).ConnectedComponent |
      HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce U) c}.ncard ≤ 2 := by
  obtain ⟨m₁, m₂, U₁, U₂, ⟨e⟩⟩ := affineD_induce_iso_sum_two_typeD_of_ne_univ hn hU
  let H := (affineDCoxeterMatrix n).graph.induce U
  let H₁ := (typeDCoxeterMatrix m₁).graph.induce U₁
  let H₂ := (typeDCoxeterMatrix m₂).graph.induce U₂
  let eqv := (sumGraphConnectedComponentEquiv H₁ H₂).trans e.symm.connectedComponentEquiv
  let P₁ : Set H₁.ConnectedComponent := {c₁ | HasDegThreeVertex H₁ c₁}
  let P₂ : Set H₂.ConnectedComponent := {c₂ | HasDegThreeVertex H₂ c₂}
  have hP₁ : P₁.ncard ≤ 1 := ncard_set_le_one_of_subsingleton_subtype
  have hP₂ : P₂.ncard ≤ 1 := ncard_set_le_one_of_subsingleton_subtype
  have hsub : {c : H.ConnectedComponent | HasDegThreeVertex H c} ⊆
      (fun c₁ ↦ eqv (Sum.inl c₁)) '' P₁ ∪ (fun c₂ ↦ eqv (Sum.inr c₂)) '' P₂ := fun c hc ↦ by
    obtain ⟨c₁ | c₂, rfl⟩ := eqv.surjective c
    · exact Or.inl ⟨c₁, (hasDegThreeVertex_iff_of_toSimpleGraphIso (sumGraphCompInlIso H₁ H₂ c₁)).mp
        ((hasDegThreeVertex_connectedComponentEquiv_iff e.symm _).mp hc), rfl⟩
    · exact Or.inr ⟨c₂, (hasDegThreeVertex_iff_of_toSimpleGraphIso (sumGraphCompInrIso H₁ H₂ c₂)).mp
        ((hasDegThreeVertex_connectedComponentEquiv_iff e.symm _).mp hc), rfl⟩
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
  have hi1 := (Set.ncard_image_le (f := fun c₁ ↦ eqv (Sum.inl c₁)) (Set.toFinite P₁)).trans hP₁
  have hi2 := (Set.ncard_image_le (f := fun c₂ ↦ eqv (Sum.inr c₂)) (Set.toFinite P₂)).trans hP₂
  omega

/-- On any degree-`3`-bearing connected component `c` of a proper induced subgraph
`H := (affineDCoxeterMatrix n).graph.induce U` (`4 ≤ n`, `U ≠ Set.univ`),
`indepTotalCard c.toSimpleGraph = typeDSeq (Nat.card c)`. -/
theorem affineD_indepTotalCard_of_hasDegThreeVertex {n : ℕ} (hn : 4 ≤ n)
    {U : Set (Fin (n + 1))} (hU : U ≠ Set.univ)
    {c : ((affineDCoxeterMatrix n).graph.induce U).ConnectedComponent}
    (hc : HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce U) c) :
    indepTotalCard c.toSimpleGraph = typeDSeq (Nat.card c) := by
  obtain ⟨_, _, c', iso, hiff, hcard⟩ := affineD_comp_iso_typeD_comp hn hU c
  rw [indepTotalCard_congr iso,
    indepTotalCard_of_hasDegThreeVertex_induce_typeDCoxeterGraph (hiff.mp hc), hcard]

/-- On any connected component `c` of a proper induced subgraph
`H := (affineDCoxeterMatrix n).graph.induce U` (`4 ≤ n`, `U ≠ Set.univ`) without a degree-`3`
vertex, `indepTotalCard c.toSimpleGraph = Nat.fib (Nat.card c + 2)`. -/
theorem affineD_indepTotalCard_of_not_hasDegThreeVertex {n : ℕ} (hn : 4 ≤ n)
    {U : Set (Fin (n + 1))} (hU : U ≠ Set.univ)
    {c : ((affineDCoxeterMatrix n).graph.induce U).ConnectedComponent}
    (hc : ¬ HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce U) c) :
    indepTotalCard c.toSimpleGraph = Nat.fib (Nat.card c + 2) := by
  obtain ⟨_, _, c', iso, hiff, hcard⟩ := affineD_comp_iso_typeD_comp hn hU c
  rw [indepTotalCard_congr iso,
    indepTotalCard_of_not_hasDegThreeVertex_induce_typeDCoxeterGraph (mt hiff.mpr hc), hcard]

/-- Polymorphic non-identity local Boolean-interval count in type $\tilde{D}_n$ (`Finset.prod`
form): for `4 ≤ n` and `v ≠ 1`, the number of Boolean right weak intervals `[v, w]` equals the
product of `typeDSeq (Nat.card c)` over the (at most two) degree-`3`-bearing connected components
times the product of `Nat.fib (Nat.card c + 2)` over all remaining connected components. -/
theorem affineD_natCard_booleanAbove_of_ne_one {n : ℕ} (hn : 4 ≤ n) {W : Type*} [Group W]
    (cs : CoxeterSystem (affineDCoxeterMatrix n) W) {v : W} (hv : v ≠ 1)
    [Fintype ((affineDCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent]
    [DecidablePred (HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet cs v}))] :
    Nat.card {w : W // IsBooleanRightWeakInterval cs v w} =
      (∏ c ∈ Finset.univ.filter (HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce
            {s : Fin (n + 1) | s ∉ rightDescentSet cs v})),
          typeDSeq (Nat.card c)) *
        (∏ c ∈ Finset.univ.filter (fun c : ((affineDCoxeterMatrix n).graph.induce
              {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent ↦
            ¬ HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce
              {s : Fin (n + 1) | s ∉ rightDescentSet cs v}) c),
          Nat.fib (Nat.card c + 2)) := by
  rw [natCard_isBooleanAbove_eq_indepTotalCard]
  have hU := compl_rightDescentSet_ne_univ_of_ne_one cs hv
  let H := (affineDCoxeterMatrix n).graph.induce {s : Fin (n + 1) | s ∉ rightDescentSet cs v}
  change indepTotalCard H =
    (∏ c ∈ Finset.univ.filter (HasDegThreeVertex H), typeDSeq (Nat.card c)) *
      (∏ c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ ¬ HasDegThreeVertex H c),
        Nat.fib (Nat.card c + 2))
  rw [indepTotalCard_eq_prod_connectedComponent,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset H.ConnectedComponent)
      (HasDegThreeVertex H) (fun c ↦ indepTotalCard c.toSimpleGraph)]
  congr 1
  · exact Finset.prod_congr rfl fun c hc ↦
      affineD_indepTotalCard_of_hasDegThreeVertex hn hU (Finset.mem_filter.mp hc).2
  · exact Finset.prod_congr rfl fun c hc ↦
      affineD_indepTotalCard_of_not_hasDegThreeVertex hn hU (Finset.mem_filter.mp hc).2

private theorem prod_filter_eq_finprod {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℕ) : (∏ x ∈ Finset.univ.filter P, f x) = ∏ᶠ (x : α) (_ : P x), f x := by
  rw [Finset.prod_filter, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [finprod_eq_dif]; split_ifs <;> rfl

/-- Polymorphic non-identity local Boolean-interval count in type $\tilde{D}_n$ (`finprod` form). -/
theorem affineD_natCard_booleanAbove_finprod_of_ne_one {n : ℕ} (hn : 4 ≤ n) {W : Type*} [Group W]
    (cs : CoxeterSystem (affineDCoxeterMatrix n) W) {v : W} (hv : v ≠ 1) :
    Nat.card {w : W // IsBooleanRightWeakInterval cs v w} =
      (∏ᶠ (c : ((affineDCoxeterMatrix n).graph.induce
            {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent)
          (_ : HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce
            {s : Fin (n + 1) | s ∉ rightDescentSet cs v}) c),
          typeDSeq (Nat.card c)) *
        (∏ᶠ (c : ((affineDCoxeterMatrix n).graph.induce
            {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent)
          (_ : ¬ HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce
            {s : Fin (n + 1) | s ∉ rightDescentSet cs v}) c),
          Nat.fib (Nat.card c + 2)) := by
  let H := (affineDCoxeterMatrix n).graph.induce {s : Fin (n + 1) | s ∉ rightDescentSet cs v}
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ := Fintype.ofFinite H.ConnectedComponent
  let _ : DecidablePred (HasDegThreeVertex H) := Classical.decPred _
  let _ : DecidablePred (fun c : H.ConnectedComponent ↦ ¬ HasDegThreeVertex H c) := inferInstance
  rw [affineD_natCard_booleanAbove_of_ne_one hn cs hv]
  exact congrArg₂ (· * ·) (prod_filter_eq_finprod (HasDegThreeVertex H) _)
    (prod_filter_eq_finprod (fun c ↦ ¬ HasDegThreeVertex H c) _)

/-- Explicit `RightWeakLE`-qualified non-identity local Boolean-interval count in $\tilde{D}_n$. -/
theorem affineD_natCard_rightWeakLE_booleanAbove_of_ne_one {n : ℕ} (hn : 4 ≤ n) {W : Type*}
    [Group W] (cs : CoxeterSystem (affineDCoxeterMatrix n) W) {v : W} (hv : v ≠ 1)
    [Fintype ((affineDCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent]
    [DecidablePred (HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet cs v}))] :
    Nat.card {w : W // cs.RightWeakLE v w ∧ IsBooleanRightWeakInterval cs v w} =
      (∏ c ∈ Finset.univ.filter (HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce
            {s : Fin (n + 1) | s ∉ rightDescentSet cs v})),
          typeDSeq (Nat.card c)) *
        (∏ c ∈ Finset.univ.filter (fun c : ((affineDCoxeterMatrix n).graph.induce
              {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent ↦
            ¬ HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce
              {s : Fin (n + 1) | s ∉ rightDescentSet cs v}) c),
          Nat.fib (Nat.card c + 2)) := by
  rw [natCard_rightWeakLE_booleanAbove_eq_indepTotalCard,
    ← natCard_isBooleanAbove_eq_indepTotalCard, affineD_natCard_booleanAbove_of_ne_one hn cs hv]

/-- Explicit two-component $d_{|b_0|} d_{|b_0'|} \prod F_{|b_i| + 2}$ formulation of the
non-identity local Boolean-interval count in type $\tilde{D}_n$ (where empty degree-`3` slots have
size `0` with `typeDSeq 0 = 1`). -/
theorem affineD_exists_degThreePair_booleanAbove_of_ne_one {n : ℕ} (hn : 4 ≤ n) {W : Type*}
    [Group W] (cs : CoxeterSystem (affineDCoxeterMatrix n) W) {v : W} (hv : v ≠ 1)
    [Fintype ((affineDCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet cs v}).ConnectedComponent]
    [DecidablePred (HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet cs v}))] :
    let H := (affineDCoxeterMatrix n).graph.induce {s : Fin (n + 1) | s ∉ rightDescentSet cs v}
    ∃ s₀ s₀' : ℕ,
      (Finset.univ.filter (HasDegThreeVertex H)).card ≤ 2 ∧
        (∏ c ∈ Finset.univ.filter (HasDegThreeVertex H), typeDSeq (Nat.card c)) =
          typeDSeq s₀ * typeDSeq s₀' ∧
        Nat.card {w : W // IsBooleanRightWeakInterval cs v w} =
          typeDSeq s₀ * typeDSeq s₀' *
            ∏ c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ ¬ HasDegThreeVertex H c),
              Nat.fib (Nat.card c + 2) := by
  intro H; have hU := compl_rightDescentSet_ne_univ_of_ne_one cs hv
  set F := Finset.univ.filter (HasDegThreeVertex H)
  have hF_le : F.card ≤ 2 := by
    have hset : (F : Set H.ConnectedComponent) = {c | HasDegThreeVertex H c} := Set.ext fun c ↦
      Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ c, h⟩⟩
    rw [← Set.ncard_coe_finset, hset]; exact affineD_ncard_hasDegThreeVertex_le_two hn hU
  have hmain : Nat.card {w : W // IsBooleanRightWeakInterval cs v w} =
      (∏ c ∈ F, typeDSeq (Nat.card c)) *
        ∏ c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ ¬ HasDegThreeVertex H c),
          Nat.fib (Nat.card c + 2) := affineD_natCard_booleanAbove_of_ne_one hn cs hv
  let _ : DecidableEq H.ConnectedComponent := Classical.decEq _
  rcases h : F.card with _ | _ | k
  · have hp : (∏ c ∈ F, typeDSeq (Nat.card c)) = typeDSeq 0 * typeDSeq 0 := by
      rw [Finset.card_eq_zero.mp h]; simp
    exact ⟨0, 0, by omega, hp, hmain.trans (congrArg (· * _) hp)⟩
  · obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp h
    have hp : (∏ c ∈ F, typeDSeq (Nat.card c)) = typeDSeq (Nat.card c₀) * typeDSeq 0 := by
      rw [hc₀, Finset.prod_singleton, typeDSeq_zero, mul_one]
    exact ⟨Nat.card c₀, 0, by omega, hp, hmain.trans (congrArg (· * _) hp)⟩
  · obtain rfl : k = 0 := by omega
    obtain ⟨c₀, c₁, hne, hc01⟩ := Finset.card_eq_two.mp h
    have hp : (∏ c ∈ F, typeDSeq (Nat.card c)) = typeDSeq (Nat.card c₀) * typeDSeq (Nat.card c₁) :=
      by rw [hc01, Finset.prod_pair hne]
    exact ⟨Nat.card c₀, Nat.card c₁, by omega, hp, hmain.trans (congrArg (· * _) hp)⟩

/-- Polymorphic identity Boolean-interval count in type $\tilde{D}_n$ (`4 ≤ n`). -/
theorem affineD_natCard_booleanAbove_one {n : ℕ} (hn : 4 ≤ n) {W : Type*} [Group W]
    (cs : CoxeterSystem (affineDCoxeterMatrix n) W) :
    Nat.card {w : W // IsBooleanRightWeakInterval cs 1 w} =
      typeDSeq n + 2 * typeDSeq (n - 2) := by
  rw [natCard_isBooleanAbove_one_eq_indepTotalCard, indepTotalCard_affineDCoxeterGraph hn]

/-- Explicit `RightWeakLE`-qualified identity Boolean-interval count in type $\tilde{D}_n$. -/
theorem affineD_natCard_rightWeakLE_booleanAbove_one {n : ℕ} (hn : 4 ≤ n) {W : Type*} [Group W]
    (cs : CoxeterSystem (affineDCoxeterMatrix n) W) :
    Nat.card {w : W // cs.RightWeakLE 1 w ∧ IsBooleanRightWeakInterval cs 1 w} =
      typeDSeq n + 2 * typeDSeq (n - 2) := by
  rw [natCard_rightWeakLE_booleanAbove_one_eq_indepTotalCard,
    indepTotalCard_affineDCoxeterGraph hn]

/-- Specialization of the non-identity local Boolean-interval count to `affineDCoxeterSystem n`. -/
theorem affineDCoxeterSystem_natCard_booleanAbove_of_ne_one {n : ℕ} (hn : 4 ≤ n)
    {v : (affineDCoxeterMatrix n).Group} (hv : v ≠ 1)
    [Fintype ((affineDCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet (affineDCoxeterSystem n) v}).ConnectedComponent]
    [DecidablePred (HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce
      {s : Fin (n + 1) | s ∉ rightDescentSet (affineDCoxeterSystem n) v}))] :
    Nat.card {w : (affineDCoxeterMatrix n).Group //
        IsBooleanRightWeakInterval (affineDCoxeterSystem n) v w} =
      (∏ c ∈ Finset.univ.filter (HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce
            {s : Fin (n + 1) | s ∉ rightDescentSet (affineDCoxeterSystem n) v})),
          typeDSeq (Nat.card c)) *
        (∏ c ∈ Finset.univ.filter (fun c : ((affineDCoxeterMatrix n).graph.induce
              {s : Fin (n + 1) |
                s ∉ rightDescentSet (affineDCoxeterSystem n) v}).ConnectedComponent ↦
            ¬ HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce
              {s : Fin (n + 1) | s ∉ rightDescentSet (affineDCoxeterSystem n) v}) c),
          Nat.fib (Nat.card c + 2)) :=
  affineD_natCard_booleanAbove_of_ne_one hn (affineDCoxeterSystem n) hv

/-- Specialization of the non-identity `finprod` count to `affineDCoxeterSystem n`. -/
theorem affineDCoxeterSystem_natCard_booleanAbove_finprod_of_ne_one {n : ℕ} (hn : 4 ≤ n)
    {v : (affineDCoxeterMatrix n).Group} (hv : v ≠ 1) :
    Nat.card {w : (affineDCoxeterMatrix n).Group //
        IsBooleanRightWeakInterval (affineDCoxeterSystem n) v w} =
      (∏ᶠ (c : ((affineDCoxeterMatrix n).graph.induce
            {s : Fin (n + 1) | s ∉ rightDescentSet (affineDCoxeterSystem n) v}).ConnectedComponent)
          (_ : HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce
            {s : Fin (n + 1) | s ∉ rightDescentSet (affineDCoxeterSystem n) v}) c),
          typeDSeq (Nat.card c)) *
        (∏ᶠ (c : ((affineDCoxeterMatrix n).graph.induce
            {s : Fin (n + 1) | s ∉ rightDescentSet (affineDCoxeterSystem n) v}).ConnectedComponent)
          (_ : ¬ HasDegThreeVertex ((affineDCoxeterMatrix n).graph.induce
            {s : Fin (n + 1) | s ∉ rightDescentSet (affineDCoxeterSystem n) v}) c),
          Nat.fib (Nat.card c + 2)) :=
  affineD_natCard_booleanAbove_finprod_of_ne_one hn (affineDCoxeterSystem n) hv

/-- Specialization of the identity Boolean-interval count to `affineDCoxeterSystem n`. -/
theorem affineDCoxeterSystem_natCard_booleanAbove_one {n : ℕ} (hn : 4 ≤ n) :
    Nat.card {w : (affineDCoxeterMatrix n).Group //
        IsBooleanRightWeakInterval (affineDCoxeterSystem n) 1 w} =
      typeDSeq n + 2 * typeDSeq (n - 2) :=
  affineD_natCard_booleanAbove_one hn (affineDCoxeterSystem n)

/-! ### Section 4.5: Concrete Non-Vacuity Checks -/

private theorem simple_ne_one {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (s : B) : cs.simple s ≠ 1 := fun h ↦
  one_ne_zero (by have := congrArg cs.length h; rwa [cs.length_simple, cs.length_one] at this)

/-- Concrete non-vacuity check in $\tilde{A}_2$: `affineACoxeterSystem 2` has `Nat.lucas 3 = 4`
Boolean right weak intervals above `1`, and `Nat.fib 4 = 3` Boolean right weak intervals above
the non-identity simple reflection `simple 0`. -/
theorem affineACoxeterSystem_two_booleanAbove_counts :
    let cs := affineACoxeterSystem 2
    cs.simple 0 ≠ 1 ∧
      Nat.card {w : (affineACoxeterMatrix 2).Group // IsBooleanRightWeakInterval cs 1 w} = 4 ∧
      Nat.card {w : (affineACoxeterMatrix 2).Group //
        IsBooleanRightWeakInterval cs (cs.simple 0) w} = 3 := by
  let cs := affineACoxeterSystem 2
  refine ⟨simple_ne_one cs 0, ?_, ?_⟩
  · rw [affineACoxeterSystem_natCard_booleanAbove_one (by omega)]; simp
  · rw [natCard_isBooleanAbove_eq_indepTotalCard]
    have hU : {s : Fin 3 | s ∉ rightDescentSet cs (cs.simple 0)} = ({0}ᶜ : Set (Fin 3)) := by
      ext s; simp [rightDescentSet_simple_eq_singleton]
    have hne0 (u : ({0}ᶜ : Set (Fin 3))) : (u.1 : ℕ) ≠ 0 := fun h ↦
      u.2 (Set.mem_singleton_iff.mpr (Fin.ext h))
    let eqvPath : ({0}ᶜ : Set (Fin 3)) ≃ Fin 2 :=
      { toFun := fun u ↦ ⟨u.1.val - 1, by have := u.1.isLt; have := hne0 u; omega⟩
        invFun := fun i ↦ ⟨⟨i.val + 1, by omega⟩, fun h ↦ by
          have := congrArg Fin.val (Set.mem_singleton_iff.mp h); dsimp only at this; omega⟩
        left_inv := fun u ↦ by ext; have := hne0 u; dsimp only; omega
        right_inv := fun _ ↦ by ext; dsimp only; omega }
    let ePath :
        (affineACoxeterMatrix 2).graph.induce ({0}ᶜ : Set (Fin 3)) ≃g SimpleGraph.pathGraph 2 :=
      { toEquiv := eqvPath, map_rel_iff' := fun {u₁ u₂} ↦ by
          change (SimpleGraph.pathGraph 2).Adj (eqvPath u₁) (eqvPath u₂) ↔
            (affineACoxeterMatrix 2).graph.Adj u₁.1 u₂.1
          rw [affineACoxeterMatrix_graph, SimpleGraph.cycleGraph_three_eq_top,
            SimpleGraph.top_adj, SimpleGraph.pathGraph_adj, ne_eq, Fin.ext_iff]
          have := hne0 u₁; have := hne0 u₂; have := u₁.1.isLt; have := u₂.1.isLt
          change (u₁.1.val - 1) + 1 = u₂.1.val - 1 ∨ (u₂.1.val - 1) + 1 = u₁.1.val - 1 ↔
            u₁.1.val ≠ u₂.1.val; omega }
    rw [indepTotalCard_congr (induceCongrIso _ hU), indepTotalCard_congr ePath,
      indepTotalCard_pathGraph]; decide

/-- Concrete non-vacuity check in $\tilde{D}_4$: `affineDCoxeterSystem 4` has
`typeDSeq 4 + 2 * typeDSeq 2 = 17` Boolean right weak intervals above `1`, and `typeDSeq 4 = 9`
Boolean right weak intervals above the non-identity simple reflection `simple 0`. -/
theorem affineDCoxeterSystem_four_booleanAbove_counts :
    let cs := affineDCoxeterSystem 4
    cs.simple 0 ≠ 1 ∧
      Nat.card {w : (affineDCoxeterMatrix 4).Group // IsBooleanRightWeakInterval cs 1 w} = 17 ∧
      Nat.card {w : (affineDCoxeterMatrix 4).Group //
        IsBooleanRightWeakInterval cs (cs.simple 0) w} = 9 := by
  let cs := affineDCoxeterSystem 4
  refine ⟨simple_ne_one cs 0, ?_, ?_⟩
  · rw [affineDCoxeterSystem_natCard_booleanAbove_one (by omega), typeDSeq_four]; simp
  · rw [natCard_isBooleanAbove_eq_indepTotalCard]
    have hU : {s : Fin 5 | s ∉ rightDescentSet cs (cs.simple 0)} = ({0}ᶜ : Set (Fin 5)) := by
      ext s; simp [rightDescentSet_simple_eq_singleton]
    let ψ := affineDRevIso (n := 4) (by omega)
    have himg : ψ '' ({0}ᶜ : Set (Fin 5)) = {x : Fin 5 | (x : ℕ) < 4} := by
      ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      refine ⟨?_, fun hlt ↦ ⟨ψ.symm x, ?_, ψ.apply_symm_apply x⟩⟩
      · rintro ⟨z, hz, rfl⟩; change (Fin.rev z : ℕ) < 4; rw [Fin.val_rev]
        have : (z : ℕ) ≠ 0 := fun h ↦ hz (Fin.ext h); omega
      · intro h0; have hx4 : x = ψ 0 := by rw [← h0, ψ.apply_symm_apply]
        have : (x : ℕ) = 4 := hx4 ▸ rfl; omega
    rw [indepTotalCard_congr (induceCongrIso _ hU),
      indepTotalCard_congr (induceImageIso ψ ({0}ᶜ : Set (Fin 5))),
      indepTotalCard_congr (induceCongrIso _ himg),
      indepTotalCard_congr (affineDPrefixIsoTypeD (n := 4) (k := 4) (by omega) (by omega)
        (Or.inr rfl)), indepTotalCard_typeDCoxeterGraph, typeDSeq_four]

end Papers.arxiv_2403_07989
