module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, "Solution to an open problem on
   Laplacian ratio", arXiv:2402.15669, https://arxiv.org/abs/2402.15669. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15669.Definitions

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permanent Expansions for Graph Laplacian Matrices

Formalizes Lemmas 2.1, 2.2, and 2.4 of T. Wu, X. Dong, H.-J. Lai, and X. Zeng,
*Solution to an open problem on Laplacian ratio* (`arXiv:2402.15669v1`, CC BY 4.0),
together with strict positivity of Laplacian principal minors on trees, under standard Lean axioms.

## Main declarations

* `permanent_eq_sum_col`, `permanent_eq_sum_row`: Laplace expansion of `Matrix.permanent` along
  any column or row (Lemma 2.1).
* `lapMinorPerm_update_diag`, `lapMinorPerm_induce_ne`: diagonal-perturbation and vertex-deletion
  identities for principal Laplacian minors.
* `lapMinorPerm_eq_degree_mul_add_sum`, `permanent_lapMatrix_eq_degree_mul_add_sum`: vertex
  expansion of `per L_S(G)` and `per L(G)` with cycle-subgraph terms (Lemmas 2.4 and 2.2),
  together with acyclic specializations.
* `IsTree.one_le_lapMinorPerm_of_nonempty`, `IsTree.one_le_permanent_lapMatrix`,
  `IsTree.lapMinorPerm_pos_of_nonempty`, `IsTree.permanent_lapMatrix_pos`: strict positivity of
  principal minors and Laplacian permanents on trees.

## Source correspondence

* Section 2 (`\label{sss}`, `lines 121-125`): `permanent_eq_sum_col`, `permanent_eq_sum_row`.
* Section 2 (`lines 131-136`): `permanent_lapMatrix_eq_degree_mul_add_sum` (Lemma 2.2).
* Section 2 (`lines 177-183`): `lapMinorPerm_eq_degree_mul_add_sum` (Lemma 2.4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_15669

open SimpleGraph Matrix Finset Equiv

/-! ### 1. Laplace Expansion of the Matrix Permanent (Lemma 2.1) -/

section LaplaceExpansion

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

private def permFixEquiv (i j : ι) :
    {σ : Perm ι // σ i = j} ≃ ({x : ι // x ≠ i} ≃ {y : ι // y ≠ j}) where
  toFun σ :=
    { toFun := fun x ↦ ⟨σ.1 x.1, fun h ↦ x.2 (σ.1.injective (h.trans σ.2.symm))⟩
      invFun := fun y ↦ ⟨σ.1.symm y.1, fun h ↦ y.2 (by
        have h1 : σ.1 (σ.1.symm y.1) = σ.1 i := congrArg σ.1 h
        simpa [σ.2] using h1)⟩
      left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (σ.1.apply_symm_apply y.1) }
  invFun τ :=
    ⟨{ toFun := fun x ↦ if hx : x = i then j else (τ ⟨x, hx⟩).1
       invFun := fun y ↦ if hy : y = j then i else (τ.symm ⟨y, hy⟩).1
       left_inv := fun x ↦ by
         by_cases hx : x = i
         · simp [hx]
         · have hne : (τ ⟨x, hx⟩).1 ≠ j := (τ ⟨x, hx⟩).2
           simp [hx, hne]
       right_inv := fun y ↦ by
         by_cases hy : y = j
         · simp [hy]
         · have hne : (τ.symm ⟨y, hy⟩).1 ≠ i := (τ.symm ⟨y, hy⟩).2
           simp [hy, hne] }, by simp⟩
  left_inv σ := by
    ext x
    by_cases hx : x = i
    · subst hx; simp [σ.2]
    · simp [hx]
  right_inv τ := by
    ext ⟨x, hx⟩
    simp [hx]

private lemma card_subtype_ne_eq {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [← Finset.card_univ]
  trans (Finset.univ.erase a).card
  · refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
  · exact Finset.card_erase_of_mem (Finset.mem_univ a)

/-- Laplace expansion of `Matrix.permanent` along column `j` (Lemma 2.1). -/
theorem permanent_eq_sum_col (A : Matrix ι ι R) (j : ι) :
    A.permanent = ∑ i : ι, A i j *
      ((A.submatrix (Subtype.val : {x : ι // x ≠ i} → ι)
        (Subtype.val : {y : ι // y ≠ j} → ι)).reindex (Equiv.refl _)
          (Fintype.equivOfCardEq
            (by rw [card_subtype_ne_eq, card_subtype_ne_eq]))).permanent := by
  simp only [Matrix.permanent]
  have hpart : (∑ σ : Perm ι, ∏ k : ι, A (σ k) k) =
      ∑ i : ι, ∑ σ : {σ : Perm ι // σ j = i}, ∏ k : ι, A (σ.1 k) k := by
    rw [← Fintype.sum_sigma (fun p : Σ i : ι, {σ : Perm ι // σ j = i} ↦ ∏ k : ι, A (p.2.1 k) k)]
    refine Fintype.sum_equiv
      { toFun := fun σ ↦ ⟨σ j, ⟨σ, rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨i, σ, hσ⟩ ↦ by
          subst hσ
          rfl } _ _ fun _ ↦ rfl
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : {y : ι // y ≠ j} ≃ {x : ι // x ≠ i} :=
    Fintype.equivOfCardEq (by rw [card_subtype_ne_eq, card_subtype_ne_eq])
  have hbij : (∑ σ : {σ : Perm ι // σ j = i}, ∏ k : ι, A (σ.1 k) k) =
      A i j * ∑ π : Perm {y : ι // y ≠ j},
        ∏ y : {y : ι // y ≠ j}, A (e (π y)).1 y.1 := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv ((permFixEquiv j i).trans (Equiv.equivCongr (Equiv.refl _) e.symm))
      _ _ fun σ ↦ ?_
    have hsplit : (∏ k : ι, A (σ.1 k) k) =
        A (σ.1 j) j * ∏ y : {y : ι // y ≠ j}, A (σ.1 y.1) y.1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      refine Finset.prod_bij (fun y hy ↦ (⟨y, (Finset.mem_erase.mp hy).1⟩ : {y : ι // y ≠ j}))
        ?_ ?_ ?_ ?_
      · intro y _; exact Finset.mem_univ _
      · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
      · intro z _; exact ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩, rfl⟩
      · intro y _; rfl
    rw [hsplit, σ.2]
    congr 1
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    dsimp only [permFixEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.equivCongr,
      Equiv.refl_symm, Equiv.coe_refl, id_eq]
    let z : {x : ι // x ≠ i} := ⟨σ.1 y.1, fun h ↦ y.2 (σ.1.injective (h.trans σ.2.symm))⟩
    exact congrArg (fun w : {x : ι // x ≠ i} ↦ A w.1 y.1) (e.apply_symm_apply z).symm
  rw [hbij]
  congr 1
  simp only [Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq, Matrix.submatrix_apply]
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun π ↦ ?_
  refine Fintype.prod_equiv e _ _ fun y ↦ ?_
  simp only [Equiv.permCongr_apply]
  exact congrArg (fun w : {y : ι // y ≠ j} ↦ A (e (π w)).1 w.1) (e.symm_apply_apply y).symm

/-- Laplace expansion of `Matrix.permanent` along row `i` (Lemma 2.1). -/
theorem permanent_eq_sum_row (A : Matrix ι ι R) (i : ι) :
    A.permanent = ∑ j : ι, A i j *
      ((A.submatrix (Subtype.val : {x : ι // x ≠ i} → ι)
        (Subtype.val : {y : ι // y ≠ j} → ι)).reindex
          (Fintype.equivOfCardEq
            (by rw [card_subtype_ne_eq, card_subtype_ne_eq]))
          (Equiv.refl _)).permanent := by
  rw [← Matrix.permanent_transpose, permanent_eq_sum_col Aᵀ i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.transpose_apply]
  congr 1
  rw [← Matrix.permanent_transpose]
  rfl

end LaplaceExpansion

/-! ### 2. Row-Linearity and Basic Minor Identities -/

section MinorIdentities

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

private theorem permanent_updateRow_add {n S : Type*} [DecidableEq n] [Fintype n] [CommSemiring S]
    (M : Matrix n n S) (i : n) (u v : n → S) :
    (M.updateRow i (u + v)).permanent =
      (M.updateRow i u).permanent + (M.updateRow i v).permanent := by
  simp only [Matrix.permanent, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ.symm i)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ.symm i)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ.symm i))]
  simp only [Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.add_apply, add_mul]
  congr 1 <;>
  · congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk' : σ k ≠ i :=
      fun h ↦ (Finset.mem_erase.mp hk).1 (σ.injective (h.trans (σ.apply_symm_apply i).symm))
    simp [Matrix.updateRow_apply, hk']

/-- Updating a single diagonal entry of `lapMinor` by adding `c` adds
`c * lapMinorPerm R G (insert v S)`. -/
theorem lapMinorPerm_update_diag (G : SimpleGraph V)
    (S : Set V) [DecidablePred (· ∉ S)] {v : V} (hv : v ∉ S) (c : R) :
    (Matrix.updateRow (lapMinor R G S) ⟨v, hv⟩
      (fun y ↦ lapMinor R G S ⟨v, hv⟩ y + if y = ⟨v, hv⟩ then c else 0)).permanent =
      lapMinorPerm R G S + c * lapMinorPerm R G (insert v S) := by
  classical
  let v₀ : {x : V // x ∉ S} := ⟨v, hv⟩
  rw [show (fun y : {x : V // x ∉ S} ↦ lapMinor R G S v₀ y + if y = v₀ then c else 0) =
      lapMinor R G S v₀ + (fun y ↦ if y = v₀ then c else 0) from rfl,
    permanent_updateRow_add, Matrix.updateRow_eq_self, lapMinorPerm_eq_permanent]
  congr 1
  rw [permanent_eq_sum_row _ v₀, Finset.sum_eq_single v₀
    (fun j _ hj ↦ by
      have h0 : Matrix.updateRow (lapMinor R G S) ⟨v, hv⟩
          (fun y ↦ if y = v₀ then c else 0) v₀ j = 0 := by
        change Matrix.updateRow (lapMinor R G S) v₀ (fun y ↦ if y = v₀ then c else 0) v₀ j = 0
        rw [Matrix.updateRow_self, ite_eq_right_iff]
        exact fun h ↦ absurd h hj
      rw [h0, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ v₀) h)]
  have hc : Matrix.updateRow (lapMinor R G S) ⟨v, hv⟩
      (fun y ↦ if y = v₀ then c else 0) v₀ v₀ = c := by
    change Matrix.updateRow (lapMinor R G S) v₀ (fun y ↦ if y = v₀ then c else 0) v₀ v₀ = c
    rw [Matrix.updateRow_self, ite_eq_left_iff]
    exact fun h ↦ absurd rfl h
  rw [hc, lapMinorPerm_eq_permanent, Matrix.permanent]
  congr 1
  let eRow : Perm {x : {x : V // x ∉ S} // x ≠ v₀} := Fintype.equivOfCardEq rfl
  let φ : {x : {x : V // x ∉ S} // x ≠ v₀} ≃ {x : V // x ∉ insert v S} :=
    { toFun := fun x ↦ ⟨x.1.1, by
        rw [Set.mem_insert_iff, not_or]; exact ⟨fun h ↦ x.2 (Subtype.ext h), x.1.2⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, fun h ↦ x.2 (Set.mem_insert_of_mem v h)⟩,
        fun h ↦ x.2 (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv ((Equiv.mulLeft eRow.symm).trans (Equiv.permCongr φ)) _ _ fun σ ↦ ?_
  refine Fintype.prod_equiv φ _ _ fun x ↦ ?_
  simp only [ne_eq, Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl, Matrix.submatrix_apply,
    id_eq, Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.permCongr_mul, Equiv.Perm.coe_mul,
    Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rw [Matrix.updateRow_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (eRow.symm (σ x)).2),
    lapMinor_apply, lapMinor_apply]
  rfl

/-- Deleting a vertex `v` from `G` and taking `L_{S'}(G - v)` coincides with
`lapMinorPerm R G (insert v S)`. -/
theorem lapMinorPerm_induce_ne (G : SimpleGraph V) (v : V) (S : Set V)
    (hnbh : ∀ x : V, x ∉ insert v S → ¬ G.Adj x v) :
    lapMinorPerm R (G.induce {x : V | x ≠ v}) {x : {x : V | x ≠ v} | x.1 ∈ S} =
      lapMinorPerm R G (insert v S) := by
  classical
  let e : {x : {x : V | x ≠ v} // x ∉ {x : {x : V | x ≠ v} | x.1 ∈ S}} ≃
      {x : V // x ∉ insert v S} :=
    { toFun := fun x ↦ ⟨x.1.1, by rw [Set.mem_insert_iff, not_or]; exact ⟨x.1.2, x.2⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, fun h ↦ x.2 (Set.mem_insert_iff.mpr (Or.inl h))⟩,
        fun h ↦ x.2 (Set.mem_insert_of_mem v h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdeg : ∀ x : {x : {x : V | x ≠ v} // x ∉ {x : {x : V | x ≠ v} | x.1 ∈ S}},
      (G.induce {y : V | y ≠ v}).degree x.1 = G.degree x.1.1 := by
    intro x
    rw [← card_neighborFinset_eq_degree (G.induce {y : V | y ≠ v}) x.1,
      ← card_neighborFinset_eq_degree G x.1.1]
    refine Finset.card_bij (fun (y : {y : V | y ≠ v}) _ ↦ y.1) ?_ ?_ ?_
    · intro y hy; simp only [mem_neighborFinset, comap_adj] at hy ⊢; exact hy
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro w hw
      simp only [mem_neighborFinset] at hw
      have hwv : w ≠ v := fun h ↦ hnbh x.1.1 (e x).2 (h ▸ hw)
      exact ⟨(⟨w, hwv⟩ : {y : V | y ≠ v}), by simpa [mem_neighborFinset] using hw, rfl⟩
  rw [lapMinorPerm_eq_permanent, lapMinorPerm_eq_permanent]
  simp only [Matrix.permanent]
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ ↦ ?_
  refine Fintype.prod_equiv e _ _ fun x ↦ ?_
  rw [lapMinor_apply, lapMinor_apply]
  simp only [Equiv.permCongr_apply, e]
  by_cases h : σ x = x
  · simp [h, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hdeg]
  · have hne : (σ x).1 ≠ x.1 := fun h1 ↦ h (Subtype.ext h1)
    have hne' : (σ x).1.1 ≠ x.1.1 := fun h1 ↦ hne (Subtype.ext h1)
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hne, hne']

end MinorIdentities

/-! ### 3. Cycle-Subgraph Expansion of Laplacian Minors (Lemmas 2.2 and 2.4) -/

section CycleExpansion

variable {V R : Type*} [Fintype V] [CommRing R]

private def cycleOfPerm (G : SimpleGraph V) (S : Set V) {v : V} (hv : v ∉ S)
    (σ : Perm {x : V // x ∉ S}) : G.Subgraph where
  verts := {y : V | ∃ k : ℕ, ((σ ^ k) ⟨v, hv⟩).1 = y}
  Adj x y := G.Adj x y ∧ (∃ k : ℕ, ((σ ^ k) ⟨v, hv⟩).1 = x ∧ ((σ ^ (k + 1)) ⟨v, hv⟩).1 = y) ∨
    G.Adj x y ∧ (∃ k : ℕ, ((σ ^ k) ⟨v, hv⟩).1 = y ∧ ((σ ^ (k + 1)) ⟨v, hv⟩).1 = x)
  adj_sub := by rintro x y (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  edge_vert := by
    rintro x y (⟨_, k, rfl, _⟩ | ⟨_, k, _, rfl⟩)
    · exact ⟨k, rfl⟩
    · exact ⟨k + 1, rfl⟩
  symm := ⟨by
    rintro x y (⟨h, h1⟩ | ⟨h, h2⟩)
    · exact Or.inr ⟨G.adj_symm h, h1⟩
    · exact Or.inl ⟨G.adj_symm h, h2⟩⟩

private lemma cycleOfPerm_isCycleSubgraph (G : SimpleGraph V)
    (S : Set V) {v : V} (hv : v ∉ S) {σ : Perm {x : V // x ∉ S}}
    (hprod : ∀ x : {x : V // x ∉ S}, lapMinor R G S x (σ x) ≠ 0)
    (hne1 : σ ⟨v, hv⟩ ≠ ⟨v, hv⟩)
    (hne2 : σ (σ ⟨v, hv⟩) ≠ ⟨v, hv⟩) :
    IsCycleSubgraph G (cycleOfPerm G S hv σ) := by
  classical
  let v₀ : {x : V // x ∉ S} := ⟨v, hv⟩
  have hadj_step : ∀ x : {x : V // x ∉ S}, σ x ≠ x → G.Adj x.1 (σ x).1 := by
    intro x hx
    by_contra hnot
    apply hprod x
    rw [lapMinor_apply]
    have hx' : x.1 ≠ (σ x).1 := fun h ↦ hx (Subtype.ext h.symm)
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hx', hnot]
  have horb_adj : ∀ k : ℕ, G.Adj ((σ ^ k) v₀).1 ((σ ^ (k + 1)) v₀).1 := by
    intro k
    have hne : σ ((σ ^ k) v₀) ≠ (σ ^ k) v₀ := by
      intro heq
      apply hne1
      rw [← Perm.mul_apply, ← pow_succ'] at heq
      exact (σ ^ k).injective heq
    simpa [pow_succ', Perm.mul_apply] using hadj_step ((σ ^ k) v₀) hne
  have : Nonempty (cycleOfPerm G S hv σ).verts := ⟨⟨v, ⟨0, rfl⟩⟩⟩
  refine ⟨⟨v, ⟨0, rfl⟩⟩, ⟨fun a b ↦ ?_⟩, ?_⟩
  · obtain ⟨ka, hka⟩ := a.2
    obtain ⟨kb, hkb⟩ := b.2
    have hreach0 : ∀ k : ℕ, (cycleOfPerm G S hv σ).coe.Reachable ⟨v, ⟨0, rfl⟩⟩
        ⟨((σ ^ k) v₀).1, ⟨k, rfl⟩⟩ := by
      intro k
      induction k with
      | zero => exact .refl _
      | succ k ih =>
        refine ih.trans (Adj.reachable ?_)
        simp only [Subgraph.coe_adj, cycleOfPerm]
        exact Or.inl ⟨horb_adj k, k, rfl, rfl⟩
    have ha : (⟨((σ ^ ka) v₀).1, ⟨ka, rfl⟩⟩ : (cycleOfPerm G S hv σ).verts) = a :=
      Subtype.ext hka
    have hb : (⟨((σ ^ kb) v₀).1, ⟨kb, rfl⟩⟩ : (cycleOfPerm G S hv σ).verts) = b :=
      Subtype.ext hkb
    exact (ha ▸ hreach0 ka).symm.trans (hb ▸ hreach0 kb)
  · intro x
    obtain ⟨k, hk⟩ := x.2
    have hx_eq : x = ⟨((σ ^ k) v₀).1, ⟨k, rfl⟩⟩ := Subtype.ext hk.symm
    subst hx_eq
    have hperiod : ∃ p : ℕ, 3 ≤ p ∧ (σ ^ p) v₀ = v₀ ∧
        ∀ a b : ℕ, a < p → b < p → (σ ^ a) v₀ = (σ ^ b) v₀ → a = b := by
      have hfin : ∃ m : ℕ, 0 < m ∧ (σ ^ m) v₀ = v₀ := by
        obtain ⟨m, hmpos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite σ)
        exact ⟨m, hmpos, by simp [hm]⟩
      let p := Nat.find hfin
      have hp_spec : 0 < p ∧ (σ ^ p) v₀ = v₀ := Nat.find_spec hfin
      have hp_min : ∀ m < p, ¬ (0 < m ∧ (σ ^ m) v₀ = v₀) := fun m hm ↦ Nat.find_min hfin hm
      have hp3 : 3 ≤ p := by
        by_contra hlt
        interval_cases p
        · omega
        · rw [pow_one] at hp_spec; exact hne1 hp_spec.2
        · rw [pow_two, Perm.mul_apply] at hp_spec; exact hne2 hp_spec.2
      refine ⟨p, hp3, hp_spec.2, fun a b ha hb hab ↦ ?_⟩
      wlog hle : a ≤ b generalizing a b
      · exact (this b a hb ha hab.symm (by omega)).symm
      by_cases heq : a = b
      · exact heq
      · exfalso
        apply hp_min (b - a) (by omega)
        refine ⟨by omega, ?_⟩
        apply (σ ^ a).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, hab]
    obtain ⟨p, hp3, hppow, hp_inj⟩ := hperiod
    let w₁ : (cycleOfPerm G S hv σ).verts := ⟨((σ ^ (k + 1)) v₀).1, ⟨k + 1, rfl⟩⟩
    let w₂ : (cycleOfPerm G S hv σ).verts := ⟨((σ ^ (k + p - 1)) v₀).1, ⟨k + p - 1, rfl⟩⟩
    have hw_ne : w₁ ≠ w₂ := by
      intro heq
      have hval : (σ ^ (k + 1)) v₀ = (σ ^ (k + p - 1)) v₀ := Subtype.ext (Subtype.mk.inj heq)
      have hshift : (σ ^ 1) v₀ = (σ ^ (p - 1)) v₀ := by
        apply (σ ^ k).injective
        rw [← Perm.mul_apply, ← pow_add, ← Perm.mul_apply, ← pow_add,
          ← Nat.add_sub_assoc (by omega)]
        exact hval
      have := hp_inj 1 (p - 1) (by omega) (by omega) hshift
      omega
    have hset : (cycleOfPerm G S hv σ).coe.neighborSet ⟨((σ ^ k) v₀).1, ⟨k, rfl⟩⟩ =
        {w₁, w₂} := by
      ext y
      simp only [mem_neighborSet, Subgraph.coe_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro (⟨_, m, hm1, hm2⟩ | ⟨_, m, hm1, hm2⟩)
        · have hm_eq : (σ ^ m) v₀ = (σ ^ k) v₀ := Subtype.ext hm1
          have hstep : (σ ^ (m + 1)) v₀ = (σ ^ (k + 1)) v₀ := by
            rw [pow_succ', Perm.mul_apply, hm_eq, ← Perm.mul_apply, ← pow_succ']
          left
          exact Subtype.ext (hm2.symm.trans (congrArg Subtype.val hstep))
        · have hm_eq : (σ ^ (m + 1)) v₀ = (σ ^ k) v₀ := Subtype.ext hm2
          have hstep : (σ ^ m) v₀ = (σ ^ (k + p - 1)) v₀ := by
            apply σ.injective
            rw [← Perm.mul_apply, ← pow_succ', hm_eq, ← Perm.mul_apply, ← pow_succ',
              Nat.sub_add_cancel (by omega), pow_add, Perm.mul_apply, hppow]
          right
          exact Subtype.ext (hm1.symm.trans (congrArg Subtype.val hstep))
      · rintro (rfl | rfl)
        · exact Or.inl ⟨horb_adj k, k, rfl, rfl⟩
        · refine Or.inr ⟨?_, k + p - 1, rfl, ?_⟩
          · have hstep : ((σ ^ (k + p - 1 + 1)) v₀).1 = ((σ ^ k) v₀).1 := by
              rw [Nat.sub_add_cancel (by omega), pow_add, Perm.mul_apply, hppow]
            exact hstep ▸ G.adj_symm (horb_adj (k + p - 1))
          · rw [Nat.sub_add_cancel (by omega), pow_add, Perm.mul_apply, hppow]
    rw [hset, Set.ncard_pair hw_ne]

section CycleHelpers

variable {V : Type*}

private lemma exists_two_neighbors_in_cycle (G : SimpleGraph V) {C : G.Subgraph}
    (hC : IsCycleSubgraph G C) {v : V} (hv : v ∈ C.verts) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ C.Adj v w₁ ∧ C.Adj v w₂ ∧ ∀ w, C.Adj v w → w = w₁ ∨ w = w₂ := by
  have h2 := hC.ncard_neighborSet_eq_two ⟨v, hv⟩
  obtain ⟨x₁, x₂, hne, hset⟩ := Set.ncard_eq_two.mp h2
  refine ⟨x₁.1, x₂.1, fun h ↦ hne (Subtype.ext h), ?_, ?_, fun w hw ↦ ?_⟩
  · have : x₁ ∈ C.coe.neighborSet ⟨v, hv⟩ := by rw [hset]; simp
    exact this
  · have : x₂ ∈ C.coe.neighborSet ⟨v, hv⟩ := by rw [hset]; simp
    exact this
  · have hwv : w ∈ C.verts := C.edge_vert (C.adj_symm hw)
    have : (⟨w, hwv⟩ : C.verts) ∈ C.coe.neighborSet ⟨v, hv⟩ := hw
    rw [hset] at this
    rcases this with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)

private lemma step_uniq_in_cycle (G : SimpleGraph V) {C : G.Subgraph}
    (hC : IsCycleSubgraph G C) (x prev y₁ y₂ : {z : V // z ∈ C.verts})
    (hxp : C.coe.Adj x prev) (hxy₁ : C.coe.Adj x y₁) (hxy₂ : C.coe.Adj x y₂)
    (hy₁p : y₁ ≠ prev) (hy₂p : y₂ ≠ prev) : y₁ = y₂ := by
  obtain ⟨u₁, u₂, _, _, _, hxu_all⟩ := exists_two_neighbors_in_cycle G hC x.2
  have hp : prev.1 = u₁ ∨ prev.1 = u₂ := hxu_all prev.1 hxp
  have h1 : y₁.1 = u₁ ∨ y₁.1 = u₂ := hxu_all y₁.1 hxy₁
  have h2 : y₂.1 = u₁ ∨ y₂.1 = u₂ := hxu_all y₂.1 hxy₂
  apply Subtype.ext
  rcases hp with hp | hp <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (Subtype.ext (h1.trans hp.symm)) hy₁p
  · exact absurd (Subtype.ext (h1.trans hp.symm)) hy₁p
  · exact absurd (Subtype.ext (h2.trans hp.symm)) hy₂p
  · exact h1.trans h2.symm
  · exact h1.trans h2.symm
  · exact absurd (Subtype.ext (h2.trans hp.symm)) hy₂p
  · exact absurd (Subtype.ext (h1.trans hp.symm)) hy₁p
  · exact absurd (Subtype.ext (h1.trans hp.symm)) hy₁p

private lemma orbit_eq_univ_of_cycle (G : SimpleGraph V) {C : G.Subgraph}
    (hC : IsCycleSubgraph G C) (hfin : Finite {z : V // z ∈ C.verts})
    (τ : Perm {z : V // z ∈ C.verts})
    (hadj : ∀ x : {z : V // z ∈ C.verts}, C.coe.Adj x (τ x))
    (v₀ : {z : V // z ∈ C.verts}) (hne2 : τ (τ v₀) ≠ v₀)
    (z : {z : V // z ∈ C.verts}) :
    ∃ n : ℕ, (τ ^ n) v₀ = z := by
  let O : Set {z : V // z ∈ C.verts} := {y | ∃ n : ℕ, (τ ^ n) v₀ = y}
  have hclosed : ∀ a b : {z : V // z ∈ C.verts}, a ∈ O → C.coe.Adj a b → b ∈ O := by
    rintro a b ⟨n, rfl⟩ hab
    have : Finite {z : V // z ∈ C.verts} := hfin
    obtain ⟨p, hppos, hppow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite τ)
    let fwd := (τ ^ (n + 1)) v₀
    let bwd := (τ ^ (n + p - 1)) v₀
    have hfwd : C.coe.Adj ((τ ^ n) v₀) fwd := by
      simpa [fwd, pow_succ', Perm.mul_apply] using hadj ((τ ^ n) v₀)
    have hbwd : C.coe.Adj ((τ ^ n) v₀) bwd := by
      have h1 : C.coe.Adj bwd (τ bwd) := hadj bwd
      have h2 : τ bwd = (τ ^ n) v₀ := by
        rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega), pow_add,
          Perm.mul_apply, hppow, Perm.one_apply]
      exact (h2 ▸ h1).symm
    have hne_fb : fwd ≠ bwd := by
      intro heq
      apply hne2
      apply (τ ^ n).injective
      have h1 : (τ ^ (n + 2)) v₀ = (τ ^ n) v₀ := by
        have h2 : τ fwd = τ bwd := congrArg τ heq
        have h3 : τ bwd = (τ ^ n) v₀ := by
          rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega), pow_add,
            Perm.mul_apply, hppow, Perm.one_apply]
        simpa [fwd, pow_succ', Perm.mul_apply, h3] using h2
      rw [pow_add, sq, Perm.mul_apply, Perm.mul_apply] at h1
      exact h1
    have hb_or : b = fwd ∨ b = bwd := by
      by_cases h1 : b = fwd
      · exact Or.inl h1
      · exact Or.inr (step_uniq_in_cycle G hC ((τ ^ n) v₀) fwd b bwd hfwd hab hbwd h1 hne_fb.symm)
    rcases hb_or with rfl | rfl
    · exact ⟨n + 1, rfl⟩
    · exact ⟨n + p - 1, rfl⟩
  obtain ⟨w⟩ := hC.connected v₀ z
  have hv₀ : v₀ ∈ O := ⟨0, rfl⟩
  have hwalk : ∀ {a b : {z : V // z ∈ C.verts}}, C.coe.Walk a b → a ∈ O → b ∈ O := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y _ hxy _ ih => exact fun hx ↦ ih (hclosed x y hx hxy)
  exact hwalk w hv₀

end CycleHelpers

omit [Fintype V] in
private lemma card_cycle_orientations [Finite V] (G : SimpleGraph V)
    {C : G.Subgraph} (hC : IsCycleSubgraph G C) {v : V} (hv : v ∈ C.verts)
    [Fintype {x : V // x ∈ C.verts}] [DecidableEq {x : V // x ∈ C.verts}]
    [DecidableRel C.Adj] :
    (Finset.univ.filter fun τ : Perm {x : V // x ∈ C.verts} ↦
      (∀ x : {x : V // x ∈ C.verts}, C.Adj x.1 (τ x).1) ∧
        τ (⟨v, hv⟩ : {x : V // x ∈ C.verts}) ≠ (⟨v, hv⟩ : {x : V // x ∈ C.verts}) ∧
        τ (τ (⟨v, hv⟩ : {x : V // x ∈ C.verts})) ≠ (⟨v, hv⟩ : {x : V // x ∈ C.verts})).card = 2 ∧
      ∀ τ : Perm {x : V // x ∈ C.verts},
        (∀ x : {x : V // x ∈ C.verts}, C.Adj x.1 (τ x).1) →
        τ (⟨v, hv⟩ : {x : V // x ∈ C.verts}) ≠ (⟨v, hv⟩ : {x : V // x ∈ C.verts}) →
        τ (τ (⟨v, hv⟩ : {x : V // x ∈ C.verts})) ≠ (⟨v, hv⟩ : {x : V // x ∈ C.verts}) →
        (∏ _x : {x : V // x ∈ C.verts}, (-1 : R)) = (-1 : R) ^ C.verts.ncard := by
  classical
  refine ⟨?_, fun _ _ _ _ ↦ ?_⟩
  · obtain ⟨w₁, w₂, hwne, hvw₁, hvw₂, hvw_all⟩ := exists_two_neighbors_in_cycle G hC hv
    have hw₁_mem : w₁ ∈ C.verts := C.edge_vert (C.adj_symm hvw₁)
    have hw₂_mem : w₂ ∈ C.verts := C.edge_vert (C.adj_symm hvw₂)
    let α := {x : V // x ∈ C.verts}
    have : Finite α := Subtype.finite
    let v₀ : α := ⟨v, hv⟩
    let w₁' : α := ⟨w₁, hw₁_mem⟩
    let w₂' : α := ⟨w₂, hw₂_mem⟩
    have hvw₁' : C.coe.Adj v₀ w₁' := hvw₁
    have hvw'_all : ∀ z : α, C.coe.Adj v₀ z → z = w₁' ∨ z = w₂' := fun z hz ↦ by
      rcases hvw_all z.1 hz with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    let F := Finset.univ.filter fun τ : Perm α ↦
      (∀ x : α, C.coe.Adj x (τ x)) ∧ τ v₀ ≠ v₀ ∧ τ (τ v₀) ≠ v₀
    have huniq : ∀ τ₁ ∈ F, ∀ τ₂ ∈ F, τ₁ v₀ = τ₂ v₀ → τ₁ = τ₂ := by
      intro τ₁ hτ₁ τ₂ hτ₂ heq0
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hτ₁ hτ₂
      have hpow : ∀ n : ℕ, (τ₁ ^ n) v₀ = (τ₂ ^ n) v₀ ∧ (τ₁ ^ (n + 1)) v₀ = (τ₂ ^ (n + 1)) v₀ := by
        intro n
        induction n with
        | zero => exact ⟨rfl, by simpa using heq0⟩
        | succ n ih =>
          refine ⟨ih.2, ?_⟩
          have hxp : C.coe.Adj ((τ₁ ^ (n + 1)) v₀) ((τ₁ ^ n) v₀) := by
            have h1 : C.coe.Adj ((τ₁ ^ n) v₀) (τ₁ ((τ₁ ^ n) v₀)) := hτ₁.1 _
            simpa [pow_succ', Perm.mul_apply] using h1.symm
          have hxy₁ : C.coe.Adj ((τ₁ ^ (n + 1)) v₀) ((τ₁ ^ (n + 2)) v₀) := by
            simpa [pow_succ', Perm.mul_apply] using hτ₁.1 ((τ₁ ^ (n + 1)) v₀)
          have hxy₂ : C.coe.Adj ((τ₁ ^ (n + 1)) v₀) ((τ₂ ^ (n + 2)) v₀) := by
            have h2 : C.coe.Adj ((τ₂ ^ (n + 1)) v₀) ((τ₂ ^ (n + 2)) v₀) := by
              simpa [pow_succ', Perm.mul_apply] using hτ₂.1 ((τ₂ ^ (n + 1)) v₀)
            rw [← ih.2] at h2
            exact h2
          have hy₁p : (τ₁ ^ (n + 2)) v₀ ≠ (τ₁ ^ n) v₀ := by
            intro heq
            apply hτ₁.2.2
            apply (τ₁ ^ n).injective
            rw [pow_add, sq, Perm.mul_apply, Perm.mul_apply] at heq
            exact heq
          have hy₂p : (τ₂ ^ (n + 2)) v₀ ≠ (τ₁ ^ n) v₀ := by
            intro heq
            apply hτ₂.2.2
            apply (τ₂ ^ n).injective
            rw [ih.1, pow_add, sq, Perm.mul_apply, Perm.mul_apply] at heq
            exact heq
          exact step_uniq_in_cycle G hC _ _ _ _ hxp hxy₁ hxy₂ hy₁p hy₂p
      ext z
      obtain ⟨n, rfl⟩ := orbit_eq_univ_of_cycle G hC inferInstance τ₁ hτ₁.1 v₀ hτ₁.2.2 z
      have h1 : τ₁ ((τ₁ ^ n) v₀) = (τ₁ ^ (n + 1)) v₀ := by rw [pow_succ', Perm.mul_apply]
      have h2 : τ₂ ((τ₁ ^ n) v₀) = (τ₂ ^ (n + 1)) v₀ := by
        have ih1 := (hpow n).1
        rw [ih1, pow_succ', Perm.mul_apply]
      exact congrArg Subtype.val (h1.trans ((hpow n).2.trans h2.symm))
    have hex_τ : ∃ τ1 ∈ F, τ1 v₀ = w₁' := by
      let nextNbh : α → α → α := fun prev curr ↦
        let h := exists_two_neighbors_in_cycle G hC curr.2
        if h.choose = prev.1 then
          ⟨h.choose_spec.choose, C.edge_vert (C.adj_symm h.choose_spec.choose_spec.2.2.1)⟩
        else ⟨h.choose, C.edge_vert (C.adj_symm h.choose_spec.choose_spec.2.1)⟩
      have hnext_spec : ∀ prev curr : α, C.coe.Adj curr prev →
          C.coe.Adj curr (nextNbh prev curr) ∧ nextNbh prev curr ≠ prev := by
        intro prev curr _
        dsimp only [nextNbh]
        let h := exists_two_neighbors_in_cycle G hC curr.2
        obtain ⟨hune, hcu₁, hcu₂, _⟩ := h.choose_spec.choose_spec
        split_ifs with heq
        · refine ⟨hcu₂, fun h2 ↦ hune ?_⟩
          exact heq.trans (congrArg Subtype.val h2).symm
        · refine ⟨hcu₁, fun h1 ↦ heq (congrArg Subtype.val h1)⟩
      let stepPair : α × α → α × α := fun q ↦ (q.2, nextNbh q.1 q.2)
      let f : ℕ → α := fun n ↦ (Nat.iterate stepPair n (v₀, w₁')).1
      have hf_pair : ∀ n : ℕ, Nat.iterate stepPair n (v₀, w₁') = (f n, f (n + 1)) := by
        intro n
        have h1 : f (n + 1) = (Nat.iterate stepPair n (v₀, w₁')).2 := by
          change (Nat.iterate stepPair (n + 1) (v₀, w₁')).1 = _
          rw [Function.iterate_succ_apply']
        exact Prod.ext rfl h1.symm
      have hf0 : f 0 = v₀ := rfl
      have hf1 : f 1 = w₁' := rfl
      have hf_step : ∀ m : ℕ, f (m + 2) = nextNbh (f m) (f (m + 1)) := by
        intro m
        have h1 : f (m + 2) = (stepPair (Nat.iterate stepPair m (v₀, w₁'))).2 := by
          change (Nat.iterate stepPair (m + 2) (v₀, w₁')).1 = _
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rw [h1, hf_pair m]
      have hf_adj : ∀ n : ℕ, C.coe.Adj (f n) (f (n + 1)) := by
        intro n
        induction n using Nat.twoStepInduction with
        | zero => rw [hf0, hf1]; exact hvw₁'
        | one => rw [hf1, hf_step 0, hf0, hf1]; exact (hnext_spec v₀ w₁' hvw₁'.symm).1
        | more n _ ih2 =>
          rw [show n + 2 + 1 = (n + 1) + 2 from rfl, hf_step (n + 1)]
          exact (hnext_spec (f (n + 1)) (f (n + 1 + 1)) ih2.symm).1
      have hf_ne2 : ∀ n : ℕ, f (n + 2) ≠ f n := by
        intro n
        induction n using Nat.twoStepInduction with
        | zero =>
          rw [hf_step 0, hf0, hf1]
          exact (hnext_spec v₀ w₁' hvw₁'.symm).2
        | one =>
          rw [hf_step 1, hf1, hf_step 0, hf0, hf1]
          exact (hnext_spec w₁' (nextNbh v₀ w₁') (hnext_spec v₀ w₁' hvw₁'.symm).1.symm).2
        | more n _ _ =>
          rw [show n + 2 + 2 = (n + 2) + 2 from rfl, hf_step (n + 2)]
          exact (hnext_spec (f (n + 2)) (f (n + 3)) (hf_adj (n + 2)).symm).2
      have hrep : ∃ b : ℕ, 0 < b ∧ ∃ a < b, f a = f b := by
        obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite f
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact ⟨b, by omega, a, hlt, hab⟩
        · exact absurd rfl hne
        · exact ⟨a, by omega, b, hgt, hab.symm⟩
      let p := Nat.find hrep
      have hp_spec : 0 < p ∧ ∃ a < p, f a = f p := Nat.find_spec hrep
      have hp0 : 0 < p := hp_spec.1
      have hp_min : ∀ m < p, ¬ (0 < m ∧ ∃ a < m, f a = f m) := fun m hm ↦ Nat.find_min hrep hm
      have hp_zero : f p = v₀ := by
        obtain ⟨a, hap, hfa⟩ := hp_spec.2
        cases a with
        | zero => exact hfa.symm
        | succ k =>
          exfalso
          obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
          have hkm : k < m := by omega
          have hadj_fk : C.coe.Adj (f (k + 1)) (f k) := (hf_adj k).symm
          have hadj_fk2 : C.coe.Adj (f (k + 1)) (f (k + 2)) := hf_adj (k + 1)
          have hfa' : f (k + 1) = f (m + 1) := hm ▸ hfa
          have hadj_fm : C.coe.Adj (f (k + 1)) (f m) := by
            rw [hfa']; exact (hf_adj m).symm
          have hne_fk : f (k + 2) ≠ f k := hf_ne2 k
          have hfm_or : f m = f k ∨ f m = f (k + 2) := by
            have := step_uniq_in_cycle G hC (f (k + 1)) (f k) (f m) (f (k + 2))
              hadj_fk hadj_fm hadj_fk2
            by_cases h1 : f m = f k
            · exact Or.inl h1
            · exact Or.inr (this h1 hne_fk)
          rcases hfm_or with h1 | h2
          · exact hp_min m (by omega) ⟨by omega, k, hkm, h1.symm⟩
          · by_cases hmk2 : m = k + 2
            · subst hmk2; exact hf_ne2 (k + 1) (by rw [hm] at hfa; exact hfa.symm)
            · by_cases hmk1 : m = k + 1
              · subst hmk1; exact C.coe.loopless.irrefl _ (h2 ▸ hf_adj (k + 1))
              · rcases lt_trichotomy m (k + 2) with hlt | heq | hgt
                · have hlt' : k + 2 < p := by omega
                  exact hp_min (k + 2) hlt' ⟨by omega, m, hlt, h2⟩
                · exact hmk2 heq
                · exact hp_min m (by omega) ⟨by omega, k + 2, hgt, h2.symm⟩
      have hp3 : 3 ≤ p := by
        by_contra hlt
        rcases Nat.eq_zero_or_pos p with hpz | _
        · omega
        · by_cases hp1 : p = 1
          · have h1 : f 1 = v₀ := hp1 ▸ hp_zero
            exact C.coe.loopless.irrefl v₀ ((hf1.symm.trans h1) ▸ hvw₁')
          · have hp2 : p = 2 := by omega
            exact hf_ne2 0 ((hp2 ▸ hp_zero).trans hf0.symm)
      have hp_inj : ∀ i j : ℕ, i < p → j < p → f i = f j → i = j := by
        intro i j hi hj hij
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact absurd ⟨by omega, i, hlt, hij⟩ (hp_min j hj)
        · rfl
        · exact absurd ⟨by omega, j, hgt, hij.symm⟩ (hp_min i hi)
      have hf_shift : ∀ n : ℕ, f (n + p) = f n := by
        intro n
        induction n using Nat.twoStepInduction with
        | zero => rw [Nat.zero_add]; exact hp_zero.trans hf0.symm
        | one =>
          have h1 : C.coe.Adj v₀ (f (p + 1)) := by
            have h := hf_adj p
            rwa [hp_zero] at h
          have h2 : C.coe.Adj v₀ (f (p - 1)) := by
            have h := (hf_adj (p - 1)).symm
            rwa [Nat.sub_add_cancel (by omega), hp_zero] at h
          have hne_1 : f (p - 1) ≠ w₁' := by
            intro heq
            have := hp_inj (p - 1) 1 (by omega) (by omega) heq
            omega
          have hne_2 : f (p + 1) ≠ f (p - 1) := by
            have h := hf_ne2 (p - 1)
            rwa [show p - 1 + 2 = p + 1 by omega] at h
          rw [Nat.add_comm 1 p]
          exact step_uniq_in_cycle G hC v₀ (f (p - 1)) (f (p + 1)) w₁' h2 h1 hvw₁' hne_2 hne_1.symm
        | more n ih1 ih2 =>
          have h1 : C.coe.Adj (f (n + 1)) (f (n + 2 + p)) := by
            have h := hf_adj (n + 1 + p)
            rwa [ih2, show n + 1 + p + 1 = n + 2 + p by omega] at h
          have h2 : C.coe.Adj (f (n + 1)) (f (n + p)) := by
            rw [ih1]
            exact (hf_adj n).symm
          have hne1 : f (n + 2 + p) ≠ f (n + p) := by
            have h := hf_ne2 (n + p)
            rwa [show n + p + 2 = n + 2 + p by omega] at h
          have hne2' : f (n + 2) ≠ f (n + p) := fun h ↦ hf_ne2 n (h.trans ih1)
          exact step_uniq_in_cycle G hC (f (n + 1)) (f (n + p)) (f (n + 2 + p)) (f (n + 2))
            h2 h1 (hf_adj (n + 1)) hne1 hne2'
      have hf_mod : ∀ n : ℕ, f n = f (n % p) := by
        intro n
        obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < p ∧ n = q * p + r :=
          ⟨n / p, n % p, Nat.mod_lt n hp0, (Nat.div_add_mod n p).symm.trans (by ring)⟩
        rw [Nat.add_comm (q * p) r]
        simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show r + (q + 1) * p = (r + q * p) + p by ring, hf_shift, ih]
      have hf_surj : ∀ z : α, ∃ i < p, f i = z := by
        let S : Set α := {z : α | ∃ i < p, f i = z}
        have hclosed : ∀ a b : α, a ∈ S → C.coe.Adj a b → b ∈ S := by
          rintro a b ⟨i, hip, rfl⟩ hab
          have hadj1 : C.coe.Adj (f i) (f (i + 1)) := hf_adj i
          have hadj2 : C.coe.Adj (f i) (f (i + p - 1)) := by
            have h := (hf_adj (i + p - 1)).symm
            rwa [Nat.sub_add_cancel (by omega), hf_shift] at h
          have hne12 : f (i + 1) ≠ f (i + p - 1) := by
            intro heq
            have hmod := hp_inj ((i + 1) % p) ((i + p - 1) % p)
              (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0)
              ((hf_mod (i + 1)).symm.trans (heq.trans (hf_mod (i + p - 1))))
            by_cases hi0 : i = 0
            · subst hi0
              simp only [zero_add] at hmod
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
              omega
            · by_cases hlt1 : i + 1 < p
              · rw [Nat.mod_eq_of_lt hlt1] at hmod
                have hge : p ≤ i + p - 1 := by omega
                have hsub_lt : i + p - 1 - p < p := by omega
                rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at hmod
                omega
              · have hi_eq : i = p - 1 := by omega
                subst hi_eq
                rw [Nat.sub_add_cancel (by omega), Nat.mod_self] at hmod
                have hge : p ≤ p - 1 + p - 1 := by omega
                have hsub_lt : p - 1 + p - 1 - p < p := by omega
                rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at hmod
                omega
          have hb_or : b = f (i + 1) ∨ b = f (i + p - 1) := by
            by_cases h1 : b = f (i + 1)
            · exact Or.inl h1
            · exact Or.inr (step_uniq_in_cycle G hC (f i) (f (i + 1)) b (f (i + p - 1))
                hadj1 hab hadj2 h1 hne12.symm)
          rcases hb_or with rfl | rfl
          · exact ⟨(i + 1) % p, Nat.mod_lt _ hp0, (hf_mod (i + 1)).symm⟩
          · exact ⟨(i + p - 1) % p, Nat.mod_lt _ hp0, (hf_mod (i + p - 1)).symm⟩
        intro z
        obtain ⟨w⟩ := hC.connected v₀ z
        have hv₀ : v₀ ∈ S := ⟨0, hp0, rfl⟩
        have hwalk : ∀ {a b : α}, C.coe.Walk a b → a ∈ S → b ∈ S := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons x y _ hxy _ ih => exact fun hx ↦ ih (hclosed x y hx hxy)
        exact hwalk w hv₀
      let eFin : Fin p ≃ α :=
        Equiv.ofBijective (fun i : Fin p ↦ f i.1)
          ⟨fun {i j} h ↦ Fin.ext (hp_inj i.1 j.1 i.2 j.2 h),
           fun z ↦ let ⟨i, hip, hi⟩ := hf_surj z; ⟨⟨i, hip⟩, hi⟩⟩
      have heFin_apply : ∀ i : Fin p, eFin i = f i.1 := fun _ ↦ rfl
      let shiftFin : Perm (Fin p) :=
        { toFun := fun i ↦ ⟨(i.1 + 1) % p, Nat.mod_lt _ hp0⟩
          invFun := fun i ↦ ⟨(i.1 + p - 1) % p, Nat.mod_lt _ hp0⟩
          left_inv := fun i ↦ Fin.ext <| by
            dsimp only
            by_cases h1 : i.1 + 1 = p
            · rw [h1, Nat.mod_self]
              have h2 : 0 + p - 1 = p - 1 := by omega
              rw [h2, Nat.mod_eq_of_lt (a := p - 1) (b := p) (by omega)]
              omega
            · rw [Nat.mod_eq_of_lt (a := i.1 + 1) (b := p) (by omega)]
              have h2 : i.1 + 1 + p - 1 = i.1 + p := by omega
              rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          right_inv := fun i ↦ Fin.ext <| by
            dsimp only
            by_cases hi0 : i.1 = 0
            · rw [hi0, zero_add]
              rw [Nat.mod_eq_of_lt (a := p - 1) (b := p) (by omega),
                Nat.sub_add_cancel (by omega), Nat.mod_self]
            · have h1 : i.1 + p - 1 = (i.1 - 1) + p := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (a := i.1 - 1) (b := p) (by omega)]
              have h2 : i.1 - 1 + 1 = i.1 := by omega
              rw [h2, Nat.mod_eq_of_lt i.2] }
      let τ1 : Perm α := eFin.permCongr shiftFin
      refine ⟨τ1, ?_, ?_⟩
      · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun x ↦ ?_, ?_, ?_⟩
        · obtain ⟨i, rfl⟩ : ∃ i : Fin p, eFin i = x := eFin.surjective x
          have hτx : τ1 (eFin i) = eFin (shiftFin i) := by
            simp [τ1, Equiv.permCongr_apply]
          rw [hτx, heFin_apply, heFin_apply]
          simp only [shiftFin, Equiv.coe_fn_mk]
          rw [← hf_mod (i.1 + 1)]
          exact hf_adj i.1
        · have hv₀_eq : v₀ = eFin ⟨0, hp0⟩ := rfl
          have hstep1 : τ1 (eFin ⟨0, hp0⟩) = eFin (shiftFin ⟨0, hp0⟩) := by
            simp [τ1, Equiv.permCongr_apply]
          rw [hv₀_eq, hstep1]
          intro h
          have hinj := eFin.injective h
          have hval : (0 + 1) % p = 0 := congrArg Fin.val hinj
          rw [Nat.mod_eq_of_lt (a := 0 + 1) (b := p) (by omega)] at hval
          omega
        · have hv₀_eq : v₀ = eFin ⟨0, hp0⟩ := rfl
          have hstep1 : τ1 (eFin ⟨0, hp0⟩) = eFin (shiftFin ⟨0, hp0⟩) := by
            simp [τ1, Equiv.permCongr_apply]
          have hstep2 : τ1 (eFin (shiftFin ⟨0, hp0⟩)) =
              eFin (shiftFin (shiftFin ⟨0, hp0⟩)) := by
            simp [τ1, Equiv.permCongr_apply]
          rw [hv₀_eq, hstep1, hstep2]
          intro h
          have hinj := eFin.injective h
          have hval : ((0 + 1) % p + 1) % p = 0 := congrArg Fin.val hinj
          have h1 : (0 + 1) % p = 1 := Nat.mod_eq_of_lt (a := 0 + 1) (b := p) (by omega)
          rw [h1, Nat.mod_eq_of_lt (a := 1 + 1) (b := p) (by omega)] at hval
          omega
      · have hv₀_eq : v₀ = eFin ⟨0, hp0⟩ := rfl
        have hstep1 : τ1 (eFin ⟨0, hp0⟩) = eFin (shiftFin ⟨0, hp0⟩) := by
          simp [τ1, Equiv.permCongr_apply]
        rw [hv₀_eq, hstep1, heFin_apply]
        simp only [shiftFin, Equiv.coe_fn_mk]
        rw [Nat.mod_eq_of_lt (a := 0 + 1) (b := p) (by omega)]
        rfl
    obtain ⟨τ1, hτ1_mem, hτ1_v⟩ := hex_τ
    have hτ1_spec := (Finset.mem_filter.mp hτ1_mem).2
    let τ2 : Perm α := τ1.symm
    have hτ2_mem : τ2 ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun x ↦ ?_, ?_, ?_⟩
      · have h := hτ1_spec.1 (τ1.symm x)
        rw [τ1.apply_symm_apply] at h
        exact h.symm
      · intro h
        exact hτ1_spec.2.1 (τ1.symm_apply_eq.mp h).symm
      · intro h
        apply hτ1_spec.2.2
        have h1 : τ1 (τ1 (τ1.symm (τ1.symm v₀))) = τ1 (τ1 v₀) := congrArg (fun z ↦ τ1 (τ1 z)) h
        simpa using h1.symm
    have hτ_ne : τ1 ≠ τ2 := by
      intro h
      apply hτ1_spec.2.2
      have h1 : τ1 (τ1 v₀) = τ1 (τ2 v₀) := congrArg τ1 (congrFun (congrArg DFunLike.coe h) v₀)
      simpa [τ2] using h1
    have hτ2_v : τ2 v₀ = w₂' := by
      have hadj : C.coe.Adj v₀ (τ2 v₀) := (Finset.mem_filter.mp hτ2_mem).2.1 v₀
      rcases hvw'_all (τ2 v₀) hadj with h1 | h2
      · exfalso
        apply hτ_ne
        exact huniq τ1 hτ1_mem τ2 hτ2_mem (hτ1_v.trans h1.symm)
      · exact h2
    have hF_eq : F = {τ1, τ2} := by
      ext τ
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hτ ↦ ?_, ?_⟩
      · have hadj : C.coe.Adj v₀ (τ v₀) := (Finset.mem_filter.mp hτ).2.1 v₀
        rcases hvw'_all (τ v₀) hadj with h1 | h2
        · exact Or.inl (huniq τ hτ τ1 hτ1_mem (h1.trans hτ1_v.symm))
        · exact Or.inr (huniq τ hτ τ2 hτ2_mem (h2.trans hτ2_v.symm))
      · rintro (rfl | rfl)
        · exact hτ1_mem
        · exact hτ2_mem
    change F.card = 2
    rw [hF_eq, Finset.card_pair hτ_ne]
  · rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private def permSplitSubtype {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    {σ : Perm α // ∀ x : α, P x → P (σ x)} ≃ Perm {x : α // P x} × Perm {x : α // ¬ P x} where
  toFun σ :=
    let f : {x : α // P x} → {x : α // P x} := fun x ↦ ⟨σ.1 x.1, σ.2 x.1 x.2⟩
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨fun x y h ↦ Subtype.ext (σ.1.injective (congrArg Subtype.val h)), rfl⟩
    have hP_symm : ∀ x : α, P x → P (σ.1.symm x) := by
      intro x hx
      obtain ⟨z, hz⟩ := hf_bij.2 ⟨x, hx⟩
      have h1 : σ.1.symm x = z.1 := σ.1.symm_apply_eq.mpr (congrArg Subtype.val hz).symm
      exact h1 ▸ z.2
    ( { toFun := f
        invFun := fun x ↦ ⟨σ.1.symm x.1, hP_symm x.1 x.2⟩
        left_inv := fun _ ↦ Subtype.ext (σ.1.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (σ.1.apply_symm_apply _) },
      { toFun := fun x ↦ ⟨σ.1 x.1, fun h ↦ x.2 (by simpa using hP_symm (σ.1 x.1) h)⟩
        invFun := fun x ↦ ⟨σ.1.symm x.1, fun h ↦ x.2 (by simpa using σ.2 (σ.1.symm x.1) h)⟩
        left_inv := fun _ ↦ Subtype.ext (σ.1.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (σ.1.apply_symm_apply _) } )
  invFun p :=
    ⟨{ toFun := fun x ↦ if hx : P x then (p.1 ⟨x, hx⟩).1 else (p.2 ⟨x, hx⟩).1
       invFun := fun y ↦ if hy : P y then (p.1.symm ⟨y, hy⟩).1 else (p.2.symm ⟨y, hy⟩).1
       left_inv := fun x ↦ by
         by_cases hx : P x
         · have h1 : P (p.1 ⟨x, hx⟩).1 := (p.1 ⟨x, hx⟩).2
           simp [hx, h1]
         · have h1 : ¬ P (p.2 ⟨x, hx⟩).1 := (p.2 ⟨x, hx⟩).2
           simp [hx, h1]
       right_inv := fun y ↦ by
         by_cases hy : P y
         · have h1 : P (p.1.symm ⟨y, hy⟩).1 := (p.1.symm ⟨y, hy⟩).2
           simp [hy, h1]
         · have h1 : ¬ P (p.2.symm ⟨y, hy⟩).1 := (p.2.symm ⟨y, hy⟩).2
           simp [hy, h1] },
     fun x hx ↦ by simp [hx, (p.1 ⟨x, hx⟩).2]⟩
  left_inv σ := by
    ext x
    by_cases hx : P x <;> simp
  right_inv _ := by
    ext x
    · by_cases hx : P x.1
      · simp [hx]
      · exact absurd x.2 hx
    · by_cases hx : P x.1
      · exact absurd hx x.2
      · simp [hx]

/-- Vertex expansion of `per L_S(G)` at `v ∉ S` (Lemma 2.4):
`per L_S(G) = d_G(v) * per L_{S ∪ {v}}(G) + ∑_{u ∈ N_G(v), u ∉ S} per L_{S ∪ {u, v}}(G)`
`  + 2 * ∑_{C ∈ C_G(v), Disjoint C.verts S} (-1)^|V(C)| * per L_{S ∪ V(C)}(G)`. -/
theorem lapMinorPerm_eq_degree_mul_add_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [DecidablePred (· ∉ S)] [DecidablePred (fun C : G.Subgraph ↦ Disjoint C.verts S)]
    {v : V} (hv : v ∉ S) :
    lapMinorPerm R G S =
      (G.degree v : R) * lapMinorPerm R G (insert v S) +
      ∑ u ∈ (G.neighborFinset v).filter (fun u ↦ u ∉ S), lapMinorPerm R G (insert u (insert v S)) +
      2 * ∑ C ∈ (cycleSubgraphsThroughVertex G v).filter (fun C ↦ Disjoint C.verts S),
        (-1 : R) ^ C.verts.ncard * lapMinorPerm R G (C.verts ∪ S) := by
  classical
  let α := {x : V // x ∉ S}
  let v₀ : α := ⟨v, hv⟩
  let w : Perm α → R := fun σ ↦ ∏ x : α, lapMinor R G S x (σ x)
  rw [lapMinorPerm_eq_permanent, Matrix.permanent]
  have hw_symm : (∑ σ : Perm α, ∏ i : α, lapMinor R G S (σ i) i) = ∑ σ : Perm α, w σ := by
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    rw [lapMinor_apply, lapMinor_apply]
    by_cases h : σ i = i
    · simp [h]
    · have hne : (σ i).1 ≠ i.1 := fun h1 ↦ h (Subtype.ext h1)
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        hne, hne.symm, G.adj_comm]
  rw [hw_symm]
  let A₁ : Finset (Perm α) := Finset.univ.filter fun σ ↦ σ v₀ = v₀
  let A₂ : Finset (Perm α) := Finset.univ.filter fun σ ↦ σ v₀ ≠ v₀ ∧ σ (σ v₀) = v₀
  let A₃ : Finset (Perm α) := Finset.univ.filter fun σ ↦ σ v₀ ≠ v₀ ∧ σ (σ v₀) ≠ v₀
  have hpart : (∑ σ : Perm α, w σ) = (∑ σ ∈ A₁, w σ) + (∑ σ ∈ A₂, w σ) + (∑ σ ∈ A₃, w σ) := by
    have h12 : Disjoint A₁ A₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1
    have h123 : Disjoint (A₁ ∪ A₂) A₃ := Finset.disjoint_left.mpr fun σ h12m h3m ↦ by
      simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        at h12m h3m
      rcases h12m with h1 | h2
      · exact h3m.1 h1
      · exact h3m.2 h2.2
    have hunion : (A₁ ∪ A₂) ∪ A₃ = Finset.univ := by
      ext σ
      simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      by_cases h1 : σ v₀ = v₀
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : σ (σ v₀) = v₀
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr ⟨h1, h2⟩
    rw [← hunion, Finset.sum_union h123, Finset.sum_union h12]
  rw [hpart]
  congr 1
  · congr 1
    · rw [← Finset.sum_coe_sort A₁]
      let φ : {x : α // x ≠ v₀} ≃ {x : V // x ∉ insert v S} :=
        { toFun := fun x ↦ ⟨x.1.1, by
            rw [Set.mem_insert_iff, not_or]
            exact ⟨fun h ↦ x.2 (Subtype.ext h), x.1.2⟩⟩
          invFun := fun x ↦ ⟨⟨x.1, fun h ↦ x.2 (Set.mem_insert_of_mem v h)⟩,
            fun h ↦ x.2 (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let e₁ : A₁ ≃ Perm {x : V // x ∉ insert v S} :=
        (Equiv.subtypeEquivRight (fun σ ↦ by simp [A₁])).trans
          ((permFixEquiv v₀ v₀).trans (Equiv.permCongr φ))
      rw [lapMinorPerm_eq_permanent, Matrix.permanent, Finset.mul_sum]
      refine Fintype.sum_equiv e₁ _ _ fun σ ↦ ?_
      have hσv : σ.1 v₀ = v₀ := (Finset.mem_filter.mp σ.2).2
      dsimp only [w]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀)]
      have hdiag : lapMinor R G S v₀ (σ.1 v₀) = (G.degree v : R) := by
        rw [hσv, lapMinor_apply]
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, v₀]
      rw [hdiag]
      congr 1
      let eSub : {x : α // x ∈ Finset.univ.erase v₀} ≃ {x : α // x ≠ v₀} :=
        Equiv.subtypeEquivRight (fun x ↦ by simp)
      rw [← Finset.prod_coe_sort (Finset.univ.erase v₀)]
      refine Fintype.prod_equiv (eSub.trans φ) _ _ fun x ↦ ?_
      rw [lapMinor_apply, lapMinor_apply]
      have hxne : x.1 ≠ v₀ := (Finset.mem_erase.mp x.2).1
      have hσxne : σ.1 x.1 ≠ v₀ := fun h ↦ hxne (σ.1.injective (h.trans hσv.symm))
      have heSub_val : (eSub x).1 = x.1 := rfl
      have hstep : (e₁ σ) ((eSub.trans φ) x) = φ ⟨σ.1 x.1, hσxne⟩ := by
        simp [e₁, permFixEquiv, Equiv.permCongr_apply, heSub_val]
      rw [hstep]
      simp only [Equiv.trans_apply]
      have hφ_val : ∀ z : {x : α // x ≠ v₀}, (φ z).1 = z.1.1 := fun _ ↦ rfl
      rw [hφ_val, hφ_val, heSub_val]
      by_cases hxx : σ.1 x.1 = x.1
      · simp [hxx, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
      · have h1 : (σ.1 x.1).1 ≠ x.1.1 := fun h ↦ hxx (Subtype.ext h)
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, h1, h1.symm,
          G.adj_comm]
    · rw [← Finset.sum_coe_sort A₂]
      let e₂ : A₂ ≃ Σ u₀ : {x : α // x ≠ v₀},
          {σ : Perm α // σ v₀ = u₀.1 ∧ σ u₀.1 = v₀} :=
        { toFun := fun σ ↦
            have h := (Finset.mem_filter.mp σ.2).2
            ⟨⟨σ.1 v₀, h.1⟩, ⟨σ.1, rfl, h.2⟩⟩
          invFun := fun p ↦
            ⟨p.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [p.2.2.1]; exact p.1.2, by rw [p.2.2.1, p.2.2.2]⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨u₀, hu₀⟩, ⟨σ, h1, h2⟩⟩ ↦ by cases h1; rfl }
      rw [Fintype.sum_equiv e₂ (fun σ : A₂ ↦ w σ.1) (fun p ↦ w p.2.1) (fun _ ↦ rfl),
        Fintype.sum_sigma]
      have hterm2 : ∀ u₀ : {x : α // x ≠ v₀},
          (∑ σ : {σ : Perm α // σ v₀ = u₀.1 ∧ σ u₀.1 = v₀}, w σ.1) =
          if G.Adj v u₀.1.1 then lapMinorPerm R G (insert u₀.1.1 (insert v S)) else 0 := by
        intro u₀
        let β := {x : α // x ≠ v₀ ∧ x ≠ u₀.1}
        let ψ : β ≃ {x : V // x ∉ insert u₀.1.1 (insert v S)} :=
          { toFun := fun x ↦ ⟨x.1.1, by
              rw [Set.mem_insert_iff, Set.mem_insert_iff, not_or, not_or]
              exact ⟨fun h ↦ x.2.2 (Subtype.ext h), fun h ↦ x.2.1 (Subtype.ext h), x.1.2⟩⟩
            invFun := fun x ↦
              ⟨⟨x.1, fun h ↦ x.2 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h))⟩,
              ⟨fun h ↦ x.2 (Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr
                  (Or.inl (congrArg Subtype.val h)))),
               fun h ↦ x.2 (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let ePair : {σ : Perm α // σ v₀ = u₀.1 ∧ σ u₀.1 = v₀} ≃
            Perm {x : V // x ∉ insert u₀.1.1 (insert v S)} :=
          { toFun := fun σ ↦ Equiv.permCongr ψ
              { toFun := fun x ↦ ⟨σ.1 x.1,
                  ⟨fun h ↦ x.2.2 (σ.1.injective (h.trans σ.2.2.symm)),
                   fun h ↦ x.2.1 (σ.1.injective (h.trans σ.2.1.symm))⟩⟩
                invFun := fun y ↦ ⟨σ.1.symm y.1,
                  ⟨fun h ↦ y.2.2 (by
                    have h1 : σ.1 (σ.1.symm y.1) = σ.1 v₀ := congrArg σ.1 h
                    simpa [σ.2.1] using h1),
                   fun h ↦ y.2.1 (by
                    have h1 : σ.1 (σ.1.symm y.1) = σ.1 u₀.1 := congrArg σ.1 h
                    simpa [σ.2.2] using h1)⟩⟩
                left_inv := fun _ ↦ Subtype.ext (σ.1.symm_apply_apply _)
                right_inv := fun _ ↦ Subtype.ext (σ.1.apply_symm_apply _) }
            invFun := fun π ↦
              let π' : Perm β := Equiv.permCongr ψ.symm π
              ⟨{ toFun := fun x ↦
                  if hx1 : x = v₀ then u₀.1
                  else if hx2 : x = u₀.1 then v₀
                  else (π' ⟨x, ⟨hx1, hx2⟩⟩).1
                 invFun := fun y ↦
                  if hy1 : y = u₀.1 then v₀
                  else if hy2 : y = v₀ then u₀.1
                  else (π'.symm ⟨y, ⟨hy2, hy1⟩⟩).1
                 left_inv := fun x ↦ by
                   by_cases hx1 : x = v₀
                   · simp [hx1]
                   · by_cases hx2 : x = u₀.1
                     · simp [hx2, u₀.2]
                     · have h1 := (π' ⟨x, ⟨hx1, hx2⟩⟩).2
                       simp [hx1, hx2, h1.1, h1.2]
                 right_inv := fun y ↦ by
                   by_cases hy1 : y = u₀.1
                   · simp [hy1]
                   · by_cases hy2 : y = v₀
                     · simp [hy2, u₀.2.symm]
                     · have h1 := (π'.symm ⟨y, ⟨hy2, hy1⟩⟩).2
                       simp [hy1, hy2, h1.1, h1.2] },
               by simp, by simp [u₀.2]⟩
            left_inv := fun σ ↦ by
              ext x
              by_cases hx1 : x = v₀
              · subst hx1; simp [σ.2.1]
              · by_cases hx2 : x = u₀.1
                · subst hx2; simp [hx1, σ.2.2]
                · simp [hx1, hx2, Equiv.permCongr_apply]
            right_inv := fun π ↦ by
              ext ⟨x, hx⟩
              have hx1 : (⟨x, fun h ↦
                  hx (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h))⟩ : α) ≠ v₀ :=
                fun h ↦ hx (Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr
                  (Or.inl (congrArg Subtype.val h))))
              have hx2 : (⟨x, fun h ↦
                  hx (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h))⟩ : α) ≠ u₀.1 :=
                fun h ↦ hx (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))
              simp [hx1, hx2, Equiv.permCongr_apply, ψ] }
        have hedge : ∀ σ : {σ : Perm α // σ v₀ = u₀.1 ∧ σ u₀.1 = v₀},
            w σ.1 = (if G.Adj v u₀.1.1 then 1 else 0) *
              ∏ y : {y : V // y ∉ insert u₀.1.1 (insert v S)},
                lapMinor R G (insert u₀.1.1 (insert v S)) y (ePair σ y) := by
          intro σ
          dsimp only [w]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀)]
          have hu_mem : u₀.1 ∈ Finset.univ.erase v₀ :=
            Finset.mem_erase.mpr ⟨u₀.2, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase _ _ hu_mem, ← mul_assoc]
          congr 1
          · rw [σ.2.1, σ.2.2, lapMinor_apply, lapMinor_apply]
            simp only [v₀]
            have hne_vu : v ≠ u₀.1.1 := fun h ↦ u₀.2 (Subtype.ext h.symm)
            by_cases hadj : G.Adj v u₀.1.1
            · have hadj' : G.Adj u₀.1.1 v := G.adj_symm hadj
              simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
                hne_vu, hne_vu.symm, hadj, hadj']
            · have hadj' : ¬ G.Adj u₀.1.1 v := fun h ↦ hadj (G.adj_symm h)
              simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
                hne_vu, hne_vu.symm, hadj, hadj']
          · let eβ : {x : α // x ∈ (Finset.univ.erase v₀).erase u₀.1} ≃ β :=
              Equiv.subtypeEquivRight (fun x ↦ by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto)
            rw [← Finset.prod_coe_sort ((Finset.univ.erase v₀).erase u₀.1)]
            refine Fintype.prod_equiv (eβ.trans ψ) _ _ fun x ↦ ?_
            rw [lapMinor_apply, lapMinor_apply]
            have hxne : x.1 ≠ v₀ ∧ x.1 ≠ u₀.1 :=
              ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp x.2).2).1, (Finset.mem_erase.mp x.2).1⟩
            have heβ_val : (eβ x).1 = x.1 := rfl
            have hstep : ePair σ ((eβ.trans ψ) x) = ψ ⟨σ.1 x.1,
                ⟨fun h ↦ hxne.2 (σ.1.injective (h.trans σ.2.2.symm)),
                 fun h ↦ hxne.1 (σ.1.injective (h.trans σ.2.1.symm))⟩⟩ := by
              simp [ePair, Equiv.permCongr_apply, heβ_val]
            rw [hstep]
            simp only [Equiv.trans_apply]
            have hψ_eβ : (ψ (eβ x)).1 = x.1.1 := rfl
            rw [hψ_eβ]
            simp only [ψ]
            by_cases hxx : σ.1 x.1 = x.1
            · simp [hxx, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
            · have h1 : (σ.1 x.1).1 ≠ x.1.1 := fun h ↦ hxx (Subtype.ext h)
              simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, h1.symm]
        by_cases hadj : G.Adj v u₀.1.1
        · simp only [hadj, ↓reduceIte]
          rw [lapMinorPerm_eq_permanent, Matrix.permanent]
          have hsymm : (∑ π : Perm {x : V // x ∉ insert u₀.1.1 (insert v S)},
              ∏ y, lapMinor R G (insert u₀.1.1 (insert v S)) (π y) y) =
              ∑ π : Perm {x : V // x ∉ insert u₀.1.1 (insert v S)},
              ∏ y, lapMinor R G (insert u₀.1.1 (insert v S)) y (π y) := by
            refine Finset.sum_congr rfl fun π _ ↦ Finset.prod_congr rfl fun y _ ↦ ?_
            rw [lapMinor_apply, lapMinor_apply]
            by_cases h : π y = y
            · simp [h]
            · have hne : (π y).1 ≠ y.1 := fun h1 ↦ h (Subtype.ext h1)
              simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
                hne, hne.symm, G.adj_comm]
          rw [hsymm]
          refine Fintype.sum_equiv ePair _ _ fun σ ↦ ?_
          simpa [hadj] using hedge σ
        · simp only [hadj, ↓reduceIte]
          refine Finset.sum_eq_zero fun σ _ ↦ ?_
          simpa [hadj] using hedge σ
      simp_rw [hterm2]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij
        (s := Finset.univ.filter fun u₀ : {x : α // x ≠ v₀} ↦ G.Adj v u₀.1.1)
        (t := (G.neighborFinset v).filter fun u ↦ u ∉ S)
        (fun u₀ _ ↦ u₀.1.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro u₀ hu₀
        have hadj := (Finset.mem_filter.mp hu₀).2
        exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v _).mpr hadj, u₀.1.2⟩
      · intro u₁ _ u₂ _ h
        exact Subtype.ext (Subtype.ext h)
      · intro u hu
        have hu' := Finset.mem_filter.mp hu
        have hadj := (SimpleGraph.mem_neighborFinset G v _).mp hu'.1
        have hu_ne : u ≠ v := G.ne_of_adj hadj.symm
        exact ⟨⟨⟨u, hu'.2⟩, fun h ↦ hu_ne (congrArg Subtype.val h)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  · let A₃' := A₃.filter fun σ ↦ w σ ≠ 0
    have hA₃_eq : (∑ σ ∈ A₃, w σ) = ∑ σ ∈ A₃', w σ :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun σ hσ hnot ↦ by
        simp only [Finset.mem_filter, hσ, true_and, ne_eq, not_not] at hnot
        exact hnot).symm
    rw [hA₃_eq]
    let 𝒞 := (cycleSubgraphsThroughVertex G v).filter (fun C ↦ Disjoint C.verts S)
    have hmaps : ∀ σ ∈ A₃', cycleOfPerm G S hv σ ∈ 𝒞 := by
      intro σ hσ
      simp only [A₃', A₃, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hprod_all : ∀ x : α, lapMinor R G S x (σ x) ≠ 0 := fun x hx ↦
        hσ.2 (Finset.prod_eq_zero (Finset.mem_univ x) hx)
      simp only [𝒞, Finset.mem_filter, mem_cycleSubgraphsThroughVertex]
      refine ⟨⟨cycleOfPerm_isCycleSubgraph G S hv hprod_all hσ.1.1 hσ.1.2, ⟨0, rfl⟩⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro y ⟨k, rfl⟩
      exact ((σ ^ k) v₀).2
    rw [← Finset.sum_fiberwise_of_maps_to (g := cycleOfPerm G S hv) (t := 𝒞) hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC_mem ↦ ?_
    simp only [Finset.mem_filter, mem_cycleSubgraphsThroughVertex] at hC_mem
    obtain ⟨⟨hC, hvC⟩, hdisj⟩ := hC_mem
    let Pairs :=
      (Finset.univ.filter fun τ : Perm {x : V // x ∈ C.verts} ↦
        (∀ x : {x : V // x ∈ C.verts}, C.Adj x.1 (τ x).1) ∧ τ ⟨v, hvC⟩ ≠ ⟨v, hvC⟩ ∧
          τ (τ ⟨v, hvC⟩) ≠ ⟨v, hvC⟩) ×ˢ
      (Finset.univ : Finset (Perm {x : V // x ∉ C.verts ∪ S}))
    let eC : {x : α // x.1 ∈ C.verts} ≃ {x : V // x ∈ C.verts} :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, Set.disjoint_left.mp hdisj x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eNotC : {x : α // ¬ x.1 ∈ C.verts} ≃ {x : V // x ∉ C.verts ∪ S} :=
      { toFun := fun x ↦ ⟨x.1.1, by simp [x.2, x.1.2]⟩
        invFun := fun x ↦ ⟨⟨x.1, fun h ↦ x.2 (Or.inr h)⟩, fun h ↦ x.2 (Or.inl h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let toPerm : Pairs → Perm α := fun p ↦
      ((permSplitSubtype (fun x : α ↦ x.1 ∈ C.verts)).symm
        (Equiv.permCongr eC.symm p.1.1, Equiv.permCongr eNotC.symm p.1.2)).1
    have htoPerm_mem : ∀ p : Pairs,
        toPerm p ∈ A₃ ∧ cycleOfPerm G S hv (toPerm p) = C := by
      intro p
      have hτ := (Finset.mem_filter.mp (Finset.mem_product.mp p.2).1).2
      let σ := toPerm p
      have hσ_in : ∀ x : {x : V // x ∈ C.verts},
          σ (eC.symm x).1 = (eC.symm (p.1.1 x)).1 := fun x ↦ by
        have hxC : (eC.symm x).1.1 ∈ C.verts := x.2
        simp [σ, toPerm, permSplitSubtype, Equiv.permCongr_apply, hxC]
      have hv₀_eq : v₀ = (eC.symm ⟨v, hvC⟩).1 := rfl
      have hne1 : σ v₀ ≠ v₀ := by
        rw [hv₀_eq, hσ_in]
        exact fun h ↦ hτ.2.1 (eC.symm.injective (Subtype.ext h))
      have hne2 : σ (σ v₀) ≠ v₀ := by
        rw [hv₀_eq, hσ_in, hσ_in]
        exact fun h ↦ hτ.2.2 (eC.symm.injective (Subtype.ext h))
      have hpow : ∀ k : ℕ, (σ ^ k) v₀ = (eC.symm ((p.1.1 ^ k) ⟨v, hvC⟩)).1 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hσ_in, ← Perm.mul_apply, ← pow_succ']
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1, hne2⟩, ?_⟩
      have hverts_eq : (cycleOfPerm G S hv σ).verts = C.verts := by
        ext y
        simp only [cycleOfPerm]
        refine ⟨?_, fun hy ↦ ?_⟩
        · rintro ⟨k, rfl⟩; rw [hpow k]; exact ((p.1.1 ^ k) ⟨v, hvC⟩).2
        · obtain ⟨k, hk⟩ :=
            orbit_eq_univ_of_cycle G hC Subtype.finite p.1.1 hτ.1 ⟨v, hvC⟩ hτ.2.2 ⟨y, hy⟩
          exact ⟨k, by rw [hpow k]; exact congrArg Subtype.val hk⟩
      ext a b
      · rw [hverts_eq]
      · simp only [cycleOfPerm]
        refine ⟨?_, fun hab ↦ ?_⟩
        · rintro (⟨_, k, rfl, rfl⟩ | ⟨_, k, rfl, rfl⟩)
          · rw [hpow k, hpow (k + 1), pow_succ', Perm.mul_apply]; exact hτ.1 _
          · rw [hpow k, hpow (k + 1), pow_succ', Perm.mul_apply]; exact C.adj_symm (hτ.1 _)
        · have haC : a ∈ C.verts := C.edge_vert hab
          have hbC : b ∈ C.verts := C.edge_vert (C.adj_symm hab)
          obtain ⟨k, hk⟩ :=
            orbit_eq_univ_of_cycle G hC Subtype.finite p.1.1 hτ.1 ⟨v, hvC⟩ hτ.2.2 ⟨a, haC⟩
          have : Finite {x : V // x ∈ C.verts} := Subtype.finite
          obtain ⟨q, _, hqpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite p.1.1)
          let fwd := (p.1.1 ^ (k + 1)) ⟨v, hvC⟩
          let bwd := (p.1.1 ^ (k + q - 1)) ⟨v, hvC⟩
          have hfwd : C.coe.Adj ⟨a, haC⟩ fwd := by
            rw [← hk]; simpa [fwd, pow_succ', Perm.mul_apply] using hτ.1 ((p.1.1 ^ k) ⟨v, hvC⟩)
          have hbwd : C.coe.Adj ⟨a, haC⟩ bwd := by
            rw [← hk]
            have h1 : C.coe.Adj bwd (p.1.1 bwd) := hτ.1 bwd
            have h2 : p.1.1 bwd = (p.1.1 ^ k) ⟨v, hvC⟩ := by
              rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega), pow_add,
                Perm.mul_apply, hqpow, Perm.one_apply]
            exact (h2 ▸ h1).symm
          have hne_fb : fwd ≠ bwd := by
            intro heq
            apply hτ.2.2
            apply (p.1.1 ^ k).injective
            have h1 : (p.1.1 ^ (k + 2)) ⟨v, hvC⟩ = (p.1.1 ^ k) ⟨v, hvC⟩ := by
              have h2 : p.1.1 fwd = p.1.1 bwd := congrArg p.1.1 heq
              have h3 : p.1.1 bwd = (p.1.1 ^ k) ⟨v, hvC⟩ := by
                rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega), pow_add,
                  Perm.mul_apply, hqpow, Perm.one_apply]
              simpa [fwd, pow_succ', Perm.mul_apply, h3] using h2
            simpa [pow_add, sq, Perm.mul_apply] using h1
          have hb_or : (⟨b, hbC⟩ : {x : V // x ∈ C.verts}) = fwd ∨
              (⟨b, hbC⟩ : {x : V // x ∈ C.verts}) = bwd := by
            by_cases h1 : (⟨b, hbC⟩ : {x : V // x ∈ C.verts}) = fwd
            · exact Or.inl h1
            · exact Or.inr (step_uniq_in_cycle G hC ⟨a, haC⟩ fwd ⟨b, hbC⟩ bwd
                hfwd hab hbwd h1 hne_fb.symm)
          rcases hb_or with hfb | hbb
          · left
            refine ⟨C.adj_sub hab, k, ?_, ?_⟩
            · rw [hpow k]; exact congrArg Subtype.val hk
            · rw [hpow (k + 1)]; exact (congrArg Subtype.val hfb).symm
          · right
            refine ⟨C.adj_sub hab, k + q - 1, ?_, ?_⟩
            · rw [hpow (k + q - 1)]; exact (congrArg Subtype.val hbb).symm
            · have h1 : (p.1.1 ^ (k + q - 1 + 1)) ⟨v, hvC⟩ = ⟨a, haC⟩ := by
                rw [Nat.sub_add_cancel (by omega), pow_add, Perm.mul_apply, hqpow,
                  Perm.one_apply, hk]
              rw [hpow (k + q - 1 + 1)]; exact congrArg Subtype.val h1
    have hw_toPerm : ∀ p : Pairs,
        w (toPerm p) = (∏ x : {x : V // x ∈ C.verts}, (-1 : R)) *
          ∏ y : {y : V // y ∉ C.verts ∪ S}, lapMinor R G (C.verts ∪ S) y (p.1.2 y) := by
      intro p
      dsimp only [w]
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun x : α ↦ x.1 ∈ C.verts)]
      congr 1
      · refine Fintype.prod_equiv eC _ _ fun x ↦ ?_
        have hstep : toPerm p x.1 = (eC.symm (p.1.1 (eC x))).1 := by
          simp [toPerm, permSplitSubtype, Equiv.permCongr_apply, x.2]
        rw [hstep, lapMinor_apply]
        have hadjC : C.Adj (eC x).1 (p.1.1 (eC x)).1 :=
          (Finset.mem_filter.mp (Finset.mem_product.mp p.2).1).2.1 (eC x)
        have hadjG : G.Adj x.1.1 (p.1.1 (eC x)).1 := C.adj_sub hadjC
        have hne : x.1.1 ≠ (p.1.1 (eC x)).1 := fun h ↦ G.loopless.irrefl _ (h ▸ hadjG)
        simp only [eC, Equiv.coe_fn_mk] at hne hadjG ⊢
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hne, hadjG]
      · refine Fintype.prod_equiv eNotC _ _ fun x ↦ ?_
        have hstep : toPerm p x.1 = (eNotC.symm (p.1.2 (eNotC x))).1 := by
          simp [toPerm, permSplitSubtype, Equiv.permCongr_apply, x.2]
        rw [hstep, lapMinor_apply, lapMinor_apply]
        simp only [eNotC, Equiv.coe_fn_mk]
        by_cases hxx : (p.1.2 ⟨x.1.1, by simp [x.2, x.1.2]⟩).1 = x.1.1 <;>
          simp [hxx, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    have hbij_fib : ∀ σ ∈ A₃'.filter (fun σ ↦ cycleOfPerm G S hv σ = C),
        ∃ p : Pairs, toPerm p = σ := by
      intro σ hσ
      simp only [A₃', A₃, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨⟨⟨hne1, hne2⟩, hw0⟩, rfl⟩ := hσ
      have hpres : ∀ x : α, x.1 ∈ (cycleOfPerm G S hv σ).verts →
          (σ x).1 ∈ (cycleOfPerm G S hv σ).verts := by
        rintro x ⟨k, hk⟩
        have hxk : (σ ^ k) v₀ = x := Subtype.ext hk
        refine ⟨k + 1, ?_⟩
        rw [pow_succ', Perm.mul_apply, hxk]
      let split := permSplitSubtype (fun x : α ↦ x.1 ∈ (cycleOfPerm G S hv σ).verts) ⟨σ, hpres⟩
      let τ : Perm {x : V // x ∈ (cycleOfPerm G S hv σ).verts} := Equiv.permCongr eC split.1
      let ρ : Perm {x : V // x ∉ (cycleOfPerm G S hv σ).verts ∪ S} := Equiv.permCongr eNotC split.2
      have hτ_mem :
          τ ∈ Finset.univ.filter fun τ : Perm {x : V // x ∈ (cycleOfPerm G S hv σ).verts} ↦
          (∀ x : {x : V // x ∈ (cycleOfPerm G S hv σ).verts},
            (cycleOfPerm G S hv σ).Adj x.1 (τ x).1) ∧
            τ ⟨v, hvC⟩ ≠ ⟨v, hvC⟩ ∧ τ (τ ⟨v, hvC⟩) ≠ ⟨v, hvC⟩ := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun x ↦ ?_, ?_, ?_⟩
        · obtain ⟨k, hk⟩ := x.2
          have hxk : (σ ^ k) v₀ = (eC.symm x).1 := Subtype.ext hk
          have hτx : (τ x).1 = (σ (eC.symm x).1).1 := by
            simp [τ, split, permSplitSubtype, Equiv.permCongr_apply, eC]
          have hadj_step : G.Adj ((σ ^ k) v₀).1 ((σ ^ (k + 1)) v₀).1 := by
            by_contra hnot
            apply hw0
            refine Finset.prod_eq_zero (Finset.mem_univ ((σ ^ k) v₀)) ?_
            rw [lapMinor_apply]
            have hne : ((σ ^ k) v₀).1 ≠ (σ ((σ ^ k) v₀)).1 := by
              intro heq
              apply hne1
              have h1 : (σ ^ k) (σ v₀) = (σ ^ k) v₀ := by
                rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply]
                exact Subtype.ext heq.symm
              exact (σ ^ k).injective h1
            rw [pow_succ', Perm.mul_apply] at hnot
            simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hne, hnot]
          have hadj_step' : G.Adj x.1 ((σ ^ (k + 1)) v₀).1 :=
            (show G.Adj x.1 ((σ ^ (k + 1)) v₀).1 ↔ G.Adj ((σ ^ k) v₀).1 ((σ ^ (k + 1)) v₀).1 by
              rw [hk]).mpr hadj_step
          rw [hτx, ← hxk, ← Perm.mul_apply, ← pow_succ']
          exact Or.inl ⟨hadj_step', k, hk, rfl⟩
        · intro h; apply hne1
          have h1 : (τ ⟨v, hvC⟩).1 = v := congrArg Subtype.val h
          simp only [τ, split, permSplitSubtype, Equiv.permCongr_apply, eC] at h1
          exact Subtype.ext h1
        · intro h; apply hne2
          have h1 : (τ (τ ⟨v, hvC⟩)).1 = v := congrArg Subtype.val h
          simp only [τ, split, permSplitSubtype, Equiv.permCongr_apply, eC] at h1
          exact Subtype.ext h1
      refine ⟨⟨(τ, ρ), Finset.mem_product.mpr ⟨hτ_mem, Finset.mem_univ ρ⟩⟩, ?_⟩
      ext x
      by_cases hx : x.1 ∈ (cycleOfPerm G S hv σ).verts
      · simp [toPerm, τ, split, permSplitSubtype, Equiv.permCongr_apply, hx]
      · simp [toPerm, ρ, split, permSplitSubtype, Equiv.permCongr_apply, hx]
    have hinj_fib : ∀ p₁ p₂ : Pairs, toPerm p₁ = toPerm p₂ → p₁ = p₂ := by
      intro p₁ p₂ h
      have hsplit : (Equiv.permCongr eC.symm p₁.1.1, Equiv.permCongr eNotC.symm p₁.1.2) =
          (Equiv.permCongr eC.symm p₂.1.1, Equiv.permCongr eNotC.symm p₂.1.2) := by
        apply (permSplitSubtype (fun x : α ↦ x.1 ∈ C.verts)).symm.injective
        exact Subtype.ext h
      exact Subtype.ext (Prod.ext
        ((Equiv.permCongr eC.symm).injective (Prod.mk.inj hsplit).1)
        ((Equiv.permCongr eNotC.symm).injective (Prod.mk.inj hsplit).2))
    have hfib_sum : (∑ σ ∈ A₃'.filter (fun σ ↦ cycleOfPerm G S hv σ = C), w σ) =
        ∑ p : Pairs, w (toPerm p) := by
      have hsub : (Finset.univ.filter fun p : Pairs ↦ w (toPerm p) ≠ 0) =
          Finset.univ.filter fun p : Pairs ↦
            toPerm p ∈ A₃'.filter (fun σ ↦ cycleOfPerm G S hv σ = C) := by
        ext p
        simp only [A₃', Finset.mem_filter, Finset.mem_univ, true_and,
          (htoPerm_mem p).1, (htoPerm_mem p).2, and_true]
      have hzero : (∑ p : Pairs, w (toPerm p)) =
          ∑ p ∈ Finset.univ.filter (fun p : Pairs ↦ w (toPerm p) ≠ 0), w (toPerm p) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hw : w (toPerm p) = 0 <;> simp [hw]
      rw [hzero, hsub]
      refine (Finset.sum_bij (fun p _ ↦ toPerm p) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro p hp; exact (Finset.mem_filter.mp hp).2
      · intro p₁ _ p₂ _ h; exact hinj_fib p₁ p₂ h
      · intro σ hσ
        obtain ⟨p, hp⟩ := hbij_fib σ hσ
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩, hp⟩
        rwa [hp]
    rw [hfib_sum]
    simp_rw [hw_toPerm]
    have hcoe_eq : (∑ p : Pairs, (∏ x : {x : V // x ∈ C.verts}, (-1 : R)) *
        ∏ y : {y : V // y ∉ C.verts ∪ S}, lapMinor R G (C.verts ∪ S) y (p.1.2 y)) =
        ∑ p ∈ Pairs, (∏ x : {x : V // x ∈ C.verts}, (-1 : R)) *
          ∏ y : {y : V // y ∉ C.verts ∪ S}, lapMinor R G (C.verts ∪ S) y (p.2 y) :=
      Finset.sum_coe_sort Pairs (fun q ↦ (∏ x : {x : V // x ∈ C.verts}, (-1 : R)) *
        ∏ y : {y : V // y ∉ C.verts ∪ S}, lapMinor R G (C.verts ∪ S) y (q.2 y))
    rw [hcoe_eq, Finset.sum_product]
    obtain ⟨hcard2, hprod_neg1⟩ := card_cycle_orientations (R := R) G hC hvC
    have hinner : ∀ τ ∈ Finset.univ.filter (fun τ : Perm {x : V // x ∈ C.verts} ↦
        (∀ x : {x : V // x ∈ C.verts}, C.Adj x.1 (τ x).1) ∧ τ ⟨v, hvC⟩ ≠ ⟨v, hvC⟩ ∧
          τ (τ ⟨v, hvC⟩) ≠ ⟨v, hvC⟩),
        (∑ ρ ∈ (Finset.univ : Finset (Perm {x : V // x ∉ C.verts ∪ S})),
          (∏ x : {x : V // x ∈ C.verts}, (-1 : R)) *
            ∏ y : {y : V // y ∉ C.verts ∪ S}, lapMinor R G (C.verts ∪ S) y (ρ y)) =
        (-1 : R) ^ C.verts.ncard * lapMinorPerm R G (C.verts ∪ S) := by
      intro τ hτ
      have hτ_spec := (Finset.mem_filter.mp hτ).2
      rw [hprod_neg1 τ hτ_spec.1 hτ_spec.2.1 hτ_spec.2.2, ← Finset.mul_sum]
      congr 1
      rw [lapMinorPerm_eq_permanent, Matrix.permanent]
      refine Finset.sum_congr rfl fun ρ _ ↦ Finset.prod_congr rfl fun y _ ↦ ?_
      rw [lapMinor_apply, lapMinor_apply]
      by_cases h : ρ y = y
      · simp [h]
      · have hne : (ρ y).1 ≠ y.1 := fun h1 ↦ h (Subtype.ext h1)
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
          hne, hne.symm, G.adj_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hcard2, nsmul_eq_mul, Nat.cast_ofNat]

/-- Vertex expansion of `per L(G)` at any vertex `v` (Lemma 2.2). -/
theorem permanent_lapMatrix_eq_degree_mul_add_sum [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (G.lapMatrix R).permanent =
      (G.degree v : R) * lapMinorPerm R G {v} +
      ∑ u ∈ G.neighborFinset v, lapMinorPerm R G {u, v} +
      2 * ∑ C ∈ cycleSubgraphsThroughVertex G v,
        (-1 : R) ^ C.verts.ncard * lapMinorPerm R G C.verts := by
  classical
  rw [← lapMinorPerm_empty, lapMinorPerm_eq_degree_mul_add_sum G ∅ (Set.notMem_empty v)]
  have hins0 : insert v (∅ : Set V) = {v} := by ext x; simp
  simp only [hins0, Set.union_empty]
  congr 1
  · congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u; simp
  · congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext C; simp

/-- On an acyclic graph, the cycle-subgraph term in Lemma 2.4 vanishes identically. -/
theorem IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (S : Set V) [DecidablePred (· ∉ S)] {v : V} (hv : v ∉ S) :
    lapMinorPerm R G S =
      (G.degree v : R) * lapMinorPerm R G (insert v S) +
      ∑ u ∈ (G.neighborFinset v).filter (fun u ↦ u ∉ S),
        lapMinorPerm R G (insert u (insert v S)) := by
  classical
  rw [Papers.arxiv_2402_15669.lapMinorPerm_eq_degree_mul_add_sum G S hv]
  have hemp : (cycleSubgraphsThroughVertex G v).filter (fun C ↦ Disjoint C.verts S) = ∅ := by
    rw [IsAcyclic.cycleSubgraphsThroughVertex_eq_empty hG, Finset.filter_empty]
  rw [hemp, Finset.sum_empty, mul_zero, add_zero]

/-- On an acyclic graph, `per L(G)` expands without cycle terms. -/
theorem IsAcyclic.permanent_lapMatrix_eq_degree_mul_add_sum [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (v : V) :
    (G.lapMatrix R).permanent =
      (G.degree v : R) * lapMinorPerm R G {v} +
      ∑ u ∈ G.neighborFinset v, lapMinorPerm R G {u, v} := by
  rw [Papers.arxiv_2402_15669.permanent_lapMatrix_eq_degree_mul_add_sum G v,
    IsAcyclic.cycleSubgraphsThroughVertex_eq_empty hG, Finset.sum_empty, mul_zero, add_zero]

end CycleExpansion

end Papers.arxiv_2402_15669
