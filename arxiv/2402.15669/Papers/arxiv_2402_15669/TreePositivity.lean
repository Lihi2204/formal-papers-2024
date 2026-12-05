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

public import Papers.arxiv_2402_15669.PermanentExpansions

import Mathlib.Tactic.Linarith

/-!
# Strict Positivity of Tree Laplacian Principal Minors

Proves that every nonempty principal minor `lapMinorPerm` of a tree `T` is at least `1` over `ℤ`
and strictly positive over `ℝ`, and hence `(T.lapMatrix ℝ).permanent > 0` for every nontrivial
tree `T`.

## Main declarations

* `IsTree.one_le_lapMinorPerm_of_nonempty`: `1 ≤ lapMinorPerm ℤ T S` when `T` is a tree and
  `S.Nonempty`.
* `IsTree.one_le_permanent_lapMatrix`: `1 ≤ (T.lapMatrix ℤ).permanent` for any nontrivial tree `T`.
* `IsTree.lapMinorPerm_pos_of_nonempty`: `0 < lapMinorPerm ℝ T S` when `T` is a tree and
  `S.Nonempty`.
* `IsTree.permanent_lapMatrix_pos`: `0 < (T.lapMatrix ℝ).permanent` for any nontrivial tree `T`.
-/

@[expose] public section

namespace Papers.arxiv_2402_15669

section TreePositivity

variable {V : Type*} [Fintype V]

/-- On a tree `T`, `lapMinorPerm ℤ T S` is nonnegative for every `S` and `≥ 1` whenever
`S.Nonempty`. -/
theorem IsTree.one_le_lapMinorPerm_of_nonempty {T : SimpleGraph V}
    (hT : T.IsTree) {S : Set V} (hS : S.Nonempty) :
    1 ≤ lapMinorPerm ℤ T S := by
  classical
  have hnonneg : ∀ k : ℕ, ∀ S : Set V,
      (Finset.univ.filter fun x : V ↦ x ∉ S).card = k → 0 ≤ lapMinorPerm ℤ T S := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hk
      by_cases hfull : ∀ x : V, x ∈ S
      · rw [Set.eq_univ_of_forall hfull, lapMinorPerm_univ]; norm_num
      · push Not at hfull
        obtain ⟨v, hv⟩ := hfull
        have hlt1 : (Finset.univ.filter fun x : V ↦ x ∉ insert v S).card < k := by
          rw [← hk]
          refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff, not_or]
              at hx ⊢
            exact hx.2
          · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩); simp at this
        rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum hT.isAcyclic (R := ℤ) S hv]
        refine add_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (ih _ hlt1 (insert v S) (by convert rfl))) ?_
        refine Finset.sum_nonneg fun u _ ↦ ?_
        have hlt2 : (Finset.univ.filter fun x : V ↦ x ∉ insert u (insert v S)).card < k := by
          rw [← hk]
          refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff, not_or]
              at hx ⊢
            exact hx.2.2
          · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩); simp at this
        exact ih _ hlt2 (insert u (insert v S)) (by convert rfl)
  suffices h : ∀ k : ℕ, ∀ S : Set V, S.Nonempty →
      (Finset.univ.filter fun x : V ↦ x ∉ S).card = k → 1 ≤ lapMinorPerm ℤ T S from h _ S hS rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hS hk
    by_cases hfull : ∀ x : V, x ∈ S
    · rw [Set.eq_univ_of_forall hfull, lapMinorPerm_univ]
    · push Not at hfull
      obtain ⟨v₀, hv₀⟩ := hfull
      obtain ⟨s₀, hs₀⟩ := hS
      obtain ⟨w⟩ := hT.connected v₀ s₀
      have hex_adj : ∃ v : V, v ∉ S ∧ ∃ u ∈ S, T.Adj v u := by
        induction w with
        | nil => exact absurd hs₀ hv₀
        | @cons a b c hab q ihw =>
          by_cases hb : b ∈ S
          · exact ⟨a, hv₀, b, hb, hab⟩
          · exact ihw hb hs₀
      obtain ⟨v, hv, u, huS, hvu⟩ := hex_adj
      have hdeg : (1 : ℤ) ≤ T.degree v := by
        have hpos : 0 < T.degree v := (SimpleGraph.degree_pos_iff_exists_adj T v).mpr ⟨u, hvu⟩
        exact_mod_cast Nat.succ_le_of_lt hpos
      have hcard_lt : (Finset.univ.filter fun x : V ↦ x ∉ insert v S).card < k := by
        rw [← hk]
        refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff, not_or]
            at hx ⊢
          exact hx.2
        · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩); simp at this
      have hind := ih _ hcard_lt (insert v S) ⟨v, Set.mem_insert v S⟩ (by convert rfl)
      rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum hT.isAcyclic (R := ℤ) S hv]
      have hsum_nn : 0 ≤ ∑ u ∈ (T.neighborFinset v).filter (fun u ↦ u ∉ S),
          lapMinorPerm ℤ T (insert u (insert v S)) :=
        Finset.sum_nonneg fun u _ ↦ hnonneg _ _ (by convert rfl)
      nlinarith

/-- On a nontrivial tree `T`, `(T.lapMatrix ℤ).permanent ≥ 1`. -/
theorem IsTree.one_le_permanent_lapMatrix [DecidableEq V] [Nontrivial V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) : 1 ≤ (T.lapMatrix ℤ).permanent := by
  classical
  obtain ⟨v⟩ := ‹Nontrivial V›.to_nonempty
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hT.connected v w
  have hdeg : (1 : ℤ) ≤ T.degree v := by
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ u _ hadj _ =>
      have hpos : 0 < T.degree v := (SimpleGraph.degree_pos_iff_exists_adj T v).mpr ⟨u, hadj⟩
      exact_mod_cast Nat.succ_le_of_lt hpos
  rw [IsAcyclic.permanent_lapMatrix_eq_degree_mul_add_sum hT.isAcyclic (R := ℤ) v]
  have h1 := IsTree.one_le_lapMinorPerm_of_nonempty hT (S := {v}) ⟨v, Set.mem_singleton v⟩
  have hsum_nn : 0 ≤ ∑ u ∈ T.neighborFinset v, lapMinorPerm ℤ T {u, v} := by
    refine Finset.sum_nonneg fun u _ ↦ ?_
    have h2 := IsTree.one_le_lapMinorPerm_of_nonempty hT (S := {u, v}) ⟨u, Set.mem_insert u _⟩
    omega
  nlinarith

/-- Over `ℝ`, every nonempty principal minor `lapMinorPerm ℝ T S` of a tree is strictly positive. -/
theorem IsTree.lapMinorPerm_pos_of_nonempty {T : SimpleGraph V}
    (hT : T.IsTree) {S : Set V} (hS : S.Nonempty) :
    0 < lapMinorPerm ℝ T S := by
  classical
  have h1 := IsTree.one_le_lapMinorPerm_of_nonempty hT hS
  have hcast : ((lapMinorPerm ℤ T S : ℤ) : ℝ) = lapMinorPerm ℝ T S := by
    rw [lapMinorPerm_eq_permanent, lapMinorPerm_eq_permanent, Matrix.permanent, Matrix.permanent]
    push_cast
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
    rw [lapMinor_apply, lapMinor_apply]
    by_cases h : σ x = x
    · simp [h, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    · have hne : (σ x).1 ≠ x.1 := fun h1 ↦ h (Subtype.ext h1)
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hne]
  rw [← hcast]
  exact Int.cast_pos.mpr (by omega)

/-- Over `ℝ`, `(T.lapMatrix ℝ).permanent > 0` for any nontrivial tree `T`. -/
theorem IsTree.permanent_lapMatrix_pos [DecidableEq V] [Nontrivial V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) : 0 < (T.lapMatrix ℝ).permanent := by
  classical
  have h1 := IsTree.one_le_permanent_lapMatrix hT
  have hcast : (((T.lapMatrix ℤ).permanent : ℤ) : ℝ) = (T.lapMatrix ℝ).permanent := by
    rw [Matrix.permanent, Matrix.permanent]
    push_cast
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
    by_cases h : σ x = x <;>
      simp [h, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
  rw [← hcast]
  exact Int.cast_pos.mpr (by omega)

end TreePositivity

end Papers.arxiv_2402_15669
