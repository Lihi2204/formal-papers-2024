module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Yang, Trevor Hastie, "A Fast
   Coordinate Descent Method for High-Dimensional Non-Negative Least Squares using a Unified
   Sparse Regression Framework", arXiv:2410.03014 (v2), https://arxiv.org/abs/2410.03014.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03014.Defs

import Papers.arxiv_2410_03014.MainTheorems
import Papers.arxiv_2410_03014.SparseModels
import Papers.arxiv_2410_03014.LassoModels
import Papers.arxiv_2410_03014.Algorithm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Joint-Satisfiability and Sparsity Witnesses (arXiv:2410.03014v2)

Concrete, non-degenerate high-dimensional (`p > n`) domain witnesses demonstrating joint
satisfiability of the hypotheses and conclusions of the main theorems of James Yang and Trevor
Hastie, *A Fast Coordinate Descent Method for High-Dimensional Non-Negative Least Squares using a
Unified Sparse Regression Framework* (`arXiv:2410.03014v2`):

- `witness_caratheodory_hull_and_local_uniqueness`: joint satisfiability of `caratheodory_hull`,
  `localUniqueness_rank_cond_iff`, and `exists_locally_unique_caratheodory_hull` on the probability
  simplex in `Fin 3 → ℝ` (with nonempty maximal affine set `S`, `polyhedronDim = 2`, and a rank-1
  design `Q : Matrix (Fin 1) (Fin 3) ℝ`), producing a sparse representation binding `1` active face
  constraint on which it is locally unique.
- `witness_high_dim_sparse_regression`: joint satisfiability of `nnls_sparse`, `bvls_sparse`,
  `isls_sparse`, `sls_sparse`, `lasso_sparse`, and `lasso_box_sparse` for a high-dimensional
  rank-2 design matrix `X : Matrix (Fin 2) (Fin 3) ℝ` with `p = 3 > 2 = n`.
- `witness_bvls_coord_descent_step`: concrete vertex initialization, KKT violation detection,
  strict coordinate-descent objective decrease (`leastSquaresLoss_bvlsCoordUpdate_lt`), and
  subsequent global BVLS optimality (`isBVLSSol_iff_violations_eq_zero`).
- `witness_extBvls_mixed_box_coord_descent`: mixed half-infinite / unconstrained extended-real
  BVLS witness (`[1, ⊤)`, `(⊥, 1]`, `(⊥, ⊤)` in `ℝ̄^3`) exercising `extBvlsInit`,
  `extBvlsViolation`, `extBvlsCoordUpdate`, `leastSquaresLoss_extBvlsCoordUpdate_lt`,
  `isExtBVLSSol_iff_violations_eq_zero`, and `extBvls_sparse`.

## Main declarations

- `Papers.arxiv_2410_03014.witness_caratheodory_hull_and_local_uniqueness`
- `Papers.arxiv_2410_03014.witness_high_dim_sparse_regression`
- `Papers.arxiv_2410_03014.witness_bvls_coord_descent_step`
- `Papers.arxiv_2410_03014.witness_extBvls_mixed_box_coord_descent`

## Source correspondence

- `theoretical.tex`, Theorem 3.5 and Theorem 3.8:
  `witness_caratheodory_hull_and_local_uniqueness`.
- `theoretical.tex`, Section 3.3: `witness_high_dim_sparse_regression`.
- `algorithm.tex`, Algorithm 1: `witness_bvls_coord_descent_step`,
  `witness_extBvls_mixed_box_coord_descent`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2410_03014

/-- Non-degenerate high-dimensional (`p = 3 > 1 = n`) witness on the probability simplex in
`Fin 3 → ℝ` with nonempty maximal affine set `S`, `polyhedronDim A b = 2`, and `(Q * V).rank = 1`,
jointly satisfying all hypotheses of `caratheodory_hull`, `localUniqueness_rank_cond_iff`, and
`exists_locally_unique_caratheodory_hull` and yielding a locally unique 1-face representation. -/
theorem witness_caratheodory_hull_and_local_uniqueness :
    (let Q : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ (j.1 : ℝ) + 1
    let A : Matrix (Fin 5) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i.1 = 0 then 1
        else if i.1 = 1 then -1
        else if i.1 - 2 = j.1 then -1
        else 0
    let b : Fin 5 → ℝ := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
    let V : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.1 = j.1 then 1 else if i.1 = 2 then -1 else 0
    let x : Fin 1 → ℝ := fun _ ↦ 2
    (polyhedronSet A b).Nonempty ∧
      (maxAffineSet A b).Nonempty ∧
      polyhedronDim A b = 2 ∧
      Fintype.card (Fin 3) ≤ (Q * V).rank + A.rank ∧
      x ∈ polyhedronHull Q A b ∧
      ∃ (w : Fin 3 → ℝ) (T : Finset {i // i ∉ maxAffineSet A b}),
        IsPolyhedronCombination Q A b x w ∧
        (∀ i ∈ T, BindsConstraint A b w i.1) ∧
        T.card = 1 ∧
        ∀ w' : Fin 3 → ℝ, IsPolyhedronCombination Q A b x w' →
          (∀ i ∈ T, BindsConstraint A b w' i.1) → w' = w) := by
  intro Q A b V x
  have hrow0 : ∀ w : Fin 3 → ℝ, (A *ᵥ w) ⟨0, by omega⟩ = w 0 + w 1 + w 2 := fun w ↦ by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrow1 : ∀ w : Fin 3 → ℝ, (A *ᵥ w) ⟨1, by omega⟩ = -(w 0 + w 1 + w 2) := fun w ↦ by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrow2 : ∀ w : Fin 3 → ℝ, (A *ᵥ w) ⟨2, by omega⟩ = -w 0 := fun w ↦ by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrow3 : ∀ w : Fin 3 → ℝ, (A *ᵥ w) ⟨3, by omega⟩ = -w 1 := fun w ↦ by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrow4 : ∀ w : Fin 3 → ℝ, (A *ᵥ w) ⟨4, by omega⟩ = -w 2 := fun w ↦ by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hmem_iff : ∀ w : Fin 3 → ℝ,
      w ∈ polyhedronSet A b ↔ 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2 ∧ w 0 + w 1 + w 2 = 1 := by
    intro w
    rw [mem_polyhedronSet_iff, Pi.le_def]
    constructor
    · intro h
      have r0 : w 0 + w 1 + w 2 ≤ 1 := by
        have := h ⟨0, by omega⟩; rw [hrow0] at this; simpa [b] using this
      have r1 : 1 ≤ w 0 + w 1 + w 2 := by
        have := h ⟨1, by omega⟩; rw [hrow1] at this; simp [b] at this; linarith
      have r2 : 0 ≤ w 0 := by
        have := h ⟨2, by omega⟩; rw [hrow2] at this; simpa [b] using this
      have r3 : 0 ≤ w 1 := by
        have := h ⟨3, by omega⟩; rw [hrow3] at this; simpa [b] using this
      have r4 : 0 ≤ w 2 := by
        have := h ⟨4, by omega⟩; rw [hrow4] at this; simpa [b] using this
      exact ⟨r2, r3, r4, by linarith⟩
    · rintro ⟨hw0, hw1, hw2, hsum⟩ i
      fin_cases i
      · rw [hrow0]; simp [b, hsum]
      · rw [hrow1]; simp [b, hsum]
      · rw [hrow2]; simp [b, hw0]
      · rw [hrow3]; simp [b, hw1]
      · rw [hrow4]; simp [b, hw2]
  let w₀ : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hw₀_mem : w₀ ∈ polyhedronSet A b := (hmem_iff w₀).mpr ⟨by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  have hne : (polyhedronSet A b).Nonempty := ⟨w₀, hw₀_mem⟩
  have hS_iff : ∀ i : Fin 5, i ∈ maxAffineSet A b ↔ i.1 = 0 ∨ i.1 = 1 := by
    intro i
    rw [mem_maxAffineSet_iff]
    fin_cases i
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ w hw ↦ by
        rw [hrow0]; simp [b, ((hmem_iff w).mp hw).2.2.2]⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ w hw ↦ by
        rw [hrow1]; simp [b, ((hmem_iff w).mp hw).2.2.2]⟩
    · refine ⟨fun h ↦ False.elim ?_, fun h ↦ by cases h <;> contradiction⟩
      have he0 : (fun j : Fin 3 ↦ if j.1 = 0 then (1 : ℝ) else 0) ∈ polyhedronSet A b :=
        (hmem_iff _).mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      have hb := h _ he0
      rw [hrow2] at hb
      simp [b] at hb
    · refine ⟨fun h ↦ False.elim ?_, fun h ↦ by cases h <;> contradiction⟩
      have he1 : (fun j : Fin 3 ↦ if j.1 = 1 then (1 : ℝ) else 0) ∈ polyhedronSet A b :=
        (hmem_iff _).mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      have hb := h _ he1
      rw [hrow3] at hb
      simp [b] at hb
    · refine ⟨fun h ↦ False.elim ?_, fun h ↦ by cases h <;> contradiction⟩
      have he2 : (fun j : Fin 3 ↦ if j.1 = 2 then (1 : ℝ) else 0) ∈ polyhedronSet A b :=
        (hmem_iff _).mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      have hb := h _ he2
      rw [hrow4] at hb
      simp [b] at hb
  have hS_ne : (maxAffineSet A b).Nonempty := ⟨⟨0, by omega⟩, (hS_iff _).mpr (Or.inl rfl)⟩
  let A_S := A.submatrix (Subtype.val : maxAffineSet A b → Fin 5) id
  have hAS_rank : A_S.rank = 1 := by
    let g : maxAffineSet A b → ℝ := fun i ↦ if i.1.1 = 0 then 1 else -1
    have hmul : ∀ v : Fin 3 → ℝ, A_S *ᵥ v = (v 0 + v 1 + v 2) • g := by
      intro v
      ext ⟨i, hi⟩
      change (A *ᵥ v) i = (v 0 + v 1 + v 2) * g ⟨i, hi⟩
      fin_cases i
      · rw [hrow0]
        simp [g]
      · rw [hrow1]
        simp [g]
      · exact False.elim (by have h := (hS_iff ⟨2, by omega⟩).mp hi; simp at h)
      · exact False.elim (by have h := (hS_iff ⟨3, by omega⟩).mp hi; simp at h)
      · exact False.elim (by have h := (hS_iff ⟨4, by omega⟩).mp hi; simp at h)
    have hrange : LinearMap.range A_S.mulVecLin = Submodule.span ℝ ({g} : Set _) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩
        rw [Matrix.mulVecLin_apply, hmul v]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton g))
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨fun j ↦ if j.1 = 0 then 1 else 0, ?_⟩
        rw [Matrix.mulVecLin_apply, hmul]
        simp
    have hg_ne : g ≠ 0 := by
      intro h0
      have hv := congrFun h0 ⟨⟨0, by omega⟩, (hS_iff _).mpr (Or.inl rfl)⟩
      simp [g] at hv
    rw [Matrix.rank, hrange, finrank_span_singleton hg_ne]
  have hdim : polyhedronDim A b = 2 := by
    rw [polyhedronDim_eq]
    change Fintype.card (Fin 3) - A_S.rank = 2
    rw [hAS_rank, Fintype.card_fin]
  have hV_mul : ∀ u : Fin 2 → ℝ,
      (V *ᵥ u) 0 = u 0 ∧ (V *ᵥ u) 1 = u 1 ∧ (V *ᵥ u) 2 = -(u 0 + u 1) := by
    intro u
    refine ⟨?_, ?_, ?_⟩ <;> simp [V, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hV_ker : LinearMap.ker V.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
    obtain ⟨h0, h1, _⟩ := hV_mul u
    ext j
    fin_cases j
    · dsimp only
      change u 0 = 0
      rw [← h0, hu, Pi.zero_apply]
    · dsimp only
      change u 1 = 0
      rw [← h1, hu, Pi.zero_apply]
  let eDim : Fin (polyhedronDim A b) ≃ Fin 2 := finCongr hdim
  let V' : Matrix (Fin 3) (Fin (polyhedronDim A b)) ℝ := V.submatrix id eDim
  have hV'_mulVec : ∀ u : Fin (polyhedronDim A b) → ℝ,
      V' *ᵥ u = V *ᵥ (fun j : Fin 2 ↦ u (eDim.symm j)) := by
    intro u
    ext i
    simp only [V', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    exact Fintype.sum_equiv eDim _ _ fun j ↦ by simp
  have hV'_ker : LinearMap.ker V'.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hV'_mulVec] at hu
    have hu0 : (fun j : Fin 2 ↦ u (eDim.symm j)) = 0 := by
      have hmem : (fun j : Fin 2 ↦ u (eDim.symm j)) ∈ LinearMap.ker V.mulVecLin := hu
      rwa [hV_ker, Submodule.mem_bot] at hmem
    ext j
    have hj := congrFun hu0 (eDim j)
    simpa using hj
  have hVA : A_S * V = 0 := by
    ext ⟨i, hi⟩ j
    have hcol : (A_S * V) ⟨i, hi⟩ j = (A_S *ᵥ (V *ᵥ Pi.single j 1)) ⟨i, hi⟩ := by
      rw [Matrix.mulVec_single, Matrix.mul_apply]
      simp [Matrix.mulVec, dotProduct]
    rw [hcol]
    obtain ⟨h0, h1, h2⟩ := hV_mul (Pi.single j 1)
    change (A *ᵥ (V *ᵥ Pi.single j 1)) i = 0
    fin_cases i
    · rw [hrow0, h0, h1, h2]; ring
    · rw [hrow1, h0, h1, h2]; ring
    · exact False.elim (by have h := (hS_iff ⟨2, by omega⟩).mp hi; simp at h)
    · exact False.elim (by have h := (hS_iff ⟨3, by omega⟩).mp hi; simp at h)
    · exact False.elim (by have h := (hS_iff ⟨4, by omega⟩).mp hi; simp at h)
  have hV'A : A_S * V' = 0 := by
    ext i j
    have h : (A_S * V') i j = (A_S * V) i (eDim j) := by
      simp [V', Matrix.mul_apply]
    rw [h, hVA]
    rfl
  have hQV_mul : ∀ u : Fin 2 → ℝ, ((Q * V) *ᵥ u) 0 = -2 * u 0 - u 1 := by
    intro u
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨h0, h1, h2⟩ := hV_mul u
    have hQ : (Q *ᵥ (V *ᵥ u)) 0 =
        ((0 : Fin 3).1 + 1) * (V *ᵥ u) 0 + ((1 : Fin 3).1 + 1) * (V *ᵥ u) 1 +
          ((2 : Fin 3).1 + 1) * (V *ᵥ u) 2 := by
      simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hQ, h0, h1, h2]
    norm_num
    ring
  have hQV_rank : (Q * V).rank = 1 := by
    have hle : (Q * V).rank ≤ 1 := by
      rw [Matrix.rank]
      simpa using Submodule.finrank_le (LinearMap.range (Q * V).mulVecLin)
    have hne0 : (Q * V).rank ≠ 0 := by
      intro h0
      rw [Matrix.rank, Submodule.finrank_eq_zero, Submodule.eq_bot_iff] at h0
      have hv := congrFun (h0 _ ⟨fun j ↦ if j.1 = 0 then 1 else 0, rfl⟩) 0
      rw [Matrix.mulVecLin_apply, hQV_mul] at hv
      norm_num at hv
    omega
  have hQV'_rank : (Q * V').rank = 1 := by
    have hrange : LinearMap.range (Q * V').mulVecLin = LinearMap.range (Q * V).mulVecLin := by
      ext z
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hV'_mulVec]
      refine ⟨fun ⟨u, hu⟩ ↦ ⟨fun j ↦ u (eDim.symm j), hu⟩,
        fun ⟨u, hu⟩ ↦ ⟨fun j ↦ u (eDim j), ?_⟩⟩
      convert hu using 3
      ext j
      simp
    rw [Matrix.rank, hrange, ← Matrix.rank, hQV_rank]
  have hA_rank : A.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [← Matrix.rank, Module.finrank_pi ℝ, Fintype.card_fin] at hrn
    have hkerA : LinearMap.ker A.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
      ext j
      fin_cases j
      · have h2 := congrFun hw ⟨2, by omega⟩
        rw [hrow2] at h2
        simp only [Fin.isValue, Pi.zero_apply, neg_eq_zero] at h2
        exact h2
      · have h3 := congrFun hw ⟨3, by omega⟩
        rw [hrow3] at h3
        simp only [Fin.isValue, Pi.zero_apply, neg_eq_zero] at h3
        exact h3
      · have h4 := congrFun hw ⟨4, by omega⟩
        rw [hrow4] at h4
        simp only [Fin.isValue, Pi.zero_apply, neg_eq_zero] at h4
        exact h4
    rw [hkerA, finrank_bot, add_zero] at hrn
    exact hrn
  have hker_trans : ∀ u : Fin (polyhedronDim A b) → ℝ,
      u ∈ LinearMap.ker (Q * V').mulVecLin → u ≠ 0 →
        u ∉ LinearMap.ker
          (A.submatrix (Subtype.val : {i // i ∉ maxAffineSet A b} → Fin 5) id * V').mulVecLin := by
    intro u huQ hu0 huA
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hV'_mulVec] at huQ huA
    set u' : Fin 2 → ℝ := fun j ↦ u (eDim.symm j)
    have hQ0 : ((Q * V) *ᵥ u') 0 = 0 := by
      rw [← Matrix.mulVec_mulVec]
      exact congrFun huQ 0
    rw [hQV_mul] at hQ0
    have hnot2 : (⟨2, by omega⟩ : Fin 5) ∉ maxAffineSet A b := by
      rw [hS_iff]; simp
    have hnot3 : (⟨3, by omega⟩ : Fin 5) ∉ maxAffineSet A b := by
      rw [hS_iff]; simp
    have hA2 := congrFun huA ⟨⟨2, by omega⟩, hnot2⟩
    have hA3 := congrFun huA ⟨⟨3, by omega⟩, hnot3⟩
    change (A *ᵥ (V *ᵥ u')) ⟨2, by omega⟩ = 0 at hA2
    change (A *ᵥ (V *ᵥ u')) ⟨3, by omega⟩ = 0 at hA3
    obtain ⟨h0, h1, _⟩ := hV_mul u'
    rw [hrow2, h0, neg_eq_zero] at hA2
    rw [hrow3, h1, neg_eq_zero] at hA3
    apply hu0
    ext j
    have hcast : u j = u' (eDim j) := by
      dsimp only [u']
      simp
    rw [hcast]
    rcases eDim j with ⟨_ | _ | k, hk⟩
    · exact hA2
    · exact hA3
    · omega
  have hx_hull : x ∈ polyhedronHull Q A b := by
    rw [mem_polyhedronHull_iff_of_nonempty hne]
    refine ⟨w₀, hw₀_mem, ?_⟩
    ext i
    fin_cases i
    simp [Q, w₀, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  obtain ⟨w, T, hw_comb, hT_bind, _, hT_card, huniq⟩ :=
    exists_locally_unique_caratheodory_hull Q A b hne V' hV'_ker hV'A hker_trans hx_hull
  have hT_one : T.card = 1 := by
    rw [hT_card, hQV'_rank]
    omega
  refine ⟨hne, hS_ne, hdim, ?_, hx_hull, w, T, hw_comb, hT_bind, hT_one, huniq⟩
  rw [hQV_rank, hA_rank, Fintype.card_fin]
  omega

/-- Non-degenerate high-dimensional (`p = 3 > 2 = n`, rank `2`) witness jointly exercising
`nnls_sparse`, `bvls_sparse`, `isls_sparse`, `sls_sparse`, `lasso_sparse`, and `lasso_box_sparse`.
-/
theorem witness_high_dim_sparse_regression :
    (let X : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i.1 = 0 then (j.1 : ℝ) + 1 else if j.1 = 1 then 1 else 0
    let y : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 3 else 1
    let ℓ : Fin 3 → ℝ := fun _ ↦ -1
    let u : Fin 3 → ℝ := fun _ ↦ 2
    let C : ℝ := 2
    let lam : ℝ := 1 / 2
    X.rank = 2 ∧
      2 < Fintype.card (Fin 3) ∧
      (∃ β : Fin 3 → ℝ, IsNNLSSol X y β ∧ (posSupport β).card ≤ 2) ∧
      (∃ β : Fin 3 → ℝ, IsBVLSSol X y ℓ u β ∧ (bvlsInteriorSupport ℓ u β).card ≤ 2) ∧
      (∃ β : Fin 3 → ℝ, IsISLSSol X y C β ∧ (posSupport β).card ≤ 2) ∧
      (∃ β : Fin 3 → ℝ, IsSLSSol X y C β ∧ (posSupport β).card ≤ 3) ∧
      (∃ β : Fin 3 → ℝ, IsLassoSol X y lam β ∧ (nonzeroSupport β).card ≤ 2) ∧
      (∃ β : Fin 3 → ℝ, IsBoxLassoSol X y ℓ u lam β ∧
        (boxLassoInteriorSupport ℓ u β).card ≤ 2)) := by
  intro X y ℓ u C lam
  have hrank : X.rank = 2 := by
    have hle : X.rank ≤ 2 := by
      rw [Matrix.rank]
      simpa using Submodule.finrank_le (LinearMap.range X.mulVecLin)
    have hge : 2 ≤ X.rank := by
      have htop : LinearMap.range X.mulVecLin = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro z
        refine ⟨fun j ↦ if j.1 = 0 then z 0 - 2 * z 1 else if j.1 = 1 then z 1 else 0, ?_⟩
        ext i
        fin_cases i
        · simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          ring
        · simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [Matrix.rank, htop, finrank_top, Module.finrank_pi ℝ, Fintype.card_fin]
    omega
  obtain ⟨β_nnls, h_nnls, c_nnls⟩ := nnls_sparse X y
  obtain ⟨β_bvls, h_bvls, c_bvls⟩ := bvls_sparse X y (fun _ ↦ by norm_num : ℓ ≤ u)
  obtain ⟨β_isls, h_isls, c_isls⟩ := isls_sparse X y (by norm_num : (0 : ℝ) ≤ C)
  obtain ⟨β_sls, h_sls, c_sls⟩ := sls_sparse X y (by norm_num : (0 : ℝ) ≤ C)
  obtain ⟨β_lasso, h_lasso, c_lasso⟩ := lasso_sparse X y (by norm_num : (0 : ℝ) ≤ lam)
  obtain ⟨β_box, h_box, c_box⟩ :=
    lasso_box_sparse X y (fun _ ↦ by norm_num : ℓ ≤ u) (by norm_num : (0 : ℝ) ≤ lam)
  rw [hrank] at c_nnls c_bvls c_isls c_sls c_lasso c_box
  exact ⟨hrank, by simp, ⟨β_nnls, h_nnls, c_nnls⟩, ⟨β_bvls, h_bvls, c_bvls⟩,
    ⟨β_isls, h_isls, c_isls⟩, ⟨β_sls, h_sls, c_sls⟩, ⟨β_lasso, h_lasso, c_lasso⟩,
    ⟨β_box, h_box, c_box⟩⟩

/-- Concrete witness for coordinate descent on BVLS (`n = 1, p = 2`): starting from the vertex
initialization `bvlsInit ℓ u = 0`, coordinate `1` has positive KKT violation, updating it via
`bvlsCoordUpdate` strictly decreases `leastSquaresLoss`, and the updated iterate satisfies all
coordinatewise KKT conditions (`IsBVLSSol`). -/
theorem witness_bvls_coord_descent_step :
    (let X : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ (j.1 : ℝ) + 1
    let y : Fin 1 → ℝ := fun _ ↦ 2
    let ℓ : Fin 2 → ℝ := fun _ ↦ 0
    let u : Fin 2 → ℝ := fun _ ↦ 2
    let β₀ : Fin 2 → ℝ := bvlsInit ℓ u
    let k₁ : Fin 2 := ⟨1, by omega⟩
    let β₁ : Fin 2 → ℝ := Function.update β₀ k₁ (bvlsCoordUpdate X y ℓ u β₀ k₁)
    (ℓ ≤ β₀ ∧ β₀ ≤ u) ∧
      (∀ i : Fin 2, β₀ i = ℓ i ∨ β₀ i = u i) ∧
      0 < bvlsViolation X y ℓ u β₀ k₁ ∧
      leastSquaresLoss X y β₁ < leastSquaresLoss X y β₀ ∧
      IsBVLSSol X y ℓ u β₁) := by
  intro X y ℓ u β₀ k₁ β₁
  have hℓu : ℓ ≤ u := fun _ ↦ by norm_num
  have hβ₀_feas : ℓ ≤ β₀ ∧ β₀ ≤ u := bvlsInit_mem_Icc hℓu
  have hβ₀_val : ∀ i : Fin 2, β₀ i = 0 := fun i ↦ by
    simp [β₀, bvlsInit_apply, ℓ, u]
  have hd_pos : 0 < ∑ i : Fin 1, X i k₁ ^ 2 := by
    simp [X, k₁]
  have hgrad₀_k₁ : bvlsGrad X y β₀ k₁ = -4 := by
    rw [bvlsGrad_apply, Fin.sum_univ_one]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hβ₀_val, X, y, k₁,
      Matrix.of_apply, Fin.val_zero, Fin.val_one]
    norm_num
  have hviol₀ : 0 < bvlsViolation X y ℓ u β₀ k₁ := by
    rw [bvlsViolation_def, hβ₀_val k₁, hgrad₀_k₁]
    simp [u, ℓ]
  have hlt : leastSquaresLoss X y β₁ < leastSquaresLoss X y β₀ :=
    leastSquaresLoss_bvlsCoordUpdate_lt X y k₁ ⟨hβ₀_feas.1 k₁, hβ₀_feas.2 k₁⟩ hd_pos hviol₀
  have hupd_val : bvlsCoordUpdate X y ℓ u β₀ k₁ = 1 := by
    rw [bvlsCoordUpdate_apply]
    have hd_eq : (∑ i : Fin 1, X i k₁ ^ 2) = 4 := by
      simp [X, k₁]
      norm_num
    rw [hd_eq, hβ₀_val k₁, hgrad₀_k₁]
    simp [ℓ, u]
  have hβ₁_val : β₁ ⟨0, by omega⟩ = 0 ∧ β₁ ⟨1, by omega⟩ = 1 := by
    refine ⟨?_, ?_⟩
    · dsimp only [β₁]
      rw [Function.update_of_ne (by decide), hβ₀_val]
    · dsimp only [β₁]
      change Function.update β₀ k₁ (bvlsCoordUpdate X y ℓ u β₀ k₁) k₁ = 1
      rw [Function.update_self, hupd_val]
  have hβ₁_feas : ℓ ≤ β₁ ∧ β₁ ≤ u := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> dsimp only
    · rw [hβ₁_val.1]
    · rw [hβ₁_val.2]; norm_num [ℓ]
    · rw [hβ₁_val.1]; norm_num [u]
    · rw [hβ₁_val.2]; norm_num [u]
  have hsol₁ : IsBVLSSol X y ℓ u β₁ := by
    rw [isBVLSSol_iff_violations_eq_zero X y hβ₁_feas]
    intro i
    rw [bvlsViolation_eq_zero_iff]
    fin_cases i <;> dsimp only
    · have hg0 : bvlsGrad X y β₁ ⟨0, by omega⟩ = 0 := by
        have hβ0 : β₁ 0 = 0 := hβ₁_val.1
        have hβ1 : β₁ 1 = 1 := hβ₁_val.2
        rw [bvlsGrad_apply, Fin.sum_univ_one]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hβ0, hβ1,
          X, y, Matrix.of_apply, Fin.val_zero, Fin.val_one]
        norm_num
      rw [hg0]
      simp
    · have hg1 : bvlsGrad X y β₁ ⟨1, by omega⟩ = 0 := by
        have hβ0 : β₁ 0 = 0 := hβ₁_val.1
        have hβ1 : β₁ 1 = 1 := hβ₁_val.2
        rw [bvlsGrad_apply, Fin.sum_univ_one]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hβ0, hβ1,
          X, y, Matrix.of_apply, Fin.val_zero, Fin.val_one]
        norm_num
      rw [hg1]
      simp
  exact ⟨hβ₀_feas, fun i ↦ bvlsInit_isVertex ℓ u i, hviol₀, hlt, hsol₁⟩

/-- Concrete mixed half-infinite / unconstrained extended-real BVLS witness (`n = 1, p = 3`)
with box bounds `[1, ⊤) × (⊥, 1] × (⊥, ⊤)`, exercising `extBvlsInit`, `extBvlsViolation`,
`extBvlsCoordUpdate`, `leastSquaresLoss_extBvlsCoordUpdate_lt`,
`isExtBVLSSol_iff_violations_eq_zero`, and `extBvls_sparse` (on `[1, ⊤) × (⊥, 1] × [0, ⊤)`). -/
theorem witness_extBvls_mixed_box_coord_descent :
    (let X : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ (j.1 : ℝ) + 1
    let y : Fin 1 → ℝ := fun _ ↦ 6
    let ℓ : Fin 3 → EReal := fun j ↦ if j.1 = 0 then (1 : ℝ) else ⊥
    let u : Fin 3 → EReal := fun j ↦ if j.1 = 1 then (1 : ℝ) else ⊤
    let β₀ : Fin 3 → ℝ := extBvlsInit ℓ u
    let k₂ : Fin 3 := ⟨2, by omega⟩
    let β₁ : Fin 3 → ℝ := Function.update β₀ k₂ (extBvlsCoordUpdate X y ℓ u β₀ k₂)
    let ℓ' : Fin 3 → EReal := fun j ↦ if j.1 = 0 then (1 : ℝ) else if j.1 = 2 then 0 else ⊥
    (∀ i : Fin 3, ℓ i ≤ (β₀ i : EReal) ∧ (β₀ i : EReal) ≤ u i) ∧
      ((β₀ 0 : EReal) = ℓ 0 ∧ (β₀ 1 : EReal) = u 1 ∧ β₀ 2 = 0) ∧
      0 < extBvlsViolation X y ℓ u β₀ k₂ ∧
      leastSquaresLoss X y β₁ < leastSquaresLoss X y β₀ ∧
      IsExtBVLSSol X y ℓ u β₁ ∧
      (∃ βhat : Fin 3 → ℝ, IsExtBVLSSol X y ℓ' u βhat ∧
        (extBvlsInteriorSupport ℓ' u βhat).card ≤ X.rank)) := by
  intro X y ℓ u β₀ k₂ β₁ ℓ'
  have h1_bot : (1 : EReal) ≠ ⊥ := by simpa using EReal.coe_ne_bot 1
  have h1_top : (1 : EReal) ≠ ⊤ := by simpa using EReal.coe_ne_top 1
  have hℓ_top : ∀ i : Fin 3, ℓ i < ⊤ := fun i ↦ by
    fin_cases i <;> simp [ℓ]
    simpa using EReal.coe_lt_top 1
  have hu_bot : ∀ i : Fin 3, ⊥ < u i := fun i ↦ by
    fin_cases i <;> simp [u]
    simpa using EReal.bot_lt_coe 1
  have hℓu : ℓ ≤ u := fun i ↦ by
    fin_cases i <;> simp [ℓ, u]
  have hβ₀_feas := extBvlsInit_mem_Icc hℓ_top hu_bot hℓu
  have hβ₀_vals : β₀ 0 = 1 ∧ β₀ 1 = 1 ∧ β₀ 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simp [β₀, extBvlsInit_apply, ℓ, u, h1_bot, h1_top]
    · simp [β₀, extBvlsInit_apply, ℓ, u, h1_top]
    · simp [β₀, extBvlsInit_apply, ℓ, u]
  have hβ₀_bd : (β₀ 0 : EReal) = ℓ 0 ∧ (β₀ 1 : EReal) = u 1 ∧ β₀ 2 = 0 := by
    refine ⟨?_, ?_, hβ₀_vals.2.2⟩
    · simp [hβ₀_vals.1, ℓ]
    · simp [hβ₀_vals.2.1, u]
  have hd_pos : 0 < ∑ i : Fin 1, X i k₂ ^ 2 := by
    simp [X, k₂]
    norm_num
  have hgrad₀_k₂ : bvlsGrad X y β₀ k₂ = -9 := by
    rw [bvlsGrad_apply, Fin.sum_univ_one]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hβ₀_vals.1, hβ₀_vals.2.1,
      hβ₀_vals.2.2, X, y, k₂, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have hviol₀ : 0 < extBvlsViolation X y ℓ u β₀ k₂ := by
    have hlt_u : (β₀ k₂ : EReal) < u k₂ := by simp [u, k₂, EReal.coe_lt_top]
    have hgt_l : ℓ k₂ < (β₀ k₂ : EReal) := by simp [ℓ, k₂, EReal.bot_lt_coe]
    simp only [extBvlsViolation_def, hgrad₀_k₂, hlt_u, hgt_l, ↓reduceIte]
    norm_num
  have hlt : leastSquaresLoss X y β₁ < leastSquaresLoss X y β₀ :=
    leastSquaresLoss_extBvlsCoordUpdate_lt X y k₂ (hβ₀_feas k₂) hd_pos hviol₀
  have hupd_val : extBvlsCoordUpdate X y ℓ u β₀ k₂ = 1 := by
    rw [extBvlsCoordUpdate_apply]
    have hd_eq : (∑ i : Fin 1, X i k₂ ^ 2) = 9 := by
      simp [X, k₂]
      norm_num
    have hβ₀_k₂ : β₀ k₂ = 0 := hβ₀_vals.2.2
    rw [hd_eq, hβ₀_k₂, hgrad₀_k₂]
    simp [ℓ, u, k₂]
  have hβ₁_vals : β₁ 0 = 1 ∧ β₁ 1 = 1 ∧ β₁ 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [β₁]
      rw [Function.update_of_ne (by decide), hβ₀_vals.1]
    · dsimp only [β₁]
      rw [Function.update_of_ne (by decide), hβ₀_vals.2.1]
    · dsimp only [β₁]
      change Function.update β₀ k₂ (extBvlsCoordUpdate X y ℓ u β₀ k₂) k₂ = 1
      rw [Function.update_self, hupd_val]
  have hβ₁_feas : ∀ i : Fin 3, ℓ i ≤ (β₁ i : EReal) ∧ (β₁ i : EReal) ≤ u i := fun i ↦ by
    fin_cases i <;> dsimp only
    · simp [ℓ, u, hβ₁_vals.1]
    · simp [ℓ, u, hβ₁_vals.2.1]
    · simp [ℓ, u]
  have hsol₁ : IsExtBVLSSol X y ℓ u β₁ := by
    rw [isExtBVLSSol_iff_violations_eq_zero X y hβ₁_feas]
    intro i
    rw [extBvlsViolation_eq_zero_iff]
    have hgrad₁ : bvlsGrad X y β₁ i = 0 := by
      rw [bvlsGrad_apply, Fin.sum_univ_one]
      have hmul : (X *ᵥ β₁) 0 = 6 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hβ₁_vals.1, hβ₁_vals.2.1,
          hβ₁_vals.2.2, X, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num
      simp [hmul, y]
    rw [hgrad₁]
    simp
  have hℓ'_top : ∀ i : Fin 3, ℓ' i < ⊤ := fun i ↦ by
    fin_cases i <;> simp [ℓ']
    simpa using EReal.coe_lt_top 1
  have hℓ'u : ℓ' ≤ u := fun i ↦ by
    fin_cases i <;> simp [ℓ', u]
  have hbd' : ∀ i : Fin 3, ℓ' i ≠ ⊥ ∨ u i ≠ ⊤ := fun i ↦ by
    fin_cases i <;> simp [ℓ', u, h1_bot, h1_top]
  obtain ⟨βhat, hsol_sp, hcard_sp⟩ := extBvls_sparse X y hℓ'_top hu_bot hℓ'u hbd'
  exact ⟨hβ₀_feas, hβ₀_bd, hviol₀, hlt, hsol₁, βhat, hsol_sp, hcard_sp⟩

end Papers.arxiv_2410_03014
