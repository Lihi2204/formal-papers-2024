module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Poe, Enrique Mallada, Rene Vidal,
   "Invertibility of Discrete-Time Linear Systems with Sparse Inputs", arXiv:2403.20294,
   https://arxiv.org/abs/2403.20294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_20294.Spectral

/-!
# Four-Node Cyclic Network with Edge Attacks

This module formalizes the four-node directed cycle network system `Σ_α = (A, B, C_α, D)` with
edge-interference inputs under standard Lean axioms, demonstrating classical left
non-invertibility alongside the geometric, rank-based, and spectral characterizations of left
`1`-sparse invertibility at `α = 0` and `α = 1`.

## Main declarations

* `Papers.arxiv_2403_20294.networkSystem`: parametric `4`-state, `4`-input, `3`-output cyclic
  network system `Σ_α` with edge-attack matrix `B = A - I` and zero direct feedthrough `D = 0`.
* `Papers.arxiv_2403_20294.networkSystem_not_isLeftInvertible`: `Σ_α` is never classically left
  invertible since `p = 3 < 4 = m`.
* `Papers.arxiv_2403_20294.networkSystem_zero_weaklySparseUnobsSet_one`,
  `networkSystem_zero_arrangementSize_weaklySparseUnobsSet_one`,
  `networkSystem_zero_weaklySparseUnobsSet_two`: explicit arrangement descriptions
  `V(1) = ⟨{1}⟩ ∪ ⟨{3}⟩` (`c(V(1)) = 2`), `V(2) = ⟨{1, 3}⟩`, and `ν_1 = 2` at `α = 0`.
* `Papers.arxiv_2403_20294.networkSystem_zero_not_isLeftSparseInvertible_one`: `Σ_0` is not left
  `1`-sparse invertible, witnessed by `e_2 - e_4 ∈ T(2) ∩ V(2)`.
* `Papers.arxiv_2403_20294.networkSystem_one_rank_CB_colSubmatrix`,
  `networkSystem_one_isSparseInvertibleWithDelay_one`,
  `networkSystem_one_isLeftSparseInvertible_one`, `networkSystem_one_inherentSparseDelay_one`,
  `networkSystem_one_weakSparseObsIndex_two`: rank certificate `rank (C_1 B)_{S_0} = |S_0|` on
  `2`-sparse supports, left `1`-sparse invertibility of `Σ_1`, and sharp delay `d_1 = ν_2 = 1`.
* `Papers.arxiv_2403_20294.networkSystem_one_isFiniteSubspaceArrangement_stronglySparseReachSet`,
  `networkSystem_zero_isFiniteSubspaceArrangement_stronglySparseReachSet`,
  `networkSystem_zero_basisSpectralMatrix_eq_13`,
  `networkSystem_zero_basisSpectralMatrix_rank_lt`,
  `networkSystem_zero_not_isLeftSparseInvertible_of_basisSpectralMatrix`,
  `networkSystem_zero_not_isLeftSparseInvertible_one_spectral`,
  `networkSystem_one_reachSpectralMatrix_rank`: finite subspace arrangement structure of `T(2)` at
  `α = 1` (`τ_2 = 1`) and `α = 0` (`τ_2 = 2`), basis-restricted spectral rank drop at `z = -1`
  witnessing non-invertibility of `Σ_0`, and basis-free spectral rank equality for `Σ_1`.

## Source correspondence

* Section IV opening (`cdc2024_kpoe_sparse-inversion.tex`, lines 500–518): `networkSystem`,
  `networkSystem_not_isLeftInvertible`.
* Section IV.A (`cdc2024_kpoe_sparse-inversion.tex`, lines 520–524):
  `networkSystem_zero_coordSubspace_three_subset_weaklySparseUnobsSet`,
  `networkSystem_zero_coordSubspace_one_subset_weaklySparseUnobsSet`,
  `networkSystem_zero_not_exists_one_sparse_step`, `networkSystem_zero_exists_two_sparse_step`,
  `networkSystem_zero_weaklySparseUnobsSet_one`,
  `networkSystem_zero_arrangementSize_weaklySparseUnobsSet_one`,
  `networkSystem_zero_weaklySparseUnobsSet_two`,
  `networkSystem_zero_mem_stronglySparseReachSet_inter_weaklySparseUnobsSet`,
  `networkSystem_zero_not_isLeftSparseInvertible_one`.
* Section IV.B (`cdc2024_kpoe_sparse-inversion.tex`, lines 525–535), Eq. (12):
  `networkSystem_one_C_mul_B`, `networkSystem_one_rank_CB_colSubmatrix`,
  `networkSystem_one_rank_respSubmatrix_two_sub`,
  `networkSystem_one_isSparseInvertibleWithDelay_one`,
  `networkSystem_one_isLeftSparseInvertible_one`, `networkSystem_one_inherentSparseDelay_one`,
  `networkSystem_one_weaklySparseUnobsSet_two`, `networkSystem_one_weakSparseObsIndex_two`.
* Section IV.C (`cdc2024_kpoe_sparse-inversion.tex`, lines 536–548), Eq. (13):
  `networkSystem_one_isFiniteSubspaceArrangement_stronglySparseReachSet`,
  `networkSystem_zero_isFiniteSubspaceArrangement_stronglySparseReachSet`,
  `networkSystem_zero_span_subset_stronglySparseReachSet_two`,
  `networkSystem_zero_spectral_state_eq`, `networkSystem_zero_spectral_output_eq`,
  `networkSystem_zero_spectral_witness`, `networkSystem_zero_basisSpectralMatrix_eq_13`,
  `networkSystem_zero_basisSpectralMatrix_rank_lt`,
  `networkSystem_zero_not_isLeftSparseInvertible_of_basisSpectralMatrix`,
  `networkSystem_zero_not_isLeftSparseInvertible_one_spectral`,
  `networkSystem_one_reachSpectralMatrix_rank`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_20294

open scoped Matrix

/-! ### Four-node cyclic network system with edge attacks -/

/-- Parametric four-node directed cycle linear system `Σ_α = (A, B, C_α, D)` with `n = 4` states,
`m = 4` edge-interference inputs, and `p = 3` node measurements controlled by `α ∈ ℝ`. -/
def networkSystem (α : ℝ) : LinearSystem 4 4 3 where
  A := Matrix.of ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]
  B := Matrix.of ![![-1, 0, 0, 1], ![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1]]
  C := Matrix.of ![![1, 0, 0, 0], ![0, α, 0, 0], ![0, 0, 1, 0]]
  D := 0

/-- Unfolding equation for `networkSystem`. -/
theorem networkSystem_def (α : ℝ) :
    networkSystem α =
      { A := Matrix.of ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]
        B := Matrix.of ![![-1, 0, 0, 1], ![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1]]
        C := Matrix.of ![![1, 0, 0, 0], ![0, α, 0, 0], ![0, 0, 1, 0]]
        D := 0 } := rfl

/-- State transition matrix `A` of `networkSystem α`. -/
@[simp, grind =] theorem networkSystem_A (α : ℝ) :
    (networkSystem α).A =
      Matrix.of ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]] := rfl

/-- Edge-attack input matrix `B` of `networkSystem α`. -/
@[simp, grind =] theorem networkSystem_B (α : ℝ) :
    (networkSystem α).B =
      Matrix.of ![![-1, 0, 0, 1], ![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1]] := rfl

/-- Node measurement matrix `C_α` of `networkSystem α`. -/
@[simp, grind =] theorem networkSystem_C (α : ℝ) :
    (networkSystem α).C = Matrix.of ![![1, 0, 0, 0], ![0, α, 0, 0], ![0, 0, 1, 0]] := rfl

/-- Zero feedthrough matrix `D = 0` of `networkSystem α`. -/
@[simp, grind =] theorem networkSystem_D (α : ℝ) :
    (networkSystem α).D = 0 := rfl

/-- Cyclic coordinate shift action of `(networkSystem α).A` on `ℝ^4`. -/
theorem networkSystem_A_mulVec (α : ℝ) (x : Fin 4 → ℝ) :
    (networkSystem α).A *ᵥ x = ![x 3, x 0, x 1, x 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Edge-incidence difference action of `(networkSystem α).B` on `ℝ^4`. -/
theorem networkSystem_B_mulVec (α : ℝ) (u : Fin 4 → ℝ) :
    (networkSystem α).B *ᵥ u = ![-u 0 + u 3, u 0 - u 1, u 1 - u 2, u 2 - u 3] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Node measurement action of `(networkSystem α).C` on `ℝ^4`. -/
theorem networkSystem_C_mulVec (α : ℝ) (x : Fin 4 → ℝ) :
    (networkSystem α).C *ᵥ x = ![x 0, α * x 1, x 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Algebraic relation `B = A - I` between the edge-attack and cyclic-shift matrices. -/
theorem networkSystem_B_eq_A_sub_one (α : ℝ) :
    (networkSystem α).B = (networkSystem α).A - 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Applying the negated state `u = -x` as input holds any state `x` stationary under `Σ_α`. -/
theorem networkSystem_A_mulVec_add_B_mulVec_neg (α : ℝ) (x : Fin 4 → ℝ) :
    (networkSystem α).A *ᵥ x + (networkSystem α).B *ᵥ (-x) = x := by
  rw [networkSystem_B_eq_A_sub_one, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

/-- Under the constant input sequence `u_k = -x`, the state trajectory of `Σ_α` from `x` is
identically equal to `x`. -/
theorem networkSystem_stateTraj_const_neg (α : ℝ) (x : Fin 4 → ℝ) (k : ℕ) :
    (networkSystem α).stateTraj x (fun _ ↦ -x) k = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [LinearSystem.stateTraj_succ, ih, networkSystem_A_mulVec_add_B_mulVec_neg]

/-- The cyclic transition matrix `(networkSystem α).A` preserves the sum of coordinates. -/
theorem networkSystem_sum_A_mulVec (α : ℝ) (x : Fin 4 → ℝ) :
    ∑ i : Fin 4, ((networkSystem α).A *ᵥ x) i = ∑ i : Fin 4, x i := by
  rw [networkSystem_A_mulVec]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Every vector in the column space of `(networkSystem α).B` has coordinate sum zero. -/
theorem networkSystem_sum_B_mulVec (α : ℝ) (u : Fin 4 → ℝ) :
    ∑ i : Fin 4, ((networkSystem α).B *ᵥ u) i = 0 := by
  rw [networkSystem_B_mulVec]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Because `p = 3 < 4 = m`, `networkSystem α` is not classically left invertible for any `α`. -/
theorem networkSystem_not_isLeftInvertible (α : ℝ) :
    ¬ (networkSystem α).IsLeftInvertible :=
  LinearSystem.not_isLeftInvertible_of_lt (by decide)

/-! ### Geometric characterization at `α = 0` -/

/-- At `α = 0`, `C_0 x = 0` holds if and only if `x 0 = 0` and `x 2 = 0`. -/
theorem networkSystem_zero_C_mulVec_eq_zero_iff {x : Fin 4 → ℝ} :
    (networkSystem 0).C *ᵥ x = 0 ↔ x 0 = 0 ∧ x 2 = 0 := by
  rw [networkSystem_C_mulVec, zero_mul]
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 2⟩
  · rintro ⟨h0, h2⟩
    ext i; fin_cases i <;> simp [h0, h2]

/-- The kernel of `(networkSystem 0).C` is the two-dimensional coordinate subspace `⟨{1, 3}⟩`. -/
theorem networkSystem_zero_ker_C :
    LinearMap.ker (networkSystem 0).C.mulVecLin = coordSubspace ({1, 3} : Finset (Fin 4)) := by
  ext x
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, networkSystem_zero_C_mulVec_eq_zero_iff,
    mem_coordSubspace_iff]
  constructor
  · rintro ⟨h0, h2⟩ i hi
    fin_cases i
    · exact h0
    · exact absurd (by decide : (1 : Fin 4) ∈ ({1, 3} : Finset (Fin 4))) hi
    · exact h2
    · exact absurd (by decide : (3 : Fin 4) ∈ ({1, 3} : Finset (Fin 4))) hi
  · intro h
    exact ⟨h 0 (by decide), h 2 (by decide)⟩

private theorem mem_weaklySparseUnobsSet_of_ker_C_of_neg_mem (α : ℝ) {s : ℕ} {x : Fin 4 → ℝ}
    (hCx : (networkSystem α).C *ᵥ x = 0) (hx_sp : -x ∈ sparseVectors 4 s) :
    x ∈ (networkSystem α).weaklySparseUnobsSet s := by
  rw [LinearSystem.mem_weaklySparseUnobsSet_iff]
  refine ⟨fun _ ↦ -x, mem_sparseInputSeqs_iff.mpr fun _ ↦ hx_sp, ?_⟩
  funext k
  rw [LinearSystem.infResponse_apply, networkSystem_stateTraj_const_neg, networkSystem_D,
    Matrix.zero_mulVec, add_zero, hCx, Pi.zero_apply]

/-- For every `s ≥ 1`, the fourth-node coordinate line `⟨{3}⟩` is contained in `V(s)` for `Σ_0`. -/
theorem networkSystem_zero_coordSubspace_three_subset_weaklySparseUnobsSet {s : ℕ} (hs : 1 ≤ s) :
    (coordSubspace ({3} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) ⊆
      (networkSystem 0).weaklySparseUnobsSet s := by
  intro x hx
  have hx13 : x ∈ coordSubspace ({1, 3} : Finset (Fin 4)) :=
    coordSubspace_mono (by decide) hx
  have hCx : (networkSystem 0).C *ᵥ x = 0 := by
    rwa [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker, networkSystem_zero_ker_C]
  have hneg : -x ∈ sparseVectors 4 s :=
    mem_sparseVectors_iff.mpr
      ⟨{3}, mem_sparseSupports_iff.mpr (by simpa using hs), Submodule.neg_mem _ hx⟩
  exact mem_weaklySparseUnobsSet_of_ker_C_of_neg_mem 0 hCx hneg

/-- For every `s ≥ 1`, the second-node coordinate line `⟨{1}⟩` is contained in `V(s)` for `Σ_0`. -/
theorem networkSystem_zero_coordSubspace_one_subset_weaklySparseUnobsSet {s : ℕ} (hs : 1 ≤ s) :
    (coordSubspace ({1} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) ⊆
      (networkSystem 0).weaklySparseUnobsSet s := by
  intro x hx
  have hx13 : x ∈ coordSubspace ({1, 3} : Finset (Fin 4)) :=
    coordSubspace_mono (by decide) hx
  have hCx : (networkSystem 0).C *ᵥ x = 0 := by
    rwa [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker, networkSystem_zero_ker_C]
  have hneg : -x ∈ sparseVectors 4 s :=
    mem_sparseVectors_iff.mpr
      ⟨{1}, mem_sparseSupports_iff.mpr (by simpa using hs), Submodule.neg_mem _ hx⟩
  exact mem_weaklySparseUnobsSet_of_ker_C_of_neg_mem 0 hCx hneg

/-- For every sparsity level `s`, `V(s)` of `Σ_0` is contained in `⟨{1, 3}⟩ = \ker C_0`. -/
theorem networkSystem_zero_weaklySparseUnobsSet_subset_coordSubspace_one_three (s : ℕ) :
    (networkSystem 0).weaklySparseUnobsSet s ⊆
      (coordSubspace ({1, 3} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) := by
  intro x hx
  obtain ⟨u, _, hresp⟩ := (networkSystem 0).mem_weaklySparseUnobsSet_iff.mp hx
  have h0 := congrFun hresp 0
  simp only [LinearSystem.infResponse_apply, LinearSystem.stateTraj_zero, networkSystem_D,
    Matrix.zero_mulVec, add_zero, Pi.zero_apply] at h0
  rwa [SetLike.mem_coe, ← networkSystem_zero_ker_C, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- For any state `x ∈ ⟨{1, 3}⟩ \ (⟨{1}⟩ ∪ ⟨{3}⟩)`, no `1`-sparse input `u` keeps `A x + B u` in
`\ker C_0`. -/
theorem networkSystem_zero_not_exists_one_sparse_step {x : Fin 4 → ℝ}
    (hx : x ∈ (coordSubspace ({1, 3} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) \
      ((coordSubspace ({1} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) ∪
        (coordSubspace ({3} : Finset (Fin 4)) : Set (Fin 4 → ℝ)))) :
    ¬ ∃ u ∈ sparseVectors 4 1,
      (networkSystem 0).A *ᵥ x + (networkSystem 0).B *ᵥ u ∈
        LinearMap.ker (networkSystem 0).C.mulVecLin := by
  rcases hx with ⟨hx13, hx_not⟩
  rw [Set.mem_union, not_or] at hx_not
  rcases hx_not with ⟨hx_not1, hx_not3⟩
  have hx0 : x 0 = 0 := mem_coordSubspace_iff.mp hx13 0 (by decide)
  have hx2 : x 2 = 0 := mem_coordSubspace_iff.mp hx13 2 (by decide)
  have hx3_ne : x 3 ≠ 0 := by
    intro hx3
    apply hx_not1
    rw [SetLike.mem_coe, mem_coordSubspace_iff]
    intro i hi
    fin_cases i
    · exact hx0
    · exact absurd (by decide : (1 : Fin 4) ∈ ({1} : Finset (Fin 4))) hi
    · exact hx2
    · exact hx3
  have hx1_ne : x 1 ≠ 0 := by
    intro hx1
    apply hx_not3
    rw [SetLike.mem_coe, mem_coordSubspace_iff]
    intro i hi
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact absurd (by decide : (3 : Fin 4) ∈ ({3} : Finset (Fin 4))) hi
  rintro ⟨u, hu_sp, hAB⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, networkSystem_zero_C_mulVec_eq_zero_iff] at hAB
  rw [networkSystem_A_mulVec, networkSystem_B_mulVec] at hAB
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val] at hAB
  obtain ⟨hrow0, hrow2⟩ := hAB
  have hu03 : ∃ i : Fin 4, (i = 0 ∨ i = 3) ∧ u i ≠ 0 := by
    by_contra! hall
    exact hx3_ne (by linarith [hall 0 (Or.inl rfl), hall 3 (Or.inr rfl)])
  have hu12 : ∃ j : Fin 4, (j = 1 ∨ j = 2) ∧ u j ≠ 0 := by
    by_contra! hall
    exact hx1_ne (by linarith [hall 1 (Or.inl rfl), hall 2 (Or.inr rfl)])
  obtain ⟨i, hi_set, hui⟩ := hu03
  obtain ⟨j, hj_set, huj⟩ := hu12
  have hij : i ≠ j := by
    rcases hi_set with rfl | rfl <;> rcases hj_set with rfl | rfl <;> decide
  have hsub : ({i, j} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun k : Fin 4 ↦ u k ≠ 0) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [hui, huj]
  have hcard_le := mem_sparseVectors_iff_card_support.mp hu_sp
  have hcard_ge : 2 ≤ (Finset.univ.filter (fun k : Fin 4 ↦ u k ≠ 0)).card := by
    simpa [Finset.card_pair hij] using Finset.card_le_card hsub
  omega

/-- Every state `x ∈ ⟨{1, 3}⟩` admits the `2`-sparse input `u = -x` keeping `A x + B u` inside
`\ker C_0`. -/
theorem networkSystem_zero_exists_two_sparse_step {x : Fin 4 → ℝ}
    (hx : x ∈ coordSubspace ({1, 3} : Finset (Fin 4))) :
    -x ∈ sparseVectors 4 2 ∧
      (networkSystem 0).A *ᵥ x + (networkSystem 0).B *ᵥ (-x) ∈
        LinearMap.ker (networkSystem 0).C.mulVecLin := by
  refine ⟨mem_sparseVectors_iff.mpr ⟨{1, 3}, by decide, Submodule.neg_mem _ hx⟩, ?_⟩
  rw [networkSystem_A_mulVec_add_B_mulVec_neg, networkSystem_zero_ker_C]
  exact hx

/-- At `α = 0`, the weakly `1`-sparse unobservable set `V(1)` is the union of lines
`⟨{1}⟩ ∪ ⟨{3}⟩`. -/
theorem networkSystem_zero_weaklySparseUnobsSet_one :
    (networkSystem 0).weaklySparseUnobsSet 1 =
      (coordSubspace ({1} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) ∪
        (coordSubspace ({3} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) := by
  refine Set.Subset.antisymm ?_ (Set.union_subset
    (networkSystem_zero_coordSubspace_one_subset_weaklySparseUnobsSet le_rfl)
    (networkSystem_zero_coordSubspace_three_subset_weaklySparseUnobsSet le_rfl))
  intro x hx
  have hx13 := networkSystem_zero_weaklySparseUnobsSet_subset_coordSubspace_one_three 1 hx
  by_contra hx_not
  obtain ⟨u, hu, hresp⟩ := (networkSystem 0).mem_weaklySparseUnobsSet_iff.mp hx
  have h1 := congrFun hresp 1
  simp only [LinearSystem.infResponse_apply, LinearSystem.stateTraj_succ,
    LinearSystem.stateTraj_zero, networkSystem_D, Matrix.zero_mulVec, add_zero,
    Pi.zero_apply] at h1
  exact networkSystem_zero_not_exists_one_sparse_step ⟨hx13, hx_not⟩
    ⟨u 0, mem_sparseInputSeqs_iff.mp hu 0,
      LinearMap.mem_ker.mpr (by simpa [Matrix.mulVecLin_apply] using h1)⟩

/-- At `α = 0`, `V(1)` has minimal subspace arrangement size `c(V(1)) = 2`, providing an explicit
two-component arrangement that is not a single linear subspace. -/
theorem networkSystem_zero_arrangementSize_weaklySparseUnobsSet_one :
    arrangementSize ((networkSystem 0).weaklySparseUnobsSet 1) = 2 := by
  rw [networkSystem_zero_weaklySparseUnobsSet_one]
  let U : Fin 2 → Submodule ℝ (Fin 4 → ℝ) :=
    ![coordSubspace ({1} : Finset (Fin 4)), coordSubspace ({3} : Finset (Fin 4))]
  have hcover :
      (coordSubspace ({1} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) ∪
        (coordSubspace ({3} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) =
        ⋃ i : Fin 2, (U i : Set (Fin 4 → ℝ)) := by
    ext x
    simp [Fin.exists_fin_two, U]
  refine arrangementSize_eq_of_irredundant_cover hcover ?_
  intro i j hij hle
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have hmem : (Pi.single 1 (1 : ℝ) : Fin 4 → ℝ) ∈ coordSubspace ({1} : Finset (Fin 4)) := by
      rw [mem_coordSubspace_iff]
      intro k hk
      fin_cases k <;> simp at hk ⊢
    have hmem3 : (Pi.single 1 (1 : ℝ) : Fin 4 → ℝ) ∈ coordSubspace ({3} : Finset (Fin 4)) :=
      hle hmem
    have h0 := mem_coordSubspace_iff.mp hmem3 1 (by decide)
    simp at h0
  · have hmem : (Pi.single 3 (1 : ℝ) : Fin 4 → ℝ) ∈ coordSubspace ({3} : Finset (Fin 4)) := by
      rw [mem_coordSubspace_iff]
      intro k hk
      fin_cases k <;> simp at hk ⊢
    have hmem1 : (Pi.single 3 (1 : ℝ) : Fin 4 → ℝ) ∈ coordSubspace ({1} : Finset (Fin 4)) :=
      hle hmem
    have h0 := mem_coordSubspace_iff.mp hmem1 3 (by decide)
    simp at h0
  · exact hij rfl

/-- At `α = 0`, the finite-horizon approximations of `V(1)` satisfy `V_1(1) = ⟨{1, 3}⟩`,
`V_2(1) = V(1)`, and hence `ν_1 = 2`. -/
theorem networkSystem_zero_weakSparseObsIndex_one :
    (networkSystem 0).weakSparseObsIndex 1 = 2 := by
  have hV1 : (networkSystem 0).weaklySparseApprox 1 1 =
      (coordSubspace ({1, 3} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) := by
    ext x
    rw [LinearSystem.mem_weaklySparseApprox_iff, SetLike.mem_coe, ← networkSystem_zero_ker_C,
      LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨w, _, heq⟩
      have hobs : (networkSystem 0).obsMatrix 1 *ᵥ x = 0 := by
        rw [← heq]
        ext ⟨q, j⟩
        have hq : q = 0 := Subsingleton.elim q 0
        subst hq
        simp [Matrix.mulVec, dotProduct]
      ext j
      simpa using congrFun hobs (0, j)
    · intro hCx
      refine ⟨0, fun _ ↦ zero_mem_sparseVectors 4 1, ?_⟩
      ext ⟨q, j⟩
      have hq : q = 0 := Subsingleton.elim q 0
      subst hq
      simpa using (congrFun hCx j).symm
  have hV2 : (networkSystem 0).weaklySparseApprox 1 2 =
      (networkSystem 0).weaklySparseUnobsSet 1 := by
    refine Set.Subset.antisymm ?_ ((networkSystem 0).weaklySparseUnobsSet_subset_weaklySparseApprox
      1 2)
    intro x hx
    rw [← (networkSystem 0).weaklySparseStep_weaklySparseApprox 1 1,
      LinearSystem.mem_weaklySparseStep_iff, hV1] at hx
    rcases hx with ⟨hx13, u, hu, _, hAB⟩
    rw [networkSystem_zero_weaklySparseUnobsSet_one]
    by_contra hx_not
    refine networkSystem_zero_not_exists_one_sparse_step ⟨hx13, hx_not⟩ ⟨u, hu, ?_⟩
    rwa [networkSystem_zero_ker_C]
  have hV3 : (networkSystem 0).weaklySparseApprox 1 3 =
      (networkSystem 0).weaklySparseUnobsSet 1 :=
    Set.Subset.antisymm
      (((networkSystem 0).antitone_weaklySparseApprox 1 (by decide : 2 ≤ 3)).trans_eq hV2)
      ((networkSystem 0).weaklySparseUnobsSet_subset_weaklySparseApprox 1 3)
  have hle : (networkSystem 0).weakSparseObsIndex 1 ≤ 2 :=
    (networkSystem 0).weakSparseObsIndex_le (hV2.trans hV3.symm)
  have hne0 : (networkSystem 0).weakSparseObsIndex 1 ≠ 0 := by
    intro h0
    have hspec := ((networkSystem 0).weakSparseObsIndex_spec 1).1
    rw [h0, (networkSystem 0).weaklySparseApprox_zero 1, hV1] at hspec
    have hmem : (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) ∈ (Set.univ : Set (Fin 4 → ℝ)) :=
      Set.mem_univ _
    rw [hspec, SetLike.mem_coe, mem_coordSubspace_iff] at hmem
    have hbad := hmem 0 (by decide)
    simp at hbad
  have hne1 : (networkSystem 0).weakSparseObsIndex 1 ≠ 1 := by
    intro h1
    have hspec := ((networkSystem 0).weakSparseObsIndex_spec 1).1
    rw [h1, hV1, hV2, networkSystem_zero_weaklySparseUnobsSet_one] at hspec
    let v : Fin 4 → ℝ := Pi.single 1 (1 : ℝ) + Pi.single 3 (1 : ℝ)
    have hv13 : v ∈ (coordSubspace ({1, 3} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) := by
      rw [SetLike.mem_coe, mem_coordSubspace_iff]
      intro i hi
      fin_cases i <;> simp [v] at hi ⊢
    have hv_union : v ∈ (coordSubspace ({1} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) ∪
        (coordSubspace ({3} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) := hspec ▸ hv13
    rcases hv_union with hv1 | hv3
    · have hbad := mem_coordSubspace_iff.mp hv1 3 (by decide)
      simp [v] at hbad
    · have hbad := mem_coordSubspace_iff.mp hv3 1 (by decide)
      simp [v] at hbad
  omega

/-- At `α = 0`, the weakly `2`-sparse unobservable set `V(2)` equals the coordinate plane
`⟨{1, 3}⟩`. -/
theorem networkSystem_zero_weaklySparseUnobsSet_two :
    (networkSystem 0).weaklySparseUnobsSet 2 =
      (coordSubspace ({1, 3} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) := by
  refine Set.Subset.antisymm
    (networkSystem_zero_weaklySparseUnobsSet_subset_coordSubspace_one_three 2) ?_
  intro x hx
  obtain ⟨hneg, _⟩ := networkSystem_zero_exists_two_sparse_step hx
  have hCx : (networkSystem 0).C *ᵥ x = 0 := by
    rwa [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker, networkSystem_zero_ker_C]
  exact mem_weaklySparseUnobsSet_of_ker_C_of_neg_mem 0 hCx hneg

/-- Action of `(networkSystem α).B` on the `2`-sparse vector `e_1 + e_4` (`Pi.single 0 1 +
Pi.single 3 1`) produces `e_2 - e_4` (`Pi.single 1 1 - Pi.single 3 1`). -/
theorem networkSystem_B_mulVec_single_zero_add_three (α : ℝ) :
    (networkSystem α).B *ᵥ (Pi.single 0 (1 : ℝ) + Pi.single 3 (1 : ℝ)) =
      Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ) := by
  rw [networkSystem_B_mulVec]
  ext i; fin_cases i <;> simp

/-- The state `Pi.single 1 1 - Pi.single 3 1` is nonzero in `ℝ^4`. -/
theorem networkSystem_single_one_sub_three_ne_zero :
    (Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ) : Fin 4 → ℝ) ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp at h1

/-- For every `α`, `Pi.single 1 1 - Pi.single 3 1` belongs to the horizon-`1` strongly `2`-sparse
reachable approximation `T_1(2)`. -/
theorem networkSystem_mem_stronglySparseApprox_two_one (α : ℝ) :
    (Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)) ∈ (networkSystem α).stronglySparseApprox 2 1 := by
  rw [(networkSystem α).stronglySparseApprox_one 2]
  refine ⟨Pi.single 0 (1 : ℝ) + Pi.single 3 (1 : ℝ), ⟨by simp, ?_⟩,
    networkSystem_B_mulVec_single_zero_add_three α⟩
  refine mem_sparseVectors_iff.mpr ⟨{0, 3}, by decide, ?_⟩
  rw [mem_coordSubspace_iff]
  intro i hi
  fin_cases i <;> simp at hi ⊢

/-- At `α = 0`, `Pi.single 1 1 - Pi.single 3 1` is strongly `2`-sparse reachable. -/
theorem networkSystem_zero_mem_stronglySparseReachSet_two :
    (Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)) ∈
      (networkSystem 0).stronglySparseReachSet 2 := by
  rw [← (networkSystem 0).iUnion_stronglySparseApprox_eq 2]
  exact Set.mem_iUnion.mpr ⟨1, networkSystem_mem_stronglySparseApprox_two_one 0⟩

/-- At `α = 0`, `Pi.single 1 1 - Pi.single 3 1` lies in `T(2) ∩ V(2)`. -/
theorem networkSystem_zero_mem_stronglySparseReachSet_inter_weaklySparseUnobsSet :
    (Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)) ∈
      (networkSystem 0).stronglySparseReachSet 2 ∩ (networkSystem 0).weaklySparseUnobsSet 2 := by
  refine ⟨networkSystem_zero_mem_stronglySparseReachSet_two, ?_⟩
  rw [networkSystem_zero_weaklySparseUnobsSet_two, SetLike.mem_coe, mem_coordSubspace_iff]
  intro i hi
  fin_cases i <;> simp at hi ⊢

/-- `networkSystem 0` is not left `1`-sparse invertible. -/
theorem networkSystem_zero_not_isLeftSparseInvertible_one :
    ¬ (networkSystem 0).IsLeftSparseInvertible 1 := by
  intro hinv
  obtain ⟨hinter, _⟩ := ((networkSystem 0).isLeftSparseInvertible_iff_geom_arrangements 1).mp hinv
  change (networkSystem 0).stronglySparseReachSet 2 ∩
    (networkSystem 0).weaklySparseUnobsSet 2 = {0} at hinter
  have hmem := networkSystem_zero_mem_stronglySparseReachSet_inter_weaklySparseUnobsSet
  rw [hinter, Set.mem_singleton_iff] at hmem
  exact networkSystem_single_one_sub_three_ne_zero hmem

/-! ### Rank-based characterization and inherent delay at `α = 1` -/

/-- Explicit `3 × 4` matrix formula for `C_1 B` on `networkSystem 1`. -/
theorem networkSystem_one_C_mul_B :
    (networkSystem 1).C * (networkSystem 1).B =
      Matrix.of ![![-1, 0, 0, 1], ![1, -1, 0, 0], ![0, 1, -1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- For every `2`-sparse support `S₀ ∈ Δ_2`, the column-restricted matrix `(C_1 B)_{S₀}` has
trivial kernel. -/
theorem networkSystem_one_ker_CB_colSubmatrix :
    ∀ S₀ ∈ sparseSupports 4 2,
      LinearMap.ker (colSubmatrix ((networkSystem 1).C * (networkSystem 1).B) S₀).mulVecLin =
        ⊥ := by
  intro S₀ hS₀
  rw [Submodule.eq_bot_iff]
  intro w hw
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    colSubmatrix_mulVec_eq_mulVec_coordExtend, ← Matrix.mulVec_mulVec,
    networkSystem_C_mulVec, networkSystem_B_mulVec] at hw
  let u : Fin 4 → ℝ := coordExtend S₀ w
  have h0 : -u 0 + u 3 = 0 := by simpa [u] using congrFun hw 0
  have h1 : u 0 - u 1 = 0 := by simpa [u] using congrFun hw 1
  have h2 : u 1 - u 2 = 0 := by simpa [u] using congrFun hw 2
  have hall_eq : ∀ j : Fin 4, u j = u 0 := by
    intro j; fin_cases j <;> dsimp <;> linarith
  have hu0 : u 0 = 0 := by
    by_contra hne
    have huniv : S₀ = Finset.univ := by
      ext j
      simp only [Finset.mem_univ, iff_true]
      by_contra hj
      have hzero : u j = 0 := coordExtend_apply_of_notMem S₀ w hj
      exact hne ((hall_eq j).symm.trans hzero)
    have hcard_le := mem_sparseSupports_iff.mp hS₀
    simp [huniv] at hcard_le
  have hu_zero : coordExtend S₀ w = 0 := by
    ext j; exact (hall_eq j).trans hu0
  exact coordExtend_eq_zero_iff.mp hu_zero

/-- For every `2`-sparse support `S₀ ∈ Δ_2`, `(C_1 B)_{S₀}` has full column rank `|S₀|`. -/
theorem networkSystem_one_rank_CB_colSubmatrix :
    ∀ S₀ ∈ sparseSupports 4 2,
      (colSubmatrix ((networkSystem 1).C * (networkSystem 1).B) S₀).rank = S₀.card := by
  intro S₀ hS₀
  let M := colSubmatrix ((networkSystem 1).C * (networkSystem 1).B) S₀
  have hrn := M.mulVecLin.finrank_range_add_finrank_ker
  have hker0 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 :=
    Submodule.finrank_eq_zero.mpr (networkSystem_one_ker_CB_colSubmatrix S₀ hS₀)
  rw [hker0, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
  exact hrn

/-- Because `D = 0`, the horizon-`1` Markov response matrix of `networkSystem α` is identically
zero. -/
theorem networkSystem_respMatrix_one (α : ℝ) :
    (networkSystem α).respMatrix 1 = 0 := by
  ext ⟨q, j⟩ ⟨r, l⟩
  have hq : q = 0 := Subsingleton.elim q 0
  have hr : r = 0 := Subsingleton.elim r 0
  subst hq; subst hr
  simp

/-- Because `D = 0`, any horizon-`1` support-restricted response submatrix of `networkSystem α` is
identically zero. -/
theorem networkSystem_respSubmatrix_one (α : ℝ) (S : Fin 1 → Finset (Fin 4)) :
    (networkSystem α).respSubmatrix S = 0 := by
  ext q r
  rw [LinearSystem.respSubmatrix_apply, networkSystem_respMatrix_one]
  rfl

/-- For any two-step support tuple `S = (S_0, S_1)`, the rank increment
`rank Γ_S - rank Γ_{σ(S)}` on `networkSystem 1` equals `rank (C_1 B)_{S_0}`. -/
theorem networkSystem_one_rank_respSubmatrix_two_sub (S : Fin 2 → Finset (Fin 4)) :
    ((networkSystem 1).respSubmatrix S).rank -
        ((networkSystem 1).respSubmatrix (tupleShift S)).rank =
      (colSubmatrix ((networkSystem 1).C * (networkSystem 1).B) (S 0)).rank := by
  have hformula := (networkSystem 1).rank_respSubmatrix_eq_card_sub_finrank_add S
  set K₀ := Submodule.comap
    (LinearMap.prod
      (colSubmatrix (networkSystem 1).D (S 0)).mulVecLin
      (((networkSystem 1).obsMatrix 1 * colSubmatrix (networkSystem 1).B (S 0)).mulVecLin))
    (Submodule.prod ⊥
      (LinearMap.range ((networkSystem 1).respSubmatrix (tupleShift S)).mulVecLin))
  rw [networkSystem_respSubmatrix_one 1 (tupleShift S), Matrix.rank_zero, add_zero] at hformula
  rw [networkSystem_respSubmatrix_one 1 (tupleShift S), Matrix.rank_zero, Nat.sub_zero, hformula]
  set M := colSubmatrix ((networkSystem 1).C * (networkSystem 1).B) (S 0)
  have hK₀_eq : K₀ = LinearMap.ker M.mulVecLin := by
    ext v
    rw [Submodule.mem_comap, LinearMap.prod_apply, Submodule.mem_prod, Submodule.mem_bot,
      LinearMap.mem_range, LinearMap.mem_ker]
    dsimp only [Function.prod]
    simp only [Matrix.mulVecLin_apply, networkSystem_respSubmatrix_one, Matrix.zero_mulVec,
      exists_const]
    have hD0 : colSubmatrix (networkSystem 1).D (S 0) *ᵥ v = 0 := by
      ext j; simp [Matrix.mulVec, dotProduct]
    rw [and_iff_right hD0]
    constructor
    · intro hOB
      ext j
      have hj := congrFun hOB.symm (0, j)
      rw [← Matrix.mulVec_mulVec, LinearSystem.obsMatrix_mulVec_apply, Fin.val_zero, pow_zero,
        Matrix.mul_one, colSubmatrix_mulVec_eq_mulVec_coordExtend] at hj
      dsimp only [M]
      rwa [colSubmatrix_mulVec_eq_mulVec_coordExtend, ← Matrix.mulVec_mulVec]
    · intro hCB
      refine Eq.symm ?_
      ext ⟨q, j⟩
      have hq : q = 0 := Subsingleton.elim q 0
      subst hq
      have hj := congrFun hCB j
      dsimp only [M] at hj
      rw [colSubmatrix_mulVec_eq_mulVec_coordExtend, ← Matrix.mulVec_mulVec] at hj
      rwa [← Matrix.mulVec_mulVec, LinearSystem.obsMatrix_mulVec_apply, Fin.val_zero, pow_zero,
        Matrix.mul_one, colSubmatrix_mulVec_eq_mulVec_coordExtend]
  have hrn := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
  change M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = (S 0).card at hrn
  rw [hK₀_eq]
  omega

/-- `networkSystem 1` is left `1`-sparse invertible with finite delay `1`. -/
theorem networkSystem_one_isSparseInvertibleWithDelay_one :
    (networkSystem 1).IsSparseInvertibleWithDelay 1 1 := by
  rw [LinearSystem.isSparseInvertibleWithDelay_iff]
  intro S hS
  rw [networkSystem_one_rank_respSubmatrix_two_sub S]
  exact networkSystem_one_rank_CB_colSubmatrix (S 0) (hS 0)

/-- `networkSystem 1` is left `1`-sparse invertible. -/
theorem networkSystem_one_isLeftSparseInvertible_one :
    (networkSystem 1).IsLeftSparseInvertible 1 :=
  networkSystem_one_isSparseInvertibleWithDelay_one.isLeftSparseInvertible

/-- `networkSystem 1` is not `1`-sparse invertible with delay `0` since `D = 0`. -/
theorem networkSystem_one_not_delay_zero :
    ¬ (networkSystem 1).IsSparseInvertibleWithDelay 1 0 := by
  rw [LinearSystem.isSparseInvertibleWithDelay_iff]
  intro h
  let S : Fin 1 → Finset (Fin 4) := fun _ ↦ {0}
  have hS : ∀ i, S i ∈ sparseSupports 4 (2 * 1) := fun _ ↦ by decide
  have hrank := h S hS
  rw [networkSystem_respSubmatrix_one 1 S, Matrix.rank_zero] at hrank
  simp [S] at hrank

/-- The inherent `1`-sparse delay `d_1` of `networkSystem 1` equals `1`. -/
theorem networkSystem_one_inherentSparseDelay_one :
    (networkSystem 1).inherentSparseDelay 1 = 1 := by
  have hle : (networkSystem 1).inherentSparseDelay 1 ≤ 1 :=
    (networkSystem 1).inherentSparseDelay_le networkSystem_one_isSparseInvertibleWithDelay_one
  have hspec :=
    (networkSystem 1).inherentSparseDelay_spec networkSystem_one_isLeftSparseInvertible_one
  rcases Nat.eq_zero_or_pos ((networkSystem 1).inherentSparseDelay 1) with h0 | hpos
  · rw [h0] at hspec
    exact absurd hspec networkSystem_one_not_delay_zero
  · omega

/-- At `α = 1`, `C_1 x = 0` holds if and only if `x 0 = 0`, `x 1 = 0`, and `x 2 = 0`. -/
theorem networkSystem_one_C_mulVec_eq_zero_iff {x : Fin 4 → ℝ} :
    (networkSystem 1).C *ᵥ x = 0 ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  rw [networkSystem_C_mulVec, one_mul]
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1, by simpa using congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩
    ext i; fin_cases i <;> simp [h0, h1, h2]

/-- At `α = 1`, the horizon-`1` classical weakly unobservable subspace equals `⟨{3}⟩`. -/
theorem networkSystem_one_weaklyUnobsHorizon_one :
    (networkSystem 1).weaklyUnobsHorizon 1 = coordSubspace ({3} : Finset (Fin 4)) := by
  ext x
  rw [LinearSystem.mem_weaklyUnobsHorizon_iff, networkSystem_respMatrix_one,
    LinearMap.mem_range, mem_coordSubspace_iff]
  simp only [Matrix.mulVecLin_apply, Matrix.zero_mulVec, exists_const, eq_comm]
  constructor
  · intro hobs i hi
    have hCx : (networkSystem 1).C *ᵥ x = 0 := by
      ext j; simpa using congrFun hobs (0, j)
    obtain ⟨h0, h1, h2⟩ := networkSystem_one_C_mulVec_eq_zero_iff.mp hCx
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact absurd (by decide : (3 : Fin 4) ∈ ({3} : Finset (Fin 4))) hi
  · intro hx
    have hCx : (networkSystem 1).C *ᵥ x = 0 :=
      networkSystem_one_C_mulVec_eq_zero_iff.mpr
        ⟨hx 0 (by decide), hx 1 (by decide), hx 2 (by decide)⟩
    ext ⟨q, j⟩
    have hq : q = 0 := Subsingleton.elim q 0
    subst hq
    simpa using congrFun hCx j

/-- At `α = 1`, for every `s ≥ 1` and horizon `k ≥ 1`, `V_k(s) = ⟨{3}⟩`. -/
theorem networkSystem_one_weaklySparseApprox_pos {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (networkSystem 1).weaklySparseApprox s k =
      (coordSubspace ({3} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) := by
  have hsub3 : (coordSubspace ({3} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) ⊆
      (networkSystem 1).weaklySparseUnobsSet s := by
    intro x hx
    have hCx : (networkSystem 1).C *ᵥ x = 0 :=
      networkSystem_one_C_mulVec_eq_zero_iff.mpr
        ⟨mem_coordSubspace_iff.mp hx 0 (by decide),
         mem_coordSubspace_iff.mp hx 1 (by decide),
         mem_coordSubspace_iff.mp hx 2 (by decide)⟩
    have hneg : -x ∈ sparseVectors 4 s :=
      mem_sparseVectors_iff.mpr
        ⟨{3}, mem_sparseSupports_iff.mpr (by simpa using hs), Submodule.neg_mem _ hx⟩
    exact mem_weaklySparseUnobsSet_of_ker_C_of_neg_mem 1 hCx hneg
  refine Set.Subset.antisymm ?_
    (hsub3.trans ((networkSystem 1).weaklySparseUnobsSet_subset_weaklySparseApprox s k))
  intro x hx
  have hx1 := (networkSystem 1).antitone_weaklySparseApprox s hk hx
  obtain ⟨w, _, heq⟩ := (networkSystem 1).mem_weaklySparseApprox_iff.mp hx1
  rw [networkSystem_respMatrix_one, Matrix.zero_mulVec] at heq
  rw [SetLike.mem_coe, ← networkSystem_one_weaklyUnobsHorizon_one,
    LinearSystem.mem_weaklyUnobsHorizon_iff, LinearMap.mem_range]
  exact ⟨0, by simp [heq.symm]⟩

/-- At `α = 1`, the weakly `2`-sparse unobservable set `V(2)` equals the fourth-node line
`⟨{3}⟩`. -/
theorem networkSystem_one_weaklySparseUnobsSet_two :
    (networkSystem 1).weaklySparseUnobsSet 2 =
      (coordSubspace ({3} : Finset (Fin 4)) : Set (Fin 4 → ℝ)) := by
  have h12 : (networkSystem 1).weaklySparseApprox 2 1 =
      (networkSystem 1).weaklySparseApprox 2 2 := by
    rw [networkSystem_one_weaklySparseApprox_pos (by decide) le_rfl,
      networkSystem_one_weaklySparseApprox_pos (by decide) (by decide)]
  rw [← (networkSystem 1).weaklySparseApprox_eq_weaklySparseUnobsSet_of_eq_succ h12,
    networkSystem_one_weaklySparseApprox_pos (by decide) le_rfl]

/-- At `α = 1`, the weak `2`-sparse observability index `ν_2` equals `1`. -/
theorem networkSystem_one_weakSparseObsIndex_two :
    (networkSystem 1).weakSparseObsIndex 2 = 1 := by
  have h12 : (networkSystem 1).weaklySparseApprox 2 1 =
      (networkSystem 1).weaklySparseApprox 2 2 := by
    rw [networkSystem_one_weaklySparseApprox_pos (by decide) le_rfl,
      networkSystem_one_weaklySparseApprox_pos (by decide) (by decide)]
  have hle : (networkSystem 1).weakSparseObsIndex 2 ≤ 1 :=
    (networkSystem 1).weakSparseObsIndex_le h12
  have hne0 : (networkSystem 1).weakSparseObsIndex 2 ≠ 0 := by
    intro h0
    have hspec := ((networkSystem 1).weakSparseObsIndex_spec 2).1
    rw [h0, (networkSystem 1).weaklySparseApprox_zero 2,
      networkSystem_one_weaklySparseApprox_pos (by decide) le_rfl] at hspec
    have hmem : (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) ∈ (Set.univ : Set (Fin 4 → ℝ)) :=
      Set.mem_univ _
    rw [hspec, SetLike.mem_coe, mem_coordSubspace_iff] at hmem
    have hbad := hmem 0 (by decide)
    simp at hbad
  omega

/-- On `networkSystem 1`, the inherent `1`-sparse delay `d_1` attains the upper bound `ν_2 = 1`. -/
theorem networkSystem_one_inherentSparseDelay_eq_weakSparseObsIndex :
    (networkSystem 1).inherentSparseDelay 1 = (networkSystem 1).weakSparseObsIndex 2 := by
  rw [networkSystem_one_inherentSparseDelay_one, networkSystem_one_weakSparseObsIndex_two]

/-! ### Strongly reachable arrangement finiteness and zero-dynamics witness -/

/-- Every vector in `stronglySparseApprox s k` of `networkSystem α` lies in the zero-sum
hyperplane `∑ i, x i = 0`. -/
theorem networkSystem_sum_eq_zero_of_mem_stronglySparseApprox (α : ℝ) {s k : ℕ} {x : Fin 4 → ℝ}
    (hx : x ∈ (networkSystem α).stronglySparseApprox s k) :
    ∑ i : Fin 4, x i = 0 := by
  induction k generalizing x with
  | zero =>
    rw [(networkSystem α).stronglySparseApprox_zero s, Set.mem_singleton_iff] at hx
    subst hx
    simp
  | succ k ih =>
    rw [(networkSystem α).stronglySparseApprox_succ s k,
      LinearSystem.mem_stronglySparseStep_iff] at hx
    obtain ⟨y, hy, u, _, _, rfl⟩ := hx
    rw [Finset.sum_congr rfl fun i _ ↦ Pi.add_apply _ _ i, Finset.sum_add_distrib,
      networkSystem_sum_A_mulVec, ih hy, networkSystem_sum_B_mulVec, add_zero]

/-- Every vector in `stronglySparseReachSet s` of `networkSystem α` has coordinate sum zero. -/
theorem networkSystem_sum_eq_zero_of_mem_stronglySparseReachSet (α : ℝ) {s : ℕ} {x : Fin 4 → ℝ}
    (hx : x ∈ (networkSystem α).stronglySparseReachSet s) :
    ∑ i : Fin 4, x i = 0 := by
  rw [← (networkSystem α).iUnion_stronglySparseApprox_eq s, Set.mem_iUnion] at hx
  obtain ⟨k, hxk⟩ := hx
  exact networkSystem_sum_eq_zero_of_mem_stronglySparseApprox α hxk

/-- On `networkSystem 1`, the strongly `s`-sparse reachable approximations stabilize in one step:
`T_1(s) = T_2(s)` for every `s`. -/
theorem networkSystem_one_stronglySparseApprox_one_eq_two (s : ℕ) :
    (networkSystem 1).stronglySparseApprox s 1 = (networkSystem 1).stronglySparseApprox s 2 := by
  refine Set.Subset.antisymm ((networkSystem 1).monotone_stronglySparseApprox s (by decide)) ?_
  intro y hy
  rw [(networkSystem 1).stronglySparseApprox_succ s 1,
    LinearSystem.mem_stronglySparseStep_iff] at hy
  obtain ⟨x, hx, u, hu, hCD, rfl⟩ := hy
  rw [networkSystem_D, Matrix.zero_mulVec, add_zero] at hCD
  obtain ⟨hx0, hx1, hx2⟩ := networkSystem_one_C_mulVec_eq_zero_iff.mp hCD
  have hsum := networkSystem_sum_eq_zero_of_mem_stronglySparseApprox 1 hx
  rw [Fin.sum_univ_four, hx0, hx1, hx2] at hsum
  have hx3 : x 3 = 0 := by linarith
  have hx_zero : x = 0 := by
    ext i; fin_cases i <;> assumption
  rw [hx_zero, Matrix.mulVec_zero, zero_add, (networkSystem 1).stronglySparseApprox_one s]
  exact ⟨u, ⟨by simp, hu⟩, rfl⟩

/-- On `networkSystem 1`, `T(2)` is a finite subspace arrangement in `ℝ^4`. -/
theorem networkSystem_one_isFiniteSubspaceArrangement_stronglySparseReachSet :
    IsFiniteSubspaceArrangement ((networkSystem 1).stronglySparseReachSet 2) := by
  have h12 := networkSystem_one_stronglySparseApprox_one_eq_two 2
  have hreach := (networkSystem 1).stronglySparseApprox_eq_stronglySparseReachSet_of_eq_succ h12
  exact ((networkSystem 1).isFiniteSubspaceArrangement_stronglySparseReachSet_iff 2).mpr
    ⟨1, h12, h12.symm.trans hreach⟩

/-- On `networkSystem 1`, the strong `2`-sparse reachability index `τ_2` equals `1`. -/
theorem networkSystem_one_strongSparseReachIndex_two :
    (networkSystem 1).strongSparseReachIndex 2 = 1 := by
  have h12 := networkSystem_one_stronglySparseApprox_one_eq_two 2
  have hle : (networkSystem 1).strongSparseReachIndex 2 ≤ 1 :=
    (networkSystem 1).strongSparseReachIndex_le h12
  have hne0 : (networkSystem 1).strongSparseReachIndex 2 ≠ 0 := by
    intro h0
    have hspec :=
      ((networkSystem 1).strongSparseReachIndex_spec
        networkSystem_one_isFiniteSubspaceArrangement_stronglySparseReachSet).1
    rw [h0, (networkSystem 1).stronglySparseApprox_zero 2] at hspec
    have hmem := networkSystem_mem_stronglySparseApprox_two_one 1
    rw [← hspec, Set.mem_singleton_iff] at hmem
    exact networkSystem_single_one_sub_three_ne_zero hmem
  omega

private theorem mem_stronglySparseApprox_two_one_of_zero_C_zero_sum {x : Fin 4 → ℝ}
    (hCx : (networkSystem 0).C *ᵥ x = 0) (hsum : ∑ i : Fin 4, x i = 0) :
    x ∈ (networkSystem 0).stronglySparseApprox 2 1 := by
  obtain ⟨hx0, hx2⟩ := networkSystem_zero_C_mulVec_eq_zero_iff.mp hCx
  rw [Fin.sum_univ_four, hx0, hx2] at hsum
  have hx3 : x 3 = -x 1 := by linarith
  have hx_eq : x = x 1 • (Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)) := by
    ext i; fin_cases i <;> simp [hx0, hx2, hx3]
  rw [hx_eq, (networkSystem 0).stronglySparseApprox_one 2]
  refine ⟨x 1 • (Pi.single 0 (1 : ℝ) + Pi.single 3 (1 : ℝ)), ⟨by simp, ?_⟩, ?_⟩
  · refine smul_mem_sparseVectors (x 1) (mem_sparseVectors_iff.mpr ⟨{0, 3}, by decide, ?_⟩)
    rw [mem_coordSubspace_iff]
    intro i hi
    fin_cases i <;> simp at hi ⊢
  · dsimp only
    rw [Matrix.mulVec_smul, networkSystem_B_mulVec_single_zero_add_three]

/-- On `networkSystem 0`, the strongly `2`-sparse reachable approximations stabilize at step `2`:
`T_2(2) = T_3(2)`. -/
theorem networkSystem_zero_stronglySparseApprox_two_eq_three :
    (networkSystem 0).stronglySparseApprox 2 2 = (networkSystem 0).stronglySparseApprox 2 3 := by
  refine Set.Subset.antisymm ((networkSystem 0).monotone_stronglySparseApprox 2 (by decide)) ?_
  intro y hy
  rw [(networkSystem 0).stronglySparseApprox_succ 2 2,
    LinearSystem.mem_stronglySparseStep_iff] at hy
  obtain ⟨x, hx2, u, hu, hCD, rfl⟩ := hy
  have hCx : (networkSystem 0).C *ᵥ x = 0 := by
    simpa using hCD
  have hx1 : x ∈ (networkSystem 0).stronglySparseApprox 2 1 :=
    mem_stronglySparseApprox_two_one_of_zero_C_zero_sum hCx
      (networkSystem_sum_eq_zero_of_mem_stronglySparseApprox 0 hx2)
  rw [(networkSystem 0).stronglySparseApprox_succ 2 1, LinearSystem.mem_stronglySparseStep_iff]
  exact ⟨x, hx1, u, hu, hCD, rfl⟩

/-- On `networkSystem 0`, `T(2)` is a finite subspace arrangement in `ℝ^4`. -/
theorem networkSystem_zero_isFiniteSubspaceArrangement_stronglySparseReachSet :
    IsFiniteSubspaceArrangement ((networkSystem 0).stronglySparseReachSet 2) := by
  have h23 := networkSystem_zero_stronglySparseApprox_two_eq_three
  have hreach := (networkSystem 0).stronglySparseApprox_eq_stronglySparseReachSet_of_eq_succ h23
  exact ((networkSystem 0).isFiniteSubspaceArrangement_stronglySparseReachSet_iff 2).mpr
    ⟨2, h23, h23.symm.trans hreach⟩

/-- On `networkSystem 0`, the strong `2`-sparse reachability index `τ_2` equals `2`. -/
theorem networkSystem_zero_strongSparseReachIndex_two :
    (networkSystem 0).strongSparseReachIndex 2 = 2 := by
  have hle : (networkSystem 0).strongSparseReachIndex 2 ≤ 2 :=
    (networkSystem 0).strongSparseReachIndex_le networkSystem_zero_stronglySparseApprox_two_eq_three
  have hne0 : (networkSystem 0).strongSparseReachIndex 2 ≠ 0 := by
    intro h0
    have hspec :=
      ((networkSystem 0).strongSparseReachIndex_spec
        networkSystem_zero_isFiniteSubspaceArrangement_stronglySparseReachSet).1
    rw [h0, (networkSystem 0).stronglySparseApprox_zero 2] at hspec
    have hmem := networkSystem_mem_stronglySparseApprox_two_one 0
    rw [← hspec, Set.mem_singleton_iff] at hmem
    exact networkSystem_single_one_sub_three_ne_zero hmem
  have hne1 : (networkSystem 0).strongSparseReachIndex 2 ≠ 1 := by
    intro h1
    have hspec :=
      ((networkSystem 0).strongSparseReachIndex_spec
        networkSystem_zero_isFiniteSubspaceArrangement_stronglySparseReachSet).1
    rw [h1] at hspec
    let x₀ : Fin 4 → ℝ := Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)
    let u₁ : Fin 4 → ℝ := ![0, 2, 0, 5]
    have hu₁_sp : u₁ ∈ sparseVectors 4 2 := by
      refine mem_sparseVectors_iff.mpr ⟨{1, 3}, by decide, ?_⟩
      rw [mem_coordSubspace_iff]
      intro i hi
      fin_cases i <;> simp [u₁] at hi ⊢
    have hy2 : (networkSystem 0).A *ᵥ x₀ + (networkSystem 0).B *ᵥ u₁ ∈
        (networkSystem 0).stronglySparseApprox 2 2 := by
      rw [(networkSystem 0).stronglySparseApprox_succ 2 1, LinearSystem.mem_stronglySparseStep_iff]
      refine ⟨x₀, networkSystem_mem_stronglySparseApprox_two_one 0, u₁, hu₁_sp, ?_, rfl⟩
      rw [networkSystem_D, Matrix.zero_mulVec, add_zero, networkSystem_zero_C_mulVec_eq_zero_iff]
      simp [x₀]
    rw [← hspec, (networkSystem 0).stronglySparseApprox_one 2] at hy2
    obtain ⟨v, ⟨_, hv_sp⟩, hv_eq⟩ := hy2
    dsimp only at hv_eq
    rw [networkSystem_B_mulVec, networkSystem_A_mulVec, networkSystem_B_mulVec] at hv_eq
    have hv0 : -v 0 + v 3 = 4 := by
      have h := congrFun hv_eq 0; simp [x₀, u₁] at h; linarith
    have hv1 : v 0 - v 1 = -2 := by
      have h := congrFun hv_eq 1; simp [x₀, u₁] at h; linarith
    have hv2 : v 1 - v 2 = 3 := by
      have h := congrFun hv_eq 2; simp [x₀, u₁] at h; linarith
    have hdistinct : ∀ i j : Fin 4, i ≠ j → ¬ (v i = 0 ∧ v j = 0) := by
      rintro i j hij ⟨hvi, hvj⟩
      fin_cases i <;> fin_cases j <;> simp at hij hvi hvj <;> linarith
    obtain ⟨S, hS, hvS⟩ := mem_sparseVectors_iff.mp hv_sp
    have hcard_compl : 2 ≤ (Finset.univ \ S).card := by
      have hcard_S := mem_sparseSupports_iff.mp hS
      have hsub := Finset.card_sdiff_of_subset (Finset.subset_univ S)
      simp only [Finset.card_univ, Fintype.card_fin] at hsub
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_compl
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hTcard
    have ha : a ∉ S := (Finset.mem_sdiff.mp (hTsub (Finset.mem_insert_self a {b}))).2
    have hb : b ∉ S := (Finset.mem_sdiff.mp (hTsub (by simp))).2
    exact hdistinct a b hab ⟨mem_coordSubspace_iff.mp hvS a ha, mem_coordSubspace_iff.mp hvS b hb⟩
  omega

/-- The support `{0, 2}` has cardinality at most `2`, hence belongs to `sparseSupports 4 2`. -/
theorem networkSystem_zero_spectral_support_mem :
    ({0, 2} : Finset (Fin 4)) ∈ sparseSupports 4 2 := by
  decide

/-- The `2`-sparse input `u₀ = e_3 - e_1` (`Pi.single 2 1 - Pi.single 0 1`) belongs to
`coordSubspace {0, 2}`. -/
theorem networkSystem_zero_spectral_input_mem_coordSubspace :
    (Pi.single 2 (1 : ℝ) - Pi.single 0 (1 : ℝ)) ∈
      coordSubspace ({0, 2} : Finset (Fin 4)) := by
  rw [mem_coordSubspace_iff]
  intro i hi
  fin_cases i <;> simp at hi ⊢

/-- Zero-dynamics state eigenvector equation `A x₀ + B u₀ = (-1) • x₀` on `networkSystem 0` for
`x₀ = e_2 - e_4` and `u₀ = e_3 - e_1`. -/
theorem networkSystem_zero_spectral_state_eq :
    (networkSystem 0).A *ᵥ (Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)) +
        (networkSystem 0).B *ᵥ (Pi.single 2 (1 : ℝ) - Pi.single 0 (1 : ℝ)) =
      (-1 : ℝ) • (Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)) := by
  rw [networkSystem_A_mulVec, networkSystem_B_mulVec]
  ext i; fin_cases i <;> simp

/-- Zero-dynamics output equation `C_0 x₀ + D u₀ = 0` on `networkSystem 0` for
`x₀ = e_2 - e_4` and `u₀ = e_3 - e_1`. -/
theorem networkSystem_zero_spectral_output_eq :
    (networkSystem 0).C *ᵥ (Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)) +
        (networkSystem 0).D *ᵥ (Pi.single 2 (1 : ℝ) - Pi.single 0 (1 : ℝ)) = 0 := by
  rw [networkSystem_D, Matrix.zero_mulVec, add_zero, networkSystem_zero_C_mulVec_eq_zero_iff]
  simp

/-- Complete spectral zero-dynamics witness at `z = -1` for `networkSystem 0` with nonzero state
`x₀ = Pi.single 1 1 - Pi.single 3 1 ∈ T(2)` and `2`-sparse input
`u₀ = Pi.single 2 1 - Pi.single 0 1 ∈ ⟨{0, 2}⟩`. -/
theorem networkSystem_zero_spectral_witness :
    let x₀ : Fin 4 → ℝ := Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)
    let u₀ : Fin 4 → ℝ := Pi.single 2 (1 : ℝ) - Pi.single 0 (1 : ℝ)
    x₀ ∈ (networkSystem 0).stronglySparseReachSet 2 ∧
      u₀ ∈ coordSubspace ({0, 2} : Finset (Fin 4)) ∧
      ({0, 2} : Finset (Fin 4)) ∈ sparseSupports 4 2 ∧
      (networkSystem 0).A *ᵥ x₀ + (networkSystem 0).B *ᵥ u₀ = (-1 : ℝ) • x₀ ∧
      (networkSystem 0).C *ᵥ x₀ + (networkSystem 0).D *ᵥ u₀ = 0 :=
  ⟨networkSystem_zero_mem_stronglySparseReachSet_two,
   networkSystem_zero_spectral_input_mem_coordSubspace,
   networkSystem_zero_spectral_support_mem,
   networkSystem_zero_spectral_state_eq,
   networkSystem_zero_spectral_output_eq⟩

/-- Complex Rosenbrock system pencil formulation of the `z = -1` zero-dynamics witness on
`networkSystem 0`. -/
theorem networkSystem_zero_rosenbrockMatrix_neg_one_mulVec :
    let x₀ : Fin 4 → ℂ := Complex.ofReal ∘ (Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ))
    let u₀ : Fin 4 → ℂ := Complex.ofReal ∘ (Pi.single 2 (1 : ℝ) - Pi.single 0 (1 : ℝ))
    (networkSystem 0).rosenbrockMatrix (-1 : ℂ) *ᵥ Sum.elim x₀ u₀ = 0 := by
  intro x₀ u₀
  rw [LinearSystem.rosenbrockMatrix_mulVec]
  ext (i | j)
  · fin_cases i <;> simp [x₀, u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · fin_cases j <;> simp [x₀, u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The line spanned by `Pi.single 1 1 - Pi.single 3 1` is contained in
`(networkSystem 0).stronglySparseReachSet 2`. -/
theorem networkSystem_zero_span_subset_stronglySparseReachSet_two :
    ((Submodule.span ℝ {Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)} :
        Submodule ℝ (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) ⊆
      (networkSystem 0).stronglySparseReachSet 2 := by
  intro x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  exact (networkSystem 0).smul_mem_stronglySparseReachSet c
    networkSystem_zero_mem_stronglySparseReachSet_two

private theorem map_ofReal_mulVec_comp {α β : Type*} [Fintype β] (M : Matrix α β ℝ) (z : β → ℝ) :
    M.map Complex.ofReal *ᵥ (Complex.ofReal ∘ z) = Complex.ofReal ∘ (M *ᵥ z) := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- For any subspace `V ≤ ℝ^4` containing `x₀ = e_2 - e_4` and any finite basis `Ψ` of `V`, there
exist nonzero coordinates `v₀` of `x₀` in `Ψ` and a `{0, 2}`-supported input `w₀` annihilating
`(networkSystem 0).basisSpectralMatrix Ψ (fun _ : Fin 1 ↦ {0, 2}) (-1)`. -/
theorem networkSystem_zero_basisSpectralMatrix_eq_13 {V : Submodule ℝ (Fin 4 → ℝ)}
    (hx₀ : (Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)) ∈ V) {ι : Type*} [Fintype ι]
    (Ψ : Module.Basis ι ℝ V) :
    ∃ (v₀ : ι → ℂ) (w₀ : (Σ _ : Fin 1, ({0, 2} : Finset (Fin 4))) → ℂ),
      v₀ ≠ 0 ∧
      (basisMatrix Ψ).map Complex.ofReal *ᵥ v₀ =
        Complex.ofReal ∘ (Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)) ∧
      (networkSystem 0).basisSpectralMatrix Ψ
        (fun _ : Fin 1 ↦ ({0, 2} : Finset (Fin 4))) (-1 : ℂ) *ᵥ Sum.elim v₀ w₀ = 0 := by
  let x₀ : Fin 4 → ℝ := Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)
  let u₀ : Fin 4 → ℝ := Pi.single 2 (1 : ℝ) - Pi.single 0 (1 : ℝ)
  let S : Fin 1 → Finset (Fin 4) := fun _ ↦ {0, 2}
  obtain ⟨c₀, hc₀⟩ := exists_basisMatrix_mulVec_of_mem Ψ hx₀
  let v₀ : ι → ℂ := Complex.ofReal ∘ c₀
  let w₀_real : (Σ k : Fin 1, S k) → ℝ := fun q ↦ u₀ q.2.1
  let w₀ : (Σ k : Fin 1, S k) → ℂ := Complex.ofReal ∘ w₀_real
  have hΨv₀ : (basisMatrix Ψ).map Complex.ofReal *ᵥ v₀ = Complex.ofReal ∘ x₀ := by
    rw [map_ofReal_mulVec_comp, hc₀]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have h1 := congrFun hΨv₀ 1
    rw [h0, Matrix.mulVec_zero] at h1
    simp [x₀] at h1
  have htuple : tupleExtend S w₀_real = fun r : Fin 1 × Fin 4 ↦ u₀ r.2 := by
    ext ⟨i, j⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    by_cases hj : j ∈ S 0
    · rw [tupleExtend_apply_of_mem S w₀_real hj]
    · rw [tupleExtend_apply_of_notMem S w₀_real hj]
      dsimp only [u₀]
      exact (mem_coordSubspace_iff.mp networkSystem_zero_spectral_input_mem_coordSubspace j hj).symm
  have hctrb : (networkSystem 0).ctrbSubmatrix S *ᵥ w₀_real = (networkSystem 0).B *ᵥ u₀ := by
    rw [(networkSystem 0).ctrbSubmatrix_mulVec_eq S w₀_real, htuple]
    ext r
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine ⟨v₀, w₀, hv₀_ne, hΨv₀, ?_⟩
  rw [(networkSystem 0).basisSpectralMatrix_mulVec Ψ S (-1 : ℂ) v₀ w₀, hΨv₀, pow_one,
    networkSystem_respSubmatrix_one 0 S]
  have hctrb_ℂ : ((networkSystem 0).ctrbSubmatrix S).map Complex.ofReal *ᵥ w₀ =
      Complex.ofReal ∘ ((networkSystem 0).B *ᵥ u₀) := by
    rw [map_ofReal_mulVec_comp, hctrb]
  have hobs_ℂ :
      ((networkSystem 0).obsMatrix 1).map Complex.ofReal *ᵥ (Complex.ofReal ∘ x₀) = 0 := by
    rw [map_ofReal_mulVec_comp]
    ext ⟨q, j⟩
    have hq : q = 0 := Subsingleton.elim q 0
    subst hq
    have hout := congrFun networkSystem_zero_spectral_output_eq j
    rw [networkSystem_D, Matrix.zero_mulVec, add_zero] at hout
    simpa [x₀] using hout
  rw [hctrb_ℂ, hobs_ℂ, zero_add]
  ext (i | q)
  · have hst : ((networkSystem 0).A *ᵥ x₀ + (networkSystem 0).B *ᵥ u₀) i = ((-1 : ℝ) • x₀) i :=
      congrFun networkSystem_zero_spectral_state_eq i
    simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hst
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, map_ofReal_mulVec_comp]
    simp only [Sum.elim_inl, Pi.add_apply, Function.comp_apply,
      neg_one_smul, sub_neg_eq_add, Pi.zero_apply]
    exact_mod_cast (by linarith :
      ((networkSystem 0).A *ᵥ x₀) i + x₀ i + ((networkSystem 0).B *ᵥ u₀) i = 0)
  · simp [dotProduct]

/-- Rank drop of `(networkSystem 0).basisSpectralMatrix Ψ (fun _ : Fin 1 ↦ {0, 2}) (-1)` below
`\mathrm{finrank}\, V + |{0, 2}|` whenever `e_2 - e_4 ∈ V`. -/
theorem networkSystem_zero_basisSpectralMatrix_rank_lt {V : Submodule ℝ (Fin 4 → ℝ)}
    (hx₀ : (Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)) ∈ V) {ι : Type*} [Fintype ι]
    (Ψ : Module.Basis ι ℝ V) :
    ((networkSystem 0).basisSpectralMatrix Ψ
      (fun _ : Fin 1 ↦ ({0, 2} : Finset (Fin 4))) (-1 : ℂ)).rank <
      Module.finrank ℝ V +
        ∑ k : Fin 1, ((fun _ : Fin 1 ↦ ({0, 2} : Finset (Fin 4))) k).card := by
  classical
  let S : Fin 1 → Finset (Fin 4) := fun _ ↦ ({0, 2} : Finset (Fin 4))
  set M := (networkSystem 0).basisSpectralMatrix Ψ S (-1 : ℂ)
  obtain ⟨v₀, w₀, hv₀_ne, _, hker⟩ := networkSystem_zero_basisSpectralMatrix_eq_13 hx₀ Ψ
  let u : (ι ⊕ (Σ k : Fin 1, S k)) → ℂ := Sum.elim v₀ w₀
  have hu_ne : u ≠ 0 := fun hu0 ↦ hv₀_ne (funext fun j ↦ congrFun hu0 (Sum.inl j))
  have _ : Nontrivial (LinearMap.ker M.mulVecLin) :=
    ⟨⟨⟨u, by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply]⟩, 0, Subtype.coe_ne_coe.mp hu_ne⟩⟩
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker M.mulVecLin) := Module.finrank_pos
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, ← Module.finrank_eq_card_basis Ψ,
    Fintype.card_sigma] at hrn
  simp only [Fintype.card_coe, Fin.sum_univ_one, S] at hrn ⊢
  change M.rank + Module.finrank ℂ (LinearMap.ker M.mulVecLin) =
    Module.finrank ℝ V + ({0, 2} : Finset (Fin 4)).card at hrn
  omega

/-- Spectral proof that `networkSystem 0` is not left `1`-sparse invertible from any subspace
`V ⊆ T(2)` containing `e_2 - e_4` and any basis `Ψ` of `V`. -/
theorem networkSystem_zero_not_isLeftSparseInvertible_of_basisSpectralMatrix
    {V : Submodule ℝ (Fin 4 → ℝ)}
    (hV : (V : Set (Fin 4 → ℝ)) ⊆ (networkSystem 0).stronglySparseReachSet 2)
    (hx₀ : (Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)) ∈ V) {ι : Type*}
    (Ψ : Module.Basis ι ℝ V) :
    ¬ (networkSystem 0).IsLeftSparseInvertible 1 := by
  have _ : Finite ι := Module.Finite.finite_basis Ψ
  cases nonempty_fintype ι
  intro hinv
  have hrank := (networkSystem 0).basisSpectralMatrix_rank_eq_of_isLeftSparseInvertible
    hinv hV Ψ Nat.one_pos (fun _ : Fin 1 ↦ ({0, 2} : Finset (Fin 4)))
    (fun _ ↦ networkSystem_zero_spectral_support_mem) (-1 : ℂ)
  exact (networkSystem_zero_basisSpectralMatrix_rank_lt hx₀ Ψ).ne hrank

/-- Unconditional spectral deduction that `networkSystem 0` is not left `1`-sparse invertible. -/
theorem networkSystem_zero_not_isLeftSparseInvertible_one_spectral :
    ¬ (networkSystem 0).IsLeftSparseInvertible 1 := by
  let V : Submodule ℝ (Fin 4 → ℝ) :=
    Submodule.span ℝ {Pi.single 1 (1 : ℝ) - Pi.single 3 (1 : ℝ)}
  exact networkSystem_zero_not_isLeftSparseInvertible_of_basisSpectralMatrix
    networkSystem_zero_span_subset_stronglySparseReachSet_two
    (Submodule.subset_span (Set.mem_singleton _))
    (Module.finBasis ℝ V)

/-- Full basis-free reachability-horizon spectral rank equality on `networkSystem 1`. -/
theorem networkSystem_one_reachSpectralMatrix_rank :
    ∀ N ≤ (networkSystem 1).strongSparseReachIndex (2 * 1) +
        arrangementSize ((networkSystem 1).stronglySparseReachSet (2 * 1) ∩
          (networkSystem 1).weaklySparseUnobsSet (2 * 1)),
      ∀ M < N, ∀ S : Fin N → Finset (Fin 4), (∀ i, S i ∈ sparseSupports 4 (2 * 1)) →
        ∀ z : ℂ, ((networkSystem 1).reachSpectralMatrix M S z).rank =
          ∑ i : Fin N, (S i).card :=
  ((networkSystem 1).isLeftSparseInvertible_iff_reachSpectralMatrix_rank 1
    networkSystem_one_isFiniteSubspaceArrangement_stronglySparseReachSet).mp
    networkSystem_one_isLeftSparseInvertible_one

end Papers.arxiv_2403_20294
