module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Xiong, Jianzhou Liu, "The Role of
   Tensor-Generated Matrices in Analyzing Spin State Classicality and Tensor H-Eigenvalue
   Distributions", arXiv:2410.18592, https://arxiv.org/abs/2410.18592. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18592.Defs
public import Papers.arxiv_2410_18592.MatrixCriteria
public import Papers.arxiv_2410_18592.TensorMatrixBridge
public import Papers.arxiv_2410_18592.SpinStates

/-!
# `H`-Tensor Criteria and Spin-State Classicality Applications

This module formalizes the `H`-tensor criteria (Theorem 3, Lemma 2, Theorem 5, Corollary 2,
Theorem 6, Lemma 5, and Theorem 7) from Section 3 and the spin-`j` classicality criteria
(Theorem 8, Theorem 10, and Corollary 3, together with sharp counterexamples and repairs) from
Section 4 of Xiong and Liu, *The Role of Tensor-Generated Matrices in Analyzing Spin State
Classicality and Tensor H-Eigenvalue Distributions* (`arXiv:2410.18592`), all under standard Lean
axioms.

## Main declarations

* `theorem_3_isHTensor_of_hmat_conditions`: sufficient `H`-tensor criteria via the matrix
  dominance classes of Lemma 1 (Theorem 3).
* `isHTensor_of_isWeaklyIrreducible_diagDominant`, `isHTensor_of_isIrreducible_diagDominant`:
  weakly irreducible and irreducible diagonally dominant `H`-tensor criteria (Lemma 2).
* `theorem_5_weaklyIrreducible_and_isHTensor_of_tgm`,
  `corollary_2_isHTensor_of_isIrreducible_and_tgm_diagDominant`: transfer of irreducible diagonal
  dominance from the tensor-generated matrix (Theorem 5, Corollary 2).
* `theorem_6_isHTensor_of_irred_conditions`, `not_theorem_6_case2_literal`: irreducible
  `H`-tensor criteria (with repaired doubly diagonally dominant edge condition) and disproof of
  the literal doubly diagonally dominant case (Theorem 6).
* `isHTensor_of_isWeaklyChainedDiagDominantTensor`,
  `isNonsingularMTensor_of_isZTensor_nonneg_diag_isHTensor`,
  `isNonsingularMTensor_of_isWeaklyChainedDiagDominant_zTensor`,
  `theorem_7_weaklyChained_and_isHTensor_of_tgm`: weakly chained diagonally dominant tensors,
  nonsingular `M`-tensors, and transfer from the tensor-generated matrix (Lemma 5, Theorem 7).
* `isPositiveSemidefiniteTensor_of_even_sum_rankOne`,
  `isPositiveSemidefiniteTensor_of_isClassicalSpinState_even`, `theorem_8_spin_classicality`,
  `not_exists_spin_state_ge_two_hstand_isHMatrix`, `theorem_8_nonvacuity_spin_one`,
  `theorem_10_strongly_symmetric_spin_classicality`, `not_theorem_10_without_nonneg_diag`,
  `not_corollary_3_tgm_isHMatrix`, `not_corollary_3_tgm_copositive_spin_two`,
  `corollary_3_nonvacuity_spin_one`, `corollary_3_valid_of_isHierarchicallyDominatedNonneg`:
  spin-`j` classicality theorems, non-vacuity witnesses, and counterexamples (Section 4).
-/

public section

open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2410_18592

section Theorem3

variable {m : ℕ} {V R : Type*}

/-- Theorem 3: under the standing diagonal condition `s_{ii}(𝒜) ≤ ‖a_{i⋯i}‖`,
if the tensor-generated matrix satisfies any of the matrix `H`-matrix conditions of Lemma 1, then
`𝒜` is an `H`-tensor. -/
theorem theorem_3_isHTensor_of_hmat_conditions [Fintype V] [DecidableEq V] [Nontrivial V]
    [SeminormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hdiag : ∀ i : V, tgmWeight hm A i i ≤ ‖A (fun _ ↦ i)‖)
    (hcond : (tensorGeneratedMatrix hm A).IsStrictlyRowDiagDominant ∨
      IsStrictlyDoublyDiagDominant (tensorGeneratedMatrix hm A) ∨
      (∃ γ ∈ Set.Icc (0 : ℝ) 1,
        IsStrictlyGammaDiagDominant γ (tensorGeneratedMatrix hm A)) ∨
      (∃ γ ∈ Set.Icc (0 : ℝ) 1,
        IsStrictlyProdGammaDiagDominant γ (tensorGeneratedMatrix hm A)) ∨
      IsGenDiagDominant (tensorGeneratedMatrix hm A) ∨
      (∃ γ ∈ Set.Icc (0 : ℝ) 1,
        IsGenGammaDiagDominant γ (tensorGeneratedMatrix hm A)) ∨
      (∃ γ ∈ Set.Icc (0 : ℝ) 1,
        IsGenProdGammaDiagDominant γ (tensorGeneratedMatrix hm A))) :
    IsHTensor (by omega) A :=
  isHTensor_of_isHMatrix_tensorGeneratedMatrix hm hdiag (lemma_hmat hcond)

end Theorem3

section IrreducibleCriteria

variable {m : ℕ} {V R : Type*}

private lemma tgmWeight_self_le_diag_of_isDiagDominantTensor [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hdom : IsDiagDominantTensor (by omega) A) (i : V) :
    tgmWeight hm A i i ≤ ‖A (fun _ ↦ i)‖ := by
  have hi := (isDiagDominantTensor_iff (by omega)).mp hdom i
  rw [offDiagSliceSum_eq_tgmWeight_add_sum hm A i] at hi
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, tgmWeight hm A i j :=
    Finset.sum_nonneg fun j _ ↦ tgmWeight_nonneg hm A i j
  linarith

private lemma isRowDiagDominant_tgm_of_isDiagDominantTensor [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hdom : IsDiagDominantTensor (by omega) A) :
    (tensorGeneratedMatrix hm A).IsRowDiagDominant := by
  rw [Matrix.isRowDiagDominant_iff]
  intro i
  have hi := (isDiagDominantTensor_iff (by omega)).mp hdom i
  have hdiag := tgmWeight_self_le_diag_of_isDiagDominantTensor hm hdom i
  rw [offDiagSliceSum_eq_tgmWeight_add_sum hm A i] at hi
  rw [offDiagRowSum_tensorGeneratedMatrix, tensorGeneratedMatrix_apply_self,
    Real.norm_of_nonneg (sub_nonneg.mpr hdiag)]
  linarith

/-- Strong form of Lemma 2: every weakly irreducible diagonally dominant tensor
with strict diagonal dominance in at least one slice is an `H`-tensor. -/
theorem isHTensor_of_isWeaklyIrreducible_diagDominant [Fintype V] [DecidableEq V]
    [NormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hirr : A.IsWeaklyIrreducibleZero)
    (hdom : IsDiagDominantTensor (by omega) A)
    (hstrict : ∃ i : V, offDiagSliceSum (by omega) A i < ‖A (fun _ ↦ i)‖) :
    IsHTensor (by omega) A := by
  obtain ⟨i₀, hi₀⟩ := hstrict
  have _ : Nonempty V := ⟨i₀⟩
  have hdiag : ∀ i : V, tgmWeight hm A i i ≤ ‖A (fun _ ↦ i)‖ :=
    tgmWeight_self_le_diag_of_isDiagDominantTensor hm hdom
  have hirrM : (tensorGeneratedMatrix hm A).IsBlockIrreducible :=
    (isWeaklyIrreducibleZero_iff_isBlockIrreducible_tgm hm A).mp hirr
  have hdomM : (tensorGeneratedMatrix hm A).IsRowDiagDominant :=
    isRowDiagDominant_tgm_of_isDiagDominantTensor hm hdom
  have hstrictM : ∃ i : V,
      (tensorGeneratedMatrix hm A).offDiagRowSum i < ‖tensorGeneratedMatrix hm A i i‖ :=
    ⟨i₀, (strictDiagDomSet_eq_tgm hm hdiag i₀).mp (mem_strictDiagDomSet_iff (by omega) |>.mpr hi₀)⟩
  exact isHTensor_of_isHMatrix_tensorGeneratedMatrix hm hdiag
    (isHMatrix_of_isBlockIrreducible_diagDominant hirrM hdomM hstrictM)

/-- Lemma 2: every irreducible diagonally dominant tensor with strict diagonal
dominance in at least one slice is an `H`-tensor. -/
theorem isHTensor_of_isIrreducible_diagDominant [Fintype V] [DecidableEq V]
    [NormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hirr : A.IsIrreducible)
    (hdom : IsDiagDominantTensor (by omega) A)
    (hstrict : ∃ i : V, offDiagSliceSum (by omega) A i < ‖A (fun _ ↦ i)‖) :
    IsHTensor (by omega) A :=
  isHTensor_of_isWeaklyIrreducible_diagDominant hm (hirr.isWeaklyIrreducibleZero hm) hdom hstrict

/-- Theorem 5: under the standing diagonal condition `s_{ii}(𝒜) ≤ ‖a_{i⋯i}‖`,
if the tensor-generated matrix is irreducible diagonally dominant with strict inequality in at
least one row, then `𝒜` is weakly irreducible, diagonally dominant, and an `H`-tensor. -/
theorem theorem_5_weaklyIrreducible_and_isHTensor_of_tgm [Fintype V] [DecidableEq V]
    [NormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hdiag : ∀ i : V, tgmWeight hm A i i ≤ ‖A (fun _ ↦ i)‖)
    (hirr : (tensorGeneratedMatrix hm A).IsBlockIrreducible)
    (hdom : (tensorGeneratedMatrix hm A).IsRowDiagDominant)
    (hstrict : ∃ i : V,
      (tensorGeneratedMatrix hm A).offDiagRowSum i < ‖tensorGeneratedMatrix hm A i i‖) :
    A.IsWeaklyIrreducibleZero ∧ IsDiagDominantTensor (by omega) A ∧ IsHTensor (by omega) A := by
  have _ : Nonempty V := hirr.nonempty
  refine ⟨(isWeaklyIrreducibleZero_iff_isBlockIrreducible_tgm hm A).mpr hirr,
    isDiagDominantTensor_of_isRowDiagDominant_tgm hm hdiag hdom,
    isHTensor_of_isHMatrix_tensorGeneratedMatrix hm hdiag
      (isHMatrix_of_isBlockIrreducible_diagDominant hirr hdom hstrict)⟩

/-- Corollary 2: if `𝒜` is irreducible, satisfies `s_{ii}(𝒜) ≤ ‖a_{i⋯i}‖`, and its
tensor-generated matrix is row diagonally dominant with strict inequality in at least one row,
then `𝒜` is an `H`-tensor. -/
theorem corollary_2_isHTensor_of_isIrreducible_and_tgm_diagDominant [Fintype V] [DecidableEq V]
    [NormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hirr : A.IsIrreducible)
    (hdiag : ∀ i : V, tgmWeight hm A i i ≤ ‖A (fun _ ↦ i)‖)
    (hdom : (tensorGeneratedMatrix hm A).IsRowDiagDominant)
    (hstrict : ∃ i : V,
      (tensorGeneratedMatrix hm A).offDiagRowSum i < ‖tensorGeneratedMatrix hm A i i‖) :
    IsHTensor (by omega) A := by
  have _ : Nonempty V := let ⟨i, _⟩ := hstrict; ⟨i⟩
  exact (theorem_5_weaklyIrreducible_and_isHTensor_of_tgm hm hdiag
    (isBlockIrreducible_tgm_of_isIrreducible hm hirr) hdom hstrict).2.2

/-- Theorem 6: under `s_{ii}(𝒜) ≤ ‖a_{i⋯i}‖`, if the tensor-generated matrix is irreducible and
satisfies any of the four irreducible criteria of Lemma 3 (with the sharp nonzero-edge repair for
the doubly diagonally dominant case), then `𝒜` is an `H`-tensor. -/
theorem theorem_6_isHTensor_of_irred_conditions [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hdiag : ∀ i : V, tgmWeight hm A i i ≤ ‖A (fun _ ↦ i)‖)
    (hirr : (tensorGeneratedMatrix hm A).IsBlockIrreducible)
    (hcond :
      ((tensorGeneratedMatrix hm A).IsRowDiagDominant ∧
        ∃ i : V,
          (tensorGeneratedMatrix hm A).offDiagRowSum i < ‖tensorGeneratedMatrix hm A i i‖) ∨
      (IsDoublyDiagDominant (tensorGeneratedMatrix hm A) ∧
        ∃ i₀ j₀ : V, i₀ ≠ j₀ ∧ tensorGeneratedMatrix hm A i₀ j₀ ≠ 0 ∧
          (tensorGeneratedMatrix hm A).offDiagRowSum i₀ *
            (tensorGeneratedMatrix hm A).offDiagRowSum j₀ <
          ‖tensorGeneratedMatrix hm A i₀ i₀‖ * ‖tensorGeneratedMatrix hm A j₀ j₀‖) ∨
      (∃ γ ∈ Set.Icc (0 : ℝ) 1,
        IsGammaDiagDominant γ (tensorGeneratedMatrix hm A) ∧
        ∃ i₀ : V,
          γ * (tensorGeneratedMatrix hm A).offDiagRowSum i₀ +
            (1 - γ) * (tensorGeneratedMatrix hm A).offDiagColSum i₀ <
          ‖tensorGeneratedMatrix hm A i₀ i₀‖) ∨
      (∃ γ ∈ Set.Icc (0 : ℝ) 1,
        IsProdGammaDiagDominant γ (tensorGeneratedMatrix hm A) ∧
        ∃ i₀ : V,
          (tensorGeneratedMatrix hm A).ostrowskiRadius γ i₀ <
            ‖tensorGeneratedMatrix hm A i₀ i₀‖)) :
    IsHTensor (by omega) A := by
  refine isHTensor_of_isHMatrix_tensorGeneratedMatrix hm hdiag ?_
  rcases hcond with ⟨h1, hs1⟩ | ⟨h2, hs2⟩ | ⟨γ, hγ, h3, hs3⟩ | ⟨γ, hγ, h4, hs4⟩
  · exact isHMatrix_of_isBlockIrreducible_diagDominant hirr h1 hs1
  · exact isHMatrix_of_isBlockIrreducible_doublyDiagDominant_strict_edge hirr h2 hs2
  · exact isHMatrix_of_isBlockIrreducible_gammaDiagDominant hirr hγ h3 hs3
  · exact isHMatrix_of_isBlockIrreducible_prodGammaDiagDominant hirr hγ h4 hs4

private lemma tgmWeight_of_matrix_two [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
    {i j : V} (hij : i ≠ j) :
    tgmWeight (le_refl 2) (fun idx : Fin 2 → V ↦ M (idx 0) (idx 1)) i j = ‖M i j‖ := by
  rw [tgmWeight_def]
  have herase : Finset.univ.erase (⟨0, by omega⟩ : Fin 2) = {1} := by decide
  rw [herase, Finset.sum_singleton]
  simp only [Nat.reduceSub, Nat.cast_one, div_one, one_mul]
  rw [Finset.sum_eq_single (![i, j] : Fin 2 → V)]
  · have hnd : ¬ IsDiagIndex (![i, j] : Fin 2 → V) := fun hd ↦ hij ((isDiagIndex_def _).mp hd 0 1)
    simp [hnd]
  · intro idx _ hne
    split_ifs with h
    · exfalso; apply hne; ext k; fin_cases k
      · exact h.1
      · exact h.2.1
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma tensorGeneratedMatrix_of_nonneg_matrix_two [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    tensorGeneratedMatrix (le_refl 2) (fun idx : Fin 2 → V ↦ M (idx 0) (idx 1)) = M := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [tensorGeneratedMatrix_apply_self, tgmWeight_self_eq_zero_two, sub_zero,
      Real.norm_of_nonneg (hM i i)]
  · rw [tensorGeneratedMatrix_apply_ne _ _ hij, tgmWeight_of_matrix_two M hij,
      Real.norm_of_nonneg (hM i j)]

private lemma isHTensor_two_iff_isHMatrix [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    IsHTensor (by omega : 0 < 2) (fun idx : Fin 2 → V ↦ M (idx 0) (idx 1)) ↔ M.IsHMatrix := by
  rw [isHTensor_def, Matrix.isHMatrix_iff_exists_pos_generalizedRowDiagDom]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have herase0 : Finset.univ.erase (⟨0, by omega⟩ : Fin 2) = {1} := by decide
  have hsum :
      (∑ idx : Fin 2 → V,
        if idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx then
          ‖M (idx 0) (idx 1)‖ * ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, x (idx k)
        else 0) =
      ∑ j ∈ Finset.univ.erase i, ‖M i j‖ * x j := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun idx _ ↦ idx 1) ?_ ?_ ?_ ?_
    · intro idx hidx
      have h0 : idx 0 = i := (Finset.mem_filter.mp hidx).2.1
      have hnd : ¬ IsDiagIndex idx := (Finset.mem_filter.mp hidx).2.2
      refine Finset.mem_erase.mpr ⟨fun h1i ↦ hnd ((isDiagIndex_def _).mpr fun a b ↦ ?_),
        Finset.mem_univ _⟩
      fin_cases a <;> fin_cases b <;> simp [h0, h1i]
    · intro a ha b hb hab
      have ha0 : a 0 = i := (Finset.mem_filter.mp ha).2.1
      have hb0 : b 0 = i := (Finset.mem_filter.mp hb).2.1
      ext k; fin_cases k
      · exact ha0.trans hb0.symm
      · exact hab
    · intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      refine ⟨![i, j], Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl, fun hd ↦ hji ((isDiagIndex_def _).mp hd 1 0)⟩, rfl⟩
    · intro idx hidx
      have h0 : idx 0 = i := (Finset.mem_filter.mp hidx).2.1
      rw [h0, herase0, Finset.prod_singleton]
  rw [hsum]
  simp

/-- Disproof of the literal case (2) of Theorem 6: even under the strict standing diagonal
condition `s_{ii}(𝒜) < ‖a_{i⋯i}‖`, an order-2 tensor whose tensor-generated matrix is irreducible
and doubly diagonally dominant with strict inequality on a non-edge pair `(1, 2)` need not be an
`H`-tensor. -/
theorem not_theorem_6_case2_literal :
    ∃ A : Hypermatrix 2 (Fin 3) ℝ,
      (∀ i : Fin 3, tgmWeight (le_refl 2) A i i < ‖A (fun _ ↦ i)‖) ∧
      (tensorGeneratedMatrix (le_refl 2) A).IsBlockIrreducible ∧
      IsDoublyDiagDominant (tensorGeneratedMatrix (le_refl 2) A) ∧
      (∃ i j : Fin 3, i ≠ j ∧
        (tensorGeneratedMatrix (le_refl 2) A).offDiagRowSum i *
          (tensorGeneratedMatrix (le_refl 2) A).offDiagRowSum j <
        ‖tensorGeneratedMatrix (le_refl 2) A i i‖ *
          ‖tensorGeneratedMatrix (le_refl 2) A j j‖) ∧
      ¬ IsHTensor (by omega) A := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 1], ![1, 2, 0], ![1, 0, 2]]
  let A : Hypermatrix 2 (Fin 3) ℝ := fun idx ↦ M (idx 0) (idx 1)
  have hM_nn : ∀ i j : Fin 3, 0 ≤ M i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [M]
  have htgm : tensorGeneratedMatrix (le_refl 2) A = M :=
    tensorGeneratedMatrix_of_nonneg_matrix_two hM_nn
  have hrow0 : M.offDiagRowSum 0 = 2 := by
    rw [Matrix.offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
    norm_num [M]
  have hrow1 : M.offDiagRowSum 1 = 1 := by
    rw [Matrix.offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
    norm_num [M]
  have hrow2 : M.offDiagRowSum 2 = 1 := by
    rw [Matrix.offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
    norm_num [M]
  have hirr : M.IsBlockIrreducible := by
    rw [Matrix.isBlockIrreducible_iff]
    refine ⟨inferInstance, fun hred ↦ ?_⟩
    rw [Matrix.isBlockReducible_iff] at hred
    obtain ⟨s, ⟨x, hx⟩, hs_ne, hzero⟩ := hred
    by_cases h0 : (0 : Fin 3) ∈ s
    · have hex : ∃ y : Fin 3, y ∉ s := by
        by_contra hall; push Not at hall
        exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨y, hy⟩ := hex
      have hval := hzero y hy 0 h0
      fin_cases y
      · exact hy h0
      · norm_num [M] at hval
      · norm_num [M] at hval
    · have hval := hzero 0 h0 x hx
      fin_cases x
      · exact h0 hx
      · norm_num [M] at hval
      · norm_num [M] at hval
  have hDD : IsDoublyDiagDominant M := by
    rw [isDoublyDiagDominant_iff]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change M.offDiagRowSum 0 * M.offDiagRowSum 1 ≤ ‖M 0 0‖ * ‖M 1 1‖
      rw [hrow0, hrow1]; norm_num [M]
    · change M.offDiagRowSum 0 * M.offDiagRowSum 2 ≤ ‖M 0 0‖ * ‖M 2 2‖
      rw [hrow0, hrow2]; norm_num [M]
    · change M.offDiagRowSum 1 * M.offDiagRowSum 0 ≤ ‖M 1 1‖ * ‖M 0 0‖
      rw [hrow1, hrow0]; norm_num [M]
    · exact absurd rfl hij
    · change M.offDiagRowSum 1 * M.offDiagRowSum 2 ≤ ‖M 1 1‖ * ‖M 2 2‖
      rw [hrow1, hrow2]; norm_num [M]
    · change M.offDiagRowSum 2 * M.offDiagRowSum 0 ≤ ‖M 2 2‖ * ‖M 0 0‖
      rw [hrow2, hrow0]; norm_num [M]
    · change M.offDiagRowSum 2 * M.offDiagRowSum 1 ≤ ‖M 2 2‖ * ‖M 1 1‖
      rw [hrow2, hrow1]; norm_num [M]
    · exact absurd rfl hij
  have hstrict : ∃ i j : Fin 3, i ≠ j ∧
      M.offDiagRowSum i * M.offDiagRowSum j < ‖M i i‖ * ‖M j j‖ := by
    refine ⟨1, 2, by decide, ?_⟩
    rw [hrow1, hrow2]; norm_num [M]
  have hnotH : ¬ M.IsHMatrix := by
    intro hH
    have hdet_pos : 0 < M.comparisonMatrix.det := hH.det_comparisonMatrix_pos
    have hdet_zero : M.comparisonMatrix.det = 0 := by
      rw [Matrix.det_fin_three]
      simp [M, Matrix.comparisonMatrix_apply_self, Matrix.comparisonMatrix_apply_ne]
      norm_num
    linarith
  refine ⟨A, fun i ↦ ?_, htgm ▸ hirr, htgm ▸ hDD, htgm ▸ hstrict,
    (isHTensor_two_iff_isHMatrix M).not.mpr hnotH⟩
  rw [tgmWeight_self_eq_zero_two]
  fin_cases i <;> norm_num [A, M]

end IrreducibleCriteria

section WeaklyChainedCriteria

variable {m : ℕ} {V R : Type*}

private lemma hasDirectedWalk_tgm_of_digraph_ne [Fintype V] [DecidableEq V]
    [NormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R} {i j : V}
    (h : HasDirectedWalk A.digraph.Adj i j) (hij : i ≠ j) :
    HasDirectedWalk (matrixDigraph (tensorGeneratedMatrix hm A)) i j := by
  rw [hasDirectedWalk_iff] at h ⊢
  induction h with
  | @single b hab =>
    exact Relation.TransGen.single
      ((digraph_adj_iff_matrixDigraph_tgm_of_ne hm A hij).mp hab)
  | @tail a b hia hab ih =>
    by_cases hab_eq : a = b
    · subst hab_eq; exact ih hij
    · have hab' : matrixDigraph (tensorGeneratedMatrix hm A) a b :=
        (digraph_adj_iff_matrixDigraph_tgm_of_ne hm A hab_eq).mp hab
      by_cases hia_eq : i = a
      · subst hia_eq; exact Relation.TransGen.single hab'
      · exact (ih hia_eq).tail hab'

private lemma hasDirectedWalk_digraph_of_tgm_ne [Fintype V] [DecidableEq V]
    [NormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R} {i j : V}
    (h : HasDirectedWalk (matrixDigraph (tensorGeneratedMatrix hm A)) i j) (hij : i ≠ j) :
    HasDirectedWalk A.digraph.Adj i j := by
  rw [hasDirectedWalk_iff] at h ⊢
  induction h with
  | @single b hab =>
    exact Relation.TransGen.single
      ((digraph_adj_iff_matrixDigraph_tgm_of_ne hm A hij).mpr hab)
  | @tail a b hia hab ih =>
    by_cases hab_eq : a = b
    · subst hab_eq; exact ih hij
    · have hab' : A.digraph.Adj a b :=
        (digraph_adj_iff_matrixDigraph_tgm_of_ne hm A hab_eq).mpr hab
      by_cases hia_eq : i = a
      · subst hia_eq; exact Relation.TransGen.single hab'
      · exact (ih hia_eq).tail hab'

/-- Every weakly chained diagonally dominant tensor is an `H`-tensor. -/
theorem isHTensor_of_isWeaklyChainedDiagDominantTensor [Fintype V] [DecidableEq V]
    [NormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hW : IsWeaklyChainedDiagDominantTensor (by omega) A) :
    IsHTensor (by omega) A := by
  obtain ⟨hdom, _, hchain⟩ := (isWeaklyChainedDiagDominantTensor_def (by omega) A).mp hW
  have hdiag : ∀ i : V, tgmWeight hm A i i ≤ ‖A (fun _ ↦ i)‖ :=
    tgmWeight_self_le_diag_of_isDiagDominantTensor hm hdom
  have hdomM : (tensorGeneratedMatrix hm A).IsRowDiagDominant :=
    isRowDiagDominant_tgm_of_isDiagDominantTensor hm hdom
  have hHM : (tensorGeneratedMatrix hm A).IsHMatrix := by
    refine isHMatrix_of_weaklyChainedDiagDominant hdomM fun i hi ↦ ?_
    have hi_not : i ∉ strictDiagDomSet (by omega) A := by
      rw [strictDiagDomSet_eq_tgm hm hdiag i]; exact not_lt.mpr hi
    obtain ⟨j, hjJ, hwalk⟩ := hchain i hi_not
    have hij : i ≠ j := fun heq ↦ hi_not (heq ▸ hjJ)
    exact ⟨j, (strictDiagDomSet_eq_tgm hm hdiag j).mp hjJ,
      hasDirectedWalk_tgm_of_digraph_ne hm hwalk hij⟩
  exact isHTensor_of_isHMatrix_tensorGeneratedMatrix hm hdiag hHM

/-- Every real `Z`-tensor with nonnegative diagonal entries that is an `H`-tensor is a nonsingular
`M`-tensor. -/
theorem isNonsingularMTensor_of_isZTensor_nonneg_diag_isHTensor [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hZ : A.IsZTensor) (hdiag : ∀ i : V, 0 ≤ A (fun _ ↦ i)) (hH : IsHTensor (by omega) A) :
    A.IsNonsingularMTensor := by
  let s : ℝ := (∑ i : V, A (fun _ ↦ i)) + 1
  have hs_pos : 0 < s := by
    have hsum : 0 ≤ ∑ i : V, A (fun _ ↦ i) := Finset.sum_nonneg fun i _ ↦ hdiag i
    linarith
  let B : Hypermatrix m V ℝ := s • Hypermatrix.unitTensor m V - A
  have hdecomp : A = s • Hypermatrix.unitTensor m V - B := by
    ext idx; simp [B]
  have hB_nn : B.IsNonneg := by
    intro idx
    simp only [B, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hd : IsDiagIndex idx
    · have hconst := (isDiagIndex_iff_eq_const (by omega) idx).mp hd
      let i := idx ⟨0, by omega⟩
      have hidx : idx = fun _ ↦ i := hconst
      rw [hidx, Hypermatrix.unitTensor_apply_of_pos (show 0 < m by omega)]
      simp
      have hle : A (fun _ ↦ i) ≤ ∑ k : V, A (fun _ ↦ k) :=
        Finset.single_le_sum (fun k _ ↦ hdiag k) (Finset.mem_univ i)
      linarith
    · have hnd' : ¬ ∀ j k : Fin m, idx j = idx k := fun h ↦ hd ((isDiagIndex_def idx).mpr h)
      have hne : ∃ a b : Fin m, idx a ≠ idx b := by
        push Not at hnd'; exact hnd'
      obtain ⟨a, b, hab⟩ := hne
      have hu : (Hypermatrix.unitTensor m V : Hypermatrix m V ℝ) idx = 0 := by
        rw [Hypermatrix.unitTensor_def]
        exact Hypermatrix.diagonalTensor_apply_of_ne _ hab
      have hAle : A idx ≤ 0 := (Hypermatrix.isZTensor_iff A).mp hZ idx hnd'
      rw [hu, mul_zero, zero_sub]
      linarith
  have hspec_lt : B.spectralRadius < s := by
    rw [Hypermatrix.spectralRadius_def]
    let S : Set ℝ := {t : ℝ | ∃ μ : ℂ, B.toComplex.IsEigenvalue μ ∧ t = ‖μ‖}
    change sSup S < s
    by_cases hSne : S.Nonempty
    · have ⟨_, μ₁, ⟨y₁, hy₁_ne, _⟩, _⟩ := hSne
      have hVne : Nonempty V := by
        by_contra h
        exact hy₁_ne (funext fun k ↦ False.elim (h ⟨k⟩))
      obtain ⟨x, hxpos, hdom⟩ := (isHTensor_def (by omega) A).mp hH
      let offSum : V → ℝ := fun i ↦
        ∑ idx : Fin m → V,
          if idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx then
            ‖A idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, x (idx k)
          else 0
      let c : V → ℝ := fun i ↦ (A (fun _ ↦ i) * x i ^ (m - 1) - offSum i) / x i ^ (m - 1)
      have hc_pos : ∀ i : V, 0 < c i := fun i ↦ by
        have hdomi := hdom i
        rw [Real.norm_of_nonneg (hdiag i)] at hdomi
        exact div_pos (sub_pos.mpr hdomi) (pow_pos (hxpos i) _)
      obtain ⟨i₁, _, hi₁_min⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
      let ε : ℝ := c i₁
      have hε_pos : 0 < ε := hc_pos i₁
      have hoff_bound : ∀ i : V, offSum i ≤ (A (fun _ ↦ i) - ε) * x i ^ (m - 1) := fun i ↦ by
        have hle := hi₁_min i (Finset.mem_univ i)
        have hpow_pos : 0 < x i ^ (m - 1) := pow_pos (hxpos i) _
        have h1 : ε * x i ^ (m - 1) ≤ A (fun _ ↦ i) * x i ^ (m - 1) - offSum i :=
          (le_div_iff₀ hpow_pos).mp hle
        linarith
      have hS_le : ∀ t ∈ S, t ≤ s - ε := by
        rintro t ⟨μ, ⟨y, hy0, hBy⟩, rfl⟩
        have hex : ∃ j : V, y j ≠ 0 := by
          by_contra hall; push Not at hall; exact hy0 (funext hall)
        obtain ⟨i₀, _, hi₀_max⟩ :=
          Finset.exists_max_image Finset.univ (fun k ↦ ‖y k‖ / x k) Finset.univ_nonempty
        have hrat_pos : 0 < ‖y i₀‖ / x i₀ := by
          obtain ⟨j, hj⟩ := hex
          exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hj) (hxpos j))
            (hi₀_max j (Finset.mem_univ j))
        have hyi₀_pos : 0 < ‖y i₀‖ := by
          have := mul_pos hrat_pos (hxpos i₀)
          rwa [div_mul_cancel₀ _ (hxpos i₀).ne'] at this
        have hpow_y_pos : 0 < ‖y i₀‖ ^ (m - 1) := pow_pos hyi₀_pos _
        have hrow := congrFun hBy i₀
        rw [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply,
          Hypermatrix.contract_apply_of_pos (show 0 < m by omega)] at hrow
        let diagIdx : Fin m → V := fun _ ↦ i₀
        have hsplit :
            B.toComplex.contract y i₀ =
              B.toComplex diagIdx * (∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, y (diagIdx k)) +
                ∑ idx ∈ Finset.univ.erase diagIdx,
                  if idx ⟨0, by omega⟩ = i₀ then
                    B.toComplex idx * ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, y (idx k)
                  else 0 := by
          rw [Hypermatrix.contract_apply_of_pos (show 0 < m by omega),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ diagIdx)]
          simp [diagIdx]
        have hBdiag_real : B diagIdx = s - A diagIdx := by
          simp only [B, diagIdx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [Hypermatrix.unitTensor_apply_of_pos (show 0 < m by omega)]
          simp
        have hBdiag_nn : 0 ≤ s - A diagIdx := by
          have hle : A diagIdx ≤ ∑ k : V, A (fun _ ↦ k) :=
            Finset.single_le_sum (fun k _ ↦ hdiag k) (Finset.mem_univ i₀)
          linarith
        have hnorm_diag :
            ‖B.toComplex diagIdx * ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, y (diagIdx k)‖ =
              (s - A diagIdx) * ‖y i₀‖ ^ (m - 1) := by
          rw [norm_mul, norm_prod, Hypermatrix.toComplex_apply, Complex.norm_real, hBdiag_real,
            Real.norm_of_nonneg hBdiag_nn]
          simp [diagIdx, Finset.card_erase_of_mem (Finset.mem_univ _)]
        have hnorm_off :
            ‖∑ idx ∈ Finset.univ.erase diagIdx,
                if idx ⟨0, by omega⟩ = i₀ then
                  B.toComplex idx * ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, y (idx k)
                else 0‖ ≤
              ∑ idx : Fin m → V,
                if idx ⟨0, by omega⟩ = i₀ ∧ ¬ IsDiagIndex idx then
                  ‖A idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, ‖y (idx k)‖
                else 0 := by
          calc
            ‖∑ idx ∈ Finset.univ.erase diagIdx,
                if idx ⟨0, by omega⟩ = i₀ then
                  B.toComplex idx * ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, y (idx k)
                else 0‖
              ≤ ∑ idx ∈ Finset.univ.erase diagIdx,
                  ‖if idx ⟨0, by omega⟩ = i₀ then
                    B.toComplex idx * ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, y (idx k)
                  else 0‖ := norm_sum_le _ _
            _ = ∑ idx : Fin m → V,
                  if idx ⟨0, by omega⟩ = i₀ ∧ ¬ IsDiagIndex idx then
                    ‖A idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, ‖y (idx k)‖
                  else 0 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ diagIdx)]
                have hdiag0 :
                    (if diagIdx ⟨0, by omega⟩ = i₀ ∧ ¬ IsDiagIndex diagIdx then
                      ‖A diagIdx‖ * ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, ‖y (diagIdx k)‖
                    else 0) = 0 := by simp [diagIdx]
                rw [hdiag0, zero_add]
                refine Finset.sum_congr rfl fun idx hidx ↦ ?_
                have hne_diag : idx ≠ diagIdx := (Finset.mem_erase.mp hidx).1
                by_cases h0 : idx ⟨0, by omega⟩ = i₀
                · have hnd : ¬ IsDiagIndex idx := fun hd ↦ hne_diag <| by
                    rw [(isDiagIndex_iff_eq_const (by omega) idx).mp hd, h0]
                  have hne_pair : ∃ a b : Fin m, idx a ≠ idx b := by
                    rw [isDiagIndex_def] at hnd; push Not at hnd; exact hnd
                  obtain ⟨a, b, hab⟩ := hne_pair
                  have hu : (Hypermatrix.unitTensor m V : Hypermatrix m V ℝ) idx = 0 := by
                    rw [Hypermatrix.unitTensor_def]
                    exact Hypermatrix.diagonalTensor_apply_of_ne _ hab
                  have hBidx : ‖B.toComplex idx‖ = ‖A idx‖ := by
                    rw [Hypermatrix.toComplex_apply, Complex.norm_real]
                    simp only [B, Pi.sub_apply, Pi.smul_apply, hu, smul_zero, zero_sub, norm_neg]
                  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
                    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h0, hnd⟩ h),
                    norm_mul, norm_prod, hBidx]
                · simp [h0]
        have hprod_le : ∀ idx : Fin m → V,
            ∏ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), ‖y (idx k)‖ ≤
              (‖y i₀‖ / x i₀) ^ (m - 1) *
                ∏ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), x (idx k) := fun idx ↦ by
          have hcard : (Finset.univ.erase (⟨0, by omega⟩ : Fin m)).card = m - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
          calc
            ∏ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), ‖y (idx k)‖
              ≤ ∏ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
                  ((‖y i₀‖ / x i₀) * x (idx k)) :=
                Finset.prod_le_prod₀ (fun k _ ↦ norm_nonneg _) fun k _ ↦
                  (div_le_iff₀ (hxpos (idx k))).mp (hi₀_max (idx k) (Finset.mem_univ _))
            _ = (‖y i₀‖ / x i₀) ^ (m - 1) *
                  ∏ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), x (idx k) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
        have hsum_le :
            (∑ idx : Fin m → V,
              if idx ⟨0, by omega⟩ = i₀ ∧ ¬ IsDiagIndex idx then
                ‖A idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, ‖y (idx k)‖
              else 0) ≤ (‖y i₀‖ / x i₀) ^ (m - 1) * offSum i₀ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          split_ifs
          · have h1 := mul_le_mul_of_nonneg_left (hprod_le idx) (norm_nonneg (A idx))
            linarith
          · simp
        have hcancel :
            (‖y i₀‖ / x i₀) ^ (m - 1) * ((A diagIdx - ε) * x i₀ ^ (m - 1)) =
              (A diagIdx - ε) * ‖y i₀‖ ^ (m - 1) := by
          have hxi : x i₀ ≠ 0 := (hxpos i₀).ne'
          rw [div_pow]; field_simp [hxi]
        have hbound_rhs :
            ‖μ‖ * ‖y i₀‖ ^ (m - 1) ≤ (s - ε) * ‖y i₀‖ ^ (m - 1) := by
          have hlhs_eq : ‖μ‖ * ‖y i₀‖ ^ (m - 1) = ‖B.toComplex.contract y i₀‖ := by
            rw [← norm_pow, ← norm_mul, ← hrow,
              Hypermatrix.contract_apply_of_pos (show 0 < m by omega)]
          have htri :
              ‖B.toComplex.contract y i₀‖ ≤
                ‖B.toComplex diagIdx * ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, y (diagIdx k)‖ +
                  ‖∑ idx ∈ Finset.univ.erase diagIdx,
                    if idx ⟨0, by omega⟩ = i₀ then
                      B.toComplex idx * ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, y (idx k)
                    else 0‖ := by
            rw [hsplit]; exact norm_add_le _ _
          have hmul_off :
              (‖y i₀‖ / x i₀) ^ (m - 1) * offSum i₀ ≤
                (A diagIdx - ε) * ‖y i₀‖ ^ (m - 1) := by
            rw [← hcancel]
            exact mul_le_mul_of_nonneg_left (hoff_bound i₀) (pow_nonneg hrat_pos.le _)
          linarith [hlhs_eq, htri, hnorm_diag, hnorm_off, hsum_le, hmul_off]
        exact le_of_mul_le_mul_right hbound_rhs hpow_y_pos
      exact lt_of_le_of_lt (csSup_le hSne hS_le) (by linarith)
    · rw [Set.not_nonempty_iff_eq_empty.mp hSne, Real.sSup_empty]
      exact hs_pos
  exact (Hypermatrix.isNonsingularMTensor_iff A).mpr ⟨s, B, hB_nn, hspec_lt, hdecomp⟩

/-- Lemma 5: every weakly chained diagonally dominant real `Z`-tensor with
nonnegative diagonal entries is a nonsingular `M`-tensor. -/
theorem isNonsingularMTensor_of_isWeaklyChainedDiagDominant_zTensor [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hZ : A.IsZTensor) (hdiag : ∀ i : V, 0 ≤ A (fun _ ↦ i))
    (hW : IsWeaklyChainedDiagDominantTensor (by omega) A) :
    A.IsNonsingularMTensor :=
  isNonsingularMTensor_of_isZTensor_nonneg_diag_isHTensor hm hZ hdiag
    (isHTensor_of_isWeaklyChainedDiagDominantTensor hm hW)

private lemma nonempty_of_forall_not_mem_exists_mem [Nonempty V] {J : Set V}
    {P : V → V → Prop} (h : ∀ i : V, i ∉ J → ∃ j ∈ J, P i j) : J.Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  by_cases hi : i₀ ∈ J
  · exact ⟨i₀, hi⟩
  · obtain ⟨j, hj, _⟩ := h i₀ hi
    exact ⟨j, hj⟩

/-- Theorem 7: under `s_{ii}(𝒜) ≤ ‖a_{i⋯i}‖`, if the tensor-generated matrix is row diagonally
dominant and every index `i ∉ J(𝒜)` has a directed walk in the graph of the tensor-generated matrix
to some `j ∈ J(𝒜)`, then `𝒜` is weakly chained diagonally dominant and is an `H`-tensor. -/
theorem theorem_7_weaklyChained_and_isHTensor_of_tgm [Fintype V] [DecidableEq V] [Nonempty V]
    [NormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hdiag : ∀ i : V, tgmWeight hm A i i ≤ ‖A (fun _ ↦ i)‖)
    (hdom : (tensorGeneratedMatrix hm A).IsRowDiagDominant)
    (hchain : ∀ i : V, i ∉ strictDiagDomSet (by omega) A →
      ∃ j ∈ strictDiagDomSet (by omega) A,
        HasDirectedWalk (matrixDigraph (tensorGeneratedMatrix hm A)) i j) :
    IsWeaklyChainedDiagDominantTensor (by omega) A ∧ IsHTensor (by omega) A := by
  have hW : IsWeaklyChainedDiagDominantTensor (by omega) A := by
    rw [isWeaklyChainedDiagDominantTensor_def]
    refine ⟨isDiagDominantTensor_of_isRowDiagDominant_tgm hm hdiag hdom,
      nonempty_of_forall_not_mem_exists_mem hchain, fun i hi ↦ ?_⟩
    obtain ⟨j, hjJ, hwalk⟩ := hchain i hi
    have hij : i ≠ j := fun heq ↦ hi (heq ▸ hjJ)
    exact ⟨j, hjJ, hasDirectedWalk_digraph_of_tgm_ne hm hwalk hij⟩
  exact ⟨hW, isHTensor_of_isWeaklyChainedDiagDominantTensor hm hW⟩

end WeaklyChainedCriteria

section SpinClassicalityCriteria

/-- Any even-order real tensor that is a nonnegative combination of symmetric rank-1 tensors
`∑_t w_t (v_t)^{⊗ m}` is positive semidefinite. -/
theorem isPositiveSemidefiniteTensor_of_even_sum_rankOne {m r : ℕ} {V : Type*} [Fintype V]
    (heven : Even m) {A : Hypermatrix m V ℝ} {w : Fin r → ℝ} {v : Fin r → V → ℝ}
    (hw : ∀ t, 0 ≤ w t)
    (hA : ∀ idx : Fin m → V, A idx = ∑ t : Fin r, w t * ∏ k : Fin m, v t (idx k)) :
    IsPositiveSemidefiniteTensor A := by
  rw [isPositiveSemidefiniteTensor_iff]
  intro x
  rw [Hypermatrix.eval_def]
  have heval :
      ∑ idx : Fin m → V, A idx * ∏ k : Fin m, x (idx k) =
        ∑ t : Fin r, w t * (∑ i : V, v t i * x i) ^ m := by
    calc
      ∑ idx : Fin m → V, A idx * ∏ k : Fin m, x (idx k)
        = ∑ idx : Fin m → V, ∑ t : Fin r,
            w t * ∏ k : Fin m, (v t (idx k) * x (idx k)) := by
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            rw [hA idx, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [mul_assoc, Finset.prod_mul_distrib]
      _ = ∑ t : Fin r, w t * ∑ idx : Fin m → V, ∏ k : Fin m, (v t (idx k) * x (idx k)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ t : Fin r, w t * (∑ i : V, v t i * x i) ^ m := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← Fintype.prod_sum (fun (_ : Fin m) (i : V) ↦ v t i * x i),
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [heval]
  exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hw t) (heven.pow_nonneg _)

/-- Every classical spin state of even order `m` has a positive semidefinite representation
tensor. -/
theorem isPositiveSemidefiniteTensor_of_isClassicalSpinState_even {m : ℕ} (heven : Even m)
    {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hρ : IsClassicalSpinState m ρ) :
    IsPositiveSemidefiniteTensor (spinRepTensor m ρ) := by
  obtain ⟨r, w, n, hw, _, _, hdecomp⟩ := isClassicalSpinState_implies_tensor_decomp hρ
  exact isPositiveSemidefiniteTensor_of_even_sum_rankOne heven hw hdecomp

/-- Theorem 8: for any integer spin `j ≥ 1`, if a spin-`j` state `ρ` has nonnegative diagonal
entries in `𝒜(ρ)`, satisfies the standing diagonal condition `s_{kk}(𝒜(ρ)) ≤ a_{k⋯k}`, and has
an `H`-matrix tensor-generated matrix, then `𝒜(ρ)` is positive semidefinite and `ρ` is classical. -/
theorem theorem_8_spin_classicality {j : ℕ} (hj : 1 ≤ j)
    {ρ : Matrix (Fin (2 * j) → Fin 2) (Fin (2 * j) → Fin 2) ℂ}
    (hρ : IsSpinState (2 * j) ρ)
    (hdiag : ∀ k : Fin 4, 0 ≤ spinRepTensor (2 * j) ρ (fun _ ↦ k))
    (hstand : ∀ k : Fin 4,
      tgmWeight (by omega) (spinRepTensor (2 * j) ρ) k k ≤
        spinRepTensor (2 * j) ρ (fun _ ↦ k))
    (hH : (tensorGeneratedMatrix (by omega) (spinRepTensor (2 * j) ρ)).IsHMatrix) :
    IsPositiveSemidefiniteTensor (spinRepTensor (2 * j) ρ) ∧ IsClassicalSpinState (2 * j) ρ := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · have hpsd : IsPositiveSemidefiniteTensor (spinRepTensor 2 ρ) :=
      isPositiveSemidefiniteTensor_of_even_isSymmetric_isHMatrix_tgm (le_refl 2) ⟨1, rfl⟩
        (spinRepTensor_isSymmetric hρ) hdiag hstand hH
    exact ⟨hpsd, isClassicalSpinState_two_of_isPositiveSemidefiniteTensor hρ hpsd⟩
  · exfalso
    have hle : tensorGeneratedMatrix (by omega) (spinRepTensor (2 * j) ρ) 0 0 ≤ 0 :=
      tensorGeneratedMatrix_zero_zero_nonpos_of_isSpinState (by omega) hρ
    have hge : 0 ≤ tensorGeneratedMatrix (by omega) (spinRepTensor (2 * j) ρ) 0 0 := by
      rw [tensorGeneratedMatrix_apply_self, Real.norm_of_nonneg (hdiag 0)]
      linarith [hstand 0]
    exact hH.diag_ne_zero 0 (le_antisymm hle hge)

/-- Higher-spin obstruction for Theorems 8 and 10: for every integer `j ≥ 2`, no spin-`j` state
satisfies both Remark 2's standing condition `s_{kk}(𝒜(ρ)) ≤ ‖a_{k⋯k}‖` and the `H`-matrix
condition on its tensor-generated matrix (since `a_{0⋯0} = 1` while `s_{00}(𝒜(ρ)) ≥ 1`). -/
theorem not_exists_spin_state_ge_two_hstand_isHMatrix {j : ℕ} (hj : 2 ≤ j)
    {ρ : Matrix (Fin (2 * j) → Fin 2) (Fin (2 * j) → Fin 2) ℂ}
    (hρ : IsSpinState (2 * j) ρ)
    (hstand : ∀ k : Fin 4,
      tgmWeight (by omega) (spinRepTensor (2 * j) ρ) k k ≤
        ‖spinRepTensor (2 * j) ρ (fun _ ↦ k)‖) :
    ¬ (tensorGeneratedMatrix (by omega) (spinRepTensor (2 * j) ρ)).IsHMatrix := by
  intro hH
  have hle : tensorGeneratedMatrix (by omega) (spinRepTensor (2 * j) ρ) 0 0 ≤ 0 :=
    tensorGeneratedMatrix_zero_zero_nonpos_of_isSpinState (by omega) hρ
  have hge : 0 ≤ tensorGeneratedMatrix (by omega) (spinRepTensor (2 * j) ρ) 0 0 := by
    rw [tensorGeneratedMatrix_apply_self]; linarith [hstand 0]
  exact hH.diag_ne_zero 0 (le_antisymm hle hge)

/-- Non-vacuity witness for Theorems 8 and 10: the maximally mixed spin-1 state satisfies all
hypotheses of both theorems (including strong symmetry). -/
theorem theorem_8_nonvacuity_spin_one :
    ∃ ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
      IsSpinState 2 ρ ∧
      IsStronglySymmetric (spinRepTensor 2 ρ) ∧
      (∀ k : Fin 4, 0 ≤ spinRepTensor 2 ρ (fun _ ↦ k)) ∧
      (∀ k : Fin 4,
        tgmWeight (le_refl 2) (spinRepTensor 2 ρ) k k ≤ spinRepTensor 2 ρ (fun _ ↦ k)) ∧
      (tensorGeneratedMatrix (le_refl 2) (spinRepTensor 2 ρ)).IsHMatrix := by
  have hdiag : ∀ k : Fin 4, 0 ≤ spinRepTensor 2 maxMixedSpinOne (fun _ ↦ k) := fun k ↦ by
    rw [spinRepTensor_maxMixedSpinOne]
    by_cases hk : k = 0 <;> simp [hk]
  refine ⟨maxMixedSpinOne, isSpinState_maxMixedSpinOne,
    isStronglySymmetric_spinRepTensor_maxMixedSpinOne, hdiag, fun k ↦ ?_,
    isHMatrix_tgm_maxMixedSpinOne⟩
  rw [tgmWeight_self_eq_zero_two]
  exact hdiag k

/-- Theorem 10: for any integer spin `j ≥ 1`, if a spin-`j` state `ρ` has a strongly symmetric
representation tensor with nonnegative diagonal entries satisfying `s_{kk}(𝒜(ρ)) ≤ ‖a_{k⋯k}‖`
and an `H`-matrix tensor-generated matrix, then the tensor-generated matrix is symmetric, `𝒜(ρ)`
is positive semidefinite, and `ρ` is classical. -/
theorem theorem_10_strongly_symmetric_spin_classicality {j : ℕ} (hj : 1 ≤ j)
    {ρ : Matrix (Fin (2 * j) → Fin 2) (Fin (2 * j) → Fin 2) ℂ}
    (hρ : IsSpinState (2 * j) ρ)
    (hss : IsStronglySymmetric (spinRepTensor (2 * j) ρ))
    (hdiag : ∀ k : Fin 4, 0 ≤ spinRepTensor (2 * j) ρ (fun _ ↦ k))
    (hstand : ∀ k : Fin 4,
      tgmWeight (by omega) (spinRepTensor (2 * j) ρ) k k ≤
        ‖spinRepTensor (2 * j) ρ (fun _ ↦ k)‖)
    (hH : (tensorGeneratedMatrix (by omega) (spinRepTensor (2 * j) ρ)).IsHMatrix) :
    (tensorGeneratedMatrix (by omega) (spinRepTensor (2 * j) ρ)).IsSymm ∧
    IsPositiveSemidefiniteTensor (spinRepTensor (2 * j) ρ) ∧
    IsClassicalSpinState (2 * j) ρ := by
  have hstand' : ∀ k : Fin 4,
      tgmWeight (by omega) (spinRepTensor (2 * j) ρ) k k ≤
        spinRepTensor (2 * j) ρ (fun _ ↦ k) := fun k ↦ by
    have hk := hstand k
    rwa [Real.norm_of_nonneg (hdiag k)] at hk
  obtain ⟨hpsd, hcl⟩ := theorem_8_spin_classicality hj hρ hdiag hstand' hH
  exact ⟨isSymm_tensorGeneratedMatrix_of_isStronglySymmetric (by omega) hss, hpsd, hcl⟩

private def fin2PairEquiv' (α : Type*) : (α × α) ≃ (Fin 2 → α) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv f := by ext k; fin_cases k <;> rfl

private theorem fin2PairEquiv'_apply {α : Type*} (p : α × α) :
    fin2PairEquiv' α p = ![p.1, p.2] := rfl

private def psiPlusVec : (Fin 2 → Fin 2) → ℂ :=
  fun b ↦ if b 0 ≠ b 1 then 1 else 0

private noncomputable def psiPlusSpinOne : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  (1 / 2 : ℝ) • Matrix.vecMulVec psiPlusVec (star psiPlusVec)

private lemma isSpinState_psiPlusSpinOne : IsSpinState 2 psiPlusSpinOne := by
  have hvec_psd : (Matrix.vecMulVec psiPlusVec (star psiPlusVec)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext b c; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm],
      fun x ↦ ?_⟩
    have hq : dotProduct (star x) (Matrix.vecMulVec psiPlusVec (star psiPlusVec) *ᵥ x) =
        (∑ b : Fin 2 → Fin 2, star (x b) * psiPlusVec b) *
          star (∑ c : Fin 2 → Fin 2, star (x c) * psiPlusVec c) := by
      rw [star_sum, Finset.sum_mul]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum,
        star_mul', star_star, Pi.star_apply]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hq, Complex.star_def, Complex.mul_conj]; exact_mod_cast Complex.normSq_nonneg _
  rw [isSpinState_def]
  refine ⟨hvec_psd.smul (by positivity), ?_, ?_⟩
  · rw [psiPlusSpinOne, Matrix.trace_smul, Complex.real_smul, Matrix.trace,
      ← Equiv.sum_comp (fin2PairEquiv' (Fin 2)), Fintype.sum_prod_type]
    simp only [fin2PairEquiv'_apply, Matrix.diag, Matrix.vecMulVec_apply,
      Pi.star_apply, psiPlusVec, Fin.sum_univ_two]; norm_num
  · intro σ b c
    have hperm : psiPlusVec (b ∘ σ) = psiPlusVec b := by
      have hne_iff : b (σ 0) ≠ b (σ 1) ↔ b 0 ≠ b 1 := by
        rcases (show σ = 1 ∨ σ = Equiv.swap 0 1 by revert σ; decide) with rfl | rfl <;>
          simp [ne_comm]
      simp only [psiPlusVec, Function.comp_apply, hne_iff]
    simp [psiPlusSpinOne, Matrix.vecMulVec_apply, hperm]

private lemma spinRepTensor_psiPlusSpinOne (idx : Fin 2 → Fin 4) :
    spinRepTensor 2 psiPlusSpinOne idx =
      if idx 0 = idx 1 then (if idx 0 = 3 then -1 else 1) else 0 := by
  have htr : (psiPlusSpinOne * pauliTensorOp 2 idx).trace =
      if idx 0 = idx 1 then (if idx 0 = 3 then (-1 : ℂ) else 1) else 0 := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, psiPlusSpinOne, Matrix.smul_apply,
      Complex.real_smul, Matrix.vecMulVec_apply, Pi.star_apply, pauliTensorOp_apply]
    rw [← Equiv.sum_comp (fin2PairEquiv' (Fin 2)), Fintype.sum_prod_type]
    have hinner : ∀ a b : Fin 2,
        ∑ c : Fin 2 → Fin 2,
          (((1 / 2 : ℝ) : ℂ) * (psiPlusVec ![a, b] * star (psiPlusVec c))) *
            ∏ k : Fin 2, pauli4 (idx k) (c k) ((![a, b] : Fin 2 → Fin 2) k) =
        ∑ c0 : Fin 2, ∑ c1 : Fin 2,
          (((1 / 2 : ℝ) : ℂ) * (psiPlusVec ![a, b] * star (psiPlusVec ![c0, c1]))) *
            (pauli4 (idx 0) c0 a * pauli4 (idx 1) c1 b) := fun a b ↦ by
      rw [← Equiv.sum_comp (fin2PairEquiv' (Fin 2)), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c0 _ ↦ Finset.sum_congr rfl fun c1 _ ↦ ?_
      simp [fin2PairEquiv'_apply, Fin.prod_univ_two]
    simp only [fin2PairEquiv'_apply]; simp_rw [hinner]
    generalize hμ : idx 0 = μ; generalize hν : idx 1 = ν
    fin_cases μ <;> fin_cases ν <;> simp [psiPlusVec, Fin.sum_univ_two] <;> ring
  rw [spinRepTensor_apply, htr]; split_ifs <;> norm_num

/-- Counterexample showing that Theorem 10 requires nonnegative diagonal entries `a_{k⋯k} ≥ 0`:
the spin-1 `|Ψ⁺⟩` state (`(|01⟩ + |10⟩) / √2`) has a strongly symmetric representation tensor
`diag(1, 1, 1, -1)` whose tensor-generated matrix is the `4 × 4` identity matrix (hence an
`H`-matrix with `s_{kk} = 0 < 1 = ‖a_{kk}‖`), yet `𝒜(ρ)` is not positive semidefinite and `ρ` is
not classical. -/
theorem not_theorem_10_without_nonneg_diag :
    ∃ ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
      IsSpinState 2 ρ ∧
      IsStronglySymmetric (spinRepTensor 2 ρ) ∧
      (∀ k : Fin 4,
        tgmWeight (le_refl 2) (spinRepTensor 2 ρ) k k < ‖spinRepTensor 2 ρ (fun _ ↦ k)‖) ∧
      (tensorGeneratedMatrix (le_refl 2) (spinRepTensor 2 ρ)).IsHMatrix ∧
      ¬ IsPositiveSemidefiniteTensor (spinRepTensor 2 ρ) ∧
      ¬ IsClassicalSpinState 2 ρ := by
  have hss : IsStronglySymmetric (spinRepTensor 2 psiPlusSpinOne) := by
    rw [isStronglySymmetric_def]; intro idx₁ idx₂ hsupp
    rw [spinRepTensor_psiPlusSpinOne, spinRepTensor_psiPlusSpinOne]
    have hdiag_iff : ∀ idx : Fin 2 → Fin 4, idx 0 = idx 1 ↔ (indexSupport idx).card = 1 :=
      fun idx ↦ by
        have hpair : indexSupport idx = {idx 0, idx 1} := by
          ext v; simp [mem_indexSupport_iff, Fin.exists_fin_two, eq_comm]
        rw [hpair]; by_cases h : idx 0 = idx 1 <;> simp [h]
    by_cases h1 : idx₁ 0 = idx₁ 1
    · have h2 : idx₂ 0 = idx₂ 1 := (hdiag_iff idx₂).mpr (hsupp ▸ (hdiag_iff idx₁).mp h1)
      have h0eq : idx₁ 0 = idx₂ 0 := by
        obtain ⟨k, hk⟩ := mem_indexSupport_iff.mp (hsupp ▸ mem_indexSupport_iff.mpr ⟨0, rfl⟩)
        fin_cases k <;> [exact hk.symm; exact (h2.trans hk).symm]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), h0eq]
    · have h2 : idx₂ 0 ≠ idx₂ 1 := fun h2 ↦
        h1 ((hdiag_iff idx₁).mpr (hsupp ▸ (hdiag_iff idx₂).mp h2))
      simp [h1, h2]
  have htgm_eq : tensorGeneratedMatrix (le_refl 2) (spinRepTensor 2 psiPlusSpinOne) =
      Matrix.diagonal (fun _ : Fin 4 ↦ (1 : ℝ)) := by
    ext i j; by_cases hij : i = j
    · subst hij
      rw [tensorGeneratedMatrix_apply_self, tgmWeight_self_eq_zero_two, sub_zero,
        spinRepTensor_psiPlusSpinOne, Matrix.diagonal_apply_eq]
      by_cases hi : i = 3 <;> simp [hi]
    · rw [tensorGeneratedMatrix_apply_ne _ _ hij, Matrix.diagonal_apply_ne _ hij, tgmWeight_def]
      have herase : Finset.univ.erase (⟨0, by omega⟩ : Fin 2) = {1} := by decide
      rw [herase, Finset.sum_singleton]
      suffices h0 : ∑ idx : Fin 2 → Fin 4,
          (if idx ⟨0, by omega⟩ = i ∧ idx 1 = j ∧ ¬ IsDiagIndex idx then
            ‖spinRepTensor 2 psiPlusSpinOne idx‖ else 0) = 0 by rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      split_ifs with h
      · have h0 : idx 0 = i := h.1
        rw [spinRepTensor_psiPlusSpinOne, h0, h.2.1,
          ite_eq_right_iff.mpr (fun heq ↦ absurd heq hij), norm_zero]
      · rfl
  have hnot_psd : ¬ IsPositiveSemidefiniteTensor (spinRepTensor 2 psiPlusSpinOne) := by
    intro hpsd
    have hval := (isPositiveSemidefiniteTensor_iff.mp hpsd) ![0, 0, 0, 1]
    rw [Hypermatrix.eval_def, ← Equiv.sum_comp (fin2PairEquiv' (Fin 4)),
      Fintype.sum_prod_type] at hval
    have hcalc : ∑ a : Fin 4, ∑ b : Fin 4,
        spinRepTensor 2 psiPlusSpinOne (fin2PairEquiv' (Fin 4) (a, b)) *
          ∏ k : Fin 2, (![0, 0, 0, 1] : Fin 4 → ℝ) (fin2PairEquiv' (Fin 4) (a, b) k) = -1 := by
      have hterm : ∀ a b : Fin 4,
          spinRepTensor 2 psiPlusSpinOne ![a, b] *
            ((![0, 0, 0, 1] : Fin 4 → ℝ) a * (![0, 0, 0, 1] : Fin 4 → ℝ) b) =
          if a = 3 ∧ b = 3 then -1 else 0 := fun a b ↦ by
        rw [spinRepTensor_psiPlusSpinOne]; fin_cases a <;> fin_cases b <;> norm_num
      simp only [fin2PairEquiv'_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hterm]; simp [Fin.sum_univ_four]
    linarith
  refine ⟨psiPlusSpinOne, isSpinState_psiPlusSpinOne, hss, fun k ↦ ?_, ?_, hnot_psd, fun hcl ↦
    hnot_psd (isPositiveSemidefiniteTensor_of_isClassicalSpinState_even ⟨1, rfl⟩ hcl)⟩
  · rw [tgmWeight_self_eq_zero_two, spinRepTensor_psiPlusSpinOne]
    by_cases hk : k = 3 <;> simp [hk]
  · rw [htgm_eq, Matrix.isHMatrix_diagonal_iff]; intro _; simp

private noncomputable def axisUnitVec : Fin 3 → Fin 2 → ℂ
  | 0 => ![(1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ)]
  | 1 => ![(1 / Real.sqrt 2 : ℂ), (Complex.I / Real.sqrt 2 : ℂ)]
  | 2 => ![1, 0]

private lemma axisUnitVec_norm (t : Fin 3) : ∑ b : Fin 2, ‖axisUnitVec t b‖ ^ 2 = 1 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases t <;> simp [axisUnitVec, Fin.sum_univ_two, h2] <;> norm_num

private lemma blochVec4_axisUnitVec (t : Fin 3) (μ : Fin 4) :
    blochVec4 (qubitBlochVec (axisUnitVec t)) μ = if μ = 0 ∨ μ = t.succ then 1 else 0 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine Fin.cases (by simp) (fun a ↦ ?_) μ
  rw [blochVec4_succ, qubitBlochVec_apply]
  fin_cases t <;> fin_cases a <;>
    simp [axisUnitVec, dotProduct, Matrix.mulVec, Fin.sum_univ_two, div_eq_mul_inv] <;>
    nlinarith [h2]

private lemma spinRepTensor_sum_real_smul {m r : ℕ} (w : Fin r → ℝ)
    (ρ : Fin r → Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (idx : Fin m → Fin 4) :
    spinRepTensor m (∑ t : Fin r, (w t : ℂ) • ρ t) idx =
      ∑ t : Fin r, w t * spinRepTensor m (ρ t) idx := by
  simp only [spinRepTensor_apply, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private lemma spinRepTensor_axisCoherent (m : ℕ) (t : Fin 3) (idx : Fin m → Fin 4) :
    spinRepTensor m (spinCoherentDensity m (axisUnitVec t)) idx =
      if indexSupport idx ⊆ ({0, t.succ} : Finset (Fin 4)) then 1 else 0 := by
  rw [spinRepTensor_spinCoherentDensity m (axisUnitVec_norm t) idx]
  simp_rw [blochVec4_axisUnitVec]
  by_cases hsub : indexSupport idx ⊆ ({0, t.succ} : Finset (Fin 4))
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    have hk := hsub (mem_indexSupport_iff.mpr ⟨k, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; simp [hk]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsub]
    have hex : ∃ k : Fin m, ¬ (idx k = 0 ∨ idx k = t.succ) := by
      by_contra hnone; push Not at hnone; apply hsub; intro v hv
      obtain ⟨k, rfl⟩ := mem_indexSupport_iff.mp hv; simp [hnone k]
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private lemma fin_succ_two_eq : (2 : Fin 3).succ = (3 : Fin 4) := rfl

private lemma sum_three_finsets (f : Finset (Fin 4) → ℝ) :
    ∑ T ∈ ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}} : Finset (Finset (Fin 4))), f T =
      f {0, 1} + f {0, 2} + f {0, 3} := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

private lemma sum_four_finsets {a b c d : Finset (Fin 4)}
    (hab : a ∉ ({b, c, d} : Finset (Finset (Fin 4))))
    (hbc : b ∉ ({c, d} : Finset (Finset (Fin 4)))) (hcd : c ≠ d) (f : Finset (Fin 4) → ℝ) :
    ∑ T ∈ ({a, b, c, d} : Finset (Finset (Fin 4))), f T = f a + f b + f c + f d := by
  rw [Finset.sum_insert hab, Finset.sum_insert hbc, Finset.sum_pair hcd]; ring

private noncomputable def axesMixtureSpinOne : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  ∑ t : Fin 3, ((1 / 3 : ℝ) : ℂ) • spinCoherentDensity 2 (axisUnitVec t)

private lemma isSpinState_axesMixtureSpinOne : IsSpinState 2 axesMixtureSpinOne :=
  IsClassicalSpinState.isSpinState <| by
    rw [isClassicalSpinState_def]
    exact ⟨3, fun _ ↦ 1 / 3, axisUnitVec, fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three],
      axisUnitVec_norm, rfl⟩

private lemma spinRepTensor_axesMixtureSpinOne (idx : Fin 2 → Fin 4) :
    spinRepTensor 2 axesMixtureSpinOne idx =
      ∑ t : Fin 3,
        if indexSupport idx ⊆ ({0, t.succ} : Finset (Fin 4)) then (1 / 3 : ℝ) else 0 := by
  rw [axesMixtureSpinOne, spinRepTensor_sum_real_smul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [spinRepTensor_axisCoherent]; split_ifs <;> ring

private lemma isHierarchicallyDominatedNonneg_axesMixtureSpinOne :
    IsHierarchicallyDominatedNonneg (spinRepTensor 2 axesMixtureSpinOne) := by
  rw [isHierarchicallyDominatedNonneg_def]
  let h : Finset (Fin 4) → ℝ := fun T ↦
    if T = {0, 1} ∨ T = {0, 2} ∨ T = {0, 3} then 1 / 3 else 0
  refine ⟨h, fun T ↦ by dsimp only [h]; split_ifs <;> norm_num, fun idx ↦ ?_⟩
  rw [spinRepTensor_axesMixtureSpinOne, Fin.sum_univ_three, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, fin_succ_two_eq, Finset.sum_filter]
  have hsub :
      ∑ T : Finset (Fin 4), (if indexSupport idx ⊆ T ∧ T.card ≤ 2 then h T else 0) =
        ∑ T ∈ ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}} : Finset (Finset (Fin 4))),
          (if indexSupport idx ⊆ T ∧ T.card ≤ 2 then h T else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    have hzero : h T = 0 := by dsimp only [h]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hT]
    simp [hzero]
  rw [hsub, sum_three_finsets]; simp [h]

/-- Disproof of the `H`-matrix claim in Corollary 3 (`JMPv2.tex` lines 940–945) under **all**
standing hypotheses including Remark 2's strict diagonal condition `s_{kk}(𝒜(ρ)) < ‖a_{k⋯k}‖`:
the equal spin-1 mixture `ρ = (1/3)(|+x⟩⟨+x|^{⊗2} + |+y⟩⟨+y|^{⊗2} + |+z⟩⟨+z|^{⊗2})` has a Qi–Xu–Xu
strongly symmetric hierarchically dominated nonnegative representation tensor with strictly
positive diagonals `(1, 1/3, 1/3, 1/3)` and `s_{kk} = 0`, yet its tensor-generated matrix has
`M(A) *ᵥ (1, 1, 1, 1)ᵀ = 0` (`det M(A) = 0`), so it is not an `H`-matrix. -/
theorem not_corollary_3_tgm_isHMatrix :
    ∃ ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
      IsSpinState 2 ρ ∧
      IsHierarchicallyDominatedNonneg (spinRepTensor 2 ρ) ∧
      (∀ k : Fin 4,
        tgmWeight (le_refl 2) (spinRepTensor 2 ρ) k k < ‖spinRepTensor 2 ρ (fun _ ↦ k)‖) ∧
      ¬ (tensorGeneratedMatrix (le_refl 2) (spinRepTensor 2 ρ)).IsHMatrix := by
  have hdiag_val : ∀ k : Fin 4,
      spinRepTensor 2 axesMixtureSpinOne (fun _ ↦ k) = if k = 0 then 1 else 1 / 3 := fun k ↦ by
    rw [spinRepTensor_axesMixtureSpinOne, Fin.sum_univ_three, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, fin_succ_two_eq]
    have hsupp : indexSupport (fun _ : Fin 2 ↦ k) = {k} := by
      ext v; simp [mem_indexSupport_iff, eq_comm]
    rw [hsupp]; fin_cases k <;> norm_num
  have htgm_val : ∀ i j : Fin 4,
      tensorGeneratedMatrix (le_refl 2) (spinRepTensor 2 axesMixtureSpinOne) i j =
        if i = j then (if i = 0 then 1 else 1 / 3)
        else if i = 0 ∨ j = 0 then 1 / 3 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      rw [tensorGeneratedMatrix_apply_self, tgmWeight_self_eq_zero_two, sub_zero, hdiag_val]
      by_cases hi : i = 0 <;> simp [hi]
    · rw [tensorGeneratedMatrix_apply_ne _ _ hij, tgmWeight_def]
      have herase : Finset.univ.erase (⟨0, by omega⟩ : Fin 2) = {1} := by decide
      rw [herase, Finset.sum_singleton]
      have hsingle :
          ∑ idx : Fin 2 → Fin 4,
            (if idx ⟨0, by omega⟩ = i ∧ idx 1 = j ∧ ¬ IsDiagIndex idx then
              ‖spinRepTensor 2 axesMixtureSpinOne idx‖ else 0) =
            ‖spinRepTensor 2 axesMixtureSpinOne ![i, j]‖ := by
        rw [Finset.sum_eq_single ![i, j]]
        · have hnd : ¬ IsDiagIndex (![i, j] : Fin 2 → Fin 4) := fun hd ↦
            hij ((isDiagIndex_def _).mp hd 0 1)
          simp [hnd]
        · intro idx _ hne; split_ifs with h
          · exfalso; apply hne; funext k; fin_cases k <;> [exact h.1; exact h.2.1]
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsingle, spinRepTensor_axesMixtureSpinOne, Fin.sum_univ_three, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, fin_succ_two_eq]
      have hsupp : indexSupport (![i, j] : Fin 2 → Fin 4) = {i, j} := by
        ext v; simp [mem_indexSupport_iff, Fin.exists_fin_two, eq_comm]
      rw [hsupp]
      fin_cases i <;> fin_cases j <;> simp [Finset.insert_subset_iff]; norm_num
  have hnotH :
      ¬ (tensorGeneratedMatrix (le_refl 2) (spinRepTensor 2 axesMixtureSpinOne)).IsHMatrix := by
    intro hH
    set A := tensorGeneratedMatrix (le_refl 2) (spinRepTensor 2 axesMixtureSpinOne)
    have hmul : A.comparisonMatrix *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_one, Fin.sum_univ_four]
      have hcomp : ∀ r c : Fin 4, A.comparisonMatrix r c =
          if r = c then (if r = 0 then 1 else 1 / 3)
          else -(if r = 0 ∨ c = 0 then (1 / 3 : ℝ) else 0) := fun r c ↦ by
        by_cases hrc : r = c
        · subst hrc; rw [Matrix.comparisonMatrix_apply_self, htgm_val]
          by_cases hr : r = 0 <;> simp [hr]
        · rw [Matrix.comparisonMatrix_apply_ne _ hrc, htgm_val]
          simp only [hrc, ↓reduceIte]; split_ifs <;> norm_num
      simp_rw [hcomp]; fin_cases i <;> norm_num
    have hunit : IsUnit A.comparisonMatrix :=
      (Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (ne_of_gt hH.det_comparisonMatrix_pos))
    obtain ⟨B, hBA⟩ := hunit.exists_left_inv
    have h1 : (fun _ : Fin 4 ↦ (1 : ℝ)) = 0 := by
      calc (fun _ : Fin 4 ↦ (1 : ℝ)) = (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ (fun _ ↦ 1) := by simp
        _ = (B * A.comparisonMatrix) *ᵥ (fun _ ↦ 1) := by rw [hBA]
        _ = B *ᵥ (A.comparisonMatrix *ᵥ (fun _ ↦ 1)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    exact one_ne_zero (congrFun h1 0)
  refine ⟨axesMixtureSpinOne, isSpinState_axesMixtureSpinOne,
    isHierarchicallyDominatedNonneg_axesMixtureSpinOne, fun k ↦ ?_, hnotH⟩
  rw [tgmWeight_self_eq_zero_two, hdiag_val]; by_cases hk : k = 0 <;> simp [hk]

/-- Disproof of the TGM copositivity claim in Corollary 3 (`JMPv2.tex` lines 940–945) for higher
integer spin `j = 2` (`m = 4`): the coherent spin-2 state `|+z⟩⟨+z|^{⊗ 4}` has a Qi–Xu–Xu strongly
symmetric hierarchically dominated nonnegative representation tensor (`h {0, 3} = 1`), yet its
tensor-generated matrix has `(0, 0)` entry `1 - 3 = -2 < 0`, so `e₀ᵀ A e₀ < 0`. -/
theorem not_corollary_3_tgm_copositive_spin_two :
    ∃ ρ : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ,
      IsSpinState 4 ρ ∧
      IsHierarchicallyDominatedNonneg (spinRepTensor 4 ρ) ∧
      ∃ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) ∧
        dotProduct x ((tensorGeneratedMatrix (by omega) (spinRepTensor 4 ρ)) *ᵥ x) < 0 := by
  let ρ : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ := spinCoherentDensity 4 (axisUnitVec 2)
  have hρ : IsSpinState 4 ρ := isSpinState_spinCoherentDensity 4 (axisUnitVec_norm 2)
  have hhd : IsHierarchicallyDominatedNonneg (spinRepTensor 4 ρ) := by
    rw [isHierarchicallyDominatedNonneg_def]
    refine ⟨fun T ↦ if T = ({0, 3} : Finset (Fin 4)) then 1 else 0,
      fun T ↦ by dsimp only; split_ifs <;> norm_num, fun idx ↦ ?_⟩
    rw [spinRepTensor_axisCoherent, fin_succ_two_eq]
    have hmem : ({0, 3} : Finset (Fin 4)) ∈
        Finset.univ.filter (fun T : Finset (Fin 4) ↦ indexSupport idx ⊆ T ∧ T.card ≤ 4) ↔
        indexSupport idx ⊆ ({0, 3} : Finset (Fin 4)) := by simp
    rw [Finset.sum_ite_eq', if_congr hmem rfl rfl]
  have hs00 : (2 : ℝ) ≤ tgmWeight (by omega : 2 ≤ 4) (spinRepTensor 4 ρ) 0 0 := by
    rw [tgmWeight_def]
    have hinner : ∀ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 4),
        (2 : ℝ) ≤ ∑ idx : Fin 4 → Fin 4,
          if idx ⟨0, by omega⟩ = 0 ∧ idx k = 0 ∧ ¬ IsDiagIndex idx then
            ‖spinRepTensor 4 ρ idx‖ else 0 := fun k hk ↦ by
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      let idx₁ : Fin 4 → Fin 4 := fun t ↦ if t = 0 ∨ t = k then 0 else 3
      let idx₂ : Fin 4 → Fin 4 := fun t ↦
        if t = 0 ∨ t = k then 0 else if t = (if k = 1 then 2 else 1) then 0 else 3
      have hne12 : idx₁ ≠ idx₂ := fun heq ↦ by
        have ht := congrFun heq (if k = 1 then 2 else 1)
        fin_cases k <;> simp [idx₁, idx₂] at ht
      have hval1 : (if idx₁ ⟨0, by omega⟩ = 0 ∧ idx₁ k = 0 ∧ ¬ IsDiagIndex idx₁ then
          ‖spinRepTensor 4 ρ idx₁‖ else 0) = 1 := by
        have hnd : ¬ IsDiagIndex idx₁ := fun hd ↦ by
          have := (isDiagIndex_def _).mp hd 0 (if k = 1 then 2 else 1)
          fin_cases k <;> simp_all [idx₁]
        have hsub : indexSupport idx₁ ⊆ ({0, 3} : Finset (Fin 4)) := fun v hv ↦ by
          obtain ⟨t, rfl⟩ := mem_indexSupport_iff.mp hv; dsimp only [idx₁]; split_ifs <;> decide
        have h00 : idx₁ ⟨0, by omega⟩ = 0 := by simp [idx₁]
        have hkk : idx₁ k = 0 := by simp [idx₁]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h00, hkk, hnd⟩ h,
          spinRepTensor_axisCoherent, fin_succ_two_eq, ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
        norm_num
      have hval2 : (if idx₂ ⟨0, by omega⟩ = 0 ∧ idx₂ k = 0 ∧ ¬ IsDiagIndex idx₂ then
          ‖spinRepTensor 4 ρ idx₂‖ else 0) = 1 := by
        have hnd : ¬ IsDiagIndex idx₂ := fun hd ↦ by
          have := (isDiagIndex_def _).mp hd 0 (if k = 3 then 2 else 3)
          fin_cases k <;> simp_all [idx₂]
        have hsub : indexSupport idx₂ ⊆ ({0, 3} : Finset (Fin 4)) := fun v hv ↦ by
          obtain ⟨t, rfl⟩ := mem_indexSupport_iff.mp hv; dsimp only [idx₂]; split_ifs <;> decide
        have h00 : idx₂ ⟨0, by omega⟩ = 0 := by simp [idx₂]
        have hkk : idx₂ k = 0 := by simp [idx₂]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h00, hkk, hnd⟩ h,
          spinRepTensor_axisCoherent, fin_succ_two_eq, ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
        norm_num
      calc (2 : ℝ) = ∑ idx ∈ ({idx₁, idx₂} : Finset (Fin 4 → Fin 4)),
            (if idx ⟨0, by omega⟩ = 0 ∧ idx k = 0 ∧ ¬ IsDiagIndex idx then
              ‖spinRepTensor 4 ρ idx‖ else 0) := by
              rw [Finset.sum_pair hne12, hval1, hval2]; norm_num
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
    have hsum := Finset.sum_le_sum hinner
    have hcard : (Finset.univ.erase (⟨0, by omega⟩ : Fin 4)).card = 3 := by decide
    simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
    have hmul : (1 / ((4 - 1 : ℕ) : ℝ)) * (3 * 2) ≤ _ :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith [show (1 / ((4 - 1 : ℕ) : ℝ)) * (3 * 2) = 2 by norm_num]
  refine ⟨ρ, hρ, hhd, ![1, 0, 0, 0], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  have hquad :
      dotProduct (![1, 0, 0, 0] : Fin 4 → ℝ)
        ((tensorGeneratedMatrix (by omega) (spinRepTensor 4 ρ)) *ᵥ ![1, 0, 0, 0]) =
        tensorGeneratedMatrix (by omega) (spinRepTensor 4 ρ) 0 0 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  rw [hquad, tensorGeneratedMatrix_apply_self, spinRepTensor_zero hρ, norm_one]; linarith

/-- Non-vacuity witness for Corollary 3 under all standing hypotheses: the maximally mixed spin-1
state `maxMixedSpinOne` is a spin-1 state whose representation tensor is Qi–Xu–Xu strongly
symmetric hierarchically dominated nonnegative (`h {0} = 1`, `h {1} = h {2} = h {3} = 1/3`),
satisfies Remark 2 strictly (`s_{kk} = 0 < ‖a_{kk}‖`), and has an `H`-matrix tensor-generated
matrix. -/
theorem corollary_3_nonvacuity_spin_one :
    ∃ ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
      IsSpinState 2 ρ ∧
      IsHierarchicallyDominatedNonneg (spinRepTensor 2 ρ) ∧
      (∀ k : Fin 4,
        tgmWeight (le_refl 2) (spinRepTensor 2 ρ) k k < ‖spinRepTensor 2 ρ (fun _ ↦ k)‖) ∧
      (tensorGeneratedMatrix (le_refl 2) (spinRepTensor 2 ρ)).IsHMatrix := by
  have hhd : IsHierarchicallyDominatedNonneg (spinRepTensor 2 maxMixedSpinOne) := by
    rw [isHierarchicallyDominatedNonneg_def]
    let h : Finset (Fin 4) → ℝ := fun T ↦
      if T = {0} then 1 else if T = {1} ∨ T = {2} ∨ T = {3} then 1 / 3 else 0
    refine ⟨h, fun T ↦ by dsimp only [h]; split_ifs <;> norm_num, fun idx ↦ ?_⟩
    rw [spinRepTensor_maxMixedSpinOne, Finset.sum_filter]
    have hsub :
        ∑ T : Finset (Fin 4), (if indexSupport idx ⊆ T ∧ T.card ≤ 2 then h T else 0) =
          ∑ T ∈ ({({0} : Finset (Fin 4)), {1}, {2}, {3}} : Finset (Finset (Fin 4))),
            (if indexSupport idx ⊆ T ∧ T.card ≤ 2 then h T else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT; push Not at hT
      have hzero : h T = 0 := by dsimp only [h]; simp [hT.1, hT.2.1, hT.2.2.1, hT.2.2.2]
      simp [hzero]
    rw [hsub, sum_four_finsets (by decide) (by decide) (by decide)]
    have hsupp : indexSupport idx = {idx 0, idx 1} := by
      ext v; simp [mem_indexSupport_iff, Fin.exists_fin_two, eq_comm]
    have hpair_sub : ∀ x y z : Fin 4, ({x, y} : Finset (Fin 4)) ⊆ {z} ↔ x = z ∧ y = z := by decide
    rw [hsupp]; simp_rw [hpair_sub]
    generalize idx 0 = a; generalize idx 1 = b; fin_cases a <;> fin_cases b <;> simp [h]
  refine ⟨maxMixedSpinOne, isSpinState_maxMixedSpinOne, hhd, fun k ↦ ?_,
    isHMatrix_tgm_maxMixedSpinOne⟩
  rw [tgmWeight_self_eq_zero_two, spinRepTensor_maxMixedSpinOne]; by_cases hk : k = 0 <;> simp [hk]

/-- Valid parts of Corollary 3 (`JMPv2.tex` lines 940–945) for **all** integer spins `j ≥ 1`,
derived solely from the Qi–Xu–Xu (2014) strongly symmetric hierarchically dominated nonnegative
hypothesis on `𝒜(ρ)`: (1) the tensor-generated matrix is symmetric; (2) `𝒜(ρ)` is completely
positive (`∑_t (u^{(t)})^{⊗ 2j}` with `u^{(t)} ≥ 0`); (3) `𝒜(ρ)` is positive semidefinite;
(4) `ρ` is a classical spin-`j` state (for every integer `j ≥ 1`); (5) the tensor-generated
matrix is copositive whenever `s_{kk} ≤ ‖a_{k⋯k}‖` (in particular unconditionally for `j = 1`). -/
theorem corollary_3_valid_of_isHierarchicallyDominatedNonneg {j : ℕ} (hj : 1 ≤ j)
    {ρ : Matrix (Fin (2 * j) → Fin 2) (Fin (2 * j) → Fin 2) ℂ}
    (hρ : IsSpinState (2 * j) ρ)
    (hhd : IsHierarchicallyDominatedNonneg (spinRepTensor (2 * j) ρ)) :
    (tensorGeneratedMatrix (by omega) (spinRepTensor (2 * j) ρ)).IsSymm ∧
    (∃ (r : ℕ) (u : Fin r → Fin 4 → ℝ),
      (∀ t i, 0 ≤ u t i) ∧
      ∀ idx : Fin (2 * j) → Fin 4,
        spinRepTensor (2 * j) ρ idx = ∑ t : Fin r, ∏ k : Fin (2 * j), u t (idx k)) ∧
    IsPositiveSemidefiniteTensor (spinRepTensor (2 * j) ρ) ∧
    IsClassicalSpinState (2 * j) ρ ∧
    ((∀ k : Fin 4,
        tgmWeight (by omega) (spinRepTensor (2 * j) ρ) k k ≤
          ‖spinRepTensor (2 * j) ρ (fun _ ↦ k)‖) →
      ∀ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) →
        0 ≤ dotProduct x
          ((tensorGeneratedMatrix (by omega) (spinRepTensor (2 * j) ρ)) *ᵥ x)) ∧
    (j = 1 → ∀ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) →
      0 ≤ dotProduct x
        ((tensorGeneratedMatrix (by omega) (spinRepTensor (2 * j) ρ)) *ᵥ x)) := by
  have hsymm := isSymm_tensorGeneratedMatrix_of_isStronglySymmetric (by omega)
    hhd.isStronglySymmetric
  have hcp := hhd.completelyPositive (by omega)
  have hpsd := hhd.isPositiveSemidefiniteTensor (by omega) ⟨j, by omega⟩
  have hcop :
      (∀ k : Fin 4,
        tgmWeight (by omega) (spinRepTensor (2 * j) ρ) k k ≤
          ‖spinRepTensor (2 * j) ρ (fun _ ↦ k)‖) →
      ∀ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) →
        0 ≤ dotProduct x
          ((tensorGeneratedMatrix (by omega) (spinRepTensor (2 * j) ρ)) *ᵥ x) :=
    fun hstand x hx ↦ tensorGeneratedMatrix_copositive (by omega) hstand hx
  have hcop1 :
      j = 1 → ∀ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) →
        0 ≤ dotProduct x
          ((tensorGeneratedMatrix (by omega) (spinRepTensor (2 * j) ρ)) *ᵥ x) := by
    rintro rfl x hx
    exact hcop (fun k ↦ by rw [tgmWeight_self_eq_zero_two]; exact norm_nonneg _) x hx
  have hcl : IsClassicalSpinState (2 * j) ρ := by
    rcases eq_or_lt_of_le hj with rfl | hj2
    · exact isClassicalSpinState_two_of_isPositiveSemidefiniteTensor hρ hpsd
    · obtain ⟨h, hh, hrep⟩ := (isHierarchicallyDominatedNonneg_def _).mp hhd
      have hrep' : ∀ idx : Fin (2 * j) → Fin 4,
          spinRepTensor (2 * j) ρ idx =
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 4) ↦ indexSupport idx ⊆ T), h T := by
        intro idx; rw [hrep idx]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext T; have hcard : T.card ≤ 2 * j := (Finset.card_le_univ T).trans (by simp; omega)
        simp [hcard]
      have hswap_a : ∀ a : Fin 3,
          ∑ b : Fin 3,
            ∑ S ∈ Finset.univ.filter
              (fun S : Finset (Fin 4) ↦ (if b = a then {a.succ} else {a.succ, b.succ}) ⊆ S), h S =
            ∑ S ∈ Finset.univ.filter
              (fun S : Finset (Fin 4) ↦ ({0, a.succ} : Finset (Fin 4)) ⊆ S), h S := by
        intro a
        have hswap := spinRepTensor_sum_two_pauli (by omega : 2 ≤ 2 * j) hρ (fun _ ↦ a.succ)
        have hsupp_eq : ∀ b : Fin 3,
            indexSupport (fun k : Fin (2 * j) ↦
              if k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ then b.succ else a.succ) =
            if b = a then {a.succ} else {a.succ, b.succ} := fun b ↦ by
          by_cases hba : b = a
          · subst hba; ext v; simp only [mem_indexSupport_iff, ite_true, ite_self,
              Finset.mem_singleton]
            exact ⟨fun ⟨_, hk⟩ ↦ hk.symm, fun hv ↦ ⟨⟨0, by omega⟩, hv.symm⟩⟩
          · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hba]; ext v
            simp only [mem_indexSupport_iff, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun ⟨k, hk⟩ ↦ by subst hk; split_ifs <;> simp, fun h ↦ h.elim
              (fun hv ↦ hv ▸ ⟨⟨2, by omega⟩, by simp [Fin.ext_iff]⟩)
              (fun hv ↦ hv ▸ ⟨⟨0, by omega⟩, by simp⟩)⟩
        have hsupp_rhs :
            indexSupport (fun k : Fin (2 * j) ↦
              if k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ then (0 : Fin 4) else a.succ) =
            {0, a.succ} := by
          ext v; simp only [mem_indexSupport_iff, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨k, hk⟩ ↦ by subst hk; split_ifs <;> simp, fun h ↦ h.elim
            (fun hv ↦ hv ▸ ⟨⟨0, by omega⟩, by simp⟩)
            (fun hv ↦ hv ▸ ⟨⟨2, by omega⟩, by simp [Fin.ext_iff]⟩)⟩
        simp_rw [hrep', hsupp_eq, hsupp_rhs] at hswap
        exact hswap
      have hzero_no0 : ∀ (a : Fin 3) (T : Finset (Fin 4)), a.succ ∈ T → (0 : Fin 4) ∉ T →
          h T = 0 := by
        intro a T haT h0T
        have hsplit :
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ ({a.succ} : Finset (Fin 4)) ⊆ S),
                h S =
              ∑ S ∈ Finset.univ.filter
                  (fun S : Finset (Fin 4) ↦ ({0, a.succ} : Finset (Fin 4)) ⊆ S), h S +
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ a.succ ∈ S ∧ (0 : Fin 4) ∉ S),
                h S := by
          rw [← Finset.sum_union]
          · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.singleton_subset_iff, Finset.insert_subset_iff]; tauto
          · rw [Finset.disjoint_filter]; intro S _ h1 h2; exact h2.2 (h1 (by simp))
        have hba_term :
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ ({a.succ} : Finset (Fin 4)) ⊆ S),
                h S ≤
              ∑ b : Fin 3,
                ∑ S ∈ Finset.univ.filter
                  (fun S : Finset (Fin 4) ↦ (if b = a then {a.succ} else {a.succ, b.succ}) ⊆ S),
                  h S := by
          simpa using Finset.single_le_sum
            (f := fun b : Fin 3 ↦
              ∑ S ∈ Finset.univ.filter
                (fun S : Finset (Fin 4) ↦ (if b = a then {a.succ} else {a.succ, b.succ}) ⊆ S), h S)
            (fun b _ ↦ Finset.sum_nonneg fun S _ ↦ hh S) (Finset.mem_univ a)
        have hnn : 0 ≤ ∑ S ∈ Finset.univ.filter
            (fun S : Finset (Fin 4) ↦ a.succ ∈ S ∧ (0 : Fin 4) ∉ S), h S :=
          Finset.sum_nonneg fun S _ ↦ hh S
        have hsum_zero :
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ a.succ ∈ S ∧ (0 : Fin 4) ∉ S),
              h S = 0 := by linarith [hswap_a a]
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun S _ ↦ hh S)).mp hsum_zero T
          (Finset.mem_filter.mpr ⟨Finset.mem_univ T, haT, h0T⟩)
      have hzero_pair : ∀ (a b : Fin 3) (T : Finset (Fin 4)), a ≠ b → a.succ ∈ T → b.succ ∈ T →
          h T = 0 := by
        intro a b T hab haT hbT
        have hle_sum :
            (∑ S ∈ Finset.univ.filter
                (fun S : Finset (Fin 4) ↦ ({a.succ} : Finset (Fin 4)) ⊆ S), h S) +
              ∑ S ∈ Finset.univ.filter
                (fun S : Finset (Fin 4) ↦ ({a.succ, b.succ} : Finset (Fin 4)) ⊆ S), h S ≤
              ∑ c : Fin 3,
                ∑ S ∈ Finset.univ.filter
                  (fun S : Finset (Fin 4) ↦ (if c = a then {a.succ} else {a.succ, c.succ}) ⊆ S),
                  h S := by
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({a, b} : Finset (Fin 3)))
            (f := fun c : Fin 3 ↦
              ∑ S ∈ Finset.univ.filter
                (fun S : Finset (Fin 4) ↦ (if c = a then {a.succ} else {a.succ, c.succ}) ⊆ S), h S)
            (fun c _ _ ↦ Finset.sum_nonneg fun S _ ↦ hh S)
          simp only [Finset.sum_pair hab, ↓reduceIte, hab.symm] at hsub
          exact hsub
        have hsub_ge :
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ ({0, a.succ} : Finset (Fin 4)) ⊆ S),
                h S ≤
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ ({a.succ} : Finset (Fin 4)) ⊆ S),
                h S :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun S hS ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_subset_iff,
                Finset.insert_subset_iff] at hS ⊢; exact hS.2) (fun S _ _ ↦ hh S)
        have hnn : 0 ≤ ∑ S ∈ Finset.univ.filter
            (fun S : Finset (Fin 4) ↦ ({a.succ, b.succ} : Finset (Fin 4)) ⊆ S), h S :=
          Finset.sum_nonneg fun S _ ↦ hh S
        have hpair_zero :
            ∑ S ∈ Finset.univ.filter
              (fun S : Finset (Fin 4) ↦ ({a.succ, b.succ} : Finset (Fin 4)) ⊆ S), h S = 0 := by
          linarith [hswap_a a]
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun S _ ↦ hh S)).mp hpair_zero T
          (Finset.mem_filter.mpr ⟨Finset.mem_univ T, by simp [Finset.insert_subset_iff, haT, hbT]⟩)
      have hzero_other : ∀ T : Finset (Fin 4), T.Nonempty →
          T ≠ {0} → T ≠ {0, 1} → T ≠ {0, 2} → T ≠ {0, 3} → h T = 0 := by
        intro T hTne h0 h01 h02 h03
        by_cases h0in : (0 : Fin 4) ∈ T
        · have hne0 : ∃ a : Fin 3, a.succ ∈ T := by
            by_contra hnone; push Not at hnone; apply h0; ext v
            simp only [Finset.mem_singleton]
            refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ h0in⟩
            revert hv; refine Fin.cases (fun _ ↦ rfl) (fun a ha ↦ absurd ha (hnone a)) v
          obtain ⟨a, haT⟩ := hne0
          have hne_a : ∃ b : Fin 3, b ≠ a ∧ b.succ ∈ T := by
            by_contra hnone; push Not at hnone
            have hTeq : T = {0, a.succ} := by
              ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
              refine ⟨fun hv ↦ ?_, fun hv ↦ hv.elim (fun h ↦ h ▸ h0in) (fun h ↦ h ▸ haT)⟩
              revert hv; refine Fin.cases (fun _ ↦ Or.inl rfl) (fun b hb ↦ ?_) v
              by_cases hba : b = a
              · exact Or.inr (congrArg Fin.succ hba)
              · exact absurd hb (hnone b hba)
            fin_cases a <;> [exact h01 hTeq; exact h02 hTeq; exact h03 hTeq]
          obtain ⟨b, hba, hbT⟩ := hne_a
          exact hzero_pair a b T hba.symm haT hbT
        · obtain ⟨v, hvT⟩ := hTne
          revert hvT
          refine Fin.cases (fun h ↦ absurd h h0in) (fun a ha ↦ hzero_no0 a T ha h0in) v
      have hrep_four : ∀ idx : Fin (2 * j) → Fin 4,
          spinRepTensor (2 * j) ρ idx =
            (if indexSupport idx ⊆ ({0} : Finset (Fin 4)) then h {0} else 0) +
            ∑ t : Fin 3,
              if indexSupport idx ⊆ ({0, t.succ} : Finset (Fin 4)) then h {0, t.succ} else 0 := by
        intro idx
        rw [hrep' idx, Finset.sum_filter, Fin.sum_univ_three, Fin.succ_zero_eq_one,
          Fin.succ_one_eq_two, fin_succ_two_eq]
        have hsub_sum :
            ∑ T : Finset (Fin 4), (if indexSupport idx ⊆ T then h T else 0) =
              ∑ T ∈ ({({0} : Finset (Fin 4)), {0, 1}, {0, 2}, {0, 3}} : Finset (Finset (Fin 4))),
                if indexSupport idx ⊆ T then h T else 0 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hT; push Not at hT
          split_ifs with hsub
          · exact hzero_other T ⟨idx ⟨0, by omega⟩, hsub (mem_indexSupport_iff.mpr ⟨_, rfl⟩)⟩
              hT.1 hT.2.1 hT.2.2.1 hT.2.2.2
          · rfl
        rw [hsub_sum, sum_four_finsets (by decide) (by decide) (by decide)]; ring
      have hsum1 : h {0, 1} + h {0, 2} + h {0, 3} = 1 := by
        have hsw := spinRepTensor_sum_two_pauli_eq_one (by omega : 2 ≤ 2 * j) hρ
        have hsupp_a : ∀ a : Fin 3,
            indexSupport (fun k : Fin (2 * j) ↦
              if k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ then a.succ else (0 : Fin 4)) =
            {0, a.succ} := fun a ↦ by
          ext v; simp only [mem_indexSupport_iff, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨k, hk⟩ ↦ by subst hk; split_ifs <;> simp, fun h ↦ h.elim
            (fun hv ↦ hv ▸ ⟨⟨2, by omega⟩, by simp [Fin.ext_iff]⟩)
            (fun hv ↦ hv ▸ ⟨⟨0, by omega⟩, by simp⟩)⟩
        simp_rw [hrep_four, hsupp_a] at hsw
        simp only [Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
          fin_succ_two_eq] at hsw
        have hcalc : ∀ a : Fin 3,
            (if ({0, a.succ} : Finset (Fin 4)) ⊆ {0} then h {0} else 0) +
            ((if ({0, a.succ} : Finset (Fin 4)) ⊆ {0, 1} then h {0, 1} else 0) +
              (if ({0, a.succ} : Finset (Fin 4)) ⊆ {0, 2} then h {0, 2} else 0) +
              (if ({0, a.succ} : Finset (Fin 4)) ⊆ {0, 3} then h {0, 3} else 0)) =
            h {0, a.succ} := fun a ↦ by
          fin_cases a <;>
            simp [show ¬ ({0, 1} : Finset (Fin 4)) ⊆ {0} by decide,
              show ¬ ({0, 2} : Finset (Fin 4)) ⊆ {0} by decide,
              show ¬ ({0, 3} : Finset (Fin 4)) ⊆ {0} by decide,
              show ¬ ({0, 1} : Finset (Fin 4)) ⊆ {0, 2} by decide,
              show ¬ ({0, 1} : Finset (Fin 4)) ⊆ {0, 3} by decide,
              show ¬ ({0, 2} : Finset (Fin 4)) ⊆ {0, 1} by decide,
              show ¬ ({0, 2} : Finset (Fin 4)) ⊆ {0, 3} by decide,
              show ¬ ({0, 3} : Finset (Fin 4)) ⊆ {0, 1} by decide,
              show ¬ ({0, 3} : Finset (Fin 4)) ⊆ {0, 2} by decide]
        have h1 := hcalc 0; have h2 := hcalc 1; have h3 := hcalc 2
        simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, fin_succ_two_eq] at h1 h2 h3
        linarith
      have h0_zero : h {0} = 0 := by
        have htr := spinRepTensor_zero hρ
        rw [hrep_four, Fin.sum_univ_three] at htr
        have hsupp0 : indexSupport (fun _ : Fin (2 * j) ↦ (0 : Fin 4)) = {0} := by
          ext v; simp only [mem_indexSupport_iff, Finset.mem_singleton]
          exact ⟨fun ⟨_, hk⟩ ↦ hk.symm, fun hv ↦ ⟨⟨0, by omega⟩, hv.symm⟩⟩
        rw [hsupp0] at htr
        simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, fin_succ_two_eq, Finset.Subset.refl,
          Finset.singleton_subset_iff, Finset.mem_insert, true_or, ↓reduceIte] at htr
        linarith
      let w : Fin 3 → ℝ := fun t ↦ h {0, t.succ}
      let ρ' : Matrix (Fin (2 * j) → Fin 2) (Fin (2 * j) → Fin 2) ℂ :=
        ∑ t : Fin 3, (w t : ℂ) • spinCoherentDensity (2 * j) (axisUnitVec t)
      have hρ'_cl : IsClassicalSpinState (2 * j) ρ' := by
        rw [isClassicalSpinState_def]
        exact ⟨3, w, axisUnitVec, fun t ↦ hh {0, t.succ},
          by simp [w, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
            fin_succ_two_eq, hsum1],
          axisUnitVec_norm, rfl⟩
      have hρ_eq : ρ = ρ' := by
        rw [← spinRepTensor_eq_iff_eq hρ.isHermitian hρ'_cl.isSpinState.isHermitian]
        ext idx
        rw [hrep_four idx, h0_zero, ite_self, zero_add, spinRepTensor_sum_real_smul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [spinRepTensor_axisCoherent]; dsimp only [w]; split_ifs <;> ring
      exact hρ_eq ▸ hρ'_cl
  exact ⟨hsymm, hcp, hpsd, hcl, hcop, hcop1⟩

end SpinClassicalityCriteria

end Papers.arxiv_2410_18592
