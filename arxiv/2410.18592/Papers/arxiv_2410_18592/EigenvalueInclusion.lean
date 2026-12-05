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

/-!
# Tensor Eigenvalue Inclusion Theorems and Numerical Examples

This module formalizes the tensor eigenvalue inclusion theorems, counterexamples and sharp repairs
for the literal statements, and numerical examples from Section 5 of Xiong and Liu, *The Role of
Tensor-Generated Matrices in Analyzing Spin State Classicality and Tensor H-Eigenvalue
Distributions* (`arXiv:2410.18592`), all under standard Lean axioms.

## Main declarations

* `zero_isEigenvalue_shift_of_isEigenvalue`: if `λ ∈ σ(𝒜)`, then `0 ∈ σ(λ ℐ - 𝒜)`.
* `literalBrauerOvalTensor`, `literalBrauerSetTensor`, `not_theorem_14_literal`,
  `repairedBrauerOvalTensor`, `repairedBrauerSetTensor`,
  `eigenvalueSet_subset_repairedBrauerSetTensor`, `repairedBrauerSetTensor_eq_union_innerDisks`:
  disproof of the literal modified Brauer's Ovals of Cassini inclusion (Theorem 14) and its sharp
  `max 0` repair and equivalent inner-disk union decomposition.
* `literalOstrowskiDiskTensor`, `literalOstrowskiSetTensor`, `not_theorem_16_literal`,
  `modifiedOstrowskiDiskTensor`, `modifiedOstrowskiSetTensor`,
  `eigenvalueSet_subset_modifiedOstrowskiSetTensor`: disproof of the literal Ostrowski set formula
  (Theorem 16) and proof of the repaired modified Ostrowski inclusion matching the paper's proof.
* `modifiedWeightedDiskTensor`, `modifiedWeightedSetTensor`,
  `modifiedOstrowskiSetTensor_subset_modifiedWeightedSetTensor`,
  `eigenvalueSet_subset_modifiedWeightedSetTensor`: weighted row/column-sum inclusion set
  (Corollary 4).
* `literalSTypeDiskTensor`, `literalSTypePairTensor`, `literalSTypeSetTensor`,
  `not_theorem_18_literal`, `repairedSTypeDiskTensor`, `repairedSTypePairTensor`,
  `repairedSTypeSetTensor`, `eigenvalueSet_subset_repairedSTypeSetTensor`: disproof of the literal
  `S`-type inclusion (Theorem 18) with spurious outer absolute values and its sharp repair.
* `literalSingletonPairSet`, `not_corollary_5_literal`, `repairedSingletonSet`,
  `eigenvalueSet_subset_repairedSingletonSet`: disproof and sharp repair of the singleton
  `S`-type corollary (Corollary 5).
* `example1Tensor`, `tensorGeneratedMatrix_example1Tensor`, `example1_eigenvalue_bounds`,
  `example2Tensor`, `tensorGeneratedMatrix_example2Tensor`, `example2_gershgorin_bounds`:
  the two order-4 numerical examples (§5.2), their exact tensor-generated matrices, and verified
  real `H`-eigenvalue localization bounds.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2410_18592

section ShiftHelpers

variable {m : ℕ} {V K : Type*}

/-- If `lam` is an eigenvalue of `A`, then `0` is an eigenvalue of the shifted tensor
`lam • ℐ - A`. -/
theorem zero_isEigenvalue_shift_of_isEigenvalue [Fintype V] [DecidableEq V] [CommRing K]
    (hm : 1 ≤ m) {A : Hypermatrix m V K} {lam : K} (h : A.IsEigenvalue lam) :
    (lam • Hypermatrix.unitTensor m V - A).IsEigenvalue 0 := by
  obtain ⟨x, hx0, hAx⟩ := h
  refine ⟨x, hx0, ?_⟩
  rw [Hypermatrix.contract_sub, Hypermatrix.contract_smul_left, hAx]
  funext i
  simp [Hypermatrix.contract_unitTensor_apply hm, Hypermatrix.powVec_apply]

private theorem shift_diag_apply [DecidableEq V] [SeminormedRing K] (hm : 0 < m)
    (A : Hypermatrix m V K) (lam : K) (i : V) :
    ((lam • Hypermatrix.unitTensor m V - A : Hypermatrix m V K) (fun _ ↦ i)) =
      lam - A (fun _ ↦ i) := by
  simp only [Pi.sub_apply, Pi.smul_apply]
  rw [Hypermatrix.unitTensor_apply_of_pos hm]
  simp

private theorem tgm_shift_diag_apply_self [Fintype V] [DecidableEq V] [SeminormedRing K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) (lam : K) (i : V) :
    tensorGeneratedMatrix hm (lam • Hypermatrix.unitTensor m V - A) i i =
      ‖lam - A (fun _ ↦ i)‖ - tgmWeight hm A i i := by
  rw [tensorGeneratedMatrix_apply_self, shift_diag_apply (by omega),
    tgmWeight_shift_diag hm A lam i i]

private theorem tgm_shift_diag_apply_ne [Fintype V] [DecidableEq V] [SeminormedRing K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) (lam : K) {i j : V} (hij : i ≠ j) :
    tensorGeneratedMatrix hm (lam • Hypermatrix.unitTensor m V - A) i j =
      tensorGeneratedMatrix hm A i j := by
  rw [tensorGeneratedMatrix_apply_ne hm _ hij, tensorGeneratedMatrix_apply_ne hm _ hij,
    tgmWeight_shift_diag hm A lam i j]

private theorem offDiagRowSum_tgm_shift_diag [Fintype V] [DecidableEq V] [SeminormedRing K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) (lam : K) (i : V) :
    (tensorGeneratedMatrix hm (lam • Hypermatrix.unitTensor m V - A)).offDiagRowSum i =
      (tensorGeneratedMatrix hm A).offDiagRowSum i := by
  rw [offDiagRowSum_tensorGeneratedMatrix, offDiagRowSum_tensorGeneratedMatrix]
  exact Finset.sum_congr rfl fun j _ ↦ tgmWeight_shift_diag hm A lam i j

private theorem offDiagColSum_tgm_shift_diag [Fintype V] [DecidableEq V] [SeminormedRing K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) (lam : K) (i : V) :
    (tensorGeneratedMatrix hm (lam • Hypermatrix.unitTensor m V - A)).offDiagColSum i =
      (tensorGeneratedMatrix hm A).offDiagColSum i := by
  rw [offDiagColSum_tensorGeneratedMatrix, offDiagColSum_tensorGeneratedMatrix]
  exact Finset.sum_congr rfl fun j _ ↦ tgmWeight_shift_diag hm A lam j i

private theorem ostrowskiRadius_tgm_shift_diag [Fintype V] [DecidableEq V] [SeminormedRing K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) (lam : K) (γ : ℝ) (i : V) :
    (tensorGeneratedMatrix hm (lam • Hypermatrix.unitTensor m V - A)).ostrowskiRadius γ i =
      (tensorGeneratedMatrix hm A).ostrowskiRadius γ i := by
  rw [Matrix.ostrowskiRadius_def, Matrix.ostrowskiRadius_def,
    offDiagRowSum_tgm_shift_diag, offDiagColSum_tgm_shift_diag]

private theorem offDiagRowSumS_tgm_shift_diag [Fintype V] [DecidableEq V] [SeminormedRing K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) (lam : K) (S : Finset V) (i : V) :
    offDiagRowSumS (tensorGeneratedMatrix hm (lam • Hypermatrix.unitTensor m V - A)) S i =
      offDiagRowSumS (tensorGeneratedMatrix hm A) S i := by
  rw [offDiagRowSumS_def, offDiagRowSumS_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [tgm_shift_diag_apply_ne hm A lam hij]

private theorem offDiagRowSumComplS_tgm_shift_diag [Fintype V] [DecidableEq V] [SeminormedRing K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) (lam : K) (S : Finset V) (i : V) :
    offDiagRowSumComplS (tensorGeneratedMatrix hm (lam • Hypermatrix.unitTensor m V - A)) S i =
      offDiagRowSumComplS (tensorGeneratedMatrix hm A) S i := by
  rw [offDiagRowSumComplS_def, offDiagRowSumComplS_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [tgm_shift_diag_apply_ne hm A lam hij]

end ShiftHelpers

section FiniteSupportHelpers

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private def equivTuple4 (V : Type*) : (Fin 4 → V) ≃ V × V × V × V where
  toFun idx := (idx 0, idx 1, idx 2, idx 3)
  invFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  left_inv idx := by funext k; fin_cases k <;> rfl
  right_inv _ := rfl

private theorem equivTuple4_symm_apply {V : Type*} (t : V × V × V × V) :
    (equivTuple4 V).symm t = ![t.1, t.2.1, t.2.2.1, t.2.2.2] := rfl

private theorem isDiagIndex_four_iff {V : Type*} (idx : Fin 4 → V) :
    IsDiagIndex idx ↔ idx 0 = idx 1 ∧ idx 0 = idx 2 ∧ idx 0 = idx 3 := by
  rw [isDiagIndex_def]
  constructor
  · intro h; exact ⟨h 0 1, h 0 2, h 0 3⟩
  · rintro ⟨h1, h2, h3⟩ a b
    fin_cases a <;> fin_cases b <;> simp_all

private theorem isDiagIndex_equivTuple4_symm_iff {V : Type*} (t : V × V × V × V) :
    IsDiagIndex ((equivTuple4 V).symm t) ↔ t.1 = t.2.1 ∧ t.1 = t.2.2.1 ∧ t.1 = t.2.2.2 := by
  rw [isDiagIndex_four_iff, equivTuple4_symm_apply]
  rfl

/-- Compute `tgmWeight` for an order-4 real tensor supported off the diagonal on a duplicate-free
list `L` of 4-tuples with natural-number entry norms `w`. -/
private theorem tgmWeight_four_of_list {V : Type*} [Fintype V] [DecidableEq V]
    (A : Hypermatrix 4 V ℝ) (L : List (V × V × V × V)) (w : V × V × V × V → ℕ)
    (hnd : L.Nodup)
    (hL_off : ∀ t ∈ L, ¬ (t.1 = t.2.1 ∧ t.1 = t.2.2.1 ∧ t.1 = t.2.2.2))
    (hsupp : ∀ idx : Fin 4 → V, ¬ IsDiagIndex idx → equivTuple4 V idx ∉ L → A idx = 0)
    (hnorm : ∀ t ∈ L, ‖A ((equivTuple4 V).symm t)‖ = (w t : ℝ))
    (i j : V) :
    tgmWeight (by omega) A i j =
      (1 / 3 : ℝ) *
        (((L.map fun t ↦
            ((if t.1 = i ∧ t.2.1 = j then 1 else 0) +
             (if t.1 = i ∧ t.2.2.1 = j then 1 else 0) +
             (if t.1 = i ∧ t.2.2.2 = j then 1 else 0)) * w t).sum : ℕ) : ℝ) := by
  rw [tgmWeight_def]
  have herase : Finset.univ.erase (⟨0, by omega⟩ : Fin 4) = {1, 2, 3} := by decide
  have hm1 : (1 : ℝ) / ((4 - 1 : ℕ) : ℝ) = 1 / 3 := by norm_num
  rw [herase, hm1]
  congr 1
  let e := equivTuple4 V
  have hslice : ∀ k : Fin 4,
      (∑ idx : Fin 4 → V,
        if idx ⟨0, by omega⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0) =
      ∑ t ∈ L.toFinset,
        if t.1 = i ∧ (e.symm t) k = j then (w t : ℝ) else 0 := fun k ↦ by
    calc
      (∑ idx : Fin 4 → V,
          if idx ⟨0, by omega⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0)
        = ∑ t : V × V × V × V,
            if (e.symm t) ⟨0, by omega⟩ = i ∧ (e.symm t) k = j ∧ ¬ IsDiagIndex (e.symm t) then
              ‖A (e.symm t)‖
            else 0 := (Equiv.sum_comp e.symm _).symm
      _ = ∑ t ∈ L.toFinset,
            if (e.symm t) ⟨0, by omega⟩ = i ∧ (e.symm t) k = j ∧ ¬ IsDiagIndex (e.symm t) then
              ‖A (e.symm t)‖
            else 0 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ L.toFinset) fun t _ hnot ↦ ?_
          have hnotL : t ∉ L := by simpa using hnot
          split_ifs with h
          · have heq : e (e.symm t) = t := e.apply_symm_apply t
            rw [hsupp (e.symm t) h.2.2 (heq.symm ▸ hnotL), norm_zero]
          · rfl
      _ = ∑ t ∈ L.toFinset,
            if t.1 = i ∧ (e.symm t) k = j then (w t : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have htL : t ∈ L := List.mem_toFinset.mp ht
          have hnd_t : ¬ IsDiagIndex (e.symm t) := by
            rw [isDiagIndex_equivTuple4_symm_iff]
            exact hL_off t htL
          have h0 : (e.symm t) ⟨0, by omega⟩ = t.1 := rfl
          rw [h0]
          by_cases hc : t.1 = i ∧ (e.symm t) k = j
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hc.1, hc.2, hnd_t⟩ h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
            exact hnorm t htL
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.1, h.2.1⟩ hc),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
  have h12 : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
  have h23 : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
  rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton,
    hslice 1, hslice 2, hslice 3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    List.sum_toFinset _ hnd, Nat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  have hk1 : (e.symm t) 1 = t.2.1 := rfl
  have hk2 : (e.symm t) 2 = t.2.2.1 := rfl
  have hk3 : (e.symm t) 3 = t.2.2.2 := rfl
  rw [hk1, hk2, hk3]
  simp only [Function.comp_apply]
  push_cast
  split_ifs <;> ring

end FiniteSupportHelpers

section CounterexampleWitness

private def counterexOffDiagList : List (Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
  [(0, 0, 0, 1), (1, 1, 1, 0)]

/-- Order-4 binary counterexample tensor with diagonal entries `10` and two off-diagonal entries
`1` at `(0, 0, 0, 1)` and `(1, 1, 1, 0)`. -/
private def counterexShiftTensor : Hypermatrix 4 (Fin 2) ℝ :=
  fun idx ↦
    if IsDiagIndex idx then 10
    else if equivTuple4 (Fin 2) idx ∈ counterexOffDiagList then 1
    else 0

private theorem counterexShiftTensor_nonneg : counterexShiftTensor.IsNonneg := by
  intro idx
  simp only [counterexShiftTensor]
  split_ifs <;> norm_num

private theorem counterexShiftTensor_diag (i : Fin 2) :
    counterexShiftTensor (fun _ ↦ i) = 10 := by
  simp [counterexShiftTensor]

private theorem counterexShiftTensor_tgmWeight_eq (i j : Fin 2) :
    tgmWeight (by omega) counterexShiftTensor i j = if i = j then 2 / 3 else 1 / 3 := by
  have hformula := tgmWeight_four_of_list counterexShiftTensor counterexOffDiagList (fun _ ↦ 1)
    (by decide) (by decide)
    (fun idx hnd hnot ↦ by simp [counterexShiftTensor, hnd, hnot])
    (fun t ht ↦ by
      have hnd : ¬ IsDiagIndex ((equivTuple4 (Fin 2)).symm t) := by
        rw [isDiagIndex_equivTuple4_symm_iff]
        have h : ∀ s ∈ counterexOffDiagList, ¬ (s.1 = s.2.1 ∧ s.1 = s.2.2.1 ∧ s.1 = s.2.2.2) := by
          decide
        exact h t ht
      simp [counterexShiftTensor, hnd, ht])
    i j
  have hcount : ∀ a b : Fin 2,
      (counterexOffDiagList.map fun t ↦
        ((if t.1 = a ∧ t.2.1 = b then 1 else 0) +
         (if t.1 = a ∧ t.2.2.1 = b then 1 else 0) +
         (if t.1 = a ∧ t.2.2.2 = b then 1 else 0)) * 1).sum =
      if a = b then 2 else 1 := by decide
  rw [hformula, hcount i j]
  split_ifs <;> norm_num

private theorem counterexShiftTensor_offDiagRowSum (i : Fin 2) :
    (tensorGeneratedMatrix (by omega) counterexShiftTensor).offDiagRowSum i = 1 / 3 := by
  rw [offDiagRowSum_tensorGeneratedMatrix]
  rcases fin2_cases i with rfl | rfl
  · have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [herase, Finset.sum_singleton, counterexShiftTensor_tgmWeight_eq]; norm_num
  · have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [herase, Finset.sum_singleton, counterexShiftTensor_tgmWeight_eq]; norm_num

private theorem counterexShiftTensor_sdd :
    IsStrictlyDiagDominantTensor (by omega) counterexShiftTensor := by
  rw [isStrictlyDiagDominantTensor_iff]
  intro i
  rw [counterexShiftTensor_diag, offDiagSliceSum_eq_tgmWeight_add_sum (by omega),
    ← offDiagRowSum_tensorGeneratedMatrix, counterexShiftTensor_offDiagRowSum,
    counterexShiftTensor_tgmWeight_eq]
  norm_num

private theorem counterexShiftTensor_isEigenvalue_ten :
    counterexShiftTensor.IsEigenvalue (10 : ℝ) := by
  let x : Fin 2 → ℝ := ![1, 0]
  refine ⟨x, fun h ↦ by have := congrFun h 0; norm_num [x] at this, ?_⟩
  funext i
  rw [Hypermatrix.contract_apply_of_pos (by omega)]
  rcases fin2_cases i with rfl | rfl
  · rw [Finset.sum_eq_single (fun _ : Fin 4 ↦ (0 : Fin 2))]
    · simp [counterexShiftTensor_diag, Hypermatrix.powVec_apply, x]
    · intro idx _ hne
      split_ifs with h0
      · by_cases hd : IsDiagIndex idx
        · exfalso; apply hne
          rw [(isDiagIndex_iff_eq_const (by omega) idx).mp hd, h0]
        · by_cases hm : equivTuple4 (Fin 2) idx ∈ counterexOffDiagList
          · simp only [counterexOffDiagList, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with hm | hm
            · have h3 : idx 3 = 1 := congrArg (fun t ↦ t.2.2.2) hm
              have hmem : (3 : Fin 4) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 4) :=
                Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
              rw [Finset.prod_eq_zero hmem (by simp [h3, x]), mul_zero]
            · have h0' : idx 0 = 1 := congrArg Prod.fst hm
              have h01 : (0 : Fin 2) ≠ 1 := by decide
              exact absurd (h0.symm.trans h0') h01
          · simp [counterexShiftTensor, hd, hm]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · simp [x, Hypermatrix.powVec_apply]
    · intro idx _
      split_ifs with h0
      · by_cases hd : IsDiagIndex idx
        · have h1 : idx 1 = 1 := by rw [← h0]; exact (isDiagIndex_def idx).mp hd 1 ⟨0, by omega⟩
          have hmem : (1 : Fin 4) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 4) :=
            Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
          rw [Finset.prod_eq_zero hmem (by simp [h1, x]), mul_zero]
        · by_cases hm : equivTuple4 (Fin 2) idx ∈ counterexOffDiagList
          · simp only [counterexOffDiagList, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with hm | hm
            · have h0' : idx 0 = 0 := congrArg Prod.fst hm
              have h10 : (1 : Fin 2) ≠ 0 := by decide
              exact absurd (h0.symm.trans h0') h10
            · have h1 : idx 1 = 1 := congrArg (fun t ↦ t.2.1) hm
              have hmem : (1 : Fin 4) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 4) :=
                Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
              rw [Finset.prod_eq_zero hmem (by simp [h1, x]), mul_zero]
          · simp [counterexShiftTensor, hd, hm]
      · rfl

end CounterexampleWitness

section BrauerInclusion

variable {m : ℕ} {V K : Type*} [Fintype V] [DecidableEq V]

/-- Literal modified Brauer oval without nonnegativity truncation on the two diagonal factors. -/
def literalBrauerOvalTensor [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (i j : V) : Set K :=
  {z : K |
    (‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i) *
      (‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j) ≤
      (tensorGeneratedMatrix hm A).offDiagRowSum i *
        (tensorGeneratedMatrix hm A).offDiagRowSum j}

theorem literalBrauerOvalTensor_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (i j : V) :
    literalBrauerOvalTensor hm A i j =
      {z : K |
        (‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i) *
          (‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j) ≤
          (tensorGeneratedMatrix hm A).offDiagRowSum i *
            (tensorGeneratedMatrix hm A).offDiagRowSum j} := by rfl

@[simp]
theorem mem_literalBrauerOvalTensor_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {i j : V} {z : K} :
    z ∈ literalBrauerOvalTensor hm A i j ↔
      (‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i) *
        (‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j) ≤
        (tensorGeneratedMatrix hm A).offDiagRowSum i *
          (tensorGeneratedMatrix hm A).offDiagRowSum j := by rfl

/-- Literal modified Brauer set `⋃_{i ≠ j} literalBrauerOvalTensor`. -/
def literalBrauerSetTensor [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) : Set K :=
  ⋃ (i : V) (j : V) (_ : i ≠ j), literalBrauerOvalTensor hm A i j

theorem literalBrauerSetTensor_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) :
    literalBrauerSetTensor hm A =
      ⋃ (i : V) (j : V) (_ : i ≠ j), literalBrauerOvalTensor hm A i j := by rfl

@[simp]
theorem mem_literalBrauerSetTensor_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {z : K} :
    z ∈ literalBrauerSetTensor hm A ↔
      ∃ i j : V, i ≠ j ∧ z ∈ literalBrauerOvalTensor hm A i j := by
  simp [literalBrauerSetTensor_def]

/-- Counterexample refuting the literal modified Brauer inclusion set: a nonnegative strictly
diagonally dominant order-4 tensor with an eigenvalue outside `literalBrauerSetTensor`. -/
theorem not_theorem_14_literal :
    ∃ (A : Hypermatrix 4 (Fin 2) ℝ) (lam : ℝ),
      A.IsNonneg ∧ IsStrictlyDiagDominantTensor (by omega) A ∧
        A.IsEigenvalue lam ∧ lam ∉ literalBrauerSetTensor (by omega) A := by
  refine ⟨counterexShiftTensor, 10, counterexShiftTensor_nonneg,
    counterexShiftTensor_sdd, counterexShiftTensor_isEigenvalue_ten, ?_⟩
  rw [mem_literalBrauerSetTensor_iff]
  rintro ⟨i, j, _, hmem⟩
  rw [mem_literalBrauerOvalTensor_iff, counterexShiftTensor_diag i,
    counterexShiftTensor_diag j, counterexShiftTensor_offDiagRowSum i,
    counterexShiftTensor_offDiagRowSum j, counterexShiftTensor_tgmWeight_eq,
    counterexShiftTensor_tgmWeight_eq] at hmem
  norm_num at hmem

/-- Repaired modified Brauer oval with `max 0` truncation on both diagonal factors. -/
def repairedBrauerOvalTensor [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (i j : V) : Set K :=
  {z : K |
    max 0 (‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i) *
      max 0 (‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j) ≤
      (tensorGeneratedMatrix hm A).offDiagRowSum i *
        (tensorGeneratedMatrix hm A).offDiagRowSum j}

theorem repairedBrauerOvalTensor_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (i j : V) :
    repairedBrauerOvalTensor hm A i j =
      {z : K |
        max 0 (‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i) *
          max 0 (‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j) ≤
          (tensorGeneratedMatrix hm A).offDiagRowSum i *
            (tensorGeneratedMatrix hm A).offDiagRowSum j} := by rfl

@[simp]
theorem mem_repairedBrauerOvalTensor_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {i j : V} {z : K} :
    z ∈ repairedBrauerOvalTensor hm A i j ↔
      max 0 (‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i) *
        max 0 (‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j) ≤
        (tensorGeneratedMatrix hm A).offDiagRowSum i *
          (tensorGeneratedMatrix hm A).offDiagRowSum j := by rfl

/-- Repaired modified Brauer eigenvalue inclusion set `⋃_{i ≠ j} repairedBrauerOvalTensor`. -/
def repairedBrauerSetTensor [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) : Set K :=
  ⋃ (i : V) (j : V) (_ : i ≠ j), repairedBrauerOvalTensor hm A i j

theorem repairedBrauerSetTensor_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) :
    repairedBrauerSetTensor hm A =
      ⋃ (i : V) (j : V) (_ : i ≠ j), repairedBrauerOvalTensor hm A i j := by rfl

@[simp]
theorem mem_repairedBrauerSetTensor_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {z : K} :
    z ∈ repairedBrauerSetTensor hm A ↔
      ∃ i j : V, i ≠ j ∧ z ∈ repairedBrauerOvalTensor hm A i j := by
  simp [repairedBrauerSetTensor_def]

/-- Sharp repair of the modified Brauer's Ovals of Cassini inclusion theorem for higher-order
tensors over any normed field. -/
theorem eigenvalueSet_subset_repairedBrauerSetTensor [Nontrivial V] [NormedField K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) :
    eigenvalueSet A ⊆ repairedBrauerSetTensor hm A := by
  intro lam hlam
  rw [mem_eigenvalueSet_iff] at hlam
  by_contra hnot
  rw [mem_repairedBrauerSetTensor_iff] at hnot
  push Not at hnot
  have hgt : ∀ i j : V, i ≠ j →
      (tensorGeneratedMatrix hm A).offDiagRowSum i *
        (tensorGeneratedMatrix hm A).offDiagRowSum j <
        max 0 (‖lam - A (fun _ ↦ i)‖ - tgmWeight hm A i i) *
          max 0 (‖lam - A (fun _ ↦ j)‖ - tgmWeight hm A j j) := fun i j hij ↦ by
    have := hnot i j hij
    rwa [mem_repairedBrauerOvalTensor_iff, not_le] at this
  have hpos_diag : ∀ i : V, 0 < ‖lam - A (fun _ ↦ i)‖ - tgmWeight hm A i i := fun i ↦ by
    obtain ⟨j, hji⟩ := exists_ne i
    have hprod_pos :
        0 < max 0 (‖lam - A (fun _ ↦ i)‖ - tgmWeight hm A i i) *
          max 0 (‖lam - A (fun _ ↦ j)‖ - tgmWeight hm A j j) :=
      lt_of_le_of_lt
        (mul_nonneg ((tensorGeneratedMatrix hm A).offDiagRowSum_nonneg i)
          ((tensorGeneratedMatrix hm A).offDiagRowSum_nonneg j))
        (hgt i j hji.symm)
    have hm_pos : 0 < max 0 (‖lam - A (fun _ ↦ i)‖ - tgmWeight hm A i i) :=
      pos_of_mul_pos_left hprod_pos (le_max_left 0 _)
    exact (lt_max_iff.mp hm_pos).resolve_left (lt_irrefl 0)
  let B : Hypermatrix m V K := lam • Hypermatrix.unitTensor m V - A
  have hdiag : ∀ i : V, tgmWeight hm B i i ≤ ‖B (fun _ ↦ i)‖ := fun i ↦ by
    dsimp only [B]
    rw [tgmWeight_shift_diag hm A lam i i, shift_diag_apply (by omega)]
    linarith [hpos_diag i]
  have hsdd : IsStrictlyDoublyDiagDominant (tensorGeneratedMatrix hm B) := by
    rw [isStrictlyDoublyDiagDominant_iff]
    intro i j hij
    rw [offDiagRowSum_tgm_shift_diag, offDiagRowSum_tgm_shift_diag,
      tgm_shift_diag_apply_self, tgm_shift_diag_apply_self,
      Real.norm_of_nonneg (hpos_diag i).le, Real.norm_of_nonneg (hpos_diag j).le]
    have hij_gt := hgt i j hij
    rwa [max_eq_right (hpos_diag i).le, max_eq_right (hpos_diag j).le] at hij_gt
  have hHmat : (tensorGeneratedMatrix hm B).IsHMatrix :=
    isHMatrix_of_isStrictlyDoublyDiagDominant hsdd
  have hHten : IsHTensor (by omega) B :=
    isHTensor_of_isHMatrix_tensorGeneratedMatrix hm hdiag hHmat
  exact zero_not_isEigenvalue_of_isHTensor (by omega) hHten
    (zero_isEigenvalue_shift_of_isEigenvalue (by omega) hlam)

/-- The repaired modified Brauer set equals the union of the inner diagonal-weight disks and the
literal modified Brauer set. -/
theorem repairedBrauerSetTensor_eq_union_innerDisks [Nontrivial V] [SeminormedAddCommGroup K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) :
    repairedBrauerSetTensor hm A =
      (⋃ i : V, {z : K | ‖z - A (fun _ ↦ i)‖ ≤ tgmWeight hm A i i}) ∪
        literalBrauerSetTensor hm A := by
  ext z
  simp only [mem_repairedBrauerSetTensor_iff, mem_repairedBrauerOvalTensor_iff,
    Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, mem_literalBrauerSetTensor_iff,
    mem_literalBrauerOvalTensor_iff]
  constructor
  · rintro ⟨i, j, hij, hle⟩
    by_cases hi : ‖z - A (fun _ ↦ i)‖ ≤ tgmWeight hm A i i
    · exact Or.inl ⟨i, hi⟩
    · by_cases hj : ‖z - A (fun _ ↦ j)‖ ≤ tgmWeight hm A j j
      · exact Or.inl ⟨j, hj⟩
      · push Not at hi hj
        rw [max_eq_right (sub_pos.mpr hi).le, max_eq_right (sub_pos.mpr hj).le] at hle
        exact Or.inr ⟨i, j, hij, hle⟩
  · rintro (⟨i, hi⟩ | ⟨i, j, hij, hle⟩)
    · obtain ⟨j, hji⟩ := exists_ne i
      refine ⟨i, j, hji.symm, ?_⟩
      rw [max_eq_left (sub_nonpos.mpr hi), zero_mul]
      exact mul_nonneg ((tensorGeneratedMatrix hm A).offDiagRowSum_nonneg i)
        ((tensorGeneratedMatrix hm A).offDiagRowSum_nonneg j)
    · refine ⟨i, j, hij, ?_⟩
      by_cases hi : ‖z - A (fun _ ↦ i)‖ ≤ tgmWeight hm A i i
      · rw [max_eq_left (sub_nonpos.mpr hi), zero_mul]
        exact mul_nonneg ((tensorGeneratedMatrix hm A).offDiagRowSum_nonneg i)
          ((tensorGeneratedMatrix hm A).offDiagRowSum_nonneg j)
      · by_cases hj : ‖z - A (fun _ ↦ j)‖ ≤ tgmWeight hm A j j
        · rw [max_eq_left (sub_nonpos.mpr hj), mul_zero]
          exact mul_nonneg ((tensorGeneratedMatrix hm A).offDiagRowSum_nonneg i)
            ((tensorGeneratedMatrix hm A).offDiagRowSum_nonneg j)
        · push Not at hi hj
          rw [max_eq_right (sub_pos.mpr hi).le, max_eq_right (sub_pos.mpr hj).le]
          exact hle

end BrauerInclusion

section OstrowskiAndWeightedInclusion

variable {m : ℕ} {V K 𝕜 : Type*} [Fintype V] [DecidableEq V]

/-- Literal modified Ostrowski disk with norm taken inside the diagonal entry and outer norm
applied to the shifted scalar expression. -/
def literalOstrowskiDiskTensor [RCLike 𝕜] (hm : 2 ≤ m)
    (A : Hypermatrix m V 𝕜) (γ : ℝ) (i : V) : Set 𝕜 :=
  {z : 𝕜 |
    ‖z - (‖A (fun _ ↦ i)‖ : 𝕜) + (tgmWeight hm A i i : 𝕜)‖ ≤
      (tensorGeneratedMatrix hm A).ostrowskiRadius γ i}

theorem literalOstrowskiDiskTensor_def [RCLike 𝕜] (hm : 2 ≤ m)
    (A : Hypermatrix m V 𝕜) (γ : ℝ) (i : V) :
    literalOstrowskiDiskTensor hm A γ i =
      {z : 𝕜 |
        ‖z - (‖A (fun _ ↦ i)‖ : 𝕜) + (tgmWeight hm A i i : 𝕜)‖ ≤
          (tensorGeneratedMatrix hm A).ostrowskiRadius γ i} := by rfl

@[simp]
theorem mem_literalOstrowskiDiskTensor_iff [RCLike 𝕜] (hm : 2 ≤ m)
    {A : Hypermatrix m V 𝕜} {γ : ℝ} {i : V} {z : 𝕜} :
    z ∈ literalOstrowskiDiskTensor hm A γ i ↔
      ‖z - (‖A (fun _ ↦ i)‖ : 𝕜) + (tgmWeight hm A i i : 𝕜)‖ ≤
        (tensorGeneratedMatrix hm A).ostrowskiRadius γ i := by rfl

/-- Literal modified Ostrowski set `⋃_i literalOstrowskiDiskTensor`. -/
def literalOstrowskiSetTensor [RCLike 𝕜] (hm : 2 ≤ m)
    (A : Hypermatrix m V 𝕜) (γ : ℝ) : Set 𝕜 :=
  ⋃ i : V, literalOstrowskiDiskTensor hm A γ i

theorem literalOstrowskiSetTensor_def [RCLike 𝕜] (hm : 2 ≤ m)
    (A : Hypermatrix m V 𝕜) (γ : ℝ) :
    literalOstrowskiSetTensor hm A γ = ⋃ i : V, literalOstrowskiDiskTensor hm A γ i := by rfl

@[simp]
theorem mem_literalOstrowskiSetTensor_iff [RCLike 𝕜] (hm : 2 ≤ m)
    {A : Hypermatrix m V 𝕜} {γ : ℝ} {z : 𝕜} :
    z ∈ literalOstrowskiSetTensor hm A γ ↔
      ∃ i : V, z ∈ literalOstrowskiDiskTensor hm A γ i := by
  simp [literalOstrowskiSetTensor_def]

/-- Counterexample refuting the literal modified Ostrowski set formula: for `A = (-10) • ℐ`,
the eigenvalue `-10` lies outside `literalOstrowskiSetTensor`. -/
theorem not_theorem_16_literal :
    ∃ (A : Hypermatrix 2 (Fin 2) ℝ) (lam : ℝ),
      A.IsEigenvalue lam ∧ lam ∉ literalOstrowskiSetTensor (le_refl 2) A (1 / 2) := by
  let A : Hypermatrix 2 (Fin 2) ℝ := (-10 : ℝ) • Hypermatrix.unitTensor 2 (Fin 2)
  have hweight : ∀ i j : Fin 2, tgmWeight (le_refl 2) A i j = 0 := fun i j ↦ by
    rw [tgmWeight_def]
    suffices hsum : ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 2),
        ∑ idx : Fin 2 → Fin 2,
          (if idx ⟨0, by omega⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun idx _ ↦ ?_
    split_ifs with h
    · have hne : ∃ a b : Fin 2, idx a ≠ idx b := by
        have := h.2.2; rw [isDiagIndex_def] at this; push Not at this; exact this
      obtain ⟨a, b, hab⟩ := hne
      have hu : (Hypermatrix.unitTensor 2 (Fin 2) : Hypermatrix 2 (Fin 2) ℝ) idx = 0 := by
        rw [Hypermatrix.unitTensor_def]
        exact Hypermatrix.diagonalTensor_apply_of_ne _ hab
      change ‖((-10 : ℝ) • (Hypermatrix.unitTensor 2 (Fin 2) : Hypermatrix 2 (Fin 2) ℝ)) idx‖ = 0
      rw [Pi.smul_apply, hu, smul_zero, norm_zero]
    · rfl
  have heig : A.IsEigenvalue (-10 : ℝ) := by
    let x : Fin 2 → ℝ := ![1, 0]
    refine ⟨x, fun h ↦ by have := congrFun h 0; norm_num [x] at this, ?_⟩
    funext i
    rw [Hypermatrix.contract_smul_left, Pi.smul_apply, Pi.smul_apply,
      Hypermatrix.contract_unitTensor_apply (show 1 ≤ 2 by omega)]
    simp [Hypermatrix.powVec_apply]
  refine ⟨A, -10, heig, ?_⟩
  rw [mem_literalOstrowskiSetTensor_iff]
  rintro ⟨i, hi⟩
  rw [mem_literalOstrowskiDiskTensor_iff, Matrix.ostrowskiRadius_def,
    offDiagRowSum_tensorGeneratedMatrix, offDiagColSum_tensorGeneratedMatrix] at hi
  simp only [hweight, Finset.sum_const_zero] at hi
  have hdiag : A (fun _ ↦ i) = -10 := by
    change ((-10 : ℝ) • (Hypermatrix.unitTensor 2 (Fin 2) : Hypermatrix 2 (Fin 2) ℝ)) (fun _ ↦ i) =
      -10
    rw [Pi.smul_apply, Hypermatrix.unitTensor_apply_of_pos (show 0 < 2 by omega)]
    norm_num
  rw [hdiag] at hi
  norm_num at hi

/-- Repaired modified Ostrowski disk matching the shifted-matrix proof:
`{z | ‖z - a_{i⋯i}‖ - s_{ii}(𝒜) ≤ P_i(A)^γ Q_i(A)^{1-γ}}`. -/
def modifiedOstrowskiDiskTensor [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (γ : ℝ) (i : V) : Set K :=
  {z : K |
    ‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i ≤
      (tensorGeneratedMatrix hm A).ostrowskiRadius γ i}

theorem modifiedOstrowskiDiskTensor_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (γ : ℝ) (i : V) :
    modifiedOstrowskiDiskTensor hm A γ i =
      {z : K |
        ‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i ≤
          (tensorGeneratedMatrix hm A).ostrowskiRadius γ i} := by rfl

@[simp]
theorem mem_modifiedOstrowskiDiskTensor_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {γ : ℝ} {i : V} {z : K} :
    z ∈ modifiedOstrowskiDiskTensor hm A γ i ↔
      ‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i ≤
        (tensorGeneratedMatrix hm A).ostrowskiRadius γ i := by rfl

/-- Repaired modified Ostrowski eigenvalue inclusion set `⋃_i modifiedOstrowskiDiskTensor`. -/
def modifiedOstrowskiSetTensor [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (γ : ℝ) : Set K :=
  ⋃ i : V, modifiedOstrowskiDiskTensor hm A γ i

theorem modifiedOstrowskiSetTensor_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (γ : ℝ) :
    modifiedOstrowskiSetTensor hm A γ = ⋃ i : V, modifiedOstrowskiDiskTensor hm A γ i := by rfl

@[simp]
theorem mem_modifiedOstrowskiSetTensor_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {γ : ℝ} {z : K} :
    z ∈ modifiedOstrowskiSetTensor hm A γ ↔
      ∃ i : V, z ∈ modifiedOstrowskiDiskTensor hm A γ i := by
  simp [modifiedOstrowskiSetTensor_def]

/-- Repaired modified Ostrowski eigenvalue inclusion theorem for higher-order tensors. -/
theorem eigenvalueSet_subset_modifiedOstrowskiSetTensor [NormedField K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    eigenvalueSet A ⊆ modifiedOstrowskiSetTensor hm A γ := by
  intro lam hlam
  rw [mem_eigenvalueSet_iff] at hlam
  by_contra hnot
  rw [mem_modifiedOstrowskiSetTensor_iff] at hnot
  push Not at hnot
  have hgt : ∀ i : V,
      (tensorGeneratedMatrix hm A).ostrowskiRadius γ i <
        ‖lam - A (fun _ ↦ i)‖ - tgmWeight hm A i i := fun i ↦ by
    have := hnot i
    rwa [mem_modifiedOstrowskiDiskTensor_iff, not_le] at this
  have hpos_diag : ∀ i : V, 0 < ‖lam - A (fun _ ↦ i)‖ - tgmWeight hm A i i := fun i ↦
    lt_of_le_of_lt ((tensorGeneratedMatrix hm A).ostrowskiRadius_nonneg γ i) (hgt i)
  let B : Hypermatrix m V K := lam • Hypermatrix.unitTensor m V - A
  have hdiag : ∀ i : V, tgmWeight hm B i i ≤ ‖B (fun _ ↦ i)‖ := fun i ↦ by
    dsimp only [B]
    rw [tgmWeight_shift_diag hm A lam i i, shift_diag_apply (by omega)]
    linarith [hpos_diag i]
  have hspd : IsStrictlyProdGammaDiagDominant γ (tensorGeneratedMatrix hm B) := by
    rw [isStrictlyProdGammaDiagDominant_iff]
    intro i
    rw [ostrowskiRadius_tgm_shift_diag, tgm_shift_diag_apply_self,
      Real.norm_of_nonneg (hpos_diag i).le]
    exact hgt i
  have hHmat : (tensorGeneratedMatrix hm B).IsHMatrix :=
    isHMatrix_of_isStrictlyProdGammaDiagDominant hγ hspd
  have hHten : IsHTensor (by omega) B :=
    isHTensor_of_isHMatrix_tensorGeneratedMatrix hm hdiag hHmat
  exact zero_not_isEigenvalue_of_isHTensor (by omega) hHten
    (zero_isEigenvalue_shift_of_isEigenvalue (by omega) hlam)

/-- Modified weighted row/column-sum eigenvalue disk
`{z | ‖z - a_{i⋯i}‖ - s_{ii}(𝒜) ≤ γ P_i(A) + (1 - γ) Q_i(A)}`. -/
def modifiedWeightedDiskTensor [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (γ : ℝ) (i : V) : Set K :=
  {z : K |
    ‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i ≤
      γ * (tensorGeneratedMatrix hm A).offDiagRowSum i +
        (1 - γ) * (tensorGeneratedMatrix hm A).offDiagColSum i}

theorem modifiedWeightedDiskTensor_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (γ : ℝ) (i : V) :
    modifiedWeightedDiskTensor hm A γ i =
      {z : K |
        ‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i ≤
          γ * (tensorGeneratedMatrix hm A).offDiagRowSum i +
            (1 - γ) * (tensorGeneratedMatrix hm A).offDiagColSum i} := by rfl

@[simp]
theorem mem_modifiedWeightedDiskTensor_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {γ : ℝ} {i : V} {z : K} :
    z ∈ modifiedWeightedDiskTensor hm A γ i ↔
      ‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i ≤
        γ * (tensorGeneratedMatrix hm A).offDiagRowSum i +
          (1 - γ) * (tensorGeneratedMatrix hm A).offDiagColSum i := by rfl

/-- Modified weighted row/column-sum eigenvalue inclusion set `⋃_i modifiedWeightedDiskTensor`. -/
def modifiedWeightedSetTensor [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (γ : ℝ) : Set K :=
  ⋃ i : V, modifiedWeightedDiskTensor hm A γ i

theorem modifiedWeightedSetTensor_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (γ : ℝ) :
    modifiedWeightedSetTensor hm A γ = ⋃ i : V, modifiedWeightedDiskTensor hm A γ i := by rfl

@[simp]
theorem mem_modifiedWeightedSetTensor_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {γ : ℝ} {z : K} :
    z ∈ modifiedWeightedSetTensor hm A γ ↔
      ∃ i : V, z ∈ modifiedWeightedDiskTensor hm A γ i := by
  simp [modifiedWeightedSetTensor_def]

/-- By weighted AM–GM, the modified Ostrowski set is contained in the modified weighted
row/column-sum set for every `γ ∈ [0, 1]`. -/
theorem modifiedOstrowskiSetTensor_subset_modifiedWeightedSetTensor [SeminormedAddCommGroup K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    modifiedOstrowskiSetTensor hm A γ ⊆ modifiedWeightedSetTensor hm A γ := by
  intro z hz
  rw [mem_modifiedOstrowskiSetTensor_iff] at hz
  rw [mem_modifiedWeightedSetTensor_iff]
  obtain ⟨i, hi⟩ := hz
  refine ⟨i, ?_⟩
  rw [mem_modifiedOstrowskiDiskTensor_iff, Matrix.ostrowskiRadius_def] at hi
  rw [mem_modifiedWeightedDiskTensor_iff]
  exact hi.trans (weighted_am_gm_nonneg
    ((tensorGeneratedMatrix hm A).offDiagRowSum_nonneg i)
    ((tensorGeneratedMatrix hm A).offDiagColSum_nonneg i) hγ.1 hγ.2)

/-- Modified weighted row/column-sum eigenvalue inclusion theorem for higher-order tensors. -/
theorem eigenvalueSet_subset_modifiedWeightedSetTensor [NormedField K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    eigenvalueSet A ⊆ modifiedWeightedSetTensor hm A γ :=
  (eigenvalueSet_subset_modifiedOstrowskiSetTensor hm A hγ).trans
    (modifiedOstrowskiSetTensor_subset_modifiedWeightedSetTensor hm A hγ)

end OstrowskiAndWeightedInclusion

section STypeInclusion

variable {m : ℕ} {V K : Type*} [Fintype V] [DecidableEq V]

/-- Literal `S`-type Gershgorin disk with outer absolute value around
`‖z - a_{i⋯i}‖ - s_{ii}(𝒜)`. -/
def literalSTypeDiskTensor [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (S : Finset V) (i : V) : Set K :=
  {z : K |
    |‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i| ≤
      offDiagRowSumS (tensorGeneratedMatrix hm A) S i}

theorem literalSTypeDiskTensor_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (S : Finset V) (i : V) :
    literalSTypeDiskTensor hm A S i =
      {z : K |
        |‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i| ≤
          offDiagRowSumS (tensorGeneratedMatrix hm A) S i} := by rfl

@[simp]
theorem mem_literalSTypeDiskTensor_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {S : Finset V} {i : V} {z : K} :
    z ∈ literalSTypeDiskTensor hm A S i ↔
      |‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i| ≤
        offDiagRowSumS (tensorGeneratedMatrix hm A) S i := by rfl

/-- Literal `S`-type pair region with outer absolute values around
`‖z - a_{k⋯k}‖ - s_{kk}(𝒜)`. -/
def literalSTypePairTensor [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (S : Finset V) (i j : V) : Set K :=
  {z : K |
    (|‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i| -
        offDiagRowSumS (tensorGeneratedMatrix hm A) S i) *
      (|‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j| -
        offDiagRowSumComplS (tensorGeneratedMatrix hm A) S j) ≤
      offDiagRowSumComplS (tensorGeneratedMatrix hm A) S i *
        offDiagRowSumS (tensorGeneratedMatrix hm A) S j}

theorem literalSTypePairTensor_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (S : Finset V) (i j : V) :
    literalSTypePairTensor hm A S i j =
      {z : K |
        (|‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i| -
            offDiagRowSumS (tensorGeneratedMatrix hm A) S i) *
          (|‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j| -
            offDiagRowSumComplS (tensorGeneratedMatrix hm A) S j) ≤
          offDiagRowSumComplS (tensorGeneratedMatrix hm A) S i *
            offDiagRowSumS (tensorGeneratedMatrix hm A) S j} := by rfl

@[simp]
theorem mem_literalSTypePairTensor_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {S : Finset V} {i j : V} {z : K} :
    z ∈ literalSTypePairTensor hm A S i j ↔
      (|‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i| -
          offDiagRowSumS (tensorGeneratedMatrix hm A) S i) *
        (|‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j| -
          offDiagRowSumComplS (tensorGeneratedMatrix hm A) S j) ≤
        offDiagRowSumComplS (tensorGeneratedMatrix hm A) S i *
          offDiagRowSumS (tensorGeneratedMatrix hm A) S j := by rfl

/-- Literal `S`-type eigenvalue inclusion set. -/
def literalSTypeSetTensor [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (S : Finset V) : Set K :=
  (⋃ i ∈ S, literalSTypeDiskTensor hm A S i) ∪
    (⋃ i ∈ S, ⋃ j ∈ Sᶜ, literalSTypePairTensor hm A S i j)

theorem literalSTypeSetTensor_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (S : Finset V) :
    literalSTypeSetTensor hm A S =
      (⋃ i ∈ S, literalSTypeDiskTensor hm A S i) ∪
        (⋃ i ∈ S, ⋃ j ∈ Sᶜ, literalSTypePairTensor hm A S i j) := by rfl

@[simp]
theorem mem_literalSTypeSetTensor_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {S : Finset V} {z : K} :
    z ∈ literalSTypeSetTensor hm A S ↔
      (∃ i ∈ S, z ∈ literalSTypeDiskTensor hm A S i) ∨
      (∃ i ∈ S, ∃ j ∈ Sᶜ, z ∈ literalSTypePairTensor hm A S i j) := by
  simp [literalSTypeSetTensor_def]

/-- Counterexample refuting the literal `S`-type eigenvalue inclusion theorem with outer absolute
values. -/
theorem not_theorem_18_literal :
    ∃ (A : Hypermatrix 4 (Fin 2) ℝ) (S : Finset (Fin 2)) (lam : ℝ),
      S.Nonempty ∧ A.IsNonneg ∧ IsStrictlyDiagDominantTensor (by omega) A ∧
        A.IsEigenvalue lam ∧ lam ∉ literalSTypeSetTensor (by omega) A S := by
  refine ⟨counterexShiftTensor, {0}, 10, Finset.singleton_nonempty 0,
    counterexShiftTensor_nonneg, counterexShiftTensor_sdd,
    counterexShiftTensor_isEigenvalue_ten, ?_⟩
  have hS0 : offDiagRowSumS (tensorGeneratedMatrix (by omega) counterexShiftTensor) {0} 0 = 0 := by
    rw [offDiagRowSumS_def]; simp
  have hC0 : offDiagRowSumComplS (tensorGeneratedMatrix (by omega) counterexShiftTensor) {0} 0 =
      1 / 3 := by
    have hsum := offDiagRowSumS_add_compl (tensorGeneratedMatrix (by omega) counterexShiftTensor)
      {0} 0
    rw [hS0, zero_add, counterexShiftTensor_offDiagRowSum 0] at hsum
    exact hsum
  have hS1 : offDiagRowSumS (tensorGeneratedMatrix (by omega) counterexShiftTensor) {0} 1 =
      1 / 3 := by
    rw [offDiagRowSumS_def]
    have herase : ({0} : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [herase, Finset.sum_singleton,
      tensorGeneratedMatrix_apply_ne (by omega) _ (by decide : (1 : Fin 2) ≠ 0),
      counterexShiftTensor_tgmWeight_eq]
    norm_num
  have hC1 : offDiagRowSumComplS (tensorGeneratedMatrix (by omega) counterexShiftTensor) {0} 1 =
      0 := by
    have hsum := offDiagRowSumS_add_compl (tensorGeneratedMatrix (by omega) counterexShiftTensor)
      {0} 1
    rw [hS1, counterexShiftTensor_offDiagRowSum 1] at hsum
    linarith
  rw [mem_literalSTypeSetTensor_iff]
  rintro (⟨i, hi, hdisk⟩ | ⟨i, hi, j, hj, hpair⟩)
  · rcases Finset.mem_singleton.mp hi with rfl
    rw [mem_literalSTypeDiskTensor_iff, counterexShiftTensor_diag 0,
      counterexShiftTensor_tgmWeight_eq, hS0] at hdisk
    norm_num at hdisk
  · rcases Finset.mem_singleton.mp hi with rfl
    have hj1 : j = 1 := by
      rcases fin2_cases j with rfl | rfl
      · simp at hj
      · rfl
    subst hj1
    rw [mem_literalSTypePairTensor_iff, counterexShiftTensor_diag 0,
      counterexShiftTensor_diag 1, counterexShiftTensor_tgmWeight_eq,
      counterexShiftTensor_tgmWeight_eq, hS0, hC0, hS1, hC1] at hpair
    norm_num at hpair

/-- Repaired `S`-type Gershgorin disk without spurious outer absolute value. -/
def repairedSTypeDiskTensor [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (S : Finset V) (i : V) : Set K :=
  {z : K |
    ‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i ≤
      offDiagRowSumS (tensorGeneratedMatrix hm A) S i}

theorem repairedSTypeDiskTensor_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (S : Finset V) (i : V) :
    repairedSTypeDiskTensor hm A S i =
      {z : K |
        ‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i ≤
          offDiagRowSumS (tensorGeneratedMatrix hm A) S i} := by rfl

@[simp]
theorem mem_repairedSTypeDiskTensor_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {S : Finset V} {i : V} {z : K} :
    z ∈ repairedSTypeDiskTensor hm A S i ↔
      ‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i ≤
        offDiagRowSumS (tensorGeneratedMatrix hm A) S i := by rfl

/-- Repaired `S`-type pair region without spurious outer absolute values. -/
def repairedSTypePairTensor [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (S : Finset V) (i j : V) : Set K :=
  {z : K |
    (‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i -
        offDiagRowSumS (tensorGeneratedMatrix hm A) S i) *
      (‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j -
        offDiagRowSumComplS (tensorGeneratedMatrix hm A) S j) ≤
      offDiagRowSumComplS (tensorGeneratedMatrix hm A) S i *
        offDiagRowSumS (tensorGeneratedMatrix hm A) S j}

theorem repairedSTypePairTensor_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (S : Finset V) (i j : V) :
    repairedSTypePairTensor hm A S i j =
      {z : K |
        (‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i -
            offDiagRowSumS (tensorGeneratedMatrix hm A) S i) *
          (‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j -
            offDiagRowSumComplS (tensorGeneratedMatrix hm A) S j) ≤
          offDiagRowSumComplS (tensorGeneratedMatrix hm A) S i *
            offDiagRowSumS (tensorGeneratedMatrix hm A) S j} := by rfl

@[simp]
theorem mem_repairedSTypePairTensor_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {S : Finset V} {i j : V} {z : K} :
    z ∈ repairedSTypePairTensor hm A S i j ↔
      (‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i -
          offDiagRowSumS (tensorGeneratedMatrix hm A) S i) *
        (‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j -
          offDiagRowSumComplS (tensorGeneratedMatrix hm A) S j) ≤
        offDiagRowSumComplS (tensorGeneratedMatrix hm A) S i *
          offDiagRowSumS (tensorGeneratedMatrix hm A) S j := by rfl

/-- Repaired `S`-type eigenvalue inclusion set for higher-order tensors. -/
def repairedSTypeSetTensor [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (S : Finset V) : Set K :=
  (⋃ i ∈ S, repairedSTypeDiskTensor hm A S i) ∪
    (⋃ i ∈ S, ⋃ j ∈ Sᶜ, repairedSTypePairTensor hm A S i j)

theorem repairedSTypeSetTensor_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (S : Finset V) :
    repairedSTypeSetTensor hm A S =
      (⋃ i ∈ S, repairedSTypeDiskTensor hm A S i) ∪
        (⋃ i ∈ S, ⋃ j ∈ Sᶜ, repairedSTypePairTensor hm A S i j) := by rfl

@[simp]
theorem mem_repairedSTypeSetTensor_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {S : Finset V} {z : K} :
    z ∈ repairedSTypeSetTensor hm A S ↔
      (∃ i ∈ S, z ∈ repairedSTypeDiskTensor hm A S i) ∨
      (∃ i ∈ S, ∃ j ∈ Sᶜ, z ∈ repairedSTypePairTensor hm A S i j) := by
  simp [repairedSTypeSetTensor_def]

/-- Sharp repair of the modified `S`-type eigenvalue inclusion theorem for higher-order
tensors. -/
theorem eigenvalueSet_subset_repairedSTypeSetTensor [NormedField K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) {S : Finset V} (hS : S.Nonempty) :
    eigenvalueSet A ⊆ repairedSTypeSetTensor hm A S := by
  intro lam hlam
  rw [mem_eigenvalueSet_iff] at hlam
  by_contra hnot
  rw [mem_repairedSTypeSetTensor_iff] at hnot
  push Not at hnot
  obtain ⟨hdisk, hpair⟩ := hnot
  have hgt_S : ∀ i ∈ S,
      offDiagRowSumS (tensorGeneratedMatrix hm A) S i <
        ‖lam - A (fun _ ↦ i)‖ - tgmWeight hm A i i := fun i hi ↦ by
    have := hdisk i hi
    rwa [mem_repairedSTypeDiskTensor_iff, not_le] at this
  have hgt_pair : ∀ i ∈ S, ∀ j ∈ Sᶜ,
      offDiagRowSumComplS (tensorGeneratedMatrix hm A) S i *
        offDiagRowSumS (tensorGeneratedMatrix hm A) S j <
        (‖lam - A (fun _ ↦ i)‖ - tgmWeight hm A i i -
          offDiagRowSumS (tensorGeneratedMatrix hm A) S i) *
        (‖lam - A (fun _ ↦ j)‖ - tgmWeight hm A j j -
          offDiagRowSumComplS (tensorGeneratedMatrix hm A) S j) := fun i hi j hj ↦ by
    have := hpair i hi j hj
    rwa [mem_repairedSTypePairTensor_iff, not_le] at this
  have hpos_diag : ∀ k : V, 0 < ‖lam - A (fun _ ↦ k)‖ - tgmWeight hm A k k := fun k ↦ by
    by_cases hkS : k ∈ S
    · exact lt_of_le_of_lt (offDiagRowSumS_nonneg _ S k) (hgt_S k hkS)
    · obtain ⟨i₀, hi₀⟩ := hS
      have hkC : k ∈ Sᶜ := Finset.mem_compl.mpr hkS
      have hprod_pos :
          0 < (‖lam - A (fun _ ↦ i₀)‖ - tgmWeight hm A i₀ i₀ -
                offDiagRowSumS (tensorGeneratedMatrix hm A) S i₀) *
              (‖lam - A (fun _ ↦ k)‖ - tgmWeight hm A k k -
                offDiagRowSumComplS (tensorGeneratedMatrix hm A) S k) :=
        lt_of_le_of_lt
          (mul_nonneg (offDiagRowSumComplS_nonneg _ S i₀) (offDiagRowSumS_nonneg _ S k))
          (hgt_pair i₀ hi₀ k hkC)
      have hi₀_pos :
          0 < ‖lam - A (fun _ ↦ i₀)‖ - tgmWeight hm A i₀ i₀ -
            offDiagRowSumS (tensorGeneratedMatrix hm A) S i₀ :=
        sub_pos.mpr (hgt_S i₀ hi₀)
      have hk_sub_pos :
          0 < ‖lam - A (fun _ ↦ k)‖ - tgmWeight hm A k k -
            offDiagRowSumComplS (tensorGeneratedMatrix hm A) S k :=
        pos_of_mul_pos_right hprod_pos hi₀_pos.le
      linarith [offDiagRowSumComplS_nonneg (tensorGeneratedMatrix hm A) S k]
  let B : Hypermatrix m V K := lam • Hypermatrix.unitTensor m V - A
  have hdiag : ∀ k : V, tgmWeight hm B k k ≤ ‖B (fun _ ↦ k)‖ := fun k ↦ by
    dsimp only [B]
    rw [tgmWeight_shift_diag hm A lam k k, shift_diag_apply (by omega)]
    linarith [hpos_diag k]
  have hsdd : IsStrictlySDiagDominant S (tensorGeneratedMatrix hm B) := by
    rw [isStrictlySDiagDominant_def]
    refine ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
    · rw [offDiagRowSumS_tgm_shift_diag, tgm_shift_diag_apply_self,
        Real.norm_of_nonneg (hpos_diag i).le]
      exact hgt_S i hi
    · rw [offDiagRowSumComplS_tgm_shift_diag, offDiagRowSumS_tgm_shift_diag,
        offDiagRowSumS_tgm_shift_diag, offDiagRowSumComplS_tgm_shift_diag,
        tgm_shift_diag_apply_self, tgm_shift_diag_apply_self,
        Real.norm_of_nonneg (hpos_diag i).le, Real.norm_of_nonneg (hpos_diag j).le]
      exact hgt_pair i hi j hj
  have hHmat : (tensorGeneratedMatrix hm B).IsHMatrix :=
    isHMatrix_of_isStrictlySDiagDominant hS hsdd
  have hHten : IsHTensor (by omega) B :=
    isHTensor_of_isHMatrix_tensorGeneratedMatrix hm hdiag hHmat
  exact zero_not_isEigenvalue_of_isHTensor (by omega) hHten
    (zero_isEigenvalue_shift_of_isEigenvalue (by omega) hlam)

/-- Literal singleton `S`-type inclusion set with outer absolute values and omitted singleton
disk. -/
def literalSingletonPairSet [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (i : V) : Set K :=
  ⋃ j ∈ ({i} : Finset V)ᶜ,
    {z : K |
      |‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i| *
        (|‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j| -
          (tensorGeneratedMatrix hm A).offDiagRowSum j + tgmWeight hm A j i) ≤
        (tensorGeneratedMatrix hm A).offDiagRowSum i * tgmWeight hm A j i}

theorem literalSingletonPairSet_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (i : V) :
    literalSingletonPairSet hm A i =
      ⋃ j ∈ ({i} : Finset V)ᶜ,
        {z : K |
          |‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i| *
            (|‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j| -
              (tensorGeneratedMatrix hm A).offDiagRowSum j + tgmWeight hm A j i) ≤
            (tensorGeneratedMatrix hm A).offDiagRowSum i * tgmWeight hm A j i} := by rfl

@[simp]
theorem mem_literalSingletonPairSet_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {i : V} {z : K} :
    z ∈ literalSingletonPairSet hm A i ↔
      ∃ j ∈ ({i} : Finset V)ᶜ,
        |‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i| *
          (|‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j| -
            (tensorGeneratedMatrix hm A).offDiagRowSum j + tgmWeight hm A j i) ≤
          (tensorGeneratedMatrix hm A).offDiagRowSum i * tgmWeight hm A j i := by
  simp [literalSingletonPairSet_def]

/-- Counterexample refuting the literal singleton `S`-type eigenvalue inclusion Corollary 5. -/
theorem not_corollary_5_literal :
    ∃ (A : Hypermatrix 4 (Fin 2) ℝ) (i : Fin 2) (lam : ℝ),
      A.IsNonneg ∧ IsStrictlyDiagDominantTensor (by omega) A ∧
        A.IsEigenvalue lam ∧ lam ∉ literalSingletonPairSet (by omega) A i := by
  refine ⟨counterexShiftTensor, 0, 10, counterexShiftTensor_nonneg,
    counterexShiftTensor_sdd, counterexShiftTensor_isEigenvalue_ten, ?_⟩
  rw [mem_literalSingletonPairSet_iff]
  rintro ⟨j, hj, hle⟩
  have hj1 : j = 1 := by
    rcases fin2_cases j with rfl | rfl
    · simp at hj
    · rfl
  subst hj1
  rw [counterexShiftTensor_diag 0, counterexShiftTensor_diag 1,
    counterexShiftTensor_tgmWeight_eq, counterexShiftTensor_tgmWeight_eq,
    counterexShiftTensor_tgmWeight_eq, counterexShiftTensor_offDiagRowSum 0,
    counterexShiftTensor_offDiagRowSum 1] at hle
  norm_num at hle

/-- Repaired singleton `S`-type eigenvalue inclusion set obtained by specializing the repaired
`S`-type set to `S = {i}`. -/
def repairedSingletonSet [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (i : V) : Set K :=
  {z : K | ‖z - A (fun _ ↦ i)‖ ≤ tgmWeight hm A i i} ∪
    ⋃ j ∈ ({i} : Finset V)ᶜ,
      {z : K |
        (‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i) *
          (‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j -
            (tensorGeneratedMatrix hm A).offDiagRowSum j + tgmWeight hm A j i) ≤
          (tensorGeneratedMatrix hm A).offDiagRowSum i * tgmWeight hm A j i}

theorem repairedSingletonSet_def [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (i : V) :
    repairedSingletonSet hm A i =
      {z : K | ‖z - A (fun _ ↦ i)‖ ≤ tgmWeight hm A i i} ∪
        ⋃ j ∈ ({i} : Finset V)ᶜ,
          {z : K |
            (‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i) *
              (‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j -
                (tensorGeneratedMatrix hm A).offDiagRowSum j + tgmWeight hm A j i) ≤
              (tensorGeneratedMatrix hm A).offDiagRowSum i * tgmWeight hm A j i} := by rfl

@[simp]
theorem mem_repairedSingletonSet_iff [SeminormedAddCommGroup K] (hm : 2 ≤ m)
    {A : Hypermatrix m V K} {i : V} {z : K} :
    z ∈ repairedSingletonSet hm A i ↔
      ‖z - A (fun _ ↦ i)‖ ≤ tgmWeight hm A i i ∨
      ∃ j ∈ ({i} : Finset V)ᶜ,
        (‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i) *
          (‖z - A (fun _ ↦ j)‖ - tgmWeight hm A j j -
            (tensorGeneratedMatrix hm A).offDiagRowSum j + tgmWeight hm A j i) ≤
          (tensorGeneratedMatrix hm A).offDiagRowSum i * tgmWeight hm A j i := by
  simp [repairedSingletonSet_def]

/-- Sharp repair of the singleton `S`-type inclusion corollary, proved directly by specializing
the repaired `S`-type inclusion theorem to `S = {i}`. -/
theorem eigenvalueSet_subset_repairedSingletonSet [NormedField K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (i : V) :
    eigenvalueSet A ⊆ repairedSingletonSet hm A i := by
  intro lam hlam
  have hmem := eigenvalueSet_subset_repairedSTypeSetTensor hm A (Finset.singleton_nonempty i) hlam
  rw [mem_repairedSTypeSetTensor_iff] at hmem
  rw [mem_repairedSingletonSet_iff]
  have hSi : offDiagRowSumS (tensorGeneratedMatrix hm A) {i} i = 0 := by
    rw [offDiagRowSumS_def]; simp
  have hCi : offDiagRowSumComplS (tensorGeneratedMatrix hm A) {i} i =
      (tensorGeneratedMatrix hm A).offDiagRowSum i := by
    have hsum := offDiagRowSumS_add_compl (tensorGeneratedMatrix hm A) {i} i
    linarith
  rcases hmem with ⟨k, hk, hdisk⟩ | ⟨k, hk, j, hj, hpair⟩
  · have hki : k = i := Finset.mem_singleton.mp hk
    rw [hki, mem_repairedSTypeDiskTensor_iff, hSi] at hdisk
    exact Or.inl (by linarith)
  · have hki : k = i := Finset.mem_singleton.mp hk
    rw [hki] at hpair
    have hji : j ≠ i := by simpa using hj
    have hSj : offDiagRowSumS (tensorGeneratedMatrix hm A) {i} j = tgmWeight hm A j i := by
      rw [offDiagRowSumS_def]
      have herase : ({i} : Finset V).erase j = {i} := Finset.erase_eq_of_notMem (by simpa using hji)
      rw [herase, Finset.sum_singleton, tensorGeneratedMatrix_apply_ne hm A hji,
        Real.norm_of_nonneg (tgmWeight_nonneg hm A j i)]
    have hCj : offDiagRowSumComplS (tensorGeneratedMatrix hm A) {i} j =
        (tensorGeneratedMatrix hm A).offDiagRowSum j - tgmWeight hm A j i := by
      have hsum := offDiagRowSumS_add_compl (tensorGeneratedMatrix hm A) {i} j
      linarith
    rw [mem_repairedSTypePairTensor_iff, hSi, hCi, hSj, hCj] at hpair
    refine Or.inr ⟨j, hj, ?_⟩
    linarith

end STypeInclusion

section NumericalExamples

private def example1OffDiagList : List (Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
  [(0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0),
   (1, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)]

private def example1Weight (t : Fin 2 × Fin 2 × Fin 2 × Fin 2) : ℕ :=
  if t ∈ [(0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0)] then 2 else 1

/-- Order-4 binary numerical example tensor with diagonal entries `7, 6` and symmetric
off-diagonal entries `-2` and `-1`. -/
def example1Tensor : Hypermatrix 4 (Fin 2) ℝ :=
  fun idx ↦
    if idx = ![0, 0, 0, 0] then 7
    else if idx = ![1, 1, 1, 1] then 6
    else if idx = ![0, 0, 0, 1] ∨ idx = ![0, 0, 1, 0] ∨
            idx = ![0, 1, 0, 0] ∨ idx = ![1, 0, 0, 0] then -2
    else if idx = ![1, 1, 1, 0] ∨ idx = ![1, 1, 0, 1] ∨
            idx = ![1, 0, 1, 1] ∨ idx = ![0, 1, 1, 1] then -1
    else 0

theorem example1Tensor_def :
    example1Tensor = fun idx ↦
      if idx = ![0, 0, 0, 0] then 7
      else if idx = ![1, 1, 1, 1] then 6
      else if idx = ![0, 0, 0, 1] ∨ idx = ![0, 0, 1, 0] ∨
              idx = ![0, 1, 0, 0] ∨ idx = ![1, 0, 0, 0] then -2
      else if idx = ![1, 1, 1, 0] ∨ idx = ![1, 1, 0, 1] ∨
              idx = ![1, 0, 1, 1] ∨ idx = ![0, 1, 1, 1] then -1
      else 0 := by rfl

private theorem example1Tensor_diag_0 : example1Tensor (fun _ ↦ 0) = 7 := by
  have h : (fun _ : Fin 4 ↦ (0 : Fin 2)) = ![0, 0, 0, 0] := by
    funext k; fin_cases k <;> rfl
  simp [example1Tensor, h]

private theorem example1Tensor_diag_1 : example1Tensor (fun _ ↦ 1) = 6 := by
  have h : (fun _ : Fin 4 ↦ (1 : Fin 2)) = ![1, 1, 1, 1] := by
    funext k; fin_cases k <;> rfl
  simp [example1Tensor, h]

private theorem example1Tensor_tgmWeight_eq (i j : Fin 2) :
    tgmWeight (by omega) example1Tensor i j =
      if i = 0 ∧ j = 0 then 4 else if i = 1 ∧ j = 1 then 2 else 3 := by
  have hsupp : ∀ idx : Fin 4 → Fin 2, ¬ IsDiagIndex idx →
      equivTuple4 (Fin 2) idx ∉ example1OffDiagList → example1Tensor idx = 0 := by
    intro idx hnd hnot
    simp only [example1Tensor]
    have h0 : idx ≠ ![0, 0, 0, 0] := fun h ↦
      hnd (by subst h; rw [isDiagIndex_four_iff]; decide)
    have h1 : idx ≠ ![1, 1, 1, 1] := fun h ↦
      hnd (by subst h; rw [isDiagIndex_four_iff]; decide)
    have hne : ∀ t ∈ example1OffDiagList, idx ≠ (equivTuple4 (Fin 2)).symm t := fun t ht heq ↦
      hnot (by rw [heq]; simpa using ht)
    simp only [h0, h1, ↓reduceIte]
    have h2 : idx ≠ ![0, 0, 0, 1] := hne (0, 0, 0, 1) (by decide)
    have h3 : idx ≠ ![0, 0, 1, 0] := hne (0, 0, 1, 0) (by decide)
    have h4 : idx ≠ ![0, 1, 0, 0] := hne (0, 1, 0, 0) (by decide)
    have h5 : idx ≠ ![1, 0, 0, 0] := hne (1, 0, 0, 0) (by decide)
    have h6 : idx ≠ ![1, 1, 1, 0] := hne (1, 1, 1, 0) (by decide)
    have h7 : idx ≠ ![1, 1, 0, 1] := hne (1, 1, 0, 1) (by decide)
    have h8 : idx ≠ ![1, 0, 1, 1] := hne (1, 0, 1, 1) (by decide)
    have h9 : idx ≠ ![0, 1, 1, 1] := hne (0, 1, 1, 1) (by decide)
    simp [h2, h3, h4, h5, h6, h7, h8, h9]
  have hnorm : ∀ t ∈ example1OffDiagList,
      ‖example1Tensor ((equivTuple4 (Fin 2)).symm t)‖ = (example1Weight t : ℝ) := by
    intro t ht
    simp only [example1OffDiagList, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [equivTuple4_symm_apply] <;>
      simp [example1Tensor, example1Weight]
  have hformula := tgmWeight_four_of_list example1Tensor example1OffDiagList example1Weight
    (by decide) (by decide) hsupp hnorm i j
  have hcount : ∀ a b : Fin 2,
      (example1OffDiagList.map fun t ↦
        ((if t.1 = a ∧ t.2.1 = b then 1 else 0) +
         (if t.1 = a ∧ t.2.2.1 = b then 1 else 0) +
         (if t.1 = a ∧ t.2.2.2 = b then 1 else 0)) * example1Weight t).sum =
      if a = 0 ∧ b = 0 then 12 else if a = 1 ∧ b = 1 then 6 else 9 := by decide
  rw [hformula, hcount i j]
  split_ifs <;> norm_num

/-- Exact tensor-generated matrix for the first order-4 binary numerical example. -/
theorem tensorGeneratedMatrix_example1Tensor :
    tensorGeneratedMatrix (by omega) example1Tensor = !![3, 3; 3, 4] := by
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · rw [tensorGeneratedMatrix_apply_self, example1Tensor_diag_0, example1Tensor_tgmWeight_eq]
    norm_num
  · rw [tensorGeneratedMatrix_apply_ne (by omega) _ (by decide : (0 : Fin 2) ≠ 1),
      example1Tensor_tgmWeight_eq]
    norm_num
  · rw [tensorGeneratedMatrix_apply_ne (by omega) _ (by decide : (1 : Fin 2) ≠ 0),
      example1Tensor_tgmWeight_eq]
    norm_num
  · rw [tensorGeneratedMatrix_apply_self, example1Tensor_diag_1, example1Tensor_tgmWeight_eq]
    norm_num

/-- Every real `H`-eigenvalue of the first numerical example lies in `[0.45, 13]`, derived from
the repaired modified Brauer inclusion theorem. -/
theorem example1_eigenvalue_bounds {lam : ℝ} (hlam : lam ∈ hEigenvalueSet example1Tensor) :
    (45 / 100 : ℝ) ≤ lam ∧ lam ≤ 13 := by
  have hmem := eigenvalueSet_subset_repairedBrauerSetTensor (by omega) example1Tensor
    (mem_eigenvalueSet_iff.mpr (mem_hEigenvalueSet_iff.mp hlam))
  rw [mem_repairedBrauerSetTensor_iff] at hmem
  have hrow0 : (tensorGeneratedMatrix (by omega) example1Tensor).offDiagRowSum 0 = 3 := by
    rw [offDiagRowSum_tensorGeneratedMatrix]
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [herase, Finset.sum_singleton, example1Tensor_tgmWeight_eq]
    norm_num
  have hrow1 : (tensorGeneratedMatrix (by omega) example1Tensor).offDiagRowSum 1 = 3 := by
    rw [offDiagRowSum_tensorGeneratedMatrix]
    have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [herase, Finset.sum_singleton, example1Tensor_tgmWeight_eq]
    norm_num
  have hquad : max 0 (|lam - 7| - 4) * max 0 (|lam - 6| - 2) ≤ 9 := by
    rcases hmem with ⟨i, j, hij, hoval⟩
    rw [mem_repairedBrauerOvalTensor_iff] at hoval
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact absurd rfl hij
    · rw [example1Tensor_diag_0, example1Tensor_diag_1, example1Tensor_tgmWeight_eq,
        example1Tensor_tgmWeight_eq, hrow0, hrow1, Real.norm_eq_abs, Real.norm_eq_abs] at hoval
      norm_num at hoval; linarith
    · rw [example1Tensor_diag_0, example1Tensor_diag_1, example1Tensor_tgmWeight_eq,
        example1Tensor_tgmWeight_eq, hrow0, hrow1, Real.norm_eq_abs, Real.norm_eq_abs] at hoval
      norm_num at hoval; linarith
    · exact absurd rfl hij
  constructor
  · by_contra hlt
    push Not at hlt
    have h1 : |lam - 7| - 4 = 3 - lam := by rw [abs_of_neg (by linarith)]; ring
    have h2 : |lam - 6| - 2 = 4 - lam := by rw [abs_of_neg (by linarith)]; ring
    rw [h1, h2, max_eq_right (by linarith), max_eq_right (by linarith)] at hquad
    nlinarith
  · by_contra hgt
    push Not at hgt
    have h1 : |lam - 7| - 4 = lam - 11 := by rw [abs_of_pos (by linarith)]; ring
    have h2 : |lam - 6| - 2 = lam - 8 := by rw [abs_of_pos (by linarith)]; ring
    rw [h1, h2, max_eq_right (by linarith), max_eq_right (by linarith)] at hquad
    nlinarith

private def example2OffDiagList : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 2, 2, 2), (0, 3, 3, 3), (0, 1, 0, 0), (0, 0, 0, 2), (0, 0, 3, 0),
   (0, 2, 2, 1), (0, 3, 3, 1), (0, 1, 2, 1), (0, 1, 2, 3), (0, 2, 1, 0), (0, 1, 0, 3),
   (1, 2, 2, 2), (1, 3, 3, 3), (1, 0, 0, 1), (1, 1, 2, 3), (1, 0, 0, 2),
   (1, 2, 3, 2), (1, 0, 1, 2),
   (2, 1, 1, 1), (2, 0, 0, 0), (2, 0, 1, 0), (2, 3, 2, 3), (2, 0, 1, 2),
   (3, 1, 1, 1), (3, 0, 0, 0), (3, 0, 1, 0), (3, 2, 2, 3)]

/-- Order-4 dimension-4 numerical example tensor with diagonal entries `10, 8, 7, 5` and 27
unit off-diagonal entries. -/
def example2Tensor : Hypermatrix 4 (Fin 4) ℝ :=
  fun idx ↦
    if IsDiagIndex idx then ![10, 8, 7, 5] (idx 0)
    else if equivTuple4 (Fin 4) idx ∈ example2OffDiagList then 1
    else 0

private theorem example2Tensor_diag (i : Fin 4) :
    example2Tensor (fun _ ↦ i) = ![10, 8, 7, 5] i := by
  simp [example2Tensor]

private def example2Count (i j : Fin 4) : ℕ :=
  match i, j with
  | 0, 0 => 8 | 0, 1 => 8 | 0, 2 => 9 | 0, 3 => 8
  | 1, 0 => 5 | 1, 1 => 3 | 1, 2 => 8 | 1, 3 => 5
  | 2, 0 => 6 | 2, 1 => 5 | 2, 2 => 2 | 2, 3 => 2
  | 3, 0 => 5 | 3, 1 => 4 | 3, 2 => 2 | 3, 3 => 1

private theorem example2OffDiagList_off :
    ∀ t ∈ example2OffDiagList, ¬ (t.1 = t.2.1 ∧ t.1 = t.2.2.1 ∧ t.1 = t.2.2.2) := by
  have hall :
      example2OffDiagList.all (fun t ↦ !(t.1 == t.2.1 && t.1 == t.2.2.1 && t.1 == t.2.2.2)) =
        true := by decide
  rintro t ht ⟨h1, h2, h3⟩
  have h := List.all_eq_true.mp hall t ht
  simp_all

private theorem example2Tensor_tgmWeight_eq (i j : Fin 4) :
    tgmWeight (by omega) example2Tensor i j = (example2Count i j : ℝ) / 3 := by
  have hformula := tgmWeight_four_of_list example2Tensor example2OffDiagList (fun _ ↦ 1)
    (by decide) example2OffDiagList_off
    (fun idx hnd hnot ↦ by simp [example2Tensor, hnd, hnot])
    (fun t ht ↦ by
      have hnd : ¬ IsDiagIndex ((equivTuple4 (Fin 4)).symm t) := by
        rw [isDiagIndex_equivTuple4_symm_iff]
        exact example2OffDiagList_off t ht
      simp [example2Tensor, hnd, ht])
    i j
  have hcount : ∀ a b : Fin 4,
      (example2OffDiagList.map fun t ↦
        ((if t.1 = a ∧ t.2.1 = b then 1 else 0) +
         (if t.1 = a ∧ t.2.2.1 = b then 1 else 0) +
         (if t.1 = a ∧ t.2.2.2 = b then 1 else 0)) * 1).sum =
      example2Count a b := by decide
  rw [hformula, hcount i j]
  ring

/-- Exact tensor-generated matrix for the second order-4 dimension-4 numerical example. -/
theorem tensorGeneratedMatrix_example2Tensor :
    tensorGeneratedMatrix (by omega) example2Tensor =
      !![10 - 8 / 3, 8 / 3, 3, 8 / 3;
         5 / 3, 7, 8 / 3, 5 / 3;
         2, 5 / 3, 7 - 2 / 3, 2 / 3;
         5 / 3, 4 / 3, 2 / 3, 5 - 1 / 3] := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [tensorGeneratedMatrix_apply_self, example2Tensor_diag, example2Tensor_tgmWeight_eq]
    fin_cases i <;> norm_num [example2Count]
  · rw [tensorGeneratedMatrix_apply_ne (by omega) _ hij, example2Tensor_tgmWeight_eq]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | norm_num [example2Count]

/-- Every real `H`-eigenvalue of the second numerical example lies in `[-1, 21]`, proved via
the tensor Gershgorin inclusion theorem. -/
theorem example2_gershgorin_bounds {lam : ℝ} (hlam : lam ∈ hEigenvalueSet example2Tensor) :
    -1 ≤ lam ∧ lam ≤ 21 := by
  have hmem := eigenvalueSet_subset_gershgorinSetTensor (by omega) example2Tensor
    (mem_eigenvalueSet_iff.mpr (mem_hEigenvalueSet_iff.mp hlam))
  rw [mem_gershgorinSetTensor_iff] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [mem_gershgorinDiskTensor_iff, ← sum_tgmWeight_eq_offDiagSliceSum (by omega),
    example2Tensor_diag, Real.norm_eq_abs] at hi
  simp_rw [example2Tensor_tgmWeight_eq] at hi
  rw [Fin.sum_univ_four] at hi
  fin_cases i <;>
  · norm_num [example2Count] at hi
    rw [abs_le] at hi
    constructor <;> linarith

end NumericalExamples

end Papers.arxiv_2410_18592
