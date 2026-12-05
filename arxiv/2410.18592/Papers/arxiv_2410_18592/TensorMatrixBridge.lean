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

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Powerset

/-!
# Tensor-Generated Matrix Bridge Theorems

This module proves the core bridge theorems connecting a tensor `𝒜` to its tensor-generated
matrix `A` from Xiong and Liu, *The Role of Tensor-Generated Matrices in Analyzing Spin State
Classicality and Tensor H-Eigenvalue Distributions* (`arXiv:2410.18592`), under standard Lean
axioms.

## Main declarations

* `sum_offDiag_mul_prod_le_sum_tgmWeight`: AM-GM and double-counting upper bound relating the
  off-diagonal slice product sum to the tensor-generated matrix weights `s_{ij}(𝒜)`.
* `isHTensor_of_isHMatrix_tensorGeneratedMatrix`,
  `not_isHTensor_of_isHMatrix_tensorGeneratedMatrix_without_diag_cond`: sharp `H`-tensor bridge
  under `s_{ii}(𝒜) ≤ ‖a_{i⋯i}‖` and counterexample without that diagonal condition.
* `isDiagDominantTensor_of_isRowDiagDominant_tgm`,
  `isStrictlyDiagDominantTensor_of_isStrictlyRowDiagDominant_tgm`, `strictDiagDomSet_eq_tgm`,
  `not_isDiagDominantTensor_of_isRowDiagDominant_tgm_without_diag_cond`: diagonal dominance
  transfer and counterexample without the diagonal condition.
* `digraph_adj_iff_matrixDigraph_repMatrix`, `digraph_adj_iff_matrixDigraph_tgm_of_ne`:
  directed graph correspondence between `Hypermatrix.digraph`, `R(|𝒜|)` (Lemma 4), and the
  tensor-generated matrix.
* `isWeaklyIrreducibleZero_iff_isBlockIrreducible_tgm`,
  `isBlockIrreducible_tgm_of_isIrreducible`,
  `isWeaklyIrreducibleZero_iff_isBlockIrreducible_repMatrix`: weak irreducibility equivalence.
* `posDef_of_even_isSymmetric_isHTensor_nonneg_diag`,
  `isPositiveSemidefiniteTensor_of_even_isSymmetric_isHTensor_nonneg_diag`,
  `isPositiveSemidefiniteTensor_of_even_isSymmetric_isHMatrix_tgm`,
  `not_isPositiveSemidefiniteTensor_of_isHMatrix_tgm_without_diag_cond`: positive
  (semi)definiteness of even-order symmetric `H`-tensors and counterexample without `s_{ii} ≤ a`.
* `isSymm_tensorGeneratedMatrix_of_isSymmetric`,
  `isSymm_tensorGeneratedMatrix_of_isStronglySymmetric`,
  `not_isStronglySymmetric_of_isSymm_tensorGeneratedMatrix`,
  `exists_isStronglySymmetric_and_isSymm_tgm`: symmetry of the tensor-generated matrix and
  disproof of the converse to strong symmetry.
* `gershgorinDiskTensor`, `gershgorinSetTensor`, `modifiedGershgorinDiskTensor`,
  `modifiedGershgorinSetTensor`, `eigenvalueSet_subset_gershgorinSetTensor`,
  `modifiedGershgorinDiskTensor_eq_gershgorinDiskTensor`,
  `modifiedGershgorinSetTensor_eq_gershgorinSetTensor`,
  `eigenvalueSet_subset_modifiedGershgorinSetTensor`: tensor Gershgorin and modified Gershgorin
  eigenvalue inclusion sets.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2410_18592

section SharedHelpers

private theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private theorem fin2_sub_eq_iff (a b : Fin 2) : 1 - a = b ↔ a = 1 - b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem isDiagIndex_comp_perm {m : ℕ} {V : Type*} {σ : Equiv.Perm (Fin m)}
    {idx : Fin m → V} : IsDiagIndex (idx ∘ σ) ↔ IsDiagIndex idx := by
  simp only [isDiagIndex_def, Function.comp_apply]
  exact ⟨fun h a b ↦ by simpa using h (σ.symm a) (σ.symm b), fun h a b ↦ h (σ a) (σ b)⟩

private theorem tgmWeight_flip_fin2 {m : ℕ} (hm : 2 ≤ m) (A : Hypermatrix m (Fin 2) ℝ)
    (hflip : ∀ idx : Fin m → Fin 2, A (fun t ↦ 1 - idx t) = A idx) (i j : Fin 2) :
    tgmWeight hm A (1 - i) (1 - j) = tgmWeight hm A i j := by
  simp only [tgmWeight_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let flip : Fin 2 ≃ Fin 2 :=
    { toFun := fun a ↦ 1 - a, invFun := fun a ↦ 1 - a,
      left_inv := fun a ↦ by fin_cases a <;> decide,
      right_inv := fun a ↦ by fin_cases a <;> decide }
  let e : (Fin m → Fin 2) ≃ (Fin m → Fin 2) := Equiv.arrowCongr (Equiv.refl (Fin m)) flip
  refine Fintype.sum_equiv e _ _ fun idx ↦ ?_
  have he : e idx = fun t ↦ 1 - idx t := funext fun t ↦ by simp [e, flip]
  have hAeq : A (e idx) = A idx := by rw [he]; exact hflip idx
  have hdiag_iff : IsDiagIndex (e idx) ↔ IsDiagIndex idx := by
    simp only [isDiagIndex_def, he]
    exact ⟨fun h a b ↦ flip.injective (h a b), fun h a b ↦ congrArg flip (h a b)⟩
  have he0 : idx ⟨0, by omega⟩ = 1 - i ↔ e idx ⟨0, by omega⟩ = i := by
    rw [he]; exact (fin2_sub_eq_iff _ _).symm
  have hek : idx k = 1 - j ↔ e idx k = j := by
    rw [he]; exact (fin2_sub_eq_iff _ _).symm
  simp only [hAeq, hdiag_iff, he0, hek]

private theorem card_zero_filter_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (idx : Fin n → Fin 2) :
    (Finset.univ.filter (fun k : Fin n ↦ (idx ∘ σ) k = 0)).card =
      (Finset.univ.filter (fun k : Fin n ↦ idx k = 0)).card := by
  refine Finset.card_bij (fun k _ ↦ σ k) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
  · intro k hk; simpa using hk
  · intro k hk; exact ⟨σ.symm k, by simpa using hk, by simp⟩

private theorem tgmWeight_eq_slice_one_of_isSymmetric {n : ℕ} {W K : Type*}
    [Fintype W] [DecidableEq W] [Norm K] (hn : 2 ≤ n) {A : Hypermatrix n W K}
    (hsym : A.IsSymmetric) (i j : W) :
    tgmWeight hn A i j =
      ∑ idx : Fin n → W,
        if idx ⟨0, by omega⟩ = i ∧ idx ⟨1, by omega⟩ = j ∧ ¬ IsDiagIndex idx then
          ‖A idx‖
        else 0 := by
  rw [tgmWeight_def]
  have hterm : ∀ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
      (∑ idx : Fin n → W,
        if idx ⟨0, by omega⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0) =
      ∑ idx : Fin n → W,
        if idx ⟨0, by omega⟩ = i ∧ idx ⟨1, by omega⟩ = j ∧ ¬ IsDiagIndex idx then
          ‖A idx‖
        else 0 := by
    intro k hk
    have hk0 : k ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hk).1
    let σ : Equiv.Perm (Fin n) := Equiv.swap (⟨1, by omega⟩ : Fin n) k
    let e : (Fin n → W) ≃ (Fin n → W) := Equiv.arrowCongr σ (Equiv.refl W)
    refine Fintype.sum_equiv e _ _ fun idx ↦ ?_
    have hcomp : e idx = idx ∘ σ := funext fun a ↦ by simp [e, σ]
    have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this) hk0.symm
    have hAeq : A (e idx) = A idx := by rw [hcomp]; exact hsym σ idx
    have hdiag_iff : IsDiagIndex (e idx) ↔ IsDiagIndex idx := by
      rw [hcomp]; exact isDiagIndex_comp_perm
    have he0 : e idx ⟨0, by omega⟩ = idx ⟨0, by omega⟩ := by rw [hcomp]; simp [hσ0]
    have he1 : e idx ⟨1, by omega⟩ = idx k := by rw [hcomp]; simp [σ]
    simp only [hAeq, hdiag_iff, he0, he1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul]
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
  field_simp [hn1]

/-- Uniform AM-GM inequality on a nonempty finset `s`:
`∏_{k ∈ s} f k ≤ (1 / |s|) ∑_{k ∈ s} (f k)^{|s|}`. -/
private theorem prod_le_avg_sum_pow {ι : Type*} {s : Finset ι} (hs : 0 < s.card)
    {f : ι → ℝ} (hf : ∀ k ∈ s, 0 ≤ f k) :
    ∏ k ∈ s, f k ≤ (1 / (s.card : ℝ)) * ∑ k ∈ s, f k ^ s.card := by
  have hcard_ne : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hw : ∀ k ∈ s, 0 ≤ (1 : ℝ) / (s.card : ℝ) := fun _ _ ↦ by positivity
  have hw' : ∑ _k ∈ s, (1 : ℝ) / (s.card : ℝ) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_ne]
  have hz : ∀ k ∈ s, 0 ≤ f k ^ s.card := fun k hk ↦ pow_nonneg (hf k hk) _
  have hgm := Real.geom_mean_le_arith_mean_weighted s
    (fun _ ↦ (1 : ℝ) / (s.card : ℝ)) (fun k ↦ f k ^ s.card) hw hw' hz
  have hlhs : ∏ k ∈ s, (f k ^ s.card) ^ ((1 : ℝ) / (s.card : ℝ)) = ∏ k ∈ s, f k := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [← Real.rpow_natCast (f k) s.card, ← Real.rpow_mul (hf k hk)]
    have hmul : (s.card : ℝ) * (1 / (s.card : ℝ)) = 1 := by field_simp [hcard_ne]
    rw [hmul, Real.rpow_one]
  rw [hlhs, ← Finset.mul_sum] at hgm
  exact hgm

end SharedHelpers

section AMGMAndHTensorBridge

variable {m : ℕ} {V R : Type*}

/-- Key AM-GM and double-counting inequality relating off-diagonal tensor products to the
tensor-generated matrix weights `s_{ij}(𝒜)`. -/
theorem sum_offDiag_mul_prod_le_sum_tgmWeight [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup R] (hm : 2 ≤ m) (A : Hypermatrix m V R)
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (i : V) :
    (∑ idx : Fin m → V,
      if idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx then
        ‖A idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, x (idx k)
      else 0) ≤
      ∑ j : V, tgmWeight hm A i j * x j ^ (m - 1) := by
  let s : Finset (Fin m) := Finset.univ.erase ⟨0, by omega⟩
  have hscard : s.card = m - 1 := by
    simp only [s, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hspos : 0 < s.card := by omega
  have hstep1 :
      (∑ idx : Fin m → V,
        if idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx then
          ‖A idx‖ * ∏ k ∈ s, x (idx k)
        else 0) ≤
      ∑ idx : Fin m → V,
        if idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx then
          ‖A idx‖ * ((1 / ((m - 1 : ℕ) : ℝ)) * ∑ k ∈ s, x (idx k) ^ (m - 1))
        else 0 := by
    refine Finset.sum_le_sum fun idx _ ↦ ?_
    by_cases h0 : idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx
    · simp only [h0]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h := prod_le_avg_sum_pow hspos (f := fun k ↦ x (idx k)) (fun k _ ↦ hx (idx k))
      simpa [hscard] using h
    · simp only [h0, ↓reduceIte, le_rfl]
  have hrhs :
      (∑ idx : Fin m → V,
        if idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx then
          ‖A idx‖ * ((1 / ((m - 1 : ℕ) : ℝ)) * ∑ k ∈ s, x (idx k) ^ (m - 1))
        else 0) =
      ∑ j : V, tgmWeight hm A i j * x j ^ (m - 1) := by
    have h1 :
        (∑ j : V, tgmWeight hm A i j * x j ^ (m - 1)) =
          (1 / ((m - 1 : ℕ) : ℝ)) *
            ∑ j : V, ∑ k ∈ s, ∑ idx : Fin m → V,
              if idx ⟨0, by omega⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx then
                ‖A idx‖ * x j ^ (m - 1)
              else 0 := by
      simp only [tgmWeight_def, mul_assoc, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      split_ifs <;> simp
    rw [h1, Finset.sum_comm]
    have hinner : ∀ k ∈ s,
        (∑ j : V, ∑ idx : Fin m → V,
          if idx ⟨0, by omega⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx then
            ‖A idx‖ * x j ^ (m - 1)
          else 0) =
        ∑ idx : Fin m → V,
          if idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx then
            ‖A idx‖ * x (idx k) ^ (m - 1)
          else 0 := by
      intro k _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      by_cases h0 : idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx
      · rw [Finset.sum_eq_single (idx k)]
        · simp [h0]
        · intro j _ hj; simp [hj.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [h0, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with h
        · exact absurd ⟨h.1, h.2.2⟩ h0
        · rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    by_cases h0 : idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
      simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
      rw [← Finset.mul_sum]
      ring
    · simp only [h0, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  linarith

/-- Sharp `H`-tensor bridge theorem: under the standing diagonal condition
`s_{ii}(𝒜) ≤ ‖a_{i⋯i}‖`, if the tensor-generated matrix is an `H`-matrix, then `𝒜` is an
`H`-tensor. -/
theorem isHTensor_of_isHMatrix_tensorGeneratedMatrix [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hdiag : ∀ i : V, tgmWeight hm A i i ≤ ‖A (fun _ ↦ i)‖)
    (hH : (tensorGeneratedMatrix hm A).IsHMatrix) :
    IsHTensor (by omega) A := by
  rw [isHTensor_def]
  obtain ⟨v, hvpos, hvdom⟩ :=
    (Matrix.isHMatrix_iff_exists_pos_generalizedRowDiagDom (tensorGeneratedMatrix hm A)).mp hH
  have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m - 1 ≠ 0 by omega)
  let x : V → ℝ := fun i ↦ (v i) ^ ((1 : ℝ) / ((m - 1 : ℕ) : ℝ))
  have hxpos : ∀ i : V, 0 < x i := fun i ↦ Real.rpow_pos_of_pos (hvpos i) _
  have hxpow : ∀ i : V, x i ^ (m - 1) = v i := fun i ↦ by
    simp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hvpos i).le, one_div_mul_cancel hm1_ne,
      Real.rpow_one]
  refine ⟨x, hxpos, fun i ↦ ?_⟩
  have hle := sum_offDiag_mul_prod_le_sum_tgmWeight hm A (fun j ↦ (hxpos j).le) i
  have hrow := hvdom i
  rw [tensorGeneratedMatrix_apply_self, Real.norm_of_nonneg (sub_nonneg.mpr (hdiag i))] at hrow
  have hoff :
      ∑ j ∈ Finset.univ.erase i, ‖tensorGeneratedMatrix hm A i j‖ * v j =
        ∑ j ∈ Finset.univ.erase i, tgmWeight hm A i j * v j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [tensorGeneratedMatrix_apply_ne hm A hij, Real.norm_of_nonneg (tgmWeight_nonneg hm A i j)]
  rw [hoff] at hrow
  have hsum_lt : ∑ j : V, tgmWeight hm A i j * v j < ‖A (fun _ ↦ i)‖ * v i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    linarith
  have hsum_eq :
      ∑ j : V, tgmWeight hm A i j * x j ^ (m - 1) = ∑ j : V, tgmWeight hm A i j * v j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hxpow j]
  rw [hsum_eq] at hle
  rw [hxpow i]
  exact lt_of_le_of_lt hle hsum_lt

/-- Order-4 binary counterexample tensor with two nonzero entries at `![0, 0, 0, 1]` and
`![1, 1, 1, 0]`, showing that the diagonal condition `s_{ii}(𝒜) ≤ ‖a_{i⋯i}‖` cannot be omitted. -/
private def counterexFourTensor : Hypermatrix 4 (Fin 2) ℝ :=
  fun idx ↦ if idx = ![0, 0, 0, 1] ∨ idx = ![1, 1, 1, 0] then 1 else 0

private theorem counterexFourTensor_diag (i : Fin 2) :
    counterexFourTensor (fun _ ↦ i) = 0 := by
  fin_cases i <;>
  · simp only [counterexFourTensor]
    split_ifs with h
    · rcases h with h | h <;>
      · have h0 := congrFun h 0; have h3 := congrFun h 3; simp_all
    · rfl

private theorem counterexFourTensor_flip (idx : Fin 4 → Fin 2) :
    counterexFourTensor (fun t ↦ 1 - idx t) = counterexFourTensor idx := by
  have hflip01 : (fun t : Fin 4 ↦ 1 - (![0, 0, 0, 1] : Fin 4 → Fin 2) t) = ![1, 1, 1, 0] := by
    funext t; fin_cases t <;> decide
  have hflip10 : (fun t : Fin 4 ↦ 1 - (![1, 1, 1, 0] : Fin 4 → Fin 2) t) = ![0, 0, 0, 1] := by
    funext t; fin_cases t <;> decide
  have h1 : (fun t ↦ 1 - idx t) = ![0, 0, 0, 1] ↔ idx = ![1, 1, 1, 0] := by
    constructor
    · intro h; funext t
      have := (fin2_sub_eq_iff (idx t) ((![0, 0, 0, 1] : Fin 4 → Fin 2) t)).mp (congrFun h t)
      simpa [← hflip01] using this
    · intro h; subst h; exact hflip10
  have h2 : (fun t ↦ 1 - idx t) = ![1, 1, 1, 0] ↔ idx = ![0, 0, 0, 1] := by
    constructor
    · intro h; funext t
      have := (fin2_sub_eq_iff (idx t) ((![1, 1, 1, 0] : Fin 4 → Fin 2) t)).mp (congrFun h t)
      simpa [← hflip10] using this
    · intro h; subst h; exact hflip01
  simp only [counterexFourTensor, h1, h2, or_comm]

private theorem not_isDiagIndex_0001 : ¬ IsDiagIndex (![0, 0, 0, 1] : Fin 4 → Fin 2) := by
  rw [isDiagIndex_def]; intro h; have := h 0 3; simp at this

private theorem counterexFourTensor_tgmWeight_00 :
    tgmWeight (by omega) counterexFourTensor 0 0 = 2 / 3 := by
  rw [tgmWeight_def]
  have hinner : ∀ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 4),
      (∑ idx : Fin 4 → Fin 2,
        if idx ⟨0, by omega⟩ = 0 ∧ idx k = 0 ∧ ¬ IsDiagIndex idx then
          ‖counterexFourTensor idx‖
        else 0) = if k = 3 then 0 else 1 := by
    intro k _
    rw [Finset.sum_eq_single (![0, 0, 0, 1] : Fin 4 → Fin 2)]
    · fin_cases k <;> simp [counterexFourTensor, not_isDiagIndex_0001]
    · intro idx _ hne
      split_ifs with h
      · simp only [counterexFourTensor]
        split_ifs with h2
        · rcases h2 with rfl | rfl
          · exact absurd rfl hne
          · simp at h
        · simp
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl hinner]
  have herase : Finset.univ.erase (⟨0, by omega⟩ : Fin 4) = {1, 2, 3} := by decide
  rw [herase]
  norm_num

private theorem counterexFourTensor_tgmWeight_01 :
    tgmWeight (by omega) counterexFourTensor 0 1 = 1 / 3 := by
  rw [tgmWeight_def]
  have hinner : ∀ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 4),
      (∑ idx : Fin 4 → Fin 2,
        if idx ⟨0, by omega⟩ = 0 ∧ idx k = 1 ∧ ¬ IsDiagIndex idx then
          ‖counterexFourTensor idx‖
        else 0) = if k = 3 then 1 else 0 := by
    intro k _
    rw [Finset.sum_eq_single (![0, 0, 0, 1] : Fin 4 → Fin 2)]
    · fin_cases k <;> simp [counterexFourTensor, not_isDiagIndex_0001]
    · intro idx _ hne
      split_ifs with h
      · simp only [counterexFourTensor]
        split_ifs with h2
        · rcases h2 with rfl | rfl
          · exact absurd rfl hne
          · simp at h
        · simp
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl hinner]
  have herase : Finset.univ.erase (⟨0, by omega⟩ : Fin 4) = {1, 2, 3} := by decide
  rw [herase]
  norm_num

private theorem counterexFourTensor_tgm_isStrictlyRowDiagDominant :
    (tensorGeneratedMatrix (by omega) counterexFourTensor).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro i
  rw [offDiagRowSum_tensorGeneratedMatrix, tensorGeneratedMatrix_apply_self,
    counterexFourTensor_diag, norm_zero, zero_sub]
  rcases fin2_eq_zero_or_one i with rfl | rfl
  · have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [herase, Finset.sum_singleton, counterexFourTensor_tgmWeight_01,
      counterexFourTensor_tgmWeight_00]
    norm_num
  · have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    have h11 : tgmWeight (by omega) counterexFourTensor 1 1 = 2 / 3 := by
      have := tgmWeight_flip_fin2 (by omega) counterexFourTensor counterexFourTensor_flip 0 0
      simpa [counterexFourTensor_tgmWeight_00] using this
    have h10 : tgmWeight (by omega) counterexFourTensor 1 0 = 1 / 3 := by
      have := tgmWeight_flip_fin2 (by omega) counterexFourTensor counterexFourTensor_flip 0 1
      simpa [counterexFourTensor_tgmWeight_01] using this
    rw [herase, Finset.sum_singleton, h10, h11]
    norm_num

/-- Counterexample showing that without the standing diagonal condition `s_{ii}(𝒜) ≤ ‖a_{i⋯i}‖`,
an `H`-matrix tensor-generated matrix does not imply `𝒜` is an `H`-tensor. -/
theorem not_isHTensor_of_isHMatrix_tensorGeneratedMatrix_without_diag_cond :
    ∃ A : Hypermatrix 4 (Fin 2) ℝ,
      (tensorGeneratedMatrix (by omega) A).IsHMatrix ∧ ¬ IsHTensor (by omega) A := by
  refine ⟨counterexFourTensor, counterexFourTensor_tgm_isStrictlyRowDiagDominant.isHMatrix, ?_⟩
  rw [isHTensor_def]
  rintro ⟨x, hxpos, hdom⟩
  have h0 := hdom 0
  rw [counterexFourTensor_diag, norm_zero, zero_mul] at h0
  have hnonneg :
      0 ≤ ∑ idx : Fin 4 → Fin 2,
        if idx ⟨0, by omega⟩ = 0 ∧ ¬ IsDiagIndex idx then
          ‖counterexFourTensor idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, x (idx k)
        else 0 := by
    refine Finset.sum_nonneg fun idx _ ↦ ?_
    split_ifs
    · exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun k _ ↦ (hxpos _).le)
    · exact le_rfl
  linarith

end AMGMAndHTensorBridge

section DiagDominanceBridge

variable {m : ℕ} {V R : Type*} [Fintype V] [DecidableEq V]

/-- Diagonal dominance transfers from the tensor-generated matrix to the tensor under the
standing diagonal condition `s_{ii}(𝒜) ≤ ‖a_{i⋯i}‖`. -/
theorem isDiagDominantTensor_of_isRowDiagDominant_tgm [SeminormedAddCommGroup R]
    (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hdiag : ∀ i : V, tgmWeight hm A i i ≤ ‖A (fun _ ↦ i)‖)
    (hdom : (tensorGeneratedMatrix hm A).IsRowDiagDominant) :
    IsDiagDominantTensor (by omega) A := by
  rw [isDiagDominantTensor_iff]
  intro i
  have hi := (Matrix.isRowDiagDominant_iff.mp hdom) i
  rw [offDiagRowSum_tensorGeneratedMatrix, tensorGeneratedMatrix_apply_self,
    Real.norm_of_nonneg (sub_nonneg.mpr (hdiag i))] at hi
  rw [offDiagSliceSum_eq_tgmWeight_add_sum hm A i]
  linarith

/-- Strict diagonal dominance transfers from the tensor-generated matrix to the tensor under
the standing diagonal condition `s_{ii}(𝒜) ≤ ‖a_{i⋯i}‖`. -/
theorem isStrictlyDiagDominantTensor_of_isStrictlyRowDiagDominant_tgm [SeminormedAddCommGroup R]
    (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hdiag : ∀ i : V, tgmWeight hm A i i ≤ ‖A (fun _ ↦ i)‖)
    (hdom : (tensorGeneratedMatrix hm A).IsStrictlyRowDiagDominant) :
    IsStrictlyDiagDominantTensor (by omega) A := by
  rw [isStrictlyDiagDominantTensor_iff]
  intro i
  have hi := (Matrix.isStrictlyRowDiagDominant_iff.mp hdom) i
  rw [offDiagRowSum_tensorGeneratedMatrix, tensorGeneratedMatrix_apply_self,
    Real.norm_of_nonneg (sub_nonneg.mpr (hdiag i))] at hi
  rw [offDiagSliceSum_eq_tgmWeight_add_sum hm A i]
  linarith

/-- Under `s_{ii}(𝒜) ≤ ‖a_{i⋯i}‖`, the strictly diagonally dominant index set `J(𝒜)` coincides
with the strictly row diagonally dominant rows of the tensor-generated matrix. -/
theorem strictDiagDomSet_eq_tgm [SeminormedAddCommGroup R]
    (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hdiag : ∀ j : V, tgmWeight hm A j j ≤ ‖A (fun _ ↦ j)‖) (i : V) :
    i ∈ strictDiagDomSet (by omega) A ↔
      (tensorGeneratedMatrix hm A).offDiagRowSum i < ‖tensorGeneratedMatrix hm A i i‖ := by
  rw [mem_strictDiagDomSet_iff, offDiagSliceSum_eq_tgmWeight_add_sum hm A i,
    offDiagRowSum_tensorGeneratedMatrix, tensorGeneratedMatrix_apply_self,
    Real.norm_of_nonneg (sub_nonneg.mpr (hdiag i))]
  constructor <;> intro h <;> linarith

/-- Counterexample showing that without `s_{ii}(𝒜) ≤ ‖a_{i⋯i}‖`, row diagonal dominance of the
tensor-generated matrix does not imply diagonal dominance of the tensor. -/
theorem not_isDiagDominantTensor_of_isRowDiagDominant_tgm_without_diag_cond :
    ∃ A : Hypermatrix 4 (Fin 2) ℝ,
      (tensorGeneratedMatrix (by omega) A).IsRowDiagDominant ∧
      ¬ IsDiagDominantTensor (by omega) A := by
  refine ⟨counterexFourTensor,
    counterexFourTensor_tgm_isStrictlyRowDiagDominant.isRowDiagDominant, ?_⟩
  intro hdom
  have h0 := (isDiagDominantTensor_iff (by omega)).mp hdom 0
  rw [counterexFourTensor_diag, norm_zero, offDiagSliceSum_eq_tgmWeight_add_sum (by omega)] at h0
  have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [herase, Finset.sum_singleton, counterexFourTensor_tgmWeight_00,
    counterexFourTensor_tgmWeight_01] at h0
  norm_num at h0

end DiagDominanceBridge

section DigraphAndIrreducibility

variable {m : ℕ} {V R : Type*}

private lemma mem_erase_zero_iff {m : ℕ} (hm : 0 < m) (k : Fin m) :
    k ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m) ↔ 1 ≤ k.val := by
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
  omega

/-- Directed graph correspondence between a tensor `𝒜` (`Hypermatrix.digraph`) and its
representation matrix `R(|𝒜|)` (Lemma 4). -/
theorem digraph_adj_iff_matrixDigraph_repMatrix [Fintype V] [DecidableEq V]
    [NormedAddCommGroup R] (hm : 0 < m) (A : Hypermatrix m V R) (i j : V) :
    A.digraph.Adj i j ↔ matrixDigraph (repMatrix hm A) i j := by
  rw [Hypermatrix.digraph_adj, matrixDigraph_iff, repMatrix_apply]
  have hnonneg : ∀ idx ∈ (Finset.univ : Finset (Fin m → V)),
      0 ≤ (if idx ⟨0, hm⟩ = i ∧ ∃ k ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), idx k = j then
        ‖A idx‖
      else 0) := fun idx _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg hnonneg]; push Not
  constructor
  · rintro ⟨idx, hne, ⟨_, h0⟩, ⟨k, hk1, hkj⟩⟩
    refine ⟨idx, Finset.mem_univ idx, ?_⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0, ⟨k, (mem_erase_zero_iff hm k).mpr hk1, hkj⟩⟩ h]
    exact mt norm_eq_zero.mp hne
  · rintro ⟨idx, _, hne⟩
    by_cases hcond : idx ⟨0, hm⟩ = i ∧ ∃ k ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), idx k = j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at hne
      obtain ⟨k, hk, hkj⟩ := hcond.2
      exact ⟨idx, mt (fun h ↦ by rw [h, norm_zero]) hne, ⟨hm, hcond.1⟩,
        ⟨k, (mem_erase_zero_iff hm k).mp hk, hkj⟩⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond] at hne; exact absurd rfl hne

/-- Off-diagonal directed graph correspondence between a tensor `𝒜` (`Hypermatrix.digraph`) and
its tensor-generated matrix. -/
theorem digraph_adj_iff_matrixDigraph_tgm_of_ne [Fintype V] [DecidableEq V]
    [NormedAddCommGroup R] (hm : 2 ≤ m) (A : Hypermatrix m V R) {i j : V} (hij : i ≠ j) :
    A.digraph.Adj i j ↔ matrixDigraph (tensorGeneratedMatrix hm A) i j := by
  have hm0 : 0 < m := by omega
  rw [Hypermatrix.digraph_adj, matrixDigraph_iff, tensorGeneratedMatrix_apply_ne hm A hij,
    tgmWeight_def]
  have hm1_ne : (1 : ℝ) / ((m - 1 : ℕ) : ℝ) ≠ 0 :=
    one_div_ne_zero (by exact_mod_cast (show m - 1 ≠ 0 by omega))
  rw [ne_eq, mul_eq_zero, not_or]
  have hinner_nonneg : ∀ k ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m),
      0 ≤ ∑ idx : Fin m → V,
        if idx ⟨0, hm0⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0 :=
    fun k _ ↦ Finset.sum_nonneg fun idx _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  rw [Finset.sum_eq_zero_iff_of_nonneg hinner_nonneg]
  have hidx_nonneg : ∀ k : Fin m, ∀ idx' ∈ (Finset.univ : Finset (Fin m → V)),
      0 ≤ (if idx' ⟨0, hm0⟩ = i ∧ idx' k = j ∧ ¬ IsDiagIndex idx' then ‖A idx'‖ else 0) :=
    fun _ _ _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  constructor
  · rintro ⟨idx, hne, ⟨_, h0⟩, ⟨k, hk1, hkj⟩⟩
    refine ⟨hm1_ne, ?_⟩; push Not
    refine ⟨k, (mem_erase_zero_iff hm0 k).mpr hk1, ?_⟩
    rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg (hidx_nonneg k)]; push Not
    have hnotdiag : ¬ IsDiagIndex idx := fun hd ↦ by
      have := (isDiagIndex_def idx).mp hd ⟨0, hm0⟩ k; rw [h0, hkj] at this; exact hij this
    refine ⟨idx, Finset.mem_univ idx, ?_⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0, hkj, hnotdiag⟩ h]
    exact mt norm_eq_zero.mp hne
  · rintro ⟨_, hsum⟩; push Not at hsum
    obtain ⟨k, hk, hkne⟩ := hsum
    rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg (hidx_nonneg k)] at hkne; push Not at hkne
    obtain ⟨idx, _, hne⟩ := hkne
    by_cases hcond : idx ⟨0, hm0⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at hne
      exact ⟨idx, mt (fun h ↦ by rw [h, norm_zero]) hne, ⟨hm0, hcond.1⟩,
        ⟨k, (mem_erase_zero_iff hm0 k).mp hk, hcond.2.1⟩⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond] at hne; exact absurd rfl hne

/-- Helper equivalence: any matrix sharing the off-diagonal directed graph of `𝒜` is block
irreducible iff `𝒜` is weakly irreducible. -/
private theorem isWeaklyIrreducibleZero_iff_isBlockIrreducible_of_offDiag_graph
    [Fintype V] [Nonempty V] [Zero R] (hm : 0 < m)
    (A : Hypermatrix m V R) (M : Matrix V V ℝ)
    (hgraph : ∀ i j : V, i ≠ j → (A.digraph.Adj i j ↔ matrixDigraph M i j)) :
    A.IsWeaklyIrreducibleZero ↔ M.IsBlockIrreducible := by
  classical
  rw [Hypermatrix.isWeaklyIrreducibleZero_iff_of_pos hm, Matrix.isBlockIrreducible_iff,
    Matrix.isBlockReducible_iff]
  constructor
  · intro hA
    refine ⟨inferInstance, ?_⟩
    rintro ⟨s, hsne, hsuniv, hzero⟩
    let I : Set V := (s : Set V)ᶜ
    have hIne : I.Nonempty := by
      by_contra h; push Not at h; apply hsuniv; rw [Finset.eq_univ_iff_forall]
      intro x; by_contra hxs; have hxI : x ∈ I := hxs; rw [h] at hxI; exact hxI
    have hIuniv : I ≠ Set.univ := by
      obtain ⟨x, hx⟩ := hsne; intro heq; exact (heq ▸ Set.mem_univ x : x ∈ I) hx
    obtain ⟨idx, h0, ⟨k, hk, hnk⟩, hne0⟩ := hA I hIne hIuniv
    have hij : idx ⟨0, hm⟩ ≠ idx k := fun heq ↦ hnk (heq ▸ h0)
    have hk1 : 1 ≤ k.val :=
      (mem_erase_zero_iff hm k).mp (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
    have htd : A.digraph.Adj (idx ⟨0, hm⟩) (idx k) :=
      (Hypermatrix.digraph_adj A _ _).mpr ⟨idx, hne0, ⟨hm, rfl⟩, ⟨k, hk1, rfl⟩⟩
    have hmd : M (idx ⟨0, hm⟩) (idx k) ≠ 0 := matrixDigraph_iff.mp ((hgraph _ _ hij).mp htd)
    exact hmd (hzero _ h0 _ (by by_contra hnot; exact hnk hnot))
  · rintro ⟨_, hM⟩ I hIne hIuniv
    let s : Finset V := Finset.univ.filter (fun v ↦ v ∉ I)
    have hsne : s.Nonempty := by
      have : ∃ x : V, x ∉ I := by by_contra h; push Not at h; apply hIuniv; ext x; simp [h x]
      obtain ⟨x, hx⟩ := this; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    have hsuniv : s ≠ Finset.univ := by
      obtain ⟨x, hx⟩ := hIne; intro heq
      exact (Finset.mem_filter.mp (heq ▸ Finset.mem_univ x : x ∈ s)).2 hx
    have hex : ∃ i ∉ s, ∃ j ∈ s, M i j ≠ 0 := by
      by_contra hno; push Not at hno; exact hM ⟨s, hsne, hsuniv, hno⟩
    obtain ⟨i, hi, j, hj, hMij⟩ := hex
    have hiI : i ∈ I := by
      by_contra hni; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩)
    have hjI : j ∉ I := (Finset.mem_filter.mp hj).2
    have htd : A.digraph.Adj i j :=
      (hgraph i j (fun heq ↦ hjI (heq ▸ hiI))).mpr (matrixDigraph_iff.mpr hMij)
    obtain ⟨idx, hne0, ⟨_, h0⟩, ⟨k, hk1, hkj⟩⟩ := (Hypermatrix.digraph_adj A i j).mp htd
    exact ⟨idx, h0 ▸ hiI, ⟨k, (Finset.mem_erase.mp ((mem_erase_zero_iff hm k).mpr hk1)).1,
      hkj ▸ hjI⟩, hne0⟩

/-- A tensor `𝒜` is weakly irreducible if and only if its tensor-generated matrix is block
irreducible. -/
theorem isWeaklyIrreducibleZero_iff_isBlockIrreducible_tgm [Fintype V] [Nonempty V]
    [DecidableEq V] [NormedAddCommGroup R] (hm : 2 ≤ m) (A : Hypermatrix m V R) :
    A.IsWeaklyIrreducibleZero ↔ (tensorGeneratedMatrix hm A).IsBlockIrreducible :=
  isWeaklyIrreducibleZero_iff_isBlockIrreducible_of_offDiag_graph (by omega) A
    (tensorGeneratedMatrix hm A) fun _ _ hij ↦ digraph_adj_iff_matrixDigraph_tgm_of_ne hm A hij

/-- If a tensor `𝒜` is irreducible, then its tensor-generated matrix is block irreducible. -/
theorem isBlockIrreducible_tgm_of_isIrreducible [Fintype V] [Nonempty V]
    [DecidableEq V] [NormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hA : A.IsIrreducible) : (tensorGeneratedMatrix hm A).IsBlockIrreducible :=
  (isWeaklyIrreducibleZero_iff_isBlockIrreducible_tgm hm A).mp (hA.isWeaklyIrreducibleZero hm)

/-- A tensor `𝒜` is weakly irreducible if and only if its representation matrix `R(|𝒜|)` is
block irreducible. -/
theorem isWeaklyIrreducibleZero_iff_isBlockIrreducible_repMatrix [Fintype V] [Nonempty V]
    [DecidableEq V] [NormedAddCommGroup R] (hm : 2 ≤ m) (A : Hypermatrix m V R) :
    A.IsWeaklyIrreducibleZero ↔ (repMatrix (by omega) A).IsBlockIrreducible :=
  isWeaklyIrreducibleZero_iff_isBlockIrreducible_of_offDiag_graph (by omega) A
    (repMatrix (by omega) A) fun i j _ ↦ digraph_adj_iff_matrixDigraph_repMatrix (by omega) A i j

end DigraphAndIrreducibility

section PositiveDefinitenessBridge

variable {m : ℕ} {V : Type*}

/-- Every even-order symmetric `H`-tensor with nonnegative diagonal entries is strictly positive
definite: `𝒜 x^m > 0` for all `x ≠ 0`. -/
theorem posDef_of_even_isSymmetric_isHTensor_nonneg_diag [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) (heven : Even m) {A : Hypermatrix m V ℝ} (hsym : A.IsSymmetric)
    (hdiag : ∀ i : V, 0 ≤ A (fun _ ↦ i)) (hH : IsHTensor (by omega) A) :
    ∀ x : V → ℝ, x ≠ 0 → 0 < A.eval x := by
  intro x hx0
  rw [isHTensor_def] at hH
  obtain ⟨w, hwpos, hdom⟩ := hH
  have hdiag_split :
      A.eval x =
        (∑ i : V, A (fun _ ↦ i) * x i ^ m) +
          ∑ idx : Fin m → V, if ¬ IsDiagIndex idx then A idx * ∏ k : Fin m, x (idx k) else 0 := by
    rw [Hypermatrix.eval_def]
    have hpart :
        (∑ idx : Fin m → V, A idx * ∏ k : Fin m, x (idx k)) =
          (∑ idx : Fin m → V, if IsDiagIndex idx then A idx * ∏ k : Fin m, x (idx k) else 0) +
            ∑ idx : Fin m → V, if ¬ IsDiagIndex idx then A idx * ∏ k : Fin m, x (idx k) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      by_cases h : IsDiagIndex idx <;> simp [h]
    rw [hpart]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun idx _ ↦ idx ⟨0, by omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      have ha' := (isDiagIndex_iff_eq_const (by omega) a).mp (Finset.mem_filter.mp ha).2
      have hb' := (isDiagIndex_iff_eq_const (by omega) b).mp (Finset.mem_filter.mp hb).2
      rw [ha', hb', hab]
    · intro i _
      exact ⟨fun _ ↦ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isDiagIndex_const i⟩, rfl⟩
    · intro idx hidx
      have hidx' := (isDiagIndex_iff_eq_const (by omega) idx).mp (Finset.mem_filter.mp hidx).2
      conv_lhs => rw [hidx']
      simp [Finset.prod_const]
  have hoff_ge :
      -(∑ idx : Fin m → V,
        if ¬ IsDiagIndex idx then |A idx| * ∏ k : Fin m, |x (idx k)| else 0) ≤
      ∑ idx : Fin m → V, if ¬ IsDiagIndex idx then A idx * ∏ k : Fin m, x (idx k) else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun idx _ ↦ ?_
    by_cases h : IsDiagIndex idx
    · simp [h]
    · simp only [h, not_false_eq_true, ↓reduceIte]
      have habs : |A idx * ∏ k : Fin m, x (idx k)| = |A idx| * ∏ k : Fin m, |x (idx k)| := by
        rw [abs_mul, Finset.abs_prod]
      rw [← habs]
      exact neg_abs_le _
  have hamgm :
      (∑ idx : Fin m → V,
        if ¬ IsDiagIndex idx then |A idx| * ∏ k : Fin m, |x (idx k)| else 0) ≤
      (1 / (m : ℝ)) *
        ∑ t : Fin m,
          ∑ idx : Fin m → V,
            if ¬ IsDiagIndex idx then
              |A idx| * (∏ k ∈ Finset.univ.erase t, w (idx k)) *
                (x (idx t) ^ m / w (idx t) ^ (m - 1))
            else 0 := by
    have hcard_pos : 0 < (Finset.univ : Finset (Fin m)).card := by simp; omega
    have hle1 :
        (∑ idx : Fin m → V,
          if ¬ IsDiagIndex idx then |A idx| * ∏ k : Fin m, |x (idx k)| else 0) ≤
        ∑ idx : Fin m → V,
          if ¬ IsDiagIndex idx then
            |A idx| * (∏ k : Fin m, w (idx k)) *
              ((1 / (m : ℝ)) * ∑ t : Fin m, (|x (idx t)| / w (idx t)) ^ m)
          else 0 := by
      refine Finset.sum_le_sum fun idx _ ↦ ?_
      by_cases h : IsDiagIndex idx
      · simp [h]
      · simp only [h, not_false_eq_true, ↓reduceIte]
        have hprod_eq :
            ∏ k : Fin m, |x (idx k)| =
              (∏ k : Fin m, w (idx k)) * ∏ k : Fin m, (|x (idx k)| / w (idx k)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ ↦ (mul_div_cancel₀ _ (hwpos (idx k)).ne').symm
        rw [hprod_eq, ← mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun k _ ↦ (hwpos _).le))
        have hgm := prod_le_avg_sum_pow hcard_pos
          (f := fun k : Fin m ↦ |x (idx k)| / w (idx k))
          (fun k _ ↦ div_nonneg (abs_nonneg _) (hwpos _).le)
        simpa [Finset.card_fin] using hgm
    have heq2 :
        (∑ idx : Fin m → V,
          if ¬ IsDiagIndex idx then
            |A idx| * (∏ k : Fin m, w (idx k)) *
              ((1 / (m : ℝ)) * ∑ t : Fin m, (|x (idx t)| / w (idx t)) ^ m)
          else 0) =
        (1 / (m : ℝ)) *
          ∑ t : Fin m,
            ∑ idx : Fin m → V,
              if ¬ IsDiagIndex idx then
                |A idx| * (∏ k ∈ Finset.univ.erase t, w (idx k)) *
                  (x (idx t) ^ m / w (idx t) ^ (m - 1))
              else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      by_cases h : IsDiagIndex idx
      · simp [h]
      · simp only [h, not_false_eq_true, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hsplit :
            ∏ k : Fin m, w (idx k) =
              w (idx t) * ∏ k ∈ Finset.univ.erase t, w (idx k) :=
          (Finset.mul_prod_erase Finset.univ (fun k ↦ w (idx k)) (Finset.mem_univ t)).symm
        have hw_pow : w (idx t) ^ m = w (idx t) * w (idx t) ^ (m - 1) := by
          cases m with
          | zero => omega
          | succ n => simp [pow_succ']
        have hwt_ne : w (idx t) ≠ 0 := (hwpos (idx t)).ne'
        rw [div_pow, heven.pow_abs, hsplit, hw_pow]
        field_simp [hwt_ne]
    linarith
  have hsym_term : ∀ t : Fin m,
      (∑ idx : Fin m → V,
        if ¬ IsDiagIndex idx then
          |A idx| * (∏ k ∈ Finset.univ.erase t, w (idx k)) *
            (x (idx t) ^ m / w (idx t) ^ (m - 1))
        else 0) =
      ∑ idx : Fin m → V,
        if ¬ IsDiagIndex idx then
          |A idx| * (∏ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), w (idx k)) *
            (x (idx ⟨0, by omega⟩) ^ m / w (idx ⟨0, by omega⟩) ^ (m - 1))
        else 0 := by
    intro t
    let σ : Equiv.Perm (Fin m) := Equiv.swap (⟨0, by omega⟩ : Fin m) t
    let e : (Fin m → V) ≃ (Fin m → V) := Equiv.arrowCongr σ (Equiv.refl V)
    refine Fintype.sum_equiv e _ _ fun idx ↦ ?_
    have he_apply : ∀ k : Fin m, e idx k = idx (σ k) := fun k ↦ by simp [e, σ]
    have hcomp : e idx = idx ∘ σ := funext he_apply
    have hAeq : A (e idx) = A idx := by rw [hcomp]; exact hsym σ idx
    have hdiag_iff : IsDiagIndex (e idx) ↔ IsDiagIndex idx := by
      rw [hcomp]; exact isDiagIndex_comp_perm
    have he0 : e idx ⟨0, by omega⟩ = idx t := by simp [he_apply, σ]
    have hprod_eq :
        ∏ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), w (e idx k) =
          ∏ k ∈ Finset.univ.erase t, w (idx k) := by
      refine Finset.prod_bij (fun k _ ↦ σ k) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_ ?_
      · intro k hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
        intro ht; apply hk; simpa [σ] using congrArg σ ht
      · intro k hk
        refine ⟨σ k, ?_, by simp [σ]⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
        intro h0; apply hk; simpa [σ] using congrArg σ h0
      · intro k _; simp [he_apply]
    simp only [hdiag_iff, hAeq, he0, hprod_eq]
  have havg_eq :
      ((1 / (m : ℝ)) *
        ∑ t : Fin m,
          ∑ idx : Fin m → V,
            if ¬ IsDiagIndex idx then
              |A idx| * (∏ k ∈ Finset.univ.erase t, w (idx k)) *
                (x (idx t) ^ m / w (idx t) ^ (m - 1))
            else 0) =
      ∑ i : V,
        (∑ idx : Fin m → V,
          if idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx then
            ‖A idx‖ * ∏ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), w (idx k)
          else 0) * (x i ^ m / w i ^ (m - 1)) := by
    rw [Finset.sum_congr rfl fun t _ ↦ hsym_term t, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [← mul_assoc, one_div_mul_cancel hm_ne, one_mul]
    have hgroup :
        (∑ i : V,
          (∑ idx : Fin m → V,
            if idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx then
              ‖A idx‖ * ∏ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), w (idx k)
            else 0) * (x i ^ m / w i ^ (m - 1))) =
        ∑ idx : Fin m → V,
          ∑ i : V,
            if idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx then
              |A idx| * (∏ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), w (idx k)) *
                (x i ^ m / w i ^ (m - 1))
            else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      split_ifs <;> simp [Real.norm_eq_abs]
    rw [hgroup]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    by_cases hnd : ¬ IsDiagIndex idx
    · rw [Finset.sum_eq_single (idx ⟨0, by omega⟩)]
      · simp [hnd]
      · intro i _ hi; simp [hi.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hnd, ↓reduceIte]
      refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
      simp
  have hstrict :
      (∑ i : V,
        (∑ idx : Fin m → V,
          if idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx then
            ‖A idx‖ * ∏ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), w (idx k)
          else 0) * (x i ^ m / w i ^ (m - 1))) <
      ∑ i : V, A (fun _ ↦ i) * x i ^ m := by
    have hex : ∃ i₀ : V, x i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hfac : 0 ≤ x i ^ m / w i ^ (m - 1) :=
        div_nonneg (heven.pow_nonneg (x i)) (pow_nonneg (hwpos i).le _)
      have hdomi := hdom i
      rw [Real.norm_of_nonneg (hdiag i)] at hdomi
      have hmul := mul_le_mul_of_nonneg_right hdomi.le hfac
      have hrhs : A (fun _ ↦ i) * w i ^ (m - 1) * (x i ^ m / w i ^ (m - 1)) =
          A (fun _ ↦ i) * x i ^ m := by
        have hne : w i ^ (m - 1) ≠ 0 := pow_ne_zero _ (hwpos i).ne'
        field_simp [hne]
      linarith
    · have hxm_pos : 0 < x i₀ ^ m := by
        rw [← heven.pow_abs]; exact pow_pos (abs_pos.mpr hi₀) m
      have hfac : 0 < x i₀ ^ m / w i₀ ^ (m - 1) :=
        div_pos hxm_pos (pow_pos (hwpos i₀) _)
      have hdomi := hdom i₀
      rw [Real.norm_of_nonneg (hdiag i₀)] at hdomi
      have hmul := mul_lt_mul_of_pos_right hdomi hfac
      have hrhs : A (fun _ ↦ i₀) * w i₀ ^ (m - 1) * (x i₀ ^ m / w i₀ ^ (m - 1)) =
          A (fun _ ↦ i₀) * x i₀ ^ m := by
        have hne : w i₀ ^ (m - 1) ≠ 0 := pow_ne_zero _ (hwpos i₀).ne'
        field_simp [hne]
      linarith
  linarith

/-- Every even-order symmetric `H`-tensor with nonnegative diagonal entries is positive
semidefinite. -/
theorem isPositiveSemidefiniteTensor_of_even_isSymmetric_isHTensor_nonneg_diag
    [Fintype V] [DecidableEq V] (hm : 2 ≤ m) (heven : Even m) {A : Hypermatrix m V ℝ}
    (hsym : A.IsSymmetric) (hdiag : ∀ i : V, 0 ≤ A (fun _ ↦ i))
    (hH : IsHTensor (by omega) A) :
    IsPositiveSemidefiniteTensor A := by
  rw [isPositiveSemidefiniteTensor_iff]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Hypermatrix.eval_def]
    simp [zero_pow (show m ≠ 0 by omega)]
  · exact (posDef_of_even_isSymmetric_isHTensor_nonneg_diag hm heven hsym hdiag hH x hx).le

/-- Even-order symmetric tensors with nonnegative diagonals and `s_{ii}(𝒜) ≤ a_{i⋯i}` whose
tensor-generated matrix is an `H`-matrix are positive semidefinite. -/
theorem isPositiveSemidefiniteTensor_of_even_isSymmetric_isHMatrix_tgm
    [Fintype V] [DecidableEq V] (hm : 2 ≤ m) (heven : Even m) {A : Hypermatrix m V ℝ}
    (hsym : A.IsSymmetric) (hdiag : ∀ i : V, 0 ≤ A (fun _ ↦ i))
    (hstand : ∀ i : V, tgmWeight hm A i i ≤ A (fun _ ↦ i))
    (hH : (tensorGeneratedMatrix hm A).IsHMatrix) :
    IsPositiveSemidefiniteTensor A := by
  have hstand' : ∀ i : V, tgmWeight hm A i i ≤ ‖A (fun _ ↦ i)‖ := fun i ↦ by
    rw [Real.norm_of_nonneg (hdiag i)]; exact hstand i
  exact isPositiveSemidefiniteTensor_of_even_isSymmetric_isHTensor_nonneg_diag hm heven hsym hdiag
    (isHTensor_of_isHMatrix_tensorGeneratedMatrix hm hstand' hH)

/-- Order-8 symmetric binary tensor with entries `-1` on multi-indices having six `0`s and two
`1`s (or vice versa), and `0` elsewhere. -/
private def counterexEightTensor : Hypermatrix 8 (Fin 2) ℝ :=
  fun idx ↦
    let c := (Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0)).card
    if c = 6 ∨ c = 2 then -1 else 0

private theorem counterexEightTensor_isSymmetric : counterexEightTensor.IsSymmetric := by
  intro σ idx; simp only [counterexEightTensor, card_zero_filter_comp_perm]

private theorem counterexEightTensor_diag (i : Fin 2) :
    counterexEightTensor (fun _ ↦ i) = 0 := by
  fin_cases i <;> simp [counterexEightTensor]

private theorem counterexEightTensor_flip (idx : Fin 8 → Fin 2) :
    counterexEightTensor (fun k ↦ 1 - idx k) = counterexEightTensor idx := by
  simp only [counterexEightTensor]
  have hcomp :
      Finset.univ.filter (fun k : Fin 8 ↦ 1 - idx k = 0) =
        (Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0))ᶜ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    rcases fin2_eq_zero_or_one (idx k) with h | h <;> simp [h]
  rw [hcomp, Finset.card_compl, Fintype.card_fin]
  have hle : (Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0)).card ≤ 8 :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hiff : (8 - (Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0)).card = 6 ∨
      8 - (Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0)).card = 2) ↔
      ((Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0)).card = 6 ∨
      (Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0)).card = 2) := by omega
  simp [hiff]

/-- Number of binary 6-tuples with `r` zeros equals `Nat.choose 6 r`. -/
private theorem card_fin6_zeros (r : ℕ) :
    (Finset.univ.filter (fun f : Fin 6 → Fin 2 ↦
      (Finset.univ.filter (fun k : Fin 6 ↦ f k = 0)).card = r)).card = Nat.choose 6 r := by
  have hbij :
      (Finset.univ.filter (fun f : Fin 6 → Fin 2 ↦
        (Finset.univ.filter (fun k : Fin 6 ↦ f k = 0)).card = r)).card =
      ((Finset.univ : Finset (Fin 6)).powersetCard r).card := by
    refine Finset.card_bij (fun f _ ↦ Finset.univ.filter (fun k : Fin 6 ↦ f k = 0)) ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
    · intro a _ b _ hab
      funext k
      have hmem : a k = 0 ↔ b k = 0 := by simpa using Finset.ext_iff.mp hab k
      rcases fin2_eq_zero_or_one (a k) with ha | ha <;>
        rcases fin2_eq_zero_or_one (b k) with hb | hb <;> simp_all
    · intro s hs
      refine ⟨fun k ↦ if k ∈ s then 0 else 1, ?_, by ext k; simp⟩
      have hfilt : Finset.univ.filter (fun k : Fin 6 ↦ (if k ∈ s then (0 : Fin 2) else 1) = 0) =
          s := by ext k; simp
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hfilt]; exact (Finset.mem_powersetCard.mp hs).2⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Bijection between `idx : Fin 8 → Fin 2` with fixed `(idx 0, idx 1) = (a, b)` and `Fin 6 → Fin 2`
giving exact counts for `counterexEightTensor`'s TGM weights. -/
private theorem counterexEightTensor_slice_count (a b : Fin 2) (r₁ r₂ : ℕ) (hne : r₁ ≠ r₂)
    (hspec : ∀ idx : Fin 8 → Fin 2, idx 0 = a → idx 1 = b →
      ((Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0)).card = 6 ↔
        (Finset.univ.filter (fun t : Fin 6 ↦ idx t.succ.succ = 0)).card = r₁) ∧
      ((Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0)).card = 2 ↔
        (Finset.univ.filter (fun t : Fin 6 ↦ idx t.succ.succ = 0)).card = r₂)) :
    tgmWeight (by omega) counterexEightTensor a b =
      (Nat.choose 6 r₁ + Nat.choose 6 r₂ : ℕ) := by
  rw [tgmWeight_eq_slice_one_of_isSymmetric (by omega) counterexEightTensor_isSymmetric]
  let P : (Fin 8 → Fin 2) → Prop := fun idx ↦
    idx 0 = a ∧ idx 1 = b ∧
      ((Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0)).card = 6 ∨
        (Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0)).card = 2)
  have hsum :
      (∑ idx : Fin 8 → Fin 2,
        if idx ⟨0, by omega⟩ = a ∧ idx ⟨1, by omega⟩ = b ∧ ¬ IsDiagIndex idx then
          ‖counterexEightTensor idx‖
        else 0) =
      ((Finset.univ.filter P).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    by_cases hP : P idx
    · have hnd : ¬ IsDiagIndex idx := by
        intro hd
        have hconst : ∀ k : Fin 8, idx k = idx 0 :=
          fun k ↦ congrFun ((isDiagIndex_iff_eq_const (by omega) idx).mp hd) k
        have hfilt : (Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0)).card = 8 ∨
            (Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0)).card = 0 := by
          rcases fin2_eq_zero_or_one (idx 0) with h0 | h0
          · left; have : Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0) = Finset.univ := by
              ext k; simp [hconst k, h0]
            simp [this]
          · right; have : Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0) = ∅ := by
              ext k; simp [hconst k, h0]
            simp [this]
        rcases hP.2.2 with h | h <;> rcases hfilt with h' | h' <;> omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hP.1, hP.2.1, hnd⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hP h)]
      simp [counterexEightTensor, hP.2.2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hP)]
      split_ifs with h1
      · have hnc : ¬ ((Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0)).card = 6 ∨
            (Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0)).card = 2) :=
          fun hc ↦ hP ⟨h1.1, h1.2.1, hc⟩
        simp [counterexEightTensor, hnc]
      · rfl
  rw [hsum]
  norm_cast
  let F1 := Finset.univ.filter (fun f : Fin 6 → Fin 2 ↦
    (Finset.univ.filter (fun k : Fin 6 ↦ f k = 0)).card = r₁)
  let F2 := Finset.univ.filter (fun f : Fin 6 → Fin 2 ↦
    (Finset.univ.filter (fun k : Fin 6 ↦ f k = 0)).card = r₂)
  have hdisj : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    exact hne ((Finset.mem_filter.mp hf1).2.symm.trans (Finset.mem_filter.mp hf2).2)
  have hbij : (Finset.univ.filter P).card = (F1 ∪ F2).card := by
    refine Finset.card_bij (fun idx _ t ↦ idx t.succ.succ) ?_ ?_ ?_
    · intro idx hidx
      obtain ⟨h0, h1, hc⟩ := (Finset.mem_filter.mp hidx).2
      have hs := hspec idx h0 h1
      simp only [Finset.mem_union, F1, F2, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hc with hc | hc
      · exact Or.inl (hs.1.mp hc)
      · exact Or.inr (hs.2.mp hc)
    · intro x hx y hy hxy
      obtain ⟨hx0, hx1, _⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hy0, hy1, _⟩ := (Finset.mem_filter.mp hy).2
      funext k
      match k with
      | ⟨0, _⟩ => exact hx0.trans hy0.symm
      | ⟨1, _⟩ => exact hx1.trans hy1.symm
      | ⟨j + 2, hj⟩ => exact congrFun hxy ⟨j, by omega⟩
    · intro f hf
      let idx : Fin 8 → Fin 2 := fun k ↦
        match k with
        | ⟨0, _⟩ => a
        | ⟨1, _⟩ => b
        | ⟨j + 2, hj⟩ => f ⟨j, by omega⟩
      have htail : (fun t : Fin 6 ↦ idx t.succ.succ) = f := by funext ⟨j, hj⟩; rfl
      have htail' : ∀ t : Fin 6, idx t.succ.succ = f t := fun t ↦ congrFun htail t
      have hs := hspec idx rfl rfl
      refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, ?_⟩, htail⟩
      simp only [Finset.mem_union, F1, F2, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with hf | hf
      · exact Or.inl (hs.1.mpr (by simpa only [htail'] using hf))
      · exact Or.inr (hs.2.mpr (by simpa only [htail'] using hf))
  rw [hbij, Finset.card_union_of_disjoint hdisj, card_fin6_zeros r₁, card_fin6_zeros r₂]

private theorem fin8_zero_count_split (idx : Fin 8 → Fin 2) :
    (Finset.univ.filter (fun k : Fin 8 ↦ idx k = 0)).card =
      (if idx 0 = 0 then 1 else 0) + (if idx 1 = 0 then 1 else 0) +
        (Finset.univ.filter (fun t : Fin 6 ↦ idx t.succ.succ = 0)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one]
  omega

private theorem counterexEightTensor_tgmWeight_00 :
    tgmWeight (by omega) counterexEightTensor 0 0 = 16 := by
  have h := counterexEightTensor_slice_count 0 0 4 0 (by decide) fun idx h0 h1 ↦ by
    have hs := fin8_zero_count_split idx
    simp only [h0, h1, ↓reduceIte] at hs
    omega
  rw [h]
  norm_num [Nat.choose]

private theorem counterexEightTensor_tgmWeight_01 :
    tgmWeight (by omega) counterexEightTensor 0 1 = 12 := by
  have h := counterexEightTensor_slice_count 0 1 5 1 (by decide) fun idx h0 h1 ↦ by
    have hs := fin8_zero_count_split idx
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h0, h1, h10, ↓reduceIte] at hs
    omega
  rw [h]
  norm_num [Nat.choose]

/-- Counterexample showing that without `s_{ii}(𝒜) ≤ a_{i⋯i}`, an even-order symmetric tensor
with nonnegative diagonals and `H`-matrix tensor-generated matrix need not be positive
semidefinite. -/
theorem not_isPositiveSemidefiniteTensor_of_isHMatrix_tgm_without_diag_cond :
    ∃ A : Hypermatrix 8 (Fin 2) ℝ,
      A.IsSymmetric ∧
      (∀ i : Fin 2, 0 ≤ A (fun _ ↦ i)) ∧
      (tensorGeneratedMatrix (by omega) A).IsHMatrix ∧
      ¬ IsPositiveSemidefiniteTensor A := by
  refine ⟨counterexEightTensor, counterexEightTensor_isSymmetric,
    fun i ↦ by rw [counterexEightTensor_diag], ?_, ?_⟩
  · apply Matrix.IsStrictlyRowDiagDominant.isHMatrix
    rw [Matrix.isStrictlyRowDiagDominant_iff]
    intro i
    rw [offDiagRowSum_tensorGeneratedMatrix, tensorGeneratedMatrix_apply_self,
      counterexEightTensor_diag, norm_zero, zero_sub]
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [herase, Finset.sum_singleton, counterexEightTensor_tgmWeight_01,
        counterexEightTensor_tgmWeight_00]
      norm_num
    · have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      have h11 : tgmWeight (by omega) counterexEightTensor 1 1 = 16 := by
        have := tgmWeight_flip_fin2 (by omega) counterexEightTensor counterexEightTensor_flip 0 0
        simpa [counterexEightTensor_tgmWeight_00] using this
      have h10 : tgmWeight (by omega) counterexEightTensor 1 0 = 12 := by
        have := tgmWeight_flip_fin2 (by omega) counterexEightTensor counterexEightTensor_flip 0 1
        simpa [counterexEightTensor_tgmWeight_01] using this
      rw [herase, Finset.sum_singleton, h10, h11]
      norm_num
  · rw [isPositiveSemidefiniteTensor_iff]
    intro hpsd
    have hval := hpsd (fun _ ↦ 1)
    rw [Hypermatrix.eval_def] at hval
    have hones : ∀ idx : Fin 8 → Fin 2,
        counterexEightTensor idx * (∏ _k : Fin 8, (1 : ℝ)) = counterexEightTensor idx := fun _ ↦ by
      simp
    simp_rw [hones] at hval
    let idx0 : Fin 8 → Fin 2 := fun k ↦ if k.val < 6 then 0 else 1
    have hidx0 : counterexEightTensor idx0 = -1 := by
      simp only [counterexEightTensor]
      have hcard : (Finset.univ.filter (fun k : Fin 8 ↦ idx0 k = 0)).card = 6 := by decide
      simp [hcard]
    have hle : ∀ idx : Fin 8 → Fin 2, counterexEightTensor idx ≤ 0 := fun idx ↦ by
      simp only [counterexEightTensor]
      split_ifs <;> norm_num
    have hlt : ∑ idx : Fin 8 → Fin 2, counterexEightTensor idx < 0 := by
      calc
        ∑ idx : Fin 8 → Fin 2, counterexEightTensor idx
          < ∑ _idx : Fin 8 → Fin 2, (0 : ℝ) :=
          Finset.sum_lt_sum (fun idx _ ↦ hle idx)
            ⟨idx0, Finset.mem_univ idx0, by rw [hidx0]; norm_num⟩
        _ = 0 := by simp
    linarith

end PositiveDefinitenessBridge

section SymmetryBridge

variable {m : ℕ} {V R : Type*}

/-- The tensor-generated matrix of any symmetric tensor is symmetric. -/
theorem isSymm_tensorGeneratedMatrix_of_isSymmetric [Fintype V] [DecidableEq V] [Norm R]
    (hm : 2 ≤ m) {A : Hypermatrix m V R} (hsym : A.IsSymmetric) :
    (tensorGeneratedMatrix hm A).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [tensorGeneratedMatrix_apply_ne hm A (Ne.symm hij),
      tensorGeneratedMatrix_apply_ne hm A hij]
    simp only [tgmWeight_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let σ : Equiv.Perm (Fin m) := Equiv.swap (⟨0, by omega⟩ : Fin m) k
    let e : (Fin m → V) ≃ (Fin m → V) := Equiv.arrowCongr σ (Equiv.refl V)
    refine Fintype.sum_equiv e _ _ fun idx ↦ ?_
    have hcomp : e idx = idx ∘ σ := funext fun a ↦ by simp [e, σ]
    have hAeq : A (e idx) = A idx := by rw [hcomp]; exact hsym σ idx
    have hdiag_iff : IsDiagIndex (e idx) ↔ IsDiagIndex idx := by
      rw [hcomp]; exact isDiagIndex_comp_perm
    have he0 : e idx ⟨0, by omega⟩ = idx k := by rw [hcomp]; simp [σ]
    have hek : e idx k = idx ⟨0, by omega⟩ := by rw [hcomp]; simp [σ]
    have hand :
        (idx ⟨0, by omega⟩ = j ∧ idx k = i ∧ ¬ IsDiagIndex idx) ↔
          (idx k = i ∧ idx ⟨0, by omega⟩ = j ∧ ¬ IsDiagIndex idx) := by tauto
    simp only [hAeq, hdiag_iff, he0, hek, hand]

/-- The tensor-generated matrix of any strongly symmetric tensor is symmetric. -/
theorem isSymm_tensorGeneratedMatrix_of_isStronglySymmetric [Fintype V] [DecidableEq V] [Norm R]
    (hm : 2 ≤ m) {A : Hypermatrix m V R} (hA : IsStronglySymmetric A) :
    (tensorGeneratedMatrix hm A).IsSymm :=
  isSymm_tensorGeneratedMatrix_of_isSymmetric hm hA.isSymmetric

/-- Order-3 symmetric nonnegative tensor with diagonal entries `10`, entries `1` on permutations
of `(0, 0, 1)`, and entries `2` on permutations of `(1, 1, 0)`. -/
private def symmNotStronglySymmTensor : Hypermatrix 3 (Fin 2) ℝ :=
  fun idx ↦
    match (Finset.univ.filter (fun k : Fin 3 ↦ idx k = 0)).card with
    | 3 => 10
    | 0 => 10
    | 2 => 1
    | _ => 2

private theorem symmNotStronglySymmTensor_isSymmetric :
    symmNotStronglySymmTensor.IsSymmetric := by
  intro σ idx; simp only [symmNotStronglySymmTensor, card_zero_filter_comp_perm]

private theorem symmNotStronglySymmTensor_isNonneg :
    symmNotStronglySymmTensor.IsNonneg := by
  intro idx; simp only [symmNotStronglySymmTensor]; split <;> norm_num

private theorem symmNotStronglySymmTensor_diag (i : Fin 2) :
    symmNotStronglySymmTensor (fun _ ↦ i) = 10 := by
  fin_cases i <;> simp [symmNotStronglySymmTensor]

private theorem symmNotStronglySymmTensor_norm_le_two_of_not_diag
    {idx : Fin 3 → Fin 2} (hnd : ¬ IsDiagIndex idx) :
    ‖symmNotStronglySymmTensor idx‖ ≤ 2 := by
  have hne3 : (Finset.univ.filter (fun k : Fin 3 ↦ idx k = 0)).card ≠ 3 := by
    intro h3
    have hall : Finset.univ.filter (fun k : Fin 3 ↦ idx k = 0) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using h3)
    apply hnd
    rw [isDiagIndex_def]
    intro a b
    have hmem : ∀ k : Fin 3, idx k = 0 := fun k ↦ by
      have : k ∈ Finset.univ.filter (fun t : Fin 3 ↦ idx t = 0) := by
        rw [hall]; exact Finset.mem_univ k
      exact (Finset.mem_filter.mp this).2
    rw [hmem a, hmem b]
  have hne0 : (Finset.univ.filter (fun k : Fin 3 ↦ idx k = 0)).card ≠ 0 := by
    intro h0
    have hemp : Finset.univ.filter (fun k : Fin 3 ↦ idx k = 0) = ∅ :=
      Finset.card_eq_zero.mp h0
    apply hnd
    rw [isDiagIndex_def]
    intro a b
    have hnot0 : ∀ k : Fin 3, idx k ≠ 0 := fun k hk ↦ by
      have : k ∈ (∅ : Finset (Fin 3)) := hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      simp at this
    rcases fin2_eq_zero_or_one (idx a) with ha | ha <;>
      rcases fin2_eq_zero_or_one (idx b) with hb | hb
    · exact absurd ha (hnot0 a)
    · exact absurd ha (hnot0 a)
    · exact absurd hb (hnot0 b)
    · rw [ha, hb]
  simp only [symmNotStronglySymmTensor]
  split
  · contradiction
  · contradiction
  · norm_num
  · norm_num

private theorem fin3_fin2_offDiag_unique {i : Fin 2} {idx : Fin 3 → Fin 2}
    (h0 : idx 0 = i) (h1 : idx 1 = i) (hnd : ¬ IsDiagIndex idx) :
    idx = ![i, i, 1 - i] := by
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · have hk2 : idx 2 ≠ i := by
      intro heq
      apply hnd
      rw [isDiagIndex_def]
      intro a b
      fin_cases a <;> fin_cases b <;> simp [h0, h1, heq]
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one (idx 2) with h2 | h2 <;> simp_all

private theorem symmNotStronglySymmTensor_tgmWeight_lt_diag (i : Fin 2) :
    tgmWeight (by omega) symmNotStronglySymmTensor i i <
      ‖symmNotStronglySymmTensor (fun _ ↦ i)‖ := by
  rw [tgmWeight_eq_slice_one_of_isSymmetric (by omega) symmNotStronglySymmTensor_isSymmetric,
    symmNotStronglySymmTensor_diag]
  have hsum_le :
      (∑ idx : Fin 3 → Fin 2,
        if idx ⟨0, by omega⟩ = i ∧ idx ⟨1, by omega⟩ = i ∧ ¬ IsDiagIndex idx then
          ‖symmNotStronglySymmTensor idx‖
        else 0) ≤ 2 := by
    rw [Finset.sum_eq_single (![i, i, 1 - i] : Fin 3 → Fin 2)]
    · split_ifs with h
      · exact symmNotStronglySymmTensor_norm_le_two_of_not_diag h.2.2
      · norm_num
    · intro idx _ hne
      split_ifs with h
      · exact absurd (fin3_fin2_offDiag_unique h.1 h.2.1 h.2.2) hne
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  norm_num at *
  linarith

/-- Irreparable disproof of the converse of the strong-symmetry / symmetric-TGM theorem:
a symmetric nonnegative tensor satisfying `s_{ii}(𝒜) < ‖a_{i⋯i}‖` can have a symmetric
tensor-generated matrix without being strongly symmetric. -/
theorem not_isStronglySymmetric_of_isSymm_tensorGeneratedMatrix :
    ∃ A : Hypermatrix 3 (Fin 2) ℝ,
      A.IsSymmetric ∧
      A.IsNonneg ∧
      (∀ i : Fin 2, tgmWeight (by omega) A i i < ‖A (fun _ ↦ i)‖) ∧
      (tensorGeneratedMatrix (by omega) A).IsSymm ∧
      ¬ IsStronglySymmetric A := by
  refine ⟨symmNotStronglySymmTensor, symmNotStronglySymmTensor_isSymmetric,
    symmNotStronglySymmTensor_isNonneg, symmNotStronglySymmTensor_tgmWeight_lt_diag,
    isSymm_tensorGeneratedMatrix_of_isSymmetric (by omega) symmNotStronglySymmTensor_isSymmetric,
    ?_⟩
  rw [isStronglySymmetric_def]
  intro hss
  have hsupp : indexSupport (![0, 0, 1] : Fin 3 → Fin 2) =
      indexSupport (![1, 1, 0] : Fin 3 → Fin 2) := by
    ext v
    simp only [mem_indexSupport_iff]
    fin_cases v
    · exact ⟨fun _ ↦ ⟨2, rfl⟩, fun _ ↦ ⟨0, rfl⟩⟩
    · exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ ⟨2, rfl⟩⟩
  have heq := hss ![0, 0, 1] ![1, 1, 0] hsupp
  have h1 : symmNotStronglySymmTensor ![0, 0, 1] = 1 := by
    simp only [symmNotStronglySymmTensor]
    have hc : (Finset.univ.filter (fun k : Fin 3 ↦ (![0, 0, 1] : Fin 3 → Fin 2) k = 0)).card = 2 :=
      by decide
    simp [hc]
  have h2 : symmNotStronglySymmTensor ![1, 1, 0] = 2 := by
    simp only [symmNotStronglySymmTensor]
    have hc : (Finset.univ.filter (fun k : Fin 3 ↦ (![1, 1, 0] : Fin 3 → Fin 2) k = 0)).card = 1 :=
      by decide
    simp [hc]
  linarith

/-- Non-vacuity witness showing that the standing hypotheses of the strong-symmetry theorem are
jointly satisfiable on a non-diagonal strongly symmetric tensor. -/
theorem exists_isStronglySymmetric_and_isSymm_tgm :
    ∃ A : Hypermatrix 3 (Fin 2) ℝ,
      IsStronglySymmetric A ∧
      A.IsNonneg ∧
      (∀ i : Fin 2, tgmWeight (by omega) A i i < ‖A (fun _ ↦ i)‖) ∧
      (tensorGeneratedMatrix (by omega) A).IsSymm := by
  let A : Hypermatrix 3 (Fin 2) ℝ := fun idx ↦ if IsDiagIndex idx then 10 else 1
  have hss : IsStronglySymmetric A := by
    rw [isStronglySymmetric_def]
    intro idx₁ idx₂ hsupp
    have hiff : IsDiagIndex idx₁ ↔ IsDiagIndex idx₂ := by
      have hchar : ∀ idx : Fin 3 → Fin 2,
          IsDiagIndex idx ↔ ∀ u ∈ indexSupport idx, ∀ v ∈ indexSupport idx, u = v := fun idx ↦ by
        rw [isDiagIndex_def]
        constructor
        · intro hd u hu v hv
          obtain ⟨a, rfl⟩ := mem_indexSupport_iff.mp hu
          obtain ⟨b, rfl⟩ := mem_indexSupport_iff.mp hv
          exact hd a b
        · intro h a b
          exact h _ (mem_indexSupport_iff.mpr ⟨a, rfl⟩) _ (mem_indexSupport_iff.mpr ⟨b, rfl⟩)
      rw [hchar, hchar, hsupp]
    simp [A, hiff]
  refine ⟨A, hss, fun idx ↦ by simp only [A]; split_ifs <;> norm_num, fun i ↦ ?_,
    isSymm_tensorGeneratedMatrix_of_isStronglySymmetric (by omega) hss⟩
  rw [tgmWeight_eq_slice_one_of_isSymmetric (by omega) hss.isSymmetric]
  have hdiag : A (fun _ ↦ i) = 10 := by simp [A]
  rw [hdiag]
  have hsum_le :
      (∑ idx : Fin 3 → Fin 2,
        if idx ⟨0, by omega⟩ = i ∧ idx ⟨1, by omega⟩ = i ∧ ¬ IsDiagIndex idx then
          ‖A idx‖
        else 0) ≤ 1 := by
    rw [Finset.sum_eq_single (![i, i, 1 - i] : Fin 3 → Fin 2)]
    · split_ifs with h
      · simp [A, h.2.2]
      · norm_num
    · intro idx _ hne
      split_ifs with h
      · exact absurd (fin3_fin2_offDiag_unique h.1 h.2.1 h.2.2) hne
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  norm_num at *
  linarith

end SymmetryBridge

section GershgorinInclusion

variable {m : ℕ} {V K : Type*}

/-- The `i`-th Qi–Gershgorin eigenvalue disk of a tensor `𝒜`. -/
def gershgorinDiskTensor [Fintype V] [DecidableEq V] [SeminormedAddCommGroup K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) (i : V) : Set K :=
  {z : K | ‖z - A (fun _ ↦ i)‖ ≤ offDiagSliceSum (by omega) A i}

theorem gershgorinDiskTensor_def [Fintype V] [DecidableEq V] [SeminormedAddCommGroup K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) (i : V) :
    gershgorinDiskTensor hm A i =
      {z : K | ‖z - A (fun _ ↦ i)‖ ≤ offDiagSliceSum (by omega) A i} := by rfl

@[simp]
theorem mem_gershgorinDiskTensor_iff [Fintype V] [DecidableEq V] [SeminormedAddCommGroup K]
    (hm : 2 ≤ m) {A : Hypermatrix m V K} {i : V} {z : K} :
    z ∈ gershgorinDiskTensor hm A i ↔ ‖z - A (fun _ ↦ i)‖ ≤ offDiagSliceSum (by omega) A i := by
  rfl

/-- The Qi–Gershgorin eigenvalue inclusion set `Γ(𝒜) = ⋃_i Γ_i(𝒜)`. -/
def gershgorinSetTensor [Fintype V] [DecidableEq V] [SeminormedAddCommGroup K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) : Set K :=
  ⋃ i : V, gershgorinDiskTensor hm A i

theorem gershgorinSetTensor_def [Fintype V] [DecidableEq V] [SeminormedAddCommGroup K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) :
    gershgorinSetTensor hm A = ⋃ i : V, gershgorinDiskTensor hm A i := by rfl

@[simp]
theorem mem_gershgorinSetTensor_iff [Fintype V] [DecidableEq V] [SeminormedAddCommGroup K]
    (hm : 2 ≤ m) {A : Hypermatrix m V K} {z : K} :
    z ∈ gershgorinSetTensor hm A ↔ ∃ i : V, z ∈ gershgorinDiskTensor hm A i := by
  simp [gershgorinSetTensor_def]

/-- The `i`-th modified Gershgorin disk of a tensor `𝒜` expressed via its tensor-generated
matrix. -/
def modifiedGershgorinDiskTensor [Fintype V] [DecidableEq V] [SeminormedAddCommGroup K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) (i : V) : Set K :=
  {z : K |
    ‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i ≤ (tensorGeneratedMatrix hm A).offDiagRowSum i}

theorem modifiedGershgorinDiskTensor_def [Fintype V] [DecidableEq V] [SeminormedAddCommGroup K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) (i : V) :
    modifiedGershgorinDiskTensor hm A i =
      {z : K |
        ‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i ≤
          (tensorGeneratedMatrix hm A).offDiagRowSum i} := by rfl

@[simp]
theorem mem_modifiedGershgorinDiskTensor_iff [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup K] (hm : 2 ≤ m) {A : Hypermatrix m V K} {i : V} {z : K} :
    z ∈ modifiedGershgorinDiskTensor hm A i ↔
      ‖z - A (fun _ ↦ i)‖ - tgmWeight hm A i i ≤
        (tensorGeneratedMatrix hm A).offDiagRowSum i := by rfl

/-- The modified Gershgorin eigenvalue inclusion set `Ω(𝒜) = ⋃_i Ω_i(𝒜)`. -/
def modifiedGershgorinSetTensor [Fintype V] [DecidableEq V] [SeminormedAddCommGroup K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) : Set K :=
  ⋃ i : V, modifiedGershgorinDiskTensor hm A i

theorem modifiedGershgorinSetTensor_def [Fintype V] [DecidableEq V] [SeminormedAddCommGroup K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) :
    modifiedGershgorinSetTensor hm A = ⋃ i : V, modifiedGershgorinDiskTensor hm A i := by rfl

@[simp]
theorem mem_modifiedGershgorinSetTensor_iff [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup K] (hm : 2 ≤ m) {A : Hypermatrix m V K} {z : K} :
    z ∈ modifiedGershgorinSetTensor hm A ↔ ∃ i : V, z ∈ modifiedGershgorinDiskTensor hm A i := by
  simp [modifiedGershgorinSetTensor_def]

/-- Qi's tensor Gershgorin theorem: every eigenvalue of `𝒜` lies in `gershgorinSetTensor hm A`. -/
theorem eigenvalueSet_subset_gershgorinSetTensor [Fintype V] [DecidableEq V] [NormedField K]
    (hm : 2 ≤ m) (A : Hypermatrix m V K) :
    eigenvalueSet A ⊆ gershgorinSetTensor hm A := by
  intro lam hlam
  rw [mem_eigenvalueSet_iff] at hlam
  by_contra hnot
  rw [mem_gershgorinSetTensor_iff] at hnot
  push Not at hnot
  let B : Hypermatrix m V K := lam • Hypermatrix.unitTensor m V - A
  have hB_sdd : IsStrictlyDiagDominantTensor (by omega) B := by
    rw [isStrictlyDiagDominantTensor_iff]
    intro i
    have hi := hnot i
    rw [mem_gershgorinDiskTensor_iff] at hi
    push Not at hi
    have hBdiag : B (fun _ ↦ i) = lam - A (fun _ ↦ i) := by
      simp only [B, Pi.sub_apply, Pi.smul_apply]
      rw [Hypermatrix.unitTensor_apply_of_pos (show 0 < m by omega)]
      simp
    rw [hBdiag, offDiagSliceSum_shift_diag hm A lam i]
    exact hi
  have hnot0 : ¬ B.IsEigenvalue 0 :=
    zero_not_isEigenvalue_of_isHTensor (by omega) (hB_sdd.isHTensor (by omega))
  apply hnot0
  obtain ⟨x, hx0, hAx⟩ := hlam
  refine ⟨x, hx0, ?_⟩
  rw [Hypermatrix.contract_sub, Hypermatrix.contract_smul_left, hAx]
  funext i
  simp [Hypermatrix.contract_unitTensor_apply (show 1 ≤ m by omega), Hypermatrix.powVec_apply]

/-- Each modified Gershgorin disk coincides with the corresponding Qi–Gershgorin disk. -/
theorem modifiedGershgorinDiskTensor_eq_gershgorinDiskTensor [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup K] (hm : 2 ≤ m) (A : Hypermatrix m V K) (i : V) :
    modifiedGershgorinDiskTensor hm A i = gershgorinDiskTensor hm A i := by
  ext z
  simp only [mem_modifiedGershgorinDiskTensor_iff, mem_gershgorinDiskTensor_iff,
    offDiagRowSum_tensorGeneratedMatrix, offDiagSliceSum_eq_tgmWeight_add_sum hm A i]
  constructor <;> intro h <;> linarith

/-- The modified Gershgorin eigenvalue inclusion set equals Qi's Gershgorin set. -/
theorem modifiedGershgorinSetTensor_eq_gershgorinSetTensor [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup K] (hm : 2 ≤ m) (A : Hypermatrix m V K) :
    modifiedGershgorinSetTensor hm A = gershgorinSetTensor hm A := by
  simp only [modifiedGershgorinSetTensor_def, gershgorinSetTensor_def]
  congr 1
  funext i
  exact modifiedGershgorinDiskTensor_eq_gershgorinDiskTensor hm A i

/-- Modified Gershgorin eigenvalue inclusion theorem: every eigenvalue of `𝒜` lies in
`modifiedGershgorinSetTensor hm A`. -/
theorem eigenvalueSet_subset_modifiedGershgorinSetTensor [Fintype V] [DecidableEq V]
    [NormedField K] (hm : 2 ≤ m) (A : Hypermatrix m V K) :
    eigenvalueSet A ⊆ modifiedGershgorinSetTensor hm A := by
  rw [modifiedGershgorinSetTensor_eq_gershgorinSetTensor]
  exact eigenvalueSet_subset_gershgorinSetTensor hm A

end GershgorinInclusion

end Papers.arxiv_2410_18592
