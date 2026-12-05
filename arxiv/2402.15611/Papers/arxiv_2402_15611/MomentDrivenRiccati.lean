module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Sara Bicego, Michael Herty,
   Yuyang Huang, Dante Kalise, Chiara Segala, "Data/moment-driven approaches for fast predictive
   control of collective dynamics", arXiv:2402.15611, https://arxiv.org/abs/2402.15611. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

/-!
# Linearized Cucker-Smale Matrix and Riccati Dimensional Reduction (Proposition 1)

Formalization of Section 4.1 (`\label{subsec:ffa}`) of Giacomo Albi, Sara Bicego, Michael Herty,
Yuyang Huang, Dante Kalise, and Chiara Segala,
"Data/moment-driven approaches for fast predictive control of collective dynamics"
(`arXiv:2402.15611`, `main_preprint.tex`).

## Main declarations

- `linearizedCSMatrix`, `isSymm_linearizedCSMatrix`, `linearizedCSMatrix_mulVec_one`,
  `linearizedCSMatrix_mulVec_apply`, `linearizedCSMatrix_sq`: linearized equilibrium-shifted
  Cucker-Smale velocity coupling matrix `P ∈ ℝ^{N × N}` (`\label{AB}`, Eq. (32)).
- `block_riccati_reduction_to_K22`: reduction of the `2N × 2N` block differential Riccati
  equation to the `N × N` velocity block `K₂₂` (`\label{eq:Riccati}`, Eq. (33)) when
  `K₁₁ = K₁₂ = K₂₁ = 0`.
- `riccatiAnsatzMF`, `riccati_ansatz_iff_kd_ko`, `riccati_feedback_eq_kd_ko`:
  Proposition 1 (`\label{prop:kdko}`, Eqs. (35a)-(35b)) reducing the `N × N` matrix differential
  Riccati equation (`\label{eq:Riccati}`, Eq. (33)) to two coupled scalar Riccati ODEs for
  `(k_d, k_o)` and open-loop Riccati feedback law (`\label{eq:ctrl_ricc}`, Eq. (36)).

## Source correspondence

Corresponds to `main_preprint.tex`, Section `\label{subsec:ffa}`:
- Eqs. (29)-(32) (`\label{AB}`): `linearizedCSMatrix`, `isSymm_linearizedCSMatrix`,
  `linearizedCSMatrix_mulVec_one`, `linearizedCSMatrix_mulVec_apply`, `linearizedCSMatrix_sq`.
- Eq. (33) (`\label{eq:Riccati}`): `block_riccati_reduction_to_K22`.
- Proposition 1, Eqs. (34)-(36) (`\label{prop:kdko}`, `\label{eq:kd_ko}`, `\label{eq:ctrl_ricc}`):
  `riccatiAnsatzMF`, `riccati_ansatz_iff_kd_ko`, `riccati_feedback_eq_kd_ko`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2402_15611

private lemma two_le_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) : 2 ≤ N := by
  have hcard : 2 ≤ Fintype.card (Fin N) :=
    Finset.one_lt_card.mpr ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hij⟩
  simpa using hcard

private lemma card_erase_erase_cast {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (((Finset.univ.erase i).erase j).card : ℝ) = (N : ℝ) - 2 := by
  have h2le : 2 ≤ N := two_le_of_ne hij
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  ring

/-- Linearized equilibrium-shifted Cucker-Smale matrix `P ∈ ℝ^{N × N}` (`\label{AB}`, Eq. (32)):
`P_{ij} = pBar * (1 - N) / N` for `i = j` and `pBar / N` for `i ≠ j`. -/
noncomputable def linearizedCSMatrix (N : ℕ) (pBar : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ if i = j then pBar * (1 - (N : ℝ)) / (N : ℝ) else pBar / (N : ℝ)

/-- Diagonal entry of `linearizedCSMatrix N pBar`. -/
@[simp] lemma linearizedCSMatrix_apply_diag (N : ℕ) (pBar : ℝ) (i : Fin N) :
    linearizedCSMatrix N pBar i i = pBar * (1 - (N : ℝ)) / (N : ℝ) := by
  simp [linearizedCSMatrix]

/-- Off-diagonal entry of `linearizedCSMatrix N pBar`. -/
@[simp] lemma linearizedCSMatrix_apply_ne (N : ℕ) (pBar : ℝ) {i j : Fin N} (hij : i ≠ j) :
    linearizedCSMatrix N pBar i j = pBar / (N : ℝ) := by
  simp [linearizedCSMatrix, hij]

/-- Symmetry of `linearizedCSMatrix N pBar`. -/
theorem isSymm_linearizedCSMatrix (N : ℕ) (pBar : ℝ) :
    (linearizedCSMatrix N pBar).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]

/-- Row sum of `linearizedCSMatrix N pBar` vanishes (`P *ᵥ 1 = 0`) for `N ≠ 0`. -/
theorem linearizedCSMatrix_mulVec_one {N : ℕ} (hN : N ≠ 0) (pBar : ℝ) :
    linearizedCSMatrix N pBar *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    linearizedCSMatrix_apply_diag]
  have herase : ∑ j ∈ Finset.univ.erase i, linearizedCSMatrix N pBar i j =
      ((N : ℝ) - 1) * (pBar / (N : ℝ)) := by
    have hcongr : ∑ j ∈ Finset.univ.erase i, linearizedCSMatrix N pBar i j =
        ∑ _j ∈ Finset.univ.erase i, (pBar / (N : ℝ)) :=
      Finset.sum_congr rfl fun j hj ↦
        linearizedCSMatrix_apply_ne N pBar (Finset.ne_of_mem_erase hj).symm
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN), Nat.cast_one]
  rw [herase]
  field_simp [hNne]
  ring

/-- Equivalence between agentwise linearized velocity drift `(1/N) ∑_j pBar (w_j - w_i)`
and matrix multiplication `(P *ᵥ w)_i`. -/
theorem linearizedCSMatrix_mulVec_apply {N : ℕ} (hN : N ≠ 0) (pBar : ℝ)
    (w : Fin N → ℝ) (i : Fin N) :
    (linearizedCSMatrix N pBar *ᵥ w) i =
      (1 / (N : ℝ)) * ∑ j : Fin N, pBar * (w j - w i) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    linearizedCSMatrix_apply_diag]
  have hrhs : (1 / (N : ℝ)) * ∑ j : Fin N, pBar * (w j - w i) =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, pBar * (w j - w i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp
  rw [hrhs]
  have herase_lhs : ∑ j ∈ Finset.univ.erase i, linearizedCSMatrix N pBar i j * w j =
      ∑ j ∈ Finset.univ.erase i, (pBar / (N : ℝ)) * w j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [linearizedCSMatrix_apply_ne N pBar (Finset.ne_of_mem_erase hj).symm]
  rw [herase_lhs]
  have herase_rhs : (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, pBar * (w j - w i) =
      (∑ j ∈ Finset.univ.erase i, (pBar / (N : ℝ)) * w j) -
        ((N : ℝ) - 1) * (pBar / (N : ℝ)) * w i := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN), Nat.cast_one,
      Finset.mul_sum, mul_sub]
    refine sub_eq_sub_iff_add_eq_add.mpr ?_
    have hsum_congr : ∑ x ∈ Finset.univ.erase i, 1 / (N : ℝ) * (pBar * w x) =
        ∑ x ∈ Finset.univ.erase i, pBar / (N : ℝ) * w x :=
      Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum_congr]
    ring
  rw [herase_rhs]
  field_simp [hNne]
  ring

/-- Idempotence relation `P * P = -pBar • P` for `linearizedCSMatrix N pBar` (`N ≠ 0`). -/
theorem linearizedCSMatrix_sq {N : ℕ} (hN : N ≠ 0) (pBar : ℝ) :
    linearizedCSMatrix N pBar * linearizedCSMatrix N pBar =
      -pBar • linearizedCSMatrix N pBar := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [linearizedCSMatrix_apply_diag,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      linearizedCSMatrix_apply_diag]
    have herase : ∑ k ∈ Finset.univ.erase i,
        linearizedCSMatrix N pBar i k * linearizedCSMatrix N pBar k i =
        ((N : ℝ) - 1) * (pBar / (N : ℝ)) ^ 2 := by
      have hcongr : ∑ k ∈ Finset.univ.erase i,
          linearizedCSMatrix N pBar i k * linearizedCSMatrix N pBar k i =
          ∑ _k ∈ Finset.univ.erase i, (pBar / (N : ℝ)) ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
          rw [linearizedCSMatrix_apply_ne N pBar hik,
            linearizedCSMatrix_apply_ne N pBar (Ne.symm hik)]
          ring
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN), Nat.cast_one]
    rw [herase]
    field_simp [hNne]
    ring
  · rw [linearizedCSMatrix_apply_ne N pBar hij]
    have hsplit : ∑ k : Fin N, linearizedCSMatrix N pBar i k * linearizedCSMatrix N pBar k j =
        linearizedCSMatrix N pBar i i * linearizedCSMatrix N pBar i j +
        linearizedCSMatrix N pBar i j * linearizedCSMatrix N pBar j j +
        ∑ k ∈ (Finset.univ.erase i).erase j,
          linearizedCSMatrix N pBar i k * linearizedCSMatrix N pBar k j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      ring
    rw [hsplit, linearizedCSMatrix_apply_diag, linearizedCSMatrix_apply_diag,
      linearizedCSMatrix_apply_ne N pBar hij]
    have herase : ∑ k ∈ (Finset.univ.erase i).erase j,
        linearizedCSMatrix N pBar i k * linearizedCSMatrix N pBar k j =
        ((N : ℝ) - 2) * (pBar / (N : ℝ)) ^ 2 := by
      have hcongr : ∑ k ∈ (Finset.univ.erase i).erase j,
          linearizedCSMatrix N pBar i k * linearizedCSMatrix N pBar k j =
          ∑ _k ∈ (Finset.univ.erase i).erase j, (pBar / (N : ℝ)) ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hkj : k ≠ j := Finset.ne_of_mem_erase hk
          have hik : i ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
          rw [linearizedCSMatrix_apply_ne N pBar hik,
            linearizedCSMatrix_apply_ne N pBar hkj, sq]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_erase_erase_cast hij]
    rw [herase]
    field_simp [hNne]
    ring

/-- Reduction of the `2N × 2N` block Riccati matrix equation with `K₁₁ = K₁₂ = K₂₁ = 0`
to the `N × N` velocity Riccati equation `\label{eq:Riccati}` (Eq. (33)) for symmetric `P`. -/
theorem block_riccati_reduction_to_K22 {N : ℕ} (c : ℝ)
    {P : Matrix (Fin N) (Fin N) ℝ} (hPsymm : P.IsSymm)
    (K22 K22' : Matrix (Fin N) (Fin N) ℝ) :
    let A := Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) 1 0 P
    let K := Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) 0 0 K22
    let K' := Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) 0 0 K22'
    let B := Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) 0 0 (1 : Matrix (Fin N) (Fin N) ℝ)
    let Q := Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) 0 0 (1 : Matrix (Fin N) (Fin N) ℝ)
    (-K' = K * A + Aᵀ * K - c • (K * B * K) + Q) ↔
      (-K22' = K22 * P + P * K22 - c • (K22 * K22) + 1) := by
  intro A K K' B Q
  constructor
  · intro hblk
    ext i j
    have hij := congrFun (congrFun hblk (Sum.inr i)) (Sum.inr j)
    dsimp only [K', K, A, B, Q] at hij
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, mul_zero,
      Finset.sum_const_zero, zero_add, smul_eq_mul, Matrix.one_apply] at hij
    have hP_symm : ∀ a : Fin N, P a i = P i a := fun a ↦ (hPsymm.apply a i).symm
    simp_rw [hP_symm] at hij
    simpa [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, Matrix.one_apply] using hij
  · intro h22
    ext i j
    have hP_symm : ∀ a b : Fin N, P a b = P b a := fun a b ↦ (hPsymm.apply a b).symm
    rcases i with i | i <;> rcases j with j | j
    · dsimp only [K', K, A, B, Q]
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · dsimp only [K', K, A, B, Q]
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · dsimp only [K', K, A, B, Q]
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · have hij := congrFun (congrFun h22 i) j
      dsimp only [K', K, A, B, Q]
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.transpose_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, zero_mul, mul_zero,
        Finset.sum_const_zero, zero_add, smul_eq_mul, Matrix.one_apply]
      simp_rw [hP_symm _ i]
      simpa [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.mul_apply, smul_eq_mul, Matrix.one_apply] using hij

/-- Mean-field scaled diagonal/off-diagonal Riccati ansatz matrix
`(K₂₂)_{ij} = δ_{ij} (k_d / N) + (1 - δ_{ij}) (k_o / N^2)`. -/
noncomputable def riccatiAnsatzMF (N : ℕ) (kd ko : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ if i = j then kd / (N : ℝ) else ko / (N : ℝ) ^ 2

/-- Literal ansatz matrix `(K₂₂)_{ij} = δ_{ij} N k_d + (1 - δ_{ij}) N^2 k_o`
from Eq. (34) of `main_preprint.tex` (used for the `README.md#formalization-notes`
counterexample). -/
noncomputable def riccatiAnsatzLit (N : ℕ) (kd ko : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ if i = j then (N : ℝ) * kd else (N : ℝ) ^ 2 * ko

@[simp] lemma riccatiAnsatzMF_apply_diag (N : ℕ) (kd ko : ℝ) (i : Fin N) :
    riccatiAnsatzMF N kd ko i i = kd / (N : ℝ) := by
  simp [riccatiAnsatzMF]

@[simp] lemma riccatiAnsatzMF_apply_ne (N : ℕ) (kd ko : ℝ) {i j : Fin N} (hij : i ≠ j) :
    riccatiAnsatzMF N kd ko i j = ko / (N : ℝ) ^ 2 := by
  simp [riccatiAnsatzMF, hij]

/-- Symmetry of `riccatiAnsatzMF N kd ko`. -/
theorem isSymm_riccatiAnsatzMF (N : ℕ) (kd ko : ℝ) :
    (riccatiAnsatzMF N kd ko).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]

/-- Diagonal entry of `riccatiAnsatzMF N kd ko * linearizedCSMatrix N pBar`. -/
theorem riccatiAnsatzMF_mul_linearizedCSMatrix_diag {N : ℕ} (hN : N ≠ 0)
    (pBar kd ko : ℝ) (i : Fin N) :
    (riccatiAnsatzMF N kd ko * linearizedCSMatrix N pBar) i i =
      -(pBar / (N : ℝ)) * (((N : ℝ) - 1) / (N : ℝ)) * (kd - ko / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [Matrix.mul_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    riccatiAnsatzMF_apply_diag, linearizedCSMatrix_apply_diag]
  have herase : ∑ k ∈ Finset.univ.erase i,
      riccatiAnsatzMF N kd ko i k * linearizedCSMatrix N pBar k i =
      ((N : ℝ) - 1) * ((ko / (N : ℝ) ^ 2) * (pBar / (N : ℝ))) := by
    have hcongr : ∑ k ∈ Finset.univ.erase i,
        riccatiAnsatzMF N kd ko i k * linearizedCSMatrix N pBar k i =
        ∑ _k ∈ Finset.univ.erase i, (ko / (N : ℝ) ^ 2) * (pBar / (N : ℝ)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
        rw [riccatiAnsatzMF_apply_ne N kd ko hik,
          linearizedCSMatrix_apply_ne N pBar (Ne.symm hik)]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN), Nat.cast_one]
  rw [herase]
  field_simp [hNne]
  ring

/-- Off-diagonal entry of `riccatiAnsatzMF N kd ko * linearizedCSMatrix N pBar` (`i ≠ j`). -/
theorem riccatiAnsatzMF_mul_linearizedCSMatrix_offDiag {N : ℕ} (pBar kd ko : ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    (riccatiAnsatzMF N kd ko * linearizedCSMatrix N pBar) i j =
      (pBar / (N : ℝ) ^ 2) * (kd - ko / (N : ℝ)) := by
  have hN : N ≠ 0 := Fin.pos i |>.ne'
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [Matrix.mul_apply]
  have hsplit : ∑ k : Fin N, riccatiAnsatzMF N kd ko i k * linearizedCSMatrix N pBar k j =
      riccatiAnsatzMF N kd ko i i * linearizedCSMatrix N pBar i j +
      riccatiAnsatzMF N kd ko i j * linearizedCSMatrix N pBar j j +
      ∑ k ∈ (Finset.univ.erase i).erase j,
        riccatiAnsatzMF N kd ko i k * linearizedCSMatrix N pBar k j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    ring
  rw [hsplit, riccatiAnsatzMF_apply_diag, linearizedCSMatrix_apply_ne N pBar hij,
    riccatiAnsatzMF_apply_ne N kd ko hij, linearizedCSMatrix_apply_diag]
  have herase : ∑ k ∈ (Finset.univ.erase i).erase j,
      riccatiAnsatzMF N kd ko i k * linearizedCSMatrix N pBar k j =
      ((N : ℝ) - 2) * ((ko / (N : ℝ) ^ 2) * (pBar / (N : ℝ))) := by
    have hcongr : ∑ k ∈ (Finset.univ.erase i).erase j,
        riccatiAnsatzMF N kd ko i k * linearizedCSMatrix N pBar k j =
        ∑ _k ∈ (Finset.univ.erase i).erase j, (ko / (N : ℝ) ^ 2) * (pBar / (N : ℝ)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        have hik : i ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
        rw [riccatiAnsatzMF_apply_ne N kd ko hik,
          linearizedCSMatrix_apply_ne N pBar hkj]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_erase_erase_cast hij]
  rw [herase]
  field_simp [hNne]
  ring

/-- Diagonal entry of `(riccatiAnsatzMF N kd ko)^2`. -/
theorem riccatiAnsatzMF_sq_diag {N : ℕ} (hN : N ≠ 0) (kd ko : ℝ) (i : Fin N) :
    (riccatiAnsatzMF N kd ko * riccatiAnsatzMF N kd ko) i i =
      (1 / (N : ℝ) ^ 2) * (kd ^ 2 + ((((N : ℝ) - 1) / (N : ℝ)) / (N : ℝ)) * ko ^ 2) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [Matrix.mul_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), riccatiAnsatzMF_apply_diag]
  have herase : ∑ k ∈ Finset.univ.erase i,
      riccatiAnsatzMF N kd ko i k * riccatiAnsatzMF N kd ko k i =
      ((N : ℝ) - 1) * (ko / (N : ℝ) ^ 2) ^ 2 := by
    have hcongr : ∑ k ∈ Finset.univ.erase i,
        riccatiAnsatzMF N kd ko i k * riccatiAnsatzMF N kd ko k i =
        ∑ _k ∈ Finset.univ.erase i, (ko / (N : ℝ) ^ 2) ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
        rw [riccatiAnsatzMF_apply_ne N kd ko hik,
          riccatiAnsatzMF_apply_ne N kd ko (Ne.symm hik)]
        ring
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN), Nat.cast_one]
  rw [herase]
  field_simp [hNne]

/-- Off-diagonal entry of `(riccatiAnsatzMF N kd ko)^2` (`i ≠ j`). -/
theorem riccatiAnsatzMF_sq_offDiag {N : ℕ} (kd ko : ℝ) {i j : Fin N} (hij : i ≠ j) :
    (riccatiAnsatzMF N kd ko * riccatiAnsatzMF N kd ko) i j =
      (1 / (N : ℝ) ^ 3) * (2 * kd * ko +
        (((N : ℝ) - 1) / (N : ℝ)) * ko ^ 2 - (1 / (N : ℝ)) * ko ^ 2) := by
  have hN : N ≠ 0 := Fin.pos i |>.ne'
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [Matrix.mul_apply]
  have hsplit : ∑ k : Fin N, riccatiAnsatzMF N kd ko i k * riccatiAnsatzMF N kd ko k j =
      riccatiAnsatzMF N kd ko i i * riccatiAnsatzMF N kd ko i j +
      riccatiAnsatzMF N kd ko i j * riccatiAnsatzMF N kd ko j j +
      ∑ k ∈ (Finset.univ.erase i).erase j,
        riccatiAnsatzMF N kd ko i k * riccatiAnsatzMF N kd ko k j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    ring
  rw [hsplit]
  simp only [riccatiAnsatzMF_apply_diag, riccatiAnsatzMF_apply_ne N kd ko hij]
  have herase : ∑ k ∈ (Finset.univ.erase i).erase j,
      riccatiAnsatzMF N kd ko i k * riccatiAnsatzMF N kd ko k j =
      ((N : ℝ) - 2) * (ko / (N : ℝ) ^ 2) ^ 2 := by
    have hcongr : ∑ k ∈ (Finset.univ.erase i).erase j,
        riccatiAnsatzMF N kd ko i k * riccatiAnsatzMF N kd ko k j =
        ∑ _k ∈ (Finset.univ.erase i).erase j, (ko / (N : ℝ) ^ 2) ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        have hik : i ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
        rw [riccatiAnsatzMF_apply_ne N kd ko hik,
          riccatiAnsatzMF_apply_ne N kd ko hkj]
        ring
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_erase_erase_cast hij]
  rw [herase]
  field_simp [hNne]
  ring

/-- **Proposition 1 (`\label{prop:kdko}`, Eqs. (35a)-(35b))**: For `2 ≤ N` and
`α(N) = (N - 1) / N`, the `N × N` differential Riccati equation
`-K₂₂' = K₂₂ * P + P * K₂₂ - (N / ν) • (K₂₂ * K₂₂) + (1 / N) • I_N`
for `K₂₂ = riccatiAnsatzMF N kd ko` is equivalent to the coupled 2-ODE system
for `(kd, ko)`. -/
theorem riccati_ansatz_iff_kd_ko {N : ℕ} (hN2 : 2 ≤ N) (pBar ν kd ko kd' ko' : ℝ) :
    let P := linearizedCSMatrix N pBar
    let K := riccatiAnsatzMF N kd ko
    let K' := riccatiAnsatzMF N kd' ko'
    let α := ((N : ℝ) - 1) / (N : ℝ)
    (-K' = K * P + P * K - ((N : ℝ) / ν) • (K * K) +
        (1 / (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ)) ↔
      (-kd' = -2 * pBar * α * (kd - ko / (N : ℝ)) -
          (1 / ν) * (kd ^ 2 + (α / (N : ℝ)) * ko ^ 2) + 1 ∧
       -ko' = 2 * pBar * (kd - ko / (N : ℝ)) -
          (1 / ν) * (2 * kd * ko + α * ko ^ 2 - (1 / (N : ℝ)) * ko ^ 2)) := by
  have hN : N ≠ 0 := by omega
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  intro P K K' α
  have hPK_comm : P * K = K * P := by
    dsimp only [P, K]
    rw [← (isSymm_linearizedCSMatrix N pBar).eq, ← (isSymm_riccatiAnsatzMF N kd ko).eq,
      ← Matrix.transpose_mul, (isSymm_linearizedCSMatrix N pBar).eq,
      (isSymm_riccatiAnsatzMF N kd ko).eq]
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [Matrix.transpose_apply]
      rw [riccatiAnsatzMF_mul_linearizedCSMatrix_offDiag pBar kd ko hij,
        riccatiAnsatzMF_mul_linearizedCSMatrix_offDiag pBar kd ko (Ne.symm hij)]
  have hdiag_iff : ∀ i : Fin N,
      (((-K') i i = (K * P + P * K - ((N : ℝ) / ν) • (K * K) +
          (1 / (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ)) i i) ↔
      (-kd' = -2 * pBar * α * (kd - ko / (N : ℝ)) -
          (1 / ν) * (kd ^ 2 + (α / (N : ℝ)) * ko ^ 2) + 1)) := by
    intro i
    rw [hPK_comm]
    dsimp only [K, K', P]
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_eq]
    rw [riccatiAnsatzMF_apply_diag, riccatiAnsatzMF_mul_linearizedCSMatrix_diag hN,
      riccatiAnsatzMF_sq_diag hN]
    constructor
    · intro h
      have hmul := congrArg (fun x ↦ (N : ℝ) * x) h
      dsimp only [α] at hmul ⊢
      field_simp [hNne] at hmul ⊢
      linarith
    · intro h
      dsimp only [α] at h ⊢
      field_simp [hNne] at h ⊢
      linarith
  have hoff_iff : ∀ (i j : Fin N), i ≠ j →
      (((-K') i j = (K * P + P * K - ((N : ℝ) / ν) • (K * K) +
          (1 / (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ)) i j) ↔
      (-ko' = 2 * pBar * (kd - ko / (N : ℝ)) -
          (1 / ν) * (2 * kd * ko + α * ko ^ 2 - (1 / (N : ℝ)) * ko ^ 2))) := by
    intro i j hij
    rw [hPK_comm]
    dsimp only [K, K', P]
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_ne hij]
    rw [riccatiAnsatzMF_apply_ne N kd' ko' hij,
      riccatiAnsatzMF_mul_linearizedCSMatrix_offDiag pBar kd ko hij,
      riccatiAnsatzMF_sq_offDiag kd ko hij]
    constructor
    · intro h
      have hmul := congrArg (fun x ↦ (N : ℝ) ^ 2 * x) h
      dsimp only [α] at hmul ⊢
      field_simp [hNne] at hmul ⊢
      linarith
    · intro h
      dsimp only [α] at h ⊢
      field_simp [hNne] at h ⊢
      linarith
  let i₀ : Fin N := ⟨0, by omega⟩
  let j₀ : Fin N := ⟨1, by omega⟩
  have hij₀ : i₀ ≠ j₀ := by simp [i₀, j₀]
  constructor
  · intro hmat
    refine ⟨(hdiag_iff i₀).mp ?_, (hoff_iff i₀ j₀ hij₀).mp ?_⟩
    · exact congrFun (congrFun hmat i₀) i₀
    · exact congrFun (congrFun hmat i₀) j₀
  · rintro ⟨hkd, hko⟩
    ext i j
    by_cases hij : i = j
    · subst hij; exact (hdiag_iff i).mpr hkd
    · exact (hoff_iff i j hij).mpr hko

/-- **Control law reduction (`\label{eq:ctrl_ricc}`, Eq. (36))**:
`u_i = -(N / ν) (K₂₂ w)_i = -(1 / ν) ((kd - ko / N) w_i + (ko / N) ∑_j w_j)`. -/
theorem riccati_feedback_eq_kd_ko {N : ℕ} (hN : N ≠ 0) (ν kd ko : ℝ)
    (w : Fin N → ℝ) (i : Fin N) :
    -((N : ℝ) / ν) * ((riccatiAnsatzMF N kd ko *ᵥ w) i) =
      -(1 / ν) * ((kd - ko / (N : ℝ)) * w i + (ko / (N : ℝ)) * ∑ j : Fin N, w j) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    riccatiAnsatzMF_apply_diag,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have herase : ∑ j ∈ Finset.univ.erase i, riccatiAnsatzMF N kd ko i j * w j =
      ∑ j ∈ Finset.univ.erase i, (ko / (N : ℝ) ^ 2) * w j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [riccatiAnsatzMF_apply_ne N kd ko (Finset.ne_of_mem_erase hj).symm]
  rw [herase, ← Finset.mul_sum]
  field_simp [hNne]
  ring

/-- Counterexample demonstrating that under the literal ansatz scaling
`K₂₂(i, j) = δ_{ij} N kd + (1 - δ_{ij}) N^2 ko` in Eq. (34) (with `N = 2`, `pBar = 1`,
`ν = 1`, `kd = 1`, `ko = 1`, `kd' = 0`), the diagonal Riccati equation does not match
Eq. (35a). -/
theorem errata_prop1_literal_ansatz_disproof :
    let P := linearizedCSMatrix 2 1
    let K := riccatiAnsatzLit 2 1 1
    let rhs35a := -2 * 1 * ((2 - 1) / (2 : ℝ)) * (1 - 1 / (2 : ℝ)) -
      (1 / (1 : ℝ)) * (1 ^ 2 + (((2 - 1) / (2 : ℝ)) / 2) * 1 ^ 2) + 1
    (K * P + P * K - ((2 : ℝ) / 1) • (K * K) +
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 ≠ rhs35a := by
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, linearizedCSMatrix, riccatiAnsatzLit]

end Papers.arxiv_2402_15611
