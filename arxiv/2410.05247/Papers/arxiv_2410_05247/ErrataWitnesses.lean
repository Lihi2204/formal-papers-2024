module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Dmitry Zheltkov,
   Alexander Osinsky, "Accelerated alternating minimization algorithm for low-rank
   approximations in the Chebyshev norm", arXiv:2410.05247 (v1),
   https://arxiv.org/abs/2410.05247. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05247.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Errata Counterexample for Unrepaired `lemma:existence_alternance1` and `theorem:2d_alternance`

This module constructs an explicit `6 × 6` integer matrix `errataA` of rank `4 > 2` and an initial
Chebyshev `6 × 2` matrix `errataV0` demonstrating why the hypothesis `IsAMCorrect A Ξ` is needed
in `lemma:existence_alternance1` (`appendix_theorems.tex:289-293`) and `theorem:2d_alternance`
(`alternance.tex:167-170`):

* `IsAMCorrect errataA errataV0` holds: every alternating-minimization iterate `V^{(t)}` and
  `U^{(t+1)}` is Chebyshev.
* The normalized iterates `‖amV errataA errataV0 t‖⁻¹ • amV errataA errataV0 t` converge to a
  Chebyshev limit matrix `errataXi`.
* Yet `phi errataA errataXi` is not Chebyshev and `IsAMCorrect errataA errataXi` fails—leaving
  `E(A, Ξ)` ill-defined under `definition:alternating_minimization` and `lemma:basic_prop_E`(iii)
  inapplicable in `lemma:existence_alternance1`—and
  `HasTwoWayAlternance errataA (phi errataA errataXi) errataXi` fails, directly disproving the
  unrepaired `2`-way alternance conclusion of `theorem:2d_alternance`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_05247

open scoped Matrix Matrix.Norms.Elementwise

/-! ### Explicit `6 × 6` counterexample matrix and block-Chebyshev ansatz -/

/-- Base symmetric `3 × 3` matrix `B` entering the Hadamard-coupled `6 × 6` counterexample. -/
private def errataB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, 0;
     2, 0, 1;
     0, 1, 2]

/-- Rank-one left factor `p = (1, 1, 1)` of the `3 × 3` perturbation block. -/
private def errataP : Fin 3 → ℝ := ![1, 1, 1]

/-- Rank-one right factor `q = (1, 2, 4)` of the `3 × 3` perturbation block. -/
private def errataQ : Fin 3 → ℝ := ![1, 2, 4]

/-- Remainder modulo `3` mapping `Fin 6` into `Fin 3`. -/
private def halfIdx (i : Fin 6) : Fin 3 :=
  ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

/-- Block sign `+1` on `{0, 1, 2}` and `-1` on `{3, 4, 5}`. -/
private def halfSign (i : Fin 6) : ℝ :=
  if i.val < 3 then 1 else -1

/-- The `6 × 6` integer block matrix `[[B + p qᵀ, B - p qᵀ], [B - p qᵀ, B + p qᵀ]]`. -/
def errataA : Matrix (Fin 6) (Fin 6) ℝ :=
  !![2, 4, 4, 0, 0, -4;
     3, 2, 5, 1, -2, -3;
     1, 3, 6, -1, -1, -2;
     0, 0, -4, 2, 4, 4;
     1, -2, -3, 3, 2, 5;
     -1, -1, -2, 1, 3, 6]

/-- Definitional unfolding of `errataA`. -/
theorem errataA_def :
    errataA =
      !![2, 4, 4, 0, 0, -4;
         3, 2, 5, 1, -2, -3;
         1, 3, 6, -1, -1, -2;
         0, 0, -4, 2, 4, 4;
         1, -2, -3, 3, 2, 5;
         -1, -1, -2, 1, 3, 6] := by
  rfl

/-- Block-symmetric `6 × 2` matrix with rows `(v (i % 3), ± w (i % 3))`. -/
def blockMat (v w : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then v ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
    else (if i.val < 3 then (1 : ℝ) else -1) * w ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

/-- Definitional unfolding of `blockMat`. -/
theorem blockMat_def (v w : Fin 3 → ℝ) :
    blockMat v w =
      Matrix.of fun i j ↦
        if j = 0 then v ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
        else (if i.val < 3 then (1 : ℝ) else -1) * w ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-- Entrywise evaluation of `blockMat`. -/
@[simp]
theorem blockMat_apply (v w : Fin 3 → ℝ) (i : Fin 6) (j : Fin 2) :
    blockMat v w i j =
      if j = 0 then v ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
      else (if i.val < 3 then (1 : ℝ) else -1) * w ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-- Nonlinear half-step map acting on the first-column profile `v : Fin 3 → ℝ`. -/
noncomputable def stepVec (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 / (x 1 + x 2), 2 / (x 0 + x 1), 2 / (x 0 + x 2)]

/-- Definitional unfolding of `stepVec`. -/
theorem stepVec_def (x : Fin 3 → ℝ) :
    stepVec x = ![2 / (x 1 + x 2), 2 / (x 0 + x 1), 2 / (x 0 + x 2)] := by
  rfl

/-- Profile sequence `v^{(t)} : Fin 3 → ℝ` for the alternating-minimization iterates. -/
noncomputable def iterV : ℕ → (Fin 3 → ℝ)
  | 0 => ![(11 : ℝ) / 10, 1, 9 / 10]
  | t + 1 => stepVec (stepVec (iterV t))

/-- Initial `6 × 2` Chebyshev matrix `V^{(0)} = blockMat (11/10, 1, 9/10) (1, 2, 4)`. -/
noncomputable def errataV0 : Matrix (Fin 6) (Fin 2) ℝ :=
  blockMat (iterV 0) ![1, 2, 4]

/-- Definitional unfolding of `errataV0`. -/
theorem errataV0_def :
    errataV0 = blockMat ![(11 : ℝ) / 10, 1, 9 / 10] ![1, 2, 4] := by
  rfl

private lemma errataB_symm (i j : Fin 3) : errataB i j = errataB j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma errataA_apply_eq (i j : Fin 6) :
    errataA i j =
      errataB (halfIdx i) (halfIdx j) +
        halfSign i * halfSign j * errataP (halfIdx i) * errataQ (halfIdx j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [errataA, errataB, errataP, errataQ, halfIdx, halfSign]

/-! ### Rank of `errataA` -/

/-- The leading `4 × 4` principal submatrix of `errataA` has determinant `-36 ≠ 0`, so
`2 < errataA.rank`. -/
theorem rank_errataA_gt_two : 2 < errataA.rank := by
  let f : Fin 4 → Fin 6 := Fin.castLE (by decide)
  let M4 : Matrix (Fin 4) (Fin 4) ℝ := errataA.submatrix f f
  have hdet : M4.det = -36 := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, M4, f, Matrix.submatrix_apply, Matrix.det_fin_three,
      Fin.succAbove, Fin.castSucc, Fin.castLE, Fin.succ, errataA]
    norm_num
  have hunit : IsUnit M4.det := isUnit_iff_ne_zero.mpr (by rw [hdet]; norm_num)
  have h4le : (4 : ℕ) ≤ M4.rank := by
    have h1 : (1 : Matrix (Fin 4) (Fin 4) ℝ).rank ≤ M4.rank := by
      rw [← Matrix.nonsing_inv_mul M4 hunit]
      exact Matrix.rank_mul_le_right M4⁻¹ M4
    simpa [Matrix.rank_one] using h1
  have hsub : M4.rank ≤ errataA.rank := Matrix.rank_submatrix_le errataA f f
  omega

/-! ### Chebyshev property and closed-form action of `phi` and `psi` on `blockMat` -/

private lemma det_submatrix_blockMat (v w : Fin 3 → ℝ) (s : Fin 2 ↪o Fin 6) :
    ((blockMat v w).submatrix s id).det =
      v (halfIdx (s 0)) * (halfSign (s 1) * w (halfIdx (s 1))) -
        (halfSign (s 0) * w (halfIdx (s 0))) * v (halfIdx (s 1)) := by
  rw [Matrix.det_fin_two]
  simp [blockMat_apply, halfIdx, halfSign]

private lemma errataQ_pos (k : Fin 3) : 0 < errataQ k := by
  match k with
  | 0 => norm_num [errataQ]
  | 1 => norm_num [errataQ]
  | 2 => norm_num [errataQ]

private lemma errataQ_strictMono {i j : Fin 3} (hij : i < j) : errataQ i < errataQ j := by
  match i, j with
  | 0, 1 => norm_num [errataQ]
  | 0, 2 => norm_num [errataQ]
  | 1, 2 => norm_num [errataQ]
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => exact absurd hij (by decide)

private lemma errataP_apply (k : Fin 3) : errataP k = 1 := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

private lemma isChebyshev_blockMat_q {v : Fin 3 → ℝ}
    (hpos : ∀ i : Fin 3, 0 < v i) (hanti : v 2 ≤ v 1 ∧ v 1 ≤ v 0) :
    (blockMat v errataQ).IsChebyshev := by
  rw [Matrix.isChebyshev_fin_iff]
  refine ⟨by decide, fun s ↦ ?_⟩
  rw [det_submatrix_blockMat]
  have hlt : (s 0).val < (s 1).val := s.strictMono (by decide : (0 : Fin 2) < 1)
  have hv_anti : ∀ i j : Fin 3, i < j → v j ≤ v i := by
    intro i j hij
    match i, j with
    | 0, 1 => linarith
    | 0, 2 => linarith
    | 1, 2 => linarith
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => exact absurd hij (by decide)
  set ia := halfIdx (s 0)
  set ib := halfIdx (s 1)
  have hpa := hpos ia
  have hpb := hpos ib
  have hqa := errataQ_pos ia
  have hqb := errataQ_pos ib
  by_cases ha : (s 0).val < 3 <;> by_cases hb : (s 1).val < 3
  · have hsa : halfSign (s 0) = 1 := by simp [halfSign, ha]
    have hsb : halfSign (s 1) = 1 := by simp [halfSign, hb]
    have hiab : ia < ib := by
      change (s 0).val % 3 < (s 1).val % 3
      omega
    have hvle := hv_anti ia ib hiab
    have hqlt := errataQ_strictMono hiab
    rw [hsa, hsb]
    nlinarith
  · have hsa : halfSign (s 0) = 1 := by simp [halfSign, ha]
    have hsb : halfSign (s 1) = -1 := by simp [halfSign, hb]
    rw [hsa, hsb]
    nlinarith
  · omega
  · have hsa : halfSign (s 0) = -1 := by simp [halfSign, ha]
    have hsb : halfSign (s 1) = -1 := by simp [halfSign, hb]
    have hiab : ia < ib := by
      change (s 0).val % 3 < (s 1).val % 3
      omega
    have hvle := hv_anti ia ib hiab
    have hqlt := errataQ_strictMono hiab
    rw [hsa, hsb]
    nlinarith

private lemma isChebyshev_blockMat_p {u : Fin 3 → ℝ}
    (hpos : ∀ i : Fin 3, 0 < u i) (hord : u 1 < u 2 ∧ u 2 < u 0) :
    (blockMat u errataP).IsChebyshev := by
  rw [Matrix.isChebyshev_fin_iff]
  refine ⟨by decide, fun s ↦ ?_⟩
  rw [det_submatrix_blockMat]
  have hlt : (s 0).val < (s 1).val := s.strictMono (by decide : (0 : Fin 2) < 1)
  have hu_ne : ∀ i j : Fin 3, i < j → u i ≠ u j := by
    intro i j hij
    match i, j with
    | 0, 1 => linarith
    | 0, 2 => linarith
    | 1, 2 => linarith
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => exact absurd hij (by decide)
  set ia := halfIdx (s 0)
  set ib := halfIdx (s 1)
  rw [errataP_apply ia, errataP_apply ib]
  have hpa := hpos ia
  have hpb := hpos ib
  by_cases ha : (s 0).val < 3 <;> by_cases hb : (s 1).val < 3
  · have hsa : halfSign (s 0) = 1 := by simp [halfSign, ha]
    have hsb : halfSign (s 1) = 1 := by simp [halfSign, hb]
    have hiab : ia < ib := by
      change (s 0).val % 3 < (s 1).val % 3
      omega
    have hne := hu_ne ia ib hiab
    rw [hsa, hsb]
    intro h0
    exact hne (by linarith)
  · have hsa : halfSign (s 0) = 1 := by simp [halfSign, ha]
    have hsb : halfSign (s 1) = -1 := by simp [halfSign, hb]
    rw [hsa, hsb]
    linarith
  · omega
  · have hsa : halfSign (s 0) = -1 := by simp [halfSign, ha]
    have hsb : halfSign (s 1) = -1 := by simp [halfSign, hb]
    have hiab : ia < ib := by
      change (s 0).val % 3 < (s 1).val % 3
      omega
    have hne := hu_ne ia ib hiab
    rw [hsa, hsb]
    intro h0
    exact hne (by linarith)

private lemma bestApprox_two_active {v w : Fin 3 → ℝ}
    (hv : ∀ k : Fin 3, (4 : ℝ) / 5 ≤ v k ∧ v k ≤ 5 / 4)
    {i' k₁ k₂ : Fin 3} (hB1 : errataB i' k₁ = 2) (hB2 : errataB i' k₂ = 0)
    (hBother : ∀ k : Fin 3, k ≠ k₁ → k ≠ k₂ → errataB i' k = 1) (t : ℝ) :
    Matrix.IsBestUniformApprox (blockMat v w)
      (fun j : Fin 6 ↦ errataB i' (halfIdx j) + halfSign j * t * w (halfIdx j))
      ![2 / (v k₁ + v k₂), t] := by
  rw [Matrix.isBestUniformApprox_iff]
  intro x
  set V := blockMat v w
  set a : Fin 6 → ℝ := fun j ↦ errataB i' (halfIdx j) + halfSign j * t * w (halfIdx j)
  set α₀ : ℝ := 2 / (v k₁ + v k₂)
  set μ : ℝ := 2 * v k₂ / (v k₁ + v k₂)
  have hv1 : (4 : ℝ) / 5 ≤ v k₁ ∧ v k₁ ≤ 5 / 4 := hv k₁
  have hv2 : (4 : ℝ) / 5 ≤ v k₂ ∧ v k₂ ≤ 5 / 4 := hv k₂
  have hden : 0 < v k₁ + v k₂ := by linarith
  have hμ_nonneg : 0 ≤ μ := div_nonneg (by linarith) hden.le
  have hres_eq : ∀ (y : Fin 2 → ℝ) (j : Fin 6),
      (a - V *ᵥ y) j =
        (errataB i' (halfIdx j) - y 0 * v (halfIdx j)) +
          halfSign j * (t - y 1) * w (halfIdx j) := by
    intro y j
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [a, V, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, blockMat_apply,
      halfIdx, halfSign, ↓reduceIte, h10]
    ring
  have hupper : ‖a - V *ᵥ ![α₀, t]‖ ≤ μ := by
    rw [pi_norm_le_iff_of_nonneg hμ_nonneg]
    intro j
    rw [Real.norm_eq_abs, hres_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, mul_zero, zero_mul, add_zero]
    set k := halfIdx j
    by_cases hk1 : k = k₁
    · rw [hk1, hB1]
      have hval : 2 - α₀ * v k₁ = μ := by
        simp only [α₀, μ]
        field_simp [hden.ne']
        ring
      rw [hval, abs_of_nonneg hμ_nonneg]
    · by_cases hk2 : k = k₂
      · rw [hk2, hB2]
        have hval : 0 - α₀ * v k₂ = -μ := by
          simp only [α₀, μ]
          field_simp [hden.ne']
          ring
        rw [hval, abs_neg, abs_of_nonneg hμ_nonneg]
      · rw [hBother k hk1 hk2]
        have hvk := hv k
        rw [abs_le]
        have h1 : 1 - α₀ * v k = (v k₁ + v k₂ - 2 * v k) / (v k₁ + v k₂) := by
          simp only [α₀]
          field_simp [hden.ne']
        rw [h1]
        constructor
        · rw [show -μ = -(2 * v k₂) / (v k₁ + v k₂) by simp only [μ, neg_div]]
          exact div_le_div_of_nonneg_right (by linarith) hden.le
        · exact div_le_div_of_nonneg_right (by linarith) hden.le
  have hlower : μ ≤ ‖a - V *ᵥ x‖ := by
    set M := ‖a - V *ᵥ x‖
    have hbd : ∀ j : Fin 6, |(a - V *ᵥ x) j| ≤ M := fun j ↦ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (a - V *ᵥ x) j
    let j1t : Fin 6 := ⟨k₁.val, by omega⟩
    let j1b : Fin 6 := ⟨k₁.val + 3, by omega⟩
    let j2t : Fin 6 := ⟨k₂.val, by omega⟩
    let j2b : Fin 6 := ⟨k₂.val + 3, by omega⟩
    have hj1t_idx : halfIdx j1t = k₁ := Fin.ext (Nat.mod_eq_of_lt k₁.isLt)
    have hj1b_idx : halfIdx j1b = k₁ := Fin.ext (by
      change (k₁.val + 3) % 3 = k₁.val
      omega)
    have hj2t_idx : halfIdx j2t = k₂ := Fin.ext (Nat.mod_eq_of_lt k₂.isLt)
    have hj2b_idx : halfIdx j2b = k₂ := Fin.ext (by
      change (k₂.val + 3) % 3 = k₂.val
      omega)
    have hj1t_sgn : halfSign j1t = 1 := by simp [halfSign, j1t, k₁.isLt]
    have hj1b_sgn : halfSign j1b = -1 := by
      simp only [halfSign, j1b]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hj2t_sgn : halfSign j2t = 1 := by simp [halfSign, j2t, k₂.isLt]
    have hj2b_sgn : halfSign j2b = -1 := by
      simp only [halfSign, j2b]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    have h1t := abs_le.mp (hbd j1t)
    have h1b := abs_le.mp (hbd j1b)
    have h2t := abs_le.mp (hbd j2t)
    have h2b := abs_le.mp (hbd j2b)
    rw [hres_eq, hj1t_idx, hj1t_sgn, hB1] at h1t
    rw [hres_eq, hj1b_idx, hj1b_sgn, hB1] at h1b
    rw [hres_eq, hj2t_idx, hj2t_sgn, hB2] at h2t
    rw [hres_eq, hj2b_idx, hj2b_sgn, hB2] at h2b
    have havg1 : 2 - x 0 * v k₁ ≤ M := by linarith
    have havg2 : x 0 * v k₂ ≤ M := by linarith
    have hcomb : 2 * v k₂ ≤ (v k₁ + v k₂) * M := by nlinarith
    exact (div_le_iff₀ hden).mpr (by linarith)
  exact hupper.trans hlower

private lemma isBestUniformApprox_blockMat {v w : Fin 3 → ℝ}
    (hv : ∀ k : Fin 3, (4 : ℝ) / 5 ≤ v k ∧ v k ≤ 5 / 4) (i' : Fin 3) (t : ℝ) :
    Matrix.IsBestUniformApprox (blockMat v w)
      (fun j : Fin 6 ↦ errataB i' (halfIdx j) + halfSign j * t * w (halfIdx j))
      ![stepVec v i', t] := by
  match i' with
  | 0 =>
    exact bestApprox_two_active hv (i' := 0) (k₁ := 1) (k₂ := 2)
      (by rfl) (by rfl) (fun k hk1 hk2 ↦ by
        match k with
        | 0 => rfl
        | 1 => exact (hk1 rfl).elim
        | 2 => exact (hk2 rfl).elim) t
  | 1 =>
    exact bestApprox_two_active hv (i' := 1) (k₁ := 0) (k₂ := 1)
      (by rfl) (by rfl) (fun k hk1 hk2 ↦ by
        match k with
        | 0 => exact (hk1 rfl).elim
        | 1 => exact (hk2 rfl).elim
        | 2 => rfl) t
  | 2 =>
    have h := bestApprox_two_active (w := w) hv (i' := 2) (k₁ := 2) (k₂ := 0)
      (by rfl) (by rfl) (fun k hk1 hk2 ↦ by
        match k with
        | 0 => exact (hk2 rfl).elim
        | 1 => rfl
        | 2 => exact (hk1 rfl).elim) t
    have hcomm : v 2 + v 0 = v 0 + v 2 := add_comm (v 2) (v 0)
    rw [hcomm] at h
    exact h

/-- Closed-form action of `phi errataA` on `blockMat v ![1, 2, 4]`. -/
theorem phi_errataA_blockMat {v : Fin 3 → ℝ}
    (hv : ∀ k : Fin 3, (4 : ℝ) / 5 ≤ v k ∧ v k ≤ 5 / 4)
    (hcheb : (blockMat v ![1, 2, 4]).IsChebyshev) :
    phi errataA (blockMat v ![1, 2, 4]) = blockMat (stepVec v) ![1, 1, 1] := by
  ext i c
  have hrow : errataA i =
      fun j : Fin 6 ↦ errataB (halfIdx i) (halfIdx j) +
        halfSign j * (halfSign i * errataP (halfIdx i)) * errataQ (halfIdx j) := by
    ext j
    rw [errataA_apply_eq]
    ring
  have hbest : Matrix.IsBestUniformApprox (blockMat v errataQ) (errataA i)
      ![stepVec v (halfIdx i), halfSign i * errataP (halfIdx i)] := by
    rw [hrow]
    exact isBestUniformApprox_blockMat hv (halfIdx i) (halfSign i * errataP (halfIdx i))
  have heq : phi errataA (blockMat v errataQ) i =
      ![stepVec v (halfIdx i), halfSign i * errataP (halfIdx i)] := by
    rw [phi_row]
    exact hcheb.bestUniformApprox_eq hbest
  change (phi errataA (blockMat v errataQ) i) c = blockMat (stepVec v) errataP i c
  rw [heq]
  fin_cases c <;> simp [blockMat_apply, halfIdx, halfSign]

/-- Closed-form action of `psi errataA` on `blockMat u ![1, 1, 1]`. -/
theorem psi_errataA_blockMat {u : Fin 3 → ℝ}
    (hu : ∀ k : Fin 3, (4 : ℝ) / 5 ≤ u k ∧ u k ≤ 5 / 4)
    (hcheb : (blockMat u ![1, 1, 1]).IsChebyshev) :
    psi errataA (blockMat u ![1, 1, 1]) = blockMat (stepVec u) ![1, 2, 4] := by
  ext j c
  have hcol : errataAᵀ j =
      fun i : Fin 6 ↦ errataB (halfIdx j) (halfIdx i) +
        halfSign i * (halfSign j * errataQ (halfIdx j)) * errataP (halfIdx i) := by
    ext i
    rw [Matrix.transpose_apply, errataA_apply_eq, errataB_symm]
    ring
  have hbest : Matrix.IsBestUniformApprox (blockMat u errataP) (errataAᵀ j)
      ![stepVec u (halfIdx j), halfSign j * errataQ (halfIdx j)] := by
    rw [hcol]
    exact isBestUniformApprox_blockMat hu (halfIdx j) (halfSign j * errataQ (halfIdx j))
  have heq : psi errataA (blockMat u errataP) j =
      ![stepVec u (halfIdx j), halfSign j * errataQ (halfIdx j)] := by
    rw [psi_row]
    exact hcheb.bestUniformApprox_eq hbest
  change (psi errataA (blockMat u errataP) j) c = blockMat (stepVec u) errataQ j c
  rw [heq]
  fin_cases c <;> simp [blockMat_apply, halfIdx, halfSign]

/-! ### Iteration invariants, nesting, geometric contraction, and convergence -/

private lemma stepVec_order_and_bounds {v : Fin 3 → ℝ}
    (hv : (9 : ℝ) / 10 ≤ v 2 ∧ v 2 < v 1 ∧ v 1 < v 0 ∧ v 0 ≤ 11 / 10) :
    ((4 : ℝ) / 5 ≤ stepVec v 1 ∧ stepVec v 1 < stepVec v 2 ∧
      stepVec v 2 < stepVec v 0 ∧ stepVec v 0 ≤ 5 / 4) := by
  rcases hv with ⟨h2lo, h21, h10, h0hi⟩
  have hden0 : 0 < v 1 + v 2 := by linarith
  have hden1 : 0 < v 0 + v 1 := by linarith
  have hden2 : 0 < v 0 + v 2 := by linarith
  simp only [stepVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hden1]; linarith
  · exact div_lt_div_of_pos_left (by norm_num) hden2 (by linarith)
  · exact div_lt_div_of_pos_left (by norm_num) hden0 (by linarith)
  · rw [div_le_iff₀ hden0]; linarith

private lemma stepVec_stepVec_invariants {v : Fin 3 → ℝ}
    (hv : (9 : ℝ) / 10 ≤ v 2 ∧ v 2 < v 1 ∧ v 1 < v 0 ∧ v 0 ≤ 11 / 10) :
    let v' := stepVec (stepVec v)
    ((9 : ℝ) / 10 ≤ v' 2 ∧ v' 2 < v' 1 ∧ v' 1 < v' 0 ∧ v' 0 ≤ 11 / 10) ∧
      (v 2 ≤ v' 2 ∧ v' 0 ≤ v 0) ∧
      (v' 0 / v' 2 - 1 ≤ (1 / 4 : ℝ) * (v 0 / v 2 - 1)) := by
  set u := stepVec v
  set v' := stepVec u
  rcases hv with ⟨h2lo, h21, h10, h0hi⟩
  have hu := stepVec_order_and_bounds ⟨h2lo, h21, h10, h0hi⟩
  rcases hu with ⟨hu1lo, hu12, hu20, hu0hi⟩
  have hv2_pos : 0 < v 2 := by linarith
  have hv0_pos : 0 < v 0 := by linarith
  have hu1_pos : 0 < u 1 := by linarith
  have hden_v12 : 0 < v 1 + v 2 := by linarith
  have hden_v01 : 0 < v 0 + v 1 := by linarith
  have hden_v02 : 0 < v 0 + v 2 := by linarith
  have hden_u12 : 0 < u 1 + u 2 := by linarith
  have hden_u01 : 0 < u 0 + u 1 := by linarith
  have hden_u02 : 0 < u 0 + u 2 := by linarith
  have hu0_eq : u 0 = 2 / (v 1 + v 2) := rfl
  have hu1_eq : u 1 = 2 / (v 0 + v 1) := rfl
  have hu2_eq : u 2 = 2 / (v 0 + v 2) := rfl
  have hv'0_eq : v' 0 = 2 / (u 1 + u 2) := rfl
  have hv'1_eq : v' 1 = 2 / (u 0 + u 1) := rfl
  have hv'2_eq : v' 2 = 2 / (u 0 + u 2) := rfl
  have hnest_lo : v 2 ≤ v' 2 := by
    rw [hv'2_eq, le_div_iff₀ hden_u02]
    have ha : u 0 ≤ 1 / v 2 := by
      rw [hu0_eq, div_le_div_iff₀ hden_v12 hv2_pos]; linarith
    have hb : u 2 ≤ 1 / v 2 := by
      rw [hu2_eq, div_le_div_iff₀ hden_v02 hv2_pos]; linarith
    have h2v : 1 / v 2 + 1 / v 2 = 2 / v 2 := by ring
    have hsum : u 0 + u 2 ≤ 2 / v 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hv2_pos.le
    have hcancel : v 2 * (2 / v 2) = 2 := by field_simp [hv2_pos.ne']
    linarith
  have hnest_hi : v' 0 ≤ v 0 := by
    rw [hv'0_eq, div_le_iff₀ hden_u12]
    have ha : 1 / v 0 ≤ u 1 := by
      rw [hu1_eq, div_le_div_iff₀ hv0_pos hden_v01]; linarith
    have hb : 1 / v 0 ≤ u 2 := by
      rw [hu2_eq, div_le_div_iff₀ hv0_pos hden_v02]; linarith
    have h2v : 1 / v 0 + 1 / v 0 = 2 / v 0 := by ring
    have hsum : 2 / v 0 ≤ u 1 + u 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hv0_pos.le
    have hcancel : v 0 * (2 / v 0) = 2 := by field_simp [hv0_pos.ne']
    linarith
  have hv'21 : v' 2 < v' 1 := by
    rw [hv'2_eq, hv'1_eq]
    exact div_lt_div_of_pos_left (by norm_num) hden_u01 (by linarith)
  have hv'10 : v' 1 < v' 0 := by
    rw [hv'1_eq, hv'0_eq]
    exact div_lt_div_of_pos_left (by norm_num) hden_u12 (by linarith)
  have hratio1 : u 0 / u 1 - 1 ≤ (1 / 2 : ℝ) * (v 0 / v 2 - 1) := by
    have hlhs : u 0 / u 1 - 1 = (v 0 - v 2) / (v 1 + v 2) := by
      rw [hu0_eq, hu1_eq]
      field_simp [hden_v12.ne', hden_v01.ne']
      ring
    have hrhs : (1 / 2 : ℝ) * (v 0 / v 2 - 1) = (v 0 - v 2) / (2 * v 2) := by
      field_simp [hv2_pos.ne']
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hratio2 : v' 0 / v' 2 - 1 ≤ (1 / 2 : ℝ) * (u 0 / u 1 - 1) := by
    have hlhs : v' 0 / v' 2 - 1 = (u 0 - u 1) / (u 1 + u 2) := by
      rw [hv'0_eq, hv'2_eq]
      field_simp [hden_u12.ne', hden_u02.ne']
      ring
    have hrhs : (1 / 2 : ℝ) * (u 0 / u 1 - 1) = (u 0 - u 1) / (2 * u 1) := by
      field_simp [hu1_pos.ne']
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  refine ⟨⟨h2lo.trans hnest_lo, hv'21, hv'10, hnest_hi.trans h0hi⟩, ⟨hnest_lo, hnest_hi⟩, ?_⟩
  linarith

private lemma iterV_invariants (t : ℕ) :
    ((9 : ℝ) / 10 ≤ iterV t 2 ∧ iterV t 2 < iterV t 1 ∧
      iterV t 1 < iterV t 0 ∧ iterV t 0 ≤ 11 / 10) ∧
    iterV t 0 / iterV t 2 - 1 ≤ (1 / 4 : ℝ) ^ t * (2 / 9) := by
  induction t with
  | zero =>
    simp only [iterV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, one_mul]
    norm_num
  | succ t ih =>
    have hstep := stepVec_stepVec_invariants ih.1
    refine ⟨hstep.1, ?_⟩
    have hcont : iterV (t + 1) 0 / iterV (t + 1) 2 - 1 ≤
        (1 / 4 : ℝ) * (iterV t 0 / iterV t 2 - 1) := hstep.2.2
    have hmul : (1 / 4 : ℝ) * (iterV t 0 / iterV t 2 - 1) ≤
        (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ t * (2 / 9)) :=
      mul_le_mul_of_nonneg_left ih.2 (by norm_num)
    calc iterV (t + 1) 0 / iterV (t + 1) 2 - 1
        ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ t * (2 / 9)) := hcont.trans hmul
      _ = (1 / 4 : ℝ) ^ (t + 1) * (2 / 9) := by rw [pow_succ']; ring

private lemma iterV_bounds (t : ℕ) (k : Fin 3) :
    (4 : ℝ) / 5 ≤ iterV t k ∧ iterV t k ≤ 5 / 4 := by
  rcases (iterV_invariants t).1 with ⟨h2lo, h21, h10, h0hi⟩
  match k with
  | 0 => constructor <;> linarith
  | 1 => constructor <;> linarith
  | 2 => constructor <;> linarith

private lemma stepVec_iterV_bounds (t : ℕ) (k : Fin 3) :
    (4 : ℝ) / 5 ≤ stepVec (iterV t) k ∧ stepVec (iterV t) k ≤ 5 / 4 := by
  rcases stepVec_order_and_bounds (iterV_invariants t).1 with ⟨h1lo, h12, h20, h0hi⟩
  match k with
  | 0 => constructor <;> linarith
  | 1 => constructor <;> linarith
  | 2 => constructor <;> linarith

private lemma iterV_chebyshev (t : ℕ) : (blockMat (iterV t) ![1, 2, 4]).IsChebyshev := by
  rcases (iterV_invariants t).1 with ⟨h2lo, h21, h10, _⟩
  refine isChebyshev_blockMat_q (fun k ↦ ?_) ⟨h21.le, h10.le⟩
  match k with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith

private lemma stepVec_iterV_chebyshev (t : ℕ) :
    (blockMat (stepVec (iterV t)) ![1, 1, 1]).IsChebyshev := by
  rcases stepVec_order_and_bounds (iterV_invariants t).1 with ⟨h1lo, h12, h20, _⟩
  refine isChebyshev_blockMat_p (fun k ↦ ?_) ⟨h12, h20⟩
  match k with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith

/-- Closed-form identification of the alternating-minimization iterates `amV` and `amU`. -/
theorem amV_and_amU_errata (t : ℕ) :
    amV errataA errataV0 t = blockMat (iterV t) ![1, 2, 4] ∧
      amU errataA errataV0 t = blockMat (stepVec (iterV t)) ![1, 1, 1] := by
  induction t with
  | zero =>
    refine ⟨amV_zero errataA errataV0, ?_⟩
    rw [amU_zero, errataV0]
    exact phi_errataA_blockMat (iterV_bounds 0) (iterV_chebyshev 0)
  | succ t ih =>
    have hV : amV errataA errataV0 (t + 1) = blockMat (iterV (t + 1)) ![1, 2, 4] := by
      rw [amV_succ, ih.2]
      exact psi_errataA_blockMat (stepVec_iterV_bounds t) (stepVec_iterV_chebyshev t)
    refine ⟨hV, ?_⟩
    rw [amU_eq, hV]
    exact phi_errataA_blockMat (iterV_bounds (t + 1)) (iterV_chebyshev (t + 1))

/-- The initial matrix `errataV0` is Chebyshev. -/
theorem errataV0_isChebyshev : errataV0.IsChebyshev :=
  iterV_chebyshev 0

/-- Alternating minimization starting from `errataV0` on `errataA` is globally correct. -/
theorem isAMCorrect_errataA_errataV0 : IsAMCorrect errataA errataV0 := by
  rw [isAMCorrect_def]
  intro t
  rw [(amV_and_amU_errata t).1, (amV_and_amU_errata t).2]
  exact ⟨iterV_chebyshev t, stepVec_iterV_chebyshev t⟩

/-- Every iterate `amV errataA errataV0 t` has Chebyshev norm equal to `4`. -/
theorem norm_amV_errata (t : ℕ) : ‖amV errataA errataV0 t‖ = 4 := by
  rw [(amV_and_amU_errata t).1]
  refine le_antisymm ?_ ?_
  · rw [Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 4)]
    intro i j
    rw [Real.norm_eq_abs, blockMat_apply]
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      have hb := iterV_bounds t ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
      rw [abs_le]
      constructor <;> linarith
    · simp only [hj, ↓reduceIte, abs_mul]
      have hs : |if i.val < 3 then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      rw [hs, one_mul]
      generalize (⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = k
      match k with
      | 0 => norm_num
      | 1 => norm_num
      | 2 => norm_num
  · have h := Matrix.norm_apply_le_norm (blockMat (iterV t) ![1, 2, 4]) (i := 2) (j := 1)
    simpa [Real.norm_eq_abs, blockMat_apply] using h

/-! ### Limit matrix `errataXi` and failure of Chebyshevness / `2`-way alternance -/

/-- Common limit `c ∈ [9/10, 11/10]` of the coordinates of `iterV t`. -/
noncomputable def errataLimitC : ℝ :=
  ⨆ t : ℕ, iterV t 2

/-- Definitional unfolding of `errataLimitC`. -/
theorem errataLimitC_def : errataLimitC = ⨆ t : ℕ, iterV t 2 := by
  rfl

/-- Normalized limit point `Ξ = (1/4) • blockMat (c, c, c) (1, 2, 4)` of `amV errataA errataV0`. -/
noncomputable def errataXi : Matrix (Fin 6) (Fin 2) ℝ :=
  (1 / 4 : ℝ) • blockMat (fun _ ↦ errataLimitC) ![1, 2, 4]

/-- Definitional unfolding of `errataXi`. -/
theorem errataXi_def :
    errataXi = (1 / 4 : ℝ) • blockMat (fun _ ↦ errataLimitC) ![1, 2, 4] := by
  rfl

private lemma errataLimitC_bounds : (9 : ℝ) / 10 ≤ errataLimitC ∧ errataLimitC ≤ 11 / 10 := by
  have hbdd : BddAbove (Set.range fun t : ℕ ↦ iterV t 2) :=
    ⟨11 / 10, by
      rintro _ ⟨t, rfl⟩
      rcases (iterV_invariants t).1 with ⟨_, h21, h10, h0hi⟩
      linarith⟩
  refine ⟨?_, ?_⟩
  · have h0 : iterV 0 2 = 9 / 10 := by norm_num [iterV]
    rw [← h0, errataLimitC_def]
    exact le_ciSup hbdd 0
  · rw [errataLimitC_def]
    exact ciSup_le fun t ↦ by
      rcases (iterV_invariants t).1 with ⟨_, h21, h10, h0hi⟩
      linarith

private lemma tendsto_iterV (i : Fin 3) :
    Filter.Tendsto (fun t : ℕ ↦ iterV t i) Filter.atTop (nhds errataLimitC) := by
  have hmono : Monotone (fun t : ℕ ↦ iterV t 2) :=
    monotone_nat_of_le_succ fun t ↦ (stepVec_stepVec_invariants (iterV_invariants t).1).2.1.1
  have hbdd : BddAbove (Set.range fun t : ℕ ↦ iterV t 2) :=
    ⟨11 / 10, by
      rintro _ ⟨t, rfl⟩
      rcases (iterV_invariants t).1 with ⟨_, h21, h10, h0hi⟩
      linarith⟩
  have hlow : Filter.Tendsto (fun t : ℕ ↦ iterV t 2) Filter.atTop (nhds errataLimitC) :=
    tendsto_atTop_ciSup hmono hbdd
  have hpow : Filter.Tendsto (fun t : ℕ ↦ (1 / 4 : ℝ) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hhigh : Filter.Tendsto (fun t : ℕ ↦ iterV t 2 + (1 / 4 : ℝ) ^ t)
      Filter.atTop (nhds errataLimitC) := by
    simpa using hlow.add hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun t ↦ ?_) (fun t ↦ ?_)
  · rcases (iterV_invariants t).1 with ⟨_, h21, h10, _⟩
    match i with
    | 0 => linarith
    | 1 => linarith
    | 2 => linarith
  · rcases iterV_invariants t with ⟨⟨h2lo, h21, h10, h0hi⟩, hrat⟩
    have hv2_pos : 0 < iterV t 2 := by linarith
    have hdiff : iterV t 0 - iterV t 2 ≤ (1 / 4 : ℝ) ^ t := by
      have h1 : iterV t 0 - iterV t 2 = iterV t 2 * (iterV t 0 / iterV t 2 - 1) := by
        field_simp [hv2_pos.ne']
      have h2 : iterV t 2 * (iterV t 0 / iterV t 2 - 1) ≤
          iterV t 2 * ((1 / 4 : ℝ) ^ t * (2 / 9)) :=
        mul_le_mul_of_nonneg_left hrat hv2_pos.le
      have hp : 0 ≤ (1 / 4 : ℝ) ^ t := pow_nonneg (by norm_num) t
      nlinarith
    match i with
    | 0 => linarith
    | 1 => linarith
    | 2 => linarith

/-- The limit matrix `errataXi` is Chebyshev. -/
theorem errataXi_isChebyshev : errataXi.IsChebyshev := by
  rw [errataXi_def]
  have hc := errataLimitC_bounds
  have hbase : (blockMat (fun _ ↦ errataLimitC) ![1, 2, 4]).IsChebyshev :=
    isChebyshev_blockMat_q (fun _ ↦ by linarith) ⟨le_rfl, le_rfl⟩
  exact hbase.smul (by norm_num)

/-- The normalized alternating-minimization iterates converge to `errataXi`. -/
theorem tendsto_normalized_amV_errataXi :
    Filter.Tendsto (fun t ↦ (‖amV errataA errataV0 t‖)⁻¹ • amV errataA errataV0 t)
      Filter.atTop (nhds errataXi) := by
  have heq : (fun t ↦ (‖amV errataA errataV0 t‖)⁻¹ • amV errataA errataV0 t) =
      fun t ↦ (1 / 4 : ℝ) • blockMat (iterV t) ![1, 2, 4] := by
    funext t
    rw [norm_amV_errata t, (amV_and_amU_errata t).1]
    norm_num
  rw [heq, errataXi_def]
  have hmat : Filter.Tendsto (fun t ↦ blockMat (iterV t) ![1, 2, 4])
      Filter.atTop (nhds (blockMat (fun _ ↦ errataLimitC) ![1, 2, 4])) := by
    change Filter.Tendsto (fun t ↦ fun i : Fin 6 ↦ fun j : Fin 2 ↦
        blockMat (iterV t) ![1, 2, 4] i j) Filter.atTop
      (nhds (fun i : Fin 6 ↦ fun j : Fin 2 ↦
        blockMat (fun _ ↦ errataLimitC) ![1, 2, 4] i j))
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    simp only [blockMat_apply]
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      exact tendsto_iterV ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
    · simp only [hj, ↓reduceIte]
      exact tendsto_const_nhds
  exact hmat.const_smul (1 / 4 : ℝ)

private lemma phi_errataA_errataXi_eq :
    phi errataA errataXi = (4 : ℝ) • blockMat (fun _ ↦ 1 / errataLimitC) ![1, 1, 1] := by
  have hc := errataLimitC_bounds
  have hbase_cheb : (blockMat (fun _ ↦ errataLimitC) ![1, 2, 4]).IsChebyshev :=
    isChebyshev_blockMat_q (fun _ ↦ by linarith) ⟨le_rfl, le_rfl⟩
  have hbase_bd : ∀ k : Fin 3, (4 : ℝ) / 5 ≤ errataLimitC ∧ errataLimitC ≤ 5 / 4 :=
    fun _ ↦ ⟨by linarith, by linarith⟩
  rw [errataXi_def, phi_smul errataA hbase_cheb (by norm_num : (1 / 4 : ℝ) ≠ 0),
    phi_errataA_blockMat hbase_bd hbase_cheb]
  have hinv : ((1 / 4 : ℝ))⁻¹ = 4 := by norm_num
  rw [hinv]
  have hstep : stepVec (fun _ ↦ errataLimitC) = fun _ ↦ 1 / errataLimitC := by
    ext k
    have hc_ne : errataLimitC ≠ 0 := by linarith
    match k with
    | 0 =>
      change 2 / (errataLimitC + errataLimitC) = 1 / errataLimitC
      field_simp [hc_ne]
      ring
    | 1 =>
      change 2 / (errataLimitC + errataLimitC) = 1 / errataLimitC
      field_simp [hc_ne]
      ring
    | 2 =>
      change 2 / (errataLimitC + errataLimitC) = 1 / errataLimitC
      field_simp [hc_ne]
      ring
  rw [hstep]

private lemma phi_errataA_errataXi_row_eq {i j : Fin 6} (h : (i.val < 3) ↔ (j.val < 3)) :
    phi errataA errataXi i = phi errataA errataXi j := by
  rw [phi_errataA_errataXi_eq]
  ext c
  simp only [Matrix.smul_apply, smul_eq_mul, blockMat_apply]
  by_cases hc : c = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    have hsgn : (if i.val < 3 then (1 : ℝ) else -1) = if j.val < 3 then 1 else -1 := by
      split_ifs with hi hj hj
      · rfl
      · exact (hj (h.mp hi)).elim
      · exact (hi (h.mpr hj)).elim
      · rfl
    have hp : (![1, 1, 1] : Fin 3 → ℝ) ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ = 1 := by
      fin_cases i <;> rfl
    have hq : (![1, 1, 1] : Fin 3 → ℝ) ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ = 1 := by
      fin_cases j <;> rfl
    rw [hsgn, hp, hq]

/-- `phi errataA errataXi` has repeated rows and is therefore not Chebyshev. -/
theorem not_isChebyshev_phi_errataXi : ¬ (phi errataA errataXi).IsChebyshev := by
  intro hcheb
  let s : Fin 2 ↪ Fin 6 := Fin.castLEEmb (by decide)
  have hdet0 : ((phi errataA errataXi).submatrix s id).det = 0 := by
    refine Matrix.det_zero_of_row_eq (i := (0 : Fin 2)) (j := 1) (by decide) ?_
    ext c
    exact congrFun (phi_errataA_errataXi_row_eq (i := s 0) (j := s 1) (by decide)) c
  exact (Matrix.isChebyshev_iff.mp hcheb).2 s hdet0

/-- Alternating minimization starting from the Chebyshev limit `errataXi` is not correct. -/
theorem not_isAMCorrect_errataXi : ¬ IsAMCorrect errataA errataXi := by
  intro hcorr
  rw [isAMCorrect_def] at hcorr
  have h0 := (hcorr 0).2
  rw [amU_zero] at h0
  exact not_isChebyshev_phi_errataXi h0

/-- The limit pair `(phi errataA errataXi, errataXi)` fails to admit a `2`-way alternance of
rank `2`, because every `3`-row submatrix of `phi errataA errataXi` has a vanishing `2 × 2`
row-omission minor. -/
theorem not_hasTwoWayAlternance_errataXi :
    ¬ HasTwoWayAlternance errataA (phi errataA errataXi) errataXi := by
  intro halt
  rw [hasTwoWayAlternance_def] at halt
  obtain ⟨𝒜, hAne, _, hprop⟩ := halt
  obtain ⟨p, hp⟩ := hAne
  obtain ⟨⟨I, hI, _, _, hsign⟩, _⟩ := hprop p hp
  have h01 : (I 0).val < (I 1).val := hI (by decide : (0 : Fin 3) < 1)
  have h12 : (I 1).val < (I 2).val := hI (by decide : (1 : Fin 3) < 2)
  by_cases hmid : (I 1).val < 3
  · have hdet : (((phi errataA errataXi).submatrix I id).omitRow 2).det = 0 := by
      refine Matrix.det_zero_of_row_eq (i := (0 : Fin 2)) (j := 1) (by decide) ?_
      ext c
      simp only [Matrix.omitRow_apply, Matrix.submatrix_apply, id_eq]
      have hs0 : (2 : Fin 3).succAbove 0 = 0 := by decide
      have hs1 : (2 : Fin 3).succAbove 1 = 1 := by decide
      rw [hs0, hs1]
      have hsame : ((I 0).val < 3) ↔ ((I 1).val < 3) := by omega
      exact congrFun (phi_errataA_errataXi_row_eq hsame) c
    have hzero : (errataA - phi errataA errataXi * errataXiᵀ) (I 2) p.2 *
        ((phi errataA errataXi).submatrix I id).omitRowDet 2 = 0 := by
      rw [Matrix.omitRowDet_def, hdet, mul_zero]
    exact hsign.ne_zero 2 hzero
  · have hdet : (((phi errataA errataXi).submatrix I id).omitRow 0).det = 0 := by
      refine Matrix.det_zero_of_row_eq (i := (0 : Fin 2)) (j := 1) (by decide) ?_
      ext c
      simp only [Matrix.omitRow_apply, Matrix.submatrix_apply, id_eq]
      have hs0 : (0 : Fin 3).succAbove 0 = 1 := by decide
      have hs1 : (0 : Fin 3).succAbove 1 = 2 := by decide
      rw [hs0, hs1]
      have hsame : ((I 1).val < 3) ↔ ((I 2).val < 3) := by omega
      exact congrFun (phi_errataA_errataXi_row_eq hsame) c
    have hzero : (errataA - phi errataA errataXi * errataXiᵀ) (I 0) p.2 *
        ((phi errataA errataXi).submatrix I id).omitRowDet 0 = 0 := by
      rw [Matrix.omitRowDet_def, hdet, mul_zero]
    exact hsign.ne_zero 0 hzero

/-! ### Top-level counterexample theorem -/

/-- Explicit `6 × 6`, rank-`2` counterexample showing that without `IsAMCorrect A Ξ`, `phi A Ξ`
need not be Chebyshev and `IsAMCorrect A Ξ` can fail—leaving `E(A, Ξ)` ill-defined under
`definition:alternating_minimization` and `lemma:basic_prop_E`(iii) inapplicable in
`lemma:existence_alternance1` (`appendix_theorems.tex:289-293`)—and directly disproving the
unrepaired `2`-way alternance conclusion of `theorem:2d_alternance` (`alternance.tex:167-170`). -/
theorem counterexample_unrepaired_2d_alternance :
    ∃ (A : Matrix (Fin 6) (Fin 6) ℝ) (V0 Ξ : Matrix (Fin 6) (Fin 2) ℝ),
      2 < A.rank ∧
      V0.IsChebyshev ∧
      IsAMCorrect A V0 ∧
      Ξ.IsChebyshev ∧
      Filter.Tendsto (fun t ↦ (‖amV A V0 t‖)⁻¹ • amV A V0 t) Filter.atTop (nhds Ξ) ∧
      ¬ (phi A Ξ).IsChebyshev ∧
      ¬ IsAMCorrect A Ξ ∧
      ¬ HasTwoWayAlternance A (phi A Ξ) Ξ :=
  ⟨errataA, errataV0, errataXi,
    rank_errataA_gt_two,
    errataV0_isChebyshev,
    isAMCorrect_errataA_errataV0,
    errataXi_isChebyshev,
    tendsto_normalized_amV_errataXi,
    not_isChebyshev_phi_errataXi,
    not_isAMCorrect_errataXi,
    not_hasTwoWayAlternance_errataXi⟩

end Papers.arxiv_2410_05247
