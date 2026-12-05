module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenli Wang, Duo Liu, Gangrong Qu, "Greedy
   randomized block Kaczmarz method for matrix equation AXB=C and its applications in color
   image restoration", arXiv:2408.05444v2, https://arxiv.org/abs/2408.05444. Original paper
   copyright (c) 2024-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05444.GreedyBlockKaczmarz

/-!
# Maximal Weighted Residual Block Kaczmarz (ME-MWRBK) Convergence

This module formalizes Section 4.3 of `arXiv:2408.05444v2`:
- **Theorem 4.8** (eqs. (4.16)–(4.18)): Deterministic linear convergence of the maximal weighted
  residual block Kaczmarz method (Algorithm 4.3) to the minimum-norm solution `X_* = A⁺ C B⁺`.
- **Counterexample for literal eq. (4.16)**: Explicit `2 × 2` system demonstrating that the
  upper product index `k` in eq. (4.16) (`∏_{l=0}^k ρ̃_l`) is an off-by-one typo for `k - 1`
  (equivalently, `k + 1` factors `l = 0, …, k` bound `‖X^{k+1} - X_*‖_F²`).

## Main declarations

* `Papers.«arxiv-2408.05444».theorem_4_8_memwrbk_convergence`: Theorem 4.8 (eqs. (4.17)–(4.18) and
  corrected eq. (4.16)).
* `Papers.«arxiv-2408.05444».memwrbk_eq_4_16_literal_counterexample`: disproof of literal
  eq. (4.16) at `k = 0`.

## Source correspondence

Corresponds to `Greedy_randomized_block_Kaczmarz.tex`,
Section 4 (Algorithm 4.3, Remark 4.7, Theorem 4.8, eqs. (4.16)–(4.18)).
See `README.md#formalization-notes` for the off-by-one product upper limit in eq. (4.16).
-/

public section

namespace Papers.arxiv_2408_05444

open scoped Matrix Matrix.Norms.Frobenius Kronecker

noncomputable section

section MaxWeightedBlockKaczmarz

variable {m p q n : Type*}

private lemma step_rate_nonneg_memwrbk [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [Nonempty m] [DecidableEq m] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} (hA_rows : ∀ i : m, A i ≠ 0) (hB : B ≠ 0)
    (α : ℝ) :
    0 ≤ megrbkInitRate A B α := by
  classical
  have hB_spec_pos : 0 < B.spectralNorm :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg B)
      (Ne.symm ((Matrix.spectralNorm_eq_zero_iff B).not.mpr hB))
  have hα_le : 2 * α - α ^ 2 * B.spectralNorm ^ 2 ≤ 1 / B.spectralNorm ^ 2 := by
    have hsq : 0 ≤ (α * B.spectralNorm - 1 / B.spectralNorm) ^ 2 := sq_nonneg _
    have hBsp_ne : B.spectralNorm ≠ 0 := ne_of_gt hB_spec_pos
    have hexp : (α * B.spectralNorm - 1 / B.spectralNorm) ^ 2 =
        α ^ 2 * B.spectralNorm ^ 2 - 2 * α + 1 / B.spectralNorm ^ 2 := by
      field_simp [hBsp_ne]
      ring
    linarith
  have hσA_le : A.minPosSingularValue ^ 2 ≤ ‖A‖ ^ 2 := by
    have h1 : A.minPosSingularValue ≤ A.spectralNorm := by
      rw [Matrix.spectralNorm_def]
      exact Matrix.minPosSingularValue_le_opNorm A
    have h2 : A.spectralNorm ≤ ‖A‖ := Matrix.spectralNorm_le_frobenius_norm A
    nlinarith [Matrix.minPosSingularValue_nonneg A, Matrix.spectralNorm_nonneg A]
  have hσB_le : B.minPosSingularValue ^ 2 ≤ B.spectralNorm ^ 2 := by
    have h1 : B.minPosSingularValue ≤ B.spectralNorm := by
      rw [Matrix.spectralNorm_def]
      exact Matrix.minPosSingularValue_le_opNorm B
    nlinarith [Matrix.minPosSingularValue_nonneg B, Matrix.spectralNorm_nonneg B]
  have hA : A ≠ 0 := by
    intro h0
    obtain ⟨i₀⟩ := ‹Nonempty m›
    apply hA_rows i₀
    rw [h0]
    rfl
  have hA_sq_pos : 0 < ‖A‖ ^ 2 := by
    obtain ⟨i₀⟩ := ‹Nonempty m›
    have hpos : 0 < rowNormSq A i₀ := (rowNormSq_pos_iff A i₀).mpr (hA_rows i₀)
    rw [← sum_rowNormSq_eq_frobenius_norm_sq]
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun i _ ↦ rowNormSq_nonneg A i) (Finset.mem_univ i₀))
  have hA_ne : ‖A‖ ^ 2 ≠ 0 := ne_of_gt hA_sq_pos
  have hBsp_ne : B.spectralNorm ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hB_spec_pos)
  have hident : ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 =
      (1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by
    have hκ := frobenius_div_frobCondNumber_kronecker_sq hA hB
    rw [frobenius_norm_kronecker_sq] at hκ
    calc
      ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2
          = (‖A‖ ^ 2 * ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2) / ‖A‖ ^ 2 := by
            field_simp [hA_ne]
      _ = (A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2) / ‖A‖ ^ 2 := by rw [hκ]
      _ = (1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by ring
  rw [megrbkInitRate_def, mul_div_assoc, hident]
  have hprod_le :
      ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
        A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 ≤ 1 := by
    calc
      ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
          A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2
          ≤ ((1 / B.spectralNorm ^ 2) / ‖A‖ ^ 2) * ‖A‖ ^ 2 * B.spectralNorm ^ 2 := by
            have h1 : (2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2 ≤
                (1 / B.spectralNorm ^ 2) / ‖A‖ ^ 2 :=
              div_le_div_of_nonneg_right hα_le (sq_nonneg _)
            have h2 : ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
                A.minPosSingularValue ^ 2 ≤
                ((1 / B.spectralNorm ^ 2) / ‖A‖ ^ 2) * ‖A‖ ^ 2 :=
              mul_le_mul h1 hσA_le (sq_nonneg _)
                (div_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))
            exact mul_le_mul h2 hσB_le (sq_nonneg _)
              (mul_nonneg (div_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))
                (sq_nonneg _))
      _ = 1 := by field_simp [hA_ne, hBsp_ne]
  linarith [show (2 * α - α ^ 2 * B.spectralNorm ^ 2) *
      ((1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2) =
    ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
      A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 by ring]

/-- **Theorem 4.8** (eqs. (4.16)–(4.18)): when `A * X * B = C` is consistent, `A` has nonzero
rows, `B ≠ 0`, `0 < α < 2 / ‖B‖₂²`, and `vec(X⁰) ∈ R(B ⊗ Aᵀ)`, any deterministic ME-MWRBK
trajectory `{X^k}_{k=0}^∞` satisfies:
1. Initial step bound (eq. (4.17)): `‖X¹ - X_*‖_F² ≤ ρ̃_0 ‖X⁰ - X_*‖_F²`.
2. Step-`k` bound (eq. (4.18)): `‖X^{k+1} - X_*‖_F² ≤ ρ̃_k ‖X^k - X_*‖_F²`.
3. Product bound (corrected eq. (4.16) with `k + 1` factors for `‖X^{k+1} - X_*‖_F²`) and
   geometric envelope `‖X^{k+1} - X_*‖_F² ≤ ρ̃_0^{k+1} ‖X⁰ - X_*‖_F²` with `ρ̃_0 < 1`,
   and hence `lim_{k → ∞} ‖X^k - X_*‖_F² = 0`. -/
theorem theorem_4_8_memwrbk_convergence [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [Nonempty m] [DecidableEq m] [DecidableEq p] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} {C : Matrix m n ℝ}
    (hcons : IsConsistent A B C) (hA_rows : ∀ i : m, A i ≠ 0) (hB : B ≠ 0)
    {α : ℝ} (hα0 : 0 < α) (hαB : α < 2 / B.spectralNorm ^ 2)
    {X₀ : Matrix p q ℝ}
    (hX₀ : WithLp.toLp 2 X₀.vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin)
    {X : ℕ → Matrix p q ℝ} (hX_traj : IsMemwrbkTrajectory A B C α X₀ X) :
    let X_star := leastNormSol A B C
    (‖X 1 - X_star‖ ^ 2 ≤ megrbkInitRate A B α * ‖X 0 - X_star‖ ^ 2) ∧
    (∀ k : ℕ, ‖X (k + 1) - X_star‖ ^ 2 ≤
      memwrbkStepRate A B α (C - A * X k * B) * ‖X k - X_star‖ ^ 2) ∧
    (∀ k : ℕ,
      ‖X (k + 1) - X_star‖ ^ 2 ≤
        (∏ l ∈ Finset.range (k + 1),
          if l = 0 then megrbkInitRate A B α
          else memwrbkStepRate A B α (C - A * X l * B)) * ‖X 0 - X_star‖ ^ 2 ∧
      ‖X (k + 1) - X_star‖ ^ 2 ≤
        megrbkInitRate A B α ^ (k + 1) * ‖X 0 - X_star‖ ^ 2) ∧
    megrbkInitRate A B α < 1 ∧
    Filter.Tendsto (fun k : ℕ ↦ ‖X k - X_star‖ ^ 2) Filter.atTop (nhds 0) := by
  classical
  intro X_star
  rw [isMemwrbkTrajectory_def] at hX_traj
  obtain ⟨hX0_eq, hX_step⟩ := hX_traj
  have hA : A ≠ 0 := by
    intro h0
    obtain ⟨i₀⟩ := ‹Nonempty m›
    apply hA_rows i₀
    rw [h0]
    rfl
  have hB_spec_pos : 0 < B.spectralNorm :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg B)
      (Ne.symm ((Matrix.spectralNorm_eq_zero_iff B).not.mpr hB))
  have hstep_pos : 0 < 2 * α - α ^ 2 * B.spectralNorm ^ 2 := by
    have hlt : α * B.spectralNorm ^ 2 < 2 := (lt_div_iff₀ (sq_pos_of_pos hB_spec_pos)).mp hαB
    nlinarith
  have hA_sq_pos : 0 < ‖A‖ ^ 2 := by
    obtain ⟨i₀⟩ := ‹Nonempty m›
    have hpos : 0 < rowNormSq A i₀ := (rowNormSq_pos_iff A i₀).mpr (hA_rows i₀)
    rw [← sum_rowNormSq_eq_frobenius_norm_sq]
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun i _ ↦ rowNormSq_nonneg A i) (Finset.mem_univ i₀))
  have hsol : A * X_star * B = C := leastNormSol_mul_eq_of_isConsistent hcons
  have hX_mem : ∀ k : ℕ,
      WithLp.toLp 2 (X k).vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin := by
    intro k
    induction k with
    | zero =>
      rw [hX0_eq]
      exact hX₀
    | succ k ih =>
      obtain ⟨i, _, hi_eq⟩ := hX_step k
      rw [hi_eq]
      exact rowBlockStep_vec_mem_range_kronecker A B C α i ih
  have hX_range : ∀ k : ℕ,
      WithLp.toLp 2 (X k - X_star).vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin := by
    intro k
    rw [Matrix.vec_sub, WithLp.toLp_sub]
    exact Submodule.sub_mem _ (hX_mem k) (leastNormSol_vec_mem_range_kronecker A B C)
  have hstep_4_18 : ∀ k : ℕ, ‖X (k + 1) - X_star‖ ^ 2 ≤
      memwrbkStepRate A B α (C - A * X k * B) * ‖X k - X_star‖ ^ 2 := by
    intro k
    obtain ⟨i, hi_mem, hi_eq⟩ := hX_step k
    rw [hi_eq]
    set R := C - A * X k * B
    have hfejer := norm_rowBlockStep_sub_sq_le hsol α (hA_rows i) (X k)
    rw [memwrbkStepRate_def]
    split_ifs with hR
    · have hXk_eq : X k = X_star := by
        have hker0 : A * (X k - X_star) * B = 0 := by
          rw [Matrix.mul_sub, Matrix.sub_mul, hsol]
          have hR' : C - A * X k * B = 0 := hR
          rw [sub_eq_zero] at hR'
          rw [hR', sub_self]
        obtain ⟨_, hker_lb⟩ := norm_mul_mul_sq_ge_of_mem_range_kronecker hA hB (hX_range k)
        rw [hker0, norm_zero] at hker_lb
        have hcoeff_pos : 0 < ‖Bᵀ ⊗ₖ A‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := by
          rw [frobenius_div_frobCondNumber_kronecker_sq hA hB]
          have hsA : 0 < A.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA
          have hsB : 0 < B.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hB
          exact mul_pos (sq_pos_of_pos hsA) (sq_pos_of_pos hsB)
        have hnorm0 : ‖X k - X_star‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖X k - X_star‖]
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
      have hstep0 : rowBlockStep A B C α i X_star = X_star := by
        rw [rowBlockStep_def, hsol, sub_self]
        ext r c
        simp [Matrix.mul_apply, Matrix.vecMulVec]
      rw [hXk_eq, hstep0, sub_self, norm_zero]
      simp
    · obtain ⟨hγ_pos, _⟩ := activeRowEnergy_pos_and_le hA_rows hR
      have hM_lb := max_rowRatio_ge_div_activeRowEnergy hA_rows hR
      rw [mem_memwrbkIndexSet] at hi_mem
      have hratio : ‖R‖ ^ 2 / activeRowEnergy A R ≤ rowNormSq R i / rowNormSq A i := by
        rw [hi_mem]
        exact hM_lb
      have hres_eq : R = -(A * (X k - X_star) * B) := by
        dsimp only [R]
        rw [Matrix.mul_sub, Matrix.sub_mul, hsol]
        abel
      have hres_norm_sq : ‖R‖ ^ 2 = ‖A * (X k - X_star) * B‖ ^ 2 := by rw [hres_eq, norm_neg]
      obtain ⟨hker_lb, _⟩ := norm_mul_mul_sq_ge_of_mem_range_kronecker hA hB (hX_range k)
      have hker_lb' : A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 * ‖X k - X_star‖ ^ 2 ≤
          ‖R‖ ^ 2 := by
        rw [hres_norm_sq]
        linarith
      have hterm_lb :
          ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / activeRowEnergy A R) *
            A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 * ‖X k - X_star‖ ^ 2 ≤
          ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / rowNormSq A i) * rowNormSq R i := by
        have h1 : (2 * α - α ^ 2 * B.spectralNorm ^ 2) * (‖R‖ ^ 2 / activeRowEnergy A R) ≤
            (2 * α - α ^ 2 * B.spectralNorm ^ 2) * (rowNormSq R i / rowNormSq A i) :=
          mul_le_mul_of_nonneg_left hratio (le_of_lt hstep_pos)
        have h2 : (2 * α - α ^ 2 * B.spectralNorm ^ 2) *
            ((A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 * ‖X k - X_star‖ ^ 2) /
              activeRowEnergy A R) ≤
            (2 * α - α ^ 2 * B.spectralNorm ^ 2) * (‖R‖ ^ 2 / activeRowEnergy A R) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hker_lb' (le_of_lt hγ_pos)) (le_of_lt hstep_pos)
        have hlhs :
            ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / activeRowEnergy A R) *
              A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 * ‖X k - X_star‖ ^ 2 =
            (2 * α - α ^ 2 * B.spectralNorm ^ 2) *
              ((A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 * ‖X k - X_star‖ ^ 2) /
                activeRowEnergy A R) := by ring
        have hrhs :
            ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / rowNormSq A i) * rowNormSq R i =
            (2 * α - α ^ 2 * B.spectralNorm ^ 2) * (rowNormSq R i / rowNormSq A i) := by ring
        rw [hlhs, hrhs]
        exact h2.trans h1
      have hd_eq :
          (1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) / activeRowEnergy A R *
            A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2) * ‖X k - X_star‖ ^ 2 =
          ‖X k - X_star‖ ^ 2 -
            ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / activeRowEnergy A R) *
              A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 * ‖X k - X_star‖ ^ 2 := by
        ring
      rw [hd_eq]
      dsimp only [R] at hfejer hterm_lb
      linarith
  have hstep_le_init : ∀ R : Matrix m n ℝ,
      memwrbkStepRate A B α R ≤ megrbkInitRate A B α := by
    intro R
    have hA_sq_ne : ‖A‖ ^ 2 ≠ 0 := ne_of_gt hA_sq_pos
    have hident : ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 =
        (1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by
      have hκ := frobenius_div_frobCondNumber_kronecker_sq hA hB
      rw [frobenius_norm_kronecker_sq] at hκ
      calc
        ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2
            = (‖A‖ ^ 2 * ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2) / ‖A‖ ^ 2 := by
              field_simp [hA_sq_ne]
        _ = (A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2) / ‖A‖ ^ 2 := by rw [hκ]
        _ = (1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by ring
    have hinit : megrbkInitRate A B α =
        1 - ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
          A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by
      rw [megrbkInitRate_def, mul_div_assoc, hident]
      ring
    rw [memwrbkStepRate_def, hinit]
    split_ifs with hR
    · have hρ0 := step_rate_nonneg_memwrbk hA_rows hB α
      rw [hinit] at hρ0
      exact hρ0
    · obtain ⟨hγ_pos, hγ_le⟩ := activeRowEnergy_pos_and_le hA_rows hR
      have hinv_le : 1 / ‖A‖ ^ 2 ≤ 1 / activeRowEnergy A R :=
        one_div_le_one_div_of_le hγ_pos hγ_le
      have hmul :
          ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
            A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 ≤
          ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / activeRowEnergy A R) *
            A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by
        have h1 : (2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2 ≤
            (2 * α - α ^ 2 * B.spectralNorm ^ 2) / activeRowEnergy A R := by
          have h2 := mul_le_mul_of_nonneg_left hinv_le (le_of_lt hstep_pos)
          linarith [show (2 * α - α ^ 2 * B.spectralNorm ^ 2) * (1 / ‖A‖ ^ 2) =
              (2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2 by ring,
            show (2 * α - α ^ 2 * B.spectralNorm ^ 2) * (1 / activeRowEnergy A R) =
              (2 * α - α ^ 2 * B.spectralNorm ^ 2) / activeRowEnergy A R by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (sq_nonneg _)
      linarith
  have hstep_4_17 : ‖X 1 - X_star‖ ^ 2 ≤ megrbkInitRate A B α * ‖X 0 - X_star‖ ^ 2 :=
    (hstep_4_18 0).trans (mul_le_mul_of_nonneg_right (hstep_le_init _) (sq_nonneg _))
  have hρ0_nonneg : 0 ≤ megrbkInitRate A B α := step_rate_nonneg_memwrbk hA_rows hB α
  have hprod_geom : ∀ k : ℕ,
      ‖X (k + 1) - X_star‖ ^ 2 ≤
        (∏ l ∈ Finset.range (k + 1),
          if l = 0 then megrbkInitRate A B α
          else memwrbkStepRate A B α (C - A * X l * B)) * ‖X 0 - X_star‖ ^ 2 ∧
      ‖X (k + 1) - X_star‖ ^ 2 ≤
        megrbkInitRate A B α ^ (k + 1) * ‖X 0 - X_star‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      simp [pow_one, hstep_4_17]
    | succ k ih =>
      rw [Finset.prod_range_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hstep_nn : 0 ≤ memwrbkStepRate A B α (C - A * X (k + 1) * B) := by
        by_cases hXk : X (k + 1) = X_star
        · simp [memwrbkStepRate_def, hXk, hsol]
        · have hnorm_pos : 0 < ‖X (k + 1) - X_star‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hXk))
          have h1 := hstep_4_18 (k + 1)
          nlinarith [sq_nonneg ‖X (k + 2) - X_star‖]
      have hprod_bound :
          ‖X (k + 2) - X_star‖ ^ 2 ≤
            ((∏ l ∈ Finset.range (k + 1),
                if l = 0 then megrbkInitRate A B α
                else memwrbkStepRate A B α (C - A * X l * B)) *
              memwrbkStepRate A B α (C - A * X (k + 1) * B)) * ‖X 0 - X_star‖ ^ 2 := by
        calc
          ‖X (k + 2) - X_star‖ ^ 2
              ≤ memwrbkStepRate A B α (C - A * X (k + 1) * B) * ‖X (k + 1) - X_star‖ ^ 2 :=
                hstep_4_18 (k + 1)
          _ ≤ memwrbkStepRate A B α (C - A * X (k + 1) * B) *
                ((∏ l ∈ Finset.range (k + 1),
                  if l = 0 then megrbkInitRate A B α
                  else memwrbkStepRate A B α (C - A * X l * B)) * ‖X 0 - X_star‖ ^ 2) :=
                mul_le_mul_of_nonneg_left ih.1 hstep_nn
          _ = ((∏ l ∈ Finset.range (k + 1),
                if l = 0 then megrbkInitRate A B α
                else memwrbkStepRate A B α (C - A * X l * B)) *
              memwrbkStepRate A B α (C - A * X (k + 1) * B)) * ‖X 0 - X_star‖ ^ 2 := by ring
      have hgeom_bound :
          ‖X (k + 2) - X_star‖ ^ 2 ≤ megrbkInitRate A B α ^ (k + 2) * ‖X 0 - X_star‖ ^ 2 := by
        calc
          ‖X (k + 2) - X_star‖ ^ 2
              ≤ memwrbkStepRate A B α (C - A * X (k + 1) * B) * ‖X (k + 1) - X_star‖ ^ 2 :=
                hstep_4_18 (k + 1)
          _ ≤ megrbkInitRate A B α * ‖X (k + 1) - X_star‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (hstep_le_init _) (sq_nonneg _)
          _ ≤ megrbkInitRate A B α * (megrbkInitRate A B α ^ (k + 1) * ‖X 0 - X_star‖ ^ 2) :=
                mul_le_mul_of_nonneg_left ih.2 hρ0_nonneg
          _ = megrbkInitRate A B α ^ (k + 2) * ‖X 0 - X_star‖ ^ 2 := by ring
      exact ⟨hprod_bound, hgeom_bound⟩
  have hρ0_lt_one : megrbkInitRate A B α < 1 := by
    have hA_sq_ne : ‖A‖ ^ 2 ≠ 0 := ne_of_gt hA_sq_pos
    have hident : ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 =
        (1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by
      have hκ := frobenius_div_frobCondNumber_kronecker_sq hA hB
      rw [frobenius_norm_kronecker_sq] at hκ
      calc
        ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2
            = (‖A‖ ^ 2 * ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2) / ‖A‖ ^ 2 := by
              field_simp [hA_sq_ne]
        _ = (A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2) / ‖A‖ ^ 2 := by rw [hκ]
        _ = (1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by ring
    have hsA : 0 < A.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA
    have hsB : 0 < B.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hB
    have hterm_pos :
        0 < (2 * α - α ^ 2 * B.spectralNorm ^ 2) *
          ((1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2) :=
      mul_pos hstep_pos
        (mul_pos (mul_pos (one_div_pos.mpr hA_sq_pos) (sq_pos_of_pos hsA)) (sq_pos_of_pos hsB))
    rw [megrbkInitRate_def, mul_div_assoc, hident]
    linarith
  have htendsto :
      Filter.Tendsto (fun k : ℕ ↦ ‖X k - X_star‖ ^ 2) Filter.atTop (nhds 0) :=
    tendsto_zero_of_nonneg_le_pow_mul hρ0_nonneg hρ0_lt_one (fun k ↦ sq_nonneg _)
      (fun k ↦ (hprod_geom k).2)
  exact ⟨hstep_4_17, hstep_4_18, hprod_geom, hρ0_lt_one, htendsto⟩

/-- **Counterexample to literal eq. (4.16) at `k = 0`** (`README.md#formalization-notes`): with
`A = I_2`, `B = I_2`,
`C = 0`, `X₀ = I_2`, `α = 1`, the literal `k = 0` bound in eq. (4.16) asserts
`‖X⁰ - X_*‖_F² ≤ ρ̃_0 ‖X⁰ - X_*‖_F²`, which evaluates to `2 ≤ (1 / 2) * 2 = 1`, false. -/
theorem memwrbk_eq_4_16_literal_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 0
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X_star := leastNormSol A B C
    IsConsistent A B C ∧ (∀ i : Fin 2, A i ≠ 0) ∧ B ≠ 0 ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 / B.spectralNorm ^ 2 ∧
      WithLp.toLp 2 X₀.vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin ∧
      megrbkInitRate A B 1 * ‖X₀ - X_star‖ ^ 2 < ‖X₀ - X_star‖ ^ 2 := by
  intro A B C X₀ X_star
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      simp [e₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg e₀]
  have h_id_lin : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin = LinearMap.id := by
    ext x i
    simp [Matrix.toEuclideanLin]
  have h_id_spec : (1 : Matrix (Fin 2) (Fin 2) ℝ).spectralNorm = 1 := by
    apply le_antisymm
    · rw [Matrix.spectralNorm_le_iff zero_le_one]
      intro x
      rw [h_id_lin, LinearMap.id_apply, one_mul]
    · have hbound := Matrix.norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) e₀
      rw [h_id_lin, LinearMap.id_apply, he₀_norm, mul_one] at hbound
      exact hbound
  have hB_spec : B.spectralNorm = 1 := h_id_spec
  have hA_rows : ∀ i : Fin 2, A i ≠ 0 := by
    intro i hi
    have h1 := congrFun hi i
    simp [A] at h1
  have hB_ne : B ≠ 0 := one_ne_zero
  have hcons : IsConsistent A B C := by
    rw [isConsistent_def]
    exact ⟨0, by simp [A, B, C]⟩
  have hX_star : X_star = 0 := by
    dsimp only [X_star]
    rw [leastNormSol_def]
    simp [C]
  have hX₀_mem : WithLp.toLp 2 X₀.vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin := by
    refine ⟨WithLp.toLp 2 X₀.vec, ?_⟩
    ext ij
    simp [B, A, X₀, Matrix.toEuclideanLin]
  have hnorm_sq : ‖X₀ - X_star‖ ^ 2 = 2 := by
    rw [hX_star, sub_zero, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (by positivity)]
    simp [X₀, Fin.sum_univ_two]
    norm_num
  have h_id_pinv : (1 : Matrix (Fin 2) (Fin 2) ℝ).pinv = 1 := by
    symm
    rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    refine ⟨by simp, by simp, ?_, ?_⟩
    · rw [Matrix.mul_one]
      exact Matrix.isHermitian_one
    · rw [Matrix.mul_one]
      exact Matrix.isHermitian_one
  have h_id_min : (1 : Matrix (Fin 2) (Fin 2) ℝ).minPosSingularValue = 1 := by
    have h1 := frobCondNumber_eq_div_minPosSingularValue (1 : Matrix (Fin 2) (Fin 2) ℝ)
    rw [frobCondNumber_def, h_id_pinv, h_id_spec, mul_one] at h1
    have hnorm_ne : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr one_ne_zero
    have hmin_ne : (1 : Matrix (Fin 2) (Fin 2) ℝ).minPosSingularValue ≠ 0 :=
      ne_of_gt (Matrix.minPosSingularValue_pos_iff.mpr (one_ne_zero :
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0))
    field_simp [hmin_ne] at h1
    exact h1
  have hκ : frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 = 4 := by
    have h1 := frobenius_div_frobCondNumber_kronecker_sq (one_ne_zero : A ≠ 0) hB_ne
    have hAn : ‖A‖ ^ 2 = 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
      simp [A, Fin.sum_univ_two]
      norm_num
    have hfrob : ‖Bᵀ ⊗ₖ A‖ ^ 2 = 4 := by
      rw [frobenius_norm_kronecker_sq, hAn]
      norm_num
    dsimp only [A] at hfrob
    have hA_min : (1 : Matrix (Fin 2) (Fin 2) ℝ).minPosSingularValue = 1 := h_id_min
    rw [hA_min, hfrob] at h1
    have hκ_ne : frobCondNumber (Bᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h1
      norm_num at h1
    have h1' := (div_eq_iff hκ_ne).mp h1
    dsimp only [A]
    linarith
  have hrate : megrbkInitRate A B 1 = 1 / 2 := by
    rw [megrbkInitRate_def, hB_spec]
    have hBn : ‖B‖ ^ 2 = 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
      simp [B, Fin.sum_univ_two]
      norm_num
    rw [hBn, hκ]
    norm_num
  refine ⟨hcons, hA_rows, hB_ne, zero_lt_one, ?_, hX₀_mem, ?_⟩
  · rw [hB_spec]
    norm_num
  · rw [hrate, hnorm_sq]
    norm_num

end MaxWeightedBlockKaczmarz

end

end Papers.arxiv_2408_05444
