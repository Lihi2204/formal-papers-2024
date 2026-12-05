module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Sanz, Rafael Bravo de la Parra, Marcos
   Marvá, Eva Sánchez, "Non-linear population discrete models with two time scales: re-scaling
   of part of the slow process", arXiv:2402.04803, https://arxiv.org/abs/2402.04803, DOI:
   https://doi.org/10.1186/s13662-019-2303-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2402_04803.PerronMatrixSmoothness

import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Uniform Matrix Power Convergence for Rescaled Fast Processes

Formalization of Appendix Proposition `prop:conv` (`\label{prop:conv}`, `\eqref{limite-uniforme}`,
lines 1848–1948) from Sanz, Bravo de la Parra, Marvá, and Sánchez, *Non-linear population discrete
models with two time scales: re-scaling of part of the slow process* (`arXiv:2402.04803v1`, DOI
`10.1186/s13662-019-2303-1`).

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_04803.tendstoUniformlyOn_pow_exp_mul_and_mul_exp`: Appendix Proposition
  `prop:conv` (`\eqref{limite-uniforme}`), establishing uniform convergence of `(S_k(Y) M(Y))^k`
  and `(M(Y) S_k(Y))^k` to `γ(Y) • perronRankOneProj (M(Y))` on compact subsets of `Ω`.

## Source correspondence

Corresponds to `ADE2019.tex`, Appendix Proposition `prop:conv`
(`\label{prop:conv}`, lines 1848–1948).
-/

namespace Papers.arxiv_2402_04803

public section
noncomputable section

open scoped Matrix NNReal ENNReal Topology
open Filter Matrix

section PropConv

private def colSumNorm {J : Type*} [Fintype J] (A : Matrix J J ℝ) : ℝ :=
  ((Finset.univ.sup fun j : J ↦ ∑ i : J, ‖A i j‖₊ : ℝ≥0) : ℝ)

private def perronLimitMat {J : Type*} [Fintype J] [DecidableEq J] (M S' : Matrix J J ℝ) :
    Matrix J J ℝ :=
  Real.exp (∑ i, ∑ j, S' i j * perronProbVec M j) • perronRankOneProj M

private lemma colSumNorm_nonneg {J : Type*} [Fintype J] (A : Matrix J J ℝ) :
    0 ≤ colSumNorm A :=
  NNReal.coe_nonneg _

private lemma colSumNorm_zero {J : Type*} [Fintype J] : colSumNorm (0 : Matrix J J ℝ) = 0 := by
  simp [colSumNorm]

private lemma colSumNorm_eq_nnreal_sup {J : Type*} [Fintype J] (A : Matrix J J ℝ) :
    colSumNorm A = ((Finset.univ.sup fun j : J ↦ ∑ i : J, ‖A i j‖₊ : ℝ≥0) : ℝ) := rfl

private lemma continuous_colSumNorm {J : Type*} [Fintype J] :
    Continuous (colSumNorm : Matrix J J ℝ → ℝ) := by
  have h_eq : (colSumNorm : Matrix J J ℝ → ℝ) = fun A : Matrix J J ℝ ↦
      ((Finset.univ.sup (fun (j : J) (B : Matrix J J ℝ) ↦ ∑ i : J, ‖B i j‖₊) A : ℝ≥0) : ℝ) := by
    ext A
    simp only [colSumNorm, Finset.sup_apply]
  rw [h_eq]
  refine NNReal.continuous_coe.comp (Continuous.finset_sup (s := Finset.univ)
    (f := fun (j : J) (A : Matrix J J ℝ) ↦ ∑ i : J, ‖A i j‖₊) fun j _ ↦ by fun_prop)

section OperatorNormBridge

open scoped Matrix.Norms.Operator

private def normedExp {𝔸 : Type*} [NormedRing 𝔸] (x : 𝔸) : 𝔸 :=
  NormedSpace.exp x

private lemma norm_normedExp_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (h_one : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) : ‖normedExp x‖ ≤ Real.exp ‖x‖ :=
  @TauCeti.norm_exp_le_exp_norm 𝔸 _ (NormedAlgebra.restrictScalars ℚ ℝ 𝔸) h_one x

private lemma norm_normedExp_sub_one_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) : ‖normedExp x - 1‖ ≤ ‖x‖ * Real.exp ‖x‖ := by
  let f : ℕ → 𝔸 := fun n ↦ (n.factorial : ℝ)⁻¹ • x ^ n
  have hsum : HasSum f (normedExp x) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have h1 : HasSum (fun m : ℕ ↦ f (m + 1)) (normedExp x - 1) := by
    have ht := (hasSum_nat_add_iff' 1).mpr hsum
    simpa [f] using ht
  have hbound : ∀ m : ℕ, ‖f (m + 1)‖ ≤ ‖x‖ * ((m.factorial : ℝ)⁻¹ * ‖x‖ ^ m) := fun m ↦ by
    simp only [f, norm_smul, norm_inv, Real.norm_natCast]
    have hpow : ‖x ^ (m + 1)‖ ≤ ‖x‖ ^ (m + 1) := norm_pow_le' x (Nat.succ_pos m)
    have hfac : ((m + 1).factorial : ℝ)⁻¹ ≤ (m.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
    calc
      ((m + 1).factorial : ℝ)⁻¹ * ‖x ^ (m + 1)‖
          ≤ (m.factorial : ℝ)⁻¹ * ‖x‖ ^ (m + 1) :=
        mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
      _ = ‖x‖ * ((m.factorial : ℝ)⁻¹ * ‖x‖ ^ m) := by rw [pow_succ']; ring
  have hsum_r : HasSum (fun m : ℕ ↦ ‖x‖ * ((m.factorial : ℝ)⁻¹ * ‖x‖ ^ m))
      (‖x‖ * Real.exp ‖x‖) := by
    have hre := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖).mul_left ‖x‖
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using hre
  have hsumm_norm : Summable (fun m : ℕ ↦ ‖f (m + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum_r.summable
  rw [← h1.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsumm_norm).trans
    ((hsumm_norm.tsum_le_tsum hbound hsum_r.summable).trans_eq hsum_r.tsum_eq)

private lemma norm_normedExp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) : ‖normedExp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  let f : ℕ → 𝔸 := fun n ↦ (n.factorial : ℝ)⁻¹ • x ^ n
  have hsum : HasSum f (normedExp x) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have h2_sum : HasSum (fun m : ℕ ↦ f (m + 2)) (normedExp x - 1 - x) := by
    have ht := (hasSum_nat_add_iff' 2).mpr hsum
    have hrange : (∑ i ∈ Finset.range 2, f i) = 1 + x := by
      simp [f, Finset.sum_range_succ]
    rw [hrange] at ht
    simpa [sub_sub] using ht
  have hbound : ∀ m : ℕ, ‖f (m + 2)‖ ≤ ‖x‖ ^ 2 * ((m.factorial : ℝ)⁻¹ * ‖x‖ ^ m) := fun m ↦ by
    simp only [f, norm_smul, norm_inv, Real.norm_natCast]
    have hpow : ‖x ^ (m + 2)‖ ≤ ‖x‖ ^ (m + 2) := norm_pow_le' x (by omega)
    have hfac : ((m + 2).factorial : ℝ)⁻¹ ≤ (m.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
    calc
      ((m + 2).factorial : ℝ)⁻¹ * ‖x ^ (m + 2)‖
          ≤ (m.factorial : ℝ)⁻¹ * ‖x‖ ^ (m + 2) :=
        mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
      _ = ‖x‖ ^ 2 * ((m.factorial : ℝ)⁻¹ * ‖x‖ ^ m) := by rw [pow_add]; ring
  have hsum_r : HasSum (fun m : ℕ ↦ ‖x‖ ^ 2 * ((m.factorial : ℝ)⁻¹ * ‖x‖ ^ m))
      (‖x‖ ^ 2 * Real.exp ‖x‖) := by
    have hre := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖).mul_left (‖x‖ ^ 2)
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using hre
  have hsumm_norm : Summable (fun m : ℕ ↦ ‖f (m + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum_r.summable
  rw [← h2_sum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsumm_norm).trans
    ((hsumm_norm.tsum_le_tsum hbound hsum_r.summable).trans_eq hsum_r.tsum_eq)

private lemma real_exp_sub_one_sub_le (x : ℝ) : |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp |x| := by
  simpa [normedExp, Real.norm_eq_abs, sq_abs, Real.exp_eq_exp_ℝ] using
    norm_normedExp_sub_one_sub_le x

private lemma normedExp_hasSum_entry {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℝ) (i j : J) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • A ^ n) i j) (normedExp A i j) := by
  let g : Matrix J J ℝ →+ ℝ :=
    { toFun := fun B ↦ B i j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hg : Continuous g := Metric.continuous_iff.mpr fun B ε hε ↦ ⟨ε, hε, fun C hCB ↦ by
    have hle : |C i j - B i j| ≤ ‖C - B‖ := by
      simpa [Real.norm_eq_abs, Matrix.sub_apply] using
        Matrix.norm_apply_le_linfty_opNorm (C - B) i j
    exact hle.trans_lt (by simpa [dist_eq_norm] using hCB)⟩
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map g hg

private lemma normedExp_eq_exp {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℝ) :
    normedExp A = NormedSpace.exp A := by
  let ofAdd : (J → J → ℝ) →+ Matrix J J ℝ :=
    { toFun := Matrix.of, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hof : Continuous ofAdd :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hhas : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • A ^ n) (normedExp A) :=
    (Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ normedExp_hasSum_entry A i j).map ofAdd hof
  rw [NormedSpace.exp_eq_tsum ℝ]
  exact hhas.tsum_eq.symm

private lemma colSumNorm_eq_linfty_norm_transpose {J : Type*} [Fintype J]
    (A : Matrix J J ℝ) : colSumNorm A = ‖Aᵀ‖ := by
  rw [colSumNorm, Matrix.linfty_opNorm_def]
  congr 1

private lemma colSumNorm_add {J : Type*} [Fintype J] (A B : Matrix J J ℝ) :
    colSumNorm (A + B) ≤ colSumNorm A + colSumNorm B := by
  simpa [colSumNorm_eq_linfty_norm_transpose, Matrix.transpose_add] using norm_add_le Aᵀ Bᵀ

private lemma colSumNorm_sum_le {ι J : Type*} [Fintype J]
    (s : Finset ι) (g : ι → Matrix J J ℝ) :
    colSumNorm (∑ i ∈ s, g i) ≤ ∑ i ∈ s, colSumNorm (g i) := by
  simpa [colSumNorm_eq_linfty_norm_transpose, Matrix.transpose_sum] using
    norm_sum_le s fun i ↦ (g i)ᵀ

private lemma colSumNorm_sub {J : Type*} [Fintype J] (A B : Matrix J J ℝ) :
    colSumNorm (A - B) ≤ colSumNorm A + colSumNorm B := by
  simpa [colSumNorm_eq_linfty_norm_transpose, Matrix.transpose_sub] using norm_sub_le Aᵀ Bᵀ

private lemma colSumNorm_smul {J : Type*} [Fintype J]
    (c : ℝ) (A : Matrix J J ℝ) : colSumNorm (c • A) = |c| * colSumNorm A := by
  simp [colSumNorm_eq_linfty_norm_transpose, Matrix.transpose_smul, norm_smul]

private lemma colSumNorm_mul {J : Type*} [Fintype J] (A B : Matrix J J ℝ) :
    colSumNorm (A * B) ≤ colSumNorm A * colSumNorm B := by
  simp only [colSumNorm_eq_linfty_norm_transpose, Matrix.transpose_mul]
  exact (norm_mul_le Bᵀ Aᵀ).trans_eq (mul_comm _ _)

private lemma colSumNorm_one {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] :
    colSumNorm (1 : Matrix J J ℝ) = 1 := by
  simp only [colSumNorm_eq_linfty_norm_transpose, Matrix.transpose_one, Matrix.linfty_opNorm_def]
  have hrow : ∀ i : J, (∑ j : J, ‖(1 : Matrix J J ℝ) i j‖₊) = 1 := fun i ↦ by
    have h1 : ∀ j ∈ Finset.univ, ‖(1 : Matrix J J ℝ) i j‖₊ = if i = j then (1 : ℝ≥0) else 0 :=
      fun j _ ↦ by by_cases hj : i = j <;> simp [Matrix.one_apply, hj]
    rw [Finset.sum_congr rfl h1]
    simp
  simp only [hrow, Finset.sup_const Finset.univ_nonempty (1 : ℝ≥0), NNReal.coe_one]

private lemma colSumNorm_pow {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℝ) (m : ℕ) : colSumNorm (A ^ m) ≤ colSumNorm A ^ m := by
  by_cases hm : m = 0
  · subst hm
    rw [pow_zero, pow_zero]
    by_cases hJ : Nonempty J
    · exact colSumNorm_one.le
    · have h0 : (1 : Matrix J J ℝ) = 0 := by ext i; exact False.elim (hJ ⟨i⟩)
      rw [h0, colSumNorm_zero]
      exact zero_le_one
  · simp only [colSumNorm_eq_linfty_norm_transpose, Matrix.transpose_pow]
    exact norm_pow_le' Aᵀ (Nat.pos_of_ne_zero hm)

private lemma colSumNorm_eq_one_of_colStochastic {J : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J] {M : Matrix J J ℝ} (hM : M ∈ Matrix.colStochastic ℝ J) :
    colSumNorm M = 1 := by
  simp only [colSumNorm_eq_linfty_norm_transpose, Matrix.linfty_opNorm_def]
  have hrow : ∀ j : J, (∑ i : J, ‖Mᵀ j i‖₊) = 1 := by
    intro j
    apply NNReal.coe_injective
    have hsum : ∑ i : J, |M i j| = 1 := by
      calc
        ∑ i : J, |M i j| = ∑ i : J, M i j :=
          Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (Matrix.nonneg_of_mem_colStochastic hM)
        _ = 1 := Matrix.sum_col_of_mem_colStochastic hM j
    push_cast
    simpa [Matrix.transpose_apply, Real.norm_eq_abs] using hsum
  simp only [hrow, Finset.sup_const Finset.univ_nonempty (1 : ℝ≥0), NNReal.coe_one]

private lemma colSumNorm_vecMulVec_one {J : Type*} [Fintype J] [Nonempty J]
    (v : J → ℝ) : colSumNorm (Matrix.vecMulVec v (1 : J → ℝ)) = ∑ i, |v i| := by
  simp only [colSumNorm_eq_linfty_norm_transpose, Matrix.transpose_vecMulVec,
    Matrix.linfty_opNorm_def]
  have hrow : ∀ j : J, (∑ i : J, ‖Matrix.vecMulVec (1 : J → ℝ) v j i‖₊) =
      ∑ i : J, ‖v i‖₊ := fun j ↦
    Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.vecMulVec_apply]
  simp only [hrow, Finset.sup_const Finset.univ_nonempty]; push_cast; simp [Real.norm_eq_abs]

private lemma entry_abs_le_colSumNorm {J : Type*} [Fintype J]
    (A : Matrix J J ℝ) (i j : J) : |A i j| ≤ colSumNorm A := by
  simpa [colSumNorm_eq_linfty_norm_transpose, Matrix.transpose_apply, Real.norm_eq_abs] using
    Matrix.norm_apply_le_linfty_opNorm Aᵀ j i

private lemma colSumNorm_exp_le {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℝ) :
    colSumNorm (NormedSpace.exp A) ≤ Real.exp (colSumNorm A) := by
  have hone : ‖(1 : Matrix J J ℝ)‖ ≤ 1 := by
    by_cases hJ : Nonempty J
    · have h1 := (colSumNorm_one (J := J)).le
      rwa [colSumNorm_eq_linfty_norm_transpose, Matrix.transpose_one] at h1
    · have h0 : (1 : Matrix J J ℝ) = 0 := by ext i; exact False.elim (hJ ⟨i⟩)
      rw [h0, norm_zero]
      exact zero_le_one
  rw [← Matrix.transpose_transpose (NormedSpace.exp A), ← Matrix.exp_transpose,
    ← normedExp_eq_exp Aᵀ]
  simpa only [colSumNorm_eq_linfty_norm_transpose, Matrix.transpose_transpose] using
    norm_normedExp_le hone Aᵀ

private lemma colSumNorm_exp_sub_one_le {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℝ) :
    colSumNorm (NormedSpace.exp A - 1) ≤ colSumNorm A * Real.exp (colSumNorm A) := by
  have ht : (NormedSpace.exp A - 1)ᵀ = normedExp Aᵀ - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, ← Matrix.exp_transpose, normedExp_eq_exp]
  rw [colSumNorm_eq_linfty_norm_transpose, colSumNorm_eq_linfty_norm_transpose A, ht]
  exact norm_normedExp_sub_one_le Aᵀ

private lemma colSumNorm_exp_sub_one_sub_le {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℝ) :
    colSumNorm (NormedSpace.exp A - 1 - A) ≤ colSumNorm A ^ 2 * Real.exp (colSumNorm A) := by
  have ht : (NormedSpace.exp A - 1 - A)ᵀ = normedExp Aᵀ - 1 - Aᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_one, ← Matrix.exp_transpose,
      normedExp_eq_exp]
  rw [colSumNorm_eq_linfty_norm_transpose, colSumNorm_eq_linfty_norm_transpose A, ht]
  exact norm_normedExp_sub_one_sub_le Aᵀ

end OperatorNormBridge

section ColSumNorm

private lemma matrix_exp_real_smul_one {J : Type*} [Fintype J] [DecidableEq J] (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix J J ℝ)) = Real.exp c • (1 : Matrix J J ℝ) := by
  have hterm : ∀ n : ℕ, (n.factorial : ℝ)⁻¹ • (c • (1 : Matrix J J ℝ)) ^ n =
      ((n.factorial : ℝ)⁻¹ * c ^ n) • (1 : Matrix J J ℝ) := fun n ↦ by
    rw [smul_pow, one_pow, smul_smul]
  have hsum_r : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * c ^ n) (Real.exp c) := by
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c
  have hsum_m : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (c • (1 : Matrix J J ℝ)) ^ n)
      (Real.exp c • (1 : Matrix J J ℝ)) := by
    simpa only [← hterm] using hsum_r.smul_const (1 : Matrix J J ℝ)
  rw [NormedSpace.exp_eq_tsum ℝ]
  exact hsum_m.tsum_eq

private lemma colSumNorm_mul_pow_le_one {J : Type*} [Fintype J] [DecidableEq J]
    {A B : Matrix J J ℝ} (hA : colSumNorm A ≤ 1) (hB : colSumNorm B ≤ 1) (m : ℕ) :
    colSumNorm ((A * B) ^ m) ≤ 1 :=
  (colSumNorm_pow _ m).trans ((pow_le_pow_left₀ (colSumNorm_nonneg _)
    ((colSumNorm_mul _ _).trans ((mul_le_mul hA hB (colSumNorm_nonneg _) zero_le_one).trans_eq
      (one_mul 1))) m).trans_eq (one_pow m))

private lemma colSumNorm_perronRankOneProj {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {M : Matrix J J ℝ} (hM : IsPrimitiveProbMatrix M) : colSumNorm (perronRankOneProj M) = 1 := by
  rw [perronRankOneProj_def, colSumNorm_vecMulVec_one,
    Finset.sum_congr rfl fun i _ ↦ abs_of_pos (hM.perronProbVec_pos i), hM.sum_perronProbVec]

private lemma abs_dotProduct_one_mulVec_le {J : Type*} [Fintype J]
    (A : Matrix J J ℝ) (v : J → ℝ) :
    |(1 : J → ℝ) ⬝ᵥ (A *ᵥ v)| ≤ colSumNorm A * ∑ j, |v j| := by
  have hrow : ∀ j : J, ∑ i : J, |A i j| ≤ colSumNorm A := by
    intro j
    have hle : ((∑ i : J, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ colSumNorm A := by
      rw [colSumNorm_eq_nnreal_sup]
      exact_mod_cast Finset.le_sup (f := fun r : J ↦ ∑ i : J, ‖A i r‖₊) (Finset.mem_univ j)
    simpa [Real.norm_eq_abs] using hle
  calc
    |(1 : J → ℝ) ⬝ᵥ (A *ᵥ v)| = |∑ j : J, (∑ i : J, A i j) * v j| := by
      congr 1; simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
    _ ≤ ∑ j : J, |(∑ i : J, A i j) * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : J, |∑ i : J, A i j| * |v j| := by simp only [abs_mul]
    _ ≤ ∑ j : J, colSumNorm A * |v j| := Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (hrow j)) (abs_nonneg _)
    _ = colSumNorm A * ∑ j : J, |v j| := (Finset.mul_sum _ _ _).symm

private lemma tendstoUniformlyOn_of_colSumNorm_lt
    {I J : Type*} [Fintype J]
    (F : ℕ → (I → ℝ) → Matrix J J ℝ) (f : (I → ℝ) → Matrix J J ℝ) (K : Set (I → ℝ))
    (hlim : ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ K, colSumNorm (F k Y - f Y) < ε) :
    TendstoUniformlyOn F f atTop K := by
  rw [tendstoUniformlyOn_iff_tendsto, Matrix.uniformity]
  simp only [tendsto_iInf, tendsto_comap_iff, Function.comp_def]
  intro i j
  refine (tendstoUniformlyOn_iff_tendsto (F := fun k Y ↦ F k Y i j)
    (f := fun Y ↦ f Y i j)).mp ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim ε hε] with k hk Y hY
  rw [dist_comm, Real.dist_eq]
  exact (entry_abs_le_colSumNorm (F k Y - f Y) i j).trans_lt (hk Y hY)

private lemma perronRankOneProj_mul_mul_perronRankOneProj {J : Type*} [Fintype J]
    (v : J → ℝ) (A : Matrix J J ℝ) :
    Matrix.vecMulVec v (1 : J → ℝ) * A * Matrix.vecMulVec v (1 : J → ℝ) =
      ((1 : J → ℝ) ⬝ᵥ (A *ᵥ v)) • Matrix.vecMulVec v (1 : J → ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.one_apply, mul_one, one_mul,
    Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma pow_eq_perronProj_add_pow_sub {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {M : Matrix J J ℝ} (hM : IsPrimitiveProbMatrix M) {m : ℕ} (hm : 1 ≤ m) :
    M ^ m = perronRankOneProj M + (M - perronRankOneProj M) ^ m := by
  set P := perronRankOneProj M; set E := M - P
  have hEP : E * P = 0 := by
    simp [E, P, sub_mul, hM.mul_perronRankOneProj, hM.perronRankOneProj_mul_self]
  have hPE : P * E = 0 := by
    simp [E, P, mul_sub, hM.perronRankOneProj_mul, hM.perronRankOneProj_mul_self]
  induction m, hm using Nat.le_induction with
  | base => simp [E]
  | succ k hk ih =>
    have hEkP : E ^ k * P = 0 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [pow_succ, mul_assoc, hEP, mul_zero]
    calc
      M ^ (k + 1) = (P + E ^ k) * (P + E) := by rw [pow_succ, ih]; simp [E]
      _ = P * P + P * E + (E ^ k * P + E ^ k * E) := by noncomm_ring
      _ = P + E ^ (k + 1) := by
        rw [hM.perronRankOneProj_mul_self, hPE, hEkP, add_zero, zero_add, ← pow_succ]

private lemma tendsto_colSumNorm_pow_sub_zero {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {M : Matrix J J ℝ} (hM : IsPrimitiveProbMatrix M) :
    Tendsto (fun m : ℕ ↦ colSumNorm ((M - perronRankOneProj M) ^ m)) atTop (𝓝 0) := by
  have hsub : Tendsto (fun m : ℕ ↦ M ^ m - perronRankOneProj M) atTop (𝓝 0) := by
    simpa using hM.tendsto_pow_perronRankOneProj.sub (tendsto_const_nhds (x := perronRankOneProj M))
  have hlim : Tendsto (fun m : ℕ ↦ colSumNorm (M ^ m - perronRankOneProj M)) atTop
      (𝓝 (colSumNorm (0 : Matrix J J ℝ))) :=
    (continuous_colSumNorm.tendsto 0).comp hsub
  rw [colSumNorm_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [pow_eq_perronProj_add_pow_sub hM hm, add_sub_cancel_left]

private lemma linear_recurrence_unroll {R : Type*} [Ring R] (E : R) (Z F : ℕ → R)
    (hrec : ∀ m, Z (m + 1) = E * Z m + F m) (m : ℕ) :
    Z m = E ^ m * Z 0 + ∑ j ∈ Finset.range m, E ^ (m - 1 - j) * F j := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsum : (∑ j ∈ Finset.range k, E * (E ^ (k - 1 - j) * F j)) =
        ∑ j ∈ Finset.range k, E ^ (k - j) * F j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [← mul_assoc, ← pow_succ', show k - j = (k - 1 - j) + 1 by omega]
    rw [hrec, ih, mul_add, ← mul_assoc, ← pow_succ', Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, one_mul, Finset.mul_sum, hsum, add_assoc]

private lemma scalar_recurrence_unroll {R M' : Type*} [CommRing R] [AddCommGroup M']
    [Module R M'] (a : R) (P G : ℕ → M') (hrec : ∀ m, P (m + 1) = a • P m + G m) (m : ℕ) :
    P m = a ^ m • P 0 + ∑ j ∈ Finset.range m, a ^ (m - 1 - j) • G j := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsum : (∑ j ∈ Finset.range k, a • (a ^ (k - 1 - j) • G j)) =
        ∑ j ∈ Finset.range k, a ^ (k - j) • G j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [smul_smul, mul_comm a, ← pow_succ, show k - j = (k - 1 - j) + 1 by omega]
    rw [hrec, ih, smul_add, smul_smul, mul_comm a, ← pow_succ, Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul, Finset.smul_sum, hsum, add_assoc]

private lemma noncomm_pow_sub_pow_eq_sum {R : Type*} [Ring R] (A B : R) (k : ℕ) :
    A ^ k - B ^ k = ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * (A - B) * B ^ j := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsum : (∑ j ∈ Finset.range m, A ^ (m - j) * (A - B) * B ^ j) =
        A * ∑ j ∈ Finset.range m, A ^ (m - 1 - j) * (A - B) * B ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm' : j < m := Finset.mem_range.mp hj
      rw [show m - j = (m - 1 - j) + 1 by omega]
      simp only [pow_succ', mul_assoc]
    rw [hsum, ← ih, pow_succ', pow_succ']; noncomm_ring

private lemma colSumNorm_pow_sub_bound {J : Type*} [Fintype J] [DecidableEq J]
    {E : Matrix J J ℝ} {L : ℕ} (hL_pos : 0 < L) (hEL : colSumNorm (E ^ L) ≤ 1 / 2)
    {CE : ℝ} (_hCE_nn : 0 ≤ CE) (hEr : ∀ r < L, colSumNorm (E ^ r) ≤ CE) (m : ℕ) :
    colSumNorm (E ^ m) ≤ CE * ((1 / 2 : ℝ) ^ (m / L)) := by
  calc
    colSumNorm (E ^ m) = colSumNorm ((E ^ L) ^ (m / L) * E ^ (m % L)) := by
      conv_lhs => rw [← Nat.div_add_mod m L, pow_add, pow_mul]
    _ ≤ colSumNorm (E ^ L) ^ (m / L) * colSumNorm (E ^ (m % L)) :=
      (colSumNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (colSumNorm_pow _ _) (colSumNorm_nonneg _))
    _ ≤ (1 / 2 : ℝ) ^ (m / L) * CE :=
      mul_le_mul (pow_le_pow_left₀ (colSumNorm_nonneg _) hEL _)
        (hEr (m % L) (Nat.mod_lt m hL_pos)) (colSumNorm_nonneg _) (by positivity)
    _ = CE * ((1 / 2 : ℝ) ^ (m / L)) := mul_comm _ _

private lemma sum_colSumNorm_pow_sub_bound {J : Type*} [Fintype J] [DecidableEq J]
    {E : Matrix J J ℝ} {L : ℕ} (hL_pos : 0 < L) (hEL : colSumNorm (E ^ L) ≤ 1 / 2)
    {CE : ℝ} (hCE_nn : 0 ≤ CE) (hEr : ∀ r < L, colSumNorm (E ^ r) ≤ CE) (N : ℕ) :
    ∑ r ∈ Finset.range N, colSumNorm (E ^ r) ≤ 2 * (L : ℝ) * CE := by
  have hle : ∑ r ∈ Finset.range N, colSumNorm (E ^ r) ≤
      ∑ r ∈ Finset.range (L * (N / L + 1)), CE * ((1 / 2 : ℝ) ^ (r / L)) :=
    (Finset.sum_le_sum fun r _ ↦ colSumNorm_pow_sub_bound hL_pos hEL hCE_nn hEr r).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.lt_mul_div_succ N hL_pos).le) (fun _ _ _ ↦ by positivity))
  have hgroup : ∀ M' : ℕ,
      (∑ r ∈ Finset.range (L * M'), CE * ((1 / 2 : ℝ) ^ (r / L))) =
        (L : ℝ) * CE * ∑ q ∈ Finset.range M', (1 / 2 : ℝ) ^ q := by
    intro M'; induction M' with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hblk : ∀ i ∈ Finset.range L,
          CE * ((1 / 2 : ℝ) ^ ((L * q + i) / L)) = CE * ((1 / 2 : ℝ) ^ q) := fun i hi ↦ by
        rw [Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (Finset.mem_range.mp hi), add_zero]
      rw [Finset.sum_congr rfl hblk, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hgeom : (∑ q ∈ Finset.range (N / L + 1), (1 / 2 : ℝ) ^ q) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (N / L + 1) := by positivity
    have heq : ((1 / 2 : ℝ) ^ (N / L + 1) - 1) / (1 / 2 - 1) =
        2 - 2 * (1 / 2 : ℝ) ^ (N / L + 1) := by ring
    linarith
  exact (hle.trans_eq (hgroup (N / L + 1))).trans
    ((mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring))

private lemma abs_exp_approx_pow_bound {α β CS C2 : ℝ} {k : ℕ}
    (hk_pos : (0 : ℝ) < (k : ℝ)) (hCS_nn : 0 ≤ CS) (hC2_nn : 0 ≤ C2)
    (hα_abs : |α| ≤ 1) (hβ_abs : |β| ≤ CS)
    (hα_sub : |α - Real.exp (β / (k : ℝ))| ≤ 2 * C2 / (k : ℝ) ^ 2) :
    |α ^ k - Real.exp β| ≤ 2 * C2 * Real.exp CS / (k : ℝ) := by
  have hexp_pow : (Real.exp (β / (k : ℝ))) ^ k = Real.exp β := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hk_pos.ne']
  rw [← hexp_pow, noncomm_pow_sub_pow_eq_sum]
  calc
    |∑ j ∈ Finset.range k, α ^ (k - 1 - j) * (α - Real.exp (β / (k : ℝ))) *
        (Real.exp (β / (k : ℝ))) ^ j|
        ≤ ∑ j ∈ Finset.range k, (2 * C2 / (k : ℝ) ^ 2) * Real.exp CS := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
          rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (Real.exp_pos _)]
          have h2 : Real.exp (β / (k : ℝ)) ^ j ≤ Real.exp CS := by
            rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
            exact ((mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right ((le_abs_self β).trans hβ_abs) hk_pos.le)
              (Nat.cast_nonneg _)).trans_eq (by ring)).trans
              ((mul_le_mul_of_nonneg_right ((div_le_one hk_pos).mpr
                (Nat.cast_le.mpr (Finset.mem_range.mp hj).le)) hCS_nn).trans_eq (one_mul CS))
          exact (mul_le_mul (mul_le_mul (pow_le_one₀ (abs_nonneg _) hα_abs) hα_sub
            (abs_nonneg _) zero_le_one) h2 (pow_nonneg (Real.exp_nonneg _) _)
            (by positivity)).trans_eq (by rw [one_mul])
    _ = 2 * C2 * Real.exp CS / (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hk_pos.ne']

private lemma colSumNorm_transverse_bound {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {MY Sk : Matrix J J ℝ} (hMY : IsPrimitiveProbMatrix MY) (hSk : colSumNorm Sk ≤ 1)
    {L k : ℕ} (hL_pos : 0 < L) (_hk1 : 1 ≤ k)
    (hEL : colSumNorm ((MY - perronRankOneProj MY) ^ L) ≤ 1 / 2)
    {CE C1 : ℝ} (hCE_nn : 0 ≤ CE) (_hC1_nn : 0 ≤ C1)
    (hEr : ∀ r < L, colSumNorm ((MY - perronRankOneProj MY) ^ r) ≤ CE)
    (hΔk : colSumNorm (Sk - 1) ≤ C1 / (k : ℝ)) (m : ℕ) :
    colSumNorm ((1 - perronRankOneProj MY) * (MY * Sk) ^ m) ≤
      2 * colSumNorm ((MY - perronRankOneProj MY) ^ m) + 8 * (L : ℝ) * CE * C1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_col : colSumNorm MY = 1 := colSumNorm_eq_one_of_colStochastic hMY.colStochastic
  have hP_col : colSumNorm (perronRankOneProj MY) = 1 := colSumNorm_perronRankOneProj hMY
  have hE_col : colSumNorm (MY - perronRankOneProj MY) ≤ 2 :=
    (colSumNorm_sub _ _).trans (by linarith)
  have h1P_col : colSumNorm (1 - perronRankOneProj MY) ≤ 2 :=
    (colSumNorm_sub _ _).trans (by rw [colSumNorm_one, hP_col]; norm_num)
  have hEP : (MY - perronRankOneProj MY) * perronRankOneProj MY = 0 := by
    simp [sub_mul, hMY.mul_perronRankOneProj, hMY.perronRankOneProj_mul_self]
  let Z : ℕ → Matrix J J ℝ := fun r ↦ (1 - perronRankOneProj MY) * (MY * Sk) ^ r
  let F : ℕ → Matrix J J ℝ := fun r ↦
    (MY - perronRankOneProj MY) * (1 - perronRankOneProj MY) * (Sk - 1) * (MY * Sk) ^ r
  have hZ_rec : ∀ r, Z (r + 1) = (MY - perronRankOneProj MY) * Z r + F r := by
    intro r
    have h1PM : (1 - perronRankOneProj MY) * MY = MY - perronRankOneProj MY := by
      simp [sub_mul, hMY.perronRankOneProj_mul]
    have hE1P : (MY - perronRankOneProj MY) * (1 - perronRankOneProj MY) =
        MY - perronRankOneProj MY := by simp [mul_sub, hEP]
    dsimp only [Z, F]
    calc
      (1 - perronRankOneProj MY) * (MY * Sk) ^ (r + 1)
          = ((1 - perronRankOneProj MY) * MY) * (Sk * (MY * Sk) ^ r) := by
            rw [pow_succ']; noncomm_ring
      _ = (MY - perronRankOneProj MY) * (Sk * (MY * Sk) ^ r) := by rw [h1PM]
      _ = (MY - perronRankOneProj MY) * (MY * Sk) ^ r +
            (MY - perronRankOneProj MY) * (Sk - 1) * (MY * Sk) ^ r := by noncomm_ring
      _ = (MY - perronRankOneProj MY) * ((1 - perronRankOneProj MY) * (MY * Sk) ^ r) +
            (MY - perronRankOneProj MY) * (1 - perronRankOneProj MY) * (Sk - 1) *
              (MY * Sk) ^ r := by
            have hA : (MY - perronRankOneProj MY) *
                ((1 - perronRankOneProj MY) * (MY * Sk) ^ r) =
                (MY - perronRankOneProj MY) * (MY * Sk) ^ r := by
              rw [← mul_assoc, hE1P]
            have hB : (MY - perronRankOneProj MY) * (1 - perronRankOneProj MY) * (Sk - 1) *
                (MY * Sk) ^ r =
                (MY - perronRankOneProj MY) * (Sk - 1) * (MY * Sk) ^ r := by
              rw [hE1P]
            rw [hA, hB]
  have hF_col : ∀ r, colSumNorm (F r) ≤ 4 * C1 / (k : ℝ) := fun r ↦
    ((colSumNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      ((colSumNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
        (colSumNorm_mul _ _) (colSumNorm_nonneg _))) (colSumNorm_nonneg _))).trans
      ((mul_le_mul (mul_le_mul (mul_le_mul hE_col h1P_col (colSumNorm_nonneg _) zero_le_two)
        hΔk (colSumNorm_nonneg _) (by positivity))
        (colSumNorm_mul_pow_le_one hM_col.le hSk r) (colSumNorm_nonneg _) (by positivity)).trans_eq
        (by ring))
  change colSumNorm (Z m) ≤ _
  rw [linear_recurrence_unroll (MY - perronRankOneProj MY) Z F hZ_rec m]
  have hsumF : colSumNorm (∑ j ∈ Finset.range m,
      (MY - perronRankOneProj MY) ^ (m - 1 - j) * F j) ≤ 8 * (L : ℝ) * CE * C1 / (k : ℝ) := by
    calc
      colSumNorm (∑ j ∈ Finset.range m, (MY - perronRankOneProj MY) ^ (m - 1 - j) * F j)
          ≤ (∑ r ∈ Finset.range m, colSumNorm ((MY - perronRankOneProj MY) ^ r)) *
              (4 * C1 / (k : ℝ)) := by
            refine (colSumNorm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
              (colSumNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_left (hF_col j) (colSumNorm_nonneg _))).trans_eq ?_)
            rw [← Finset.sum_mul]; congr 1
            exact Finset.sum_range_reflect (fun r ↦ colSumNorm ((MY - perronRankOneProj MY) ^ r)) m
      _ ≤ (2 * (L : ℝ) * CE) * (4 * C1 / (k : ℝ)) := mul_le_mul_of_nonneg_right
            (sum_colSumNorm_pow_sub_bound hL_pos hEL hCE_nn hEr m) (by positivity)
      _ = 8 * (L : ℝ) * CE * C1 / (k : ℝ) := by ring
  exact (colSumNorm_add _ _).trans ((add_le_add ((colSumNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_left (by simpa [Z] using h1P_col) (colSumNorm_nonneg _))) hsumF).trans_eq
    (by ring))

private lemma perron_part_recurrence_id {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {MY Sk : Matrix J J ℝ} (hMY : IsPrimitiveProbMatrix MY) (k : ℕ) :
    perronRankOneProj MY * (MY * Sk) ^ k -
        (((1 : J → ℝ) ⬝ᵥ (Sk *ᵥ perronProbVec MY)) ^ k) • perronRankOneProj MY =
      ∑ j ∈ Finset.range k, (((1 : J → ℝ) ⬝ᵥ (Sk *ᵥ perronProbVec MY)) ^ (k - 1 - j)) •
        (perronRankOneProj MY * (Sk - 1) * ((1 - perronRankOneProj MY) * (MY * Sk) ^ j)) := by
  let P := perronRankOneProj MY
  let Z : ℕ → Matrix J J ℝ := fun m ↦ (1 - P) * (MY * Sk) ^ m
  let Pm : ℕ → Matrix J J ℝ := fun m ↦ P * (MY * Sk) ^ m
  let Gm : ℕ → Matrix J J ℝ := fun m ↦ P * (Sk - 1) * Z m
  let αk : ℝ := (1 : J → ℝ) ⬝ᵥ (Sk *ᵥ perronProbVec MY)
  have hPSP : P * Sk * P = αk • P := by
    dsimp only [P, αk]; rw [perronRankOneProj_def, perronRankOneProj_mul_mul_perronRankOneProj]
  have hP_rec : ∀ m, Pm (m + 1) = αk • Pm m + Gm m := by
    intro m
    have hPZ : P * Z m = 0 := by
      simp [Z, P, ← mul_assoc, mul_sub, hMY.perronRankOneProj_mul_self]
    calc
      Pm (m + 1) = (P * MY) * (Sk * (MY * Sk) ^ m) := by simp only [Pm, pow_succ', mul_assoc]
      _ = P * Sk * (Pm m + Z m) := by
        rw [hMY.perronRankOneProj_mul, show Pm m + Z m = (MY * Sk) ^ m by simp [Pm, Z, ← add_mul],
          mul_assoc]
      _ = (P * Sk * P) * (MY * Sk) ^ m + P * (1 + (Sk - 1)) * Z m := by
        simp only [Pm, mul_add, mul_assoc, add_sub_cancel]
      _ = αk • Pm m + Gm m := by
        rw [hPSP]; simp only [Gm, Pm, mul_add, add_mul, mul_one, hPZ, zero_add, Matrix.smul_mul]
  change Pm k - αk ^ k • P = _
  rw [scalar_recurrence_unroll αk Pm Gm hP_rec k, show Pm 0 = P by simp [Pm], add_sub_cancel_left]

private lemma colSumNorm_perron_part_bound {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {MY Sk : Matrix J J ℝ} (hMY : IsPrimitiveProbMatrix MY) (hSk : colSumNorm Sk ≤ 1)
    {L k : ℕ} (hL_pos : 0 < L) (hk1 : 1 ≤ k)
    (hEL : colSumNorm ((MY - perronRankOneProj MY) ^ L) ≤ 1 / 2)
    {CE C1 : ℝ} (hCE_nn : 0 ≤ CE) (hC1_nn : 0 ≤ C1)
    (hEr : ∀ r < L, colSumNorm ((MY - perronRankOneProj MY) ^ r) ≤ CE)
    (hΔk : colSumNorm (Sk - 1) ≤ C1 / (k : ℝ)) :
    colSumNorm (perronRankOneProj MY * (MY * Sk) ^ k -
      (((1 : J → ℝ) ⬝ᵥ (Sk *ᵥ perronProbVec MY)) ^ k) • perronRankOneProj MY) ≤
      C1 * (4 * (L : ℝ) * CE + 8 * (L : ℝ) * CE * C1) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_col : colSumNorm (perronRankOneProj MY) = 1 := colSumNorm_perronRankOneProj hMY
  let P := perronRankOneProj MY
  let Z : ℕ → Matrix J J ℝ := fun m ↦ (1 - P) * (MY * Sk) ^ m
  let αk : ℝ := (1 : J → ℝ) ⬝ᵥ (Sk *ᵥ perronProbVec MY)
  have hsum_v : ∑ j : J, |perronProbVec MY j| = 1 := by
    rw [Finset.sum_congr rfl fun j _ ↦ abs_of_pos (hMY.perronProbVec_pos j), hMY.sum_perronProbVec]
  have hαk_abs : |αk| ≤ 1 :=
    (abs_dotProduct_one_mulVec_le Sk _).trans (by rw [hsum_v, mul_one]; exact hSk)
  have hZ_term : ∀ j : ℕ, colSumNorm (Z j) ≤
      2 * colSumNorm ((MY - P) ^ j) + 8 * (L : ℝ) * CE * C1 / (k : ℝ) :=
    fun j ↦ colSumNorm_transverse_bound hMY hSk hL_pos hk1 hEL hCE_nn hC1_nn hEr hΔk j
  have hZsum : ∑ j ∈ Finset.range k, colSumNorm (Z j) ≤
      4 * (L : ℝ) * CE + 8 * (L : ℝ) * CE * C1 := by
    have hsum1 : ∑ j ∈ Finset.range k, colSumNorm (Z j) ≤
        2 * (∑ j ∈ Finset.range k, colSumNorm ((MY - P) ^ j)) +
          (k : ℝ) * (8 * (L : ℝ) * CE * C1 / (k : ℝ)) := by
      refine (Finset.sum_le_sum fun j _ ↦ hZ_term j).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    have hsum2 : ∑ j ∈ Finset.range k, colSumNorm ((MY - P) ^ j) ≤
        2 * (L : ℝ) * CE := sum_colSumNorm_pow_sub_bound hL_pos hEL hCE_nn hEr k
    rw [mul_div_cancel₀ _ hk_pos.ne'] at hsum1
    linarith
  rw [perron_part_recurrence_id hMY k]
  calc
    colSumNorm (∑ j ∈ Finset.range k, αk ^ (k - 1 - j) • (P * (Sk - 1) * Z j))
        ≤ ∑ j ∈ Finset.range k, (C1 / (k : ℝ)) * colSumNorm (Z j) := by
          refine (colSumNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [colSumNorm_smul, abs_pow]
          have hGm : colSumNorm (P * (Sk - 1) * Z j) ≤ (C1 / (k : ℝ)) * colSumNorm (Z j) :=
            (colSumNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              ((colSumNorm_mul _ _).trans (by rw [hP_col, one_mul]; exact hΔk))
              (colSumNorm_nonneg _))
          exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hαk_abs)
            (colSumNorm_nonneg _)).trans ((one_mul _).trans_le hGm)
    _ ≤ C1 * (4 * (L : ℝ) * CE + 8 * (L : ℝ) * CE * C1) / (k : ℝ) := by
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left hZsum (by positivity)).trans_eq (by ring)

private lemma colSumNorm_mul_exp_sub_le {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {MY S'Y : Matrix J J ℝ} (hMY : IsPrimitiveProbMatrix MY)
    {L : ℕ} (hL_pos : 0 < L) (hEL : colSumNorm ((MY - perronRankOneProj MY) ^ L) ≤ 1 / 2)
    {CE CS : ℝ} (hCE_ge : 1 ≤ CE) (hCS_nn : 0 ≤ CS)
    (hEr : ∀ r < L, colSumNorm ((MY - perronRankOneProj MY) ^ r) ≤ CE)
    (hS' : colSumNorm S'Y ≤ CS) {k : ℕ} (hk1 : 1 ≤ k)
    (hSk : colSumNorm (NormedSpace.exp (((k : ℝ)⁻¹) • S'Y)) ≤ 1) :
    colSumNorm ((MY * NormedSpace.exp (((k : ℝ)⁻¹) • S'Y)) ^ k - perronLimitMat MY S'Y) ≤
      ((2 * (L : ℝ) * CE + 8 * (L : ℝ) * CE * (CS * Real.exp CS)) +
        (CS * Real.exp CS) * (4 * (L : ℝ) * CE + 8 * (L : ℝ) * CE * (CS * Real.exp CS)) +
        2 * (CS ^ 2 * Real.exp CS) * Real.exp CS) / (k : ℝ) := by
  let C1 : ℝ := CS * Real.exp CS
  let C2 : ℝ := CS ^ 2 * Real.exp CS
  have hCE_nn : 0 ≤ CE := zero_le_one.trans hCE_ge
  have hC1_nn : 0 ≤ C1 := by positivity
  have hC2_nn : 0 ≤ C2 := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  let Sk := NormedSpace.exp (((k : ℝ)⁻¹) • S'Y)
  have hCSk_le : colSumNorm (((k : ℝ)⁻¹) • S'Y) ≤ CS := by
    rw [colSumNorm_smul, abs_of_pos (inv_pos.mpr hk_pos)]
    exact (mul_le_mul (inv_le_one_of_one_le₀ hk_ge_one) hS'
      (colSumNorm_nonneg _) zero_le_one).trans_eq (one_mul CS)
  have hk_S' : colSumNorm (((k : ℝ)⁻¹) • S'Y) ≤ CS / (k : ℝ) := by
    rw [colSumNorm_smul, abs_of_pos (inv_pos.mpr hk_pos), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hS' (inv_nonneg.mpr hk_pos.le)
  have hΔk_col : colSumNorm (Sk - 1) ≤ C1 / (k : ℝ) := by
    refine (colSumNorm_exp_sub_one_le _).trans ((mul_le_mul hk_S' (Real.exp_le_exp.mpr hCSk_le)
      (Real.exp_nonneg _) (by positivity)).trans_eq ?_)
    dsimp only [C1]; ring
  have hRk_col : colSumNorm (Sk - 1 - ((k : ℝ)⁻¹) • S'Y) ≤ C2 / (k : ℝ) ^ 2 := by
    refine (colSumNorm_exp_sub_one_sub_le _).trans ((mul_le_mul
      (pow_le_pow_left₀ (colSumNorm_nonneg _) hk_S' 2) (Real.exp_le_exp.mpr hCSk_le)
      (Real.exp_nonneg _) (by positivity)).trans_eq ?_)
    dsimp only [C2]; ring
  have hZk_col : colSumNorm ((1 - perronRankOneProj MY) * (MY * Sk) ^ k) ≤
      (2 * (L : ℝ) * CE + 8 * (L : ℝ) * CE * C1) / (k : ℝ) := by
    have hpow_le : (1 / 2 : ℝ) ^ (k / L) ≤ (L : ℝ) / (k : ℝ) := by
      have hk_mul : k ≤ L * (k / L + 1) := (Nat.lt_mul_div_succ k hL_pos).le
      have hsucc : k / L + 1 ≤ 2 ^ (k / L) := Nat.succ_le_of_lt Nat.lt_two_pow_self
      have hkL : (k : ℝ) ≤ (L : ℝ) * (2 : ℝ) ^ (k / L) := by
        exact_mod_cast hk_mul.trans (Nat.mul_le_mul_left L hsucc)
      rw [one_div, inv_pow, div_eq_mul_inv]
      refine inv_le_of_inv_le₀ (by positivity) ?_; rw [mul_inv, inv_inv]
      exact (mul_le_mul_of_nonneg_left hkL (by positivity)).trans_eq
        (inv_mul_cancel_left₀ (by positivity) _)
    calc
      colSumNorm ((1 - perronRankOneProj MY) * (MY * Sk) ^ k)
          ≤ 2 * (CE * ((1 / 2 : ℝ) ^ (k / L))) + 8 * (L : ℝ) * CE * C1 / (k : ℝ) :=
            (colSumNorm_transverse_bound hMY hSk hL_pos hk1 hEL hCE_nn hC1_nn hEr hΔk_col k).trans
              (by gcongr; exact colSumNorm_pow_sub_bound hL_pos hEL hCE_nn hEr k)
      _ ≤ 2 * (CE * ((L : ℝ) / (k : ℝ))) + 8 * (L : ℝ) * CE * C1 / (k : ℝ) := by gcongr
      _ = (2 * (L : ℝ) * CE + 8 * (L : ℝ) * CE * C1) / (k : ℝ) := by ring
  let αk : ℝ := (1 : J → ℝ) ⬝ᵥ (Sk *ᵥ perronProbVec MY)
  let β : ℝ := ∑ i, ∑ j, S'Y i j * perronProbVec MY j
  have hsum_v : ∑ j : J, |perronProbVec MY j| = 1 := by
    rw [Finset.sum_congr rfl fun j _ ↦ abs_of_pos (hMY.perronProbVec_pos j), hMY.sum_perronProbVec]
  have hβ_eq : β = (1 : J → ℝ) ⬝ᵥ (S'Y *ᵥ perronProbVec MY) := by
    simp [β, dotProduct, Matrix.mulVec]
  have hβ_abs : |β| ≤ CS := by
    rw [hβ_eq]; exact (abs_dotProduct_one_mulVec_le _ _).trans (by rw [hsum_v, mul_one]; exact hS')
  have hα_sub_exp : |αk - Real.exp (β / (k : ℝ))| ≤ 2 * C2 / (k : ℝ) ^ 2 := by
    have hRk_vec : (Sk - 1 - ((k : ℝ)⁻¹) • S'Y) *ᵥ perronProbVec MY =
        Sk *ᵥ perronProbVec MY - perronProbVec MY - ((k : ℝ)⁻¹) • (S'Y *ᵥ perronProbVec MY) := by
      simp [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have hdot_eq : (1 : J → ℝ) ⬝ᵥ ((Sk - 1 - ((k : ℝ)⁻¹) • S'Y) *ᵥ perronProbVec MY) =
        αk - 1 - β / (k : ℝ) := by
      rw [hRk_vec, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hMY.dotProduct_one_perronProbVec, ← hβ_eq]
      dsimp only [αk]
      ring
    have hdecomp : αk - Real.exp (β / (k : ℝ)) =
        (1 : J → ℝ) ⬝ᵥ ((Sk - 1 - ((k : ℝ)⁻¹) • S'Y) *ᵥ perronProbVec MY) -
          (Real.exp (β / (k : ℝ)) - 1 - β / (k : ℝ)) := by
      rw [hdot_eq]; ring
    have h1 : |(1 : J → ℝ) ⬝ᵥ ((Sk - 1 - ((k : ℝ)⁻¹) • S'Y) *ᵥ perronProbVec MY)| ≤
        C2 / (k : ℝ) ^ 2 :=
      (abs_dotProduct_one_mulVec_le (Sk - 1 - ((k : ℝ)⁻¹) • S'Y) (perronProbVec MY)).trans
        (by rw [hsum_v, mul_one]; exact hRk_col)
    have h2 : |Real.exp (β / (k : ℝ)) - 1 - β / (k : ℝ)| ≤ C2 / (k : ℝ) ^ 2 := by
      have hβk_abs : |β / (k : ℝ)| ≤ CS := by
        rw [abs_div, abs_of_pos hk_pos]
        exact (div_le_self (abs_nonneg _) hk_ge_one).trans hβ_abs
      have hsq_le : |β / (k : ℝ)| ^ 2 ≤ (CS / (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _)
          (by rw [abs_div, abs_of_pos hk_pos]; exact div_le_div_of_nonneg_right hβ_abs hk_pos.le) 2
      rw [sq_abs] at hsq_le
      refine (real_exp_sub_one_sub_le _).trans ((mul_le_mul hsq_le (Real.exp_le_exp.mpr hβk_abs)
        (Real.exp_nonneg _) (by positivity)).trans_eq ?_)
      dsimp only [C2]; ring
    rw [hdecomp]; exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hαpow_sub_γ := abs_exp_approx_pow_bound hk_pos hCS_nn hC2_nn
    ((abs_dotProduct_one_mulVec_le Sk _).trans (by rw [hsum_v, mul_one]; exact hSk))
    hβ_abs hα_sub_exp
  have hdecomp_total : (MY * Sk) ^ k - perronLimitMat MY S'Y =
      (perronRankOneProj MY * (MY * Sk) ^ k - αk ^ k • perronRankOneProj MY) +
        (αk ^ k - Real.exp β) • perronRankOneProj MY +
        (1 - perronRankOneProj MY) * (MY * Sk) ^ k := by
    let P := perronRankOneProj MY; let X := (MY * Sk) ^ k
    have hlim_eq : perronLimitMat MY S'Y = Real.exp β • P := rfl
    have hX : X = P * X + (1 - P) * X := by rw [← add_mul, add_sub_cancel, one_mul]
    calc
      X - perronLimitMat MY S'Y = (P * X + (1 - P) * X) - Real.exp β • P := by
        rw [hlim_eq]; conv_lhs => rw [hX]
      _ = (P * X - Real.exp β • P) + (1 - P) * X := add_sub_right_comm _ _ _
      _ = ((P * X - αk ^ k • P) + (αk ^ k - Real.exp β) • P) + (1 - P) * X := by
        rw [sub_smul, sub_add_sub_cancel]
  have hPk_col := colSumNorm_perron_part_bound hMY hSk hL_pos hk1 hEL hCE_nn hC1_nn hEr hΔk_col
  have hmid_col : colSumNorm ((αk ^ k - Real.exp β) • perronRankOneProj MY) ≤
      2 * C2 * Real.exp CS / (k : ℝ) := by
    rw [colSumNorm_smul, colSumNorm_perronRankOneProj hMY, mul_one]
    exact hαpow_sub_γ
  rw [hdecomp_total]
  have htri1 := colSumNorm_add
    ((perronRankOneProj MY * (MY * Sk) ^ k - αk ^ k • perronRankOneProj MY) +
      (αk ^ k - Real.exp β) • perronRankOneProj MY)
    ((1 - perronRankOneProj MY) * (MY * Sk) ^ k)
  have htri2 := colSumNorm_add
    (perronRankOneProj MY * (MY * Sk) ^ k - αk ^ k • perronRankOneProj MY)
    ((αk ^ k - Real.exp β) • perronRankOneProj MY)
  have hrhs_eq : C1 * (4 * (L : ℝ) * CE + 8 * (L : ℝ) * CE * C1) / (k : ℝ) +
        2 * C2 * Real.exp CS / (k : ℝ) +
        (2 * (L : ℝ) * CE + 8 * (L : ℝ) * CE * C1) / (k : ℝ) =
      ((2 * (L : ℝ) * CE + 8 * (L : ℝ) * CE * (CS * Real.exp CS)) +
        (CS * Real.exp CS) * (4 * (L : ℝ) * CE + 8 * (L : ℝ) * CE * (CS * Real.exp CS)) +
        2 * (CS ^ 2 * Real.exp CS) * Real.exp CS) / (k : ℝ) := by
    dsimp only [C1, C2]; ring
  linarith [htri1, htri2, hPk_col, hmid_col, hZk_col, hrhs_eq]

private lemma colSumNorm_exp_inv_sub_exp_inv_sub_one {J : Type*} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℝ} {CS : ℝ} (hA : colSumNorm A ≤ CS) {k : ℕ} (hk2 : 2 ≤ k) :
    colSumNorm (NormedSpace.exp (((k : ℝ)⁻¹) • A) -
      NormedSpace.exp ((((k - 1 : ℕ) : ℝ)⁻¹) • A)) ≤
      2 * (CS * Real.exp (2 * CS)) / (k : ℝ) ^ 2 := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCS_nn : 0 ≤ CS := (colSumNorm_nonneg A).trans hA
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hd_abs : |(k : ℝ)⁻¹ - ((k - 1 : ℕ) : ℝ)⁻¹| ≤ 2 / (k : ℝ) ^ 2 := by
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [Nat.cast_sub hk1]
    have hdiff : (k : ℝ)⁻¹ - ((k - 1 : ℕ) : ℝ)⁻¹ = -1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
      rw [hcast, inv_sub_inv hk_pos.ne' hk_sub_pos.ne']; ring
    rw [hdiff, abs_div, abs_neg, abs_one, abs_of_pos (mul_pos hk_pos hk_sub_pos),
      div_le_div_iff₀ (mul_pos hk_pos hk_sub_pos) (sq_pos_of_pos hk_pos)]
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    nlinarith
  have hsplit : ((k : ℝ)⁻¹) • A =
      (((k - 1 : ℕ) : ℝ)⁻¹) • A + ((k : ℝ)⁻¹ - ((k - 1 : ℕ) : ℝ)⁻¹) • A := by
    rw [sub_smul, add_sub_cancel]
  have hcomm : Commute ((((k - 1 : ℕ) : ℝ)⁻¹) • A)
      (((k : ℝ)⁻¹ - ((k - 1 : ℕ) : ℝ)⁻¹) • A) := ((Commute.refl _).smul_left _).smul_right _
  have hSk1_le : colSumNorm (NormedSpace.exp ((((k - 1 : ℕ) : ℝ)⁻¹) • A)) ≤ Real.exp CS := by
    refine (colSumNorm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [colSumNorm_smul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < k - 1)))]
    exact (mul_le_mul (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (by omega))) hA
      (colSumNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have harg_le : colSumNorm (((k : ℝ)⁻¹ - ((k - 1 : ℕ) : ℝ)⁻¹) • A) ≤ CS := by
    rw [colSumNorm_smul]
    have hle1 : |(k : ℝ)⁻¹ - ((k - 1 : ℕ) : ℝ)⁻¹| ≤ 1 := by
      refine hd_abs.trans ((div_le_one (sq_pos_of_pos hk_pos)).mpr ?_)
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      nlinarith
    exact (mul_le_mul hle1 hA (colSumNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hexp2 : Real.exp CS * Real.exp CS = Real.exp (2 * CS) := by
    rw [← Real.exp_add, two_mul]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, ← mul_sub_one]
  calc
    colSumNorm (NormedSpace.exp ((((k - 1 : ℕ) : ℝ)⁻¹) • A) *
        (NormedSpace.exp (((k : ℝ)⁻¹ - ((k - 1 : ℕ) : ℝ)⁻¹) • A) - 1))
        ≤ colSumNorm (NormedSpace.exp ((((k - 1 : ℕ) : ℝ)⁻¹) • A)) *
            (colSumNorm (((k : ℝ)⁻¹ - ((k - 1 : ℕ) : ℝ)⁻¹) • A) * Real.exp CS) :=
          (colSumNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
            ((colSumNorm_exp_sub_one_le _).trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr harg_le) (colSumNorm_nonneg _))) (colSumNorm_nonneg _))
    _ ≤ Real.exp CS * ((2 / (k : ℝ) ^ 2 * CS) * Real.exp CS) := by
          refine mul_le_mul hSk1_le ?_ (mul_nonneg (colSumNorm_nonneg _) (Real.exp_nonneg _))
            (Real.exp_nonneg _)
          rw [colSumNorm_smul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hd_abs hA (colSumNorm_nonneg _) (by positivity)) (Real.exp_nonneg _)
    _ = 2 * (CS * Real.exp (2 * CS)) / (k : ℝ) ^ 2 := by
          calc
            Real.exp CS * ((2 / (k : ℝ) ^ 2 * CS) * Real.exp CS)
                = 2 * (CS * (Real.exp CS * Real.exp CS)) / (k : ℝ) ^ 2 := by ring
            _ = 2 * (CS * Real.exp (2 * CS)) / (k : ℝ) ^ 2 := by rw [hexp2]

private lemma colSumNorm_mul_exp_pow_sub_prev_le {J : Type*} [Fintype J] [DecidableEq J]
    {MY S'Y : Matrix J J ℝ} (hM_col : colSumNorm MY = 1) {CS : ℝ}
    (hS'_bound : colSumNorm S'Y ≤ CS) {k : ℕ} (hk2 : 2 ≤ k)
    (hSk : colSumNorm (NormedSpace.exp (((k : ℝ)⁻¹) • S'Y)) ≤ 1)
    (hSk1 : colSumNorm (NormedSpace.exp ((((k - 1 : ℕ) : ℝ)⁻¹) • S'Y)) ≤ 1) :
    colSumNorm ((MY * NormedSpace.exp (((k : ℝ)⁻¹) • S'Y)) ^ (k - 1) -
      (MY * NormedSpace.exp ((((k - 1 : ℕ) : ℝ)⁻¹) • S'Y)) ^ (k - 1)) ≤
      2 * (CS * Real.exp (2 * CS)) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCS_nn : 0 ≤ CS := (colSumNorm_nonneg S'Y).trans hS'_bound
  let Sk := NormedSpace.exp (((k : ℝ)⁻¹) • S'Y)
  let Sk1 := NormedSpace.exp ((((k - 1 : ℕ) : ℝ)⁻¹) • S'Y)
  let CΔ : ℝ := CS * Real.exp (2 * CS)
  have hCΔ_nn : 0 ≤ CΔ := mul_nonneg hCS_nn (Real.exp_nonneg _)
  have hmid : colSumNorm (MY * Sk - MY * Sk1) ≤ 2 * CΔ / (k : ℝ) ^ 2 := by
    rw [← mul_sub]
    exact (colSumNorm_mul _ _).trans (by
      rw [hM_col, one_mul]
      exact colSumNorm_exp_inv_sub_exp_inv_sub_one hS'_bound hk2)
  have hterm : ∀ j ∈ Finset.range (k - 1),
      colSumNorm ((MY * Sk) ^ (k - 1 - 1 - j) * (MY * Sk - MY * Sk1) * (MY * Sk1) ^ j) ≤
        2 * CΔ / (k : ℝ) ^ 2 := fun j _ ↦
    ((colSumNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      ((colSumNorm_mul _ _).trans (mul_le_mul
        (colSumNorm_mul_pow_le_one hM_col.le hSk _) hmid (colSumNorm_nonneg _) zero_le_one))
      (colSumNorm_nonneg _))).trans
      ((mul_le_mul_of_nonneg_left (colSumNorm_mul_pow_le_one hM_col.le hSk1 j)
        (by positivity)).trans_eq (by ring))
  rw [noncomm_pow_sub_pow_eq_sum]
  calc
    colSumNorm (∑ j ∈ Finset.range (k - 1),
        (MY * Sk) ^ (k - 1 - 1 - j) * (MY * Sk - MY * Sk1) * (MY * Sk1) ^ j)
        ≤ ∑ j ∈ Finset.range (k - 1),
            colSumNorm ((MY * Sk) ^ (k - 1 - 1 - j) * (MY * Sk - MY * Sk1) * (MY * Sk1) ^ j) :=
          colSumNorm_sum_le _ _
    _ ≤ ((k - 1 : ℕ) : ℝ) * (2 * CΔ / (k : ℝ) ^ 2) :=
          (Finset.sum_le_sum hterm).trans_eq
            (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    _ ≤ (k : ℝ) * (2 * CΔ / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 1)) (by positivity)
    _ = 2 * CΔ / (k : ℝ) := by field_simp [hk_pos.ne']

private lemma local_colSumNorm_exp_mul_normalized
    {I J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {B : Set (I → ℝ)} {M S' : (I → ℝ) → Matrix J J ℝ}
    (hM_prim : ∀ Y ∈ B, IsPrimitiveProbMatrix (M Y))
    (CS : ℝ) (hCS_nn : 0 ≤ CS)
    (hS'_bound : ∀ Y ∈ B, colSumNorm (S' Y) ≤ CS)
    (hSk_bound : ∀ Y ∈ B, ∀ k : ℕ, 1 ≤ k →
      colSumNorm (NormedSpace.exp (((k : ℝ)⁻¹) • S' Y)) ≤ 1)
    (hMS_lim : ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ B,
      colSumNorm ((M Y * NormedSpace.exp (((k : ℝ)⁻¹) • S' Y)) ^ k -
        perronLimitMat (M Y) (S' Y)) < ε) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ B,
      colSumNorm ((NormedSpace.exp (((k : ℝ)⁻¹) • S' Y) * M Y) ^ k -
        perronLimitMat (M Y) (S' Y)) < ε := by
  intro ε hε
  let CΔ : ℝ := CS * Real.exp (2 * CS)
  have hCΔ_nn : 0 ≤ CΔ := mul_nonneg hCS_nn (Real.exp_nonneg _)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((3 * CΔ) / (ε / 3))
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually (hMS_lim (ε / 3) (by linarith)),
    eventually_ge_atTop (max 2 N₁)] with k hk hk2 Y hY
  have hk_ge2 : 2 ≤ k := (le_max_left 2 N₁).trans hk2
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let Sk := NormedSpace.exp (((k : ℝ)⁻¹) • S' Y)
  let Sk1 := NormedSpace.exp ((((k - 1 : ℕ) : ℝ)⁻¹) • S' Y)
  let Llim := perronLimitMat (M Y) (S' Y)
  have hM_col : colSumNorm (M Y) = 1 :=
    colSumNorm_eq_one_of_colStochastic (hM_prim Y hY).colStochastic
  have hpow_shift : (Sk * M Y) ^ k = Sk * (M Y * Sk) ^ (k - 1) * M Y := by
    have hrec : ∀ m : ℕ, (Sk * M Y) ^ (m + 1) = Sk * (M Y * Sk) ^ m * M Y := by
      intro m; induction m with
      | zero => simp
      | succ d ih =>
        calc
          (Sk * M Y) ^ (d + 2) = (Sk * M Y) ^ (d + 1) * (Sk * M Y) := pow_succ _ _
          _ = Sk * ((M Y * Sk) ^ d * (M Y * Sk)) * M Y := by rw [ih]; simp only [mul_assoc]
          _ = Sk * (M Y * Sk) ^ (d + 1) * M Y := by rw [← pow_succ]
    conv_lhs => rw [← Nat.sub_add_cancel hk1, hrec]
  have hpow_diff : colSumNorm ((M Y * Sk) ^ (k - 1) - (M Y * Sk1) ^ (k - 1)) ≤
      2 * CΔ / (k : ℝ) :=
    colSumNorm_mul_exp_pow_sub_prev_le hM_col (hS'_bound Y hY) hk_ge2
      (hSk_bound Y hY k hk1) (hSk_bound Y hY (k - 1) (by omega))
  have hSk_sub_one : colSumNorm (Sk - 1) ≤ CΔ / (k : ℝ) := by
    have harg : colSumNorm (((k : ℝ)⁻¹) • S' Y) ≤ 2 * CS := by
      rw [colSumNorm_smul, abs_of_pos (inv_pos.mpr hk_pos)]
      exact (mul_le_mul (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk1))
        (hS'_bound Y hY) (colSumNorm_nonneg _) zero_le_one).trans (by linarith)
    calc
      colSumNorm (Sk - 1) ≤ colSumNorm (((k : ℝ)⁻¹) • S' Y) * Real.exp (2 * CS) :=
        (colSumNorm_exp_sub_one_le _).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (colSumNorm_nonneg _))
      _ ≤ ((k : ℝ)⁻¹ * CS) * Real.exp (2 * CS) := by
        rw [colSumNorm_smul, abs_of_pos (inv_pos.mpr hk_pos)]; gcongr; exact hS'_bound Y hY
      _ = CΔ / (k : ℝ) := by dsimp only [CΔ]; ring
  have hdecomp : (Sk * M Y) ^ k - Llim =
      (Sk - 1) * ((M Y * Sk) ^ (k - 1) * M Y) +
        ((M Y * Sk) ^ (k - 1) - (M Y * Sk1) ^ (k - 1)) * M Y +
        ((M Y * Sk1) ^ (k - 1) - Llim) * M Y := by
    have hLM : Llim * M Y = Llim := by
      simp only [Llim, perronLimitMat, Matrix.smul_mul, (hM_prim Y hY).perronRankOneProj_mul]
    symm
    rw [add_assoc, sub_mul ((M Y * Sk) ^ (k - 1)) ((M Y * Sk1) ^ (k - 1)) (M Y),
      sub_mul ((M Y * Sk1) ^ (k - 1)) Llim (M Y), hLM, sub_add_sub_cancel, ← add_sub_assoc,
      sub_mul Sk 1 ((M Y * Sk) ^ (k - 1) * M Y), one_mul, sub_add_cancel,
      ← mul_assoc Sk _ (M Y), ← hpow_shift]
  have hterm1 : colSumNorm ((Sk - 1) * ((M Y * Sk) ^ (k - 1) * M Y)) ≤ CΔ / (k : ℝ) :=
    (colSumNorm_mul _ _).trans ((mul_le_mul hSk_sub_one
      ((colSumNorm_mul _ _).trans (by
        rw [hM_col, mul_one]
        exact colSumNorm_mul_pow_le_one hM_col.le (hSk_bound Y hY k hk1) _))
      (colSumNorm_nonneg _) (by positivity)).trans_eq (mul_one _))
  have hterm2 : colSumNorm (((M Y * Sk) ^ (k - 1) - (M Y * Sk1) ^ (k - 1)) * M Y) ≤
      2 * CΔ / (k : ℝ) :=
    (colSumNorm_mul _ _).trans (by rw [hM_col, mul_one]; exact hpow_diff)
  have hterm3 : colSumNorm (((M Y * Sk1) ^ (k - 1) - Llim) * M Y) < ε / 3 :=
    ((colSumNorm_mul _ _).trans_eq (by rw [hM_col, mul_one])).trans_lt (hk Y hY)
  have h3C : 3 * CΔ / (k : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hk_pos]
    have h1 : 3 * CΔ < (N₁ : ℝ) * (ε / 3) := (div_lt_iff₀ (by linarith)).mp hN₁
    have h2 : (N₁ : ℝ) * (ε / 3) ≤ (k : ℝ) * (ε / 3) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((le_max_right 2 N₁).trans hk2)) (by linarith)
    linarith
  change colSumNorm ((Sk * M Y) ^ k - Llim) < ε
  rw [hdecomp]
  have htri1 := colSumNorm_add
    ((Sk - 1) * ((M Y * Sk) ^ (k - 1) * M Y) +
      ((M Y * Sk) ^ (k - 1) - (M Y * Sk1) ^ (k - 1)) * M Y)
    (((M Y * Sk1) ^ (k - 1) - Llim) * M Y)
  have htri2 := colSumNorm_add
    ((Sk - 1) * ((M Y * Sk) ^ (k - 1) * M Y))
    (((M Y * Sk) ^ (k - 1) - (M Y * Sk1) ^ (k - 1)) * M Y)
  have hsum_eq : CΔ / (k : ℝ) + 2 * CΔ / (k : ℝ) = 3 * CΔ / (k : ℝ) := by ring
  linarith [htri1, htri2, hterm1, hterm2, hterm3, h3C, hsum_eq]

private lemma local_colSumNorm_both_limits
    {I J : Type*} [Finite I] [Fintype J] [DecidableEq J] [Nonempty J]
    {Ω : Set (I → ℝ)} (hΩ : IsOpen Ω) {M S' : (I → ℝ) → Matrix J J ℝ}
    (hM_cont : ContinuousOn M Ω) (hS'_cont : ContinuousOn S' Ω)
    (hM_prim : ∀ Y ∈ Ω, IsPrimitiveProbMatrix (M Y)) {Y₀ : I → ℝ} (hY₀ : Y₀ ∈ Ω) :
    ∃ U : Set (I → ℝ), IsOpen U ∧ Y₀ ∈ U ∧
      (∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ U,
        colSumNorm ((M Y * NormedSpace.exp (((k : ℝ)⁻¹) • S' Y)) ^ k -
          perronLimitMat (M Y) (S' Y)) < ε) ∧
      (∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ U,
        colSumNorm ((NormedSpace.exp (((k : ℝ)⁻¹) • S' Y) * M Y) ^ k -
          perronLimitMat (M Y) (S' Y)) < ε) := by
  cases nonempty_fintype I with
  | intro instI =>
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp ((tendsto_colSumNorm_pow_sub_zero
      (hM_prim Y₀ hY₀)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    let L : ℕ := max 1 L₀
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left 1 L₀)
    have hP_cont : ContinuousOn (fun Y ↦ perronRankOneProj (M Y)) Ω :=
      continuousOn_perronRankOneProj hM_cont hM_prim
    have hEL_cont : ContinuousOn (fun Y ↦ colSumNorm ((M Y - perronRankOneProj (M Y)) ^ L)) Ω :=
      continuous_colSumNorm.comp_continuousOn ((hM_cont.sub hP_cont).pow L)
    have hnhds_EL : {Y | colSumNorm ((M Y - perronRankOneProj (M Y)) ^ L) < 1 / 2} ∈ 𝓝 Y₀ :=
      (hEL_cont.continuousAt (hΩ.mem_nhds hY₀)).eventually
        (gt_mem_nhds (by linarith [hL₀ L (le_max_right 1 L₀)]))
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hY₀)
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hnhds_EL
    let r : ℝ := min r₁ r₂ / 2
    have hr_pos : 0 < r := by positivity
    let B : Set (I → ℝ) := Metric.closedBall Y₀ r
    have hB_comp : IsCompact B := isCompact_closedBall Y₀ r
    have hB_sub_Ω : B ⊆ Ω := fun Y hY ↦ hr₁_sub (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hY).trans_lt (by dsimp only [r]; linarith [min_le_left r₁ r₂])))
    have hB_EL : ∀ Y ∈ B, colSumNorm ((M Y - perronRankOneProj (M Y)) ^ L) ≤ 1 / 2 :=
      fun Y hY ↦ (hr₂_sub (Metric.mem_ball.mpr
        ((Metric.mem_closedBall.mp hY).trans_lt
          (by dsimp only [r]; linarith [min_le_right r₁ r₂])))).le
    have hEr_ex : ∀ r' : ℕ, ∃ Cr : ℝ, ∀ Y ∈ B,
        colSumNorm ((M Y - perronRankOneProj (M Y)) ^ r') ≤ Cr := fun r' ↦ by
      obtain ⟨Cr, hCr⟩ := hB_comp.exists_bound_of_continuousOn
        ((continuous_colSumNorm.comp_continuousOn ((hM_cont.sub hP_cont).pow r')).mono hB_sub_Ω)
      exact ⟨Cr, fun Y hY ↦ (le_abs_self _).trans (hCr Y hY)⟩
    choose Cr hCr using hEr_ex
    let CE : ℝ := 1 + ∑ r' ∈ Finset.range L, max 0 (Cr r')
    have hCE_ge : 1 ≤ CE := by
      have : 0 ≤ ∑ r' ∈ Finset.range L, max 0 (Cr r') := Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
      linarith
    have hEr : ∀ Y ∈ B, ∀ r' < L, colSumNorm ((M Y - perronRankOneProj (M Y)) ^ r') ≤ CE := by
      intro Y hY r' hr'
      have h1 := (hCr r' Y hY).trans (le_max_right 0 (Cr r'))
      have h2 := Finset.single_le_sum (f := fun s : ℕ ↦ max 0 (Cr s))
        (fun _ _ ↦ le_max_left 0 _) (Finset.mem_range.mpr hr')
      linarith
    obtain ⟨CS₀, hCS₀⟩ := hB_comp.exists_bound_of_continuousOn
      ((continuous_colSumNorm.comp_continuousOn hS'_cont).mono hB_sub_Ω)
    let CS : ℝ := max 0 CS₀
    have hCS_nn : 0 ≤ CS := le_max_left 0 CS₀
    have hS'_B : ∀ Y ∈ B, colSumNorm (S' Y) ≤ CS := fun Y hY ↦
      ((le_abs_self _).trans (hCS₀ Y hY)).trans (le_max_right 0 CS₀)
    let S'_tilde : (I → ℝ) → Matrix J J ℝ := fun Y ↦ S' Y - CS • (1 : Matrix J J ℝ)
    have hS'_tilde_bound : ∀ Y ∈ B, colSumNorm (S'_tilde Y) ≤ 2 * CS := fun Y hY ↦
      (colSumNorm_sub _ _).trans (by
        rw [colSumNorm_smul, abs_of_nonneg hCS_nn, colSumNorm_one]; linarith [hS'_B Y hY])
    have hexp_tilde : ∀ Y : I → ℝ, ∀ k : ℕ, 1 ≤ k →
        NormedSpace.exp (((k : ℝ)⁻¹) • S'_tilde Y) =
          Real.exp (-CS / (k : ℝ)) • NormedSpace.exp (((k : ℝ)⁻¹) • S' Y) := by
      intro Y k _
      have hsplit : ((k : ℝ)⁻¹) • S'_tilde Y =
          ((k : ℝ)⁻¹) • S' Y + (-CS / (k : ℝ)) • (1 : Matrix J J ℝ) := by
        simp only [S'_tilde, smul_sub, div_eq_mul_inv]; module
      have hcomm : Commute (((k : ℝ)⁻¹) • S' Y) ((-CS / (k : ℝ)) • (1 : Matrix J J ℝ)) :=
        ((Commute.one_right (S' Y)).smul_left _).smul_right _
      have hexp1 : NormedSpace.exp ((-CS / (k : ℝ)) • (1 : Matrix J J ℝ)) =
          Real.exp (-CS / (k : ℝ)) • (1 : Matrix J J ℝ) := matrix_exp_real_smul_one _
      rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, hexp1, Algebra.mul_smul_comm, mul_one]
    have hSk_tilde_bound : ∀ Y ∈ B, ∀ k : ℕ, 1 ≤ k →
        colSumNorm (NormedSpace.exp (((k : ℝ)⁻¹) • S'_tilde Y)) ≤ 1 := by
      intro Y hY k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hexp_tilde Y k hk, colSumNorm_smul, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (-CS / (k : ℝ)) * colSumNorm (NormedSpace.exp (((k : ℝ)⁻¹) • S' Y))
            ≤ Real.exp (-CS / (k : ℝ)) * Real.exp (CS / (k : ℝ)) := by
              refine mul_le_mul_of_nonneg_left
                ((colSumNorm_exp_le _).trans (Real.exp_le_exp.mpr ?_)) (Real.exp_nonneg _)
              rw [colSumNorm_smul, abs_of_pos (inv_pos.mpr hk_pos), div_eq_mul_inv, mul_comm CS]
              exact mul_le_mul_of_nonneg_left (hS'_B Y hY) (inv_nonneg.mpr hk_pos.le)
        _ = 1 := by rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
    have hlim_tilde : ∀ Y ∈ B, perronLimitMat (M Y) (S'_tilde Y) =
        Real.exp (-CS) • perronLimitMat (M Y) (S' Y) := by
      intro Y hY
      have hdiag :
          (∑ i : J, ∑ j : J, (CS • (1 : Matrix J J ℝ)) i j * perronProbVec (M Y) j) = CS := by
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum,
          (hM_prim Y (hB_sub_Ω hY)).sum_perronProbVec, mul_one]
      have hsum : (∑ i, ∑ j, S'_tilde Y i j * perronProbVec (M Y) j) =
          -CS + ∑ i, ∑ j, S' Y i j * perronProbVec (M Y) j := by
        simp only [S'_tilde, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, hdiag]; ring
      simp only [perronLimitMat, hsum, Real.exp_add, mul_smul]
    have hMS_tilde : ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ B,
        colSumNorm ((M Y * NormedSpace.exp (((k : ℝ)⁻¹) • S'_tilde Y)) ^ k -
          perronLimitMat (M Y) (S'_tilde Y)) < ε := by
      intro ε hε
      let Kconst : ℝ :=
        (2 * (L : ℝ) * CE + 8 * (L : ℝ) * CE * ((2 * CS) * Real.exp (2 * CS))) +
          ((2 * CS) * Real.exp (2 * CS)) *
            (4 * (L : ℝ) * CE + 8 * (L : ℝ) * CE * ((2 * CS) * Real.exp (2 * CS))) +
          2 * ((2 * CS) ^ 2 * Real.exp (2 * CS)) * Real.exp (2 * CS)
      have hKconst_nn : 0 ≤ Kconst := by positivity
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Kconst / ε)
      filter_upwards [eventually_ge_atTop (max 1 N₀)] with k hk Y hY
      have hk1 : 1 ≤ k := (le_max_left 1 N₀).trans hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      refine (colSumNorm_mul_exp_sub_le (hM_prim Y (hB_sub_Ω hY)) hL_pos (hB_EL Y hY)
        hCE_ge (by positivity) (hEr Y hY) (hS'_tilde_bound Y hY) hk1
        (hSk_tilde_bound Y hY k hk1)).trans_lt ?_
      change Kconst / (k : ℝ) < ε
      rw [div_lt_iff₀ hk_pos]
      have h1 : Kconst < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
      have h2 : (N₀ : ℝ) * ε ≤ (k : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((le_max_right 1 N₀).trans hk)) hε.le
      linarith
    have hSM_tilde := local_colSumNorm_exp_mul_normalized
      (fun Y hY ↦ hM_prim Y (hB_sub_Ω hY)) (2 * CS) (by positivity)
      hS'_tilde_bound hSk_tilde_bound hMS_tilde
    have hrescale_back : ∀ (F_tilde F : ℕ → (I → ℝ) → Matrix J J ℝ),
        (∀ k : ℕ, 1 ≤ k → ∀ Y ∈ B, F_tilde k Y = Real.exp (-CS) • F k Y) →
        (∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ B,
          colSumNorm (F_tilde k Y - perronLimitMat (M Y) (S'_tilde Y)) < ε) →
        (∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ B,
          colSumNorm (F k Y - perronLimitMat (M Y) (S' Y)) < ε) := by
      intro F_tilde F hrel hlim ε hε
      filter_upwards [hlim (Real.exp (-CS) * ε) (mul_pos (Real.exp_pos _) hε),
        eventually_ge_atTop 1] with k hk hk1 Y hY
      have hnorm := hk Y hY
      rw [hrel k hk1 Y hY, hlim_tilde Y hY, ← smul_sub, colSumNorm_smul,
        abs_of_pos (Real.exp_pos _)] at hnorm
      exact lt_of_mul_lt_mul_left hnorm (Real.exp_nonneg _)
    have hMS_B := hrescale_back
      (fun k Y ↦ (M Y * NormedSpace.exp (((k : ℝ)⁻¹) • S'_tilde Y)) ^ k)
      (fun k Y ↦ (M Y * NormedSpace.exp (((k : ℝ)⁻¹) • S' Y)) ^ k)
      (fun k hk Y _ ↦ by
        rw [hexp_tilde Y k hk, Algebra.mul_smul_comm, smul_pow, ← Real.exp_nat_mul]
        congr 2; field_simp [(Nat.cast_pos.mpr (by omega : 0 < k)).ne']) hMS_tilde
    have hSM_B := hrescale_back
      (fun k Y ↦ (NormedSpace.exp (((k : ℝ)⁻¹) • S'_tilde Y) * M Y) ^ k)
      (fun k Y ↦ (NormedSpace.exp (((k : ℝ)⁻¹) • S' Y) * M Y) ^ k)
      (fun k hk Y _ ↦ by
        rw [hexp_tilde Y k hk, Algebra.smul_mul_assoc, smul_pow, ← Real.exp_nat_mul]
        congr 2; field_simp [(Nat.cast_pos.mpr (by omega : 0 < k)).ne']) hSM_tilde
    refine ⟨Metric.ball Y₀ r, Metric.isOpen_ball, Metric.mem_ball_self hr_pos, ?_, ?_⟩
    · intro ε hε; filter_upwards [hMS_B ε hε] with k hk Y hY
      exact hk Y (Metric.ball_subset_closedBall hY)
    · intro ε hε; filter_upwards [hSM_B ε hε] with k hk Y hY
      exact hk Y (Metric.ball_subset_closedBall hY)

end ColSumNorm

/-- **Appendix Proposition `prop:conv` (`\eqref{limite-uniforme}`)**:
Let `I, J` be finite index types with `J` nonempty, `Ω ⊆ (I → ℝ)` open, and
`M, S, S' : (I → ℝ) → Matrix J J ℝ` continuous on `Ω` such that for all `Y ∈ Ω`, `M Y` is a
primitive column-stochastic matrix and `NormedSpace.exp (S' Y) = S Y`.
Define `S_k Y := NormedSpace.exp (((k : ℝ)⁻¹) • S' Y)`, `M̄ Y := perronRankOneProj (M Y)`, and
`γ Y := Real.exp (∑ i, ∑ j, S' Y i j * perronProbVec (M Y) j)`.
Then both `(S_k Y * M Y) ^ k` and `(M Y * S_k Y) ^ k` converge uniformly to `γ Y • M̄ Y` as
`k → ∞` on every compact subset `K ⊆ Ω`. -/
theorem tendstoUniformlyOn_pow_exp_mul_and_mul_exp
    {I J : Type*} [Finite I] [Fintype J] [DecidableEq J] [Nonempty J]
    {Ω : Set (I → ℝ)} (hΩ : IsOpen Ω)
    {M S S' : (I → ℝ) → Matrix J J ℝ}
    (hM_cont : ContinuousOn M Ω) (_hS_cont : ContinuousOn S Ω) (hS'_cont : ContinuousOn S' Ω)
    (hM_prim : ∀ Y ∈ Ω, IsPrimitiveProbMatrix (M Y))
    (hexp : ∀ Y ∈ Ω, NormedSpace.exp (S' Y) = S Y)
    {K : Set (I → ℝ)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    TendstoUniformlyOn
      (fun (k : ℕ) (Y : I → ℝ) ↦ (NormedSpace.exp (((k : ℝ)⁻¹) • S' Y) * M Y) ^ k)
      (fun Y ↦ Real.exp (∑ i, ∑ j, S' Y i j * perronProbVec (M Y) j) • perronRankOneProj (M Y))
      atTop K ∧
    TendstoUniformlyOn
      (fun (k : ℕ) (Y : I → ℝ) ↦ (M Y * NormedSpace.exp (((k : ℝ)⁻¹) • S' Y)) ^ k)
      (fun Y ↦ Real.exp (∑ i, ∑ j, S' Y i j * perronProbVec (M Y) j) • perronRankOneProj (M Y))
      atTop K := by
  have _hS1 : ∀ Y ∈ Ω, NormedSpace.exp (((1 : ℕ) : ℝ)⁻¹ • S' Y) = S Y := fun Y hY ↦ by
    simpa using hexp Y hY
  have hloc : ∀ Y₀ : K, ∃ U : Set (I → ℝ), IsOpen U ∧ (Y₀ : I → ℝ) ∈ U ∧
      (∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ U,
        colSumNorm ((M Y * NormedSpace.exp (((k : ℝ)⁻¹) • S' Y)) ^ k -
          perronLimitMat (M Y) (S' Y)) < ε) ∧
      (∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ U,
        colSumNorm ((NormedSpace.exp (((k : ℝ)⁻¹) • S' Y) * M Y) ^ k -
          perronLimitMat (M Y) (S' Y)) < ε) := fun Y₀ ↦
    local_colSumNorm_both_limits hΩ hM_cont hS'_cont hM_prim (hKΩ Y₀.2)
  choose U hU_open hY₀U hMS_loc hSM_loc using hloc
  obtain ⟨t, hKt⟩ := hK.elim_finite_subcover U hU_open
    (fun Y₀ hY₀ ↦ Set.mem_iUnion.mpr ⟨⟨Y₀, hY₀⟩, hY₀U ⟨Y₀, hY₀⟩⟩)
  refine ⟨tendstoUniformlyOn_of_colSumNorm_lt _ _ K fun ε hε ↦ ?_,
      tendstoUniformlyOn_of_colSumNorm_lt _ _ K fun ε hε ↦ ?_⟩
  · have hall : ∀ᶠ k : ℕ in atTop, ∀ Y₀ ∈ t, ∀ Y ∈ U Y₀,
        colSumNorm ((NormedSpace.exp (((k : ℝ)⁻¹) • S' Y) * M Y) ^ k -
          perronLimitMat (M Y) (S' Y)) < ε :=
      (Filter.eventually_all_finset t).mpr fun Y₀ _ ↦ hSM_loc Y₀ ε hε
    filter_upwards [hall] with k hk Y hY
    obtain ⟨Y₀, hY₀t, hYU⟩ := Set.mem_iUnion₂.mp (hKt hY)
    exact hk Y₀ hY₀t Y hYU
  · have hall : ∀ᶠ k : ℕ in atTop, ∀ Y₀ ∈ t, ∀ Y ∈ U Y₀,
        colSumNorm ((M Y * NormedSpace.exp (((k : ℝ)⁻¹) • S' Y)) ^ k -
          perronLimitMat (M Y) (S' Y)) < ε :=
      (Filter.eventually_all_finset t).mpr fun Y₀ _ ↦ hMS_loc Y₀ ε hε
    filter_upwards [hall] with k hk Y hY
    obtain ⟨Y₀, hY₀t, hYU⟩ := Set.mem_iUnion₂.mp (hKt hY)
    exact hk Y₀ hY₀t Y hYU

end PropConv

end
end

end Papers.arxiv_2402_04803
