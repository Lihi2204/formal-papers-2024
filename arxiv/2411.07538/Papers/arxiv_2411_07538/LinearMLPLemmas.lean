module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingqing Song, Boran Han, Shuai Zhang, Jie
   Ding, Mingyi Hong, "Unraveling the Gradient Descent Dynamics of Transformers",
   arXiv:2411.07538 (v1), https://arxiv.org/abs/2411.07538. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2411_07538.Defs
public import Papers.arxiv_2411_07538.Gradients

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2411_07538.SoftmaxGradients

/-!
# Linear MLP Extension: Analytic Gradients, Drift Bounds, and Value Interpolation

This module provides the structural, drift-invariance, gradient-bound, and exact Fréchet
gradient lemmas for Softmax Transformers equipped with a downstream `L`-layer linear MLP
(`arXiv:2411.07538v1`, Section 4.1, Eq. (12)).

## Main declarations

- MLP product matrix and initialization: `mlpOutMat`, `mlpOutMat_def`, `mlpOutMat_apply`,
  `softmaxMH_mul_one_by_one`, `initMLP`, `initMLP_def`, `initMLP_apply`, `frobNorm_initMLP_le`,
  `one_le_dims_of_antitone`, `mlpOutMat_initMLP`.
- Drift stability and layerwise gradient bounds: `mlpProdRange_congr`, `opNorm_mlpProdRange_le`,
  `opNorm_mlpProdRange_sub_le`, `mlpOutMat_bounds_of_drift`, `frobNorm_mlpGradLayer_le`,
  `exists_surj_V_star`.
- Joint Hilbert-space packing and exact differentiability/gradient of `mlpLoss`: `IdxMLP`,
  `packMLP`, `packMLP_def`, `unpackMLPQKV`, `unpackMLPQKV_def`, `unpackQKV_MLP_def`,
  `unpackMLPLayers`, `unpackMLPLayers_def`, `unpackLayers_MLP_def`, `unpackQKV_MLP_packMLP`,
  `unpackLayers_MLP_packMLP`, `packMLP_sub`, `packMLP_smul`, `norm_packMLP_sq`,
  `contDiff_mlpLoss`, `gradient_mlpLoss`.

## Source correspondence

- Section 4.1 (Eq. (12)): exact gradient computation, perturbation stability around
  `initMLP`, and value-space interpolation `exists_surj_V_star` supporting the linear-MLP
  convergence corollary.

## Formalization notes

None in this module; layer dimensions satisfy the paper's `n_1 ≥ n_2 ≥ ... ≥ n_L` condition
`∀ l : Fin L, 1 ≤ (l : ℕ) → dims l.succ ≤ dims l.castSucc` together with `dims 0 = 1` and
`dims (Fin.last L) = 1`, allowing `dims 1 > 1`.
-/

public section

noncomputable section

open scoped Matrix Kronecker InnerProductSpace Gradient

namespace Papers.arxiv_2411_07538

section Helpers

private lemma frobNorm_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    frobNorm (A.submatrix e₁ e₂) = frobNorm A := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_; rw [frobNorm_sq, frobNorm_sq]
  exact (e₁.sum_comp fun i ↦ ∑ j, A i (e₂ j) ^ 2).trans
    (Finset.sum_congr rfl fun i _ ↦ e₂.sum_comp fun j ↦ A i j ^ 2)

private lemma opNorm_one_le (k : ℕ) : opNorm (1 : Matrix (Fin k) (Fin k) ℝ) ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [opNorm_def, Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

private lemma mul_one_by_one {p : Type*} (A : Matrix p (Fin 1) ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ) :
    A * P = (P 0 0) • A := by
  ext i c; rw [Subsingleton.elim c 0]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul, mul_comm]

end Helpers

section ProductAndInitialization

/-- Every dimension along an `L`-layer linear MLP is at least `1` when `dims 0 = 1`,
`dims (Fin.last L) = 1`, and `dims l.succ ≤ dims l.castSucc` for all `1 ≤ (l : ℕ)`. -/
theorem one_le_dims_of_antitone {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (hdims : ∀ l : Fin L, 1 ≤ (l : ℕ) → dims l.succ ≤ dims l.castSucc) :
    ∀ k : ℕ, (hk : k ≤ L) → 1 ≤ dims ⟨k, Nat.lt_succ_of_le hk⟩ := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa using h0.ge
  · suffices ∀ m j : ℕ, 1 ≤ j → L - j = m → (hj : j ≤ L) →
        1 ≤ dims ⟨j, Nat.lt_succ_of_le hj⟩ from
      this (L - k) k hk_pos rfl hk
    intro m; induction m with
    | zero =>
        intro j _ h0m hj
        obtain rfl : j = L := by omega
        simpa [Fin.last] using hL.ge
    | succ m ih =>
        intro j hj_pos hm hj
        have hj_lt : j < L := by omega
        exact (ih (j + 1) (by omega) (by omega) hj_lt).trans (hdims ⟨j, hj_lt⟩ hj_pos)

/-- Scalar `1 × 1` matrix product `W^1 ⋯ W^L` of the linear MLP layers when `dims 0 = 1` and
`dims (Fin.last L) = 1`. -/
def mlpOutMat {L : ℕ} (dims : Fin (L + 1) → ℕ) (h0 : dims 0 = 1)
    (hL : dims (Fin.last L) = 1)
    (W : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  (mlpProdRange dims W 0 L (Nat.zero_le L) le_rfl).submatrix
    (finCongr h0.symm) (finCongr hL.symm)

/-- Definitional expansion of `mlpOutMat`. -/
theorem mlpOutMat_def {L : ℕ} (dims : Fin (L + 1) → ℕ) (h0 : dims 0 = 1)
    (hL : dims (Fin.last L) = 1)
    (W : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    mlpOutMat dims h0 hL W =
      (mlpProdRange dims W 0 L (Nat.zero_le L) le_rfl).submatrix
        (finCongr h0.symm) (finCongr hL.symm) := by
  rfl

/-- Entrywise evaluation of `mlpOutMat`. -/
@[simp]
theorem mlpOutMat_apply {L : ℕ} (dims : Fin (L + 1) → ℕ) (h0 : dims 0 = 1)
    (hL : dims (Fin.last L) = 1)
    (W : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) (i j : Fin 1) :
    mlpOutMat dims h0 hL W i j =
      (mlpProdRange dims W 0 L (Nat.zero_le L) le_rfl)
        (finCongr h0.symm i) (finCongr hL.symm j) := by
  rfl

/-- Right multiplication of `W_O` by a `1 × 1` MLP output matrix scales `softmaxMH` by `P 0 0`. -/
theorem softmaxMH_mul_one_by_one {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ) :
    softmaxMH X_i W_Q W_K W_V (W_O * P) = (P 0 0) • softmaxMH X_i W_Q W_K W_V W_O := by
  rw [softmaxMH_def, softmaxMH_def, mhSample_def, mhSample_def, ← Matrix.mul_assoc,
    mul_one_by_one]

/-- Top-left rank-1 initialization `e_0 e_0ᵀ` for each linear MLP weight matrix `W^l`. -/
def initMLP {L : ℕ} (dims : Fin (L + 1) → ℕ) (l : Fin L) :
    Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0

/-- Definitional expansion of `initMLP`. -/
theorem initMLP_def {L : ℕ} (dims : Fin (L + 1) → ℕ) (l : Fin L) :
    initMLP dims l = Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `initMLP`. -/
@[simp]
theorem initMLP_apply {L : ℕ} (dims : Fin (L + 1) → ℕ) (l : Fin L)
    (i : Fin (dims l.castSucc)) (j : Fin (dims l.succ)) :
    initMLP dims l i j = if i.1 = 0 ∧ j.1 = 0 then 1 else 0 := by
  rfl

/-- Frobenius norm bound `frobNorm (initMLP dims l) ≤ 1` for every MLP layer. -/
theorem frobNorm_initMLP_le {L : ℕ} (dims : Fin (L + 1) → ℕ) (l : Fin L) :
    frobNorm (initMLP dims l) ≤ 1 := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) zero_le_one).mp ?_; rw [frobNorm_sq]
  rcases isEmpty_or_nonempty (Fin (dims l.castSucc)) with h1 | h1; · simp
  rcases isEmpty_or_nonempty (Fin (dims l.succ)) with h2 | h2; · simp
  let i₀ : Fin (dims l.castSucc) := ⟨0, Fin.pos_iff_nonempty.mpr h1⟩
  let j₀ : Fin (dims l.succ) := ⟨0, Fin.pos_iff_nonempty.mpr h2⟩
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp [i₀, j₀]
    · intro j _ hj; simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
    · intro hm; exact absurd (Finset.mem_univ j₀) hm
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)]
  · intro hm; exact absurd (Finset.mem_univ i₀) hm

/-- At `initMLP dims`, the full MLP matrix product equals the `1 × 1` identity matrix. -/
theorem mlpOutMat_initMLP {L : ℕ} (dims : Fin (L + 1) → ℕ) (h0 : dims 0 = 1)
    (hL : dims (Fin.last L) = 1)
    (hdims : ∀ l : Fin L, 1 ≤ (l : ℕ) → dims l.succ ≤ dims l.castSucc) :
    mlpOutMat dims h0 hL (initMLP dims) = 1 := by
  have hpos := one_le_dims_of_antitone h0 hL hdims
  have hprod : ∀ (b : ℕ) (hb : b ≤ L) (i : Fin (dims ⟨0, Nat.zero_lt_succ L⟩))
      (j : Fin (dims ⟨b, Nat.lt_succ_of_le hb⟩)),
      mlpProdRange dims (initMLP dims) 0 b (Nat.zero_le b) hb i j =
        if j.1 = 0 then 1 else 0 := by
    intro b; induction b with
    | zero =>
        intro hb i j; rw [mlpProdRange_self, Matrix.one_apply]
        have hi0 : i.1 = 0 := by have := i.isLt; change i.1 < dims 0 at this; omega
        exact if_congr (by rw [Fin.ext_iff, hi0, eq_comm]) rfl rfl
    | succ b ih =>
        intro hb i j; rw [mlpProdRange_succ _ _ 0 b (Nat.zero_le b) hb, Matrix.mul_apply]
        let k₀ : Fin (dims ⟨b, by omega⟩) := ⟨0, hpos b (by omega)⟩
        rw [Finset.sum_eq_single k₀]
        · rw [ih (by omega) i k₀, mlpLayer_def]; simp [k₀]
        · intro k _ hk; rw [ih (by omega) i k]; simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)]
        · intro hm; exact absurd (Finset.mem_univ k₀) hm
  ext c₁ c₂; rw [Subsingleton.elim c₁ 0, Subsingleton.elim c₂ 0]
  exact (hprod L le_rfl (finCongr h0.symm 0) (finCongr hL.symm 0)).trans rfl

end ProductAndInitialization

section DriftAndGradientBounds

/-- Congruence of `mlpProdRange` when two layer families agree on `[a, b)`. -/
theorem mlpProdRange_congr {L : ℕ} (dims : Fin (L + 1) → ℕ)
    {W₁ W₂ : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ}
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L)
    (h : ∀ (k : ℕ) (hk : k < L), a ≤ k → k < b → W₁ ⟨k, hk⟩ = W₂ ⟨k, hk⟩) :
    mlpProdRange dims W₁ a b hab hb = mlpProdRange dims W₂ a b hab hb := by
  induction b with
  | zero =>
      obtain rfl : a = 0 := by omega
      rw [mlpProdRange_self, mlpProdRange_self]
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · rw [mlpProdRange_self, mlpProdRange_self]
      · have hab' : a ≤ k := Nat.lt_succ_iff.mp hlt
        rw [mlpProdRange_succ _ _ a k hab' hb, mlpProdRange_succ _ _ a k hab' hb,
          ih hab' (by omega) (fun m hm ham hmk ↦ h m hm ham (by omega)),
          mlpLayer_def, mlpLayer_def, h k hb hab' (Nat.lt_succ_self k)]

/-- Operator norm bound `opNorm (mlpProdRange dims W a b ... ) ≤ 2 ^ b` when every layer has
Frobenius norm `≤ 2`. -/
theorem opNorm_mlpProdRange_le {L : ℕ} (dims : Fin (L + 1) → ℕ)
    {W : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ}
    (hW : ∀ l, frobNorm (W l) ≤ 2) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L) :
    opNorm (mlpProdRange dims W a b hab hb) ≤ (2 : ℝ) ^ b := by
  induction b with
  | zero =>
      obtain rfl : a = 0 := by omega
      rw [mlpProdRange_self, pow_zero]; exact opNorm_one_le _
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · rw [mlpProdRange_self]; exact (opNorm_one_le _).trans (one_le_pow₀ (by norm_num))
      · have hab' : a ≤ k := Nat.lt_succ_iff.mp hlt
        rw [mlpProdRange_succ _ _ a k hab' hb]
        have hlay : opNorm (mlpLayer dims W k hb) ≤ 2 := by
          rw [mlpLayer_def]; exact (opNorm_le_frobNorm _).trans
            ((frobNorm_submatrix_equiv _ _ _).trans_le (hW ⟨k, hb⟩))
        exact (opNorm_mul_le _ _).trans
          ((mul_le_mul (ih hab' (by omega)) hlay (opNorm_nonneg _) (by positivity)).trans_eq
            (pow_succ (2 : ℝ) k).symm)

/-- Operator norm perturbation bound for the prefix product `W_1^1 ⋯ W_1^b - W_2^1 ⋯ W_2^b`. -/
theorem opNorm_mlpProdRange_sub_le {L : ℕ} (dims : Fin (L + 1) → ℕ)
    {W₁ W₂ : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ} {δ : ℝ}
    (h1 : ∀ l, frobNorm (W₁ l) ≤ 2) (h2 : ∀ l, frobNorm (W₂ l) ≤ 2) (hδ : 0 ≤ δ)
    (hsub : ∀ l, frobNorm (W₁ l - W₂ l) ≤ δ) (b : ℕ) (hb : b ≤ L) :
    opNorm (mlpProdRange dims W₁ 0 b (Nat.zero_le b) hb -
      mlpProdRange dims W₂ 0 b (Nat.zero_le b) hb) ≤ (b : ℝ) * (2 : ℝ) ^ b * δ := by
  induction b with
  | zero => rw [mlpProdRange_self, mlpProdRange_self, sub_self, opNorm_zero]; simp
  | succ k ih =>
      rw [mlpProdRange_succ _ _ 0 k (Nat.zero_le k) hb,
        mlpProdRange_succ _ _ 0 k (Nat.zero_le k) hb]
      let P₁ := mlpProdRange dims W₁ 0 k (Nat.zero_le k) (by omega)
      let P₂ := mlpProdRange dims W₂ 0 k (Nat.zero_le k) (by omega)
      let M₁ := mlpLayer dims W₁ k hb; let M₂ := mlpLayer dims W₂ k hb
      have hdecomp : P₁ * M₁ - P₂ * M₂ = (P₁ - P₂) * M₁ + P₂ * (M₁ - M₂) := by
        rw [Matrix.sub_mul, Matrix.mul_sub]; abel
      have hM1 : opNorm M₁ ≤ 2 := by
        dsimp only [M₁]; rw [mlpLayer_def]
        exact (opNorm_le_frobNorm _).trans
          ((frobNorm_submatrix_equiv _ _ _).trans_le (h1 ⟨k, hb⟩))
      have hM_sub : opNorm (M₁ - M₂) ≤ δ := by
        have hsm : M₁ - M₂ = (W₁ ⟨k, hb⟩ - W₂ ⟨k, hb⟩).submatrix (finCongr rfl) (finCongr rfl) := by
          ext i j; simp [M₁, M₂, mlpLayer_def]
        rw [hsm]; exact (opNorm_le_frobNorm _).trans
          ((frobNorm_submatrix_equiv _ _ _).trans_le (hsub ⟨k, hb⟩))
      have ht1 : opNorm ((P₁ - P₂) * M₁) ≤ ((k : ℝ) * (2 : ℝ) ^ k * δ) * 2 :=
        (opNorm_mul_le _ _).trans
          (mul_le_mul (ih (by omega)) hM1 (opNorm_nonneg _) (by positivity))
      have ht2 : opNorm (P₂ * (M₁ - M₂)) ≤ (2 : ℝ) ^ k * δ :=
        (opNorm_mul_le _ _).trans
          (mul_le_mul (opNorm_mlpProdRange_le dims h2 0 k (Nat.zero_le k) (by omega))
            hM_sub (opNorm_nonneg _) (by positivity))
      have hpow : 0 ≤ (2 : ℝ) ^ k * δ := by positivity
      rw [hdecomp]; refine (opNorm_add_le _ _).trans ((add_le_add ht1 ht2).trans ?_)
      push_cast; rw [pow_succ]; nlinarith only [hpow]

/-- Uniform norm bounds and `W_O * mlpOutMat` preservation within a neighborhood of `initMLP`. -/
theorem mlpOutMat_bounds_of_drift {H d L : ℕ} (dims : Fin (L + 1) → ℕ)
    (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (hdims : ∀ l : Fin L, 1 ≤ (l : ℕ) → dims l.succ ≤ dims l.castSucc)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (hWO : 0 < minHeadOutputNorm W_O)
    {W : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ}
    (hdrift : ∀ l, frobNorm (W l - initMLP dims l) ≤ 1 / (2 * ((L : ℝ) + 1) * (2 : ℝ) ^ L)) :
    (∀ l, frobNorm (W l) ≤ 2) ∧ opNorm (W_O * mlpOutMat dims h0 hL W) ≤ 2 * opNorm W_O ∧
      (1 / 2) * minHeadOutputNorm W_O ≤ minHeadOutputNorm (W_O * mlpOutMat dims h0 hL W) := by
  let δ := 1 / (2 * ((L : ℝ) + 1) * (2 : ℝ) ^ L)
  have hden : 2 ≤ 2 * ((L : ℝ) + 1) * (2 : ℝ) ^ L := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ (L : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg L); nlinarith
  have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hW2 : ∀ l, frobNorm (W l) ≤ 2 := fun l ↦ by
    rw [show W l = initMLP dims l + (W l - initMLP dims l) from (add_sub_cancel _ _).symm]
    exact (frobNorm_add_le _ _).trans
      ((add_le_add (frobNorm_initMLP_le dims l) ((hdrift l).trans hδ1)).trans_eq (by norm_num))
  have hP_sub : |mlpOutMat dims h0 hL W 0 0 - 1| ≤ 1 / 2 := by
    have hi : mlpOutMat dims h0 hL (initMLP dims) 0 0 = 1 := by
      rw [mlpOutMat_initMLP dims h0 hL hdims]; rfl
    have h1 : mlpOutMat dims h0 hL W 0 0 - 1 = (mlpProdRange dims W 0 L (Nat.zero_le L) le_rfl -
        mlpProdRange dims (initMLP dims) 0 L (Nat.zero_le L) le_rfl)
        (finCongr h0.symm 0) (finCongr hL.symm 0) := by rw [← hi]; rfl
    rw [h1]; refine (abs_apply_le_opNorm _ _ _).trans
      ((opNorm_mlpProdRange_sub_le dims hW2 (fun l ↦ (frobNorm_initMLP_le dims l).trans
        (by norm_num)) (by positivity) hdrift L le_rfl).trans ?_)
    have hmul : ((L : ℝ) + 1) * (2 : ℝ) ^ L * δ = 1 / 2 := by dsimp only [δ]; field_simp
    have : 0 ≤ (2 : ℝ) ^ L * δ := by positivity
    nlinarith
  have hP_lo : 1 / 2 ≤ mlpOutMat dims h0 hL W 0 0 := by linarith [(abs_le.mp hP_sub).1]
  have hP_hi : mlpOutMat dims h0 hL W 0 0 ≤ 2 := by linarith [(abs_le.mp hP_sub).2]
  have hH : 0 < H := by
    rcases Nat.eq_zero_or_pos H with rfl | hpos
    · rw [minHeadOutputNorm_def] at hWO; simp [Set.range_eq_empty] at hWO
    · exact hpos
  refine ⟨hW2, ?_, ?_⟩
  · rw [mul_one_by_one, opNorm_smul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right hP_hi (opNorm_nonneg W_O)
  · refine le_minHeadOutputNorm hH _ fun h ↦ ?_
    have hho : headOutput (W_O * mlpOutMat dims h0 hL W) h =
        mlpOutMat dims h0 hL W 0 0 • headOutput W_O h := by
      ext s c; fin_cases c; simp [headOutput_apply, mul_one_by_one]
    rw [hho, opNorm_smul, abs_of_nonneg (by linarith)]
    exact mul_le_mul hP_lo (minHeadOutputNorm_le W_O h) (minHeadOutputNorm_nonneg W_O)
      (by positivity)

/-- Frobenius upper bound on the layerwise MLP gradient `mlpGradLayer`. -/
theorem frobNorm_mlpGradLayer_le {N n H D d L : ℕ} (dims : Fin (L + 1) → ℕ)
    (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (Q K V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {W : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ} {B_V : ℝ}
    (hV : opNorm (blockDiag V) ≤ B_V) (hW : ∀ l, frobNorm (W l) ≤ 2) (l : Fin L) :
    frobNorm (mlpGradLayer dims h0 hL X y Q K V W_O W l) ≤
      ((n : ℝ) * Real.sqrt H * frobNorm (stackX X) * B_V * opNorm W_O * ((2 : ℝ) ^ L) ^ 2) *
        frobNorm (softmaxMHBatch X Q K V (W_O * mlpOutMat dims h0 hL W) - stackY y) := by
  let P := mlpOutMat dims h0 hL W
  let A_left := (mlpProdRange dims W 0 l.1 (Nat.zero_le _) l.isLt.le).submatrix
    (finCongr h0.symm) (Equiv.refl _)
  let A_right := (mlpProdRange dims W (l.1 + 1) L l.isLt le_rfl).submatrix
    (Equiv.refl _) (finCongr hL.symm)
  have hAl : frobNorm A_left ≤ (2 : ℝ) ^ L := by
    have heq : frobNorm A_left =
        frobNorm ((mlpProdRange dims W 0 l.1 (Nat.zero_le _) l.isLt.le)ᵀ) := by
      rw [frobNorm_transpose]; exact frobNorm_submatrix_equiv _ _ _
    rw [heq]; refine (frobNorm_le_sqrt_card_mul_opNorm _).trans ?_
    have hcard : Fintype.card (Fin (dims 0)) = 1 := by rw [Fintype.card_fin, h0]
    change Real.sqrt (Fintype.card (Fin (dims 0))) * opNorm _ ≤ (2 : ℝ) ^ L
    rw [hcard, Nat.cast_one, Real.sqrt_one, one_mul, opNorm_transpose]
    exact (opNorm_mlpProdRange_le dims hW 0 l.1 (Nat.zero_le _) l.isLt.le).trans
      (pow_le_pow_right₀ (by norm_num) l.isLt.le)
  have hAr : frobNorm A_right ≤ (2 : ℝ) ^ L := by
    have heq : frobNorm A_right =
        frobNorm (mlpProdRange dims W (l.1 + 1) L l.isLt le_rfl) :=
      frobNorm_submatrix_equiv _ _ _
    rw [heq]; refine (frobNorm_le_sqrt_card_mul_opNorm _).trans ?_
    have hcard : Fintype.card (Fin (dims (Fin.last L))) = 1 := by rw [Fintype.card_fin, hL]
    change Real.sqrt (Fintype.card (Fin (dims (Fin.last L)))) * opNorm _ ≤ (2 : ℝ) ^ L
    rw [hcard, Nat.cast_one, Real.sqrt_one, one_mul]
    exact opNorm_mlpProdRange_le dims hW (l.1 + 1) L l.isLt le_rfl
  let m := fun i ↦ softmaxMH (X i) Q K V W_O
  let e := fun i ↦ softmaxMH (X i) Q K V (W_O * P) - y i
  have hsum_tri : ∀ (s : Finset (Fin N))
      (F : Fin N → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ),
      frobNorm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, frobNorm (F i) := fun s F ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (frobNorm_add_le _ _).trans (add_le_add le_rfl ih)
  have hterm : ∀ i : Fin N, frobNorm ((m i * A_left)ᵀ * e i * A_rightᵀ) ≤
      ((2 : ℝ) ^ L) ^ 2 * (frobNorm (m i) * frobNorm (e i)) := fun i ↦ by
    have h1 := (frobNorm_mul_le _ A_rightᵀ).trans
      (mul_le_mul_of_nonneg_right (frobNorm_mul_le (m i * A_left)ᵀ (e i)) (frobNorm_nonneg _))
    rw [frobNorm_transpose, frobNorm_transpose] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (frobNorm_mul_le (m i) A_left) (frobNorm_nonneg (e i)))
      (frobNorm_nonneg A_right))
    have h3 : frobNorm (m i) * frobNorm A_left * frobNorm (e i) * frobNorm A_right ≤
        frobNorm (m i) * (2 : ℝ) ^ L * frobNorm (e i) * (2 : ℝ) ^ L :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hAl (frobNorm_nonneg _)) (frobNorm_nonneg _))
        hAr (frobNorm_nonneg _)
        (by have := frobNorm_nonneg (m i); have := frobNorm_nonneg (e i); positivity)
    exact h2.trans (h3.trans_eq (by ring))
  have hm_sq : ∑ i : Fin N, frobNorm (m i) ^ 2 = frobNorm (softmaxMHBatch X Q K V W_O) ^ 2 := by
    rw [frobNorm_sq, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frobNorm_sq]; simp [m, softmaxMHBatch_def, mhBatch_apply, softmaxAttentionKernels_def,
      softmaxMH_def]
  have he_sq : ∑ i : Fin N, frobNorm (e i) ^ 2 =
      frobNorm (softmaxMHBatch X Q K V (W_O * P) - stackY y) ^ 2 := by
    rw [frobNorm_sq, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frobNorm_sq]; simp [e, softmaxMHBatch_def, mhBatch_apply, softmaxAttentionKernels_def,
      softmaxMH_def, stackY_apply]
  have hm_le : frobNorm (softmaxMHBatch X Q K V W_O) ≤
      (n : ℝ) * Real.sqrt H * frobNorm (stackX X) * B_V * opNorm W_O := by
    rw [softmaxMHBatch_def, mhBatch_eq_featureMatrix_mul_blockDiag_mul]
    have hfeat := frobNorm_featureMatrix_le (softmaxAttentionKernels X Q K) X
      fun i h ↦ frobNorm_softmaxKernel_le_sqrt (X i) (Q h) (K h)
    refine (frobNorm_mul_opNorm_le _ W_O).trans
      (mul_le_mul_of_nonneg_right ((frobNorm_mul_opNorm_le _ _).trans ?_) (opNorm_nonneg W_O))
    exact mul_le_mul hfeat hV (opNorm_nonneg _) (by have := frobNorm_nonneg (stackX X); positivity)
  have hcs : ∑ i : Fin N, frobNorm (m i) * frobNorm (e i) ≤
      frobNorm (softmaxMHBatch X Q K V W_O) *
        frobNorm (softmaxMHBatch X Q K V (W_O * P) - stackY y) := by
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (frobNorm_nonneg _)
      (frobNorm_nonneg _)) (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))).mp ?_
    rw [mul_pow, ← hm_sq, ← he_sq]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  rw [mlpGradLayer_def]
  calc frobNorm (∑ i : Fin N, (m i * A_left)ᵀ * e i * A_rightᵀ)
      ≤ ∑ i : Fin N, ((2 : ℝ) ^ L) ^ 2 * (frobNorm (m i) * frobNorm (e i)) :=
        (hsum_tri Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
    _ = ((2 : ℝ) ^ L) ^ 2 * ∑ i : Fin N, frobNorm (m i) * frobNorm (e i) :=
        (Finset.mul_sum ..).symm
    _ ≤ ((2 : ℝ) ^ L) ^ 2 * (frobNorm (softmaxMHBatch X Q K V W_O) *
          frobNorm (softmaxMHBatch X Q K V (W_O * P) - stackY y)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ ((n : ℝ) * Real.sqrt H * frobNorm (stackX X) * B_V * opNorm W_O * ((2 : ℝ) ^ L) ^ 2) *
          frobNorm (softmaxMHBatch X Q K V (W_O * P) - stackY y) := by
        have := mul_le_mul_of_nonneg_right hm_le
          (frobNorm_nonneg (softmaxMHBatch X Q K V (W_O * P) - stackY y))
        have hpow : 0 ≤ ((2 : ℝ) ^ L) ^ 2 := by positivity
        nlinarith

/-- Existence of an exact interpolating value weight family `V_star` satisfying
`softmaxMHBatch X W_Q0 W_K0 V_star W_O = stackY y` whenever `0 < minRowSingularValue B_0` and
`0 < minHeadOutputNorm W_O`. -/
theorem exists_surj_V_star {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q0 W_K0 : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (hlamB : 0 < minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X))
    (hWO : 0 < minHeadOutputNorm W_O) :
    ∃ V_star : Fin H → Matrix (Fin D) (Fin d) ℝ,
      softmaxMHBatch X W_Q0 W_K0 V_star W_O = stackY y := by
  let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
  let T : EuclideanSpace ℝ (Fin H × Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin N × Fin n) :=
    Matrix.toEuclideanLin B_0
  have horth : (LinearMap.range T)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    let r : Matrix (Fin N × Fin n) (Fin 1) ℝ := Matrix.of fun ik _ ↦ v.ofLp ik
    have hBtr : B_0ᵀ * r = 0 := by
      ext hd c; rw [Subsingleton.elim c 0]
      let e_hd : EuclideanSpace ℝ (Fin H × Fin D) := EuclideanSpace.single hd 1
      have h0 : ⟪T e_hd, v⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal (LinearMap.range T) v).mp hv (T e_hd) ⟨e_hd, rfl⟩
      have heq : ⟪T e_hd, v⟫_ℝ = (B_0ᵀ * r) hd 0 := by
        rw [PiLp.inner_apply]; simp only [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          RCLike.inner_apply, conj_trivial, Matrix.mul_apply, Matrix.transpose_apply, r,
          Matrix.of_apply]
        refine Finset.sum_congr rfl fun ik _ ↦ ?_
        rw [Finset.sum_eq_single hd]
        · simp [e_hd, mul_comm]
        · intro hd' _ hne; simp [e_hd, hne]
        · intro hm; exact absurd (Finset.mem_univ hd) hm
      rw [Matrix.zero_apply, ← heq, h0]
    have hle := minRowSingularValue_mul_frobNorm_le_transpose_mul B_0 r
    rw [hBtr, frobNorm_zero] at hle
    have hsq : ∑ ik : Fin N × Fin n, v.ofLp ik ^ 2 = 0 := by
      have := congrArg (· ^ 2) (le_antisymm (by nlinarith) (frobNorm_nonneg r))
      simpa [frobNorm_sq, r] using this
    ext ik
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq ik
      (Finset.mem_univ ik))
  obtain ⟨u_vec, hu_vec⟩ : ∃ u_vec, T u_vec = WithLp.toLp 2 (fun ik ↦ stackY y ik 0) :=
    LinearMap.mem_range.mp ((Submodule.orthogonal_eq_bot_iff.mp horth) ▸ Submodule.mem_top)
  let u_h : Fin H → Matrix (Fin D) (Fin 1) ℝ := fun h ↦ Matrix.of fun r _ ↦ u_vec.ofLp (h, r)
  let V_star : Fin H → Matrix (Fin D) (Fin d) ℝ :=
    fun h ↦ (1 / frobNorm (headOutput W_O h) ^ 2) • (u_h h * (headOutput W_O h)ᵀ)
  refine ⟨V_star, ?_⟩
  have hVh : ∀ h : Fin H, V_star h * headOutput W_O h = u_h h := fun h ↦ by
    have hpos : 0 < frobNorm (headOutput W_O h) :=
      hWO.trans_le ((minHeadOutputNorm_le W_O h).trans_eq (opNorm_col_eq_frobNorm _))
    have hww : (headOutput W_O h)ᵀ * headOutput W_O h =
        Matrix.of fun _ _ ↦ frobNorm (headOutput W_O h) ^ 2 := by
      ext c₁ c₂; rw [Subsingleton.elim c₁ 0, Subsingleton.elim c₂ 0]
      rw [Matrix.mul_apply, Matrix.of_apply, frobNorm_sq]; simp [sq]
    dsimp only [V_star]; rw [Matrix.smul_mul, Matrix.mul_assoc, hww, mul_one_by_one, smul_smul]
    simp [hpos.ne']
  have hbd : blockDiag V_star * W_O = Matrix.of fun hd _ ↦ u_vec.ofLp hd := by
    ext ⟨h, r⟩ c; fin_cases c
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single h]
    · simpa [Matrix.mul_apply, headOutput_apply, u_h] using congrArg (fun M ↦ M r 0) (hVh h)
    · intro h' _ hne; simp [hne.symm]
    · intro hm; exact absurd (Finset.mem_univ h) hm
  rw [softmaxMHBatch_def, mhBatch_eq_featureMatrix_mul_blockDiag_mul, Matrix.mul_assoc, hbd]
  ext ik c; fin_cases c
  simpa [T, B_0, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
    congrArg (fun w : EuclideanSpace ℝ (Fin N × Fin n) ↦ w.ofLp ik) hu_vec

end DriftAndGradientBounds

section MLPCalculus

/-- Coordinate index type combining `(W^Q, W^K, W^V)` and all `L` linear MLP layer weights. -/
abbrev IdxMLP {L : ℕ} (dims : Fin (L + 1) → ℕ) (H D d : ℕ) : Type :=
  (Fin 3 × Fin H × Fin D × Fin d) ⊕ (Σ l : Fin L, Fin (dims l.castSucc) × Fin (dims l.succ))

/-- Flattens `(W^Q, W^K, W^V, W_mlp)` isometrically into `EuclideanSpace ℝ (IdxMLP dims H D d)`. -/
def packMLP {L H D d : ℕ} {dims : Fin (L + 1) → ℕ}
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_mlp : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    EuclideanSpace ℝ (IdxMLP dims H D d) :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl qkv => (packParam W_Q W_K W_V).ofLp qkv
    | Sum.inr ⟨l, r, s⟩ => W_mlp l r s

/-- Definitional expansion of `packMLP`. -/
theorem packMLP_def {L H D d : ℕ} {dims : Fin (L + 1) → ℕ}
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_mlp : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    packMLP W_Q W_K W_V W_mlp = WithLp.toLp 2 fun idx ↦ match idx with
      | Sum.inl qkv => (packParam W_Q W_K W_V).ofLp qkv
      | Sum.inr ⟨l, r, s⟩ => W_mlp l r s := by
  rfl

/-- Extracts the attention-weight slice `(W^Q, W^K, W^V)` from a packed `EuclideanSpace`
point. -/
def unpackMLPQKV {L H D d : ℕ} {dims : Fin (L + 1) → ℕ}
    (z : EuclideanSpace ℝ (IdxMLP dims H D d)) :
    EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d) :=
  WithLp.toLp 2 fun qkv ↦ z.ofLp (Sum.inl qkv)

/-- Definitional expansion of `unpackMLPQKV`. -/
theorem unpackMLPQKV_def {L H D d : ℕ} {dims : Fin (L + 1) → ℕ}
    (z : EuclideanSpace ℝ (IdxMLP dims H D d)) :
    unpackMLPQKV z = WithLp.toLp 2 fun qkv ↦ z.ofLp (Sum.inl qkv) := by
  rfl

/-- Legacy-named definitional expansion of `unpackMLPQKV`. -/
theorem unpackQKV_MLP_def {L H D d : ℕ} {dims : Fin (L + 1) → ℕ}
    (z : EuclideanSpace ℝ (IdxMLP dims H D d)) :
    unpackMLPQKV z = WithLp.toLp 2 fun qkv ↦ z.ofLp (Sum.inl qkv) := by
  rfl

/-- Extracts the linear MLP layer family `W^1, ..., W^L` from a packed `EuclideanSpace`
point. -/
def unpackMLPLayers {L H D d : ℕ} {dims : Fin (L + 1) → ℕ}
    (z : EuclideanSpace ℝ (IdxMLP dims H D d)) (l : Fin L) :
    Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ :=
  Matrix.of fun r s ↦ z.ofLp (Sum.inr ⟨l, r, s⟩)

/-- Definitional expansion of `unpackMLPLayers`. -/
theorem unpackMLPLayers_def {L H D d : ℕ} {dims : Fin (L + 1) → ℕ}
    (z : EuclideanSpace ℝ (IdxMLP dims H D d)) (l : Fin L) :
    unpackMLPLayers z l = Matrix.of fun r s ↦ z.ofLp (Sum.inr ⟨l, r, s⟩) := by
  rfl

/-- Legacy-named definitional expansion of `unpackMLPLayers`. -/
theorem unpackLayers_MLP_def {L H D d : ℕ} {dims : Fin (L + 1) → ℕ}
    (z : EuclideanSpace ℝ (IdxMLP dims H D d)) (l : Fin L) :
    unpackMLPLayers z l = Matrix.of fun r s ↦ z.ofLp (Sum.inr ⟨l, r, s⟩) := by
  rfl

/-- Round-trip unpacking of the attention slice from `packMLP`. -/
@[simp]
theorem unpackQKV_MLP_packMLP {L H D d : ℕ} {dims : Fin (L + 1) → ℕ}
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_mlp : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    unpackMLPQKV (packMLP W_Q W_K W_V W_mlp) = packParam W_Q W_K W_V := by
  ext j; rfl

/-- Round-trip unpacking of the MLP layer family from `packMLP`. -/
@[simp]
theorem unpackLayers_MLP_packMLP {L H D d : ℕ} {dims : Fin (L + 1) → ℕ}
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_mlp : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    unpackMLPLayers (packMLP W_Q W_K W_V W_mlp) = W_mlp := by
  ext l r s; rfl

/-- Subtraction distributes across `packMLP`. -/
theorem packMLP_sub {L H D d : ℕ} {dims : Fin (L + 1) → ℕ}
    (Q₁ K₁ V₁ Q₂ K₂ V₂ : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W₁ W₂ : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    packMLP (fun h ↦ Q₁ h - Q₂ h) (fun h ↦ K₁ h - K₂ h) (fun h ↦ V₁ h - V₂ h)
      (fun l ↦ W₁ l - W₂ l) = packMLP Q₁ K₁ V₁ W₁ - packMLP Q₂ K₂ V₂ W₂ := by
  ext idx; cases idx with
  | inl qkv => rcases qkv with ⟨slot, h, r, s⟩; fin_cases slot <;> rfl
  | inr lrs => rcases lrs with ⟨l, r, s⟩; rfl

/-- Scalar multiplication distributes across `packMLP`. -/
theorem packMLP_smul {L H D d : ℕ} {dims : Fin (L + 1) → ℕ} (c : ℝ)
    (Q K V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    packMLP (fun h ↦ c • Q h) (fun h ↦ c • K h) (fun h ↦ c • V h) (fun l ↦ c • W l) =
      c • packMLP Q K V W := by
  ext idx; cases idx with
  | inl qkv => rcases qkv with ⟨slot, h, r, s⟩; fin_cases slot <;> rfl
  | inr lrs => rcases lrs with ⟨l, r, s⟩; rfl

/-- Squared Euclidean norm isometry for `packMLP`. -/
theorem norm_packMLP_sq {L H D d : ℕ} {dims : Fin (L + 1) → ℕ}
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_mlp : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    ‖packMLP W_Q W_K W_V W_mlp‖ ^ 2 =
      paramFrobNorm W_Q W_K W_V ^ 2 + ∑ l : Fin L, frobNorm (W_mlp l) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← norm_packParam]
  congr 1
  · rw [EuclideanSpace.norm_sq_eq]; rfl
  · rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [frobNorm_sq, Fintype.sum_prod_type]; simp [packMLP, Real.norm_eq_abs, sq_abs]

/-- `C^2` smoothness of `mlpLoss` over the joint parameter space
`EuclideanSpace ℝ (IdxMLP dims H D d)`. -/
theorem contDiff_mlpLoss {N n H D d L : ℕ} (dims : Fin (L + 1) → ℕ)
    (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (IdxMLP dims H D d) ↦
      mlpLoss dims h0 hL X y (unpackQ (unpackMLPQKV z)) (unpackK (unpackMLPQKV z))
        (unpackV (unpackMLPQKV z)) W_O (unpackMLPLayers z)) := by
  let E := EuclideanSpace ℝ (IdxMLP dims H D d)
  have hproj : ∀ idx : IdxMLP dims H D d, ContDiff ℝ 2 (fun z : E ↦ z.ofLp idx) := fun idx ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : IdxMLP dims H D d ↦ ℝ) idx).contDiff
  have hQ : ∀ h r s, ContDiff ℝ 2 (fun z : E ↦ unpackQ (unpackMLPQKV z) h r s) := fun h r s ↦ by
    simpa [unpackQ_def, unpackMLPQKV] using hproj (Sum.inl (0, h, r, s))
  have hK : ∀ h r s, ContDiff ℝ 2 (fun z : E ↦ unpackK (unpackMLPQKV z) h r s) := fun h r s ↦ by
    simpa [unpackK_def, unpackMLPQKV] using hproj (Sum.inl (1, h, r, s))
  have hV : ∀ h r s, ContDiff ℝ 2 (fun z : E ↦ unpackV (unpackMLPQKV z) h r s) := fun h r s ↦ by
    simpa [unpackV_def, unpackMLPQKV] using hproj (Sum.inl (2, h, r, s))
  have hprod : ∀ (b : ℕ) (hb : b ≤ L) i j,
      ContDiff ℝ 2 (fun z : E ↦
        mlpProdRange dims (unpackMLPLayers z) 0 b (Nat.zero_le b) hb i j) := by
    intro b; induction b with
    | zero =>
        intro hb i j
        rw [show (fun z : E ↦ mlpProdRange dims (unpackMLPLayers z) 0 0 (Nat.zero_le 0) hb i j) =
          fun _ ↦ (1 : Matrix (Fin (dims ⟨0, Nat.zero_lt_succ L⟩))
            (Fin (dims ⟨0, Nat.zero_lt_succ L⟩)) ℝ) i j from
          funext fun z ↦ congrArg (· i j) (mlpProdRange_self dims (unpackMLPLayers z) 0 hb)]
        exact contDiff_const
    | succ k ih =>
        intro hb i j
        have hfun : (fun z : E ↦
            mlpProdRange dims (unpackMLPLayers z) 0 (k + 1) (Nat.zero_le _) hb i j) =
          fun z : E ↦ ∑ r, mlpProdRange dims (unpackMLPLayers z) 0 k (Nat.zero_le _) (by omega)
            i r * unpackMLPLayers z ⟨k, hb⟩ r j := by
          ext z; rw [mlpProdRange_succ _ _ 0 k (Nat.zero_le k) hb, Matrix.mul_apply, mlpLayer_def]
          rfl
        rw [hfun]
        exact ContDiff.sum fun r _ ↦ (ih (by omega) i r).mul (hproj (Sum.inr ⟨⟨k, hb⟩, r, j⟩))
  have hp : ContDiff ℝ 2 (fun z : E ↦ mlpOutMat dims h0 hL (unpackMLPLayers z) 0 0) :=
    hprod L le_rfl (finCongr h0.symm 0) (finCongr hL.symm 0)
  have hsc : ∀ i h k j, ContDiff ℝ 2 (fun z : E ↦
      softmaxScore (X i) (unpackQ (unpackMLPQKV z) h) (unpackK (unpackMLPQKV z) h) k j) :=
    fun i h k j ↦ by
      rw [show (fun z : E ↦ softmaxScore (X i) (unpackQ (unpackMLPQKV z) h)
          (unpackK (unpackMLPQKV z) h) k j) = fun z : E ↦ (1 / Real.sqrt d) * ∑ s : Fin d,
          (∑ r : Fin D, X i k r * unpackQ (unpackMLPQKV z) h r s) *
          (∑ r : Fin D, X i j r * unpackK (unpackMLPQKV z) h r s) from funext fun z ↦ by
        simp only [softmaxScore_apply, Matrix.mul_apply, Matrix.transpose_apply]]
      exact contDiff_const.mul (ContDiff.sum fun s _ ↦
        (ContDiff.sum fun r _ ↦ contDiff_const.mul (hQ h r s)).mul
          (ContDiff.sum fun r _ ↦ contDiff_const.mul (hK h r s)))
  have hker : ∀ i h k j, ContDiff ℝ 2 (fun z : E ↦
      softmaxKernel (X i) (unpackQ (unpackMLPQKV z) h) (unpackK (unpackMLPQKV z) h) k j) :=
    fun i h k j ↦ by
      rw [show (fun z : E ↦ softmaxKernel (X i) (unpackQ (unpackMLPQKV z) h)
          (unpackK (unpackMLPQKV z) h) k j) =
        ((fun z : E ↦ Real.exp (softmaxScore (X i) (unpackQ (unpackMLPQKV z) h)
            (unpackK (unpackMLPQKV z) h) k j)) /
          (fun z : E ↦ ∑ q : Fin n, Real.exp (softmaxScore (X i) (unpackQ (unpackMLPQKV z) h)
            (unpackK (unpackMLPQKV z) h) k q))) from
        funext fun z ↦ by rw [Pi.div_apply, softmaxKernel_apply, softmaxMatrix_apply]]
      exact ContDiff.div (Real.contDiff_exp.comp (hsc i h k j))
        (ContDiff.sum fun q _ ↦ Real.contDiff_exp.comp (hsc i h k q))
        fun z ↦ (Finset.sum_pos (fun q _ ↦ Real.exp_pos _) ⟨k, Finset.mem_univ k⟩).ne'
  have hmh : ∀ i k, ContDiff ℝ 2 (fun z : E ↦ softmaxMH (X i)
      (unpackQ (unpackMLPQKV z)) (unpackK (unpackMLPQKV z))
      (unpackV (unpackMLPQKV z)) W_O k 0) := fun i k ↦ by
    have hfun : (fun z : E ↦ softmaxMH (X i) (unpackQ (unpackMLPQKV z))
        (unpackK (unpackMLPQKV z)) (unpackV (unpackMLPQKV z)) W_O k 0) =
      fun z : E ↦ ∑ h : Fin H, ∑ s : Fin d,
        (∑ j : Fin n, ∑ r : Fin D,
          softmaxKernel (X i) (unpackQ (unpackMLPQKV z) h) (unpackK (unpackMLPQKV z) h) k j *
            X i j r * unpackV (unpackMLPQKV z) h r s) * headOutput W_O h s 0 := by
      ext z; rw [softmaxMH_def, mhSample_eq_sum_heads, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun h _ ↦ ?_; simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ congrArg (· * headOutput W_O h s 0) ?_
      simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    rw [hfun]; exact ContDiff.sum fun h _ ↦ ContDiff.sum fun s _ ↦
      (ContDiff.sum fun j _ ↦ ContDiff.sum fun r _ ↦
        ((hker i h k j).mul contDiff_const).mul (hV h r s)).mul contDiff_const
  have hloss_eq : (fun z : E ↦ mlpLoss dims h0 hL X y (unpackQ (unpackMLPQKV z))
      (unpackK (unpackMLPQKV z)) (unpackV (unpackMLPQKV z)) W_O (unpackMLPLayers z)) =
    fun z : E ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ k : Fin n,
      (mlpOutMat dims h0 hL (unpackMLPLayers z) 0 0 *
        softmaxMH (X i) (unpackQ (unpackMLPQKV z)) (unpackK (unpackMLPQKV z))
          (unpackV (unpackMLPQKV z)) W_O k 0 - y i k 0) ^ 2 := by
    ext z; rw [mlpLoss_def, softmaxLoss_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [softmaxMH_mul_one_by_one, frobNorm_sq]; simp [mlpOutMat]
  rw [hloss_eq]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun k _ ↦
    ((hp.mul (hmh i k)).sub contDiff_const).pow 2)

/-- Exact Fréchet gradient of `mlpLoss` over `(W^Q, W^K, W^V, W^1, ..., W^L)`. -/
theorem gradient_mlpLoss {N n H D d L : ℕ} (dims : Fin (L + 1) → ℕ)
    (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (z : EuclideanSpace ℝ (IdxMLP dims H D d)) :
    let Q := unpackQ (unpackMLPQKV z); let K := unpackK (unpackMLPQKV z)
    let V := unpackV (unpackMLPQKV z); let W := unpackMLPLayers z
    let P := mlpOutMat dims h0 hL W
    gradient (fun z' ↦ mlpLoss dims h0 hL X y (unpackQ (unpackMLPQKV z'))
        (unpackK (unpackMLPQKV z')) (unpackV (unpackMLPQKV z')) W_O (unpackMLPLayers z')) z =
      packMLP (softmaxGradWQ X y Q K V (W_O * P)) (softmaxGradWK X y Q K V (W_O * P))
        (gradWVBlock (softmaxAttentionKernels X Q K) X y V (W_O * P))
        (mlpGradLayer dims h0 hL X y Q K V W_O W) := by
  classical
  dsimp only
  let F := fun z' : EuclideanSpace ℝ (IdxMLP dims H D d) ↦
    mlpLoss dims h0 hL X y (unpackQ (unpackMLPQKV z')) (unpackK (unpackMLPQKV z'))
      (unpackV (unpackMLPQKV z')) W_O (unpackMLPLayers z')
  let Q := unpackQ (unpackMLPQKV z); let K := unpackK (unpackMLPQKV z)
  let V := unpackV (unpackMLPQKV z); let W := unpackMLPLayers z
  let P := mlpOutMat dims h0 hL W
  have hdiff : DifferentiableAt ℝ F z :=
    (contDiff_mlpLoss dims h0 hL X y W_O).contDiffAt.differentiableAt (by norm_num)
  ext idx
  let e : EuclideanSpace ℝ (IdxMLP dims H D d) := EuclideanSpace.single idx 1
  have hdir1 : HasDerivAt (fun t : ℝ ↦ F (z + t • e)) ((gradient F z).ofLp idx) 0 := by
    have hγ : HasDerivAt (fun t : ℝ ↦ z + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
    have h1 := (by simpa using hdiff.hasGradientAt.hasFDerivAt :
      HasFDerivAt F (InnerProductSpace.toDual ℝ _ (gradient F z)) (z + (0 : ℝ) • e)).comp_hasDerivAt
      0 hγ
    have hin : (InnerProductSpace.toDual ℝ _ (gradient F z)) e = (gradient F z).ofLp idx := by
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Finset.sum_eq_single idx]
      · simp [e]
      · intro j _ hj; simp [e, hj]
      · intro hm; exact absurd (Finset.mem_univ idx) hm
    rwa [hin] at h1
  refine hdir1.unique ?_
  cases idx with
  | inl qkv =>
      let Eqkv := EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)
      let e_q : Eqkv := EuclideanSpace.single qkv 1
      have hfun : (fun t : ℝ ↦ F (z + t • e)) =
          fun t : ℝ ↦ softmaxLoss X y (unpackQ (unpackMLPQKV z + t • e_q))
            (unpackK (unpackMLPQKV z + t • e_q)) (unpackV (unpackMLPQKV z + t • e_q))
            (W_O * P) := by
        ext t
        have hW_eq : unpackMLPLayers (z + t • e) = W := by
          ext l r s; simp [unpackMLPLayers, W, e]
        have hQKV_eq : unpackMLPQKV (z + t • e) = unpackMLPQKV z + t • e_q := by
          ext j; rw [PiLp.add_apply, PiLp.smul_apply]; simp [unpackMLPQKV, e, e_q]
        dsimp only [F]; rw [mlpLoss_def, hW_eq, hQKV_eq]; rfl
      rw [hfun]
      have hγ : HasDerivAt (fun t : ℝ ↦ unpackMLPQKV z + t • e_q) e_q 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_q).const_add (unpackMLPQKV z)
      have hdf : HasFDerivAt (fun q' : Eqkv ↦ softmaxLoss X y (unpackQ q') (unpackK q')
          (unpackV q') (W_O * P))
          (InnerProductSpace.toDual ℝ Eqkv
            (packParam (softmaxGradWQ X y Q K V (W_O * P)) (softmaxGradWK X y Q K V (W_O * P))
              (gradWVBlock (softmaxAttentionKernels X Q K) X y V (W_O * P))))
          (unpackMLPQKV z + (0 : ℝ) • e_q) := by
        simpa using (hasGradientAt_softmaxLoss_QKV X y (W_O * P) (unpackMLPQKV z)).hasFDerivAt
      have hq := hdf.comp_hasDerivAt 0 hγ
      have hin : (InnerProductSpace.toDual ℝ Eqkv
          (packParam (softmaxGradWQ X y Q K V (W_O * P)) (softmaxGradWK X y Q K V (W_O * P))
            (gradWVBlock (softmaxAttentionKernels X Q K) X y V (W_O * P)))) e_q =
          (packMLP (softmaxGradWQ X y Q K V (W_O * P)) (softmaxGradWK X y Q K V (W_O * P))
            (gradWVBlock (softmaxAttentionKernels X Q K) X y V (W_O * P))
            (mlpGradLayer dims h0 hL X y Q K V W_O W)).ofLp (Sum.inl qkv) := by
        rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Finset.sum_eq_single qkv]
        · simp [e_q, packMLP]
        · intro j _ hj; simp [e_q, hj]
        · intro hm; exact absurd (Finset.mem_univ qkv) hm
      rwa [hin] at hq
  | inr lrs =>
      rcases lrs with ⟨l, r, s⟩
      let A_left := (mlpProdRange dims W 0 l.1 (Nat.zero_le _) l.isLt.le).submatrix
        (finCongr h0.symm) id
      let A_right := (mlpProdRange dims W (l.1 + 1) L l.isLt le_rfl).submatrix
        id (finCongr hL.symm)
      let p₀ := P 0 0; let c_lrs := A_left 0 r * A_right s 0
      let m := fun i k ↦ softmaxMH (X i) Q K V W_O k 0
      have hP_t : ∀ t : ℝ, mlpOutMat dims h0 hL (unpackMLPLayers (z + t • e)) 0 0 =
          p₀ + t * c_lrs := fun t ↦ by
        let W_t := unpackMLPLayers (z + t • e)
        have hW_ne : ∀ l' : Fin L, l' ≠ l → W_t l' = W l' := fun l' hne ↦ by
          ext r' s'; simp [W_t, W, unpackMLPLayers, e, hne]
        have hleft := mlpProdRange_congr dims (W₁ := W_t) (W₂ := W) 0 l.1 (Nat.zero_le _)
          l.isLt.le fun k hk _ hkl ↦ hW_ne ⟨k, hk⟩
            (fun heq ↦ by have : k = l.1 := congrArg Fin.val heq; omega)
        have hright := mlpProdRange_congr dims (W₁ := W_t) (W₂ := W) (l.1 + 1) L l.isLt le_rfl
          fun k hk hlk _ ↦ hW_ne ⟨k, hk⟩
            (fun heq ↦ by have : k = l.1 := congrArg Fin.val heq; omega)
        let i₀ : Fin (dims ⟨0, Nat.zero_lt_succ L⟩) := finCongr h0.symm 0
        let j_L : Fin (dims ⟨L, Nat.lt_succ_self L⟩) := finCongr hL.symm 0
        let M_l := mlpProdRange dims W 0 l.1 (Nat.zero_le _) l.isLt.le
        let M_r := mlpProdRange dims W (l.1 + 1) L l.isLt le_rfl
        let Δ := mlpLayer dims W_t l.1 l.isLt - mlpLayer dims W l.1 l.isLt
        have hsub_mat : mlpProdRange dims W_t 0 L (Nat.zero_le L) le_rfl -
            mlpProdRange dims W 0 L (Nat.zero_le L) le_rfl = M_l * Δ * M_r := by
          rw [mlpProdRange_split dims W_t l, mlpProdRange_split dims W l, hleft, hright]
          dsimp only [M_l, M_r, Δ]; rw [Matrix.mul_sub, Matrix.sub_mul]
        let r₀ : Fin (dims ⟨l.1, Nat.lt_succ_of_le l.isLt.le⟩) := r
        let s₀ : Fin (dims ⟨l.1 + 1, Nat.succ_lt_succ l.isLt⟩) := s
        have hΔ : ∀ r' s', Δ r' s' = if r' = r₀ ∧ s' = s₀ then t else 0 := fun r' s' ↦ by
          by_cases hr' : r' = r₀
          · subst hr'; by_cases hs' : s' = s₀
            · subst hs'; simp [Δ, mlpLayer_def, W_t, W, unpackMLPLayers, e, r₀, s₀]
            · simp [Δ, mlpLayer_def, W_t, W, unpackMLPLayers, e, r₀, s₀, hs']
          · simp [Δ, mlpLayer_def, W_t, W, unpackMLPLayers, e, r₀, s₀, hr']
        have hsub_val : mlpOutMat dims h0 hL W_t 0 0 - p₀ = t * c_lrs := by
          have h0_eq : mlpOutMat dims h0 hL W_t 0 0 - p₀ = (M_l * Δ * M_r) i₀ j_L := by
            rw [← hsub_mat]; rfl
          rw [h0_eq, Matrix.mul_apply, Finset.sum_eq_single s₀]
          · rw [Matrix.mul_apply, Finset.sum_eq_single r₀]
            · rw [hΔ r₀ s₀, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]
              have hl : M_l i₀ r₀ = A_left 0 r := rfl
              have hr : M_r s₀ j_L = A_right s 0 := rfl
              rw [hl, hr]; dsimp only [c_lrs]; ring
            · intro r' _ hr'
              rw [hΔ r' s₀, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hr'), mul_zero]
            · intro hm; exact absurd (Finset.mem_univ r₀) hm
          · intro s' _ hs'
            have hzero : (M_l * Δ) i₀ s' = 0 := by
              rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun r' _ ↦ by
                rw [hΔ r' s', ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hs'), mul_zero]
            rw [hzero, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ s₀) hm
        linarith
      have hfun : (fun t : ℝ ↦ F (z + t • e)) = fun t : ℝ ↦
          (1 / 2 : ℝ) * ∑ i : Fin N, ∑ k : Fin n, ((p₀ + t * c_lrs) * m i k - y i k 0) ^ 2 := by
        ext t
        have hQKV_eq : unpackMLPQKV (z + t • e) = unpackMLPQKV z := by
          ext j; simp [unpackMLPQKV, e]
        dsimp only [F]; rw [mlpLoss_def, hQKV_eq, softmaxLoss_def]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [softmaxMH_mul_one_by_one, frobNorm_sq]
        simp only [Fin.sum_univ_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change (mlpOutMat dims h0 hL (unpackMLPLayers (z + t • e)) 0 0 * m i k - y i k 0) ^ 2 =
          ((p₀ + t * c_lrs) * m i k - y i k 0) ^ 2
        rw [hP_t t]
      rw [hfun]
      have hd_sum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦
        HasDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) ↦
          (((((hasDerivAt_id (0 : ℝ)).mul_const c_lrs).const_add p₀).mul_const
            (m i k)).sub_const (y i k 0)).pow 2
      refine (hd_sum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      simp only [id_eq, one_mul, Nat.cast_ofNat,
        packMLP, mlpGradLayer_def, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.sub_apply, Fin.sum_univ_one, softmaxMH_mul_one_by_one,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [p₀, P, mlpOutMat, c_lrs, A_left, A_right, m, Q, K, V, W]; ring

end MLPCalculus

end Papers.arxiv_2411_07538
