module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Towards verifications of
   Krylov complexity", arXiv:2403.06391 (v1), https://arxiv.org/abs/2403.06391v1, DOI:
   https://doi.org/10.1093/ptep/ptae073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Krylov Subspace and Lanczos Orthonormalisation

Formalizes the first half of `\label{sec:set}` of Ryu Sasaki, *Towards verifications of Krylov
complexity* (`arXiv:2403.06391v1`): the Frobenius trace inner product (`\eqref{indef}`,
`\eqref{normdef}`), the Liouville superoperator `\mathcal{L}` (`\eqref{liouville}`), the Krylov
subspace (`\eqref{Ksub}`), Lanczos orthonormalisation (`\eqref{ozerodef}`--`\eqref{stepk}`),
polynomial expansion (`\eqref{onstruc}`), and stopping dimension bound.

## Main declarations

- `OpMat`, `realDiagOp`: finite-dimensional operator space and real diagonal operators.
- `liouville`, `liouvilleLM`, `liouvillePow`, `krylovSubspace`: Liouville operator and iterates.
- `inner_liouville_right`, `inner_liouville_self_eq_zero`: flip and vanishing properties.
- `lanczosState`, `lanczosO`, `lanczosW`, `lanczosB`, `lanczosO_orthonormal`: Lanczos algorithm.
- `exists_lanczosO_poly_expansion`, `lanczos_zero_of_stop`, `lanczos_length_lt_sq`: structure and
  stopping bound.

## Source correspondence

- `main.tex` `\label{sec:set}` (`main.tex:160-348`), equations `\eqref{Ksub}`--`\eqref{onstruc}`,
  and `\label{rema:stop}` (`arXiv:2403.06391v1`).

## Formalization Notes

None.
-/

noncomputable section

open Complex Finset Matrix
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2403_06391

public section

/-- Operator space of `(N + 1) × (N + 1)` complex matrices on `ℂ^{N+1}`. -/
abbrev OpMat (N : ℕ) := Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ

section InnerAndLiouville

variable {N : ℕ}

private lemma frobenius_inner_smul_right (r : ℂ) (A B : OpMat N) :
    ⟪A, r • B⟫_ℂ = r * ⟪A, B⟫_ℂ := by
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]

private lemma frobenius_inner_smul_left (r : ℂ) (A B : OpMat N) :
    ⟪r • A, B⟫_ℂ = starRingEnd ℂ r * ⟪A, B⟫_ℂ :=
  Matrix.frobenius_inner_smul_left r A B

/-- Real diagonal operator `diag(η(0), …, η(N))` (`\eqref{etadig}`). -/
def realDiagOp (η : Fin (N + 1) → ℝ) : OpMat N :=
  Matrix.diagonal fun x ↦ (η x : ℂ)

lemma realDiagOp_def (η : Fin (N + 1) → ℝ) :
    realDiagOp η = Matrix.diagonal fun x ↦ (η x : ℂ) := by rfl

@[simp]
lemma realDiagOp_apply (η : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    realDiagOp η i j = if i = j then (η i : ℂ) else 0 := by
  simp [realDiagOp, Matrix.diagonal_apply]

lemma realDiagOp_isHermitian (η : Fin (N + 1) → ℝ) : (realDiagOp η).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

lemma norm_sq_realDiagOp (η : Fin (N + 1) → ℝ) :
    ‖realDiagOp η‖ ^ 2 = ∑ x : Fin (N + 1), η x ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Complex.normSq_ofReal, sq]
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The Liouville superoperator `ℒ(V) = [H, V] = H V - V H` (`\eqref{liouville}`). -/
def liouville (H V : OpMat N) : OpMat N := H * V - V * H

lemma liouville_def (H V : OpMat N) : liouville H V = H * V - V * H := by rfl

/-- `liouville H` as a `ℂ`-linear endomorphism of `OpMat N`. -/
def liouvilleLM (H : OpMat N) : OpMat N →ₗ[ℂ] OpMat N where
  toFun := liouville H
  map_add' V W := by simp [liouville, mul_add, add_mul]; abel
  map_smul' c V := by simp [liouville, smul_sub]

@[simp]
lemma liouvilleLM_apply (H V : OpMat N) : liouvilleLM H V = liouville H V := by rfl

/-- `m`-th iterate `ℒ^m(V)`. -/
def liouvillePow (H : OpMat N) (m : ℕ) (V : OpMat N) : OpMat N :=
  (liouville H)^[m] V

@[simp] lemma liouvillePow_zero (H V : OpMat N) : liouvillePow H 0 V = V := by rfl

@[simp]
lemma liouvillePow_succ (H : OpMat N) (m : ℕ) (V : OpMat N) :
    liouvillePow H (m + 1) V = liouville H (liouvillePow H m V) := by
  exact Function.iterate_succ_apply' (liouville H) m V

lemma liouvillePow_succ_inner (H : OpMat N) (m : ℕ) (V : OpMat N) :
    liouvillePow H (m + 1) V = liouvillePow H m (liouville H V) := by
  exact Function.iterate_succ_apply (liouville H) m V

lemma liouvillePow_add (H : OpMat N) (m n : ℕ) (V : OpMat N) :
    liouvillePow H (m + n) V = liouvillePow H m (liouvillePow H n V) := by
  exact Function.iterate_add_apply (liouville H) m n V

lemma liouvillePow_smul (H : OpMat N) (m : ℕ) (c : ℂ) (V : OpMat N) :
    liouvillePow H m (c • V) = c • liouvillePow H m V := by
  induction m with
  | zero => simp
  | succ m ih => rw [liouvillePow_succ, ih, liouvillePow_succ, ← liouvilleLM_apply,
      map_smul, liouvilleLM_apply]

lemma liouvillePow_add_arg (H : OpMat N) (m : ℕ) (V W : OpMat N) :
    liouvillePow H m (V + W) = liouvillePow H m V + liouvillePow H m W := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [liouvillePow_succ, ih, liouvillePow_succ, liouvillePow_succ]
      simp [liouville, mul_add, add_mul]; abel

lemma liouvillePow_linear_eq (H : OpMat N) (m : ℕ) (V : OpMat N) :
    liouvillePow H m V = ((liouvilleLM H) ^ m : Module.End ℂ (OpMat N)) V := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [liouvillePow_succ, pow_succ', mul_apply_eq_comp, liouvilleLM_apply, ih]

/-- Krylov subspace `\mathcal{K}_M(H; η) = \text{span}\{η, ℒη, …, ℒ^{M-1}η\}`
(`\eqref{Ksub}`) instantiated via `Module.End.krylovSubspace`. -/
abbrev krylovSubspace (H η : OpMat N) (M : ℕ) : Submodule ℂ (OpMat N) :=
  Module.End.krylovSubspace (liouvilleLM H) η M

lemma krylovSubspace_def (H η : OpMat N) (M : ℕ) :
    krylovSubspace H η M = Submodule.span ℂ ((fun k : ℕ ↦ liouvillePow H k η) '' Set.Iio M) := by
  rw [krylovSubspace, Module.End.krylovSubspace_def]
  congr 1; ext x
  simp [liouvillePow_linear_eq]

lemma inner_conjTranspose_swap (V W : OpMat N) :
    ⟪V, W⟫_ℂ = ⟪Wᴴ, Vᴴ⟫_ℂ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  exact Matrix.trace_mul_comm Vᴴ W

lemma inner_real_of_same_parity {V W : OpMat N}
    (h : (Vᴴ = V ∧ Wᴴ = W) ∨ (Vᴴ = -V ∧ Wᴴ = -W)) :
    (⟪V, W⟫_ℂ).im = 0 := by
  have hconj : star ⟪V, W⟫_ℂ = ⟪V, W⟫_ℂ := by
    rw [Complex.star_def, inner_conj_symm, inner_conjTranspose_swap V W]
    rcases h with ⟨hV, hW⟩ | ⟨hV, hW⟩
    · rw [hV, hW]
    · rw [hV, hW, inner_neg_left, inner_neg_right, neg_neg]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Flip property `(V, ℒ W) = (ℒ V, W)` (`\eqref{Lflip}`) when `H` is Hermitian. -/
theorem inner_liouville_right {H : OpMat N} (hH : H.IsHermitian) (V W : OpMat N) :
    ⟪V, liouville H W⟫_ℂ = ⟪liouville H V, W⟫_ℂ := by
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, liouville]
  rw [mul_sub, Matrix.trace_sub]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hH.eq, sub_mul, Matrix.trace_sub]
  have ha : (Vᴴ * (H * W)).trace = (Vᴴ * H * W).trace := by rw [Matrix.mul_assoc]
  have hb : (Vᴴ * (W * H)).trace = (H * Vᴴ * W).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Vᴴ * W) H, Matrix.mul_assoc]
  rw [ha, hb]

/-- Iterated flip `(V, ℒ^m W) = (ℒ^m V, W)` when `H` is Hermitian. -/
theorem inner_liouvillePow_right {H : OpMat N} (hH : H.IsHermitian) (m : ℕ) (V W : OpMat N) :
    ⟪V, liouvillePow H m W⟫_ℂ = ⟪liouvillePow H m V, W⟫_ℂ := by
  induction m generalizing V W with
  | zero => simp
  | succ m ih =>
      rw [liouvillePow_succ, inner_liouville_right hH, ih, ← liouvillePow_succ_inner]

/-- Conjugate symmetry under `ℒ`: `(ℒ V)ᴴ = - ℒ(Vᴴ)` when `H` is Hermitian. -/
theorem conjTranspose_liouville {H : OpMat N} (hH : H.IsHermitian) (V : OpMat N) :
    (liouville H V)ᴴ = -liouville H Vᴴ := by
  simp [liouville, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH.eq]

/-- `(V, ℒ V) = 0` whenever `Vᴴ = ± V` (`\eqref{vlv0}`). -/
theorem inner_liouville_self_eq_zero {H : OpMat N} (hH : H.IsHermitian) {V : OpMat N}
    (hV : Vᴴ = V ∨ Vᴴ = -V) : ⟪V, liouville H V⟫_ℂ = 0 := by
  have hflip : ⟪V, liouville H V⟫_ℂ = -⟪V, liouville H V⟫_ℂ := by
    calc ⟪V, liouville H V⟫_ℂ
        = ⟪(liouville H V)ᴴ, Vᴴ⟫_ℂ := inner_conjTranspose_swap _ _
      _ = ⟪-liouville H Vᴴ, Vᴴ⟫_ℂ := by rw [conjTranspose_liouville hH]
      _ = -⟪liouville H Vᴴ, Vᴴ⟫_ℂ := inner_neg_left _ _
      _ = -⟪Vᴴ, liouville H Vᴴ⟫_ℂ := by rw [inner_liouville_right hH]
      _ = -⟪V, liouville H V⟫_ℂ := by
            rcases hV with hV | hV
            · rw [hV]
            · rw [hV, inner_neg_left, ← liouvilleLM_apply, map_neg, liouvilleLM_apply,
                inner_neg_right, neg_neg]
  have h2 : (2 : ℂ) * ⟪V, liouville H V⟫_ℂ = 0 := by
    calc (2 : ℂ) * ⟪V, liouville H V⟫_ℂ = ⟪V, liouville H V⟫_ℂ + ⟪V, liouville H V⟫_ℂ := by ring
      _ = ⟪V, liouville H V⟫_ℂ + (-⟪V, liouville H V⟫_ℂ) := by rw [← hflip]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end InnerAndLiouville

section Lanczos

variable {N : ℕ}

/-- Recursive Lanczos state `(O_n, W_n, b_{n+1})` (`\eqref{ozerodef}`--`\eqref{stepk}`). -/
def lanczosState (H η : OpMat N) : ℕ → OpMat N × OpMat N × ℝ
  | 0 =>
      let O0 : OpMat N := ((‖η‖⁻¹ : ℝ) : ℂ) • η
      let W0 : OpMat N := liouville H O0
      (O0, W0, ‖W0‖)
  | k + 1 =>
      let prev := lanczosState H η k
      let Ok := prev.1
      let Wk := prev.2.1
      let bk1 := prev.2.2
      if bk1 = 0 then (0, 0, 0)
      else
        let Ok1 : OpMat N := ((bk1⁻¹ : ℝ) : ℂ) • Wk
        let Wk1 : OpMat N := liouville H Ok1 - (bk1 : ℂ) • Ok
        (Ok1, Wk1, ‖Wk1‖)

/-- Orthonormal Lanczos basis operator `O_n`. -/
def lanczosO (H η : OpMat N) (n : ℕ) : OpMat N := (lanczosState H η n).1

/-- Unnormalized Lanczos residual operator `W_n`. -/
def lanczosW (H η : OpMat N) (n : ℕ) : OpMat N := (lanczosState H η n).2.1

/-- Lanczos coefficient `b_n` (`b_0 = 0`, `b_{k+1} = ‖W_k‖`). -/
def lanczosB (H η : OpMat N) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (lanczosState H η k).2.2

lemma lanczosO_zero (H η : OpMat N) :
    lanczosO H η 0 = ((‖η‖⁻¹ : ℝ) : ℂ) • η := by rfl

lemma lanczosW_zero (H η : OpMat N) :
    lanczosW H η 0 = liouville H (lanczosO H η 0) := by rfl

lemma lanczosB_zero (H η : OpMat N) : lanczosB H η 0 = 0 := by rfl

lemma lanczosB_succ (H η : OpMat N) (k : ℕ) :
    lanczosB H η (k + 1) = ‖lanczosW H η k‖ := by
  cases k with
  | zero => rfl
  | succ k =>
      simp only [lanczosB, lanczosW, lanczosState]
      split_ifs <;> simp

lemma lanczosB_nonneg (H η : OpMat N) (n : ℕ) : 0 ≤ lanczosB H η n := by
  cases n with
  | zero => simp [lanczosB]
  | succ k => rw [lanczosB_succ]; exact norm_nonneg _

lemma lanczosO_succ (H η : OpMat N) (k : ℕ) :
    lanczosO H η (k + 1) =
      if lanczosB H η (k + 1) = 0 then 0
      else (((lanczosB H η (k + 1))⁻¹ : ℝ) : ℂ) • lanczosW H η k := by
  dsimp only [lanczosO, lanczosB, lanczosW, lanczosState]
  split_ifs with h <;> simp [h]

lemma lanczosW_succ (H η : OpMat N) (k : ℕ) :
    lanczosW H η (k + 1) =
      if lanczosB H η (k + 1) = 0 then 0
      else liouville H (lanczosO H η (k + 1)) - (lanczosB H η (k + 1) : ℂ) • lanczosO H η k := by
  dsimp only [lanczosW, lanczosB, lanczosO, lanczosState]
  split_ifs with h
  · rfl
  · simp

/-- Uniform recurrence for `W_k` when `b_1, …, b_k ≠ 0`. -/
lemma lanczosW_eq (H η : OpMat N) (k : ℕ) (hk : ∀ j < k, lanczosB H η (j + 1) ≠ 0) :
    lanczosW H η k =
      liouville H (lanczosO H η k) - (lanczosB H η k : ℂ) • lanczosO H η (k - 1) := by
  cases k with
  | zero => simp [lanczosW_zero, lanczosB_zero]
  | succ k =>
      have hne : lanczosB H η (k + 1) ≠ 0 := hk k (Nat.lt_succ_self k)
      rw [lanczosW_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      rfl

/-- Hermiticity parity `(O_n)ᴴ = (-1)^n O_n` (`\eqref{onstruc}`). -/
theorem lanczosO_conjTranspose {H η : OpMat N} (hH : H.IsHermitian) (hη : η.IsHermitian)
    (n : ℕ) : (lanczosO H η n)ᴴ = (-1 : ℂ) ^ n • lanczosO H η n ∧
      (lanczosW H η n)ᴴ = (-1 : ℂ) ^ (n + 1) • lanczosW H η n := by
  induction n with
  | zero =>
      have hO0 : (lanczosO H η 0)ᴴ = lanczosO H η 0 := by
        simp [lanczosO_zero, Matrix.conjTranspose_smul, hη.eq]
      have hW0 : (lanczosW H η 0)ᴴ = -lanczosW H η 0 := by
        rw [lanczosW_zero, conjTranspose_liouville hH, hO0]
      exact ⟨by simpa using hO0, by simpa using hW0⟩
  | succ k ih =>
      rcases ih with ⟨ihO, ihW⟩
      by_cases hbk : lanczosB H η (k + 1) = 0
      · simp [lanczosO_succ, lanczosW_succ, hbk]
      · have hOk1 : (lanczosO H η (k + 1))ᴴ = (-1 : ℂ) ^ (k + 1) • lanczosO H η (k + 1) := by
          rw [lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbk,
            Matrix.conjTranspose_smul, ihW]
          simp [smul_smul, mul_comm]
        have hWk1 : (lanczosW H η (k + 1))ᴴ = (-1 : ℂ) ^ (k + 2) • lanczosW H η (k + 1) := by
          rw [lanczosW_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbk,
            Matrix.conjTranspose_sub, conjTranspose_liouville hH, hOk1,
            Matrix.conjTranspose_smul, ihO]
          ext i j
          simp [liouville, Complex.conj_ofReal, pow_succ]
          ring
        exact ⟨hOk1, hWk1⟩

/-- `(i^n O_n)ᴴ = i^n O_n` (`\eqref{onstruc}`). -/
theorem hermitian_I_pow_smul_lanczosO {H η : OpMat N} (hH : H.IsHermitian) (hη : η.IsHermitian)
    (n : ℕ) : (Complex.I ^ n • lanczosO H η n).IsHermitian := by
  have hO := (lanczosO_conjTranspose hH hη n).1
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hO, smul_smul, Complex.star_def, map_pow,
    Complex.conj_I]
  have hpow : (-Complex.I) ^ n * (-1 : ℂ) ^ n = Complex.I ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hpow]

/-- Main Lanczos orthonormality theorem (`\eqref{10vert}`, `\eqref{20vert}`, `\eqref{k0vert}`):
if `b_1, …, b_k ≠ 0`, then `⟪O_j, O_l⟫ = δ_{jl}` for all `j, l ≤ k`. -/
theorem lanczosO_orthonormal {H η : OpMat N} (hH : H.IsHermitian) (hη : η.IsHermitian)
    (hη0 : η ≠ 0) :
    ∀ k : ℕ, (∀ j < k, lanczosB H η (j + 1) ≠ 0) →
      ∀ j ≤ k, ∀ l ≤ k, ⟪lanczosO H η j, lanczosO H η l⟫_ℂ = if j = l then 1 else 0 := by
  intro k hk
  induction k with
  | zero =>
      intro j hj l hl
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
      subst hj0; subst hl0
      simp only [↓reduceIte, lanczosO_zero]
      have hnorm : ‖η‖ ≠ 0 := norm_ne_zero_iff.mpr hη0
      rw [frobenius_inner_smul_left, frobenius_inner_smul_right, Complex.conj_ofReal]
      have hinner : ⟪η, η⟫_ℂ = (‖η‖ ^ 2 : ℂ) := by
        simp [Complex.coe_algebraMap]
      rw [hinner]
      norm_cast
      field_simp [hnorm]
  | succ k ih =>
      have hk_prev : ∀ j < k, lanczosB H η (j + 1) ≠ 0 :=
        fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
      have ih' := ih hk_prev
      have hbk1 : lanczosB H η (k + 1) ≠ 0 := hk k (Nat.lt_succ_self k)
      have hOk1_norm : ⟪lanczosO H η (k + 1), lanczosO H η (k + 1)⟫_ℂ = 1 := by
        rw [lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbk1,
          frobenius_inner_smul_left, frobenius_inner_smul_right, Complex.conj_ofReal]
        have hWnorm : ⟪lanczosW H η k, lanczosW H η k⟫_ℂ = (lanczosB H η (k + 1) ^ 2 : ℂ) := by
          rw [lanczosB_succ]
          simp [Complex.coe_algebraMap]
        rw [hWnorm]
        norm_cast
        field_simp [hbk1]
      have hO_W_orth : ∀ j ≤ k, ⟪lanczosO H η j, lanczosW H η k⟫_ℂ = 0 := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk
          rw [lanczosW_eq H η j hk_prev, inner_sub_right]
          have hsym : (lanczosO H η j)ᴴ = lanczosO H η j ∨
              (lanczosO H η j)ᴴ = -lanczosO H η j := by
            have hc := (lanczosO_conjTranspose hH hη j).1
            rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
            · left
              have h1 : (-1 : ℂ) ^ (m + m) = 1 := by
                rw [← two_mul, pow_mul, neg_one_sq, one_pow]
              simpa [h1] using hc
            · right
              have h1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
                rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
              simpa [h1] using hc
          rw [inner_liouville_self_eq_zero hH hsym, zero_sub, frobenius_inner_smul_right]
          cases j with
          | zero => simp [lanczosB_zero]
          | succ j' =>
              have hne : j' + 1 ≠ j' := by omega
              simp only [Nat.add_sub_cancel]
              rw [ih' (j' + 1) le_rfl j' (Nat.le_succ j'),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero, neg_zero]
        · have hjlt : j < k := lt_of_le_of_ne hj hjk
          by_cases hjk1 : j + 1 = k
          · have hbk : lanczosB H η k ≠ 0 := by
              obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
              exact hk k' (Nat.lt_succ_of_lt (Nat.lt_succ_self k'))
            have hWk_sub : lanczosW H η (k - 1) =
                (lanczosB H η k : ℂ) • lanczosO H η k := by
              obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
              rw [lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbk, smul_smul]
              norm_cast
              simp [mul_inv_cancel₀ hbk]
            rw [lanczosW_eq H η k hk_prev, inner_sub_right, frobenius_inner_smul_right,
              ih' j hj (k - 1) (Nat.sub_le k 1), ite_eq_left_iff.mpr (fun _ ↦ by omega), mul_one,
              inner_liouville_right hH]
            have hLj : liouville H (lanczosO H η j) =
                lanczosW H η j + (lanczosB H η j : ℂ) • lanczosO H η (j - 1) := by
              rw [lanczosW_eq H η j (fun i hi ↦ hk_prev i (lt_trans hi hjlt))]
              abel
            rw [hLj, inner_add_left, frobenius_inner_smul_left, Complex.conj_ofReal]
            have hj_eq_W : lanczosW H η j = (lanczosB H η k : ℂ) • lanczosO H η k := by
              have : j = k - 1 := by omega
              rw [this, hWk_sub]
            rw [hj_eq_W, frobenius_inner_smul_left, Complex.conj_ofReal, ih' k le_rfl k le_rfl]
            simp only [↓reduceIte, mul_one]
            have hprev_orth : (lanczosB H η j : ℂ) * ⟪lanczosO H η (j - 1), lanczosO H η k⟫_ℂ =
                0 := by
              cases j with
              | zero => simp [lanczosB_zero]
              | succ j' =>
                  simp only [Nat.add_sub_cancel]
                  rw [ih' j' (by omega) k le_rfl, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
            rw [hprev_orth, add_zero, sub_self]
          · have hj1lt : j + 1 < k := by omega
            rw [lanczosW_eq H η k hk_prev, inner_sub_right, frobenius_inner_smul_right,
              ih' j hj (k - 1) (Nat.sub_le k 1), ite_eq_right_iff.mpr (fun h ↦ by omega),
              mul_zero, sub_zero, inner_liouville_right hH]
            have hLj : liouville H (lanczosO H η j) =
                lanczosW H η j + (lanczosB H η j : ℂ) • lanczosO H η (j - 1) := by
              rw [lanczosW_eq H η j (fun i hi ↦ hk_prev i (lt_trans hi hjlt))]
              abel
            have hj_eq_W : lanczosW H η j =
                (lanczosB H η (j + 1) : ℂ) • lanczosO H η (j + 1) := by
              have hbj1 : lanczosB H η (j + 1) ≠ 0 := hk_prev j hjlt
              rw [lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbj1, smul_smul]
              norm_cast
              simp [mul_inv_cancel₀ hbj1]
            rw [hLj, inner_add_left, hj_eq_W, frobenius_inner_smul_left,
              frobenius_inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
              ih' (j + 1) (le_of_lt hj1lt) k le_rfl,
              ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero, zero_add]
            cases j with
            | zero => simp [lanczosB_zero]
            | succ j' =>
                simp only [Nat.add_sub_cancel]
                rw [ih' j' (by omega) k le_rfl, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
      intro j hj l hl
      by_cases hjk1 : j = k + 1 <;> by_cases hlk1 : l = k + 1
      · subst hjk1; subst hlk1; simpa using hOk1_norm
      · subst hjk1
        have hl' : l ≤ k := by omega
        have h0 : ⟪lanczosO H η l, lanczosO H η (k + 1)⟫_ℂ = 0 := by
          rw [lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbk1,
            frobenius_inner_smul_right, hO_W_orth l hl', mul_zero]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ← inner_conj_symm, h0, map_zero]
      · subst hlk1
        have hj' : j ≤ k := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), lanczosO_succ,
          ite_eq_right_iff.mpr fun h ↦ absurd h hbk1, frobenius_inner_smul_right,
          hO_W_orth j hj', mul_zero]
      · exact ih' j (by omega) l (by omega)

/-- Real polynomial expansion `O_n = ∑_{j=0}^{⌊n/2⌋} c_j^{(n)} ℒ^{n - 2j} O_0`
(`\eqref{onstruc}`). -/
theorem exists_lanczosO_poly_expansion (H η : OpMat N) :
    ∀ n : ℕ, ∃ c : ℕ → ℝ,
      lanczosO H η n = ∑ j ∈ range (n / 2 + 1), (c j : ℂ) • liouvillePow H (n - 2 * j)
        (lanczosO H η 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
        refine ⟨fun _ ↦ 1, ?_⟩
        simp
    | succ k =>
        by_cases hbk : lanczosB H η (k + 1) = 0
        · refine ⟨fun _ ↦ 0, ?_⟩
          simp [lanczosO_succ, hbk]
        · rcases ih k (Nat.lt_succ_self k) with ⟨ck, hOk⟩
          cases k with
          | zero =>
              refine ⟨fun _ ↦ (lanczosB H η 1)⁻¹, ?_⟩
              rw [lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbk, lanczosW_zero]
              simp [liouvillePow_succ]
          | succ k' =>
              rcases ih k' (by omega) with ⟨ck', hOk'⟩
              have hbk' : lanczosB H η (k' + 1) ≠ 0 := by
                intro h0
                have hW0 : lanczosW H η (k' + 1) = 0 := by simp [lanczosW_succ, h0]
                have hbk0 : lanczosB H η (k' + 2) = 0 := by rw [lanczosB_succ, hW0, norm_zero]
                exact hbk hbk0
              let binv : ℝ := (lanczosB H η (k' + 2))⁻¹
              let c : ℕ → ℝ := fun j ↦
                binv * ((if j ≤ (k' + 1) / 2 then ck j else 0) -
                  lanczosB H η (k' + 1) * (if 1 ≤ j ∧ j - 1 ≤ k' / 2 then ck' (j - 1) else 0))
              refine ⟨c, ?_⟩
              rw [lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbk,
                lanczosW_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbk']
              rw [hOk, hOk']
              have hL : liouville H (∑ j ∈ range ((k' + 1) / 2 + 1),
                  (ck j : ℂ) • liouvillePow H (k' + 1 - 2 * j) (lanczosO H η 0)) =
                  ∑ j ∈ range ((k' + 1) / 2 + 1),
                    (ck j : ℂ) • liouvillePow H (k' + 2 - 2 * j) (lanczosO H η 0) := by
                rw [← liouvilleLM_apply, map_sum, Finset.sum_congr rfl]
                intro j hj
                have hjle : 2 * j ≤ k' + 1 := by
                  have := Finset.mem_range.mp hj; omega
                rw [map_smul, liouvilleLM_apply, ← liouvillePow_succ]
                congr 2
                omega
              rw [hL]
              have hshift :
                  ∑ j ∈ range (k' / 2 + 1), (ck' j : ℂ) •
                    liouvillePow H (k' - 2 * j) (lanczosO H η 0) =
                  ∑ j ∈ range ((k' + 2) / 2 + 1),
                    (if 1 ≤ j ∧ j - 1 ≤ k' / 2 then (ck' (j - 1) : ℂ) else 0) •
                      liouvillePow H (k' + 2 - 2 * j) (lanczosO H η 0) := by
                have hdiv : (k' + 2) / 2 = k' / 2 + 1 := by omega
                have h0 : ¬(1 ≤ (0 : ℕ) ∧ 0 - 1 ≤ k' / 2) := by omega
                conv_rhs =>
                  rw [hdiv, Finset.sum_range_succ']
                  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, zero_smul, add_zero]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hjle : 1 ≤ j + 1 ∧ j + 1 - 1 ≤ k' / 2 := by
                  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
                have hexp : k' - 2 * j = k' + 2 - 2 * (j + 1) := by omega
                rw [ite_eq_left_iff.mpr fun h ↦ absurd hjle h, hexp, Nat.add_sub_cancel]
              have hfirst :
                  ∑ j ∈ range ((k' + 1) / 2 + 1),
                    (ck j : ℂ) • liouvillePow H (k' + 2 - 2 * j) (lanczosO H η 0) =
                  ∑ j ∈ range ((k' + 2) / 2 + 1),
                    (if j ≤ (k' + 1) / 2 then (ck j : ℂ) else 0) •
                      liouvillePow H (k' + 2 - 2 * j) (lanczosO H η 0) := by
                have hle : (k' + 1) / 2 + 1 ≤ (k' + 2) / 2 + 1 := by omega
                rw [← Finset.sum_subset (Finset.range_mono hle)]
                · refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have : j ≤ (k' + 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                  simp [this]
                · intro j _ hjnot
                  have : ¬ j ≤ (k' + 1) / 2 := fun h ↦ hjnot (Finset.mem_range.mpr (by omega))
                  simp [this]
              rw [hfirst, hshift, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [c, binv, Complex.ofReal_mul, Complex.ofReal_sub]
              split_ifs <;> simp <;> module

/-- Stopping propagation: if `b_{k+1} = 0`, then `O_n = 0`, `W_n = 0`,
`b_{n+1} = 0` for all `n ≥ k + 1`, and every `ℒ^m O_0` lies in `span {O_0, …, O_k}`. -/
theorem lanczos_zero_of_stop {H η : OpMat N} {k : ℕ} (hstop : lanczosB H η (k + 1) = 0) :
    (∀ n ≥ k + 1, lanczosO H η n = 0 ∧ lanczosW H η n = 0 ∧ lanczosB H η (n + 1) = 0) ∧
      (∀ m : ℕ, liouvillePow H m (lanczosO H η 0) ∈
        Submodule.span ℂ ((fun j ↦ lanczosO H η j) '' Set.Iic k)) ∧
      (∀ M : ℕ, Module.End.krylovSubspace (liouvilleLM H) η M ≤
        Submodule.span ℂ ((fun j ↦ lanczosO H η j) '' Set.Iic k)) := by
  have hzero : ∀ n ≥ k + 1, lanczosO H η n = 0 ∧ lanczosW H η n = 0 ∧
      lanczosB H η (n + 1) = 0 := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero =>
        simp only [Nat.add_zero]
        have hO : lanczosO H η (k + 1) = 0 := by simp [lanczosO_succ, hstop]
        have hW : lanczosW H η (k + 1) = 0 := by simp [lanczosW_succ, hstop]
        have hB : lanczosB H η (k + 2) = 0 := by rw [lanczosB_succ, hW, norm_zero]
        exact ⟨hO, hW, hB⟩
    | succ d ih =>
        rcases ih (by omega) with ⟨_, _, hBd⟩
        have hidx : k + 1 + (d + 1) = (k + 1 + d) + 1 := by omega
        have hO : lanczosO H η (k + 1 + (d + 1)) = 0 := by
          rw [hidx, lanczosO_succ, hBd]; simp
        have hW : lanczosW H η (k + 1 + (d + 1)) = 0 := by
          rw [hidx, lanczosW_succ, hBd]; simp
        have hB : lanczosB H η (k + 1 + (d + 1) + 1) = 0 := by
          rw [lanczosB_succ, hW, norm_zero]
        exact ⟨hO, hW, hB⟩
  refine ⟨hzero, ?_⟩
  let S : Submodule ℂ (OpMat N) := Submodule.span ℂ ((fun j ↦ lanczosO H η j) '' Set.Iic k)
  have hmemO : ∀ j ≤ k, lanczosO H η j ∈ S := fun j hj ↦
    Submodule.subset_span ⟨j, hj, rfl⟩
  have hL_closed : ∀ j ≤ k, liouville H (lanczosO H η j) ∈ S := by
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      have hWk0 : lanczosW H η j = 0 := by
        rw [← norm_eq_zero, ← lanczosB_succ]
        exact hstop
      by_cases hj0 : j = 0
      · subst hj0; rw [← lanczosW_zero, hWk0]; exact S.zero_mem
      · have hjpred : j = (j - 1) + 1 := by omega
        by_cases hbj : lanczosB H η j = 0
        · have hOj : lanczosO H η j = 0 := by
            rw [hjpred, lanczosO_succ, ← hjpred, hbj]; simp
          rw [hOj, liouville_def, mul_zero, zero_mul, sub_zero]
          exact S.zero_mem
        · have hW : lanczosW H η j = liouville H (lanczosO H η j) -
              (lanczosB H η j : ℂ) • lanczosO H η (j - 1) := by
            rw [hjpred, lanczosW_succ, ← hjpred, ite_eq_right_iff.mpr fun h ↦ absurd h hbj]
          have hL_eq : liouville H (lanczosO H η j) =
              lanczosW H η j + (lanczosB H η j : ℂ) • lanczosO H η (j - 1) := by
            rw [hW]; abel
          rw [hL_eq, hWk0, zero_add]
          exact S.smul_mem _ (hmemO (j - 1) (by omega))
    · have hjlt : j < k := lt_of_le_of_ne hj hjk
      by_cases hbj1 : lanczosB H η (j + 1) = 0
      · have hWj0 : lanczosW H η j = 0 := by
          rw [← norm_eq_zero, ← lanczosB_succ]; exact hbj1
        by_cases hj0 : j = 0
        · subst hj0; rw [← lanczosW_zero, hWj0]; exact S.zero_mem
        · have hjpred : j = (j - 1) + 1 := by omega
          by_cases hbj : lanczosB H η j = 0
          · have hOj : lanczosO H η j = 0 := by
              rw [hjpred, lanczosO_succ, ← hjpred, hbj]; simp
            rw [hOj, liouville_def, mul_zero, zero_mul, sub_zero]
            exact S.zero_mem
          · have hW : lanczosW H η j = liouville H (lanczosO H η j) -
                (lanczosB H η j : ℂ) • lanczosO H η (j - 1) := by
              rw [hjpred, lanczosW_succ, ← hjpred, ite_eq_right_iff.mpr fun h ↦ absurd h hbj]
            rw [show liouville H (lanczosO H η j) =
                lanczosW H η j + (lanczosB H η j : ℂ) • lanczosO H η (j - 1) by rw [hW]; abel,
              hWj0, zero_add]
            exact S.smul_mem _ (hmemO (j - 1) (by omega))
      · have hWj : lanczosW H η j = (lanczosB H η (j + 1) : ℂ) • lanczosO H η (j + 1) := by
          rw [lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbj1, smul_smul]
          norm_cast
          simp [mul_inv_cancel₀ hbj1]
        by_cases hj0 : j = 0
        · subst hj0; rw [← lanczosW_zero, hWj]; exact S.smul_mem _ (hmemO 1 (by omega))
        · have hjpred : j = (j - 1) + 1 := by omega
          by_cases hbj : lanczosB H η j = 0
          · have hOj : lanczosO H η j = 0 := by
              rw [hjpred, lanczosO_succ, ← hjpred, hbj]; simp
            rw [hOj, liouville_def, mul_zero, zero_mul, sub_zero]
            exact S.zero_mem
          · have hW : lanczosW H η j = liouville H (lanczosO H η j) -
                (lanczosB H η j : ℂ) • lanczosO H η (j - 1) := by
              rw [hjpred, lanczosW_succ, ← hjpred, ite_eq_right_iff.mpr fun h ↦ absurd h hbj]
            rw [show liouville H (lanczosO H η j) =
                lanczosW H η j + (lanczosB H η j : ℂ) • lanczosO H η (j - 1) by rw [hW]; abel,
              hWj]
            exact S.add_mem (S.smul_mem _ (hmemO (j + 1) (by omega)))
              (S.smul_mem _ (hmemO (j - 1) (by omega)))
  have hS_stable : ∀ V ∈ S, liouville H V ∈ S := by
    intro V hV
    induction hV using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨j, hj, rfl⟩
        exact hL_closed j hj
    | zero => simp [liouville, S.zero_mem]
    | add x y _ _ hx hy =>
        rw [← liouvilleLM_apply, map_add, liouvilleLM_apply]
        exact S.add_mem hx hy
    | smul c x _ hx =>
        rw [← liouvilleLM_apply, map_smul, liouvilleLM_apply]
        exact S.smul_mem c hx
  have hpowO : ∀ m : ℕ, liouvillePow H m (lanczosO H η 0) ∈ S := by
    intro m
    induction m with
    | zero => exact hmemO 0 (Nat.zero_le k)
    | succ m ih => rw [liouvillePow_succ]; exact hS_stable _ ih
  refine ⟨hpowO, fun M ↦ ?_⟩
  rw [Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨j, -, rfl⟩
  dsimp only
  rw [← liouvillePow_linear_eq]
  by_cases hη0 : η = 0
  · subst hη0
    have hz : ∀ n : ℕ, liouvillePow H n (0 : OpMat N) = 0 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => simp [liouvillePow_succ, liouville_def, ih]
    rw [hz]; exact S.zero_mem
  · have hη_eq : η = (‖η‖ : ℂ) • lanczosO H η 0 := by
      rw [lanczosO_zero, smul_smul]
      norm_cast
      rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hη0), one_smul]
    have hpow_eq : liouvillePow H j η = (‖η‖ : ℂ) • liouvillePow H j (lanczosO H η 0) := by
      conv_lhs => rw [hη_eq]
      rw [liouvillePow_smul]
    rw [hpow_eq]
    exact S.smul_mem _ (hpowO j)

/-- Dimension / totality bound: for `N ≥ 1`, any `k` with `b_1, …, b_k ≠ 0`
satisfies `k + 1 < (N + 1) ^ 2` (in fact `k ≤ N * (N + 1)`, so `k + 1 ≤ N * (N + 1) + 1`). -/
theorem lanczos_length_lt_sq {H η : OpMat N} (hN : 1 ≤ N) (hH : H.IsHermitian)
    (hη : η.IsHermitian) (hη0 : η ≠ 0) {k : ℕ} (hk : ∀ j < k, lanczosB H η (j + 1) ≠ 0) :
    k + 1 < (N + 1) ^ 2 := by
  have horth := lanczosO_orthonormal hH hη hη0 k hk
  let U : OpMat N := (hH.eigenvectorUnitary : OpMat N)
  let D : OpMat N := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hHU : H = U * D * Uᴴ := by
    have hs := hH.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hs
  have hU_unit : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose] using h
  let diagMap : OpMat N →ₗ[ℂ] (Fin (N + 1) → ℂ) :=
    { toFun := fun V i ↦ (Uᴴ * V * U) i i
      map_add' := fun V W ↦ by
        ext i; simp [mul_add, add_mul]
      map_smul' := fun c V ↦ by
        ext i; simp }
  have hdiag_liouville : ∀ V : OpMat N, diagMap (liouville H V) = 0 := by
    intro V
    ext i
    simp only [diagMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, liouville]
    have hconj : Uᴴ * (H * V - V * H) * U = D * (Uᴴ * V * U) - (Uᴴ * V * U) * D := by
      have hUH : Uᴴ * H = D * Uᴴ := by
        calc Uᴴ * H = Uᴴ * (U * D * Uᴴ) := by rw [hHU]
          _ = (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = D * Uᴴ := by rw [hU_unit, Matrix.one_mul]
      have hHU' : H * U = U * D := by
        calc H * U = (U * D * Uᴴ) * U := by rw [hHU]
          _ = U * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = U * D := by rw [hU_unit, Matrix.mul_one]
      calc Uᴴ * (H * V - V * H) * U
          = Uᴴ * H * V * U - Uᴴ * V * (H * U) := by
              rw [mul_sub, sub_mul]; simp only [Matrix.mul_assoc]
        _ = (D * Uᴴ) * V * U - Uᴴ * V * (U * D) := by rw [hUH, hHU']
        _ = D * (Uᴴ * V * U) - (Uᴴ * V * U) * D := by simp only [Matrix.mul_assoc]
    rw [hconj, Matrix.sub_apply]
    simp [D, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  let kerD : Submodule ℂ (OpMat N) := LinearMap.ker diagMap
  have hdiag_surj : Function.Surjective diagMap := by
    intro f
    refine ⟨U * Matrix.diagonal f * Uᴴ, ?_⟩
    ext i
    simp only [diagMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hmul : Uᴴ * (U * Matrix.diagonal f * Uᴴ) * U = Matrix.diagonal f := by
      calc Uᴴ * (U * Matrix.diagonal f * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal f * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal f := by rw [hU_unit, Matrix.one_mul, Matrix.mul_one]
    rw [hmul, Matrix.diagonal_apply_eq]
  have hker_dim : Module.finrank ℂ kerD + (N + 1) = (N + 1) ^ 2 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker diagMap
    rw [LinearMap.range_eq_top.mpr hdiag_surj, finrank_top, Module.finrank_pi,
      Fintype.card_fin] at hrank
    have hmat_dim : Module.finrank ℂ (OpMat N) = (N + 1) ^ 2 := by
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
    change (N + 1) + Module.finrank ℂ kerD = Module.finrank ℂ (OpMat N) at hrank
    rw [hmat_dim] at hrank
    omega
  have hO_in_target : ∀ j : ℕ,
      lanczosO H η j ∈ Submodule.span ℂ {lanczosO H η 0} ⊔ kerD := by
    intro j
    rcases exists_lanczosO_poly_expansion H η j with ⟨c, hc⟩
    rw [hc]
    refine Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ ?_
    have hrle : 2 * r ≤ j := by have := Finset.mem_range.mp hr; omega
    cases hdiff : j - 2 * r with
    | zero => exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    | succ m =>
        rw [liouvillePow_succ]
        exact Submodule.mem_sup_right (hdiag_liouville _)
  have hspan_le : Submodule.span ℂ (Set.range fun j : Fin (k + 1) ↦ lanczosO H η j) ≤
      Submodule.span ℂ {lanczosO H η 0} ⊔ kerD :=
    Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hO_in_target j
  have hlinind : LinearIndependent ℂ (fun j : Fin (k + 1) ↦ lanczosO H η j) := by
    refine linearIndependent_iff'.mpr fun s g hg i his ↦ ?_
    have hinner := congr_arg (fun V ↦ ⟪lanczosO H η i, V⟫_ℂ) hg
    simp only [inner_zero_right, inner_sum] at hinner
    rw [Finset.sum_eq_single i] at hinner
    · rw [frobenius_inner_smul_right,
        horth i (Nat.lt_succ_iff.mp i.isLt) i (Nat.lt_succ_iff.mp i.isLt)] at hinner
      simpa using hinner
    · intro j _ hji
      rw [frobenius_inner_smul_right,
        horth i (Nat.lt_succ_iff.mp i.isLt) j (Nat.lt_succ_iff.mp j.isLt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.val_ne_of_ne hji.symm)), mul_zero]
    · intro hi; exact absurd his hi
  have hfin_span : Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun j : Fin (k + 1) ↦ lanczosO H η j)) = k + 1 := by
    rw [finrank_span_eq_card hlinind, Fintype.card_fin]
  have htarget_dim :
      Module.finrank ℂ
        (↥(Submodule.span ℂ ({lanczosO H η 0} : Set (OpMat N)) ⊔ kerD)) ≤
        1 + Module.finrank ℂ kerD := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℂ ({lanczosO H η 0} : Set (OpMat N))) kerD
    have hspan1 :
        Module.finrank ℂ (Submodule.span ℂ ({lanczosO H η 0} : Set (OpMat N))) ≤ 1 := by
      simpa using finrank_span_le_card ({lanczosO H η 0} : Set (OpMat N))
    omega
  have hle : k + 1 ≤ Module.finrank ℂ
      (↥(Submodule.span ℂ ({lanczosO H η 0} : Set (OpMat N)) ⊔ kerD)) := by
    rw [← hfin_span]
    exact Submodule.finrank_mono hspan_le
  nlinarith

end Lanczos

end

end Papers.arxiv_2403_06391
