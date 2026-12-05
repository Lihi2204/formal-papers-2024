module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julianne Chung, Scot M. Miller, Malena
   Sabate Landman, Arvind K. Saibaba, "Efficient hyperparameter estimation in Bayesian inverse
   problems using sample average approximation", arXiv:2412.02773,
   https://arxiv.org/abs/2412.02773v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Symmetric Lanczos Process, Spectral Enclosure, and Quadrature Exactness

Formalization of Section 3.2 and Section 3.4 (Algorithm 1, eqs. (164), (167), (188), (260)) of
Chung–Miller–Sabaté Landman–Saibaba (`arXiv:2412.02773`):

1. **Constructive symmetric Lanczos process (`symLanczos`)**: constructive 3-term Lanczos
   recurrence with breakdown step `lanczosStopStep`, producing basis matrix `lanczosBasisMat`,
   symmetric tridiagonal matrix `lanczosTridiag`, orthonormal columns `lanczos_orthonormal`,
   eq. (167) Lanczos recurrence `lanczos_recurrence`, and canonical `Matrix.IsArnoldiDecomp` /
   `Matrix.IsBiLanczosDecomp` bridges (handling the `arXiv.tex:178-179` indexing typos and
   lucky breakdown `δ_{i+1} = 0`).
2. **Rayleigh spectral enclosure and SPD preservation**: for any real symmetric matrix `M` and
   isometric compression `Vᵀ * M * V`, all compressed eigenvalues lie in
   `[hM.minEigenvalue, hM.maxEigenvalue]`, and `M.PosDef` implies
   `(lanczosTridiag M w (lanczosStopStep M w k)).PosDef`.
3. **Polynomial exactness and continuous functional calculus bounds**: Lanczos quadrature
   `lanczosQuad` (eq. (188)) and vector approximation `lanczosVecApprox` (eq. (260)), exact
   `cfc` equality under invariant-subspace breakdown, degree-`(2k - 1)` quadrature exactness
   and degree-`(k - 1)` vector exactness, and `2 * ‖w‖₂² * E` / `2 * ‖w‖₂ * E` uniform
   polynomial approximation bounds.
4. **Non-vacuity witness**: concrete `3 × 3` SPD tridiagonal matrix on `Fin 3` verifying 2 steps
   of `symLanczos`, orthonormality, SPD preservation, degree-`3` exactness, and degree-`4`
   sharpness.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_02773

open Polynomial
open scoped Matrix InnerProductSpace

/-! ### 1. Constructive Symmetric Lanczos Process -/

section LanczosRecurrence

variable {m : Type*} [Fintype m] [DecidableEq m]

private noncomputable def lanczosState (M : Matrix m m ℝ) (w : m → ℝ) :
    ℕ → EuclideanSpace ℝ m × EuclideanSpace ℝ m × ℝ
  | 0 => (‖WithLp.toLp 2 w‖⁻¹ • WithLp.toLp 2 w, 0, 0)
  | i + 1 =>
    let st := lanczosState M w i
    let vCur := st.1
    let vPrev := st.2.1
    let δCur := st.2.2
    let γ := ⟪vCur, M.toEuclideanLin vCur⟫_ℝ
    let r := M.toEuclideanLin vCur - γ • vCur - δCur • vPrev
    let δNext := ‖r‖
    let vNext := if δNext = 0 then 0 else δNext⁻¹ • r
    (vNext, vCur, δNext)

/-- The `i`-th Lanczos basis vector `v_i` (0-indexed; `v 0` normalizes `w` in `ℓ²`). -/
noncomputable def lanczosVec (M : Matrix m m ℝ) (w : m → ℝ) (i : ℕ) : EuclideanSpace ℝ m :=
  (lanczosState M w i).1

/-- Initial normalized Lanczos vector `v 0 = ‖w‖₂⁻¹ • w`. -/
@[simp, grind =]
theorem lanczosVec_zero (M : Matrix m m ℝ) (w : m → ℝ) :
    lanczosVec M w 0 = ‖WithLp.toLp 2 w‖⁻¹ • WithLp.toLp 2 w := by rfl

/-- The `i`-th Lanczos diagonal coefficient `γ_i = ⟪v_i, M v_i⟫`. -/
noncomputable def lanczosDiag (M : Matrix m m ℝ) (w : m → ℝ) (i : ℕ) : ℝ :=
  ⟪lanczosVec M w i, M.toEuclideanLin (lanczosVec M w i)⟫_ℝ

/-- Definitional expansion of `lanczosDiag`. -/
theorem lanczosDiag_def (M : Matrix m m ℝ) (w : m → ℝ) (i : ℕ) :
    lanczosDiag M w i = ⟪lanczosVec M w i, M.toEuclideanLin (lanczosVec M w i)⟫_ℝ := by rfl

/-- Evaluation of `lanczosDiag`. -/
@[simp, grind =]
theorem lanczosDiag_apply (M : Matrix m m ℝ) (w : m → ℝ) (i : ℕ) :
    lanczosDiag M w i = ⟪lanczosVec M w i, M.toEuclideanLin (lanczosVec M w i)⟫_ℝ := by rfl

/-- The `i`-th Lanczos off-diagonal norm `δ_i` (`δ 0 = 0`, `δ (i + 1) = ‖r_i‖`). -/
noncomputable def lanczosSubdiag (M : Matrix m m ℝ) (w : m → ℝ) (i : ℕ) : ℝ :=
  (lanczosState M w i).2.2

/-- Initial off-diagonal entry `δ 0 = 0`. -/
@[simp, grind =]
theorem lanczosSubdiag_zero (M : Matrix m m ℝ) (w : m → ℝ) :
    lanczosSubdiag M w 0 = 0 := by rfl

/-- The `i`-th Lanczos residual vector `r_i = M v_i - γ_i v_i - δ_i v_{i-1}`. -/
noncomputable def lanczosResidual (M : Matrix m m ℝ) (w : m → ℝ) (i : ℕ) :
    EuclideanSpace ℝ m :=
  M.toEuclideanLin (lanczosVec M w i) - lanczosDiag M w i • lanczosVec M w i -
    if i = 0 then 0 else lanczosSubdiag M w i • lanczosVec M w (i - 1)

/-- Definitional expansion of `lanczosResidual`. -/
theorem lanczosResidual_def (M : Matrix m m ℝ) (w : m → ℝ) (i : ℕ) :
    lanczosResidual M w i =
      M.toEuclideanLin (lanczosVec M w i) - lanczosDiag M w i • lanczosVec M w i -
        if i = 0 then 0 else lanczosSubdiag M w i • lanczosVec M w (i - 1) := by rfl

/-- Evaluation of `lanczosResidual`. -/
@[simp, grind =]
theorem lanczosResidual_apply (M : Matrix m m ℝ) (w : m → ℝ) (i : ℕ) :
    lanczosResidual M w i =
      M.toEuclideanLin (lanczosVec M w i) - lanczosDiag M w i • lanczosVec M w i -
        if i = 0 then 0 else lanczosSubdiag M w i • lanczosVec M w (i - 1) := by rfl

private lemma lanczosState_prev_term (M : Matrix m m ℝ) (w : m → ℝ) (i : ℕ) :
    (lanczosState M w i).2.2 • (lanczosState M w i).2.1 =
      if i = 0 then 0 else lanczosSubdiag M w i • lanczosVec M w (i - 1) := by
  cases i with
  | zero => simp [lanczosState]
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rfl

private lemma lanczosState_residual_eq (M : Matrix m m ℝ) (w : m → ℝ) (i : ℕ) :
    M.toEuclideanLin (lanczosState M w i).1 -
        ⟪(lanczosState M w i).1, M.toEuclideanLin (lanczosState M w i).1⟫_ℝ •
          (lanczosState M w i).1 -
        (lanczosState M w i).2.2 • (lanczosState M w i).2.1 =
      lanczosResidual M w i := by
  rw [lanczosResidual_apply, lanczosState_prev_term]; rfl

/-- Next off-diagonal norm `δ (i + 1) = ‖r_i‖`. -/
@[simp, grind =]
theorem lanczosSubdiag_succ (M : Matrix m m ℝ) (w : m → ℝ) (i : ℕ) :
    lanczosSubdiag M w (i + 1) = ‖lanczosResidual M w i‖ := by
  dsimp only [lanczosSubdiag, lanczosState]; rw [lanczosState_residual_eq]

/-- Next Lanczos basis vector `v (i + 1)`, zero-guarded on breakdown `δ (i + 1) = 0`. -/
@[simp, grind =]
theorem lanczosVec_succ (M : Matrix m m ℝ) (w : m → ℝ) (i : ℕ) :
    lanczosVec M w (i + 1) =
      if lanczosSubdiag M w (i + 1) = 0 then 0
      else (lanczosSubdiag M w (i + 1))⁻¹ • lanczosResidual M w i := by
  dsimp only [lanczosVec, lanczosState]
  rw [lanczosSubdiag_succ, lanczosState_residual_eq]

/-- Nonnegativity of the Lanczos subdiagonal weights `δ_i`. -/
theorem lanczosSubdiag_nonneg (M : Matrix m m ℝ) (w : m → ℝ) (i : ℕ) :
    0 ≤ lanczosSubdiag M w i := by
  cases i with
  | zero => simp
  | succ j => rw [lanczosSubdiag_succ]; exact norm_nonneg _

/-- Scaling `v_{i+1}` by `δ_{i+1}` recovers the Lanczos residual `r_i`, even at breakdown. -/
theorem lanczosSubdiag_smul_lanczosVec_succ (M : Matrix m m ℝ) (w : m → ℝ) (i : ℕ) :
    lanczosSubdiag M w (i + 1) • lanczosVec M w (i + 1) = lanczosResidual M w i := by
  rw [lanczosVec_succ]
  split_ifs with h0
  · rw [h0, zero_smul]
    exact (norm_eq_zero.mp (by rw [← lanczosSubdiag_succ, h0])).symm
  · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- Unconditional three-term Lanczos recurrence for every step `i`. -/
theorem lanczos_three_term_recurrence (M : Matrix m m ℝ) (w : m → ℝ) (i : ℕ) :
    M.toEuclideanLin (lanczosVec M w i) =
      (if i = 0 then 0 else lanczosSubdiag M w i • lanczosVec M w (i - 1)) +
        lanczosDiag M w i • lanczosVec M w i +
        lanczosSubdiag M w (i + 1) • lanczosVec M w (i + 1) := by
  rw [lanczosSubdiag_smul_lanczosVec_succ, lanczosResidual_apply]; abel

/-- First breakdown step `s ≤ k` (with `1 ≤ s` when `1 ≤ k`): earliest `s ∈ [1, k]` with
`δ_s = 0`, or `k` if `δ_1, …, δ_{k-1}` are all nonzero (and `0` when `k = 0`). -/
noncomputable def lanczosStopStep (M : Matrix m m ℝ) (w : m → ℝ) (k : ℕ) : ℕ :=
  if hk : k = 0 then 0
  else
    have hne : ((Finset.Icc 1 k).filter fun s ↦ lanczosSubdiag M w s = 0 ∨ s = k).Nonempty :=
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk, le_rfl⟩, Or.inr rfl⟩⟩
    ((Finset.Icc 1 k).filter fun s ↦ lanczosSubdiag M w s = 0 ∨ s = k).min' hne

/-- Definitional expansion of `lanczosStopStep`. -/
theorem lanczosStopStep_def (M : Matrix m m ℝ) (w : m → ℝ) (k : ℕ) :
    lanczosStopStep M w k =
      if hk : k = 0 then 0
      else
        have hne :
            ((Finset.Icc 1 k).filter fun s ↦ lanczosSubdiag M w s = 0 ∨ s = k).Nonempty :=
          ⟨k, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk, le_rfl⟩, Or.inr rfl⟩⟩
        ((Finset.Icc 1 k).filter fun s ↦ lanczosSubdiag M w s = 0 ∨ s = k).min' hne := by rfl

/-- Zero iterations produce stopping step `0`. -/
@[simp, grind =]
theorem lanczosStopStep_zero (M : Matrix m m ℝ) (w : m → ℝ) :
    lanczosStopStep M w 0 = 0 := by simp [lanczosStopStep_def]

/-- When `0 < k`, `0 < lanczosStopStep M w k`. -/
theorem lanczosStopStep_pos (M : Matrix m m ℝ) (w : m → ℝ) {k : ℕ} (hk : 0 < k) :
    0 < lanczosStopStep M w k := by
  have hk0 : k ≠ 0 := hk.ne'
  rw [lanczosStopStep_def]; simp only [hk0, ↓reduceDIte]
  have hmem := Finset.min'_mem
    ((Finset.Icc 1 k).filter fun s ↦ lanczosSubdiag M w s = 0 ∨ s = k)
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, le_rfl⟩, Or.inr rfl⟩⟩
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1

/-- `lanczosStopStep M w k ≤ k` for every `k`. -/
theorem lanczosStopStep_le (M : Matrix m m ℝ) (w : m → ℝ) (k : ℕ) :
    lanczosStopStep M w k ≤ k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [lanczosStopStep_def]; simp only [hk0, ↓reduceDIte]
    have hmem := Finset.min'_mem
      ((Finset.Icc 1 k).filter fun s ↦ lanczosSubdiag M w s = 0 ∨ s = k)
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, le_rfl⟩, Or.inr rfl⟩⟩
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2

/-- All subdiagonal entries `δ_t` with `1 ≤ t < lanczosStopStep M w k` are nonzero. -/
theorem lanczosSubdiag_ne_zero_of_lt_lanczosStopStep {M : Matrix m m ℝ} {w : m → ℝ}
    {k t : ℕ} (ht1 : 1 ≤ t) (ht : t < lanczosStopStep M w k) :
    lanczosSubdiag M w t ≠ 0 := by
  by_cases hk0 : k = 0
  · subst hk0; simp at ht
  · intro h0
    have hmem : t ∈ (Finset.Icc 1 k).filter fun s ↦ lanczosSubdiag M w s = 0 ∨ s = k :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, ht.le.trans (lanczosStopStep_le M w k)⟩,
        Or.inl h0⟩
    rw [lanczosStopStep_def] at ht; simp only [hk0, ↓reduceDIte] at ht
    exact ht.not_ge (Finset.min'_le _ t hmem)

/-- Early termination `lanczosStopStep M w k < k` implies `δ_s = 0` at `s = lanczosStopStep`. -/
theorem lanczosSubdiag_lanczosStopStep_eq_zero_of_lt {M : Matrix m m ℝ} {w : m → ℝ} {k : ℕ}
    (hlt : lanczosStopStep M w k < k) :
    lanczosSubdiag M w (lanczosStopStep M w k) = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hne : ((Finset.Icc 1 k).filter fun s ↦ lanczosSubdiag M w s = 0 ∨ s = k).Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, le_rfl⟩, Or.inr rfl⟩⟩
  have hmem := Finset.min'_mem _ hne
  have heq : lanczosStopStep M w k =
      ((Finset.Icc 1 k).filter fun s ↦ lanczosSubdiag M w s = 0 ∨ s = k).min' hne := by
    rw [lanczosStopStep_def]; simp only [hk0, ↓reduceDIte]
  rw [← heq] at hmem
  exact ((Finset.mem_filter.mp hmem).2).resolve_right hlt.ne

/-- If all `δ (j + 1) ≠ 0` for `j < k - 1`, then `lanczosStopStep M w k = k`. -/
theorem lanczosStopStep_eq_self_of_forall_ne_zero {M : Matrix m m ℝ} {w : m → ℝ} {k : ℕ}
    (hk : 0 < k) (hδ : ∀ j < k - 1, lanczosSubdiag M w (j + 1) ≠ 0) :
    lanczosStopStep M w k = k := by
  refine le_antisymm (lanczosStopStep_le M w k) ?_
  by_contra! hlt
  have hs1 := lanczosStopStep_pos M w hk
  have hne := hδ (lanczosStopStep M w k - 1) (by omega)
  rw [show lanczosStopStep M w k - 1 + 1 = lanczosStopStep M w k by omega] at hne
  exact hne (lanczosSubdiag_lanczosStopStep_eq_zero_of_lt hlt)

/-- The `m × s` matrix `V_s = [v_0, …, v_{s-1}]` of Lanczos basis vectors. -/
noncomputable def lanczosBasisMat (M : Matrix m m ℝ) (w : m → ℝ) (s : ℕ) : Matrix m (Fin s) ℝ :=
  Matrix.of fun i j ↦ (lanczosVec M w j.1).ofLp i

/-- Definitional expansion of `lanczosBasisMat`. -/
theorem lanczosBasisMat_def (M : Matrix m m ℝ) (w : m → ℝ) (s : ℕ) :
    lanczosBasisMat M w s = Matrix.of fun i j ↦ (lanczosVec M w j.1).ofLp i := by rfl

/-- Entrywise evaluation of `lanczosBasisMat`. -/
@[simp, grind =]
theorem lanczosBasisMat_apply (M : Matrix m m ℝ) (w : m → ℝ) (s : ℕ) (i : m) (j : Fin s) :
    lanczosBasisMat M w s i j = (lanczosVec M w j.1).ofLp i := by rfl

/-- The `s × s` symmetric tridiagonal Lanczos matrix `T_s` (eq. (164), corrected indexing). -/
noncomputable def lanczosTridiag (M : Matrix m m ℝ) (w : m → ℝ) (s : ℕ) :
    Matrix (Fin s) (Fin s) ℝ :=
  Matrix.symTridiag s (fun i ↦ lanczosDiag M w i.1) (fun i ↦ lanczosSubdiag M w (i.1 + 1))

/-- Definitional expansion of `lanczosTridiag`. -/
theorem lanczosTridiag_def (M : Matrix m m ℝ) (w : m → ℝ) (s : ℕ) :
    lanczosTridiag M w s =
      Matrix.symTridiag s (fun i ↦ lanczosDiag M w i.1)
        (fun i ↦ lanczosSubdiag M w (i.1 + 1)) := by rfl

/-- Entrywise evaluation of `lanczosTridiag`. -/
@[simp, grind =]
theorem lanczosTridiag_apply (M : Matrix m m ℝ) (w : m → ℝ) (s : ℕ) (i j : Fin s) :
    lanczosTridiag M w s i j =
      Matrix.symTridiag s (fun a ↦ lanczosDiag M w a.1)
        (fun a ↦ lanczosSubdiag M w (a.1 + 1)) i j := by rfl

/-- Every `lanczosTridiag` matrix is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_lanczosTridiag (M : Matrix m m ℝ) (w : m → ℝ) (s : ℕ) :
    (lanczosTridiag M w s).IsHermitian :=
  Matrix.isHermitian_symTridiag s _ _

/-- The `(s + 1) × s` rectangular tridiagonal Lanczos matrix `T_ext`. -/
noncomputable def lanczosRectTridiag (M : Matrix m m ℝ) (w : m → ℝ) (s : ℕ) :
    Matrix (Fin (s + 1)) (Fin s) ℝ :=
  Matrix.rectTridiagonal (fun j ↦ lanczosDiag M w j.1)
    (fun j ↦ lanczosSubdiag M w (j.1 + 1)) (fun j ↦ lanczosSubdiag M w (j.1 + 1))

/-- Definitional expansion of `lanczosRectTridiag`. -/
theorem lanczosRectTridiag_def (M : Matrix m m ℝ) (w : m → ℝ) (s : ℕ) :
    lanczosRectTridiag M w s =
      Matrix.rectTridiagonal (fun j ↦ lanczosDiag M w j.1)
        (fun j ↦ lanczosSubdiag M w (j.1 + 1)) (fun j ↦ lanczosSubdiag M w (j.1 + 1)) := by rfl

/-- Entrywise evaluation of `lanczosRectTridiag`. -/
@[simp, grind =]
theorem lanczosRectTridiag_apply (M : Matrix m m ℝ) (w : m → ℝ) (s : ℕ)
    (i : Fin (s + 1)) (j : Fin s) :
    lanczosRectTridiag M w s i j =
      Matrix.rectTridiagonal (fun a ↦ lanczosDiag M w a.1)
        (fun a ↦ lanczosSubdiag M w (a.1 + 1)) (fun a ↦ lanczosSubdiag M w (a.1 + 1)) i j := by rfl

/-- Constructive symmetric Lanczos algorithm (Algorithm 1): returns `(V_s, T_s)` at
`s = lanczosStopStep M w k`. -/
noncomputable def symLanczos (M : Matrix m m ℝ) (w : m → ℝ) (k : ℕ) :
    Matrix m (Fin (lanczosStopStep M w k)) ℝ ×
      Matrix (Fin (lanczosStopStep M w k)) (Fin (lanczosStopStep M w k)) ℝ :=
  (lanczosBasisMat M w (lanczosStopStep M w k), lanczosTridiag M w (lanczosStopStep M w k))

/-- Definitional expansion of `symLanczos`. -/
theorem symLanczos_def (M : Matrix m m ℝ) (w : m → ℝ) (k : ℕ) :
    symLanczos M w k =
      (lanczosBasisMat M w (lanczosStopStep M w k),
        lanczosTridiag M w (lanczosStopStep M w k)) := by rfl

/-- First component of `symLanczos` is `lanczosBasisMat`. -/
@[simp, grind =]
theorem symLanczos_fst (M : Matrix m m ℝ) (w : m → ℝ) (k : ℕ) :
    (symLanczos M w k).1 = lanczosBasisMat M w (lanczosStopStep M w k) := by rfl

/-- Second component of `symLanczos` is `lanczosTridiag`. -/
@[simp, grind =]
theorem symLanczos_snd (M : Matrix m m ℝ) (w : m → ℝ) (k : ℕ) :
    (symLanczos M w k).2 = lanczosTridiag M w (lanczosStopStep M w k) := by rfl

/-- Leading `s` columns of `lanczosBasisMat M w (s + 1)` equal `lanczosBasisMat M w s`. -/
@[simp, grind =]
theorem firstCols_lanczosBasisMat (M : Matrix m m ℝ) (w : m → ℝ) (s : ℕ) :
    (lanczosBasisMat M w (s + 1)).firstCols = lanczosBasisMat M w s := by
  ext i j
  rw [Matrix.firstCols_apply, lanczosBasisMat_apply, lanczosBasisMat_apply, Fin.val_castSucc]

/-- Leading `s × s` block of `lanczosRectTridiag M w s` equals `lanczosTridiag M w s`. -/
@[simp, grind =]
theorem topSquare_lanczosRectTridiag (M : Matrix m m ℝ) (w : m → ℝ) (s : ℕ) :
    (lanczosRectTridiag M w s).topSquare = lanczosTridiag M w s := by
  ext i j
  rw [Matrix.topSquare_apply, lanczosRectTridiag_apply, lanczosTridiag_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
    · rw [Matrix.rectTridiagonal_apply_superdiag _ _ _ h1]
      have hsucc := Matrix.symTridiag_succ (fun a : Fin s ↦ lanczosDiag M w a.1)
        (fun a : Fin (s - 1) ↦ lanczosSubdiag M w (a.1 + 1)) ⟨i.1, by omega⟩
      rw [show (⟨i.1, by omega⟩ : Fin s) = i from rfl,
        show (⟨i.1 + 1, by omega⟩ : Fin s) = j from Fin.ext h1] at hsucc
      exact hsucc.symm
    · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
      · rw [show i.castSucc = j.succ from Fin.ext (by simp [h2.symm]),
          Matrix.rectTridiagonal_apply_succ]
        have hpred := Matrix.symTridiag_pred (fun a : Fin s ↦ lanczosDiag M w a.1)
          (fun a : Fin (s - 1) ↦ lanczosSubdiag M w (a.1 + 1)) ⟨j.1, by omega⟩
        rw [show (⟨j.1 + 1, by omega⟩ : Fin s) = i from Fin.ext h2,
          show (⟨j.1, by omega⟩ : Fin s) = j from rfl] at hpred
        exact hpred.symm
      · have hij_val : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
        rw [Matrix.rectTridiagonal_apply_of_off_tridiag _ _ _ (by simp; omega),
          Matrix.symTridiag_eq_zero_of_dist_gt_one _ _ hij h1 h2]

/-- Selecting column `0` of `lanczosBasisMat` returns `v 0`. -/
theorem lanczosBasisMat_mulVec_single_zero (M : Matrix m m ℝ) (w : m → ℝ) {s : ℕ} (hs : 0 < s) :
    lanczosBasisMat M w s *ᵥ Pi.single ⟨0, hs⟩ 1 = (lanczosVec M w 0).ofLp := by
  ext i; simp [Matrix.mulVec_single]

omit [Fintype m] [DecidableEq m] in
private lemma toLp_ne_zero_of_ne_zero {w : m → ℝ} (hw : w ≠ 0) : WithLp.toLp 2 w ≠ 0 := fun h0 ↦
  hw (funext fun i ↦ by simpa using congrArg (fun x : EuclideanSpace ℝ m ↦ x.ofLp i) h0)

private lemma lanczos_orthonormal_strong {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {w : m → ℝ} (hw : w ≠ 0) :
    ∀ n : ℕ, (∀ t : ℕ, 1 ≤ t → t ≤ n → lanczosSubdiag M w t ≠ 0) →
      ‖lanczosVec M w n‖ = 1 ∧ ∀ j < n, ⟪lanczosVec M w j, lanczosVec M w n⟫_ℝ = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hδ
    cases n with
    | zero =>
      refine ⟨?_, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
      rw [lanczosVec_zero, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (toLp_ne_zero_of_ne_zero hw))]
    | succ i =>
      have h_prev : ∀ a ≤ i, ‖lanczosVec M w a‖ = 1 ∧
          ∀ b < a, ⟪lanczosVec M w b, lanczosVec M w a⟫_ℝ = 0 := fun a ha ↦
        ih a (Nat.lt_succ_of_le ha) fun t ht1 hta ↦ hδ t ht1 (hta.trans (Nat.le_succ_of_le ha))
      have h_inner_self : ∀ a ≤ i, ⟪lanczosVec M w a, lanczosVec M w a⟫_ℝ = 1 := fun a ha ↦ by
        rw [real_inner_self_eq_norm_sq, (h_prev a ha).1, one_pow]
      have h_orth : ∀ a ≤ i, ∀ b ≤ i, a ≠ b →
          ⟪lanczosVec M w a, lanczosVec M w b⟫_ℝ = 0 := fun a ha b hb hab ↦ by
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact (h_prev b hb).2 a hlt
        · exact (hab rfl).elim
        · rw [real_inner_comm]; exact (h_prev a ha).2 b hgt
      have hδ_succ : lanczosSubdiag M w (i + 1) ≠ 0 := hδ (i + 1) (Nat.le_add_left 1 i) le_rfl
      have hr_norm : ‖lanczosResidual M w i‖ ≠ 0 := by rwa [← lanczosSubdiag_succ M w i]
      have hnorm_succ : ‖lanczosVec M w (i + 1)‖ = 1 := by
        rw [lanczosVec_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hδ_succ), lanczosSubdiag_succ,
          norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr_norm]
      refine ⟨hnorm_succ, fun j hj ↦ ?_⟩
      rw [lanczosVec_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hδ_succ), inner_smul_right]
      suffices hjr : ⟪lanczosVec M w j, lanczosResidual M w i⟫_ℝ = 0 by rw [hjr, mul_zero]
      have hji : j ≤ i := Nat.lt_succ_iff.mp hj
      rw [lanczosResidual_apply, inner_sub_right, inner_sub_right, inner_smul_right]
      have hsym : Matrix.toEuclideanLin M |>.IsSymmetric :=
        Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
      by_cases hjeq : j = i
      · subst hjeq
        have hlast : ⟪lanczosVec M w j,
            if j = 0 then 0 else lanczosSubdiag M w j • lanczosVec M w (j - 1)⟫_ℝ = 0 := by
          split_ifs with hj0
          · exact inner_zero_right _
          · rw [inner_smul_right, h_orth j le_rfl (j - 1) (Nat.sub_le j 1) (by omega), mul_zero]
        rw [← lanczosDiag_apply, h_inner_self j le_rfl, mul_one, sub_self, zero_sub, hlast,
          neg_zero]
      · have hjlt : j < i := lt_of_le_of_ne hji hjeq
        have hj_vi : ⟪lanczosVec M w j, lanczosVec M w i⟫_ℝ = 0 := h_orth j hji i le_rfl hjeq
        rw [← hsym (lanczosVec M w j) (lanczosVec M w i), lanczos_three_term_recurrence M w j,
          inner_add_left, inner_add_left, hj_vi, mul_zero, sub_zero]
        have h_prev_vj : ⟪if j = 0 then 0
            else lanczosSubdiag M w j • lanczosVec M w (j - 1), lanczosVec M w i⟫_ℝ = 0 := by
          split_ifs with hj0
          · exact inner_zero_left _
          · rw [real_inner_smul_left,
              h_orth (j - 1) ((Nat.sub_le j 1).trans hji) i le_rfl (by omega), mul_zero]
        have h_vj_vi : ⟪lanczosDiag M w j • lanczosVec M w j, lanczosVec M w i⟫_ℝ = 0 := by
          rw [real_inner_smul_left, hj_vi, mul_zero]
        rw [h_prev_vj, zero_add, h_vj_vi, zero_add, real_inner_smul_left,
          ite_eq_right_iff.mpr (fun h : i = 0 ↦ by omega), inner_smul_right]
        by_cases hj_pred : j + 1 = i
        · subst hj_pred
          rw [Nat.add_sub_cancel, h_inner_self j hji, h_inner_self (j + 1) le_rfl, mul_one,
            sub_self]
        · rw [h_orth (j + 1) hjlt i le_rfl hj_pred,
            h_orth j hji (i - 1) (Nat.sub_le i 1) (by omega), mul_zero, mul_zero, sub_self]

private lemma lanczosBasisMat_transpose_mul_self_of_forall_ne_zero {M : Matrix m m ℝ}
    (hM : M.IsHermitian) {w : m → ℝ} (hw : w ≠ 0) {r : ℕ}
    (hδ : ∀ t : ℕ, 1 ≤ t → t < r → lanczosSubdiag M w t ≠ 0) :
    (lanczosBasisMat M w r)ᵀ * lanczosBasisMat M w r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : (∑ x : m, (lanczosBasisMat M w r)ᵀ i x * lanczosBasisMat M w r x j) =
      ⟪lanczosVec M w i.1, lanczosVec M w j.1⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm]
  rw [hinner]
  have hi := lanczos_orthonormal_strong hM hw i.1 fun t ht1 hti ↦ hδ t ht1 (hti.trans_lt i.2)
  have hj := lanczos_orthonormal_strong hM hw j.1 fun t ht1 htj ↦ hδ t ht1 (htj.trans_lt j.2)
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, real_inner_self_eq_norm_sq, hi.1, one_pow]
  · simp only [hij, ↓reduceIte]
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact hj.2 i.1 hlt
    · exact (hij (Fin.ext heq)).elim
    · rw [real_inner_comm]; exact hi.2 j.1 hgt

/-- Orthonormality of Lanczos basis vectors `v_j` up to `lanczosStopStep M w k`:
each `v_j` (`j < s`) has unit `ℓ²` norm and is orthogonal to earlier basis vectors. -/
theorem lanczosVec_norm_and_orth_of_lt {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {w : m → ℝ} (hw : w ≠ 0) {k j : ℕ} (hj : j < lanczosStopStep M w k) :
    ‖lanczosVec M w j‖ = 1 ∧ ∀ i < j, ⟪lanczosVec M w i, lanczosVec M w j⟫_ℝ = 0 :=
  lanczos_orthonormal_strong hM hw j fun _ ht1 htj ↦
    lanczosSubdiag_ne_zero_of_lt_lanczosStopStep ht1 (htj.trans_lt hj)

/-- **Orthonormal Lanczos basis** (`V_sᵀ V_s = I_s` at `s = lanczosStopStep M w k`). -/
theorem lanczos_orthonormal {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {w : m → ℝ} (hw : w ≠ 0) (k : ℕ) :
    (lanczosBasisMat M w (lanczosStopStep M w k))ᵀ *
      lanczosBasisMat M w (lanczosStopStep M w k) = 1 :=
  lanczosBasisMat_transpose_mul_self_of_forall_ne_zero hM hw fun _ ↦
    lanczosSubdiag_ne_zero_of_lt_lanczosStopStep

/-- Orthogonality of the next Lanczos vector `v_s` (`s = lanczosStopStep M w k`) against all
columns `v_j` (`j < s`), holding both on lucky breakdown (`δ_s = 0`, `v_s = 0`) and on
continuation (`δ_s ≠ 0`). -/
theorem lanczos_orth_next {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {w : m → ℝ} (hw : w ≠ 0) {k : ℕ} (hk : 0 < k) (j : Fin (lanczosStopStep M w k)) :
    ⟪lanczosVec M w j.1, lanczosVec M w (lanczosStopStep M w k)⟫_ℝ = 0 := by
  have hs : 0 < lanczosStopStep M w k := lanczosStopStep_pos M w hk
  by_cases hδ : lanczosSubdiag M w (lanczosStopStep M w k) = 0
  · have hvs : lanczosVec M w (lanczosStopStep M w k) = 0 := by
      conv_lhs => rw [show lanczosStopStep M w k = (lanczosStopStep M w k - 1) + 1 by omega]
      rw [lanczosVec_succ, show lanczosStopStep M w k - 1 + 1 = lanczosStopStep M w k by omega,
        ite_eq_left_iff.mpr fun h ↦ absurd hδ h]
    rw [hvs, inner_zero_right]
  · refine (lanczos_orthonormal_strong hM hw (lanczosStopStep M w k) fun t ht1 hts ↦ ?_).2 j.1 j.2
    rcases eq_or_lt_of_le hts with rfl | hlt
    · exact hδ
    · exact lanczosSubdiag_ne_zero_of_lt_lanczosStopStep ht1 hlt

private lemma lanczos_mul_col_eq (M : Matrix m m ℝ) (w : m → ℝ) (s : ℕ) (i : m) (j : Fin s) :
    (M * lanczosBasisMat M w s) i j =
      (lanczosBasisMat M w s * lanczosTridiag M w s) i j +
        if j.1 + 1 = s then lanczosSubdiag M w s * (lanczosVec M w s).ofLp i else 0 := by
  have lhs_eq : (M * lanczosBasisMat M w s) i j =
      (M.toEuclideanLin (lanczosVec M w j.1)).ofLp i := by
    simp [Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [lhs_eq, lanczos_three_term_recurrence M w j.1]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Matrix.mul_apply]
  have hsum : (∑ l : Fin s, lanczosBasisMat M w s i l * lanczosTridiag M w s l j) =
      (if j.1 = 0 then 0 else lanczosSubdiag M w j.1 * (lanczosVec M w (j.1 - 1)).ofLp i) +
        lanczosDiag M w j.1 * (lanczosVec M w j.1).ofLp i +
        (if j.1 + 1 < s then lanczosSubdiag M w (j.1 + 1) * (lanczosVec M w (j.1 + 1)).ofLp i
          else 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hdiag : lanczosBasisMat M w s i j * lanczosTridiag M w s j j =
        lanczosDiag M w j.1 * (lanczosVec M w j.1).ofLp i := by
      rw [lanczosBasisMat_apply, lanczosTridiag_apply, Matrix.symTridiag_apply_self, mul_comm]
    have herase : (∑ l ∈ Finset.univ.erase j,
        lanczosBasisMat M w s i l * lanczosTridiag M w s l j) =
        (∑ l ∈ Finset.univ.erase j, if l.1 + 1 = j.1 then
          lanczosBasisMat M w s i l * lanczosTridiag M w s l j else 0) +
        (∑ l ∈ Finset.univ.erase j, if j.1 + 1 = l.1 then
          lanczosBasisMat M w s i l * lanczosTridiag M w s l j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      by_cases h1 : l.1 + 1 = j.1
      · simp [h1, show j.1 + 1 ≠ l.1 by omega]
      · by_cases h2 : j.1 + 1 = l.1
        · simp [h1, h2]
        · simp [h1, h2, lanczosTridiag_apply,
            Matrix.symTridiag_eq_zero_of_dist_gt_one _ _ hlj h1 h2]
    have hleft : (∑ l ∈ Finset.univ.erase j, if l.1 + 1 = j.1 then
        lanczosBasisMat M w s i l * lanczosTridiag M w s l j else 0) =
        if j.1 = 0 then 0 else lanczosSubdiag M w j.1 * (lanczosVec M w (j.1 - 1)).ofLp i := by
      split_ifs with hj0
      · exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      · let lp : Fin s := ⟨j.1 - 1, by omega⟩
        rw [Finset.sum_eq_single lp]
        · have hp : lp.1 + 1 = j.1 := by dsimp [lp]; omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, lanczosBasisMat_apply, lanczosTridiag_apply]
          have hsucc := Matrix.symTridiag_succ (fun a : Fin s ↦ lanczosDiag M w a.1)
            (fun a : Fin (s - 1) ↦ lanczosSubdiag M w (a.1 + 1)) ⟨j.1 - 1, by omega⟩
          rw [show (⟨j.1 - 1, by omega⟩ : Fin s) = lp from rfl,
            show (⟨j.1 - 1 + 1, by omega⟩ : Fin s) = j from Fin.ext hp] at hsucc
          rw [hsucc]; dsimp [lp]; rw [hp, mul_comm]
        · intro l _ hne
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp [lp]; omega)) hne
        · intro hnm
          exact absurd (Finset.mem_erase.mpr ⟨fun h ↦ by
            have := congrArg Fin.val h; dsimp [lp] at this; omega, Finset.mem_univ lp⟩) hnm
    have hright : (∑ l ∈ Finset.univ.erase j, if j.1 + 1 = l.1 then
        lanczosBasisMat M w s i l * lanczosTridiag M w s l j else 0) =
        if j.1 + 1 < s then lanczosSubdiag M w (j.1 + 1) * (lanczosVec M w (j.1 + 1)).ofLp i
          else 0 := by
      split_ifs with hjs
      · let ln : Fin s := ⟨j.1 + 1, hjs⟩
        rw [Finset.sum_eq_single ln]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, lanczosBasisMat_apply,
            lanczosTridiag_apply]
          have hpred := Matrix.symTridiag_pred (fun a : Fin s ↦ lanczosDiag M w a.1)
            (fun a : Fin (s - 1) ↦ lanczosSubdiag M w (a.1 + 1)) ⟨j.1, by omega⟩
          rw [show (⟨j.1 + 1, by omega⟩ : Fin s) = ln from rfl,
            show (⟨j.1, by omega⟩ : Fin s) = j from rfl] at hpred
          rw [hpred]; dsimp [ln]; rw [mul_comm]
        · intro l _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hne
        · intro hnm
          exact absurd (Finset.mem_erase.mpr ⟨fun h ↦ by
            have := congrArg Fin.val h; dsimp [ln] at this; omega, Finset.mem_univ ln⟩) hnm
      · exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hdiag, herase, hleft, hright]; ring
  rw [hsum]
  have hprev_eq : (if j.1 = 0 then (0 : EuclideanSpace ℝ m)
      else lanczosSubdiag M w j.1 • lanczosVec M w (j.1 - 1)).ofLp i =
      if j.1 = 0 then 0 else lanczosSubdiag M w j.1 * (lanczosVec M w (j.1 - 1)).ofLp i := by
    split_ifs <;> simp [smul_eq_mul]
  rw [hprev_eq]
  by_cases hlast : j.1 + 1 = s
  · simp [hlast]
  · simp [hlast, show j.1 + 1 < s by omega]

/-- **Matrix Lanczos three-term recurrence** (`arXiv.tex:167`, eq. `Lancrec`):
for any `0 < s` (in particular `s = lanczosStopStep M w k` when `0 < k`),
`M V_s = V_s T_s + δ_s v_s e_{s-1}ᵀ`. -/
theorem lanczos_recurrence (M : Matrix m m ℝ) (w : m → ℝ) {s : ℕ} (hs : 0 < s) :
    M * lanczosBasisMat M w s =
      lanczosBasisMat M w s * lanczosTridiag M w s +
        lanczosSubdiag M w s •
          Matrix.vecMulVec (lanczosVec M w s).ofLp (Pi.single ⟨s - 1, by omega⟩ 1) := by
  ext i j
  rw [Matrix.add_apply, lanczos_mul_col_eq, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  congr 1
  by_cases hj : j.1 + 1 = s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h,
      show j = ⟨s - 1, by omega⟩ from Fin.ext (by dsimp; omega), Pi.single_eq_same, mul_one]
  · have hjne : j ≠ ⟨s - 1, by omega⟩ :=
      fun h ↦ hj (by have := congrArg Fin.val h; dsimp at this; omega)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, Pi.single_eq_of_ne hjne, mul_zero, mul_zero]

/-- **Rectangular Lanczos recurrence**: `M V_s = V_{s+1} T_{ext,s}` unconditionally for every `s`.
-/
theorem lanczos_rect_recurrence (M : Matrix m m ℝ) (w : m → ℝ) (s : ℕ) :
    M * lanczosBasisMat M w s = lanczosBasisMat M w (s + 1) * lanczosRectTridiag M w s := by
  ext i j
  rw [lanczos_mul_col_eq]
  conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  have htop : (∑ l : Fin s,
      lanczosBasisMat M w (s + 1) i l.castSucc * lanczosRectTridiag M w s l.castSucc j) =
      (lanczosBasisMat M w s * lanczosTridiag M w s) i j := by
    rw [Matrix.mul_apply, ← topSquare_lanczosRectTridiag]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.topSquare_apply, lanczosBasisMat_apply, lanczosBasisMat_apply, Fin.val_castSucc]
  rw [htop]; congr 1
  rw [lanczosBasisMat_apply, Fin.val_last, lanczosRectTridiag_apply]
  by_cases hj : j.1 + 1 = s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h,
      show Fin.last s = j.succ from Fin.ext (by simp [hj.symm]),
      Matrix.rectTridiagonal_apply_succ, hj, mul_comm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj,
      Matrix.rectTridiagonal_apply_of_off_tridiag _ _ _ (by simp; omega), mul_zero]

/-- Invariant-subspace breakdown identity: when `δ_s = 0`, `M V_s = V_s T_s` exactly. -/
theorem lanczos_mul_eq_of_breakdown (M : Matrix m m ℝ) (w : m → ℝ) {s : ℕ}
    (hδ : lanczosSubdiag M w s = 0) :
    M * lanczosBasisMat M w s = lanczosBasisMat M w s * lanczosTridiag M w s := by
  ext i j; rw [lanczos_mul_col_eq, hδ]; simp

/-- **Canonical Arnoldi decomposition bridge**: at `s = lanczosStopStep M w k`,
`(V_s, T_s, δ_s, v_s)` forms a canonical `Matrix.IsArnoldiDecomp` for `M`. -/
theorem isArnoldiDecomp_lanczos {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {w : m → ℝ} (hw : w ≠ 0) (k : ℕ) :
    M.IsArnoldiDecomp
      (lanczosBasisMat M w (lanczosStopStep M w k))
      (lanczosTridiag M w (lanczosStopStep M w k))
      (lanczosSubdiag M w (lanczosStopStep M w k))
      (lanczosVec M w (lanczosStopStep M w k)) := by
  rw [Matrix.isArnoldiDecomp_iff]
  have hQ : (lanczosBasisMat M w (lanczosStopStep M w k))ᴴ *
      lanczosBasisMat M w (lanczosStopStep M w k) = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact lanczos_orthonormal hM hw k
  have horth : (lanczosBasisMat M w (lanczosStopStep M w k))ᴴ.toEuclideanLin
      (lanczosVec M w (lanczosStopStep M w k)) = 0 := by
    apply WithLp.ofLp_injective 2; ext j
    by_cases hk : 0 < k
    · have hj := lanczos_orth_next hM hw hk j
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hj
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hj
    · have hk0 : k = 0 := by omega
      subst hk0; exact Fin.elim0 (lanczosStopStep_zero M w ▸ j)
  have hnorm : ‖lanczosVec M w (lanczosStopStep M w k)‖ = 0 ∨
      ‖lanczosVec M w (lanczosStopStep M w k)‖ = 1 := by
    set s := lanczosStopStep M w k
    by_cases hs0 : s = 0
    · right
      rw [hs0, lanczosVec_zero, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (toLp_ne_zero_of_ne_zero hw))]
    · by_cases hδ : lanczosSubdiag M w s = 0
      · left
        conv_lhs => rw [show s = (s - 1) + 1 by omega]
        rw [lanczosVec_succ, show s - 1 + 1 = s by omega,
          ite_eq_left_iff.mpr fun h ↦ absurd hδ h, norm_zero]
      · right
        refine (lanczos_orthonormal_strong hM hw s fun t ht1 hts ↦ ?_).1
        rcases eq_or_lt_of_le hts with rfl | hlt
        · exact hδ
        · exact lanczosSubdiag_ne_zero_of_lt_lanczosStopStep ht1 hlt
  have hHess : (lanczosTridiag M w (lanczosStopStep M w k)).IsUpperHessenberg := by
    rw [← topSquare_lanczosRectTridiag, lanczosRectTridiag_def]
    exact (Matrix.isRectUpperHessenberg_rectTridiagonal _ _ _).topSquare_isUpperHessenberg
  refine ⟨hQ, horth, hnorm, hHess, ?_⟩
  ext i j; rw [Matrix.add_apply, Matrix.of_apply, lanczos_mul_col_eq]

/-- **Canonical symmetric bi-Lanczos bridge**: when `lanczosSubdiag M w s ≠ 0`
(`s = lanczosStopStep M w k`), `(V_{s+1}, V_{s+1}, T_{ext,s})` satisfies `Matrix.IsBiLanczosDecomp`.
-/
theorem isBiLanczosDecomp_lanczos {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {w : m → ℝ} (hw : w ≠ 0) {k : ℕ}
    (hδ : lanczosSubdiag M w (lanczosStopStep M w k) ≠ 0) :
    M.IsBiLanczosDecomp
      (lanczosBasisMat M w (lanczosStopStep M w k + 1))
      (lanczosBasisMat M w (lanczosStopStep M w k + 1))
      (lanczosRectTridiag M w (lanczosStopStep M w k)) := by
  rw [Matrix.isBiLanczosDecomp_iff, Matrix.isBiorthogonalPair_iff,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨lanczosBasisMat_transpose_mul_self_of_forall_ne_zero hM hw fun t ht1 hlt ↦ ?_,
    by rw [lanczosRectTridiag_def]; exact Matrix.isRectTridiagonal_rectTridiagonal _ _ _,
    by rw [firstCols_lanczosBasisMat]; exact lanczos_rect_recurrence M w _⟩
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
  · exact hδ
  · exact lanczosSubdiag_ne_zero_of_lt_lanczosStopStep ht1 hlt'

end LanczosRecurrence

/-! ### 2. Rayleigh Spectral Enclosure and SPD Preservation -/

section RayleighAndSPD

variable {m : Type*} [Fintype m]

private lemma isHermitian_eigenvalues_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (j : n) :
    hA.eigenvalues j = hB.eigenvalues j := by
  subst h; rfl

/-- **Rayleigh spectral enclosure for isometric compressions**: for any real symmetric matrix `M`
on `[Nonempty m]` and any `V : Matrix m (Fin s) ℝ` with `Vᵀ * V = 1`, every eigenvalue of
`Vᵀ * M * V` lies in `[hM.minEigenvalue, hM.maxEigenvalue]`. -/
theorem eigenvalues_compression_mem_Icc [DecidableEq m] [Nonempty m]
    {M : Matrix m m ℝ} (hM : M.IsHermitian) {s : ℕ} {V : Matrix m (Fin s) ℝ}
    (hV : Vᵀ * V = 1) (j : Fin s) :
    let hC : (Vᵀ * M * V).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_mul V hM
    hC.eigenvalues j ∈ Set.Icc hM.minEigenvalue hM.maxEigenvalue := by
  intro hC
  have hVH : Vᴴ * V = 1 := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV
  have hCH : (Vᴴ * M * V).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul V hM
  have hinter : Matrix.Interlaces hCH hM := Matrix.Interlaces.conjTranspose_mul_mul hM hVH
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin s)))
  let idx : Fin (Fintype.card (Fin s)) := (e.symm j).rev
  have heig : hC.eigenvalues j = hCH.eigenvaluesInc idx := by
    rw [isHermitian_eigenvalues_congr
        (by rw [Matrix.conjTranspose_eq_transpose_of_trivial]) hC hCH j,
      Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev,
      ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hCH, Equiv.apply_symm_apply]
  rw [heig, Set.mem_Icc]
  exact ⟨(hM.minEigenvalue_le_eigenvaluesInc _).trans (hinter.le_eigenvaluesInc idx),
    (hinter.eigenvaluesInc_le idx).trans (hM.eigenvaluesInc_le_maxEigenvalue _)⟩

/-- **Positive-definiteness preservation under isometric compression**: if `M.PosDef` and
`Vᵀ * V = 1`, then `(Vᵀ * M * V).PosDef`. -/
theorem posDef_compression {n : Type*} [Finite n] [DecidableEq n]
    {M : Matrix m m ℝ} (hM : M.PosDef) {V : Matrix m n ℝ} (hV : Vᵀ * V = 1) :
    (Vᵀ * M * V).PosDef := by
  let _ := Fintype.ofFinite n
  have hinj : Function.Injective V.mulVec := fun x y hxy ↦ by
    have hmul : (Vᵀ * V) *ᵥ x = (Vᵀ * V) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
    simpa only [hV, Matrix.one_mulVec] using hmul
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_mul V hM.1, fun x hx ↦ ?_⟩
  have hVx : V *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (by rw [h0, Matrix.mulVec_zero]))
  rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← star_trivial (V *ᵥ x)]
  exact hM.2 hVx

/-- **Galerkin compression identity**: `T_s = V_sᵀ * M * V_s` at `s = lanczosStopStep M w k`. -/
theorem lanczosTridiag_eq_compression [DecidableEq m] {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {w : m → ℝ} (hw : w ≠ 0) (k : ℕ) :
    lanczosTridiag M w (lanczosStopStep M w k) =
      (lanczosBasisMat M w (lanczosStopStep M w k))ᵀ * M *
        lanczosBasisMat M w (lanczosStopStep M w k) := by
  have h := (isArnoldiDecomp_lanczos hM hw k).conjTranspose_mul_mul
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, eq_comm] at h

/-- **SPD preservation of the Lanczos tridiagonal matrix**: if `M.PosDef` and `w ≠ 0`, then
`lanczosTridiag M w (lanczosStopStep M w k)` is symmetric positive definite (`PosDef`). -/
theorem posDef_lanczosTridiag [DecidableEq m] {M : Matrix m m ℝ} (hM : M.PosDef)
    {w : m → ℝ} (hw : w ≠ 0) (k : ℕ) :
    (lanczosTridiag M w (lanczosStopStep M w k)).PosDef := by
  rw [lanczosTridiag_eq_compression hM.isHermitian hw k]
  exact posDef_compression hM (lanczos_orthonormal hM.isHermitian hw k)

/-- **Spectral enclosure of the Lanczos tridiagonal matrix**: for any real symmetric `M` on
`[Nonempty m]` and `w ≠ 0`, every eigenvalue of `lanczosTridiag M w (lanczosStopStep M w k)` lies
in `[hM.minEigenvalue, hM.maxEigenvalue]`. -/
theorem eigenvalues_lanczosTridiag_mem_Icc [DecidableEq m] [Nonempty m]
    {M : Matrix m m ℝ} (hM : M.IsHermitian) {w : m → ℝ} (hw : w ≠ 0) (k : ℕ)
    (j : Fin (lanczosStopStep M w k)) :
    (isHermitian_lanczosTridiag M w (lanczosStopStep M w k)).eigenvalues j ∈
      Set.Icc hM.minEigenvalue hM.maxEigenvalue := by
  have hcomp := eigenvalues_compression_mem_Icc hM (lanczos_orthonormal hM hw k) j
  dsimp only at hcomp
  rwa [isHermitian_eigenvalues_congr (lanczosTridiag_eq_compression hM hw k) _ _ j]

end RayleighAndSPD

/-! ### 3. Quadrature & Vector Approximations, Exactness, and Uniform Bounds -/

section QuadratureAndVectorApprox

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Lanczos quadrature approximation** (`arXiv.tex:188`, eq. `eqn:lanczoslog`):
approximates `wᵀ f(M) w` by `‖w‖₂² (f(T_s))_{0,0}` at `s = lanczosStopStep M w k` (`0` if `s = 0`).
-/
noncomputable def lanczosQuad (M : Matrix m m ℝ) (w : m → ℝ) (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  if h : 0 < lanczosStopStep M w k then
    ‖WithLp.toLp 2 w‖ ^ 2 *
      cfc f (lanczosTridiag M w (lanczosStopStep M w k)) ⟨0, h⟩ ⟨0, h⟩
  else 0

/-- Definitional expansion of `lanczosQuad`. -/
theorem lanczosQuad_def (M : Matrix m m ℝ) (w : m → ℝ) (k : ℕ) (f : ℝ → ℝ) :
    lanczosQuad M w k f =
      if h : 0 < lanczosStopStep M w k then
        ‖WithLp.toLp 2 w‖ ^ 2 *
          cfc f (lanczosTridiag M w (lanczosStopStep M w k)) ⟨0, h⟩ ⟨0, h⟩
      else 0 := by rfl

/-- Zero iterations produce `lanczosQuad M w 0 f = 0`. -/
@[simp, grind =]
theorem lanczosQuad_zero (M : Matrix m m ℝ) (w : m → ℝ) (f : ℝ → ℝ) :
    lanczosQuad M w 0 f = 0 := by simp [lanczosQuad_def]

/-- **Lanczos matrix-function vector approximation** (`arXiv.tex:260`, eq. `eqn:lanczossqrt`):
approximates `f(M) w` by `‖w‖₂ V_s (f(T_s) e_0)` at `s = lanczosStopStep M w k` (`0` if `s = 0`).
-/
noncomputable def lanczosVecApprox (M : Matrix m m ℝ) (w : m → ℝ) (k : ℕ) (f : ℝ → ℝ) :
    m → ℝ :=
  if h : 0 < lanczosStopStep M w k then
    ‖WithLp.toLp 2 w‖ •
      (lanczosBasisMat M w (lanczosStopStep M w k) *ᵥ
        (cfc f (lanczosTridiag M w (lanczosStopStep M w k)) *ᵥ Pi.single ⟨0, h⟩ 1))
  else 0

/-- Definitional expansion of `lanczosVecApprox`. -/
theorem lanczosVecApprox_def (M : Matrix m m ℝ) (w : m → ℝ) (k : ℕ) (f : ℝ → ℝ) :
    lanczosVecApprox M w k f =
      if h : 0 < lanczosStopStep M w k then
        ‖WithLp.toLp 2 w‖ •
          (lanczosBasisMat M w (lanczosStopStep M w k) *ᵥ
            (cfc f (lanczosTridiag M w (lanczosStopStep M w k)) *ᵥ Pi.single ⟨0, h⟩ 1))
      else 0 := by rfl

/-- Zero iterations produce `lanczosVecApprox M w 0 f = 0`. -/
@[simp, grind =]
theorem lanczosVecApprox_zero (M : Matrix m m ℝ) (w : m → ℝ) (f : ℝ → ℝ) :
    lanczosVecApprox M w 0 f = 0 := by simp [lanczosVecApprox_def]

private lemma norm_smul_lanczosVec_zero {M : Matrix m m ℝ} {w : m → ℝ} (hw : w ≠ 0) :
    ‖WithLp.toLp 2 w‖ • (lanczosVec M w 0).ofLp = w := by
  have hnorm : ‖WithLp.toLp 2 w‖ ≠ 0 := norm_ne_zero_iff.mpr (toLp_ne_zero_of_ne_zero hw)
  ext i
  rw [lanczosVec_zero]
  simp [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hnorm]

private lemma single_dotProduct_mulVec_single {s : ℕ} (hs : 0 < s)
    (A : Matrix (Fin s) (Fin s) ℝ) :
    Pi.single ⟨0, hs⟩ 1 ⬝ᵥ (A *ᵥ Pi.single ⟨0, hs⟩ 1) = A ⟨0, hs⟩ ⟨0, hs⟩ := by
  simp [Matrix.mulVec_single]

/-- **Exact `cfc` vector equality at lucky breakdown**: when `0 < k` and
`lanczosSubdiag M w (lanczosStopStep M w k) = 0`, `lanczosVecApprox M w k f = cfc f M *ᵥ w`
for every `f : ℝ → ℝ`. -/
theorem lanczosVecApprox_eq_cfc_of_breakdown {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {w : m → ℝ} (hw : w ≠ 0) {k : ℕ} (hk : 0 < k)
    (hδ : lanczosSubdiag M w (lanczosStopStep M w k) = 0) (f : ℝ → ℝ) :
    lanczosVecApprox M w k f = cfc f M *ᵥ w := by
  have hs : 0 < lanczosStopStep M w k := lanczosStopStep_pos M w hk
  have hinter : cfc f M * lanczosBasisMat M w (lanczosStopStep M w k) =
      lanczosBasisMat M w (lanczosStopStep M w k) *
        cfc f (lanczosTridiag M w (lanczosStopStep M w k)) :=
    hM.cfc_mul_eq_mul_cfc (isHermitian_lanczosTridiag M w _)
      (lanczos_mul_eq_of_breakdown M w hδ) f
  rw [lanczosVecApprox_def]
  simp only [hs, ↓reduceDIte]
  rw [Matrix.mulVec_mulVec, ← hinter, ← Matrix.mulVec_mulVec,
    lanczosBasisMat_mulVec_single_zero M w hs, ← Matrix.mulVec_smul, norm_smul_lanczosVec_zero hw]

/-- **Exact `cfc` quadratic-form equality at lucky breakdown**: when `0 < k` and
`lanczosSubdiag M w (lanczosStopStep M w k) = 0`, `lanczosQuad M w k f = w ⬝ᵥ (cfc f M *ᵥ w)`
for every `f : ℝ → ℝ`. -/
theorem lanczosQuad_eq_quadForm_cfc_of_breakdown {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {w : m → ℝ} (hw : w ≠ 0) {k : ℕ} (hk : 0 < k)
    (hδ : lanczosSubdiag M w (lanczosStopStep M w k) = 0) (f : ℝ → ℝ) :
    lanczosQuad M w k f = w ⬝ᵥ (cfc f M *ᵥ w) := by
  have hs : 0 < lanczosStopStep M w k := lanczosStopStep_pos M w hk
  rw [← lanczosVecApprox_eq_cfc_of_breakdown hM hw hk hδ f, lanczosQuad_def, lanczosVecApprox_def]
  simp only [hs, ↓reduceDIte]
  have hw_eq : w = ‖WithLp.toLp 2 w‖ •
      (lanczosBasisMat M w (lanczosStopStep M w k) *ᵥ Pi.single ⟨0, hs⟩ 1) := by
    rw [lanczosBasisMat_mulVec_single_zero M w hs, norm_smul_lanczosVec_zero hw]
  conv_rhs => enter [1]; rw [hw_eq]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
  congr 1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    lanczos_orthonormal hM hw k, Matrix.one_mulVec, single_dotProduct_mulVec_single hs]

/-- Early termination `lanczosStopStep M w k < k` (`0 < k`) yields exactness of both
`lanczosVecApprox` and `lanczosQuad` for every `f : ℝ → ℝ`. -/
theorem lanczos_cfc_exact_of_stopStep_lt {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {w : m → ℝ} (hw : w ≠ 0) {k : ℕ} (hk : 0 < k) (hlt : lanczosStopStep M w k < k)
    (f : ℝ → ℝ) :
    lanczosVecApprox M w k f = cfc f M *ᵥ w ∧ lanczosQuad M w k f = w ⬝ᵥ (cfc f M *ᵥ w) := by
  have hδ := lanczosSubdiag_lanczosStopStep_eq_zero_of_lt hlt
  exact ⟨lanczosVecApprox_eq_cfc_of_breakdown hM hw hk hδ f,
    lanczosQuad_eq_quadForm_cfc_of_breakdown hM hw hk hδ f⟩

private lemma poly_mem_degreeLT_of_natDegree_lt {p : ℝ[X]} {s : ℕ} (hp : p.natDegree < s) :
    p ∈ Polynomial.degreeLT ℝ s := by
  rw [Polynomial.mem_degreeLT]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · rw [Polynomial.degree_eq_natDegree hp0]; exact WithBot.coe_lt_coe.mpr hp

/-- **Polynomial vector exactness** on normalized `v_0`: for `p.natDegree < s`
(`s = lanczosStopStep M w k`, `0 < k`), `V_s (p(T_s) e_0) = p(M) v_0`. -/
theorem lanczos_poly_vec_exact {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {w : m → ℝ} (hw : w ≠ 0) {k : ℕ} (hk : 0 < k) {p : ℝ[X]}
    (hp : p.natDegree < lanczosStopStep M w k) :
    let hs : 0 < lanczosStopStep M w k := lanczosStopStep_pos M w hk
    lanczosBasisMat M w (lanczosStopStep M w k) *ᵥ
        (aeval (lanczosTridiag M w (lanczosStopStep M w k)) p *ᵥ Pi.single ⟨0, hs⟩ 1) =
      aeval M p *ᵥ (lanczosVec M w 0).ofLp := by
  intro hs
  let _ : NeZero (lanczosStopStep M w k) := ⟨hs.ne'⟩
  have harn := (isArnoldiDecomp_lanczos hM hw k).aeval_mulVec_single_zero
    (poly_mem_degreeLT_of_natDegree_lt hp)
  rwa [lanczosBasisMat_mulVec_single_zero M w hs, eq_comm] at harn

private lemma isHermitian_aeval_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X]) : (aeval A p).IsHermitian := by
  rw [← cfc_polynomial p A hA.isSelfAdjoint]; exact cfc_predicate _ A

private lemma poly_aeval_decomp {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    {p q r : ℝ[X]} {s : ℕ} (hs : 0 < s) (hp : q * X ^ s + r = p) :
    aeval A p = aeval A q * A * aeval A (X ^ (s - 1) : ℝ[X]) + aeval A r := by
  have hs_split : s = 1 + (s - 1) := by omega
  conv_lhs => rw [← hp]
  rw [map_add, map_mul, aeval_X_pow (R := ℝ), aeval_X_pow (R := ℝ)]
  conv_lhs => enter [1, 2]; rw [hs_split, pow_add, pow_one]
  rw [← Matrix.mul_assoc]

private lemma quadForm_aeval_split {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (u : n → ℝ) {q : ℝ[X]} (s : ℕ) (hAsym : (aeval A q)ᵀ = aeval A q) :
    u ⬝ᵥ ((aeval A q * A * aeval A (X ^ (s - 1) : ℝ[X])) *ᵥ u) =
      (aeval A q *ᵥ u) ⬝ᵥ (A *ᵥ (aeval A (X ^ (s - 1) : ℝ[X]) *ᵥ u)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hAsym, ← Matrix.mulVec_mulVec]

/-- **Gaussian degree-`(2s - 1)` polynomial quadrature exactness** on normalized `v_0`:
for `p.natDegree ≤ 2 * s - 1` (`s = lanczosStopStep M w k`, `0 < k`),
`e_0ᵀ p(T_s) e_0 = v_0ᵀ p(M) v_0`. -/
theorem lanczos_polynomial_exact {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {w : m → ℝ} (hw : w ≠ 0) {k : ℕ} (hk : 0 < k) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * lanczosStopStep M w k - 1) :
    let hs : 0 < lanczosStopStep M w k := lanczosStopStep_pos M w hk
    Pi.single ⟨0, hs⟩ 1 ⬝ᵥ
        (aeval (lanczosTridiag M w (lanczosStopStep M w k)) p *ᵥ Pi.single ⟨0, hs⟩ 1) =
      (lanczosVec M w 0).ofLp ⬝ᵥ (aeval M p *ᵥ (lanczosVec M w 0).ofLp) := by
  intro hs
  let s := lanczosStopStep M w k
  let q : ℝ[X] := p /ₘ (X ^ s)
  let r : ℝ[X] := p %ₘ (X ^ s)
  have hmon : (X ^ s : ℝ[X]).Monic := monic_X_pow s
  have hp_decomp : q * X ^ s + r = p := by
    rw [mul_comm, add_comm]; exact modByMonic_add_div p (X ^ s)
  have hr_deg : r.natDegree < s := by
    rcases eq_or_ne r 0 with hr0 | hr0
    · rw [hr0, natDegree_zero]; exact hs
    · have hlt := degree_modByMonic_lt p hmon
      rw [degree_eq_natDegree hr0, degree_X_pow] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  have hq_deg : q.natDegree < s := by
    rw [natDegree_divByMonic p hmon, natDegree_X_pow]; omega
  have hXs_deg : (X ^ (s - 1) : ℝ[X]).natDegree < s := by rw [natDegree_X_pow]; omega
  have hqT_sym : (aeval (lanczosTridiag M w s) q)ᵀ = aeval (lanczosTridiag M w s) q :=
    isHermitian_aeval_real (isHermitian_lanczosTridiag M w s) q
  have hqM_sym : (aeval M q)ᵀ = aeval M q := isHermitian_aeval_real hM q
  rw [poly_aeval_decomp (lanczosTridiag M w s) hs hp_decomp, poly_aeval_decomp M hs hp_decomp,
    Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
  have hr_eq : Pi.single ⟨0, hs⟩ 1 ⬝ᵥ (aeval (lanczosTridiag M w s) r *ᵥ Pi.single ⟨0, hs⟩ 1) =
      (lanczosVec M w 0).ofLp ⬝ᵥ (aeval M r *ᵥ (lanczosVec M w 0).ofLp) := by
    have hv := lanczos_poly_vec_exact hM hw hk hr_deg
    dsimp only at hv
    rw [← hv]
    conv_rhs =>
      enter [1]; rw [← lanczosBasisMat_mulVec_single_zero M w hs]
    conv_rhs =>
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        lanczos_orthonormal hM hw k, Matrix.one_mulVec]
  rw [hr_eq]; congr 1
  have h1 := lanczos_poly_vec_exact hM hw hk hq_deg
  have h2 := lanczos_poly_vec_exact hM hw hk hXs_deg
  dsimp only at h1 h2
  rw [quadForm_aeval_split _ _ s hqT_sym, quadForm_aeval_split _ _ s hqM_sym, ← h1, ← h2,
    lanczosTridiag_eq_compression hM hw k, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- **Unconditional degree-`(k - 1)` vector exactness of `lanczosVecApprox`**:
for `0 < k`, `w ≠ 0`, and `p.natDegree < k`,
`lanczosVecApprox M w k (fun x ↦ p.eval x) = aeval M p *ᵥ w`
(valid both when `lanczosStopStep M w k = k` and on early breakdown `< k`). -/
theorem lanczosVecApprox_poly_eq {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {w : m → ℝ} (hw : w ≠ 0) {k : ℕ} (hk : 0 < k) {p : ℝ[X]} (hp : p.natDegree < k) :
    lanczosVecApprox M w k (fun x ↦ p.eval x) = aeval M p *ᵥ w := by
  by_cases hlt : lanczosStopStep M w k < k
  · rw [(lanczos_cfc_exact_of_stopStep_lt hM hw hk hlt (fun x ↦ p.eval x)).1,
      cfc_polynomial p M hM.isSelfAdjoint]
  · have hseq : lanczosStopStep M w k = k := le_antisymm (lanczosStopStep_le M w k) (by omega)
    have hs : 0 < lanczosStopStep M w k := lanczosStopStep_pos M w hk
    rw [lanczosVecApprox_def]; simp only [hs, ↓reduceDIte]
    rw [cfc_polynomial p _ (isHermitian_lanczosTridiag M w _).isSelfAdjoint,
      lanczos_poly_vec_exact hM hw hk (by omega), ← Matrix.mulVec_smul,
      norm_smul_lanczosVec_zero hw]

/-- **Unconditional degree-`(2k - 1)` quadrature exactness of `lanczosQuad`**:
for `0 < k`, `w ≠ 0`, and `p.natDegree ≤ 2 * k - 1`,
`lanczosQuad M w k (fun x ↦ p.eval x) = w ⬝ᵥ (aeval M p *ᵥ w)`
(valid both when `lanczosStopStep M w k = k` and on early breakdown `< k`). -/
theorem lanczosQuad_poly_eq {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {w : m → ℝ} (hw : w ≠ 0) {k : ℕ} (hk : 0 < k) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * k - 1) :
    lanczosQuad M w k (fun x ↦ p.eval x) = w ⬝ᵥ (aeval M p *ᵥ w) := by
  by_cases hlt : lanczosStopStep M w k < k
  · rw [(lanczos_cfc_exact_of_stopStep_lt hM hw hk hlt (fun x ↦ p.eval x)).2,
      cfc_polynomial p M hM.isSelfAdjoint]
  · have hseq : lanczosStopStep M w k = k := le_antisymm (lanczosStopStep_le M w k) (by omega)
    have hs : 0 < lanczosStopStep M w k := lanczosStopStep_pos M w hk
    have hex := lanczos_polynomial_exact hM hw hk (p := p) (by omega)
    dsimp only at hex
    rw [lanczosQuad_def]; simp only [hs, ↓reduceDIte]
    rw [cfc_polynomial p _ (isHermitian_lanczosTridiag M w _).isSelfAdjoint,
      ← single_dotProduct_mulVec_single hs (aeval (lanczosTridiag M w _) p), hex]
    conv_rhs => rw [← norm_smul_lanczosVec_zero (M := M) hw]
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq]

private lemma l2_opNorm_cfc_sub_le_of_eigenvalues_mem {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {S : Set ℝ}
    (hspec : ∀ i : n, hA.eigenvalues i ∈ S) {f g : ℝ → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hfg : ∀ x ∈ S, |f x - g x| ≤ E) :
    open scoped Matrix.Norms.L2Operator in ‖cfc f A - cfc g A‖ ≤ E := by
  open scoped Matrix.Norms.L2Operator in
  have hsub : cfc f A - cfc g A =
      (hA.eigenvectorUnitary : Matrix n n ℝ) *
        Matrix.diagonal (fun i ↦ f (hA.eigenvalues i) - g (hA.eigenvalues i)) *
        ((star hA.eigenvectorUnitary : unitary (Matrix n n ℝ)) : Matrix n n ℝ) := by
    rw [hA.cfc_eq, hA.cfc_eq, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply,
      ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub, Unitary.coe_star]
    rfl
  rw [hsub, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hE).2 fun i ↦ by
    simpa only [Real.norm_eq_abs] using hfg (hA.eigenvalues i) (hspec i)

/-- **Uniform polynomial approximation bound for Lanczos quadrature**:
if `[Nonempty m]`, `hM : M.IsHermitian`, `w ≠ 0`, `0 < k`,
`[hM.minEigenvalue, hM.maxEigenvalue] ⊆ [a, b]`, `p.natDegree ≤ 2 * k - 1`, `0 ≤ E`, and
`|f x - p(x)| ≤ E` on `[a, b]`, then
`|wᵀ f(M) w - lanczosQuad M w k f| ≤ 2 * ‖w‖₂² * E`. -/
theorem abs_quadForm_cfc_sub_lanczosQuad_le [Nonempty m] {M : Matrix m m ℝ}
    (hM : M.IsHermitian) {w : m → ℝ} (hw : w ≠ 0) {k : ℕ} (hk : 0 < k) {a b E : ℝ}
    (ha : a ≤ hM.minEigenvalue) (hb : hM.maxEigenvalue ≤ b) (hE : 0 ≤ E)
    (f : ℝ → ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * k - 1)
    (happrox : ∀ x ∈ Set.Icc a b, |f x - p.eval x| ≤ E) :
    |w ⬝ᵥ (cfc f M *ᵥ w) - lanczosQuad M w k f| ≤ 2 * ‖WithLp.toLp 2 w‖ ^ 2 * E := by
  open scoped Matrix.Norms.L2Operator in
  have hs : 0 < lanczosStopStep M w k := lanczosStopStep_pos M w hk
  rw [← sub_add_sub_cancel (w ⬝ᵥ (cfc f M *ᵥ w)) (w ⬝ᵥ (aeval M p *ᵥ w)) (lanczosQuad M w k f)]
  refine (abs_add_le _ _).trans ?_
  have hspecM : ∀ i : m, hM.eigenvalues i ∈ Set.Icc a b := fun i ↦
    ⟨ha.trans (hM.minEigenvalue_le_eigenvalues i), (hM.eigenvalues_le_maxEigenvalue i).trans hb⟩
  have hnormM : ‖cfc f M - cfc (fun x ↦ p.eval x) M‖ ≤ E :=
    l2_opNorm_cfc_sub_le_of_eigenvalues_mem hM hspecM hE happrox
  have hterm1 : |w ⬝ᵥ (cfc f M *ᵥ w) - w ⬝ᵥ (aeval M p *ᵥ w)| ≤ ‖WithLp.toLp 2 w‖ ^ 2 * E := by
    rw [← cfc_polynomial p M hM.isSelfAdjoint, ← dotProduct_sub, ← Matrix.sub_mulVec]
    set D : Matrix m m ℝ := cfc f M - cfc (fun x ↦ p.eval x) M
    have hinner : w ⬝ᵥ (D *ᵥ w) = ⟪WithLp.toLp 2 w, WithLp.toLp 2 (D *ᵥ w)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hinner, ← Real.norm_eq_abs]
    calc ‖⟪WithLp.toLp 2 w, WithLp.toLp 2 (D *ᵥ w)⟫_ℝ‖
        ≤ ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 (D *ᵥ w)‖ := norm_inner_le_norm _ _
      _ ≤ ‖WithLp.toLp 2 w‖ * (‖D‖ * ‖WithLp.toLp 2 w‖) :=
          mul_le_mul_of_nonneg_left (D.l2_opNorm_mulVec (WithLp.toLp 2 w)) (norm_nonneg _)
      _ = ‖WithLp.toLp 2 w‖ ^ 2 * ‖D‖ := by ring
      _ ≤ ‖WithLp.toLp 2 w‖ ^ 2 * E := mul_le_mul_of_nonneg_left hnormM (sq_nonneg _)
  have hterm2 : |w ⬝ᵥ (aeval M p *ᵥ w) - lanczosQuad M w k f| ≤ ‖WithLp.toLp 2 w‖ ^ 2 * E := by
    rw [← lanczosQuad_poly_eq hM hw hk hp, abs_sub_comm, lanczosQuad_def, lanczosQuad_def]
    simp only [hs, ↓reduceDIte]
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hspecT : ∀ j : Fin (lanczosStopStep M w k),
        (isHermitian_lanczosTridiag M w (lanczosStopStep M w k)).eigenvalues j ∈ Set.Icc a b :=
      fun j ↦ ⟨ha.trans (eigenvalues_lanczosTridiag_mem_Icc hM hw k j).1,
        (eigenvalues_lanczosTridiag_mem_Icc hM hw k j).2.trans hb⟩
    have hnormT := l2_opNorm_cfc_sub_le_of_eigenvalues_mem
      (isHermitian_lanczosTridiag M w _) hspecT hE happrox
    have hentry := Matrix.norm_apply_le_l2_opNorm
      (cfc f (lanczosTridiag M w _) - cfc (fun x ↦ p.eval x) (lanczosTridiag M w _)) ⟨0, hs⟩ ⟨0, hs⟩
    simpa only [Matrix.sub_apply, Real.norm_eq_abs] using hentry.trans hnormT
  linarith

/-- **Uniform polynomial approximation bound for `lanczosVecApprox`** (`arXiv.tex:260`):
if `[Nonempty m]`, `hM : M.IsHermitian`, `w ≠ 0`, `0 < k`,
`[hM.minEigenvalue, hM.maxEigenvalue] ⊆ [a, b]`, `p.natDegree < k`, `0 ≤ E`, and
`|f x - p(x)| ≤ E` on `[a, b]`, then
`‖f(M) w - lanczosVecApprox M w k f‖₂ ≤ 2 * ‖w‖₂ * E`. -/
theorem norm_cfc_mulVec_sub_lanczosVecApprox_le [Nonempty m] {M : Matrix m m ℝ}
    (hM : M.IsHermitian) {w : m → ℝ} (hw : w ≠ 0) {k : ℕ} (hk : 0 < k) {a b E : ℝ}
    (ha : a ≤ hM.minEigenvalue) (hb : hM.maxEigenvalue ≤ b) (hE : 0 ≤ E)
    (f : ℝ → ℝ) {p : ℝ[X]} (hp : p.natDegree < k)
    (happrox : ∀ x ∈ Set.Icc a b, |f x - p.eval x| ≤ E) :
    ‖WithLp.toLp 2 (cfc f M *ᵥ w - lanczosVecApprox M w k f)‖ ≤ 2 * ‖WithLp.toLp 2 w‖ * E := by
  open scoped Matrix.Norms.L2Operator in
  have hs : 0 < lanczosStopStep M w k := lanczosStopStep_pos M w hk
  have hsplit : WithLp.toLp 2 (cfc f M *ᵥ w - lanczosVecApprox M w k f) =
      WithLp.toLp 2 (cfc f M *ᵥ w - aeval M p *ᵥ w) +
        WithLp.toLp 2 (aeval M p *ᵥ w - lanczosVecApprox M w k f) := by
    ext i; simp [sub_add_sub_cancel]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hspecM : ∀ i : m, hM.eigenvalues i ∈ Set.Icc a b := fun i ↦
    ⟨ha.trans (hM.minEigenvalue_le_eigenvalues i), (hM.eigenvalues_le_maxEigenvalue i).trans hb⟩
  have hnormM : ‖cfc f M - cfc (fun x ↦ p.eval x) M‖ ≤ E :=
    l2_opNorm_cfc_sub_le_of_eigenvalues_mem hM hspecM hE happrox
  have hterm1 : ‖WithLp.toLp 2 (cfc f M *ᵥ w - aeval M p *ᵥ w)‖ ≤ ‖WithLp.toLp 2 w‖ * E := by
    rw [← cfc_polynomial p M hM.isSelfAdjoint, ← Matrix.sub_mulVec]
    set D : Matrix m m ℝ := cfc f M - cfc (fun x ↦ p.eval x) M
    calc ‖WithLp.toLp 2 (D *ᵥ w)‖ ≤ ‖D‖ * ‖WithLp.toLp 2 w‖ := D.l2_opNorm_mulVec (WithLp.toLp 2 w)
      _ ≤ E * ‖WithLp.toLp 2 w‖ := mul_le_mul_of_nonneg_right hnormM (norm_nonneg _)
      _ = ‖WithLp.toLp 2 w‖ * E := mul_comm _ _
  have hterm2 : ‖WithLp.toLp 2 (aeval M p *ᵥ w - lanczosVecApprox M w k f)‖ ≤
      ‖WithLp.toLp 2 w‖ * E := by
    have hdiff : lanczosVecApprox M w k f - lanczosVecApprox M w k (fun x ↦ p.eval x) =
        ‖WithLp.toLp 2 w‖ • (lanczosBasisMat M w (lanczosStopStep M w k) *ᵥ
          ((cfc f (lanczosTridiag M w (lanczosStopStep M w k)) -
            cfc (fun x ↦ p.eval x) (lanczosTridiag M w (lanczosStopStep M w k))) *ᵥ
              Pi.single ⟨0, hs⟩ 1)) := by
      rw [lanczosVecApprox_def, lanczosVecApprox_def]
      simp only [hs, ↓reduceDIte]
      rw [← smul_sub, ← Matrix.mulVec_sub, ← Matrix.sub_mulVec]
    rw [← lanczosVecApprox_poly_eq hM hw hk hp, ← neg_sub (lanczosVecApprox M w k f),
      WithLp.toLp_neg, norm_neg, hdiff, WithLp.toLp_smul, norm_smul,
      Real.norm_of_nonneg (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    set s := lanczosStopStep M w k
    set T := lanczosTridiag M w s
    set V := lanczosBasisMat M w s
    let e0 : EuclideanSpace ℝ (Fin s) := PiLp.single 2 ⟨0, hs⟩ (1 : ℝ)
    let u : EuclideanSpace ℝ (Fin s) :=
      WithLp.toLp 2 ((cfc f T - cfc (fun x ↦ p.eval x) T) *ᵥ e0.ofLp)
    have hVu_norm : ‖WithLp.toLp 2 (V *ᵥ u.ofLp)‖ = ‖u‖ := by
      have hsq : ‖WithLp.toLp 2 (V *ᵥ u.ofLp)‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        calc (∑ i : m, (V *ᵥ u.ofLp) i ^ 2)
            = (V *ᵥ u.ofLp) ⬝ᵥ (V *ᵥ u.ofLp) := by simp [dotProduct, sq]
          _ = u.ofLp ⬝ᵥ ((Vᵀ * V) *ᵥ u.ofLp) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
                  Matrix.mulVec_mulVec]
          _ = u.ofLp ⬝ᵥ u.ofLp := by rw [lanczos_orthonormal hM hw k, Matrix.one_mulVec]
          _ = ∑ j : Fin s, (u.ofLp j) ^ 2 := by simp [dotProduct, sq]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    change ‖WithLp.toLp 2 (V *ᵥ u.ofLp)‖ ≤ E
    rw [hVu_norm]
    have hspecT : ∀ j : Fin s, (isHermitian_lanczosTridiag M w s).eigenvalues j ∈ Set.Icc a b :=
      fun j ↦ ⟨ha.trans (eigenvalues_lanczosTridiag_mem_Icc hM hw k j).1,
        (eigenvalues_lanczosTridiag_mem_Icc hM hw k j).2.trans hb⟩
    have hnormT : ‖cfc f T - cfc (fun x ↦ p.eval x) T‖ ≤ E :=
      l2_opNorm_cfc_sub_le_of_eigenvalues_mem (isHermitian_lanczosTridiag M w s) hspecT hE happrox
    have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    calc ‖u‖ ≤ ‖cfc f T - cfc (fun x ↦ p.eval x) T‖ * ‖e0‖ :=
          (cfc f T - cfc (fun x ↦ p.eval x) T).l2_opNorm_mulVec e0
      _ = ‖cfc f T - cfc (fun x ↦ p.eval x) T‖ := by rw [he0_norm, mul_one]
      _ ≤ E := hnormT
  linarith

end QuadratureAndVectorApprox

/-! ### 4. Concrete `Fin 3` SPD Non-Vacuity and Degree-Sharpness Witness -/

section ConcreteWitness

private lemma witnessMat3_eq :
    Matrix.symTridiag 3 (![4, 4, 4] : Fin 3 → ℝ) ![1, 1] =
      Matrix.of ![![(4 : ℝ), 1, 0], ![1, 4, 1], ![0, 1, 4]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.symTridiag_def]

private lemma witnessMat2_eq :
    Matrix.symTridiag 2 (![4, 4] : Fin 2 → ℝ) ![1] =
      Matrix.of ![![(4 : ℝ), 1], ![1, 4]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.symTridiag_def]

/-- **Concrete `3 × 3` SPD Lanczos witness**: on `M = symTridiag 3 ![4, 4, 4] ![1, 1]` and
`w = ![1, 0, 0]`, `M` is SPD, `2` Lanczos steps run without breakdown (`lanczosStopStep = 2`),
producing orthonormal `V_2`, SPD `T_2 = symTridiag 2 ![4, 4] ![1]`, exact degree-`3` quadrature
(`2k - 1 = 3`, `wᵀ M³ w = 76`), and strictly nonzero degree-`4` error (`wᵀ M⁴ w = 354 ≠ 353`),
confirming sharpness of the `2k - 1` degree threshold. -/
theorem symLanczos_fin_three_spd_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.symTridiag 3 ![4, 4, 4] ![1, 1]
    let w : Fin 3 → ℝ := ![1, 0, 0]
    M.PosDef ∧
      lanczosStopStep M w 2 = 2 ∧
      (lanczosBasisMat M w 2)ᵀ * lanczosBasisMat M w 2 = 1 ∧
      lanczosTridiag M w 2 = Matrix.symTridiag 2 ![4, 4] ![1] ∧
      (lanczosTridiag M w 2).PosDef ∧
      lanczosQuad M w 2 (fun x ↦ x ^ 3) = w ⬝ᵥ ((M ^ 3) *ᵥ w) ∧
      lanczosQuad M w 2 (fun x ↦ x ^ 3) = 76 ∧
      lanczosQuad M w 2 (fun x ↦ x ^ 4) = 353 ∧
      w ⬝ᵥ ((M ^ 4) *ᵥ w) = 354 ∧
      lanczosQuad M w 2 (fun x ↦ x ^ 4) ≠ w ⬝ᵥ ((M ^ 4) *ᵥ w) := by
  dsimp only
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.symTridiag 3 ![4, 4, 4] ![1, 1]
  set M0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(4 : ℝ), 1, 0], ![1, 4, 1], ![0, 1, 4]]
  have hMM0 : M = M0 := witnessMat3_eq
  set w : Fin 3 → ℝ := ![1, 0, 0]
  have hw : w ≠ 0 := fun h ↦ by simpa [w] using congrFun h 0
  have hM_symm : M.IsHermitian := Matrix.isHermitian_symTridiag 3 _ _
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM_symm, fun x hx ↦ ?_⟩
    rw [star_trivial, hMM0]
    have hMx : M0 *ᵥ x = ![4 * x 0 + x 1, x 0 + 4 * x 1 + x 2, x 1 + 4 * x 2] := by
      ext i; fin_cases i <;> simp [M0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hq : x ⬝ᵥ (M0 *ᵥ x) = 3 * (x 0) ^ 2 + 2 * (x 1) ^ 2 + 3 * (x 2) ^ 2 +
        (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2 := by
      rw [hMx]; simp [dotProduct, Fin.sum_univ_three]; ring
    rw [hq]
    by_cases hx0 : x 0 ≠ 0
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0; positivity
    · push Not at hx0
      by_cases hx1 : x 1 ≠ 0
      · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hx1; positivity
      · push Not at hx1
        have hx2 : x 2 ≠ 0 := fun h2 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
        have : 0 < (x 2) ^ 2 := sq_pos_of_ne_zero hx2; positivity
  have hw_norm : ‖WithLp.toLp 2 w‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [w]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hv0 : lanczosVec M w 0 = WithLp.toLp 2 ![1, 0, 0] := by
    rw [lanczosVec_zero, hw_norm, inv_one, one_smul]
  have hMv0 : M *ᵥ (![1, 0, 0] : Fin 3 → ℝ) = ![4, 1, 0] := by
    rw [hMM0]; ext i; fin_cases i <;> simp [M0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hMv1 : M *ᵥ (![0, 1, 0] : Fin 3 → ℝ) = ![1, 4, 1] := by
    rw [hMM0]; ext i; fin_cases i <;> simp [M0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hγ0 : lanczosDiag M w 0 = 4 := by
    rw [lanczosDiag_apply, hv0, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (M *ᵥ (![1, 0, 0] : Fin 3 → ℝ)) ⬝ᵥ ![1, 0, 0] = 4
    rw [hMv0]; simp [dotProduct, Fin.sum_univ_three]
  have hr0 : lanczosResidual M w 0 = WithLp.toLp 2 ![0, 1, 0] := by
    apply WithLp.ofLp_injective 2; ext i
    rw [lanczosResidual_apply, hv0, hγ0]
    simp only [↓reduceIte, sub_zero, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change (M *ᵥ (![1, 0, 0] : Fin 3 → ℝ)) i - 4 * (![1, 0, 0] : Fin 3 → ℝ) i =
      (![0, 1, 0] : Fin 3 → ℝ) i
    rw [hMv0]; fin_cases i <;> norm_num
  have hδ1 : lanczosSubdiag M w 1 = 1 := by
    rw [lanczosSubdiag_succ, hr0]
    have hsq : ‖(WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hv1 : lanczosVec M w 1 = WithLp.toLp 2 ![0, 1, 0] := by
    rw [lanczosVec_succ, hδ1, ite_eq_right_iff.mpr one_ne_zero.elim, inv_one, one_smul, hr0]
  have hγ1 : lanczosDiag M w 1 = 4 := by
    rw [lanczosDiag_apply, hv1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (M *ᵥ (![0, 1, 0] : Fin 3 → ℝ)) ⬝ᵥ ![0, 1, 0] = 4
    rw [hMv1]; simp [dotProduct, Fin.sum_univ_three]
  have hstop : lanczosStopStep M w 2 = 2 := by
    refine lanczosStopStep_eq_self_of_forall_ne_zero (by decide) fun j hj ↦ ?_
    have hj0 : j = 0 := by omega
    subst hj0; rw [hδ1]; exact one_ne_zero
  have hT2 : lanczosTridiag M w 2 = Matrix.symTridiag 2 ![4, 4] ![1] := by
    rw [lanczosTridiag_def]; congr 1
    · ext i; fin_cases i; exacts [hγ0, hγ1]
    · ext i; fin_cases i; exact hδ1
  have horth : (lanczosBasisMat M w 2)ᵀ * lanczosBasisMat M w 2 = 1 := by
    have h := lanczos_orthonormal hM_symm hw 2; rwa [hstop] at h
  have hT2_pd : (lanczosTridiag M w 2).PosDef := by
    have h := posDef_lanczosTridiag hM_pd hw 2; rwa [hstop] at h
  have hex3 : lanczosQuad M w 2 (fun x ↦ x ^ 3) = w ⬝ᵥ ((M ^ 3) *ᵥ w) := by
    have hp3 := lanczosQuad_poly_eq hM_symm hw (k := 2) (by decide)
      (p := X ^ 3) (by rw [natDegree_X_pow])
    have hfun : (fun x : ℝ ↦ eval x (X ^ 3)) = (fun x : ℝ ↦ x ^ 3) := by
      ext x; simp
    rwa [hfun, aeval_X_pow] at hp3
  have hM2w : (M ^ 2) *ᵥ w = ![17, 8, 1] := by
    rw [sq, ← Matrix.mulVec_mulVec, show w = ![1, 0, 0] from rfl, hMv0, hMM0]
    ext i; fin_cases i <;> simp [M0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hM3w : (M ^ 3) *ᵥ w = ![76, 50, 12] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hM2w, hMM0]
    ext i; fin_cases i <;> simp [M0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hM4w : (M ^ 4) *ᵥ w = ![354, 288, 98] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hM3w, hMM0]
    ext i; fin_cases i <;> simp [M0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hwM3 : w ⬝ᵥ ((M ^ 3) *ᵥ w) = 76 := by rw [hM3w]; simp [w, dotProduct, Fin.sum_univ_three]
  have hwM4 : w ⬝ᵥ ((M ^ 4) *ᵥ w) = 354 := by rw [hM4w]; simp [w, dotProduct, Fin.sum_univ_three]
  have hq4 : lanczosQuad M w 2 (fun x ↦ x ^ 4) = 353 := by
    have hs2 : 0 < lanczosStopStep M w 2 := by rw [hstop]; decide
    rw [lanczosQuad_def]; simp only [hs2, ↓reduceDIte, hw_norm, one_pow, one_mul]
    have hidx : ∀ (s : ℕ) (hs : 0 < s) (hs_eq : s = 2) (A : Matrix (Fin s) (Fin s) ℝ)
        (B : Matrix (Fin 2) (Fin 2) ℝ), HEq A B → A ⟨0, hs⟩ ⟨0, hs⟩ = B 0 0 := by
      rintro _ hs rfl A B hAB; cases eq_of_heq hAB; rfl
    set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(4 : ℝ), 1], ![1, 4]]
    have hT2B : lanczosTridiag M w 2 = B := hT2.trans witnessMat2_eq
    have hBs : B.IsHermitian := hT2B ▸ isHermitian_lanczosTridiag M w 2
    have hcfcB : cfc (fun x : ℝ ↦ x ^ 4) B = B ^ 4 := cfc_pow_id B 4 hBs.isSelfAdjoint
    have hheq : HEq (cfc (fun x : ℝ ↦ x ^ 4) (lanczosTridiag M w (lanczosStopStep M w 2)))
        (cfc (fun x : ℝ ↦ x ^ 4) B) := by rw [hstop, hT2B]
    rw [hidx _ hs2 hstop _ _ hheq, hcfcB]
    have hB1 : B *ᵥ (![1, 0] : Fin 2 → ℝ) = ![4, 1] := by
      ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hB2 : (B ^ 2) *ᵥ (![1, 0] : Fin 2 → ℝ) = ![17, 8] := by
      rw [sq, ← Matrix.mulVec_mulVec, hB1]
      ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    have hB3 : (B ^ 3) *ᵥ (![1, 0] : Fin 2 → ℝ) = ![76, 49] := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, hB2]
      ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    have hB4 : (B ^ 4) *ᵥ (![1, 0] : Fin 2 → ℝ) = ![353, 272] := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, hB3]
      ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    have h00 : (B ^ 4) 0 0 = ((B ^ 4) *ᵥ (![1, 0] : Fin 2 → ℝ)) 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h00, hB4]; norm_num
  exact ⟨hM_pd, hstop, horth, hT2, hT2_pd, hex3, hex3.trans hwM3, hq4, hwM4, by linarith⟩

end ConcreteWitness

end Papers.arxiv_2412_02773
