module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Shubhaditya Burela, and
Philipp Schulze, "Optimal control for a class of linear transport-dominated systems via the
shifted proper orthogonal decomposition", arXiv:2412.18950 (arXiv:2412.18950v1, 2024-12-25),
https://arxiv.org/abs/2412.18950v1. Original paper copyright (c) 2024 Tobias Breiten,
Shubhaditya Burela, and Philipp Schulze, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or licensor is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.Star.Real

/-!
# Shifted Proper Orthogonal Decomposition (sPOD) Ansatz and System Matrices

Formalization of the shifted proper orthogonal decomposition (sPOD) ansatz, traveling-wave vs.
stationary rank separation (Motivational Example 1), and shift-dependent Galerkin basis, block
amplitude, Jacobian, mass, and operator matrices of Section 2.2 of
Breiten, Burela, and Schulze (`arXiv:2412.18950v1`).

## Main declarations

- **Ansatz & rank separation**: `spodContinuousShift`, `spodContinuousFrameMode`,
  `spodContinuousShift_continuousFrameMode`, `spodContinuousShift_travelingWave_single`,
  `spodTransportCols`, `spodSnapshotApprox`, `spodTruncatedSVD`, `rank_spodTruncatedSVD_le`,
  `spodSnapshotApprox_truncatedSVD_col_eq_spodBasisMatrix`, `spodSnapshotApprox_travelingWave_eq`,
  `frobenius_norm_sub_travelingWave_eq_zero`, `frobenius_norm_sub_pos_of_rank_lt`,
  `frobenius_norm_sub_spodTruncatedSVD_pos`, `spodCyclicShiftMat`,
  `cyclic_dirac_traveling_vs_pod_separation`, `fin3_traveling_pulse_rank_separation`.
- **Basis, `D_s`, flattening & mass/system matrices**: `spodBasisMatrix`, `spodDerivBasisMatrix`,
  `spodAmpBlockDiag`, `spodAmpBlockDiagLM`, `spodFinModeEquiv`, `spodModeEquiv`, `spodM1`,
  `spodM2`, `spodN`, `spodA1`, `spodA2`, `spodLift`, `spodJacobian`, `spodMassMatrix`,
  `spodMassMatrix_eq_transpose_mul_self`, `spodMassMatrix_posSemidef`,
  `spodMassMatrix_posDef_iff_mulVec_injective`, `spodMassMatrix_isUnit_iff_mulVec_injective`,
  `spodMassMatrix_posDef_iff_linearIndependent`, `not_posDef_spodMassMatrix_zero`.

## Source correspondence

Anchored to `template.tex` (`arXiv:2412.18950v1`, Section 2.2,
lines 299–364): continuous ansatz (lines 302–306), `\label{eq_def:sPOD-decomposition-discrete}`
(lines 308–316), Motivational Example 1 (lines 322–333), `\label{eq-def:sPOD-Qk}` (line 336),
`\label{eq_def:sPOD_galerkin_basis}` (lines 349–355), and
`\label{eq_def:sPOD_galerkin_sysmat}` (lines 356–364).
-/

public section

namespace Papers.arxiv_2412_18950

open scoped Matrix BigOperators

/-! ### 1. Continuous and Discrete sPOD Decomposition Ansatz -/

section ContinuousAndDiscreteAnsatz

/-- Continuous multi-frame sPOD shift ansatz
`y(x, t) = ∑ k, y_frame k (x - Δ k t) t` with frame-wise shift trajectories `Δ k`. -/
def spodContinuousShift {κ : Type*} [Fintype κ] (y_frame : κ → ℝ → ℝ → ℝ)
    (Δ : κ → ℝ → ℝ) (x t : ℝ) : ℝ := ∑ k : κ, y_frame k (x - Δ k t) t

theorem spodContinuousShift_def {κ : Type*} [Fintype κ] (y_frame : κ → ℝ → ℝ → ℝ)
    (Δ : κ → ℝ → ℝ) (x t : ℝ) :
    spodContinuousShift y_frame Δ x t = ∑ k : κ, y_frame k (x - Δ k t) t := by rfl

theorem spodContinuousShift_apply {κ : Type*} [Fintype κ] (y_frame : κ → ℝ → ℝ → ℝ)
    (Δ : κ → ℝ → ℝ) (x t : ℝ) :
    spodContinuousShift y_frame Δ x t = ∑ k : κ, y_frame k (x - Δ k t) t := by rfl

/-- Continuous co-moving frame modal expansion
`y^k(ξ, t) = ∑ i, φ k i ξ * α k i t` with spatial modes `φ k` and temporal amplitudes `α k`. -/
def spodContinuousFrameMode {κ : Type*} {ρ : κ → Type*} [∀ k, Fintype (ρ k)]
    (φ : ∀ k, ρ k → ℝ → ℝ) (α : ∀ k, ρ k → ℝ → ℝ) (k : κ) (ξ t : ℝ) : ℝ :=
  ∑ i : ρ k, φ k i ξ * α k i t

theorem spodContinuousFrameMode_def {κ : Type*} {ρ : κ → Type*} [∀ k, Fintype (ρ k)]
    (φ : ∀ k, ρ k → ℝ → ℝ) (α : ∀ k, ρ k → ℝ → ℝ) (k : κ) (ξ t : ℝ) :
    spodContinuousFrameMode φ α k ξ t = ∑ i : ρ k, φ k i ξ * α k i t := by rfl

theorem spodContinuousFrameMode_apply {κ : Type*} {ρ : κ → Type*} [∀ k, Fintype (ρ k)]
    (φ : ∀ k, ρ k → ℝ → ℝ) (α : ∀ k, ρ k → ℝ → ℝ) (k : κ) (ξ t : ℝ) :
    spodContinuousFrameMode φ α k ξ t = ∑ i : ρ k, φ k i ξ * α k i t := by rfl

/-- Substituting `spodContinuousFrameMode` into `spodContinuousShift` yields the double sum. -/
theorem spodContinuousShift_continuousFrameMode {κ : Type*} [Fintype κ] {ρ : κ → Type*}
    [∀ k, Fintype (ρ k)] (φ : ∀ k, ρ k → ℝ → ℝ) (α : ∀ k, ρ k → ℝ → ℝ)
    (Δ : κ → ℝ → ℝ) (x t : ℝ) :
    spodContinuousShift (spodContinuousFrameMode φ α) Δ x t =
      ∑ k : κ, ∑ i : ρ k, φ k i (x - Δ k t) * α k i t := by
  simp only [spodContinuousShift_apply, spodContinuousFrameMode_apply]

/-- Single-frame, single-mode traveling wave `φ₀ (x - Δ₀ t) * α₀ t`. -/
theorem spodContinuousShift_travelingWave_single {κ : Type*} [Unique κ] {ρ : κ → Type*}
    [∀ k, Fintype (ρ k)] [Unique (ρ default)] (φ₀ : ℝ → ℝ) (α₀ Δ₀ : ℝ → ℝ) (x t : ℝ) :
    spodContinuousShift (spodContinuousFrameMode (ρ := ρ) (fun _ _ ↦ φ₀) (fun _ _ ↦ α₀))
      (fun _ ↦ Δ₀) x t = φ₀ (x - Δ₀ t) * α₀ t := by
  simp [spodContinuousShift_apply, spodContinuousFrameMode_apply]

/-- Discrete column-wise transport operator `T^z Q` with `j`-th column `T_bar (z j) *ᵥ Q · j`. -/
def spodTransportCols {m n : Type*} [Fintype m] (T_bar : ℝ → Matrix m m ℝ) (z : n → ℝ)
    (Q : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun x j ↦ (T_bar (z j) *ᵥ fun x' ↦ Q x' j) x

theorem spodTransportCols_def {m n : Type*} [Fintype m] (T_bar : ℝ → Matrix m m ℝ)
    (z : n → ℝ) (Q : Matrix m n ℝ) :
    spodTransportCols T_bar z Q = Matrix.of fun x j ↦ (T_bar (z j) *ᵥ fun x' ↦ Q x' j) x := by
  rfl

theorem spodTransportCols_apply {m n : Type*} [Fintype m] (T_bar : ℝ → Matrix m m ℝ)
    (z : n → ℝ) (Q : Matrix m n ℝ) (x : m) (j : n) :
    spodTransportCols T_bar z Q x j = (T_bar (z j) *ᵥ fun x' ↦ Q x' j) x := by rfl

/-- Multi-frame discrete sPOD snapshot approximation `∑ k, spodTransportCols (T_bar k) (z k)
(Q_frame k)`. -/
def spodSnapshotApprox {m n κ : Type*} [Fintype m] [Fintype κ]
    (T_bar : κ → ℝ → Matrix m m ℝ) (z : κ → n → ℝ) (Q_frame : κ → Matrix m n ℝ) :
    Matrix m n ℝ :=
  ∑ k : κ, spodTransportCols (T_bar k) (z k) (Q_frame k)

theorem spodSnapshotApprox_def {m n κ : Type*} [Fintype m] [Fintype κ]
    (T_bar : κ → ℝ → Matrix m m ℝ) (z : κ → n → ℝ) (Q_frame : κ → Matrix m n ℝ) :
    spodSnapshotApprox T_bar z Q_frame =
      ∑ k : κ, spodTransportCols (T_bar k) (z k) (Q_frame k) := by rfl

theorem spodSnapshotApprox_apply {m n κ : Type*} [Fintype m] [Fintype κ]
    (T_bar : κ → ℝ → Matrix m m ℝ) (z : κ → n → ℝ) (Q_frame : κ → Matrix m n ℝ)
    (x : m) (j : n) :
    spodSnapshotApprox T_bar z Q_frame x j =
      ∑ k : κ, (T_bar k (z k j) *ᵥ fun x' ↦ Q_frame k x' j) x := by
  simp [spodSnapshotApprox_def, spodTransportCols_apply, Matrix.sum_apply]

/-- Truncated SVD factor product `U * Matrix.diagonal σ * Vᵀ` approximating `Q^k`. -/
def spodTruncatedSVD {m n r : Type*} [Fintype r] [DecidableEq r] (U : Matrix m r ℝ)
    (σ : r → ℝ) (V : Matrix n r ℝ) : Matrix m n ℝ :=
  U * Matrix.diagonal σ * Vᵀ

theorem spodTruncatedSVD_def {m n r : Type*} [Fintype r] [DecidableEq r] (U : Matrix m r ℝ)
    (σ : r → ℝ) (V : Matrix n r ℝ) :
    spodTruncatedSVD U σ V = U * Matrix.diagonal σ * Vᵀ := by rfl

@[simp, grind =]
theorem spodTruncatedSVD_apply {m n r : Type*} [Fintype r] [DecidableEq r] (U : Matrix m r ℝ)
    (σ : r → ℝ) (V : Matrix n r ℝ) (i : m) (j : n) :
    spodTruncatedSVD U σ V i j = ∑ p : r, U i p * σ p * V j p := by
  rw [spodTruncatedSVD_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- Rank-one outer-product expansion of `spodTruncatedSVD`. -/
theorem spodTruncatedSVD_eq_sum_vecMulVec {m n r : Type*} [Fintype r] [DecidableEq r]
    (U : Matrix m r ℝ) (σ : r → ℝ) (V : Matrix n r ℝ) :
    spodTruncatedSVD U σ V =
      ∑ p : r, σ p • Matrix.vecMulVec (fun i ↦ U i p) (fun j ↦ V j p) := by
  ext i j
  simp only [spodTruncatedSVD_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; ring

/-- The matrix rank of `spodTruncatedSVD U σ V` is at most `Fintype.card r`. -/
theorem rank_spodTruncatedSVD_le {m n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (U : Matrix m r ℝ) (σ : r → ℝ) (V : Matrix n r ℝ) :
    (spodTruncatedSVD U σ V).rank ≤ Fintype.card r := by
  rw [spodTruncatedSVD_def]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_width _))

/-- Single-mode specialization of `spodTruncatedSVD` equals `Matrix.vecMulVec φ α`. -/
theorem spodTruncatedSVD_rankOne {m n : Type*} (φ : m → ℝ) (α : n → ℝ) :
    spodTruncatedSVD (Matrix.of fun x (_ : Fin 1) ↦ φ x) (fun _ ↦ (1 : ℝ))
      (Matrix.of fun j (_ : Fin 1) ↦ α j) = Matrix.vecMulVec φ α := by
  ext x j; simp [Matrix.vecMulVec_apply]

end ContinuousAndDiscreteAnsatz

/-! ### 2. Motivational Example 1: Traveling vs. Stationary Wave Rank Separation -/

section MotivationalExample1

open scoped Matrix.Norms.Frobenius

/-- **Exact zero-error sPOD reconstruction for any traveling-wave snapshot family**: if every
column `j` of `Q` equals `T_bar (z j) *ᵥ (α j • φ)`, then a single co-moving frame and single
rank-1 mode reconstruct `Q` identically. -/
theorem spodSnapshotApprox_travelingWave_eq {m n : Type*} [Fintype m]
    (T_bar : ℝ → Matrix m m ℝ) (z : n → ℝ) (α : n → ℝ) (φ : m → ℝ) (Q : Matrix m n ℝ)
    (hQ : ∀ j : n, (fun x ↦ Q x j) = T_bar (z j) *ᵥ (α j • φ)) :
    let U₀ : Matrix m (Fin 1) ℝ := Matrix.of fun x _ ↦ φ x
    let σ₀ : Fin 1 → ℝ := fun _ ↦ 1
    let V₀ : Matrix n (Fin 1) ℝ := Matrix.of fun j _ ↦ α j
    spodSnapshotApprox (fun _ : Fin 1 ↦ T_bar) (fun _ ↦ z)
      (fun _ ↦ spodTruncatedSVD U₀ σ₀ V₀) = Q := by
  ext x j
  simp only [spodSnapshotApprox_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, spodTruncatedSVD_rankOne]
  have hcol : (fun x' ↦ Matrix.vecMulVec φ α x' j) = α j • φ := by
    ext x'; simp [Matrix.vecMulVec_apply, mul_comm]
  rw [hcol, ← hQ j]

/-- Under the hypotheses of `spodSnapshotApprox_travelingWave_eq`, the Frobenius error is zero. -/
theorem frobenius_norm_sub_travelingWave_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    (T_bar : ℝ → Matrix m m ℝ) (z : n → ℝ) (α : n → ℝ) (φ : m → ℝ) (Q : Matrix m n ℝ)
    (hQ : ∀ j : n, (fun x ↦ Q x j) = T_bar (z j) *ᵥ (α j • φ)) :
    let U₀ : Matrix m (Fin 1) ℝ := Matrix.of fun x _ ↦ φ x
    let σ₀ : Fin 1 → ℝ := fun _ ↦ 1
    let V₀ : Matrix n (Fin 1) ℝ := Matrix.of fun j _ ↦ α j
    ‖Q - spodSnapshotApprox (fun _ : Fin 1 ↦ T_bar) (fun _ ↦ z)
      (fun _ ↦ spodTruncatedSVD U₀ σ₀ V₀)‖ = 0 := by
  dsimp only; rw [spodSnapshotApprox_travelingWave_eq T_bar z α φ Q hQ, sub_self, norm_zero]

/-- **Rank-deficit lower bound**: any `Q_pod` with `Q_pod.rank < Q.rank` has `0 < ‖Q - Q_pod‖`. -/
theorem frobenius_norm_sub_pos_of_rank_lt {m n : Type*} [Fintype m] [Fintype n]
    (Q Q_pod : Matrix m n ℝ) (hr : Q_pod.rank < Q.rank) : 0 < ‖Q - Q_pod‖ := by
  refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_); rw [h] at hr; exact hr.false

/-- **Truncated-POD error positivity**: `Fintype.card r < Q.rank` gives `0 < ‖Q - SVD‖`. -/
theorem frobenius_norm_sub_spodTruncatedSVD_pos {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq r] (Q : Matrix m n ℝ) (U : Matrix m r ℝ) (σ : r → ℝ)
    (V : Matrix n r ℝ) (hr : Fintype.card r < Q.rank) : 0 < ‖Q - spodTruncatedSVD U σ V‖ :=
  frobenius_norm_sub_pos_of_rank_lt Q _ ((rank_spodTruncatedSVD_le U σ V).trans_lt hr)

/-- Discrete cyclic shift matrix on `Fin d` (`d ≥ 1`) shifting indices forward by `⌊z⌋ mod d`. -/
noncomputable def spodCyclicShiftMat (d : ℕ) [NeZero d] (z : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let s : Fin d := Fin.ofNat d ((Int.floor z).natMod (d : ℤ))
  Matrix.of fun x y ↦ if x = y + s then 1 else 0

theorem spodCyclicShiftMat_def (d : ℕ) [NeZero d] (z : ℝ) :
    spodCyclicShiftMat d z =
      let s : Fin d := Fin.ofNat d ((Int.floor z).natMod (d : ℤ))
      Matrix.of fun x y ↦ if x = y + s then 1 else 0 := by rfl

theorem spodCyclicShiftMat_apply (d : ℕ) [NeZero d] (z : ℝ) (x y : Fin d) :
    spodCyclicShiftMat d z x y =
      if x = y + Fin.ofNat d ((Int.floor z).natMod (d : ℤ)) then 1 else 0 := by rfl

@[simp]
theorem spodCyclicShiftMat_natCast_mulVec (d : ℕ) [NeZero d] (j : Fin d) (φ : Fin d → ℝ) :
    (spodCyclicShiftMat d (j : ℝ) *ᵥ φ) = fun x ↦ φ (x - j) := by
  ext x
  have hmod : (Int.floor ((j : ℕ) : ℝ)).natMod (d : ℤ) = (j : ℕ) := by
    rw [Int.floor_natCast]; change Int.toNat ((j : ℤ) % (d : ℤ)) = (j : ℕ)
    rw [← Int.natCast_mod, Int.toNat_natCast, Nat.mod_eq_of_lt j.isLt]
  have hof : Fin.ofNat d ((Int.floor (j : ℝ)).natMod (d : ℤ)) = j := by
    rw [hmod]; exact Fin.ofNat_val_eq_self j
  simp only [Matrix.mulVec, dotProduct, spodCyclicShiftMat_apply, hof]
  rw [Finset.sum_eq_single (x - j)]
  · simp [sub_add_cancel]
  · intro y _ hy; simp [show x ≠ y + j from fun h ↦ hy (eq_sub_of_add_eq h.symm)]
  · intro hmem; exact absurd (Finset.mem_univ (x - j)) hmem

/-- **Cyclic Dirac traveling-wave separation in arbitrary dimension `d ≥ 1`**. -/
theorem cyclic_dirac_traveling_vs_pod_separation (d : ℕ) [NeZero d] :
    let φ : Fin d → ℝ := Pi.single (0 : Fin d) (1 : ℝ)
    let z : Fin d → ℝ := fun j ↦ (j : ℝ)
    let Q : Matrix (Fin d) (Fin d) ℝ := 1
    Q.rank = d ∧
      ‖Q - spodSnapshotApprox (fun _ : Fin 1 ↦ spodCyclicShiftMat d) (fun _ ↦ z)
        (fun _ ↦ spodTruncatedSVD (Matrix.of fun x (_ : Fin 1) ↦ φ x) (fun _ : Fin 1 ↦ 1)
          (Matrix.of fun _ (_ : Fin 1) ↦ 1))‖ = 0 ∧
      ∀ Q_pod : Matrix (Fin d) (Fin d) ℝ, Q_pod.rank < d → 0 < ‖Q - Q_pod‖ := by
  intro φ z Q
  have hQ : ∀ j : Fin d, (fun x ↦ Q x j) = spodCyclicShiftMat d (z j) *ᵥ ((1 : ℝ) • φ) := by
    intro j; rw [spodCyclicShiftMat_natCast_mulVec]; ext x
    simp [Q, φ, Matrix.one_apply, Pi.single_apply, sub_eq_zero, eq_comm]
  have hrank : Q.rank = d := by simp [Q]
  refine ⟨hrank, ?_, fun Q_pod hlt ↦ frobenius_norm_sub_pos_of_rank_lt Q Q_pod (hrank.symm ▸ hlt)⟩
  simpa using frobenius_norm_sub_travelingWave_eq_zero (spodCyclicShiftMat d) z (fun _ ↦ 1) φ Q hQ

/-- **Concrete `Fin 3` traveling-pulse rank separation**: `φ = ![2, 1, 0]` shifted cyclically
by `z = ![0, 1, 2]` gives `det Q = 9`, `Q.rank = 3`, zero sPOD 1-mode error, and strictly
positive error for every unshifted rank-`< 3` matrix `spodTruncatedSVD U σ V`. -/
theorem fin3_traveling_pulse_rank_separation :
    let φ : Fin 3 → ℝ := ![2, 1, 0]
    let z : Fin 3 → ℝ := fun j ↦ (j : ℝ)
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun x j ↦ (spodCyclicShiftMat 3 (z j) *ᵥ φ) x
    Q.det = 9 ∧ Q.rank = 3 ∧
      ‖Q - spodSnapshotApprox (fun _ : Fin 1 ↦ spodCyclicShiftMat 3) (fun _ ↦ z)
        (fun _ ↦ spodTruncatedSVD (Matrix.of fun x (_ : Fin 1) ↦ φ x) (fun _ : Fin 1 ↦ 1)
          (Matrix.of fun _ (_ : Fin 1) ↦ 1))‖ = 0 ∧
      ∀ {r : ℕ} (U : Matrix (Fin 3) (Fin r) ℝ) (σ : Fin r → ℝ) (V : Matrix (Fin 3) (Fin r) ℝ),
        r < 3 → 0 < ‖Q - spodTruncatedSVD U σ V‖ := by
  intro φ z Q
  have hQ_col : ∀ j : Fin 3, (fun x ↦ Q x j) = spodCyclicShiftMat 3 (z j) *ᵥ ((1 : ℝ) • φ) :=
    fun j ↦ by simp [Q]
  have hdet : Q.det = 9 := by
    have hq_entry : ∀ x j : Fin 3, Q x j = φ (x - j) := fun x j ↦ by
      simpa only [Q, Matrix.of_apply, z] using congrFun (spodCyclicShiftMat_natCast_mulVec 3 j φ) x
    rw [Matrix.det_fin_three]; simp only [hq_entry]; norm_num [φ]
  have hrank : Q.rank = 3 := by
    simpa using Matrix.rank_of_det_ne_zero (A := Q) (by rw [hdet]; norm_num)
  refine ⟨hdet, hrank, ?_, fun {r} U σ V hr ↦
    frobenius_norm_sub_spodTruncatedSVD_pos Q U σ V (by simpa [hrank] using hr)⟩
  simpa using
    frobenius_norm_sub_travelingWave_eq_zero (spodCyclicShiftMat 3) z (fun _ ↦ 1) φ Q hQ_col

end MotivationalExample1

/-! ### 3. Shift-Dependent Basis Matrices, `D_s(a_s)`, Flattening, and System Matrices -/

section BasisAndSystemMatrices

variable {m κ : Type*} {ρ : κ → Type*}

/-- Shift-dependent sPOD basis matrix `V_s(z_s) ∈ ℝ^{m × r}` (`r = ∑_k p^k`). -/
@[expose] def spodBasisMatrix [Fintype m] (T_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (z_s : κ → ℝ) : Matrix m (Sigma ρ) ℝ :=
  Matrix.of fun x idx ↦ (T_bar idx.1 (z_s idx.1) *ᵥ fun x' ↦ U idx.1 x' idx.2) x

theorem spodBasisMatrix_def [Fintype m] (T_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (z_s : κ → ℝ) :
    spodBasisMatrix T_bar U z_s =
      Matrix.of fun x idx ↦ (T_bar idx.1 (z_s idx.1) *ᵥ fun x' ↦ U idx.1 x' idx.2) x := by rfl

theorem spodBasisMatrix_apply [Fintype m] (T_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (z_s : κ → ℝ) (x : m) (idx : Sigma ρ) :
    spodBasisMatrix T_bar U z_s x idx =
      (T_bar idx.1 (z_s idx.1) *ᵥ fun x' ↦ U idx.1 x' idx.2) x := by rfl

theorem spodBasisMatrix_eq_mul [Fintype m] (T_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (z_s : κ → ℝ) (x : m) (k : κ) (i : ρ k) :
    spodBasisMatrix T_bar U z_s x ⟨k, i⟩ = (T_bar k (z_s k) * U k) x i := by
  simp [spodBasisMatrix_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- Shift-derivative sPOD basis matrix `W_s(z_s) ∈ ℝ^{m × r}`. -/
@[expose] def spodDerivBasisMatrix [Fintype m] (dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (z_s : κ → ℝ) : Matrix m (Sigma ρ) ℝ :=
  Matrix.of fun x idx ↦ (dT_bar idx.1 (z_s idx.1) *ᵥ fun x' ↦ U idx.1 x' idx.2) x

theorem spodDerivBasisMatrix_def [Fintype m] (dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (z_s : κ → ℝ) :
    spodDerivBasisMatrix dT_bar U z_s =
      Matrix.of fun x idx ↦ (dT_bar idx.1 (z_s idx.1) *ᵥ fun x' ↦ U idx.1 x' idx.2) x := by rfl

theorem spodDerivBasisMatrix_apply [Fintype m] (dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (z_s : κ → ℝ) (x : m) (idx : Sigma ρ) :
    spodDerivBasisMatrix dT_bar U z_s x idx =
      (dT_bar idx.1 (z_s idx.1) *ᵥ fun x' ↦ U idx.1 x' idx.2) x := by rfl

/-- Column `j` of the truncated-SVD sPOD snapshot approximation equals
`spodBasisMatrix T_bar U (fun k ↦ z k j) *ᵥ fun ⟨k, i⟩ ↦ σ k i * V k j i`. -/
theorem spodSnapshotApprox_truncatedSVD_col_eq_spodBasisMatrix {n : Type*} [Fintype m]
    [Fintype κ] [∀ k, Fintype (ρ k)] [∀ k, DecidableEq (ρ k)]
    (T_bar : κ → ℝ → Matrix m m ℝ) (z : κ → n → ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (σ : ∀ k, ρ k → ℝ) (V : ∀ k, Matrix n (ρ k) ℝ) (j : n) :
    (fun x ↦ spodSnapshotApprox T_bar z (fun k ↦ spodTruncatedSVD (U k) (σ k) (V k)) x j) =
      spodBasisMatrix T_bar U (fun k ↦ z k j) *ᵥ fun idx ↦ σ idx.1 idx.2 * V idx.1 j idx.2 := by
  ext x
  simp only [spodSnapshotApprox_apply, Matrix.mulVec, dotProduct, spodBasisMatrix_apply,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [spodTruncatedSVD_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_; ring

/-- Block-diagonal reduced amplitude matrix `D_s(a_s) = \mathrm{blkdiag}(a^1, \dots, a^K)`. -/
@[expose] def spodAmpBlockDiag [DecidableEq κ] (a_s : Sigma ρ → ℝ) : Matrix (Sigma ρ) κ ℝ :=
  Matrix.of fun idx k' ↦ if idx.1 = k' then a_s idx else 0

theorem spodAmpBlockDiag_def [DecidableEq κ] (a_s : Sigma ρ → ℝ) :
    spodAmpBlockDiag a_s = Matrix.of fun idx k' ↦ if idx.1 = k' then a_s idx else 0 := by rfl

theorem spodAmpBlockDiag_apply [DecidableEq κ] (a_s : Sigma ρ → ℝ) (idx : Sigma ρ) (k' : κ) :
    spodAmpBlockDiag a_s idx k' = if idx.1 = k' then a_s idx else 0 := by rfl

@[simp, grind =]
theorem spodAmpBlockDiag_zero [DecidableEq κ] : spodAmpBlockDiag (0 : Sigma ρ → ℝ) = 0 := by
  ext idx k'; simp [spodAmpBlockDiag_apply]

theorem spodAmpBlockDiag_add [DecidableEq κ] (a b : Sigma ρ → ℝ) :
    spodAmpBlockDiag (a + b) = spodAmpBlockDiag a + spodAmpBlockDiag b := by
  ext idx k'; by_cases h : idx.1 = k' <;> simp [spodAmpBlockDiag_apply, h]

theorem spodAmpBlockDiag_smul [DecidableEq κ] (c : ℝ) (a : Sigma ρ → ℝ) :
    spodAmpBlockDiag (c • a) = c • spodAmpBlockDiag a := by
  ext idx k'; by_cases h : idx.1 = k' <;> simp [spodAmpBlockDiag_apply, h]

@[simp, grind =]
theorem spodAmpBlockDiag_mulVec [Fintype κ] [DecidableEq κ] (a_s : Sigma ρ → ℝ) (h : κ → ℝ)
    (idx : Sigma ρ) : (spodAmpBlockDiag a_s *ᵥ h) idx = a_s idx * h idx.1 := by
  simp [Matrix.mulVec, dotProduct, spodAmpBlockDiag_apply]

@[simp, grind =]
theorem transpose_spodAmpBlockDiag_mulVec [Fintype κ] [DecidableEq κ]
    [∀ k, Fintype (ρ k)] (a_s : Sigma ρ → ℝ) (w : Sigma ρ → ℝ) (k : κ) :
    ((spodAmpBlockDiag a_s)ᵀ *ᵥ w) k = ∑ i : ρ k, a_s ⟨k, i⟩ * w ⟨k, i⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, spodAmpBlockDiag_apply,
    ite_mul, zero_mul, Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'; exact Finset.sum_eq_zero fun i _ ↦ by simp [hk']
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Gram product `(D_s(a_s))ᵀ * D_s(b_s)` is diagonal in the frame index `κ`. -/
theorem transpose_spodAmpBlockDiag_mul_spodAmpBlockDiag [DecidableEq κ] [Fintype κ]
    [∀ k, Fintype (ρ k)] (a_s b_s : Sigma ρ → ℝ) (k₁ k₂ : κ) :
    ((spodAmpBlockDiag a_s)ᵀ * spodAmpBlockDiag b_s) k₁ k₂ =
      if k₁ = k₂ then ∑ i : ρ k₁, a_s ⟨k₁, i⟩ * b_s ⟨k₁, i⟩ else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  by_cases h : k₁ = k₂
  · subst h; simp only [ite_true]
    rw [Finset.sum_eq_single k₁]
    · simp [spodAmpBlockDiag_apply]
    · intro k' _ hk'; exact Finset.sum_eq_zero fun i _ ↦ by simp [spodAmpBlockDiag_apply, hk']
    · intro hk; exact absurd (Finset.mem_univ k₁) hk
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hk₁ : k' = k₁
    · subst hk₁; simp [spodAmpBlockDiag_apply, h]
    · simp [spodAmpBlockDiag_apply, hk₁]

/-- Bundled linear map `a_s ↦ D_s(a_s)`. -/
def spodAmpBlockDiagLM [DecidableEq κ] : (Sigma ρ → ℝ) →ₗ[ℝ] Matrix (Sigma ρ) κ ℝ where
  toFun := spodAmpBlockDiag
  map_add' := spodAmpBlockDiag_add
  map_smul' := fun c a ↦ by simpa using spodAmpBlockDiag_smul c a

theorem spodAmpBlockDiagLM_apply [DecidableEq κ] (a_s : Sigma ρ → ℝ) :
    spodAmpBlockDiagLM a_s = spodAmpBlockDiag a_s := by rfl

section FlatteningBridge

/-- Canonical `Fin`-indexed flattening `(Σ k : Fin K, Fin (p k)) ≃ Fin (∑ k, p k)`. -/
def spodFinModeEquiv {K : ℕ} (p : Fin K → ℕ) : (Σ k : Fin K, Fin (p k)) ≃ Fin (∑ k, p k) :=
  finSigmaFinEquiv

theorem spodFinModeEquiv_def {K : ℕ} (p : Fin K → ℕ) :
    spodFinModeEquiv p = finSigmaFinEquiv := by rfl

/-- Canonical `Fin`-indexed flattening `Sigma ρ ≃ Fin (∑ k, Fintype.card (ρ k))`. -/
noncomputable def spodModeEquiv (κ : Type*) (ρ : κ → Type*) [Fintype κ]
    [∀ k, Fintype (ρ k)] : Sigma ρ ≃ Fin (∑ k : κ, Fintype.card (ρ k)) :=
  let eκ := Fintype.equivFin κ
  let e1 : Sigma ρ ≃ Σ j : Fin (Fintype.card κ), Fin (Fintype.card (ρ (eκ.symm j))) :=
    (Equiv.sigmaCongrLeft' eκ).trans (Equiv.sigmaCongrRight fun _ ↦ Fintype.equivFin _)
  e1.trans (finSigmaFinEquiv.trans (finCongr (eκ.symm.sum_comp fun k ↦ Fintype.card (ρ k))))

/-- Reindexing `spodBasisMatrix` along `e : Sigma ρ ≃ Fin r` preserves matrix-vector action. -/
theorem spodBasisMatrix_submatrix_mulVec [Fintype m] [Fintype κ] [∀ k, Fintype (ρ k)]
    {r : ℕ} (e : Sigma ρ ≃ Fin r) (T_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (z_s : κ → ℝ) (a_s : Sigma ρ → ℝ) :
    (spodBasisMatrix T_bar U z_s).submatrix id e.symm *ᵥ (a_s ∘ e.symm) =
      spodBasisMatrix T_bar U z_s *ᵥ a_s := by
  ext x
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  exact e.symm.sum_comp fun idx ↦ spodBasisMatrix T_bar U z_s x idx * a_s idx

/-- Reindexing `spodAmpBlockDiag` along `e : Sigma ρ ≃ Fin r` preserves matrix-vector action. -/
theorem spodAmpBlockDiag_submatrix_mulVec [Fintype κ] [DecidableEq κ]
    {r : ℕ} (e : Sigma ρ ≃ Fin r) (a_s : Sigma ρ → ℝ) (h : κ → ℝ) :
    ((spodAmpBlockDiag a_s).submatrix e.symm id *ᵥ h) ∘ e = spodAmpBlockDiag a_s *ᵥ h := by
  ext idx; simp [Matrix.mulVec, dotProduct, spodAmpBlockDiag_apply]

end FlatteningBridge

section SystemMatrices

variable {r : Type*}

/-- State mass matrix `M_{1,s}(z_s) = V_s(z_s)ᵀ * V_s(z_s)`. -/
@[expose] def spodM1 [Fintype m] (V_s : Matrix m r ℝ) : Matrix r r ℝ := V_sᵀ * V_s

theorem spodM1_def [Fintype m] (V_s : Matrix m r ℝ) : spodM1 V_s = V_sᵀ * V_s := by rfl

@[simp, grind =] theorem spodM1_apply [Fintype m] (V_s : Matrix m r ℝ) (i j : r) :
    spodM1 V_s i j = ∑ x : m, V_s x i * V_s x j := by simp [spodM1_def, Matrix.mul_apply]

/-- Derivative mass matrix `M_{2,s}(z_s) = W_s(z_s)ᵀ * W_s(z_s)`. -/
@[expose] def spodM2 [Fintype m] (W_s : Matrix m r ℝ) : Matrix r r ℝ := W_sᵀ * W_s

theorem spodM2_def [Fintype m] (W_s : Matrix m r ℝ) : spodM2 W_s = W_sᵀ * W_s := by rfl

@[simp, grind =] theorem spodM2_apply [Fintype m] (W_s : Matrix m r ℝ) (i j : r) :
    spodM2 W_s i j = ∑ x : m, W_s x i * W_s x j := by simp [spodM2_def, Matrix.mul_apply]

/-- Mixed coupling matrix `N_s(z_s) = V_s(z_s)ᵀ * W_s(z_s)`. -/
@[expose] def spodN [Fintype m] (V_s W_s : Matrix m r ℝ) : Matrix r r ℝ := V_sᵀ * W_s

theorem spodN_def [Fintype m] (V_s W_s : Matrix m r ℝ) : spodN V_s W_s = V_sᵀ * W_s := by rfl

@[simp, grind =] theorem spodN_apply [Fintype m] (V_s W_s : Matrix m r ℝ) (i j : r) :
    spodN V_s W_s i j = ∑ x : m, V_s x i * W_s x j := by simp [spodN_def, Matrix.mul_apply]

/-- Reduced state operator `A_{1,s}(z_s) = V_s(z_s)ᵀ * A * V_s(z_s)`. -/
@[expose] def spodA1 [Fintype m] (A : Matrix m m ℝ) (V_s : Matrix m r ℝ) : Matrix r r ℝ :=
  V_sᵀ * A * V_s

theorem spodA1_def [Fintype m] (A : Matrix m m ℝ) (V_s : Matrix m r ℝ) :
    spodA1 A V_s = V_sᵀ * A * V_s := by rfl

theorem spodA1_apply [Fintype m] (A : Matrix m m ℝ) (V_s : Matrix m r ℝ)
    (i j : r) : spodA1 A V_s i j = (V_sᵀ * A * V_s) i j := by rfl

/-- Reduced cross operator `A_{2,s}(z_s) = W_s(z_s)ᵀ * A * V_s(z_s)`. -/
@[expose] def spodA2 [Fintype m] (A : Matrix m m ℝ) (V_s W_s : Matrix m r ℝ) : Matrix r r ℝ :=
  W_sᵀ * A * V_s

theorem spodA2_def [Fintype m] (A : Matrix m m ℝ) (V_s W_s : Matrix m r ℝ) :
    spodA2 A V_s W_s = W_sᵀ * A * V_s := by rfl

theorem spodA2_apply [Fintype m] (A : Matrix m m ℝ) (V_s W_s : Matrix m r ℝ)
    (i j : r) : spodA2 A V_s W_s i j = (W_sᵀ * A * V_s) i j := by rfl

theorem spodM1_isSymm [Fintype m] (V_s : Matrix m r ℝ) : (spodM1 V_s).IsSymm := by
  rw [spodM1_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem spodM2_isSymm [Fintype m] (W_s : Matrix m r ℝ) : (spodM2 W_s).IsSymm := by
  rw [spodM2_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem spodN_transpose [Fintype m] (V_s W_s : Matrix m r ℝ) :
    (spodN V_s W_s)ᵀ = spodN W_s V_s := by
  rw [spodN_def, spodN_def, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem spodM1_posSemidef [Fintype m] (V_s : Matrix m r ℝ) :
    (spodM1 V_s).PosSemidef := by
  simpa only [spodM1_def, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self V_s

theorem spodM2_posSemidef [Fintype m] (W_s : Matrix m r ℝ) :
    (spodM2 W_s).PosSemidef := by
  simpa only [spodM2_def, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self W_s

theorem spodM1_posDef_iff_mulVec_injective [Fintype m] [Fintype r] (V_s : Matrix m r ℝ) :
    (spodM1 V_s).PosDef ↔ Function.Injective V_s.mulVec := by
  refine ⟨fun h v₁ v₂ hv ↦
    h.mulVec_injective (by simp only [spodM1_def, ← Matrix.mulVec_mulVec, hv]), fun h ↦ ?_⟩
  simpa only [spodM1_def, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self V_s h

/-- Lifted FOM state vector `q_hat = V_s *ᵥ a_s`. -/
@[expose] def spodLift [Fintype r] (V_s : Matrix m r ℝ) (a_s : r → ℝ) : m → ℝ := V_s *ᵥ a_s

theorem spodLift_def [Fintype r] (V_s : Matrix m r ℝ) (a_s : r → ℝ) :
    spodLift V_s a_s = V_s *ᵥ a_s := by rfl

theorem spodLift_apply [Fintype r] (V_s : Matrix m r ℝ) (a_s : r → ℝ)
    (x : m) : spodLift V_s a_s x = (V_s *ᵥ a_s) x := by rfl

end SystemMatrices

section BlockMassAndJacobian

/-- Column-concatenated sPOD tangent Jacobian `J = [V_s, W_s D_s(a_s)] ∈ ℝ^{m × (r + K)}`. -/
@[expose] def spodJacobian [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]
    (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) : Matrix m (Sigma ρ ⊕ κ) ℝ :=
  Matrix.fromCols V_s (W_s * spodAmpBlockDiag a_s)

theorem spodJacobian_def [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]
    (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) :
    spodJacobian V_s W_s a_s = Matrix.fromCols V_s (W_s * spodAmpBlockDiag a_s) := by rfl

@[simp, grind =] theorem spodJacobian_apply_inl [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) (x : m)
    (idx : Sigma ρ) : spodJacobian V_s W_s a_s x (Sum.inl idx) = V_s x idx := by rfl

@[simp, grind =] theorem spodJacobian_apply_inr [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) (x : m) (k : κ) :
    spodJacobian V_s W_s a_s x (Sum.inr k) = (W_s * spodAmpBlockDiag a_s) x k := by rfl

theorem spodJacobian_mulVec_elim [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]
    (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) (h_a : Sigma ρ → ℝ) (h_z : κ → ℝ) :
    spodJacobian V_s W_s a_s *ᵥ Sum.elim h_a h_z =
      V_s *ᵥ h_a + (W_s * spodAmpBlockDiag a_s) *ᵥ h_z := by
  rw [spodJacobian_def, Matrix.fromCols_mulVec_sumElim]

variable [Fintype m] [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ρ k)]

/-- The `2 × 2` block sPOD-Galerkin mass matrix
`[[M_{1,s}, N_s D_s(a_s)], [D_s(a_s)ᵀ N_sᵀ, D_s(a_s)ᵀ M_{2,s} D_s(a_s)]]`. -/
@[expose] def spodMassMatrix (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) :
    Matrix (Sigma ρ ⊕ κ) (Sigma ρ ⊕ κ) ℝ :=
  Matrix.fromBlocks (spodM1 V_s) (spodN V_s W_s * spodAmpBlockDiag a_s)
    ((spodAmpBlockDiag a_s)ᵀ * (spodN V_s W_s)ᵀ)
    ((spodAmpBlockDiag a_s)ᵀ * spodM2 W_s * spodAmpBlockDiag a_s)

theorem spodMassMatrix_def (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) :
    spodMassMatrix V_s W_s a_s =
      Matrix.fromBlocks (spodM1 V_s) (spodN V_s W_s * spodAmpBlockDiag a_s)
        ((spodAmpBlockDiag a_s)ᵀ * (spodN V_s W_s)ᵀ)
        ((spodAmpBlockDiag a_s)ᵀ * spodM2 W_s * spodAmpBlockDiag a_s) := by rfl

@[simp, grind =] theorem spodMassMatrix_toBlocks₁₁ (V_s W_s : Matrix m (Sigma ρ) ℝ)
    (a_s : Sigma ρ → ℝ) : (spodMassMatrix V_s W_s a_s).toBlocks₁₁ = spodM1 V_s := by rfl

@[simp, grind =] theorem spodMassMatrix_toBlocks₁₂ (V_s W_s : Matrix m (Sigma ρ) ℝ)
    (a_s : Sigma ρ → ℝ) :
    (spodMassMatrix V_s W_s a_s).toBlocks₁₂ = spodN V_s W_s * spodAmpBlockDiag a_s := by rfl

@[simp, grind =] theorem spodMassMatrix_toBlocks₂₁ (V_s W_s : Matrix m (Sigma ρ) ℝ)
    (a_s : Sigma ρ → ℝ) :
    (spodMassMatrix V_s W_s a_s).toBlocks₂₁ = (spodAmpBlockDiag a_s)ᵀ * (spodN V_s W_s)ᵀ := by rfl

@[simp, grind =] theorem spodMassMatrix_toBlocks₂₂ (V_s W_s : Matrix m (Sigma ρ) ℝ)
    (a_s : Sigma ρ → ℝ) :
    (spodMassMatrix V_s W_s a_s).toBlocks₂₂ =
      (spodAmpBlockDiag a_s)ᵀ * spodM2 W_s * spodAmpBlockDiag a_s := by rfl

/-- Gram factorization `spodMassMatrix V_s W_s a_s = Jᵀ * J` for `J = [V_s, W_s D_s(a_s)]`. -/
theorem spodMassMatrix_eq_transpose_mul_self (V_s W_s : Matrix m (Sigma ρ) ℝ)
    (a_s : Sigma ρ → ℝ) :
    spodMassMatrix V_s W_s a_s = (spodJacobian V_s W_s a_s)ᵀ * spodJacobian V_s W_s a_s := by
  rw [spodMassMatrix_def, spodJacobian_def, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
  congr 1
  · rw [spodN_def, Matrix.mul_assoc]
  · rw [Matrix.transpose_mul, spodN_def, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  · simp only [Matrix.transpose_mul, spodM2_def, Matrix.mul_assoc]

theorem spodMassMatrix_isSymm (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) :
    (spodMassMatrix V_s W_s a_s).IsSymm := by
  rw [spodMassMatrix_eq_transpose_mul_self, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]

theorem spodMassMatrix_posSemidef (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) :
    (spodMassMatrix V_s W_s a_s).PosSemidef := by
  rw [spodMassMatrix_eq_transpose_mul_self]
  simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (spodJacobian V_s W_s a_s)

/-- `spodMassMatrix` is positive definite iff `J.mulVec` is injective. -/
theorem spodMassMatrix_posDef_iff_mulVec_injective (V_s W_s : Matrix m (Sigma ρ) ℝ)
    (a_s : Sigma ρ → ℝ) :
    (spodMassMatrix V_s W_s a_s).PosDef ↔ Function.Injective (spodJacobian V_s W_s a_s).mulVec := by
  refine ⟨fun h v₁ v₂ hv ↦
    h.mulVec_injective
      (by simp only [spodMassMatrix_eq_transpose_mul_self, ← Matrix.mulVec_mulVec, hv]),
    fun h ↦ ?_⟩
  rw [spodMassMatrix_eq_transpose_mul_self]
  simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self (spodJacobian V_s W_s a_s) h

/-- `spodMassMatrix` is invertible (`IsUnit`) iff `J.mulVec` is injective. -/
theorem spodMassMatrix_isUnit_iff_mulVec_injective [∀ k, DecidableEq (ρ k)]
    (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) :
    IsUnit (spodMassMatrix V_s W_s a_s) ↔
      Function.Injective (spodJacobian V_s W_s a_s).mulVec := by
  rw [← (spodMassMatrix_posSemidef V_s W_s a_s).posDef_iff_isUnit,
    spodMassMatrix_posDef_iff_mulVec_injective]

/-- `spodMassMatrix` is positive definite iff the columns of `[V_s, W_s D_s(a_s)]` are linearly
independent over `ℝ`. -/
theorem spodMassMatrix_posDef_iff_linearIndependent (V_s W_s : Matrix m (Sigma ρ) ℝ)
    (a_s : Sigma ρ → ℝ) :
    (spodMassMatrix V_s W_s a_s).PosDef ↔
      LinearIndependent ℝ (spodJacobian V_s W_s a_s).col := by
  rw [spodMassMatrix_posDef_iff_mulVec_injective, Fintype.linearIndependent_iff]
  constructor
  · intro hinj g hg i
    have hmul : (spodJacobian V_s W_s a_s) *ᵥ g = (spodJacobian V_s W_s a_s) *ᵥ 0 := by
      rw [Matrix.mulVec_zero]; ext x
      have hx := congrFun hg x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hx
      simpa only [Matrix.mulVec, dotProduct, mul_comm, Pi.zero_apply] using hx
    exact congrFun (hinj hmul) i
  · intro hli v₁ v₂ hv
    have hsub : (spodJacobian V_s W_s a_s) *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    have hsum : ∑ i : Sigma ρ ⊕ κ, (v₁ i - v₂ i) • (spodJacobian V_s W_s a_s).col i = 0 := by
      ext x
      have hx := congrFun hsub x
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply] at hx
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
        Pi.zero_apply, mul_comm] using hx
    ext i; exact sub_eq_zero.mp (hli (v₁ - v₂) hsum i)

@[simp]
theorem spodMassMatrix_zero_amp (V_s W_s : Matrix m (Sigma ρ) ℝ) :
    spodMassMatrix V_s W_s 0 = Matrix.fromBlocks (spodM1 V_s) 0 0 0 := by
  simp [spodMassMatrix_def]

/-- Whenever `κ` is nonempty, `spodMassMatrix V_s W_s 0` is singular (not positive definite). -/
theorem not_posDef_spodMassMatrix_zero [Nonempty κ] (V_s W_s : Matrix m (Sigma ρ) ℝ) :
    ¬ (spodMassMatrix V_s W_s 0).PosDef := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  intro h; have hdiag := h.diag_pos (i := Sum.inr k₀); simp [spodMassMatrix_zero_amp] at hdiag

end BlockMassAndJacobian

end BasisAndSystemMatrices

end Papers.arxiv_2412_18950
