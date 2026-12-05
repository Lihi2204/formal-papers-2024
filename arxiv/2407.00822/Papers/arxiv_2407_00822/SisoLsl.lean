module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Druskin, S. Moskow, and M. Zaslavsky,
   "ROM inversion of monostatic data lifted to full MIMO", arXiv:2407.00822,
   https://arxiv.org/abs/2407.00822v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.NumericalAnalysis.ModelReduction.Quasimatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2407_00822.WaveModel

/-!
# Step 1: SISO Snapshots, Mass Matrix, Cholesky Orthogonalization, and Time Interpolation

This module formalizes the snapshot, mass-matrix, Cholesky causal orthogonalization, and
piecewise-linear time interpolation components of Section 3 ("Step 1: The LSL algorithm for SISO
data") of V. Druskin, S. Moskow, and M. Zaslavsky, *ROM inversion of monostatic data lifted to full
MIMO* (`arXiv:2407.00822v1`), under standard Lean axioms.

## Main declarations

- **SISO snapshots and mass matrices from monostatic data**:
  - `sisoSnapshots`, `sisoSnapshots_def`, `sisoSnapshots_apply`, `sisoMassMatrix`,
    `sisoMassMatrix_def`, `sisoMassMatrix_apply_snapshots`, `sisoMassMatrix_apply`,
    `sisoMassMatrix_l2Omega_apply`, `sisoMassMatrix_eq_inner_comp`,
    `sisoMassMatrix_l2Omega_eq_integral_comp`.
  - `sisoMassFromResponse`, `sisoMassFromResponse_def`, `sisoMassFromResponse_apply`,
    `natDist_lt_two_mul_sub_one`, `sisoMassFromSamples`, `sisoMassFromSamples_def`,
    `sisoMassFromSamples_apply`, `sisoTransfer_neg`, `sisoMassMatrix_eq_sisoMassFromResponse`,
    `sisoMassMatrix_eq_sisoMassFromSamples`, `isSymm_sisoMassMatrix`,
    `isSymm_sisoMassFromResponse`, `isSymm_sisoMassFromSamples`, `posSemidef_sisoMassMatrix`,
    `posDef_sisoMassMatrix_iff_linearIndependent`.
- **Canonical upper-triangular Cholesky factorization and uniqueness** (polymorphic over finite
  linear orders `ι` for reuse on both SISO `Fin n` and lifted MIMO `Lex (Fin (N + 1) × Fin K)`):
  - `choleskyUpper`, `choleskyUpper_def`, `choleskyUpper_of_posSemidef`,
    `choleskyUpper_of_not_posSemidef`, `isUpperTriangular_choleskyUpper`,
    `choleskyUpper_diag_nonneg`, `transpose_choleskyUpper_mul_self`,
    `det_eq_prod_choleskyUpper_diag_sq`, `choleskyUpper_diag_pos_of_posDef`,
    `isUnit_choleskyUpper_of_posDef`, `isUpperTriangular_inv`,
    `eq_of_isUpperTriangular_pos_diag_transpose_mul_self_eq`,
    `eq_choleskyUpper_of_isUpperTriangular_pos_diag`, `choleskyUpper_one`.
- **Sequential causal orthogonalization and data-generated SISO snapshots**:
  - `orthSnapshots`, `orthSnapshots_def`, `orthSnapshots_apply`, `quasimatrixMul_orthSnapshots`,
    `orthonormal_orthSnapshots`, `orthonormal_orthSnapshots_choleskyUpper`,
    `causalSpan_orthSnapshots`.
  - `sisoDataSnapshots`, `sisoDataSnapshots_def`, `sisoDataSnapshots_apply`,
    `sisoDataSnapshots_eq_mul_inv_mul`, `quasimatrixInner_sisoDataSnapshots`,
    `causalSpan_sisoDataSnapshots`, `sisoDataSnapshots_self`,
    `quasimatrixInner_sisoDataSnapshots_of_sisoTransfer`.
- **Even piecewise-linear time interpolation**:
  - `snapshotTimeInterp`, `snapshotTimeInterp_zero_len`, `snapshotTimeInterp_succ_def`,
    `snapshotTimeInterp_neg`, `snapshotTimeInterp_node`, `snapshotTimeInterp_eq_last_of_le`,
    `snapshotTimeInterp_eq_piecewise`, `continuous_snapshotTimeInterp`, `snapshotTimeInterp_zero`,
    `snapshotTimeInterp_add`, `snapshotTimeInterp_smul`, `snapshotTimeInterp_neg_fun`,
    `snapshotTimeInterp_sub`, `norm_snapshotTimeInterp_le_of_forall_norm_le`.

## Source correspondence

- Equations `\eqref{datadefradar}` and `\eqref{massmatrixj}`–`\eqref{massmatrixj2}`:
  `sisoSnapshots`, `sisoMassMatrix`, `sisoMassMatrix_l2Omega_apply`,
  `sisoMassMatrix_eq_inner_comp`, `sisoMassMatrix_l2Omega_eq_integral_comp`.
- Equation `\eqref{massfromdataj}`: `sisoMassFromResponse`, `sisoMassFromSamples`,
  `sisoMassMatrix_eq_sisoMassFromResponse`, `sisoMassMatrix_eq_sisoMassFromSamples`.
- Equations `\eqref{vdefj}`, `\eqref{massmatrix0j}`, `\eqref{v0defj}`, and `\eqref{internalj}`:
  `choleskyUpper`, `orthSnapshots`, `orthonormal_orthSnapshots_choleskyUpper`,
  `causalSpan_orthSnapshots`, `sisoDataSnapshots`, `sisoDataSnapshots_eq_mul_inv_mul`,
  `quasimatrixInner_sisoDataSnapshots`, `causalSpan_sisoDataSnapshots`.
- Piecewise-linear time interpolation for `\eqref{LipschLj}`: `snapshotTimeInterp`,
  `snapshotTimeInterp_neg`, `snapshotTimeInterp_node`, `snapshotTimeInterp_eq_last_of_le`,
  `snapshotTimeInterp_eq_piecewise`, `continuous_snapshotTimeInterp`,
  `norm_snapshotTimeInterp_le_of_forall_norm_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_00822

open Filter MeasureTheory PaperLib Set TopologicalSpace Topology WithLp
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. SISO Snapshots and Mass Matrices from Monostatic Data -/

section SisoMassMatrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Forward wave snapshots $u_k = \cos(\sqrt{A} k\tau) g$ for $k = 0, \dots, n - 1$ at uniform
sampling interval `τ`. -/
def sisoSnapshots (A : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) : Fin n → H :=
  fun k : Fin n ↦ waveSol A g (((k : ℕ) : ℝ) * τ)

/-- Definitional unfolding of `sisoSnapshots`. -/
theorem sisoSnapshots_def (A : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) :
    sisoSnapshots A τ n g = fun k : Fin n ↦ waveSol A g (((k : ℕ) : ℝ) * τ) := rfl

/-- Entrywise evaluation of `sisoSnapshots`. -/
@[simp, grind =]
theorem sisoSnapshots_apply (A : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) (k : Fin n) :
    sisoSnapshots A τ n g k = waveSol A g (((k : ℕ) : ℝ) * τ) := rfl

/-- The $n \times n$ SISO mass (Gram) matrix $M_{kl} = \langle u_k, u_l \rangle_H$ associated
with a single source `g : H`. -/
def sisoMassMatrix (A : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) : Matrix (Fin n) (Fin n) ℝ :=
  ReducedOrder.quasimatrixInner (sisoSnapshots A τ n g) (sisoSnapshots A τ n g)

/-- Definitional unfolding of `sisoMassMatrix`. -/
theorem sisoMassMatrix_def (A : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) :
    sisoMassMatrix A τ n g =
      ReducedOrder.quasimatrixInner (sisoSnapshots A τ n g) (sisoSnapshots A τ n g) := rfl

/-- Entrywise evaluation of `sisoMassMatrix` in terms of `sisoSnapshots`. -/
theorem sisoMassMatrix_apply_snapshots (A : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H)
    (k l : Fin n) :
    sisoMassMatrix A τ n g k l = ⟪sisoSnapshots A τ n g k, sisoSnapshots A τ n g l⟫_ℝ := by
  rw [sisoMassMatrix_def, ReducedOrder.quasimatrixInner_apply]

/-- Entrywise evaluation of `sisoMassMatrix` in terms of `waveSol`. -/
@[simp, grind =]
theorem sisoMassMatrix_apply (A : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) (k l : Fin n) :
    sisoMassMatrix A τ n g k l =
      ⟪waveSol A g (((k : ℕ) : ℝ) * τ), waveSol A g (((l : ℕ) : ℝ) * τ)⟫_ℝ := by
  rw [sisoMassMatrix_apply_snapshots, sisoSnapshots_apply, sisoSnapshots_apply]

/-- Concrete spatial-integral representation of `sisoMassMatrix` on $L^2(\Omega)$:
$M_{kl} = \int_\Omega u_k(x)\,u_l(x)\,dx$. -/
theorem sisoMassMatrix_l2Omega_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : L2Omega Ω →ₗ.[ℝ] L2Omega Ω) (τ : ℝ) (n : ℕ) (g : L2Omega Ω) (k l : Fin n) :
    sisoMassMatrix A τ n g k l =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        sisoSnapshots A τ n g k x * sisoSnapshots A τ n g l x := by
  rw [sisoMassMatrix_apply_snapshots, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change ⟪sisoSnapshots A τ n g k x, sisoSnapshots A τ n g l x⟫_ℝ = _
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Spectral cosine-product representation of `sisoMassMatrix`:
$M_{kl} = \langle g, \cos(\sqrt{A}k\tau)\cos(\sqrt{A}l\tau) g \rangle_H$. -/
theorem sisoMassMatrix_eq_inner_comp (A : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) (k l : Fin n) :
    sisoMassMatrix A τ n g k l =
      ⟪g, waveCosOp A (((k : ℕ) : ℝ) * τ) (waveCosOp A (((l : ℕ) : ℝ) * τ) g)⟫_ℝ := by
  rw [sisoMassMatrix_apply, waveSol_def, waveSol_def, inner_waveCosOp_left]

/-- Spatial-integral cosine-product representation of `sisoMassMatrix` on $L^2(\Omega)$. -/
theorem sisoMassMatrix_l2Omega_eq_integral_comp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : L2Omega Ω →ₗ.[ℝ] L2Omega Ω) (τ : ℝ) (n : ℕ) (g : L2Omega Ω) (k l : Fin n) :
    sisoMassMatrix A τ n g k l =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        g x * (waveCosOp A (((k : ℕ) : ℝ) * τ) (waveCosOp A (((l : ℕ) : ℝ) * τ) g)) x := by
  rw [sisoMassMatrix_eq_inner_comp, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change ⟪g x, (waveCosOp A (((k : ℕ) : ℝ) * τ)
    (waveCosOp A (((l : ℕ) : ℝ) * τ) g)) x⟫_ℝ = _
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Continuous-time SISO data-to-mass matrix constructed from a scalar transfer response `f`:
$M_{kl} = \tfrac{1}{2}(f((k-l)\tau) + f((k+l)\tau))$. -/
def sisoMassFromResponse (f : ℝ → ℝ) (τ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l : Fin n ↦
    (1 / 2 : ℝ) *
      (f ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * τ) + f ((((k : ℕ) : ℝ) + ((l : ℕ) : ℝ)) * τ))

/-- Definitional unfolding of `sisoMassFromResponse`. -/
theorem sisoMassFromResponse_def (f : ℝ → ℝ) (τ : ℝ) (n : ℕ) :
    sisoMassFromResponse f τ n = Matrix.of fun k l : Fin n ↦
      (1 / 2 : ℝ) *
        (f ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * τ) + f ((((k : ℕ) : ℝ) + ((l : ℕ) : ℝ)) * τ)) :=
  rfl

/-- Entrywise evaluation of `sisoMassFromResponse`. -/
@[simp, grind =]
theorem sisoMassFromResponse_apply (f : ℝ → ℝ) (τ : ℝ) (n : ℕ) (k l : Fin n) :
    sisoMassFromResponse f τ n k l =
      (1 / 2 : ℝ) *
        (f ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * τ) + f ((((k : ℕ) : ℝ) + ((l : ℕ) : ℝ)) * τ)) :=
  rfl

/-- Index bound `Nat.dist k l < 2 * n - 1` for `k, l : Fin n`. -/
theorem natDist_lt_two_mul_sub_one {n : ℕ} (k l : Fin n) :
    Nat.dist k.1 l.1 < 2 * n - 1 := by
  have hk := k.isLt
  have hl := l.isLt
  rcases le_total k.1 l.1 with h | h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_eq_sub_of_le_right h]; omega

/-- Discrete `(2 * n - 1)`-sample SISO data-to-mass matrix:
$M_{kl} = \tfrac{1}{2}(d_{|k-l|} + d_{k+l})$. -/
def sisoMassFromSamples {n : ℕ} (d : Fin (2 * n - 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l : Fin n ↦
    (1 / 2 : ℝ) *
      (d ⟨Nat.dist k.1 l.1, natDist_lt_two_mul_sub_one k l⟩ + d ⟨k.1 + l.1, by omega⟩)

/-- Definitional unfolding of `sisoMassFromSamples`. -/
theorem sisoMassFromSamples_def {n : ℕ} (d : Fin (2 * n - 1) → ℝ) :
    sisoMassFromSamples d = Matrix.of fun k l : Fin n ↦
      (1 / 2 : ℝ) *
        (d ⟨Nat.dist k.1 l.1, natDist_lt_two_mul_sub_one k l⟩ + d ⟨k.1 + l.1, by omega⟩) :=
  rfl

/-- Entrywise evaluation of `sisoMassFromSamples`. -/
@[simp, grind =]
theorem sisoMassFromSamples_apply {n : ℕ} (d : Fin (2 * n - 1) → ℝ) (k l : Fin n) :
    sisoMassFromSamples d k l =
      (1 / 2 : ℝ) *
        (d ⟨Nat.dist k.1 l.1, natDist_lt_two_mul_sub_one k l⟩ + d ⟨k.1 + l.1, by omega⟩) :=
  rfl

/-- Time-reversal symmetry of the monostatic transfer response `sisoTransfer`. -/
theorem sisoTransfer_neg (A : H →ₗ.[ℝ] H) {K : ℕ} (g : Fin K → H) (j : Fin K) (t : ℝ) :
    sisoTransfer A g j (-t) = sisoTransfer A g j t := by
  rw [sisoTransfer_apply, sisoTransfer_apply, waveSol_neg]

/-- Exact mass-matrix recovery from the continuous-time monostatic response `sisoTransfer`. -/
theorem sisoMassMatrix_eq_sisoMassFromResponse {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {K : ℕ} (g : Fin K → H) (j : Fin K) (τ : ℝ) (n : ℕ) :
    sisoMassMatrix A τ n (g j) = sisoMassFromResponse (sisoTransfer A g j) τ n := by
  ext k l
  rw [sisoMassMatrix_apply, sisoMassFromResponse_apply, waveSol_def, waveSol_def,
    inner_waveCosOp_waveCosOp hA, sisoTransfer_apply, sisoTransfer_apply, waveSol_def, waveSol_def]
  rw [← sub_mul, ← add_mul]

/-- Exact mass-matrix recovery from the `2 * n - 1` discrete monostatic time samples. -/
theorem sisoMassMatrix_eq_sisoMassFromSamples {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {K : ℕ} (g : Fin K → H) (j : Fin K) (τ : ℝ) (n : ℕ) :
    sisoMassMatrix A τ n (g j) =
      sisoMassFromSamples (fun m : Fin (2 * n - 1) ↦ sisoTransfer A g j (((m : ℕ) : ℝ) * τ)) := by
  rw [sisoMassMatrix_eq_sisoMassFromResponse hA g j τ n]
  ext k l
  rw [sisoMassFromResponse_apply, sisoMassFromSamples_apply]
  have hdiff : sisoTransfer A g j ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * τ) =
      sisoTransfer A g j (((Nat.dist k.1 l.1 : ℕ) : ℝ) * τ) := by
    rcases le_total l.1 k.1 with h | h
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, ← neg_sub ((k : ℕ) : ℝ) ((l : ℕ) : ℝ),
        neg_mul, sisoTransfer_neg]
  have hsum : (((k : ℕ) : ℝ) + ((l : ℕ) : ℝ)) * τ = (((k.1 + l.1 : ℕ) : ℝ) * τ) := by
    push_cast; rfl
  rw [hdiff, hsum]

/-- Every SISO mass matrix is symmetric. -/
theorem isSymm_sisoMassMatrix (A : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) :
    (sisoMassMatrix A τ n g).IsSymm :=
  ReducedOrder.isSymm_quasimatrixInner_self (sisoSnapshots A τ n g)

/-- Symmetry of `sisoMassFromResponse` when the response `f` is even in time. -/
theorem isSymm_sisoMassFromResponse {f : ℝ → ℝ} (hf : ∀ t, f (-t) = f t) (τ : ℝ) (n : ℕ) :
    (sisoMassFromResponse f τ n).IsSymm := by
  ext k l
  rw [Matrix.transpose_apply, sisoMassFromResponse_apply, sisoMassFromResponse_apply]
  have h1 : f ((((l : ℕ) : ℝ) - ((k : ℕ) : ℝ)) * τ) =
      f ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * τ) := by
    rw [← hf, ← neg_mul, neg_sub]
  rw [h1, add_comm (((k : ℕ) : ℝ)) ((l : ℕ) : ℝ)]

/-- Unconditional symmetry of `sisoMassFromSamples`. -/
theorem isSymm_sisoMassFromSamples {n : ℕ} (d : Fin (2 * n - 1) → ℝ) :
    (sisoMassFromSamples d).IsSymm := by
  ext k l
  rw [Matrix.transpose_apply, sisoMassFromSamples_apply, sisoMassFromSamples_apply]
  have hdist : (⟨Nat.dist l.1 k.1, natDist_lt_two_mul_sub_one l k⟩ : Fin (2 * n - 1)) =
      ⟨Nat.dist k.1 l.1, natDist_lt_two_mul_sub_one k l⟩ :=
    Fin.ext (Nat.dist_comm l.1 k.1)
  have hadd : (⟨l.1 + k.1, by omega⟩ : Fin (2 * n - 1)) = ⟨k.1 + l.1, by omega⟩ :=
    Fin.ext (Nat.add_comm l.1 k.1)
  rw [hdist, hadd]

/-- Every SISO mass matrix is positive semidefinite. -/
theorem posSemidef_sisoMassMatrix (A : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) :
    (sisoMassMatrix A τ n g).PosSemidef :=
  ReducedOrder.posSemidef_quasimatrixInner_self (sisoSnapshots A τ n g)

/-- Positive definiteness of `sisoMassMatrix A τ n g` is equivalent to linear independence of
the SISO snapshot family `sisoSnapshots A τ n g`. -/
theorem posDef_sisoMassMatrix_iff_linearIndependent (A : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) :
    (sisoMassMatrix A τ n g).PosDef ↔ LinearIndependent ℝ (sisoSnapshots A τ n g) :=
  ReducedOrder.linearIndependent_iff_posDef_quasimatrixInner.symm

end SisoMassMatrix

/-! ### 2. Canonical Upper-Triangular Cholesky Factorization and Uniqueness -/

section UpperCholesky

/-- Canonical chosen upper-triangular Cholesky factor `U` of a real square matrix `M` over a
finite linear order `ι`, satisfying `Uᵀ * U = M` whenever `M.PosSemidef` (and `0` otherwise). -/
def choleskyUpper {ι : Type*} [Fintype ι] [LinearOrder ι] (M : Matrix ι ι ℝ) :
    Matrix ι ι ℝ := by
  classical
  exact if hM : M.PosSemidef then hM.exists_isUpperTriangular_transpose_mul_self.choose else 0

/-- Definitional unfolding of `choleskyUpper`. -/
theorem choleskyUpper_def {ι : Type*} [Fintype ι] [LinearOrder ι] (M : Matrix ι ι ℝ) :
    choleskyUpper M = by
      classical
      exact
        if hM : M.PosSemidef then hM.exists_isUpperTriangular_transpose_mul_self.choose else 0 :=
  rfl

/-- Characterization of `choleskyUpper M` when `M.PosSemidef`. -/
theorem choleskyUpper_of_posSemidef {ι : Type*} [Fintype ι] [LinearOrder ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) :
    choleskyUpper M = hM.exists_isUpperTriangular_transpose_mul_self.choose := by
  classical
  simp [choleskyUpper, hM]

/-- Vanishing of `choleskyUpper M` when `M` is not positive semidefinite. -/
theorem choleskyUpper_of_not_posSemidef {ι : Type*} [Fintype ι] [LinearOrder ι] {M : Matrix ι ι ℝ}
    (hM : ¬ M.PosSemidef) : choleskyUpper M = 0 := by
  classical
  simp [choleskyUpper, hM]

/-- `choleskyUpper M` is always upper triangular. -/
theorem isUpperTriangular_choleskyUpper {ι : Type*} [Fintype ι] [LinearOrder ι]
    (M : Matrix ι ι ℝ) : (choleskyUpper M).IsUpperTriangular := by
  by_cases hM : M.PosSemidef
  · rw [choleskyUpper_of_posSemidef hM]
    exact hM.exists_isUpperTriangular_transpose_mul_self.choose_spec.1
  · rw [choleskyUpper_of_not_posSemidef hM]
    intro i j _; rfl

/-- Every diagonal entry of `choleskyUpper M` is nonnegative. -/
theorem choleskyUpper_diag_nonneg {ι : Type*} [Fintype ι] [LinearOrder ι]
    (M : Matrix ι ι ℝ) (i : ι) : 0 ≤ choleskyUpper M i i := by
  by_cases hM : M.PosSemidef
  · rw [choleskyUpper_of_posSemidef hM]
    exact hM.exists_isUpperTriangular_transpose_mul_self.choose_spec.2.1 i
  · rw [choleskyUpper_of_not_posSemidef hM]
    rfl

/-- Cholesky reconstruction identity `(choleskyUpper M)ᵀ * choleskyUpper M = M` for every
positive semidefinite matrix `M`. -/
theorem transpose_choleskyUpper_mul_self {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    (choleskyUpper M)ᵀ * choleskyUpper M = M := by
  rw [choleskyUpper_of_posSemidef hM]
  exact hM.exists_isUpperTriangular_transpose_mul_self.choose_spec.2.2.symm

/-- Determinant formula `M.det = (∏ i, choleskyUpper M i i) ^ 2` for every positive semidefinite
matrix `M`. -/
theorem det_eq_prod_choleskyUpper_diag_sq {ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    M.det = (∏ i : ι, choleskyUpper M i i) ^ 2 := by
  nth_rw 1 [← transpose_choleskyUpper_mul_self hM]
  rw [Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_of_isUpperTriangular (isUpperTriangular_choleskyUpper M), sq]

/-- Every diagonal entry of `choleskyUpper M` is strictly positive when `M.PosDef`. -/
theorem choleskyUpper_diag_pos_of_posDef {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (i : ι) : 0 < choleskyUpper M i i := by
  classical
  have hdet_pos : 0 < M.det := hM.det_pos
  rw [det_eq_prod_choleskyUpper_diag_sq hM.posSemidef] at hdet_pos
  have hprod_ne : ∏ j : ι, choleskyUpper M j j ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hdet_pos
    exact lt_irrefl 0 hdet_pos
  have hne : choleskyUpper M i i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)
  exact lt_of_le_of_ne (choleskyUpper_diag_nonneg M i) hne.symm

/-- `choleskyUpper M` is invertible (`IsUnit`) whenever `M.PosDef`. -/
theorem isUnit_choleskyUpper_of_posDef {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : IsUnit (choleskyUpper M) := by
  rw [Matrix.isUnit_iff_isUnit_det,
    Matrix.det_of_isUpperTriangular (isUpperTriangular_choleskyUpper M), isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (choleskyUpper_diag_pos_of_posDef hM i).ne'

/-- The inverse of an upper-triangular matrix over `ℝ` (with Mathlib's zero convention on
singular matrices) is upper triangular. -/
theorem isUpperTriangular_inv {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U.IsUpperTriangular) : U⁻¹.IsUpperTriangular := by
  by_cases hdet : IsUnit U.det
  · have : Invertible U := Matrix.invertibleOfIsUnitDet U hdet
    exact Matrix.blockTriangular_inv_of_blockTriangular hU
  · rw [Matrix.nonsing_inv_apply_not_isUnit U hdet]
    intro i j _; rfl

private lemma mul_diag_of_isUpperTriangular {ι : Type*} [Fintype ι] [LinearOrder ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : ι) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hki | hik
    · rw [hA hki, zero_mul]
    · rw [hB hik, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Uniqueness of positive-diagonal upper-triangular Cholesky factors**: if `U₁, U₂` are upper
triangular with strictly positive diagonal entries and `U₁ᵀ * U₁ = U₂ᵀ * U₂`, then `U₁ = U₂`. -/
theorem eq_of_isUpperTriangular_pos_diag_transpose_mul_self_eq {ι : Type*} [Fintype ι]
    [LinearOrder ι] {U₁ U₂ : Matrix ι ι ℝ}
    (hU₁ : U₁.IsUpperTriangular) (hU₂ : U₂.IsUpperTriangular)
    (hpos₁ : ∀ i, 0 < U₁ i i) (hpos₂ : ∀ i, 0 < U₂ i i)
    (hgram : U₁ᵀ * U₁ = U₂ᵀ * U₂) : U₁ = U₂ := by
  classical
  have hdet₂ : IsUnit U₂.det := by
    rw [Matrix.det_of_isUpperTriangular hU₂, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos₂ i).ne'
  let Q : Matrix ι ι ℝ := U₁ * U₂⁻¹
  have hU₂inv_tri : U₂⁻¹.IsUpperTriangular := isUpperTriangular_inv hU₂
  have hQ_tri : Q.IsUpperTriangular := hU₁.mul hU₂inv_tri
  have hQ_orth : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = U₂⁻¹ᵀ * (U₁ᵀ * U₁) * U₂⁻¹ := by
          simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U₂⁻¹ᵀ * (U₂ᵀ * U₂) * U₂⁻¹ := by rw [hgram]
      _ = (U₂ * U₂⁻¹)ᵀ * (U₂ * U₂⁻¹) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv U₂ hdet₂, Matrix.transpose_one, Matrix.one_mul]
  have hQQ_t : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ_orth
  have hQinv : Q⁻¹ = Qᵀ := by
    have : Invertible Q := invertibleOfRightInverse Q Qᵀ hQQ_t
    exact Matrix.inv_eq_right_inv hQQ_t
  have hQt_tri : Qᵀ.IsUpperTriangular := hQinv ▸ isUpperTriangular_inv hQ_tri
  have hU₂inv_pos : ∀ i, 0 < U₂⁻¹ i i := fun i ↦ by
    have hmul : U₂⁻¹ i i * U₂ i i = 1 := by
      rw [← mul_diag_of_isUpperTriangular hU₂inv_tri hU₂ i, Matrix.nonsing_inv_mul U₂ hdet₂,
        Matrix.one_apply_eq]
    nlinarith [hpos₂ i]
  have hQ_pos : ∀ i, 0 < Q i i := fun i ↦ by
    change 0 < (U₁ * U₂⁻¹) i i
    rw [mul_diag_of_isUpperTriangular hU₁ hU₂inv_tri i]
    exact mul_pos (hpos₁ i) (hU₂inv_pos i)
  have hQ_one : Q = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [Matrix.one_apply_ne hij.ne]
      exact hQt_tri hij
    · have hsq : Q i i * Q i i = 1 := by
        have hdiag := congrFun (congrFun hQ_orth i) i
        rw [mul_diag_of_isUpperTriangular hQt_tri hQ_tri i, Matrix.transpose_apply,
          Matrix.one_apply_eq] at hdiag
        exact hdiag
      rw [Matrix.one_apply_eq]
      nlinarith [hQ_pos i]
    · rw [Matrix.one_apply_ne hij.ne', hQ_tri hij]
  calc U₁ = U₁ * (U₂⁻¹ * U₂) := by rw [Matrix.nonsing_inv_mul U₂ hdet₂, Matrix.mul_one]
    _ = Q * U₂ := by simp only [Q, Matrix.mul_assoc]
    _ = U₂ := by rw [hQ_one, Matrix.one_mul]

/-- Characterization of `choleskyUpper M` by upper triangularity and strictly positive diagonal. -/
theorem eq_choleskyUpper_of_isUpperTriangular_pos_diag {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M U : Matrix ι ι ℝ} (hU : U.IsUpperTriangular)
    (hdiag : ∀ i, 0 < U i i) (hM : Uᵀ * U = M) : U = choleskyUpper M := by
  classical
  have hdetU : U.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hdiag i).ne'
  have hM_psd : M.PosSemidef := by
    rw [← hM, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self U
  have hM_pd : M.PosDef := by
    rw [hM_psd.posDef_iff_det_ne_zero, ← hM, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hdetU hdetU
  exact eq_of_isUpperTriangular_pos_diag_transpose_mul_self_eq hU
    (isUpperTriangular_choleskyUpper M) hdiag (choleskyUpper_diag_pos_of_posDef hM_pd)
    (hM.trans (transpose_choleskyUpper_mul_self hM_psd).symm)

/-- The canonical upper-triangular Cholesky factor of the identity matrix is the identity. -/
@[simp]
theorem choleskyUpper_one {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι] :
    choleskyUpper (1 : Matrix ι ι ℝ) = 1 :=
  (eq_choleskyUpper_of_isUpperTriangular_pos_diag Matrix.blockTriangular_one
    (fun i ↦ by simp) (by simp)).symm

end UpperCholesky

/-! ### 3. Sequential Causal Orthogonalization and Data-Generated SISO Snapshots -/

section CausalOrthogonalization

/-- Sequentially orthogonalized snapshot family $\vec{v} = \vec{u} U^{-1}$. -/
def orthSnapshots {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (u : ι → H) (U : Matrix ι ι ℝ) : ι → H :=
  ReducedOrder.quasimatrixMul u U⁻¹

/-- Definitional unfolding of `orthSnapshots`. -/
theorem orthSnapshots_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (u : ι → H) (U : Matrix ι ι ℝ) :
    orthSnapshots u U = ReducedOrder.quasimatrixMul u U⁻¹ := rfl

/-- Columnwise expansion of `orthSnapshots`. -/
@[simp, grind =]
theorem orthSnapshots_apply {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (u : ι → H) (U : Matrix ι ι ℝ) (j : ι) :
    orthSnapshots u U j = ∑ i : ι, U⁻¹ i j • u i := by
  rw [orthSnapshots_def, ReducedOrder.quasimatrixMul_apply]

/-- Right multiplication of `orthSnapshots u U` by an invertible matrix `U` recovers `u`. -/
theorem quasimatrixMul_orthSnapshots {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {u : ι → H} {U : Matrix ι ι ℝ} (hU : IsUnit U) :
    ReducedOrder.quasimatrixMul (orthSnapshots u U) U = u := by
  rw [orthSnapshots_def, ReducedOrder.quasimatrixMul_mul,
    Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det U).mp hU),
    ReducedOrder.quasimatrixMul_one]

/-- When `uᵀ u = Uᵀ U` and `U` is invertible, `orthSnapshots u U` is an orthonormal family. -/
theorem orthonormal_orthSnapshots {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → H} {U : Matrix ι ι ℝ} (hU : IsUnit U)
    (hgram : ReducedOrder.quasimatrixInner u u = Uᵀ * U) :
    Orthonormal ℝ (orthSnapshots u U) := by
  rw [ReducedOrder.orthonormal_iff_quasimatrixInner_eq_one, orthSnapshots_def,
    ReducedOrder.quasimatrixInner_quasimatrixMul_left,
    ReducedOrder.quasimatrixInner_quasimatrixMul_right, hgram]
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  calc U⁻¹ᵀ * ((Uᵀ * U) * U⁻¹) = (U⁻¹ᵀ * Uᵀ) * (U * U⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (U * U⁻¹)ᵀ * (U * U⁻¹) := by rw [Matrix.transpose_mul]
    _ = 1 := by rw [Matrix.mul_nonsing_inv U hdet, Matrix.transpose_one, Matrix.one_mul]

/-- When the Gram matrix `quasimatrixInner u u` is positive definite, `orthSnapshots u
(choleskyUpper (quasimatrixInner u u))` is orthonormal. -/
theorem orthonormal_orthSnapshots_choleskyUpper {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {u : ι → H} (hgram : (ReducedOrder.quasimatrixInner u u).PosDef) :
    Orthonormal ℝ (orthSnapshots u (choleskyUpper (ReducedOrder.quasimatrixInner u u))) :=
  orthonormal_orthSnapshots (isUnit_choleskyUpper_of_posDef hgram)
    (transpose_choleskyUpper_mul_self hgram.posSemidef).symm

private lemma quasimatrixMul_mem_span_Iic {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ι : Type*} [Fintype ι] [LinearOrder ι] {u : ι → H} {U : Matrix ι ι ℝ}
    (hU : U.IsUpperTriangular) {j k : ι} (hjk : j ≤ k) :
    ReducedOrder.quasimatrixMul u U j ∈ Submodule.span ℝ (u '' Set.Iic k) := by
  rw [ReducedOrder.quasimatrixMul_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hik : i ≤ k
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hik, rfl⟩)
  · have hji : j < i := lt_of_le_of_lt hjk (lt_of_not_ge hik)
    rw [hU hji, zero_smul]
    exact Submodule.zero_mem _

private lemma causalSpan_quasimatrixMul {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {u : ι → H} {U : Matrix ι ι ℝ} (hU_tri : U.IsUpperTriangular) (hU : IsUnit U) (k : ι) :
    Submodule.span ℝ (ReducedOrder.quasimatrixMul u U '' Set.Iic k) =
      Submodule.span ℝ (u '' Set.Iic k) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, hj, rfl⟩
    exact quasimatrixMul_mem_span_Iic hU_tri hj
  · rintro _ ⟨j, hj, rfl⟩
    set v := ReducedOrder.quasimatrixMul u U
    have hu : u = ReducedOrder.quasimatrixMul v U⁻¹ := by
      dsimp [v]
      rw [ReducedOrder.quasimatrixMul_mul u U U⁻¹,
        Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hU),
        ReducedOrder.quasimatrixMul_one]
    rw [hu]
    exact quasimatrixMul_mem_span_Iic (isUpperTriangular_inv hU_tri) hj

/-- **Causal prefix-span preservation** for sequential upper-triangular orthogonalization:
for every `k : ι`, `orthSnapshots u U` spans the same prefix subspace as `u`. -/
theorem causalSpan_orthSnapshots {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    [Fintype ι] [LinearOrder ι] [DecidableEq ι] {u : ι → H} {U : Matrix ι ι ℝ}
    (hU_tri : U.IsUpperTriangular) (hU : IsUnit U) (k : ι) :
    Submodule.span ℝ (orthSnapshots u U '' Set.Iic k) = Submodule.span ℝ (u '' Set.Iic k) :=
  causalSpan_quasimatrixMul (isUpperTriangular_inv hU_tri)
    ((Matrix.isUnit_iff_isUnit_det U⁻¹).mpr (by
      rw [Matrix.det_nonsing_inv]
      exact ((Matrix.isUnit_iff_isUnit_det U).mp hU).ringInverse)) k

/-- Data-generated internal snapshots $\vec{\mathbf{u}} = \vec{v}^0 U = \vec{u}^0 (U^0)^{-1} U$,
transferring the background orthogonal basis to match the data mass matrix `M`. -/
def sisoDataSnapshots {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (u₀ : ι → H) (M₀ M : Matrix ι ι ℝ) : ι → H :=
  ReducedOrder.quasimatrixMul (orthSnapshots u₀ (choleskyUpper M₀)) (choleskyUpper M)

/-- Definitional unfolding of `sisoDataSnapshots`. -/
theorem sisoDataSnapshots_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (u₀ : ι → H) (M₀ M : Matrix ι ι ℝ) :
    sisoDataSnapshots u₀ M₀ M =
      ReducedOrder.quasimatrixMul (orthSnapshots u₀ (choleskyUpper M₀)) (choleskyUpper M) :=
  rfl

/-- Columnwise expansion of `sisoDataSnapshots`. -/
@[simp, grind =]
theorem sisoDataSnapshots_apply {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (u₀ : ι → H) (M₀ M : Matrix ι ι ℝ) (j : ι) :
    sisoDataSnapshots u₀ M₀ M j =
      ∑ i : ι, choleskyUpper M i j • orthSnapshots u₀ (choleskyUpper M₀) i := by
  rw [sisoDataSnapshots_def, ReducedOrder.quasimatrixMul_apply]

/-- Factored matrix product representation $\vec{\mathbf{u}} = \vec{u}^0 (U^0)^{-1} U$ of
`sisoDataSnapshots`. -/
theorem sisoDataSnapshots_eq_mul_inv_mul {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (u₀ : ι → H) (M₀ M : Matrix ι ι ℝ) :
    sisoDataSnapshots u₀ M₀ M =
      ReducedOrder.quasimatrixMul u₀ ((choleskyUpper M₀)⁻¹ * choleskyUpper M) := by
  rw [sisoDataSnapshots_def, orthSnapshots_def, ReducedOrder.quasimatrixMul_mul]

/-- **Exact mass-matrix reproduction**: when `u₀ᵀ u₀ = M₀` is positive definite and `M` is
positive semidefinite, `sisoDataSnapshots u₀ M₀ M` has Gram matrix equal to `M`. -/
theorem quasimatrixInner_sisoDataSnapshots {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {u₀ : ι → H} {M₀ M : Matrix ι ι ℝ}
    (hgram₀ : ReducedOrder.quasimatrixInner u₀ u₀ = M₀)
    (hM₀ : M₀.PosDef) (hM : M.PosSemidef) :
    ReducedOrder.quasimatrixInner (sisoDataSnapshots u₀ M₀ M) (sisoDataSnapshots u₀ M₀ M) = M := by
  have horth : Orthonormal ℝ (orthSnapshots u₀ (choleskyUpper M₀)) := by
    rw [← hgram₀]
    exact orthonormal_orthSnapshots_choleskyUpper (hgram₀.symm ▸ hM₀)
  rw [sisoDataSnapshots_def, ReducedOrder.quasimatrixInner_quasimatrixMul_left,
    ReducedOrder.quasimatrixInner_quasimatrixMul_right,
    ReducedOrder.orthonormal_quasimatrixInner_self horth,
    Matrix.one_mul, transpose_choleskyUpper_mul_self hM]

/-- **Causal prefix-span preservation** for data-generated internal snapshots when both `M₀` and
`M` are positive definite. -/
theorem causalSpan_sisoDataSnapshots {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    [Fintype ι] [LinearOrder ι] [DecidableEq ι] {u₀ : ι → H} {M₀ M : Matrix ι ι ℝ}
    (hM₀ : M₀.PosDef) (hM : M.PosDef) (k : ι) :
    Submodule.span ℝ (sisoDataSnapshots u₀ M₀ M '' Set.Iic k) =
      Submodule.span ℝ (u₀ '' Set.Iic k) := by
  rw [sisoDataSnapshots_def,
    causalSpan_quasimatrixMul (isUpperTriangular_choleskyUpper M)
      (isUnit_choleskyUpper_of_posDef hM) k,
    causalSpan_orthSnapshots (isUpperTriangular_choleskyUpper M₀)
      (isUnit_choleskyUpper_of_posDef hM₀) k]

/-- **Zero-potential consistency**: when `M = M₀` is positive definite, `sisoDataSnapshots`
recovers the exact background snapshots `u₀`. -/
@[simp]
theorem sisoDataSnapshots_self {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    [Fintype ι] [LinearOrder ι] [DecidableEq ι] {u₀ : ι → H} {M₀ : Matrix ι ι ℝ}
    (hM₀ : M₀.PosDef) : sisoDataSnapshots u₀ M₀ M₀ = u₀ := by
  rw [sisoDataSnapshots_def]
  exact quasimatrixMul_orthSnapshots (isUnit_choleskyUpper_of_posDef hM₀)

/-- End-to-end SISO mass-matrix matching: for a self-adjoint scattering operator `A` and
positive-definite background mass matrix `M₀`, the data-generated SISO snapshots built from
`sisoMassFromResponse (sisoTransfer A g j) τ n` reproduce the true SISO mass matrix
`sisoMassMatrix A τ n (g j)`. -/
theorem quasimatrixInner_sisoDataSnapshots_of_sisoTransfer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A₀ A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {K : ℕ} (g : Fin K → H) (j : Fin K) (τ : ℝ) (n : ℕ)
    (hM₀ : (sisoMassMatrix A₀ τ n (g j)).PosDef) :
    let u₀ := sisoSnapshots A₀ τ n (g j)
    let M₀ := sisoMassMatrix A₀ τ n (g j)
    let M := sisoMassFromResponse (sisoTransfer A g j) τ n
    ReducedOrder.quasimatrixInner (sisoDataSnapshots u₀ M₀ M) (sisoDataSnapshots u₀ M₀ M) =
      sisoMassMatrix A τ n (g j) := by
  dsimp only
  rw [← sisoMassMatrix_eq_sisoMassFromResponse hA g j τ n]
  exact quasimatrixInner_sisoDataSnapshots rfl hM₀ (posSemidef_sisoMassMatrix A τ n (g j))

end CausalOrthogonalization

/-! ### 4. Even Piecewise-Linear Time Interpolation -/

section TimeInterpolation

/-- Concrete continuous time-even nodal piecewise-linear interpolant of `u : Fin n → H` on the
uniform grid `0, τ, …, (n - 1)τ`, clamped constantly beyond `(n - 1)τ` (and returning `0` when
`n = 0`, or `u 0` when `τ ≤ 0`). -/
def snapshotTimeInterp {H : Type*} [AddCommGroup H] [Module ℝ H] (τ : ℝ) {n : ℕ}
    (u : Fin n → H) (t : ℝ) : H :=
  match n with
  | 0 => 0
  | m + 1 =>
    if τ ≤ 0 then u 0
    else
      let s : ℝ := |t| / τ
      u 0 + ∑ k : Fin m, min (max (s - (k : ℕ)) 0) 1 • (u k.succ - u k.castSucc)

/-- Definitional unfolding of `snapshotTimeInterp` for `n = 0`. -/
@[simp]
theorem snapshotTimeInterp_zero_len {H : Type*} [AddCommGroup H] [Module ℝ H] (τ : ℝ)
    (u : Fin 0 → H) (t : ℝ) : snapshotTimeInterp τ u t = 0 := rfl

/-- Definitional unfolding of `snapshotTimeInterp` for `n = m + 1`. -/
theorem snapshotTimeInterp_succ_def {H : Type*} [AddCommGroup H] [Module ℝ H] (τ : ℝ) {m : ℕ}
    (u : Fin (m + 1) → H) (t : ℝ) :
    snapshotTimeInterp τ u t =
      if τ ≤ 0 then u 0
      else
        let s : ℝ := |t| / τ
        u 0 + ∑ k : Fin m, min (max (s - (k : ℕ)) 0) 1 • (u k.succ - u k.castSucc) := rfl

/-- Time-reversal symmetry `snapshotTimeInterp τ u (-t) = snapshotTimeInterp τ u t`. -/
@[simp]
theorem snapshotTimeInterp_neg {H : Type*} [AddCommGroup H] [Module ℝ H] (τ : ℝ) {n : ℕ}
    (u : Fin n → H) (t : ℝ) : snapshotTimeInterp τ u (-t) = snapshotTimeInterp τ u t := by
  cases n with
  | zero => rfl
  | succ m => simp [snapshotTimeInterp_succ_def, abs_neg]

private lemma sum_ite_lt_succ_sub_castSucc {H : Type*} [AddCommGroup H] [Module ℝ H]
    {m : ℕ} (u : Fin (m + 1) → H) (j : Fin (m + 1)) :
    u 0 + ∑ k : Fin m,
        (if (k : ℕ) < (j : ℕ) then (1 : ℝ) else 0) • (u k.succ - u k.castSucc) = u j := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hsplit : ∀ k : Fin m,
        (if (k : ℕ) < (j.succ : ℕ) then (1 : ℝ) else 0) • (u k.succ - u k.castSucc) =
          (if (k : ℕ) < (j.castSucc : ℕ) then (1 : ℝ) else 0) • (u k.succ - u k.castSucc) +
            (if k = j then u j.succ - u j.castSucc else 0) := by
      intro k
      rcases lt_trichotomy (k : ℕ) (j : ℕ) with hkj | hkj | hkj
      · have hne : k ≠ j := fun h ↦ by subst h; omega
        have hlt1 : (k : ℕ) < (j.succ : ℕ) := by simp [Fin.val_succ]; omega
        have hlt2 : (k : ℕ) < (j.castSucc : ℕ) := hkj
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hlt2 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), one_smul, add_zero]
      · have heq : k = j := Fin.ext hkj
        subst heq
        have hlt1 : (k : ℕ) < (k.succ : ℕ) := by simp [Fin.val_succ]
        have hnlt2 : ¬ (k : ℕ) < (k.castSucc : ℕ) := by simp
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt1 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnlt2),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul, zero_smul, zero_add]
      · have hne : k ≠ j := fun h ↦ by subst h; omega
        have hnlt1 : ¬ (k : ℕ) < (j.succ : ℕ) := by simp [Fin.val_succ]; omega
        have hnlt2 : ¬ (k : ℕ) < (j.castSucc : ℕ) := by simp; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnlt1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnlt2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_smul, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← add_assoc, ih]
    exact add_sub_cancel (u j.castSucc) (u j.succ)

/-- Exact nodal interpolation at every uniform sample time `t = k * τ` when `0 < τ`. -/
@[simp]
theorem snapshotTimeInterp_node {H : Type*} [AddCommGroup H] [Module ℝ H] {τ : ℝ}
    (hτ : 0 < τ) {n : ℕ} (u : Fin n → H) (j : Fin n) :
    snapshotTimeInterp τ u (((j : ℕ) : ℝ) * τ) = u j := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    rw [snapshotTimeInterp_succ_def, ite_eq_right_iff.mpr fun h ↦ absurd hτ (not_lt.mpr h)]
    have hs : |((j : ℕ) : ℝ) * τ| / τ = (j : ℕ) := by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hτ.le), mul_div_cancel_right₀ _ hτ.ne']
    rw [hs]
    have hcoeff : ∀ k : Fin m,
        min (max (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) 0) 1 =
          if (k : ℕ) < (j : ℕ) then (1 : ℝ) else 0 := by
      intro k
      split_ifs with hkj
      · have h1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) - ((k : ℕ) : ℝ) := by
          have : (k : ℕ) + 1 ≤ (j : ℕ) := hkj
          have hcast : ((k : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        rw [max_eq_left (by linarith), min_eq_right h1]
      · have h0 : ((j : ℕ) : ℝ) - ((k : ℕ) : ℝ) ≤ 0 := by
          have : (j : ℕ) ≤ (k : ℕ) := not_lt.mp hkj
          have hcast : ((j : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        rw [max_eq_right h0, min_eq_left zero_le_one]
    simp_rw [hcoeff]
    exact sum_ite_lt_succ_sub_castSucc u j

/-- Clamping identity beyond the final grid node: when `0 < τ` and `(m : ℝ) ≤ |t| / τ`,
`snapshotTimeInterp τ u t = u ⟨m, Nat.lt_succ_self m⟩`. -/
theorem snapshotTimeInterp_eq_last_of_le {H : Type*} [AddCommGroup H] [Module ℝ H] {τ : ℝ}
    (hτ : 0 < τ) {m : ℕ} (u : Fin (m + 1) → H) {t : ℝ} (hs : (m : ℝ) ≤ |t| / τ) :
    snapshotTimeInterp τ u t = u ⟨m, Nat.lt_succ_self m⟩ := by
  rw [snapshotTimeInterp_succ_def, ite_eq_right_iff.mpr fun h ↦ absurd hτ (not_lt.mpr h)]
  have hcoeff : ∀ k : Fin m,
      min (max (|t| / τ - ((k : ℕ) : ℝ)) 0) 1 =
        if (k : ℕ) < (Fin.last m : ℕ) then (1 : ℝ) else 0 := fun k ↦ by
    have hk : (k : ℕ) < (Fin.last m : ℕ) := k.isLt
    have h1 : (1 : ℝ) ≤ |t| / τ - ((k : ℕ) : ℝ) := by
      have hcast : ((k : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      linarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, max_eq_left (by linarith), min_eq_right h1]
  simp_rw [hcoeff]
  exact sum_ite_lt_succ_sub_castSucc u (Fin.last m)

/-- Piecewise linear formula on `[0, m)` when `0 < τ` and `s := |t| / τ < m`: with
`k := ⌊s⌋₊` (`k < m`) and `θ := s - k`, `snapshotTimeInterp τ u t = (1 - θ) • u_k + θ • u_{k+1}`. -/
theorem snapshotTimeInterp_eq_piecewise {H : Type*} [AddCommGroup H] [Module ℝ H] {τ : ℝ}
    (hτ : 0 < τ) {m : ℕ} (u : Fin (m + 1) → H) {t : ℝ} (hs : |t| / τ < (m : ℝ)) :
    let s := |t| / τ
    let k := ⌊s⌋₊
    let hk : k < m := Nat.floor_lt (div_nonneg (abs_nonneg t) hτ.le) |>.mpr hs
    let θ := s - (k : ℝ)
    snapshotTimeInterp τ u t = (1 - θ) • u ⟨k, Nat.lt_succ_of_lt hk⟩ + θ • u ⟨k + 1, by omega⟩ := by
  dsimp only
  set s : ℝ := |t| / τ
  set k : ℕ := ⌊s⌋₊
  have hk_lt : k < m := (Nat.floor_lt (div_nonneg (abs_nonneg t) hτ.le)).mpr hs
  have hs_lo : (k : ℝ) ≤ s := Nat.floor_le (div_nonneg (abs_nonneg t) hτ.le)
  have hs_hi : s < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one s
  rw [snapshotTimeInterp_succ_def, ite_eq_right_iff.mpr fun h ↦ absurd hτ (not_lt.mpr h)]
  let kf : Fin m := ⟨k, hk_lt⟩
  let k1 : Fin (m + 1) := ⟨k, Nat.lt_succ_of_lt hk_lt⟩
  have hsplit : ∀ j : Fin m,
      min (max (s - ((j : ℕ) : ℝ)) 0) 1 • (u j.succ - u j.castSucc) =
        (if (j : ℕ) < (k1 : ℕ) then (1 : ℝ) else 0) • (u j.succ - u j.castSucc) +
          (if j = kf then (s - (k : ℝ)) • (u kf.succ - u kf.castSucc) else 0) := by
    intro j
    rcases lt_trichotomy (j : ℕ) k with hjk | hjk | hjk
    · have hne : j ≠ kf := fun h ↦ by
        have hv : (j : ℕ) = k := congrArg Fin.val h
        omega
      have h1 : (1 : ℝ) ≤ s - ((j : ℕ) : ℝ) := by
        have hcast : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk
        linarith [hs_lo]
      have hjk1 : (j : ℕ) < (k1 : ℕ) := hjk
      rw [max_eq_left (by linarith), min_eq_right h1, one_smul,
        ite_eq_left_iff.mpr (fun h ↦ absurd hjk1 h), one_smul,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero]
    · have heq : j = kf := Fin.ext hjk
      subst heq
      have h0 : 0 ≤ s - ((kf : ℕ) : ℝ) := by dsimp [kf]; linarith [hs_lo]
      have h1 : s - ((kf : ℕ) : ℝ) ≤ 1 := by
        dsimp [kf]; push_cast at hs_hi; linarith
      have hnlt : ¬ (kf : ℕ) < (k1 : ℕ) := by dsimp [kf, k1]; omega
      rw [max_eq_left h0, min_eq_left h1,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnlt), zero_smul, zero_add,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · have hne : j ≠ kf := fun h ↦ by
        have hv : (j : ℕ) = k := congrArg Fin.val h
        omega
      have hnlt : ¬ (j : ℕ) < (k1 : ℕ) := by dsimp [k1]; omega
      have h0 : s - ((j : ℕ) : ℝ) ≤ 0 := by
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk
        linarith
      rw [max_eq_right h0, min_eq_left zero_le_one, zero_smul,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnlt), zero_smul,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero]
  change u 0 + ∑ j : Fin m, min (max (s - ((j : ℕ) : ℝ)) 0) 1 • (u j.succ - u j.castSucc) = _
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← add_assoc, sum_ite_lt_succ_sub_castSucc u k1]
  have hk_eq : u k1 = u kf.castSucc := rfl
  have hk_succ : kf.succ = ⟨k + 1, by omega⟩ := by ext; rfl
  rw [hk_eq, hk_succ]
  module

/-- Continuity of the piecewise-linear time interpolant `snapshotTimeInterp τ u`. -/
@[fun_prop]
theorem continuous_snapshotTimeInterp {H : Type*} [AddCommGroup H] [Module ℝ H]
    [TopologicalSpace H] [ContinuousAdd H] [ContinuousSMul ℝ H]
    (τ : ℝ) {n : ℕ} (u : Fin n → H) : Continuous (snapshotTimeInterp τ u) := by
  cases n with
  | zero =>
    have heq : snapshotTimeInterp τ u = fun _ ↦ (0 : H) :=
      funext fun t ↦ snapshotTimeInterp_zero_len τ u t
    rw [heq]
    exact continuous_const
  | succ m =>
    by_cases hτ : τ ≤ 0
    · have heq : snapshotTimeInterp τ u = fun _ ↦ u 0 := funext fun t ↦ by
        rw [snapshotTimeInterp_succ_def, ite_eq_left_iff.mpr (fun h ↦ absurd hτ h)]
      rw [heq]
      exact continuous_const
    · have heq : snapshotTimeInterp τ u = fun t ↦
          u 0 + ∑ k : Fin m, min (max (|t| / τ - (k : ℕ)) 0) 1 • (u k.succ - u k.castSucc) :=
        funext fun t ↦ by
          rw [snapshotTimeInterp_succ_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hτ)]
      rw [heq]
      refine continuous_const.add ?_
      have hsum_cont : ∀ S : Finset (Fin m),
          Continuous (fun t : ℝ ↦
            ∑ k ∈ S, min (max (|t| / τ - ((k : ℕ) : ℝ)) 0) 1 • (u k.succ - u k.castSucc)) := by
        intro S
        classical
        induction S using Finset.induction with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | @insert k S hk ih =>
          simp only [Finset.sum_insert hk]
          have hsc : Continuous (fun t : ℝ ↦ min (max (|t| / τ - ((k : ℕ) : ℝ)) 0) 1) :=
            (((continuous_abs.div_const τ).sub continuous_const).max continuous_const).min
              continuous_const
          exact (hsc.smul continuous_const).add ih
      exact hsum_cont Finset.univ

/-- Interpolating the zero snapshot family produces the zero trajectory. -/
@[simp]
theorem snapshotTimeInterp_zero {H : Type*} [AddCommGroup H] [Module ℝ H] (τ : ℝ) (n : ℕ)
    (t : ℝ) : snapshotTimeInterp τ (0 : Fin n → H) t = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    by_cases hτ : τ ≤ 0 <;> simp [snapshotTimeInterp_succ_def, hτ]

/-- Additivity of `snapshotTimeInterp` in the snapshot family. -/
theorem snapshotTimeInterp_add {H : Type*} [AddCommGroup H] [Module ℝ H] (τ : ℝ) {n : ℕ}
    (u v : Fin n → H) (t : ℝ) :
    snapshotTimeInterp τ (u + v) t = snapshotTimeInterp τ u t + snapshotTimeInterp τ v t := by
  cases n with
  | zero => simp
  | succ m =>
    by_cases hτ : τ ≤ 0
    · simp [snapshotTimeInterp_succ_def, hτ]
    · simp only [snapshotTimeInterp_succ_def, hτ, ite_false, Pi.add_apply]
      have hterm : ∀ k : Fin m,
          min (max (|t| / τ - ((k : ℕ) : ℝ)) 0) 1 •
              ((u k.succ + v k.succ) - (u k.castSucc + v k.castSucc)) =
            min (max (|t| / τ - ((k : ℕ) : ℝ)) 0) 1 • (u k.succ - u k.castSucc) +
              min (max (|t| / τ - ((k : ℕ) : ℝ)) 0) 1 • (v k.succ - v k.castSucc) := by
        intro k; module
      simp_rw [hterm, Finset.sum_add_distrib]
      abel

/-- Scalar homogeneity of `snapshotTimeInterp` in the snapshot family. -/
theorem snapshotTimeInterp_smul {H : Type*} [AddCommGroup H] [Module ℝ H] (τ : ℝ) {n : ℕ}
    (c : ℝ) (u : Fin n → H) (t : ℝ) :
    snapshotTimeInterp τ (c • u) t = c • snapshotTimeInterp τ u t := by
  cases n with
  | zero => simp
  | succ m =>
    by_cases hτ : τ ≤ 0
    · simp [snapshotTimeInterp_succ_def, hτ]
    · simp only [snapshotTimeInterp_succ_def, hτ, ite_false, Pi.smul_apply, smul_add]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← smul_sub, smul_comm]

/-- Negation of `snapshotTimeInterp` in the snapshot family. -/
@[simp]
theorem snapshotTimeInterp_neg_fun {H : Type*} [AddCommGroup H] [Module ℝ H] (τ : ℝ) {n : ℕ}
    (u : Fin n → H) (t : ℝ) :
    snapshotTimeInterp τ (-u) t = -snapshotTimeInterp τ u t := by
  rw [← neg_one_smul ℝ u, snapshotTimeInterp_smul, neg_one_smul]

/-- Subtractivity of `snapshotTimeInterp` in the snapshot family. -/
theorem snapshotTimeInterp_sub {H : Type*} [AddCommGroup H] [Module ℝ H] (τ : ℝ) {n : ℕ}
    (u v : Fin n → H) (t : ℝ) :
    snapshotTimeInterp τ (u - v) t = snapshotTimeInterp τ u t - snapshotTimeInterp τ v t := by
  rw [sub_eq_add_neg, snapshotTimeInterp_add, snapshotTimeInterp_neg_fun, sub_eq_add_neg]

/-- Uniform norm bound on `snapshotTimeInterp τ u t` in terms of a uniform bound on the nodal
snapshots `u k`. -/
theorem norm_snapshotTimeInterp_le_of_forall_norm_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (τ : ℝ) {n : ℕ} (u : Fin n → H) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ k : Fin n, ‖u k‖ ≤ C) (t : ℝ) : ‖snapshotTimeInterp τ u t‖ ≤ C := by
  cases n with
  | zero => simpa [snapshotTimeInterp_zero_len] using hC
  | succ m =>
    by_cases hτ : τ ≤ 0
    · simp only [snapshotTimeInterp_succ_def, hτ, ite_true]
      exact hu 0
    · have hτ_pos : 0 < τ := lt_of_not_ge hτ
      by_cases hs : (m : ℝ) ≤ |t| / τ
      · rw [snapshotTimeInterp_eq_last_of_le hτ_pos u hs]
        exact hu _
      · have hlt : |t| / τ < (m : ℝ) := lt_of_not_ge hs
        rw [snapshotTimeInterp_eq_piecewise hτ_pos u hlt]
        set θ := |t| / τ - (⌊|t| / τ⌋₊ : ℝ)
        have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (div_nonneg (abs_nonneg t) hτ_pos.le))
        have hθ1 : θ ≤ 1 := by
          have h := Nat.lt_floor_add_one (|t| / τ)
          dsimp only [θ]; linarith
        calc ‖(1 - θ) • u _ + θ • u _‖
            ≤ ‖(1 - θ) • u _‖ + ‖θ • u _‖ := norm_add_le _ _
          _ = (1 - θ) * ‖u _‖ + θ * ‖u _‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1),
                Real.norm_of_nonneg hθ0]
          _ ≤ (1 - θ) * C + θ * C := add_le_add
              (mul_le_mul_of_nonneg_left (hu _) (sub_nonneg.mpr hθ1))
              (mul_le_mul_of_nonneg_left (hu _) hθ0)
          _ = C := by ring

end TimeInterpolation

end Papers.arxiv_2407_00822
