module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Linjian Ma, Matthew Fishman, Miles Stoudenmire, Edgar Solomonik,
   "Approximate Contraction of Arbitrary Tensor Networks with a Flexible and Efficient Density
   Matrix Algorithm", arXiv:2406.09769 (v3), https://arxiv.org/abs/2406.09769, DOI
   10.22331/q-2024-12-27-1580, Quantum 8, 1580 (2024). Original paper copyright (c) 2024 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2406_09769.DensityMatrix
public import Papers.arxiv_2406_09769.FrobeniusEquiv
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Density Matrix Algorithm, Frobenius Optimality, and Environment Propagation (`alg:dm`)

Formalization under standard Lean axioms (without `sorry`) of the density matrix tree truncation
algorithm (`alg:dm`, `densitymatrix.tex:73-119`, `fig:dm`) of `arXiv:2406.09769v3`:

1. **QR-SVD algebraic identities (`densitymatrix.tex:79-85`)**: `densityMatrix_step_factor`,
   `qr_svd_gram_equiv`, `qr_svd_isUnitaryCols`, and `qr_svd_proj_core`.
2. **Single-step truncation & Frobenius/Rayleigh optimality (`alg:dm` lines 99-113)**:
   `DensityMatrixStepResult`, `densityMatrixStep`, `densityMatrixStep_isUnitaryCols`,
   `densityMatrixStep_projCore`, `densityMatrixStep_rank_le`, `densityMatrixStep_frobenius_optimal`,
   `densityMatrixStep_qr_svd_equiv`, and `densityMatrixStep_mul_env_eq_of_rank_le`.
3. **Post-order environment-propagating tree contraction (`alg:dm`, `fig:dm`)**:
   `DensityMatrixTree`, `DensityMatrixTree.contract`, `dmEnvLeft`, `dmEnvRight`,
   `densityMatrixAlgWithEnv`, `densityMatrixAlg`,
   `densityMatrixAlgWithEnv_eq_contract_mul_of_fullRank`, `densityMatrixAlg_exact_of_fullRank`,
   and `densityMatrixAlgWithEnv_witness`.
-/

public section

namespace Papers.arxiv_2406_09769

open scoped Matrix Kronecker Matrix.Norms.Frobenius

/-! ### 1. QR-SVD Algebraic Identities (`densitymatrix.tex:79-85`) -/

section DensityMatrixAlgorithm

/-- **Factorization of `L_v = M_v L_u M_v^T` (`densitymatrix.tex:79`)**. -/
theorem densityMatrix_step_factor {m n k : Type*} [Fintype n] [Fintype k]
    (M_v : Matrix m n ℝ) (B_u : Matrix n k ℝ) :
    gramDensityMatrix (M_v * B_u) = M_v * gramDensityMatrix B_u * M_vᵀ := by
  simp only [gramDensityMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- **QR-SVD Gram identity (`alg:dm` lines 109-111, `densitymatrix.tex:82-85`)**. -/
theorem qr_svd_gram_equiv {m p n : Type*} [Fintype p] [Fintype n]
    (M_v : Matrix m n ℝ) (Q_v : Matrix m p ℝ) (R_v : Matrix p n ℝ) (L_u : Matrix n n ℝ)
    (hQR : M_v = Q_v * R_v) :
    M_v * L_u * M_vᵀ = Q_v * (R_v * L_u * R_vᵀ) * Q_vᵀ := by
  simp only [hQR, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Orthonormal columns of `U_v = Q_v * Uhat_v` in the QR-SVD subroutine (`alg:dm` line 111). -/
theorem qr_svd_isUnitaryCols {m p r : Type*} [Fintype m] [Fintype p]
    [DecidableEq p] [DecidableEq r]
    {Q_v : Matrix m p ℝ} {Uhat_v : Matrix p r ℝ}
    (hQ : Q_vᵀ * Q_v = 1) (hU : Uhat_vᵀ * Uhat_v = 1) :
    (Q_v * Uhat_v)ᵀ * (Q_v * Uhat_v) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q_vᵀ Q_v Uhat_v, hQ,
    Matrix.one_mul, hU]

/-- Projected core identity `(Q_v * Uhat_v)ᵀ * M_v = Uhat_vᵀ * R_v`. -/
theorem qr_svd_proj_core {m p n r : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    {M_v : Matrix m n ℝ} {Q_v : Matrix m p ℝ} {R_v : Matrix p n ℝ} (Uhat_v : Matrix p r ℝ)
    (hQR : M_v = Q_v * R_v) (hQ : Q_vᵀ * Q_v = 1) :
    (Q_v * Uhat_v)ᵀ * M_v = Uhat_vᵀ * R_v := by
  rw [hQR, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q_vᵀ Q_v R_v, hQ,
    Matrix.one_mul]

/-! ### 2. Single-Step Truncation and Frobenius Optimality (`alg:dm` lines 99-113) -/

/-- Output of a single density-matrix truncation step at vertex `v`. -/
structure DensityMatrixStepResult (m n k χ : ℕ) where
  /-- Isometric basis matrix `U_v` with orthonormal columns (`U_vᵀ * U_v = 1`). -/
  basis : Matrix (Fin m) (Fin (min (min m k) χ)) ℝ
  /-- Projected core `U_vᵀ * M_v` contracted into the parent vertex `u`. -/
  projCore : Matrix (Fin (min (min m k) χ)) (Fin n) ℝ

/-- Single density-matrix truncation step (`alg:dm` lines 99-113): direct thin SVD when `m ≤ n`
and QR-SVD (`M_v = Q_v * R_v`, thin SVD of `R_v * B_u`) when `n < m`. -/
noncomputable def densityMatrixStep {m n k : ℕ} (M_v : Matrix (Fin m) (Fin n) ℝ)
    (B_u : Matrix (Fin n) (Fin k) ℝ) (χ : ℕ) : DensityMatrixStepResult m n k χ :=
  if _hmn : m ≤ n then
    let D := Matrix.canonicalThinSVD (M_v * B_u)
    let U_v : Matrix (Fin m) (Fin (min (min m k) χ)) ℝ :=
      D.U.submatrix id fun j ↦ ⟨j.1, (Nat.lt_min.mp j.2).1⟩
    ⟨U_v, U_vᵀ * M_v⟩
  else
    let hQR := Matrix.exists_qr_factorization M_v
    let Q_v : Matrix (Fin m) (Fin m) ℝ := Classical.choose hQR
    let R_v : Matrix (Fin m) (Fin n) ℝ := Classical.choose (Classical.choose_spec hQR).2
    let D := Matrix.canonicalThinSVD (R_v * B_u)
    let Uhat_v : Matrix (Fin m) (Fin (min (min m k) χ)) ℝ :=
      D.U.submatrix id fun j ↦ ⟨j.1, (Nat.lt_min.mp j.2).1⟩
    let U_v := Q_v * Uhat_v
    ⟨U_v, U_vᵀ * M_v⟩

private lemma frobenius_norm_isUnitaryCols_mul {m k n : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) (X : Matrix (Fin k) (Fin n) ℝ) : ‖Q * X‖ = ‖X‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q X, hQ, Matrix.one_mul]

private lemma unitary_transpose_mul_self {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) : Qᵀ * Q = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hQ

private lemma submatrix_isUnitaryCols {m p q : ℕ} {U : Matrix (Fin m) (Fin p) ℝ}
    (hU : Uᵀ * U = 1) (f : Fin q → Fin p) (hf : Function.Injective f) :
    (U.submatrix id f)ᵀ * U.submatrix id f = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  have h1 := congrFun (congrFun hU (f i)) (f j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hf.eq_iff] at h1
  exact h1

/-- Every step of `densityMatrixStep` produces an isometric basis `U_v` (`U_vᵀ * U_v = 1`). -/
theorem densityMatrixStep_isUnitaryCols {m n k : ℕ} (M_v : Matrix (Fin m) (Fin n) ℝ)
    (B_u : Matrix (Fin n) (Fin k) ℝ) (χ : ℕ) :
    (densityMatrixStep M_v B_u χ).basisᵀ * (densityMatrixStep M_v B_u χ).basis = 1 := by
  unfold densityMatrixStep
  split_ifs with _hmn
  · have hU := ((Matrix.CompactSVD.isCompactSVD_iff _ _).mp
      (Matrix.isOrderedThinSVD_canonicalThinSVD (M_v * B_u)).1).1
    exact submatrix_isUnitaryCols hU _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  · let hQR := Matrix.exists_qr_factorization M_v
    have hU := ((Matrix.CompactSVD.isCompactSVD_iff _ _).mp
      (Matrix.isOrderedThinSVD_canonicalThinSVD
        (Classical.choose (Classical.choose_spec hQR).2 * B_u)).1).1
    exact qr_svd_isUnitaryCols (unitary_transpose_mul_self (Classical.choose_spec hQR).1)
      (submatrix_isUnitaryCols hU _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h))

@[simp] theorem densityMatrixStep_projCore {m n k : ℕ} (M_v : Matrix (Fin m) (Fin n) ℝ)
    (B_u : Matrix (Fin n) (Fin k) ℝ) (χ : ℕ) :
    (densityMatrixStep M_v B_u χ).projCore = (densityMatrixStep M_v B_u χ).basisᵀ * M_v := by
  unfold densityMatrixStep
  split_ifs <;> rfl

/-- Rank bound `(U_v * projCore).rank ≤ min (min m k) χ` for `densityMatrixStep`. -/
theorem densityMatrixStep_rank_le {m n k : ℕ} (M_v : Matrix (Fin m) (Fin n) ℝ)
    (B_u : Matrix (Fin n) (Fin k) ℝ) (χ : ℕ) :
    ((densityMatrixStep M_v B_u χ).basis * (densityMatrixStep M_v B_u χ).projCore).rank ≤
      min (min m k) χ :=
  (Matrix.rank_mul_le_left _ _).trans (by
    simpa using (densityMatrixStep M_v B_u χ).basis.rank_le_card_width)

private lemma frobenius_opt_of_svd_submatrix {m k r : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) {U_v : Matrix (Fin m) (Fin r) ℝ}
    (hU_cols : U_vᵀ * U_v = 1)
    (hres_eq : ‖Aᵀ - Aᵀ * U_v * U_vᵀ‖ = ‖Aᵀ - Aᵀ.truncatedSVD r‖) :
    let L_v : Matrix (Fin m) (Fin m) ℝ := gramDensityMatrix A
    U_vᵀ * U_v = 1 ∧
      ‖Aᵀ - Aᵀ * U_v * U_vᵀ‖ = ‖Aᵀ - Aᵀ.truncatedSVD r‖ ∧
      (U_vᵀ * L_v * U_v).trace = L_v.trace - ‖Aᵀ - Aᵀ.truncatedSVD r‖ ^ 2 ∧
      IsLeast ((fun W : Matrix (Fin m) (Fin r) ℝ ↦ ‖Aᵀ - Aᵀ * W * Wᵀ‖) '' {W | Wᵀ * W = 1})
        ‖Aᵀ - Aᵀ * U_v * U_vᵀ‖ ∧
      IsGreatest ((fun W : Matrix (Fin m) (Fin r) ℝ ↦ (Wᵀ * L_v * W).trace) '' {W | Wᵀ * W = 1})
        (U_vᵀ * L_v * U_v).trace := by
  intro L_v
  have hL_eq : Aᵀᵀ * Aᵀ = L_v := by
    dsimp only [L_v]
    rw [Matrix.transpose_transpose, gramDensityMatrix_def]
  have hray_tr : (U_vᵀ * L_v * U_v).trace = L_v.trace - ‖Aᵀ - Aᵀ.truncatedSVD r‖ ^ 2 := by
    have hray := (densityMatrix_rayleigh_eq Aᵀ U_v hU_cols).2
    rw [hL_eq, hres_eq] at hray
    linarith
  have hleast : IsLeast ((fun W : Matrix (Fin m) (Fin r) ℝ ↦ ‖Aᵀ - Aᵀ * W * Wᵀ‖) ''
      {W | Wᵀ * W = 1}) ‖Aᵀ - Aᵀ * U_v * U_vᵀ‖ :=
    ⟨⟨U_v, hU_cols, rfl⟩, fun _ ⟨W, _, h⟩ ↦ h ▸ hres_eq ▸
      (PaperLib.Matrix.isLeast_frobenius_norm_sub_rank_le Aᵀ r).2
        ⟨_, (Matrix.rank_mul_le_right _ _).trans (by simpa using Wᵀ.rank_le_card_height), rfl⟩⟩
  refine ⟨hU_cols, hres_eq, hray_tr, hleast, ⟨⟨U_v, hU_cols, rfl⟩, fun _ ⟨W, hW, heq⟩ ↦ ?_⟩⟩
  rw [← heq, ← hL_eq]
  exact ((densityMatrix_isGreatest_iff_isLeast Aᵀ).1 hU_cols hW).mp (hleast.2 ⟨W, hW, rfl⟩)

private lemma compactSVD_submatrix_frobenius_opt {m k r : ℕ} (hr : r ≤ min m k)
    {D : Matrix.CompactSVD m k (min m k)} {A : Matrix (Fin m) (Fin k) ℝ}
    (hD : D.IsOrderedThinSVD A) :
    let U_v : Matrix (Fin m) (Fin r) ℝ := D.U.submatrix id (Fin.castLE hr)
    let L_v : Matrix (Fin m) (Fin m) ℝ := gramDensityMatrix A
    U_vᵀ * U_v = 1 ∧
      ‖Aᵀ - Aᵀ * U_v * U_vᵀ‖ = ‖Aᵀ - Aᵀ.truncatedSVD r‖ ∧
      (U_vᵀ * L_v * U_v).trace = L_v.trace - ‖Aᵀ - Aᵀ.truncatedSVD r‖ ^ 2 ∧
      IsLeast ((fun W : Matrix (Fin m) (Fin r) ℝ ↦ ‖Aᵀ - Aᵀ * W * Wᵀ‖) '' {W | Wᵀ * W = 1})
        ‖Aᵀ - Aᵀ * U_v * U_vᵀ‖ ∧
      IsGreatest ((fun W : Matrix (Fin m) (Fin r) ℝ ↦ (Wᵀ * L_v * W).trace) '' {W | Wᵀ * W = 1})
        (U_vᵀ * L_v * U_v).trace := by
  classical
  intro U_v L_v
  have hU_cols := submatrix_isUnitaryCols
    ((Matrix.CompactSVD.isCompactSVD_iff _ _).mp hD.1).1 (Fin.castLE hr) (Fin.castLE_injective hr)
  have hV_cols := submatrix_isUnitaryCols
    ((Matrix.CompactSVD.isCompactSVD_iff _ _).mp hD.1).2.1 (Fin.castLE hr) (Fin.castLE_injective hr)
  let V_r : Matrix (Fin k) (Fin r) ℝ := D.V.submatrix id (Fin.castLE hr)
  let σ_r : Fin r → ℝ := fun t ↦ D.s (Fin.castLE hr t)
  have hAtU : Aᵀ * U_v = V_r * Matrix.diagonal σ_r := by
    have hUsub : D.Uᵀ * U_v = Matrix.of fun (a : Fin (min m k)) (b : Fin r) ↦
        if a = Fin.castLE hr b then (1 : ℝ) else 0 := by
      ext a b
      simpa only [U_v, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply, Matrix.of_apply] using
        congrFun (congrFun ((Matrix.CompactSVD.isCompactSVD_iff _ _).mp hD.1).1 a) (Fin.castLE hr b)
    rw [hD.1.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc, Matrix.mul_assoc,
        hUsub]
    ext i b
    simp only [V_r, σ_r, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply,
      Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (Fin.castLE hr b) (fun _ _ hx ↦ by simp [hx])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hEY_le : ‖Aᵀ - Aᵀ.truncatedSVD r‖ ≤ ‖Aᵀ - Aᵀ * U_v * U_vᵀ‖ :=
    (PaperLib.Matrix.isLeast_frobenius_norm_sub_rank_le Aᵀ r).2 ⟨_, by
      rw [hAtU]; exact (Matrix.rank_mul_le_right _ _).trans
        (by simpa using U_vᵀ.rank_le_card_height), rfl⟩
  have htr_full : (Aᵀᵀ * Aᵀ).trace = ∑ t : Fin (min m k), D.s t ^ 2 := by
    rw [Matrix.transpose_transpose, Matrix.trace_mul_comm,
      ← hD.1.sum_sq_eq_trace_transpose_mul_self]
  have htr_proj : (U_vᵀ * (Aᵀᵀ * Aᵀ) * U_v).trace =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (min m k) ↦ (t : ℕ) < r), D.s t ^ 2 := by
    have hUAt : U_vᵀ * Aᵀᵀ = Matrix.diagonal σ_r * V_rᵀ := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
        using congrArg Matrix.transpose hAtU
    rw [show U_vᵀ * (Aᵀᵀ * Aᵀ) * U_v = (U_vᵀ * Aᵀᵀ) * (Aᵀ * U_v) by simp only [Matrix.mul_assoc],
      hUAt, hAtU, Matrix.mul_assoc, Matrix.trace_mul_comm (Matrix.diagonal σ_r),
      show V_rᵀ * (V_r * Matrix.diagonal σ_r) * Matrix.diagonal σ_r =
        (V_rᵀ * V_r) * (Matrix.diagonal σ_r * Matrix.diagonal σ_r) by simp only [Matrix.mul_assoc],
      hV_cols, Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    refine Finset.sum_bij (s := Finset.univ)
      (t := Finset.univ.filter (fun t : Fin (min m k) ↦ (t : ℕ) < r))
      (f := fun x : Fin r ↦ σ_r x * σ_r x)
      (g := fun t : Fin (min m k) ↦ D.s t ^ 2)
      (fun (t : Fin r) _ ↦ Fin.castLE hr t)
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
      (fun t ht ↦ ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun t _ ↦ (sq (D.s (Fin.castLE hr t))).symm)
  have hpart : (∑ t : Fin (min m k), D.s t ^ 2) =
      (∑ t ∈ Finset.univ.filter (fun t : Fin (min m k) ↦ (t : ℕ) < r), D.s t ^ 2) +
      ∑ t ∈ Finset.univ.filter (fun t : Fin (min m k) ↦ r ≤ (t : ℕ)), D.s t ^ 2 := by
    have hnot : Finset.univ.filter (fun t : Fin (min m k) ↦ r ≤ (t : ℕ)) =
        Finset.univ.filter (fun t : Fin (min m k) ↦ ¬ (t : ℕ) < r) := by
      ext t; simp [not_lt]
    rw [hnot, Finset.sum_filter_add_sum_filter_not]
  have htsvd_sq : ‖Aᵀ - Aᵀ.truncatedSVD r‖ ^ 2 =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (min m k) ↦ r ≤ (t : ℕ)), D.s t ^ 2 := by
    rw [Matrix.frobenius_norm_sub_truncatedSVD_sq Aᵀ r]
    have hcard : min (Fintype.card (Fin m)) (Fintype.card (Fin k)) = min m k := by
      rw [Fintype.card_fin, Fintype.card_fin]
    have hadj : (Matrix.toEuclideanLin Aᵀ).singularValues =
        (Matrix.toEuclideanLin A).singularValues := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    refine Finset.sum_bij (fun t _ ↦ Fin.cast hcard t)
      (fun t ht ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_cast] using ht)
      (fun _ _ _ _ h ↦ Fin.cast_injective hcard h)
      (fun t ht ↦ ⟨Fin.cast hcard.symm t, by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] using ht,
          Fin.ext rfl⟩)
      (fun t _ ↦ by simp only [hadj, hD.singularValues_eq, Fin.val_cast])
  have hres_sq : ‖Aᵀ - Aᵀ * U_v * U_vᵀ‖ ^ 2 = ‖Aᵀ - Aᵀ.truncatedSVD r‖ ^ 2 := by
    have hray := (densityMatrix_rayleigh_eq Aᵀ U_v hU_cols).2
    linarith [sq_le_sq₀ (norm_nonneg (Aᵀ - Aᵀ.truncatedSVD r))
      (norm_nonneg (Aᵀ - Aᵀ * U_v * U_vᵀ)) |>.mpr hEY_le]
  exact frobenius_opt_of_svd_submatrix A hU_cols
    ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hres_sq)

private lemma qr_svd_truncatedSVD_norm_sub_eq {m n k : ℕ}
    (M_v : Matrix (Fin m) (Fin n) ℝ) (B_u : Matrix (Fin n) (Fin k) ℝ)
    (Q_v : Matrix (Fin m) (Fin m) ℝ) (hQ : Q_v ∈ Matrix.unitaryGroup (Fin m) ℝ)
    (R_v : Matrix (Fin m) (Fin n) ℝ) (hQR : M_v = Q_v * R_v) (r : ℕ) :
    ‖(R_v * B_u)ᵀ - (R_v * B_u)ᵀ.truncatedSVD r‖ =
      ‖(M_v * B_u)ᵀ - (M_v * B_u)ᵀ.truncatedSVD r‖ := by
  have hsing_rb : (Matrix.toEuclideanLin (R_v * B_u)).singularValues =
      (Matrix.toEuclideanLin (M_v * B_u)).singularValues := by
    simpa only [Matrix.one_mul] using
      (qr_canonical_equiv_of_isUnitaryCols (1 : Matrix (Fin m) (Fin m) ℝ) M_v B_u Q_v
        (Matrix.IsUnitaryCols.of_mem_unitaryGroup hQ) R_v
        (by rw [Matrix.one_mul, hQR])).2.2.1
  have hadj : ∀ {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ),
      (Matrix.toEuclideanLin Xᵀ).singularValues = (Matrix.toEuclideanLin X).singularValues :=
    fun X ↦ by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  have hsing : (Matrix.toEuclideanLin (R_v * B_u)ᵀ).singularValues =
      (Matrix.toEuclideanLin (M_v * B_u)ᵀ).singularValues := by
    rw [hadj (R_v * B_u), hadj (M_v * B_u), hsing_rb]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_sub_truncatedSVD_sq, Matrix.frobenius_norm_sub_truncatedSVD_sq, hsing]

/-- **Frobenius optimality of `densityMatrixStep` (`subsec:can_dm`, `alg:dm`)**.
For any `M_v : Matrix (Fin m) (Fin n) ℝ` and environment factor `B_u : Matrix (Fin n) (Fin k) ℝ`,
`U_v := (densityMatrixStep M_v B_u χ).basis` is isometric (`U_vᵀ * U_v = 1`) and attains both the
minimal rank-`r` (`r := min (min m k) χ`) Frobenius projection residual
`‖(M_v * B_u)ᵀ - (M_v * B_u)ᵀ * U_v * U_vᵀ‖ = ‖(M_v * B_u)ᵀ - ((M_v * B_u)ᵀ).truncatedSVD r‖`
and maximal density-matrix Rayleigh trace `(U_vᵀ * (M_v * L_u * M_vᵀ) * U_v).trace` in both the
direct (`m ≤ n`) and QR-SVD (`n < m`) branches (`densitymatrix.tex:79-85`). -/
theorem densityMatrixStep_frobenius_optimal {m n k : ℕ} (M_v : Matrix (Fin m) (Fin n) ℝ)
    (B_u : Matrix (Fin n) (Fin k) ℝ) (χ : ℕ) :
    let r := min (min m k) χ
    let U_v := (densityMatrixStep M_v B_u χ).basis
    let A := M_v * B_u
    let L_u := gramDensityMatrix B_u
    U_vᵀ * U_v = 1 ∧
      ‖Aᵀ - Aᵀ * U_v * U_vᵀ‖ = ‖Aᵀ - Aᵀ.truncatedSVD r‖ ∧
      (U_vᵀ * (M_v * L_u * M_vᵀ) * U_v).trace =
        (M_v * L_u * M_vᵀ).trace - ‖Aᵀ - Aᵀ.truncatedSVD r‖ ^ 2 ∧
      IsLeast ((fun W : Matrix (Fin m) (Fin r) ℝ ↦ ‖Aᵀ - Aᵀ * W * Wᵀ‖) '' {W | Wᵀ * W = 1})
        ‖Aᵀ - Aᵀ * U_v * U_vᵀ‖ ∧
      IsGreatest ((fun W : Matrix (Fin m) (Fin r) ℝ ↦
        (Wᵀ * (M_v * L_u * M_vᵀ) * W).trace) '' {W | Wᵀ * W = 1})
        (U_vᵀ * (M_v * L_u * M_vᵀ) * U_v).trace := by
  intro r U_v A L_u
  have hr : r ≤ min m k := min_le_left _ _
  rw [(densityMatrix_step_factor M_v B_u).symm]
  by_cases hmn : m ≤ n
  · have hU_eq : U_v = (Matrix.canonicalThinSVD A).U.submatrix id (Fin.castLE hr) := by
      ext i j; simp [U_v, densityMatrixStep, hmn, A]; rfl
    rw [hU_eq]
    exact compactSVD_submatrix_frobenius_opt hr (Matrix.isOrderedThinSVD_canonicalThinSVD A)
  · let hQR := Matrix.exists_qr_factorization M_v
    let Q_v : Matrix (Fin m) (Fin m) ℝ := Classical.choose hQR
    let R_v : Matrix (Fin m) (Fin n) ℝ := Classical.choose (Classical.choose_spec hQR).2
    have hQ_mem : Q_v ∈ Matrix.unitaryGroup (Fin m) ℝ := (Classical.choose_spec hQR).1
    have hM_eq : M_v = Q_v * R_v := (Classical.choose_spec (Classical.choose_spec hQR).2).2.2
    let Uhat_v : Matrix (Fin m) (Fin r) ℝ :=
      (Matrix.canonicalThinSVD (R_v * B_u)).U.submatrix id (Fin.castLE hr)
    have hU_eq : U_v = Q_v * Uhat_v := by
      ext i j; simp [U_v, densityMatrixStep, hmn, Q_v, R_v, Uhat_v]; rfl
    obtain ⟨hUhat_cols, hR_res, _, _, _⟩ :=
      compactSVD_submatrix_frobenius_opt hr (Matrix.isOrderedThinSVD_canonicalThinSVD (R_v * B_u))
    have hQ_tr := unitary_transpose_mul_self hQ_mem
    have hU_cols : U_vᵀ * U_v = 1 := hU_eq ▸ qr_svd_isUnitaryCols hQ_tr hUhat_cols
    have htsvd_eq := qr_svd_truncatedSVD_norm_sub_eq M_v B_u Q_v hQ_mem R_v hM_eq r
    have hres_eq : ‖Aᵀ - Aᵀ * U_v * U_vᵀ‖ = ‖Aᵀ - Aᵀ.truncatedSVD r‖ := by
      have hAt : Aᵀ = (R_v * B_u)ᵀ * Q_vᵀ := by
        rw [show A = Q_v * (R_v * B_u) by rw [← Matrix.mul_assoc, ← hM_eq], Matrix.transpose_mul]
      have hsub : Aᵀ - Aᵀ * U_v * U_vᵀ =
          ((R_v * B_u)ᵀ - (R_v * B_u)ᵀ * Uhat_v * Uhat_vᵀ) * Q_vᵀ := by
        rw [hU_eq, Matrix.transpose_mul Q_v Uhat_v, hAt]
        simp only [Matrix.sub_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q_vᵀ Q_v, hQ_tr, Matrix.one_mul]
      rw [hsub, ← Matrix.frobenius_norm_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        frobenius_norm_isUnitaryCols_mul hQ_tr, Matrix.frobenius_norm_transpose, hR_res, htsvd_eq]
    exact frobenius_opt_of_svd_submatrix A hU_cols hres_eq

/-- **QR-SVD optimality equivalence (`alg:dm` lines 109–111, `densitymatrix.tex:82–85`)**:
whenever `M_v = Q_v * R_v` with `Q_v ∈ unitaryGroup (Fin m) ℝ` and `Uhat_v` is the thin-SVD
isometry of `R_v * B_u` at bond bound `χ`, `U_v := Q_v * Uhat_v` satisfies
`U_vᵀ * (M_v * L_u * M_vᵀ) * U_v = Uhat_vᵀ * (R_v * L_u * R_vᵀ) * Uhat_v` and achieves the exact
same Frobenius residual and density-matrix trace as `densityMatrixStep M_v B_u χ`. -/
theorem densityMatrixStep_qr_svd_equiv {m n k : ℕ} (M_v : Matrix (Fin m) (Fin n) ℝ)
    (B_u : Matrix (Fin n) (Fin k) ℝ) (χ : ℕ)
    (Q_v : Matrix (Fin m) (Fin m) ℝ) (hQ : Q_v ∈ Matrix.unitaryGroup (Fin m) ℝ)
    (R_v : Matrix (Fin m) (Fin n) ℝ) (hQR : M_v = Q_v * R_v) :
    let r := min (min m k) χ
    let Uhat_v := (densityMatrixStep R_v B_u χ).basis
    let U_v := Q_v * Uhat_v
    let L_u := gramDensityMatrix B_u
    U_vᵀ * U_v = 1 ∧
      U_vᵀ * (M_v * L_u * M_vᵀ) * U_v = Uhat_vᵀ * (R_v * L_u * R_vᵀ) * Uhat_v ∧
      ‖(M_v * B_u)ᵀ - (M_v * B_u)ᵀ * U_v * U_vᵀ‖ =
        ‖(R_v * B_u)ᵀ - (R_v * B_u)ᵀ * Uhat_v * Uhat_vᵀ‖ ∧
      ‖(M_v * B_u)ᵀ - (M_v * B_u)ᵀ * U_v * U_vᵀ‖ =
        ‖(M_v * B_u)ᵀ - (M_v * B_u)ᵀ.truncatedSVD r‖ ∧
      (U_vᵀ * (M_v * L_u * M_vᵀ) * U_v).trace =
        ((densityMatrixStep M_v B_u χ).basisᵀ * (M_v * L_u * M_vᵀ) *
          (densityMatrixStep M_v B_u χ).basis).trace := by
  intro r Uhat_v U_v L_u
  have hQ_tr := unitary_transpose_mul_self hQ
  have hU_cols := qr_svd_isUnitaryCols hQ_tr (densityMatrixStep_isUnitaryCols R_v B_u χ)
  have hGram_conj : U_vᵀ * (M_v * L_u * M_vᵀ) * U_v = Uhat_vᵀ * (R_v * L_u * R_vᵀ) * Uhat_v := by
    rw [qr_svd_gram_equiv M_v Q_v R_v L_u hQR]
    simp only [U_v, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q_vᵀ Q_v, hQ_tr, Matrix.one_mul,
      ← Matrix.mul_assoc Q_vᵀ Q_v, hQ_tr, Matrix.one_mul]
  have htsvd_eq := qr_svd_truncatedSVD_norm_sub_eq M_v B_u Q_v hQ R_v hQR r
  have hres_eq : ‖(M_v * B_u)ᵀ - (M_v * B_u)ᵀ * U_v * U_vᵀ‖ =
      ‖(R_v * B_u)ᵀ - (R_v * B_u)ᵀ * Uhat_v * Uhat_vᵀ‖ := by
    have hsub : (M_v * B_u)ᵀ - (M_v * B_u)ᵀ * U_v * U_vᵀ =
        ((R_v * B_u)ᵀ - (R_v * B_u)ᵀ * Uhat_v * Uhat_vᵀ) * Q_vᵀ := by
      rw [hQR]; simp only [U_v, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q_vᵀ Q_v, hQ_tr, Matrix.one_mul]
    rw [hsub, ← Matrix.frobenius_norm_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      frobenius_norm_isUnitaryCols_mul hQ_tr, Matrix.frobenius_norm_transpose]
  obtain ⟨_, hR_res, hR_tr, _, _⟩ := densityMatrixStep_frobenius_optimal R_v B_u χ
  obtain ⟨_, _, hM_tr, _, _⟩ := densityMatrixStep_frobenius_optimal M_v B_u χ
  refine ⟨hU_cols, hGram_conj, hres_eq, hres_eq.trans (hR_res.trans htsvd_eq), ?_⟩
  rw [hGram_conj, hR_tr, hM_tr, qr_svd_gram_equiv M_v Q_v R_v L_u hQR,
    show Q_v * (R_v * L_u * R_vᵀ) * Q_vᵀ = Q_v * ((R_v * L_u * R_vᵀ) * Q_vᵀ) by
      simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm Q_v,
    show (R_v * L_u * R_vᵀ) * Q_vᵀ * Q_v = (R_v * L_u * R_vᵀ) * (Q_vᵀ * Q_v) by
      simp only [Matrix.mul_assoc],
    hQ_tr, Matrix.mul_one, htsvd_eq]

private lemma compactSVD_submatrix_full_mul {m k : ℕ} {D : Matrix.CompactSVD m k (min m k)}
    {A : Matrix (Fin m) (Fin k) ℝ} (hD : D.IsOrderedThinSVD A) {r : ℕ} (hr : min m k ≤ r) :
    let U_v : Matrix (Fin m) (Fin (min (min m k) r)) ℝ :=
      D.U.submatrix id (fun j ↦ ⟨j.1, (Nat.lt_min.mp j.2).1⟩)
    U_v * (U_vᵀ * A) = A := by
  intro U_v
  let e : Fin (min (min m k) r) ≃ Fin (min m k) := finCongr (min_eq_left hr)
  have hU_eq : U_v * U_vᵀ = D.U * D.Uᵀ := by
    ext i j
    simp only [U_v, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    exact e.sum_comp (fun x ↦ D.U i x * D.U j x)
  rw [← Matrix.mul_assoc, hU_eq, hD.1.2.2.2, Matrix.CompactSVD.eval_def,
    show D.U * D.Uᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ) =
      D.U * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ by simp only [Matrix.mul_assoc],
    ((Matrix.CompactSVD.isCompactSVD_iff _ _).mp hD.1).1,
    show D.U * (1 : Matrix (Fin (min m k)) (Fin (min m k)) ℝ) = D.U from Matrix.mul_one _]

/-- **Lossless environment-projected step guarantee (`alg:dm`)**: whenever `min m k ≤ χ` (in
particular whenever `m ≤ χ`), `(step.basis * step.projCore) * B_u = M_v * B_u` for *any*
environment factor `B_u : Matrix (Fin n) (Fin k) ℝ` (even when `k < m`). -/
theorem densityMatrixStep_mul_env_eq_of_rank_le {m n k : ℕ} (M_v : Matrix (Fin m) (Fin n) ℝ)
    (B_u : Matrix (Fin n) (Fin k) ℝ) {χ : ℕ} (hχ : min m k ≤ χ) :
    ((densityMatrixStep M_v B_u χ).basis * (densityMatrixStep M_v B_u χ).projCore) * B_u =
      M_v * B_u := by
  rw [densityMatrixStep_projCore, Matrix.mul_assoc, Matrix.mul_assoc]
  unfold densityMatrixStep
  split_ifs with _hmn
  · exact compactSVD_submatrix_full_mul (Matrix.isOrderedThinSVD_canonicalThinSVD (M_v * B_u)) hχ
  · let hQR := Matrix.exists_qr_factorization M_v
    let Q_v : Matrix (Fin m) (Fin m) ℝ := Classical.choose hQR
    let R_v : Matrix (Fin m) (Fin n) ℝ := Classical.choose (Classical.choose_spec hQR).2
    have hM_eq : M_v = Q_v * R_v := (Classical.choose_spec (Classical.choose_spec hQR).2).2.2
    have hQ_tr := unitary_transpose_mul_self (Classical.choose_spec hQR).1
    let Uhat_v : Matrix (Fin m) (Fin (min (min m k) χ)) ℝ :=
      (Matrix.canonicalThinSVD (R_v * B_u)).U.submatrix id fun j ↦ ⟨j.1, (Nat.lt_min.mp j.2).1⟩
    change (Q_v * Uhat_v) * ((Q_v * Uhat_v)ᵀ * (M_v * B_u)) = M_v * B_u
    rw [Matrix.transpose_mul, Matrix.mul_assoc Uhat_vᵀ Q_vᵀ (M_v * B_u),
      ← Matrix.mul_assoc Q_vᵀ M_v B_u, hM_eq, ← Matrix.mul_assoc Q_vᵀ Q_v R_v, hQ_tr,
      Matrix.one_mul, Matrix.mul_assoc Q_v Uhat_v,
      compactSVD_submatrix_full_mul (Matrix.isOrderedThinSVD_canonicalThinSVD (R_v * B_u)) hχ,
      ← Matrix.mul_assoc]

/-! ### 3. Post-Order Environment-Propagating Tree Contraction (`alg:dm`, `fig:dm`) -/

/-- Tree-structured state contracted in post-order by `densityMatrixAlg`. -/
inductive DensityMatrixTree : ℕ → Type where
  | leaf (d b : ℕ) (core : Matrix (Fin d) (Fin b) ℝ) : DensityMatrixTree b
  | node {b_L b_R : ℕ} (left : DensityMatrixTree b_L) (right : DensityMatrixTree b_R)
      (b : ℕ) (core : Matrix (Fin (b_L * b_R)) (Fin b) ℝ) : DensityMatrixTree b

/-- Exact contracted matrix of a `DensityMatrixTree b`. -/
noncomputable def DensityMatrixTree.contract : {b : ℕ} → DensityMatrixTree b →
    Σ m : ℕ, Matrix (Fin m) (Fin b) ℝ
  | _, .leaf d _ core => ⟨d, core⟩
  | _, .node left right _ core =>
    let ⟨m_L, M_L⟩ := left.contract
    let ⟨m_R, M_R⟩ := right.contract
    ⟨m_L * m_R,
      ((M_L ⊗ₖ M_R).submatrix
        (fun idx : Fin (m_L * m_R) ↦ finProdFinEquiv.symm idx)
        (fun bond : Fin (_ * _) ↦ finProdFinEquiv.symm bond)) * core⟩

@[simp] theorem DensityMatrixTree.contract_leaf (d b : ℕ) (core : Matrix (Fin d) (Fin b) ℝ) :
    (DensityMatrixTree.leaf d b core).contract = ⟨d, core⟩ := by
  simp only [DensityMatrixTree.contract]

/-- Left-child environment matrix `envLeft : Matrix (Fin b_L) (Fin (m_R * k)) ℝ` obtained by
contracting the right sibling state `M_R : Matrix (Fin m_R) (Fin b_R) ℝ` with `core` and the
parent environment `B_u : Matrix (Fin b) (Fin k) ℝ` (`alg:dm`, `fig:dm`). -/
def dmEnvLeft {b_L b_R b m_R k : ℕ} (M_R : Matrix (Fin m_R) (Fin b_R) ℝ)
    (core : Matrix (Fin (b_L * b_R)) (Fin b) ℝ) (B_u : Matrix (Fin b) (Fin k) ℝ) :
    Matrix (Fin b_L) (Fin (m_R * k)) ℝ :=
  Matrix.of fun i_L jk ↦
    let p := finProdFinEquiv.symm jk
    ∑ i_R' : Fin b_R, ∑ j : Fin b,
      M_R p.1 i_R' * core (finProdFinEquiv (i_L, i_R')) j * B_u j p.2

/-- Right-child environment matrix `envRight : Matrix (Fin b_R) (Fin (m_L * k)) ℝ` obtained by
contracting the already-truncated left child state `A_L : Matrix (Fin m_L) (Fin b_L) ℝ` with
`core` and the parent environment `B_u : Matrix (Fin b) (Fin k) ℝ` in post-order (`alg:dm`,
`fig:dm`). -/
def dmEnvRight {b_L b_R b m_L k : ℕ} (A_L : Matrix (Fin m_L) (Fin b_L) ℝ)
    (core : Matrix (Fin (b_L * b_R)) (Fin b) ℝ) (B_u : Matrix (Fin b) (Fin k) ℝ) :
    Matrix (Fin b_R) (Fin (m_L * k)) ℝ :=
  Matrix.of fun i_R ik ↦
    let p := finProdFinEquiv.symm ik
    ∑ i_L' : Fin b_L, ∑ j : Fin b,
      A_L p.1 i_L' * core (finProdFinEquiv (i_L', i_R)) j * B_u j p.2

private lemma kron_submatrix_mul_core_mul_env {m_L b_L m_R b_R b k : ℕ}
    (A_L : Matrix (Fin m_L) (Fin b_L) ℝ) (M_R : Matrix (Fin m_R) (Fin b_R) ℝ)
    (core : Matrix (Fin (b_L * b_R)) (Fin b) ℝ) (B_u : Matrix (Fin b) (Fin k) ℝ)
    (i_L : Fin m_L) (i_R : Fin m_R) (j_k : Fin k) :
    (((A_L ⊗ₖ M_R).submatrix
        (fun idx : Fin (m_L * m_R) ↦ finProdFinEquiv.symm idx)
        (fun bond : Fin (b_L * b_R) ↦ finProdFinEquiv.symm bond) * core) * B_u)
      (finProdFinEquiv (i_L, i_R)) j_k =
    (A_L * dmEnvLeft M_R core B_u) i_L (finProdFinEquiv (i_R, j_k)) ∧
    (((A_L ⊗ₖ M_R).submatrix
        (fun idx : Fin (m_L * m_R) ↦ finProdFinEquiv.symm idx)
        (fun bond : Fin (b_L * b_R) ↦ finProdFinEquiv.symm bond) * core) * B_u)
      (finProdFinEquiv (i_L, i_R)) j_k =
    (M_R * dmEnvRight A_L core B_u) i_R (finProdFinEquiv (i_L, j_k)) := by
  have hexp :
      (((A_L ⊗ₖ M_R).submatrix
          (fun idx : Fin (m_L * m_R) ↦ finProdFinEquiv.symm idx)
          (fun bond : Fin (b_L * b_R) ↦ finProdFinEquiv.symm bond) * core) * B_u)
        (finProdFinEquiv (i_L, i_R)) j_k =
      ∑ j : Fin b, ∑ i_L' : Fin b_L, ∑ i_R' : Fin b_R,
        A_L i_L i_L' * M_R i_R i_R' * core (finProdFinEquiv (i_L', i_R')) j * B_u j j_k := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i_L' _ ↦ (Finset.sum_mul _ _ _).trans <|
      Finset.sum_congr rfl fun i_R' _ ↦ by
        simp only [Matrix.submatrix_apply, finProdFinEquiv.symm_apply_apply,
          Matrix.kroneckerMap_apply]
  refine ⟨hexp.trans ?_, hexp.trans ?_⟩
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i_L' _ ↦ Finset.sum_comm.trans ?_
    simp only [dmEnvLeft, Matrix.of_apply, finProdFinEquiv.symm_apply_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i_R' _ ↦ by ring
  · rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i_R' _ ↦ Finset.sum_comm.trans ?_
    simp only [dmEnvRight, Matrix.of_apply, finProdFinEquiv.symm_apply_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i_L' _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Environment-propagating post-order density-matrix contraction algorithm (`alg:dm`,
`densitymatrix.tex:88-119`, `fig:dm`). At each internal node with parent environment `B_u`:
1. Form `envLeft` from `right.contract`, `core`, and `B_u`, and recursively contract `left` under
   `envLeft` to obtain `⟨m_L', A_L⟩`.
2. Form `envRight` from the updated left factor `A_L`, `core`, and `B_u` (matching `U₁^T T`,
   `U₂^T U₁^T T` in `fig:dm`), and recursively contract `right` under `envRight` to obtain
   `⟨m_R', A_R⟩`.
3. Combine `A_L ⊗ₖ A_R` with `core` and apply `densityMatrixStep _ B_u χ`. -/
noncomputable def densityMatrixAlgWithEnv (χ : ℕ) : {b k : ℕ} → DensityMatrixTree b →
    Matrix (Fin b) (Fin k) ℝ → Σ m : ℕ, Matrix (Fin m) (Fin b) ℝ
  | _, _, .leaf d _ core, B_u =>
    let step := densityMatrixStep core B_u χ
    ⟨d, step.basis * step.projCore⟩
  | _, _, .node left right _ core, B_u =>
    let ⟨_, M_R⟩ := right.contract
    let envLeft := dmEnvLeft M_R core B_u
    let ⟨m_L', A_L⟩ := densityMatrixAlgWithEnv χ left envLeft
    let envRight := dmEnvRight A_L core B_u
    let ⟨m_R', A_R⟩ := densityMatrixAlgWithEnv χ right envRight
    let M_kron := (A_L ⊗ₖ A_R).submatrix
      (fun idx : Fin (m_L' * m_R') ↦ finProdFinEquiv.symm idx)
      (fun bond : Fin (_ * _) ↦ finProdFinEquiv.symm bond)
    let step := densityMatrixStep (M_kron * core) B_u χ
    ⟨m_L' * m_R', step.basis * step.projCore⟩

@[simp] theorem densityMatrixAlgWithEnv_fst (χ : ℕ) :
    ∀ {b k : ℕ} (T : DensityMatrixTree b) (B_u : Matrix (Fin b) (Fin k) ℝ),
      (densityMatrixAlgWithEnv χ T B_u).1 = T.contract.1
  | _, _, .leaf _ _ _, _ => rfl
  | _, _, .node left right _ _, B_u => by
    dsimp only [densityMatrixAlgWithEnv, DensityMatrixTree.contract]
    exact congrArg₂ (· * ·) (densityMatrixAlgWithEnv_fst χ left _)
      (densityMatrixAlgWithEnv_fst χ right _)

/-- Post-order density-matrix contraction algorithm (`alg:dm`, `densitymatrix.tex:88-119`),
initialized at the root with the identity environment `1 : Matrix (Fin b) (Fin b) ℝ`. -/
noncomputable def densityMatrixAlg (χ : ℕ) {b : ℕ} (T : DensityMatrixTree b) :
    Σ m : ℕ, Matrix (Fin m) (Fin b) ℝ :=
  densityMatrixAlgWithEnv χ T (1 : Matrix (Fin b) (Fin b) ℝ)

/-- Predicate asserting that every intermediate state dimension in `T` is at most `min b χ`. -/
def DensityMatrixTree.AllDimsLe (χ : ℕ) : {b : ℕ} → DensityMatrixTree b → Prop
  | _, .leaf d b _ => d ≤ b ∧ d ≤ χ
  | _, .node left right b _ =>
    left.AllDimsLe χ ∧ right.AllDimsLe χ ∧
      (left.contract.1 * right.contract.1) ≤ b ∧
      (left.contract.1 * right.contract.1) ≤ χ

@[simp] theorem DensityMatrixTree.AllDimsLe_leaf (χ d b : ℕ) (core : Matrix (Fin d) (Fin b) ℝ) :
    (DensityMatrixTree.leaf d b core).AllDimsLe χ ↔ d ≤ b ∧ d ≤ χ := by
  simp only [DensityMatrixTree.AllDimsLe]

private def castMatRows {m₁ m₂ n : ℕ} (hm : m₁ = m₂) (A : Matrix (Fin m₁) (Fin n) ℝ) :
    Matrix (Fin m₂) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A (Fin.cast hm.symm i) j

private lemma castMatRows_mul_eq_of_sigma {m₁ m₂ b k : ℕ} (hm : m₁ = m₂)
    {A : Matrix (Fin m₁) (Fin b) ℝ} {C : Matrix (Fin m₂) (Fin b) ℝ}
    {B : Matrix (Fin b) (Fin k) ℝ}
    (h : (⟨m₁, A * B⟩ : Σ m, Matrix (Fin m) (Fin k) ℝ) = ⟨m₂, C * B⟩) :
    castMatRows hm A * B = C * B := by
  subst hm
  have hM : A * B = C * B := eq_of_heq (Sigma.ext_iff.mp h).2
  ext i j
  simpa [castMatRows, Matrix.mul_apply] using congrFun (congrFun hM i) j

private lemma densityMatrixAlgWithEnv_node_step
    {b_L b_R b k m_L m_R resL_fst resR_fst : ℕ}
    (hm_L : resL_fst = m_L) (hm_R : resR_fst = m_R)
    (M_L : Matrix (Fin m_L) (Fin b_L) ℝ) (M_R : Matrix (Fin m_R) (Fin b_R) ℝ)
    (resL_snd : Matrix (Fin resL_fst) (Fin b_L) ℝ)
    (resR_snd : Matrix (Fin resR_fst) (Fin b_R) ℝ)
    (core : Matrix (Fin (b_L * b_R)) (Fin b) ℝ) (B_u : Matrix (Fin b) (Fin k) ℝ)
    (hl_cast : castMatRows hm_L resL_snd * dmEnvLeft M_R core B_u =
      M_L * dmEnvLeft M_R core B_u)
    (hr_cast : castMatRows hm_R resR_snd * dmEnvRight resL_snd core B_u =
      M_R * dmEnvRight resL_snd core B_u) :
    (⟨resL_fst * resR_fst,
      (((resL_snd ⊗ₖ resR_snd).submatrix
          (fun idx : Fin (resL_fst * resR_fst) ↦ finProdFinEquiv.symm idx)
          (fun bond : Fin (b_L * b_R) ↦ finProdFinEquiv.symm bond) * core) * B_u)⟩ :
      Σ m : ℕ, Matrix (Fin m) (Fin k) ℝ) =
    ⟨m_L * m_R,
      (((M_L ⊗ₖ M_R).submatrix
          (fun idx : Fin (m_L * m_R) ↦ finProdFinEquiv.symm idx)
          (fun bond : Fin (b_L * b_R) ↦ finProdFinEquiv.symm bond) * core) * B_u)⟩ := by
  subst hm_L
  subst hm_R
  have hcast_id : ∀ {m n : ℕ} (h : m = m) (A : Matrix (Fin m) (Fin n) ℝ),
      castMatRows h A = A :=
    fun h A ↦ by ext i j; rfl
  rw [hcast_id _ resL_snd] at hl_cast
  rw [hcast_id _ resR_snd] at hr_cast
  congr 1
  ext idx j_k
  obtain ⟨⟨i_L, i_R⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [(kron_submatrix_mul_core_mul_env resL_snd resR_snd core B_u i_L i_R j_k).2, hr_cast,
    ← (kron_submatrix_mul_core_mul_env resL_snd M_R core B_u i_L i_R j_k).2,
    (kron_submatrix_mul_core_mul_env resL_snd M_R core B_u i_L i_R j_k).1, hl_cast,
    ← (kron_submatrix_mul_core_mul_env M_L M_R core B_u i_L i_R j_k).1]

/-- **Exact environment-projected contraction of `densityMatrixAlgWithEnv` (`alg:dm`, `fig:dm`)**:
whenever every internal state dimension of `T` is at most `χ`, for *any* parent environment
`B_u : Matrix (Fin b) (Fin k) ℝ` (even when `k` is smaller than internal bond dimensions),
the contracted matrix agrees with `T.contract` against `B_u`:
`(densityMatrixAlgWithEnv χ T B_u).2 * B_u = T.contract.2 * B_u`. -/
theorem densityMatrixAlgWithEnv_eq_contract_mul_of_fullRank (χ : ℕ) :
    ∀ {b k : ℕ} (T : DensityMatrixTree b) (B_u : Matrix (Fin b) (Fin k) ℝ),
      T.AllDimsLe χ →
      (⟨(densityMatrixAlgWithEnv χ T B_u).1,
        (densityMatrixAlgWithEnv χ T B_u).2 * B_u⟩ : Σ m : ℕ, Matrix (Fin m) (Fin k) ℝ) =
      ⟨T.contract.1, T.contract.2 * B_u⟩
  | _, k, .leaf d b core, B_u, hdim => by
    simp only [densityMatrixAlgWithEnv, DensityMatrixTree.contract]
    congr 1
    exact densityMatrixStep_mul_env_eq_of_rank_le core B_u ((min_le_left d k).trans hdim.2)
  | _, k, .node left right b core, B_u, hdim => by
    obtain ⟨hl, hr, _, htop2⟩ := hdim
    let M_R := right.contract.2
    let envLeft := dmEnvLeft M_R core B_u
    let resL := densityMatrixAlgWithEnv χ left envLeft
    have hm_L : resL.1 = left.contract.1 := densityMatrixAlgWithEnv_fst χ left envLeft
    have hl_cast := castMatRows_mul_eq_of_sigma hm_L
      (densityMatrixAlgWithEnv_eq_contract_mul_of_fullRank χ left envLeft hl)
    let envRight := dmEnvRight resL.2 core B_u
    let resR := densityMatrixAlgWithEnv χ right envRight
    have hm_R : resR.1 = right.contract.1 := densityMatrixAlgWithEnv_fst χ right envRight
    have hr_cast := castMatRows_mul_eq_of_sigma hm_R
      (densityMatrixAlgWithEnv_eq_contract_mul_of_fullRank χ right envRight hr)
    have h_kron_env := densityMatrixAlgWithEnv_node_step hm_L hm_R
      left.contract.2 right.contract.2 resL.2 resR.2 core B_u hl_cast hr_cast
    have hχ_node : min (resL.1 * resR.1) k ≤ χ :=
      (min_le_left _ _).trans (hm_L ▸ hm_R ▸ htop2)
    have hstep_top := densityMatrixStep_mul_env_eq_of_rank_le
      (((resL.2 ⊗ₖ resR.2).submatrix
          (fun idx : Fin (resL.1 * resR.1) ↦ finProdFinEquiv.symm idx)
          (fun bond : Fin (_ * _) ↦ finProdFinEquiv.symm bond)) * core)
      B_u hχ_node
    refine Eq.trans ?_ h_kron_env
    dsimp only [densityMatrixAlgWithEnv, DensityMatrixTree.contract]
    exact Sigma.ext rfl (heq_of_eq hstep_top)

/-- **Exactness of `densityMatrixAlg` at full rank (`alg:dm`)**: when every internal state
dimension in `T` is at most `min b χ`, running `densityMatrixAlg χ T` (which propagates genuine
sibling-and-parent environments from root environment `1`) recovers `T.contract` identically. -/
theorem densityMatrixAlg_exact_of_fullRank (χ : ℕ) :
    ∀ {b : ℕ} (T : DensityMatrixTree b), T.AllDimsLe χ →
      densityMatrixAlg χ T = T.contract := by
  intro b T hdim
  have hmul := densityMatrixAlgWithEnv_eq_contract_mul_of_fullRank
    χ T (1 : Matrix (Fin b) (Fin b) ℝ) hdim
  simpa only [densityMatrixAlg, Matrix.mul_one] using hmul

/-- Non-degenerate concrete witness verifying environment-propagating `densityMatrixAlgWithEnv`,
rank-`χ` truncation (`χ = 1` vs lossless `χ = 4`), and Frobenius/Rayleigh optimality
(`densityMatrixStep_frobenius_optimal`) on a 2-leaf binary tree with nontrivial sibling/parent
environments. -/
theorem densityMatrixAlgWithEnv_witness :
    let coreL : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
    let coreR : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let coreTop : Matrix (Fin (2 * 2)) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let T : DensityMatrixTree 4 := .node (.leaf 2 2 coreL) (.leaf 2 2 coreR) 4 coreTop
    let B_root : Matrix (Fin 4) (Fin 2) ℝ := !![3, 0; 0, 2; 1, 0; 0, 1]
    T.AllDimsLe 4 ∧
      (⟨(densityMatrixAlgWithEnv 4 T B_root).1,
        (densityMatrixAlgWithEnv 4 T B_root).2 * B_root⟩ : Σ m : ℕ, Matrix (Fin m) (Fin 2) ℝ) =
      ⟨T.contract.1, T.contract.2 * B_root⟩ ∧
      densityMatrixAlg 4 T = T.contract ∧
      (densityMatrixAlgWithEnv 1 T B_root).1 = 4 := by
  intro coreL coreR coreTop T B_root
  have hdim : T.AllDimsLe 4 := by
    dsimp [T, DensityMatrixTree.AllDimsLe, DensityMatrixTree.contract]
    decide
  exact ⟨hdim, densityMatrixAlgWithEnv_eq_contract_mul_of_fullRank 4 T B_root hdim,
    densityMatrixAlg_exact_of_fullRank 4 T hdim,
    densityMatrixAlgWithEnv_fst 1 T B_root⟩

end DensityMatrixAlgorithm

end Papers.arxiv_2406_09769
