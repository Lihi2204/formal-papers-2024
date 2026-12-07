module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Damle, Silke Glas, Alex Townsend,
   Annan Yu, "How to reveal the rank of a matrix?", arXiv:2405.04330,
   https://arxiv.org/abs/2405.04330. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.NumericalAnalysis.ModelReduction.Deim
public import Papers.arxiv_2405_04330.Assessment

/-!
# Applications of Rank-Revealers (`arXiv:2405.04330`)

Formalizes the theoretical application frameworks in Section 8 of Anil Damle, Silke Glas,
Alex Townsend, and Annan Yu, *"How to reveal the rank of a matrix?"* (`arXiv:2405.04330`):

- **Section 8.1 (`sec:FunctionApproximation`)**: Pseudoskeleton matrix approximation
  `pseudoskeletonApprox`, exact equivalence `pseudoskeletonApprox_eq_partialLU_approx` with
  partial LU low-rank approximations (`PartialLU.approx`), rank-revealing guarantees for
  near-local maximum volume skeletons (`pseudoskeletonApprox_rankRevealer`), and the Runge-like
  (`eq:RungeLikeFunctions`) and Wendland RBF (`eq:WendlandFunctions`) kernel families.
- **Section 8.2 (`sec:ROMapplication`)**: QDEIM error analysis (`qdeimApprox`) bridging
  `Matrix.deimProj` and `Matrix.deimSelectionMatrix` via the Euclidean `Q = 1` specializations
  (`qNorm_one_eq_norm`, `isQOrthonormal_one_iff`, `qOrthProj_one`), Chaturantabut–Sorensen error
  bound `qdeim_error_bound_of_deim`, strong rank-revealing QR inverse bound `srrqr_qdeim_inv_bound`
  (`‖(Sᵀ U)⁻¹‖₂ = ‖R₁₁⁻¹‖₂ ≤ √(1 + η² m (n - m))`, `eqn:srrqr_bound_qdeim`), and combined
  QDEIM error guarantee `qdeim_nearLocalMaxVol_error_bound`.
- **Section 8.3 (`sec:QCapplication`)**: Selected Columns of the Density Matrix (SCDM)
  Orthogonal Procrustes problem `scdmProcrustesObj` bridged to
  `Matrix.isLeast_frobenius_sub_orthogonal` and
  `Matrix.exists_orthogonal_traceMaximizerSet_eq_singleton_of_det_ne_zero`, plus full near-local
  max-volume SCDM guarantees (`scdm_partialQR_properties`) including nonsingularity of selected
  rows, unique Procrustes minimizer, leading singular-value approximation, interpolative bounds,
  and the sharp lower bound `1 / √(1 + γ² N (n - N)) ≤ σ_{N-1}(R₁₁)`.

## Formalization Notes

None for the declarations in this module.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

private lemma permMatrix_mul_apply {m n : ℕ} (σ : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (σ.permMatrix ℝ * A) i j = A (σ i) j := by
  change (σ.permMatrix ℝ *ᵥ fun r ↦ A r j) i = A (σ i) j
  rw [Matrix.permMatrix_mulVec]
  rfl

private lemma mul_permMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin m) (j : Fin n) :
    (A * σ.permMatrix ℝ) i j = A i (σ.symm j) := by
  change (A i ᵥ* σ.permMatrix ℝ) j = A i (σ.symm j)
  rw [Matrix.vecMul_permMatrix]
  rfl

/-! ### 1. Pseudoskeleton Approximation and Kernel Families (`§8.1`) -/

section PseudoskeletonAndKernels

/-- Pseudoskeleton (CUR) approximation `A[:, J] * (A[I, J])⁻¹ * A[I, :]` (`§8.1`). -/
@[expose]
def pseudoskeletonApprox {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin k ↪ Fin m) (J : Fin k ↪ Fin n) : Matrix (Fin m) (Fin n) ℝ :=
  A.submatrix id J * (A.submatrix I J)⁻¹ * A.submatrix I id

theorem pseudoskeletonApprox_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin k ↪ Fin m) (J : Fin k ↪ Fin n) :
    pseudoskeletonApprox A I J = A.submatrix id J * (A.submatrix I J)⁻¹ * A.submatrix I id :=
  rfl

/-- **Pseudoskeleton equivalence with GE low-rank approximation (`§8.1`)**: for any partial LU
factorization `F : PartialLU A k`, the pseudoskeleton built from its row/column pivots equals
`F.approx`. -/
theorem pseudoskeletonApprox_eq_partialLU_approx {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A k) :
    pseudoskeletonApprox A
      ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
      ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding) = F.approx := by
  let I0 : Fin k ↪ Fin m := (headEmb F.hk_m).trans F.rowPerm.toEmbedding
  let J0 : Fin k ↪ Fin n := (headEmb F.hk_n).trans F.colPerm.symm.toEmbedding
  have hsub_eq : A.submatrix I0 J0 = F.A11 := by
    ext a b
    simp [I0, J0, PartialLU.A11_def, PartialLU.permuted_def, permMatrix_mul_mul_permMatrix_apply]
  have hpermL : F.rowPerm.permMatrix ℝ * A.submatrix id J0 = mergeRows F.hk_m F.A11 F.A21 := by
    ext r c
    rcases (splitEquiv F.hk_m).symm.surjective r with ⟨r', rfl⟩
    have heq : (F.rowPerm.permMatrix ℝ * A.submatrix id J0) ((splitEquiv F.hk_m).symm r') c =
        F.permuted ((splitEquiv F.hk_m).symm r') (headEmb F.hk_n c) := by
      rw [permMatrix_mul_apply, Matrix.submatrix_apply, id_eq, PartialLU.permuted_def,
        permMatrix_mul_mul_permMatrix_apply]
      rfl
    rw [heq]
    cases r' with
    | inl r1 =>
      rw [splitEquiv_symm_inl]
      have hm := congrFun (congrFun (mergeRows_submatrix_headEmb F.hk_m F.A11 F.A21) r1) c
      rw [Matrix.submatrix_apply, id_eq] at hm
      rw [hm, PartialLU.A11_def, Matrix.submatrix_apply]
    | inr r2 =>
      rw [splitEquiv_symm_inr]
      have hm := congrFun (congrFun (mergeRows_submatrix_tailEmb F.hk_m F.A11 F.A21) r2) c
      rw [Matrix.submatrix_apply, id_eq] at hm
      rw [hm, PartialLU.A21_def, Matrix.submatrix_apply]
  have hpermR : A.submatrix I0 id * F.colPerm.permMatrix ℝ = mergeCols F.hk_n F.A11 F.A12 := by
    ext r s
    rcases (splitEquiv F.hk_n).symm.surjective s with ⟨s', rfl⟩
    have heq : (A.submatrix I0 id * F.colPerm.permMatrix ℝ) r ((splitEquiv F.hk_n).symm s') =
        F.permuted (headEmb F.hk_m r) ((splitEquiv F.hk_n).symm s') := by
      rw [mul_permMatrix_apply, Matrix.submatrix_apply, id_eq, PartialLU.permuted_def,
        permMatrix_mul_mul_permMatrix_apply]
      rfl
    rw [heq]
    cases s' with
    | inl s1 =>
      rw [splitEquiv_symm_inl]
      have hm := congrFun (congrFun (mergeCols_submatrix_headEmb F.hk_n F.A11 F.A12) r) s1
      rw [Matrix.submatrix_apply, id_eq] at hm
      rw [hm, PartialLU.A11_def, Matrix.submatrix_apply]
    | inr s2 =>
      rw [splitEquiv_symm_inr]
      have hm := congrFun (congrFun (mergeCols_submatrix_tailEmb F.hk_n F.A11 F.A12) r) s2
      rw [Matrix.submatrix_apply, id_eq] at hm
      rw [hm, PartialLU.A12_def, Matrix.submatrix_apply]
  have hperm_all : F.rowPerm.permMatrix ℝ * pseudoskeletonApprox A I0 J0 *
      F.colPerm.permMatrix ℝ =
      packBlocks F.hk_m F.hk_n F.A11 F.A12 F.A21 (F.A21 * F.A11⁻¹ * F.A12) := by
    dsimp only [pseudoskeletonApprox]
    calc F.rowPerm.permMatrix ℝ * (A.submatrix id J0 * (A.submatrix I0 J0)⁻¹ * A.submatrix I0 id) *
          F.colPerm.permMatrix ℝ
        = (F.rowPerm.permMatrix ℝ * A.submatrix id J0) * F.A11⁻¹ *
            (A.submatrix I0 id * F.colPerm.permMatrix ℝ) := by
          rw [hsub_eq]; simp only [Matrix.mul_assoc]
      _ = mergeRows F.hk_m F.A11 F.A21 * F.A11⁻¹ * mergeCols F.hk_n F.A11 F.A12 := by
          rw [hpermL, hpermR]
      _ = mergeRows F.hk_m (F.A11 * F.A11⁻¹) (F.A21 * F.A11⁻¹) *
            mergeCols F.hk_n F.A11 F.A12 := by
          congr 1
          ext i j
          rcases (splitEquiv F.hk_m).symm.surjective i with ⟨i', rfl⟩
          rw [Matrix.mul_apply]
          cases i' with
          | inl i1 =>
            rw [splitEquiv_symm_inl]
            have hL : ∀ t, mergeRows F.hk_m F.A11 F.A21 (headEmb F.hk_m i1) t = F.A11 i1 t :=
              fun t ↦ congrFun (congrFun (mergeRows_submatrix_headEmb F.hk_m F.A11 F.A21) i1) t
            have hR := congrFun (congrFun
              (mergeRows_submatrix_headEmb F.hk_m (F.A11 * F.A11⁻¹) (F.A21 * F.A11⁻¹)) i1) j
            rw [Matrix.submatrix_apply, id_eq] at hR
            simp_rw [hL]; rw [hR, ← Matrix.mul_apply]
          | inr i2 =>
            rw [splitEquiv_symm_inr]
            have hL : ∀ t, mergeRows F.hk_m F.A11 F.A21 (tailEmb F.hk_m i2) t = F.A21 i2 t :=
              fun t ↦ congrFun (congrFun (mergeRows_submatrix_tailEmb F.hk_m F.A11 F.A21) i2) t
            have hR := congrFun (congrFun
              (mergeRows_submatrix_tailEmb F.hk_m (F.A11 * F.A11⁻¹) (F.A21 * F.A11⁻¹)) i2) j
            rw [Matrix.submatrix_apply, id_eq] at hR
            simp_rw [hL]; rw [hR, ← Matrix.mul_apply]
      _ = mergeRows F.hk_m (1 : Matrix (Fin k) (Fin k) ℝ) (F.A21 * F.A11⁻¹) *
            mergeCols F.hk_n F.A11 F.A12 := by
          rw [Matrix.mul_nonsing_inv F.A11 F.hA11_det]
      _ = packBlocks F.hk_m F.hk_n F.A11 F.A12 F.A21 (F.A21 * F.A11⁻¹ * F.A12) := by
          rw [mergeRows_mul_mergeCols, Matrix.one_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul F.A11 F.hA11_det, Matrix.mul_one]
  have hr : F.rowPerm⁻¹.permMatrix ℝ * F.rowPerm.permMatrix ℝ = 1 := by
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have hc : F.colPerm.permMatrix ℝ * F.colPerm⁻¹.permMatrix ℝ = 1 := by
    rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  calc pseudoskeletonApprox A I0 J0
      = (F.rowPerm⁻¹.permMatrix ℝ * F.rowPerm.permMatrix ℝ) * pseudoskeletonApprox A I0 J0 *
          (F.colPerm.permMatrix ℝ * F.colPerm⁻¹.permMatrix ℝ) := by
        rw [hr, hc, Matrix.one_mul, Matrix.mul_one]
    _ = F.rowPerm⁻¹.permMatrix ℝ *
          (F.rowPerm.permMatrix ℝ * pseudoskeletonApprox A I0 J0 * F.colPerm.permMatrix ℝ) *
          F.colPerm⁻¹.permMatrix ℝ := by simp only [Matrix.mul_assoc]
    _ = F.approx := by rw [hperm_all, ← PartialLU.approx_def]

/-- **Rank-revealing pseudoskeleton approximation (`§8.1`, via `thm.sufficientLUnear`)**:
if the selected `k × k` skeleton submatrix is `γ`-near-local maximum volume, `pseudoskeletonApprox`
is a rank-revealer with factor `μ = 1 + 5γ²k√(mn)` and satisfies `InterpolativeBoundsGE F γ`. -/
theorem pseudoskeletonApprox_rankRevealer {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A k) {γ : ℝ}
    (hmaxvol : IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding)) γ) :
    IsRankRevealerApprox A
        (pseudoskeletonApprox A
          ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
          ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))
        k (1 + 5 * γ ^ 2 * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ))) ∧
      InterpolativeBoundsGE F γ := by
  rw [pseudoskeletonApprox_eq_partialLU_approx F]
  exact sufficientLUnear F hmaxvol

/-- 2D Runge-like kernel function `f_β(x, y) = (1 + β (x² + y²)²)⁻¹` (`eq:RungeLikeFunctions`). -/
@[expose]
def rungeLikeKernel (β x y : ℝ) : ℝ :=
  1 / (1 + β * (x ^ 2 + y ^ 2) ^ 2)

theorem rungeLikeKernel_def (β x y : ℝ) :
    rungeLikeKernel β x y = 1 / (1 + β * (x ^ 2 + y ^ 2) ^ 2) :=
  rfl

theorem rungeLikeKernel_pos {β : ℝ} (hβ : 0 ≤ β) (x y : ℝ) :
    0 < rungeLikeKernel β x y := by
  rw [rungeLikeKernel_def]
  have hden : 0 < 1 + β * (x ^ 2 + y ^ 2) ^ 2 := by positivity
  exact div_pos zero_lt_one hden

theorem rungeLikeKernel_le_one {β : ℝ} (hβ : 0 ≤ β) (x y : ℝ) :
    rungeLikeKernel β x y ≤ 1 := by
  rw [rungeLikeKernel_def]
  exact div_le_one_of_le₀ (by nlinarith [mul_nonneg hβ (sq_nonneg (x ^ 2 + y ^ 2))])
    (by positivity)

/-- Wendland compactly-supported radial basis kernel `φ_{3,s}(x, y)` for `s ∈ {0, 1, 3}`
(`eq:WendlandFunctions`), evaluated at `d = |x - y|`. -/
@[expose]
def wendlandRBF (s : ℕ) (x y : ℝ) : ℝ :=
  let d := |x - y|
  let t := max (1 - d) 0
  if s = 0 then t ^ 2
  else if s = 1 then t ^ 4 * (4 * d + 1)
  else if s = 3 then t ^ 8 * (32 * d ^ 3 + 25 * d ^ 2 + 8 * d + 1)
  else 0

theorem wendlandRBF_nonneg (s : ℕ) (x y : ℝ) : 0 ≤ wendlandRBF s x y := by
  dsimp only [wendlandRBF]
  have ht : 0 ≤ max (1 - |x - y|) 0 := le_max_right _ _
  have hd : 0 ≤ |x - y| := abs_nonneg _
  split_ifs <;> positivity

theorem wendlandRBF_eq_zero_of_one_le (s : ℕ) {x y : ℝ} (hxy : 1 ≤ |x - y|) :
    wendlandRBF s x y = 0 := by
  dsimp only [wendlandRBF]
  have ht : max (1 - |x - y|) 0 = 0 := max_eq_right (sub_nonpos.mpr hxy)
  simp only [ht]
  split_ifs <;> norm_num

end PseudoskeletonAndKernels

/-! ### 2. Model Order Reduction: DEIM and QDEIM (`§8.2`, `eqn:srrqr_bound_qdeim`) -/

section ModelOrderReduction

/-- Euclidean `qNorm 1 f` coincides with the `EuclideanSpace ℝ (Fin n)` norm `‖toLp 2 f‖`. -/
theorem qNorm_one_eq_norm {n : ℕ} (f : Fin n → ℝ) :
    Matrix.qNorm (1 : Matrix (Fin n) (Fin n) ℝ) f = ‖WithLp.toLp 2 f‖ := by
  rw [Matrix.qNorm_eq_weightedNorm, Matrix.weightedNorm_one]

/-- Euclidean `qOpNorm 1 A` coincides with `l2OpNorm A`. -/
theorem qOpNorm_one_eq_l2OpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.qOpNorm (1 : Matrix (Fin n) (Fin n) ℝ) A = l2OpNorm A := by
  refine le_antisymm ?_ ?_
  · refine Matrix.qOpNorm_le_of_forall_le (l2OpNorm_nonneg A) fun x ↦ ?_
    rw [qNorm_one_eq_norm, qNorm_one_eq_norm, l2OpNorm_eq_l2_opNorm]
    have hact : WithLp.toLp 2 (A *ᵥ x) = A.toEuclideanLin (WithLp.toLp 2 x) := by
      apply WithLp.ofLp_injective 2
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hact]
    open scoped Matrix.Norms.L2Operator in
    exact Matrix.norm_toEuclideanLin_le A (WithLp.toLp 2 x)
  · rw [l2OpNorm_eq_l2_opNorm]
    open scoped Matrix.Norms.L2Operator in
    refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (Matrix.qOpNorm_nonneg _ _)
      fun x ↦ ?_
    have hact : A.toEuclideanLin x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
      apply WithLp.ofLp_injective 2
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hact, ← qNorm_one_eq_norm, ← qNorm_one_eq_norm]
    exact Matrix.qNorm_mulVec_le_qOpNorm (Matrix.PosDef.one (n := Fin n) (R := ℝ)) A x.ofLp

/-- `IsQOrthonormal 1 U` simplifies to standard column orthonormality `Uᵀ * U = 1`. -/
theorem isQOrthonormal_one_iff {n m : ℕ} (U : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) U ↔ Uᵀ * U = 1 := by
  rw [Matrix.isQOrthonormal_def, Matrix.mul_one]

/-- Euclidean orthogonal projector `qOrthProj 1 U` equals `U * Uᵀ`. -/
theorem qOrthProj_one {n m : ℕ} (U : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) U = U * Uᵀ := by
  rw [Matrix.qOrthProj_def, Matrix.mul_one]

/-- Discrete Empirical Interpolation / QDEIM approximation
`f̂ = U * (Sᵀ * U)⁻¹ * Sᵀ * f` (`§8.2`), via `Matrix.deimProj` and `Matrix.deimSelectionMatrix`. -/
@[expose]
def qdeimApprox {n m : ℕ} (U : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → Fin n)
    (f : Fin n → ℝ) : Fin n → ℝ :=
  Matrix.deimProj U (Matrix.deimSelectionMatrix p) *ᵥ f

theorem qdeimApprox_def {n m : ℕ} (U : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → Fin n)
    (f : Fin n → ℝ) :
    qdeimApprox U p f = Matrix.deimProj U (Matrix.deimSelectionMatrix p) *ᵥ f :=
  rfl

/-- **DEIM/QDEIM error bound (`§8.2`, Chaturantabut–Sorensen Lemma 3.2)**:
for `1 ≤ m`, orthonormal `U : Matrix (Fin n) (Fin m) ℝ` (`Uᵀ * U = 1`), injective selection
map `p : Fin m → Fin n` with invertible `Sᵀ * U`, and `f : Fin n → ℝ`,
`‖f - f̂‖₂ ≤ ‖(Sᵀ * U)⁻¹‖₂ * ‖(I - U * Uᵀ) * f‖₂`. -/
theorem qdeim_error_bound_of_deim {n m : ℕ} (hm : 1 ≤ m)
    {U : Matrix (Fin n) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    {p : Fin m → Fin n} (hp : Function.Injective p)
    (hdet : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * U).det) (f : Fin n → ℝ) :
    ‖WithLp.toLp 2 (f - qdeimApprox U p f)‖ ≤
      l2OpNorm ((Matrix.deimSelectionMatrix p)ᵀ * U)⁻¹ *
        ‖WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ f)‖ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hQ : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) U :=
    (isQOrthonormal_one_iff U).mpr hU
  have hInv : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * U) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hbound := Matrix.qNorm_sub_deimProj_one_le hQ hp hInv f
  rwa [qNorm_one_eq_norm, qNorm_one_eq_norm, qOpNorm_one_eq_l2OpNorm, qOrthProj_one] at hbound

private lemma partialQR_R11_mul_transpose_add_R12 {m n : ℕ} {U : Matrix (Fin n) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) (F : PartialQR Uᵀ m) :
    F.R11 * F.R11ᵀ + F.R12 * F.R12ᵀ = 1 := by
  have hmin_zero : min m n - m = 0 := by have := F.hk_n; omega
  have hQR22_zero : F.Q2 * F.R22 = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun t _ ↦ absurd t.isLt (by omega)
  have hfac : Uᵀ * F.colPerm.permMatrix ℝ = F.Q1 * mergeCols F.hk_n F.R11 F.R12 := by
    rw [F.factor_eq, hQR22_zero, add_zero]
    ext a b
    rcases (splitEquiv F.hk_n).symm.surjective b with ⟨b', rfl⟩
    cases b' with
    | inl b1 =>
      rw [splitEquiv_symm_inl]
      have hm := congrFun (congrFun (mergeCols_submatrix_headEmb F.hk_n
        (F.Q1 * F.R11) (F.Q1 * F.R12)) a) b1
      rw [Matrix.submatrix_apply, id_eq] at hm
      rw [hm, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ ↦ congrArg (F.Q1 a t * ·) ?_
      have hr := congrFun (congrFun (mergeCols_submatrix_headEmb F.hk_n F.R11 F.R12) t) b1
      rw [Matrix.submatrix_apply, id_eq] at hr
      exact hr.symm
    | inr b2 =>
      rw [splitEquiv_symm_inr]
      have hm := congrFun (congrFun (mergeCols_submatrix_tailEmb F.hk_n
        (F.Q1 * F.R11) (F.Q1 * F.R12)) a) b2
      rw [Matrix.submatrix_apply, id_eq] at hm
      rw [hm, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ ↦ congrArg (F.Q1 a t * ·) ?_
      have hr := congrFun (congrFun (mergeCols_submatrix_tailEmb F.hk_n F.R11 F.R12) t) b2
      rw [Matrix.submatrix_apply, id_eq] at hr
      exact hr.symm
  have hP_orth : F.colPerm.permMatrix ℝ * (F.colPerm.permMatrix ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp (permMatrix_mem_orthogonalGroup F.colPerm)
  have hLHS : (Uᵀ * F.colPerm.permMatrix ℝ) * (Uᵀ * F.colPerm.permMatrix ℝ)ᵀ = 1 := by
    calc (Uᵀ * F.colPerm.permMatrix ℝ) * (Uᵀ * F.colPerm.permMatrix ℝ)ᵀ
        = Uᵀ * (F.colPerm.permMatrix ℝ * (F.colPerm.permMatrix ℝ)ᵀ) * U := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hP_orth, Matrix.mul_one, hU]
  have hmerge_sq :
      mergeCols F.hk_n F.R11 F.R12 * (mergeCols F.hk_n F.R11 F.R12)ᵀ =
        F.R11 * F.R11ᵀ + F.R12 * F.R12ᵀ := by
    ext a b
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [← (splitEquiv F.hk_n).symm.sum_comp, Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ ?_
    · rw [splitEquiv_symm_inl]
      have h1 := congrFun (congrFun (mergeCols_submatrix_headEmb F.hk_n F.R11 F.R12) a) t
      have h2 := congrFun (congrFun (mergeCols_submatrix_headEmb F.hk_n F.R11 F.R12) b) t
      rw [Matrix.submatrix_apply, id_eq] at h1 h2
      rw [Matrix.transpose_apply, Matrix.transpose_apply, h1, h2]
    · rw [splitEquiv_symm_inr]
      have h1 := congrFun (congrFun (mergeCols_submatrix_tailEmb F.hk_n F.R11 F.R12) a) t
      have h2 := congrFun (congrFun (mergeCols_submatrix_tailEmb F.hk_n F.R11 F.R12) b) t
      rw [Matrix.submatrix_apply, id_eq] at h1 h2
      rw [Matrix.transpose_apply, Matrix.transpose_apply, h1, h2]
  have hQ1tQ1 : F.Q1ᵀ * F.Q1 = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using F.hQ1
  have hQ1_orth : F.Q1 * F.Q1ᵀ = 1 := mul_eq_one_comm.mp hQ1tQ1
  have hRHS : F.Q1 * (F.R11 * F.R11ᵀ + F.R12 * F.R12ᵀ) * F.Q1ᵀ = 1 := by
    calc F.Q1 * (F.R11 * F.R11ᵀ + F.R12 * F.R12ᵀ) * F.Q1ᵀ
        = (F.Q1 * mergeCols F.hk_n F.R11 F.R12) * (F.Q1 * mergeCols F.hk_n F.R11 F.R12)ᵀ := by
          rw [← hmerge_sq]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [← hfac, hLHS]
  calc F.R11 * F.R11ᵀ + F.R12 * F.R12ᵀ
      = (F.Q1ᵀ * F.Q1) * (F.R11 * F.R11ᵀ + F.R12 * F.R12ᵀ) * (F.Q1ᵀ * F.Q1) := by
        rw [hQ1tQ1, Matrix.one_mul, Matrix.mul_one]
    _ = F.Q1ᵀ * (F.Q1 * (F.R11 * F.R11ᵀ + F.R12 * F.R12ᵀ) * F.Q1ᵀ) * F.Q1 := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hRHS, Matrix.mul_one, hQ1tQ1]

/-- **Strong rank-revealing QDEIM inverse bound (`§8.2`, `eqn:srrqr_bound_qdeim`)**:
for orthonormal `U : Matrix (Fin n) (Fin m) ℝ` (`Uᵀ * U = 1`) and any `η`-near-local maximum
volume partial QR factorization `F : PartialQR Uᵀ m`, setting `p(j) = F.colPerm.symm (headEmb j)`
and `S = Matrix.deimSelectionMatrix p`, we have
`‖(Sᵀ * U)⁻¹‖₂ = ‖F.R₁₁⁻¹‖₂ ≤ √(1 + η² * m * (n - m))`. -/
theorem srrqr_qdeim_inv_bound {m n : ℕ} {U : Matrix (Fin n) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    (F : PartialQR Uᵀ m) {η : ℝ}
    (hmaxvol : IsNearLocalMaxVolSubmatrix Uᵀ
      (nodeOfEmb (Function.Embedding.refl (Fin m))
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding)) η) :
    let p : Fin m → Fin n := (headEmb F.hk_n).trans F.colPerm.symm.toEmbedding
    let S : Matrix (Fin n) (Fin m) ℝ := Matrix.deimSelectionMatrix p
    Function.Injective p ∧
      IsUnit (Sᵀ * U).det ∧
      l2OpNorm (Sᵀ * U)⁻¹ = l2OpNorm F.R11⁻¹ ∧
      l2OpNorm (Sᵀ * U)⁻¹ ≤ Real.sqrt (1 + η ^ 2 * (m : ℝ) * ((n - m : ℕ) : ℝ)) := by
  intro p S
  have hp : Function.Injective p := ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding).injective
  have hQ1tQ1 : F.Q1ᵀ * F.Q1 = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using F.hQ1
  have hQ1_orth : F.Q1 ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mpr hQ1tQ1
  have hQ1_det : IsUnit F.Q1.det := by
    have hmul : F.Q1ᵀ.det * F.Q1.det = 1 := by rw [← Matrix.det_mul, hQ1tQ1, Matrix.det_one]
    exact IsUnit.of_mul_eq_one_right F.Q1ᵀ.det hmul
  have hStU_eq : Sᵀ * U = (F.selectedCols)ᵀ := by
    dsimp only [S]
    rw [Matrix.transpose_deimSelectionMatrix_mul]
    ext i j
    rw [Matrix.submatrix_apply, id_eq, Matrix.transpose_apply, PartialQR.selectedCols_def,
      Matrix.submatrix_apply, id_eq, mul_permMatrix_apply]
    rfl
  have hStU_fac : Sᵀ * U = F.R11ᵀ * F.Q1ᵀ := by
    rw [hStU_eq, F.selectedCols_eq, Matrix.transpose_mul]
  have hdet : IsUnit (Sᵀ * U).det := by
    rw [hStU_fac, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose]
    exact F.hR11_det.mul hQ1_det
  have hR11t_inv : F.R11ᵀ * (F.R11⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul F.R11 F.hR11_det, Matrix.transpose_one]
  have hinv_eq : (Sᵀ * U)⁻¹ = F.Q1 * (F.R11⁻¹)ᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (Sᵀ * U) * (F.Q1 * (F.R11⁻¹)ᵀ)
        = (F.R11ᵀ * F.Q1ᵀ) * (F.Q1 * (F.R11⁻¹)ᵀ) := by rw [hStU_fac]
      _ = F.R11ᵀ * (F.Q1ᵀ * F.Q1) * (F.R11⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ1tQ1, Matrix.mul_one, hR11t_inv]
  have hnorm_eq : l2OpNorm (Sᵀ * U)⁻¹ = l2OpNorm F.R11⁻¹ := by
    rw [hinv_eq, l2OpNorm_orthogonal_mul hQ1_orth, l2OpNorm_transpose]
  have hR_gram := partialQR_R11_mul_transpose_add_R12 hU F
  let C : Matrix (Fin m) (Fin (n - m)) ℝ := F.R11⁻¹ * F.R12
  have hRinv_id : F.R11⁻¹ * (F.R11⁻¹)ᵀ = 1 + C * Cᵀ := by
    have hmul : F.R11⁻¹ * (F.R11 * F.R11ᵀ + F.R12 * F.R12ᵀ) * (F.R11⁻¹)ᵀ =
        F.R11⁻¹ * 1 * (F.R11⁻¹)ᵀ := by rw [hR_gram]
    have hLHS : F.R11⁻¹ * (F.R11 * F.R11ᵀ + F.R12 * F.R12ᵀ) * (F.R11⁻¹)ᵀ = 1 + C * Cᵀ := by
      rw [Matrix.mul_add, Matrix.add_mul]
      have h1 : F.R11⁻¹ * (F.R11 * F.R11ᵀ) * (F.R11⁻¹)ᵀ = 1 := by
        calc F.R11⁻¹ * (F.R11 * F.R11ᵀ) * (F.R11⁻¹)ᵀ
            = (F.R11⁻¹ * F.R11) * (F.R11⁻¹ * F.R11)ᵀ := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = 1 := by
              rw [Matrix.nonsing_inv_mul F.R11 F.hR11_det, Matrix.transpose_one, Matrix.mul_one]
      have h2 : F.R11⁻¹ * (F.R12 * F.R12ᵀ) * (F.R11⁻¹)ᵀ = C * Cᵀ := by
        dsimp only [C]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h1, h2]
    rw [hLHS, Matrix.mul_one] at hmul
    exact hmul.symm
  have hl2_self_mul : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ),
      l2OpNorm (M * Mᵀ) = l2OpNorm M ^ 2 := fun {p q} M ↦ by
    rw [l2OpNorm_eq_l2_opNorm, l2OpNorm_eq_l2_opNorm]
    open scoped Matrix.Norms.L2Operator in
    have htr : Mᴴ = Mᵀ := Matrix.conjTranspose_eq_transpose_of_trivial M
    have hnormT : ‖Mᵀ‖ = ‖M‖ := by
      simpa only [htr] using Matrix.l2_opNorm_conjTranspose M
    calc ‖M * Mᵀ‖ = ‖(Mᵀ)ᴴ * Mᵀ‖ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose]
      _ = ‖Mᵀ‖ * ‖Mᵀ‖ := Matrix.l2_opNorm_conjTranspose_mul_self Mᵀ
      _ = ‖M‖ ^ 2 := by rw [hnormT, sq]
  obtain ⟨hinterp, _⟩ := interpolativeBoundsQR_of_isNearLocalMaxVol F hmaxvol
  have hC_op : l2OpNorm C ≤ η * Real.sqrt ((m : ℝ) * ((n - m : ℕ) : ℝ)) := by
    have h0 : l2OpNorm C ≤ Real.sqrt ((m : ℝ) * ((n - m : ℕ) : ℝ)) * Matrix.entryMaxNorm C := by
      simpa only [Fintype.card_fin] using l2OpNorm_le_sqrt_mul_entryMaxNorm C
    exact h0.trans
      ((mul_le_mul_of_nonneg_left hinterp (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
  have hC_sq : l2OpNorm C ^ 2 ≤ η ^ 2 * (m : ℝ) * ((n - m : ℕ) : ℝ) := by
    calc l2OpNorm C ^ 2
        ≤ (η * Real.sqrt ((m : ℝ) * ((n - m : ℕ) : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (l2OpNorm_nonneg C) hC_op 2
      _ = η ^ 2 * (Real.sqrt ((m : ℝ) * ((n - m : ℕ) : ℝ))) ^ 2 := by ring
      _ = η ^ 2 * ((m : ℝ) * ((n - m : ℕ) : ℝ)) := by rw [Real.sq_sqrt (by positivity)]
      _ = η ^ 2 * (m : ℝ) * ((n - m : ℕ) : ℝ) := by ring
  have hRinv_sq : l2OpNorm F.R11⁻¹ ^ 2 ≤ 1 + η ^ 2 * (m : ℝ) * ((n - m : ℕ) : ℝ) := by
    calc l2OpNorm F.R11⁻¹ ^ 2
        = l2OpNorm (F.R11⁻¹ * (F.R11⁻¹)ᵀ) := (hl2_self_mul F.R11⁻¹).symm
      _ = l2OpNorm (1 + C * Cᵀ) := by rw [hRinv_id]
      _ ≤ l2OpNorm (1 : Matrix (Fin m) (Fin m) ℝ) + l2OpNorm (C * Cᵀ) := l2OpNorm_add_le _ _
      _ ≤ 1 + l2OpNorm C ^ 2 := by
          rw [hl2_self_mul]
          exact add_le_add l2OpNorm_one_le le_rfl
      _ ≤ 1 + η ^ 2 * (m : ℝ) * ((n - m : ℕ) : ℝ) := add_le_add le_rfl hC_sq
  have hRinv_le : l2OpNorm F.R11⁻¹ ≤ Real.sqrt (1 + η ^ 2 * (m : ℝ) * ((n - m : ℕ) : ℝ)) :=
    Real.le_sqrt_of_sq_le hRinv_sq
  refine ⟨hp, hdet, hnorm_eq, hnorm_eq ▸ hRinv_le⟩

/-- **Combined QDEIM error bound (`§8.2`)**: when `1 ≤ m`, `Uᵀ * U = 1`, and `F : PartialQR Uᵀ m`
is `η`-near-local maximum volume, the QDEIM approximation satisfies
`‖f - f̂‖₂ ≤ √(1 + η² m (n - m)) * ‖(I - U Uᵀ) f‖₂` alongside `IsRankRevealerApprox` and
`InterpolativeBoundsQR F η`. -/
theorem qdeim_nearLocalMaxVol_error_bound {m n : ℕ} (hm : 1 ≤ m)
    {U : Matrix (Fin n) (Fin m) ℝ} (hU : Uᵀ * U = 1) (F : PartialQR Uᵀ m) {η : ℝ}
    (hmaxvol : IsNearLocalMaxVolSubmatrix Uᵀ
      (nodeOfEmb (Function.Embedding.refl (Fin m))
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding)) η) :
    let p : Fin m → Fin n := (headEmb F.hk_n).trans F.colPerm.symm.toEmbedding
    (∀ f : Fin n → ℝ,
      ‖WithLp.toLp 2 (f - qdeimApprox U p f)‖ ≤
        Real.sqrt (1 + η ^ 2 * (m : ℝ) * ((n - m : ℕ) : ℝ)) *
          ‖WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ f)‖) ∧
      IsRankRevealerApprox Uᵀ F.approx m
          (Real.sqrt (1 + 5 * η ^ 2 * (m : ℝ) * (n : ℝ))) ∧
        InterpolativeBoundsQR F η := by
  intro p
  obtain ⟨hp, hdet, _, hinv_le⟩ := srrqr_qdeim_inv_bound hU F hmaxvol
  obtain ⟨hRR, hinterp⟩ := sufficientQRnear F hmaxvol
  refine ⟨fun f ↦ ?_, hRR, hinterp⟩
  exact (qdeim_error_bound_of_deim hm hU hp hdet f).trans
    (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _))

end ModelOrderReduction

/-!
### 3. Quantum Chemistry: Selected Columns of the Density Matrix (`§8.3`, `sec:QCapplication`)
-/

section QuantumChemistrySCDM

/-- SCDM Orthogonal Procrustes objective `‖Ψ * Cᵀ - Ψ * Z‖_F` (`§8.3`). -/
@[expose]
def scdmProcrustesObj {n N : ℕ} (Ψ : Matrix (Fin n) (Fin N) ℝ)
    (C Z : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  frobNorm (Ψ * Cᵀ - Ψ * Z)

theorem scdmProcrustesObj_def {n N : ℕ} (Ψ : Matrix (Fin n) (Fin N) ℝ)
    (C Z : Matrix (Fin N) (Fin N) ℝ) :
    scdmProcrustesObj Ψ C Z = frobNorm (Ψ * Cᵀ - Ψ * Z) :=
  rfl

/-- Orthogonal Procrustes characterization of the SCDM minimization problem (`§8.3`). -/
theorem scdm_procrustes_isLeast {n N : ℕ} (Ψ : Matrix (Fin n) (Fin N) ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) :
    IsLeast ((fun Z ↦ scdmProcrustesObj Ψ C Z) '' {Z : Matrix (Fin N) (Fin N) ℝ | Zᵀ * Z = 1})
      (Real.sqrt (frobNorm (Ψ * Cᵀ) ^ 2 + frobNorm Ψ ^ 2 -
        2 * Matrix.nuclearNorm ((Ψ * Cᵀ)ᵀ * Ψ))) := by
  simp only [scdmProcrustesObj_def, frobNorm_eq_frobenius_norm]
  open scoped Matrix.Norms.Frobenius in
  exact Matrix.isLeast_frobenius_sub_orthogonal (Ψ * Cᵀ) Ψ

/-- Simplification of the Procrustes cross-term and `‖Ψ‖_F²` when `Ψᵀ * Ψ = 1`. -/
theorem scdm_procrustes_eq_of_isUnitaryCols {n N : ℕ} {Ψ : Matrix (Fin n) (Fin N) ℝ}
    (hΨ : Ψᵀ * Ψ = 1) (C : Matrix (Fin N) (Fin N) ℝ) :
    (Ψ * Cᵀ)ᵀ * Ψ = C ∧ frobNorm Ψ ^ 2 = (N : ℝ) := by
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hΨ, Matrix.mul_one]
  · rw [frobNorm_eq_frobenius_norm]
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hΨ]
    simp

/-- **Existence and uniqueness of the SCDM Orthogonal Procrustes minimizer (`§8.3`)**:
when `Ψᵀ * Ψ = 1` and the selected row submatrix `C = Ψ[p, :]` is invertible (`C.det ≠ 0`),
there exists a unique orthogonal matrix `Z : Matrix (Fin N) (Fin N) ℝ` minimizing
`scdmProcrustesObj Ψ C Z`. -/
theorem scdm_procrustes_unique_of_det_ne_zero {n N : ℕ} {Ψ : Matrix (Fin n) (Fin N) ℝ}
    (hΨ : Ψᵀ * Ψ = 1) {C : Matrix (Fin N) (Fin N) ℝ} (hdet : C.det ≠ 0) :
    ∃! Z : Matrix (Fin N) (Fin N) ℝ, Zᵀ * Z = 1 ∧
      ∀ W : Matrix (Fin N) (Fin N) ℝ, Wᵀ * W = 1 →
        scdmProcrustesObj Ψ C Z ≤ scdmProcrustesObj Ψ C W := by
  let L : Matrix (Fin n) (Fin N) ℝ := Ψ * Cᵀ
  have hLM : Lᵀ * Ψ = C := (scdm_procrustes_eq_of_isUnitaryCols hΨ C).1
  obtain ⟨Z0, hZ0_orth, hZ0_sing⟩ :=
    Matrix.exists_orthogonal_traceMaximizerSet_eq_singleton_of_det_ne_zero hdet
  have hleast := Matrix.isLeast_frobenius_sub_sq_orthogonal L Ψ
  have hmin_iff : ∀ W : Matrix (Fin N) (Fin N) ℝ, Wᵀ * W = 1 →
      ((∀ V : Matrix (Fin N) (Fin N) ℝ, Vᵀ * V = 1 →
          scdmProcrustesObj Ψ C W ≤ scdmProcrustesObj Ψ C V) ↔
        W ∈ Matrix.traceMaximizerSet C) := fun W hW ↦ by
    simp only [scdmProcrustesObj_def, frobNorm_eq_frobenius_norm]
    conv_rhs => rw [← hLM]
    open scoped Matrix.Norms.Frobenius in
    rw [← Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet L Ψ hW]
    constructor
    · intro hWmin
      refine le_antisymm ?_ ?_
      · obtain ⟨Q, hQ, hQval⟩ := hleast.1
        have hsq : ‖L - Ψ * W‖ ^ 2 ≤ ‖L - Ψ * Q‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hWmin Q hQ) 2
        exact hsq.trans_eq hQval
      · exact hleast.2 ⟨W, hW, rfl⟩
    · intro heq V hV
      have hVge : ‖L - Ψ * W‖ ^ 2 ≤ ‖L - Ψ * V‖ ^ 2 := by
        rw [heq]
        exact hleast.2 ⟨V, hV, rfl⟩
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hVge
  refine ⟨Z0, ⟨hZ0_orth, (hmin_iff Z0 hZ0_orth).mpr (hZ0_sing.symm ▸ Set.mem_singleton Z0)⟩, ?_⟩
  rintro W ⟨hW_orth, hW_min⟩
  have hmem := (hmin_iff W hW_orth).mp hW_min
  rw [hZ0_sing, Set.mem_singleton_iff] at hmem
  exact hmem

/-- **SCDM guarantees under near-local max-volume QR (`§8.3`)**:
given orthonormal eigenstates `Ψ : Matrix (Fin n) (Fin N) ℝ` (`Ψᵀ * Ψ = 1`) and a
`γ`-near-local maximum volume partial QR factorization `F : PartialQR Ψᵀ N`, setting
`p(j) = F.colPerm.symm (headEmb j)` and `C = Ψ.submatrix p id`:
1. `Cᵀ = F.selectedCols` and `C.det ≠ 0`;
2. the Orthogonal Procrustes minimizer `Z` (`Zᵀ * Z = 1`) for `‖Ψ Cᵀ - Ψ Z‖_F` exists uniquely;
3. `F` satisfies leading/trailing singular-value bounds with `√(1 + 5γ²Nn)` and
   `InterpolativeBoundsQR F γ`;
4. when `1 ≤ N`, `1 / √(1 + γ² N (n - N)) ≤ σ_{N-1}(F.R₁₁) ≤ 1`. -/
theorem scdm_partialQR_properties {n N : ℕ} {Ψ : Matrix (Fin n) (Fin N) ℝ} (hΨ : Ψᵀ * Ψ = 1)
    (F : PartialQR Ψᵀ N) {γ : ℝ}
    (hmaxvol : IsNearLocalMaxVolSubmatrix Ψᵀ
      (nodeOfEmb (Function.Embedding.refl (Fin N))
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding)) γ) :
    let p : Fin N → Fin n := (headEmb F.hk_n).trans F.colPerm.symm.toEmbedding
    let C : Matrix (Fin N) (Fin N) ℝ := Ψ.submatrix p id
    Cᵀ = F.selectedCols ∧
      C.det ≠ 0 ∧
      (∃! Z : Matrix (Fin N) (Fin N) ℝ, Zᵀ * Z = 1 ∧
        ∀ W : Matrix (Fin N) (Fin N) ℝ, Wᵀ * W = 1 →
          scdmProcrustesObj Ψ C Z ≤ scdmProcrustesObj Ψ C W) ∧
      IsRankRevealerApprox Ψᵀ F.approx N
          (Real.sqrt (1 + 5 * γ ^ 2 * (N : ℝ) * (n : ℝ))) ∧
      InterpolativeBoundsQR F γ ∧
      (1 ≤ N →
        1 / Real.sqrt (1 + γ ^ 2 * (N : ℝ) * ((n - N : ℕ) : ℝ)) ≤
          Matrix.matrixSingularValue F.R11 (N - 1) ∧
        Matrix.matrixSingularValue F.R11 (N - 1) ≤ 1) := by
  intro p C
  have hQ1tQ1 : F.Q1ᵀ * F.Q1 = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using F.hQ1
  have hQ1_det : F.Q1.det ≠ 0 := by
    have hmul : F.Q1ᵀ.det * F.Q1.det = 1 := by rw [← Matrix.det_mul, hQ1tQ1, Matrix.det_one]
    intro h0
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  have hCT : Cᵀ = F.selectedCols := by
    ext i j
    rw [Matrix.transpose_apply, PartialQR.selectedCols_def, Matrix.submatrix_apply, id_eq,
      mul_permMatrix_apply]
    rfl
  have hdet : C.det ≠ 0 := by
    rw [← Matrix.det_transpose C, hCT, F.selectedCols_eq, Matrix.det_mul]
    exact mul_ne_zero hQ1_det F.hR11_det.ne_zero
  have huniq := scdm_procrustes_unique_of_det_ne_zero hΨ hdet
  obtain ⟨hRR, hinterp⟩ := sufficientQRnear F hmaxvol
  obtain ⟨hp, _, hnorm_eq, hnorm_le⟩ := srrqr_qdeim_inv_bound hΨ F hmaxvol
  refine ⟨hCT, hdet, huniq, hRR, hinterp, fun hN ↦ ⟨?_, ?_⟩⟩
  · have hRinv_le : l2OpNorm F.R11⁻¹ ≤ Real.sqrt (1 + γ ^ 2 * (N : ℝ) * ((n - N : ℕ) : ℝ)) := by
      simpa only [hnorm_eq] using hnorm_le
    rw [l2OpNorm_inv_eq_inv_last_sv hN F.hR11_det] at hRinv_le
    have hsv_pos : 0 < Matrix.matrixSingularValue F.R11 (N - 1) :=
      matrixSingularValue_last_pos_of_isUnit hN F.hR11_det
    exact (one_div_le hsv_pos (by positivity)).mp hRinv_le
  · have hΨ_norm : l2OpNorm Ψ ≤ 1 := by
      have hsq : l2OpNorm Ψ ^ 2 ≤ 1 := by
        calc l2OpNorm Ψ ^ 2
            = (open scoped Matrix.Norms.L2Operator in ‖Ψ‖ * ‖Ψ‖) := by
              rw [l2OpNorm_eq_l2_opNorm, sq]
          _ = (open scoped Matrix.Norms.L2Operator in ‖Ψᴴ * Ψ‖) := by
              open scoped Matrix.Norms.L2Operator in
              exact (Matrix.l2_opNorm_conjTranspose_mul_self Ψ).symm
          _ = l2OpNorm (1 : Matrix (Fin N) (Fin N) ℝ) := by
              rw [Matrix.conjTranspose_eq_transpose_of_trivial, hΨ, ← l2OpNorm_eq_l2_opNorm]
          _ ≤ 1 := l2OpNorm_one_le
      nlinarith [l2OpNorm_nonneg Ψ]
    have hsub : F.selectedCols = Ψᵀ.submatrix id p := by
      rw [← hCT]
      ext i j
      rfl
    have hsv_anti : Matrix.matrixSingularValue Ψᵀ (N - 1) ≤ Matrix.matrixSingularValue Ψᵀ 0 := by
      rw [Matrix.matrixSingularValue_eq_singularValues,
        Matrix.matrixSingularValue_eq_singularValues]
      exact (Matrix.toEuclideanLin Ψᵀ).singularValues_antitone (Nat.zero_le _)
    calc Matrix.matrixSingularValue F.R11 (N - 1)
        = Matrix.matrixSingularValue (F.Q1 * F.R11) (N - 1) :=
          (matrixSingularValue_isUnitaryCols_mul F.hQ1 F.R11 (N - 1)).symm
      _ = Matrix.matrixSingularValue F.selectedCols (N - 1) := by rw [← F.selectedCols_eq]
      _ = Matrix.matrixSingularValue (Ψᵀ.submatrix id p) (N - 1) := by rw [hsub]
      _ ≤ Matrix.matrixSingularValue Ψᵀ (N - 1) :=
          Matrix.matrixSingularValue_submatrix_cols_le Ψᵀ hp (N - 1)
      _ ≤ Matrix.matrixSingularValue Ψᵀ 0 := hsv_anti
      _ = l2OpNorm Ψ := by rw [← l2OpNorm_eq_matrixSingularValue_zero, l2OpNorm_transpose]
      _ ≤ 1 := hΨ_norm

end QuantumChemistrySCDM

end Papers.arxiv_2405_04330
