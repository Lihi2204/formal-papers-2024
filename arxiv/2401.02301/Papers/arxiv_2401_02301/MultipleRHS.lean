module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adelina Bärligea, Philipp Hochstaffl, Franz
   Schreier, "A Generalized Variable Projection Algorithm for Least Squares Problems in
   Atmospheric Remote Sensing", arXiv:2401.02301 (v1), https://arxiv.org/abs/2401.02301, DOI:
   https://doi.org/10.3390/math11132839. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02301.SingleRHS
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Data.Matrix.Block
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Multiple-RHS and Generalized Varying-Size Variable Projection Reduction

Formalizes the multiple right-hand side (MRHS) separable nonlinear least squares formulations
(naive block-diagonal formulation, Golub–LeVeque orthogonal-projector reduction, and Kaufman QR
reduction) for equal-size datasets in Section 2.2, together with the generalized varying-size,
varying-model MRHS reduction, Fréchet derivative, and partial derivative columns in Sections 2.3
and 3.2 of Bärligea, Hochstaffl, and Schreier (`arXiv:2401.02301v1`).

## Main declarations

- `Papers.«arxiv-2401.02301».mrhsFrobeniusObj`,
  `Papers.«arxiv-2401.02301».mrhsFrobeniusObj_eq_sum_col_norm_sq`: Frobenius matrix residual
  objective `‖Y - Φ(α) B‖_F²` and its columnwise sum-of-squares expansion.
- `Papers.«arxiv-2401.02301».naiveBlockMatrix`,
  `Papers.«arxiv-2401.02301».naiveObj_eq_mrhsFrobeniusObj`: block-diagonal design matrix `G(α)`
  and equivalence between the naive stacked problem and `‖Y - Φ(α) B‖_F²`.
- `Papers.«arxiv-2401.02301».golubLeVequeResidual`,
  `Papers.«arxiv-2401.02301».golubLeVeque_frobenius_eq_norm_sq`,
  `Papers.«arxiv-2401.02301».kaufman_mrhs_frobenius_eq`: Golub–LeVeque reduced residual `z(α)`,
  equivalence `‖P_{Φ(α)}^⊥ Y‖_F² = ‖z(α)‖₂²`, and Kaufman's QR Frobenius identity
  `‖Q₂(α)ᵀ Y‖_F² = ‖P_{Φ(α)}^⊥ Y‖_F²`.
- `Papers.«arxiv-2401.02301».genNaiveBlockLin`, `Papers.«arxiv-2401.02301».genVpOptimalLinear`,
  `Papers.«arxiv-2401.02301».genVpResidual`,
  `Papers.«arxiv-2401.02301».genVpResidual_norm_sq_eq`,
  `Papers.«arxiv-2401.02301».genMrhs_norm_sq_eq_vp_add`,
  `Papers.«arxiv-2401.02301».genVp_globalMinimizer_iff`,
  `Papers.«arxiv-2401.02301».genKaufmanResidual`, `Papers.«arxiv-2401.02301».genKaufman_norm_sq_eq`:
  generalized varying-size, varying-model MRHS reduction and Kaufman QR equivalence.
- `Papers.«arxiv-2401.02301».genVpResidualFDeriv`,
  `Papers.«arxiv-2401.02301».hasFDerivAt_genVpResidual`,
  `Papers.«arxiv-2401.02301».genVpResidual_partial_eq`: Fréchet differentiability and partial
  derivative columns of the generalized residual vector `z(α)`.

## Source correspondence

Anchored to `reference.tex` (`arXiv:2401.02301v1`):
- `subsec:Golub_leVeque Approach`, `eq:THmatrixMINforMRHS`: `mrhsFrobeniusObj`,
  `mrhsFrobeniusObj_eq_sum_col_norm_sq`.
- `ssec:NAIVE`, `eq:THzeromatrix`, `eq:THnaiveproblem`: `naiveBlockMatrix`, `stackCols`,
  `naiveObj_eq_mrhsFrobeniusObj`.
- `ssec:GOLUB`, `eq:THreducedProblemMATRIX`, `eq:THz(a)`: `golubLeVequeResidual`,
  `golubLeVeque_frobenius_eq_norm_sq`, `mrhsFrobeniusObj_eq_golubLeVeque_add`,
  `mrhs_globalMinimizer_iff`.
- `ssec:KAUFMAN`: `kaufman_mrhs_frobenius_eq`.
- `subsec:Extentions to GL`, `subsec:ModificationsforMRHS`, `eq:THz(a)NEW`, `eq:THdz(a)/dalnew`,
  `eq:ALfinalbetas`: `genNaiveBlockLin`, `genVpOptimalLinear`, `genVpResidual`,
  `genVpResidual_norm_sq_eq`, `genMrhs_norm_sq_eq_vp_add`, `genVp_globalMinimizer_iff`,
  `genKaufmanResidual`, `genKaufman_norm_sq_eq`, `hasFDerivAt_genVpResidual`,
  `genVpResidual_partial_eq`.
-/

namespace Papers.arxiv_2401_02301

open Matrix

attribute [local instance] RCLike.toStarOrderedRing

@[expose] public section

/-! ### Column Extraction, Vectorization, and Frobenius Norm Identities -/

/-- The `k`-th column of a matrix `A ∈ ℝ^{m × s}` viewed as a vector in `ℝ^m`. -/
def colVec {m s : ℕ} (A : Matrix (Fin m) (Fin s) ℝ) (k : Fin s) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ A i k)

@[simp]
theorem colVec_apply {m s : ℕ} (A : Matrix (Fin m) (Fin s) ℝ) (k : Fin s) (i : Fin m) :
    colVec A k i = A i k :=
  rfl

theorem colVec_sub {m s : ℕ} (A B : Matrix (Fin m) (Fin s) ℝ) (k : Fin s) :
    colVec (A - B) k = colVec A k - colVec B k :=
  rfl

theorem colVec_mul {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin s) ℝ) (k : Fin s) :
    colVec (A * B) k = A.toEuclideanLin (colVec B k) := by
  ext i
  rw [toEuclideanLin_apply_eq]
  simp [colVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Vectorization (column-stacking) `ỹ ∈ ℝ^{m × s}` of a matrix `Y ∈ ℝ^{m × s}`
(`eq:THnaiveproblem`). -/
def stackCols {m s : ℕ} (Y : Matrix (Fin m) (Fin s) ℝ) :
    EuclideanSpace ℝ (Fin m × Fin s) :=
  WithLp.toLp 2 (fun ik : Fin m × Fin s ↦ Y ik.1 ik.2)

@[simp]
theorem stackCols_apply {m s : ℕ} (Y : Matrix (Fin m) (Fin s) ℝ) (ik : Fin m × Fin s) :
    stackCols Y ik = Y ik.1 ik.2 :=
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of `A ∈ ℝ^{m × s}` as the sum of squared Euclidean norms of its
columns. -/
theorem frobenius_norm_sq_eq_sum_colVec {m s : ℕ} (A : Matrix (Fin m) (Fin s) ℝ) :
    ‖A‖ ^ 2 = ∑ k : Fin s, ‖colVec A k‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [colVec, Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of `A ∈ ℝ^{m × s}` as the squared Euclidean norm of its stacked
column vector `stackCols A`. -/
theorem frobenius_norm_sq_eq_norm_stackCols_sq {m s : ℕ} (A : Matrix (Fin m) (Fin s) ℝ) :
    ‖A‖ ^ 2 = ‖stackCols A‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity),
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp [stackCols, Real.norm_eq_abs, sq_abs]

/-! ### Equal-Size Multiple Right-Hand Sides (Section 2.2) -/

open scoped Matrix.Norms.Frobenius in
/-- Matrix Frobenius objective `‖Y - Φ(α) B‖_F²` for `s` equal-size right-hand sides
(`eq:THmatrixMINforMRHS`). -/
noncomputable def mrhsFrobeniusObj {p m n s : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin s) ℝ) (α : EuclideanSpace ℝ (Fin p))
    (B : Matrix (Fin n) (Fin s) ℝ) : ℝ :=
  ‖Y - Φ α * B‖ ^ 2

/-- Columnwise expansion of the matrix Frobenius objective into the sum of squared Euclidean
residual norms across the `s` right-hand sides (`eq:THmatrixMINforMRHS`). -/
theorem mrhsFrobeniusObj_eq_sum_col_norm_sq {p m n s : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin s) ℝ) (α : EuclideanSpace ℝ (Fin p))
    (B : Matrix (Fin n) (Fin s) ℝ) :
    mrhsFrobeniusObj Φ Y α B =
      ∑ k : Fin s, ‖colVec Y k - (Φ α).toEuclideanLin (colVec B k)‖ ^ 2 := by
  rw [mrhsFrobeniusObj, frobenius_norm_sq_eq_sum_colVec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [colVec_sub, colVec_mul]

/-- Block-diagonal design matrix `G(α) = diag(Φ(α), …, Φ(α)) ∈ ℝ^{(m × s) × (n × s)}` for the
naive multiple-RHS reformulation (`eq:THzeromatrix`). -/
def naiveBlockMatrix {p m n : ℕ} (s : ℕ)
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin m × Fin s) (Fin n × Fin s) ℝ :=
  Matrix.blockDiagonal (fun _ : Fin s ↦ Φ α)

@[simp]
theorem naiveBlockMatrix_apply {p m n : ℕ} (s : ℕ)
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin p)) (ik : Fin m × Fin s) (jk : Fin n × Fin s) :
    naiveBlockMatrix s Φ α ik jk = if ik.2 = jk.2 then Φ α ik.1 jk.1 else 0 :=
  Matrix.blockDiagonal_apply _ ik jk

/-- Action of the block-diagonal matrix `G(α)` on the vectorized linear parameter matrix `B`. -/
theorem naiveBlockMatrix_toEuclideanLin_stackCols {p m n s : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin p)) (B : Matrix (Fin n) (Fin s) ℝ) :
    (naiveBlockMatrix s Φ α).toEuclideanLin (stackCols B) = stackCols (Φ α * B) := by
  ext ⟨i, k⟩
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    naiveBlockMatrix_apply, Matrix.mul_apply]

/-- Equivalence between the naive stacked vectorial objective `‖ỹ - G(α) β̃‖₂²` and the matrix
Frobenius objective `‖Y - Φ(α) B‖_F²` (`eq:THnaiveproblem`). -/
theorem naiveObj_eq_mrhsFrobeniusObj {p m n s : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin s) ℝ) (α : EuclideanSpace ℝ (Fin p))
    (B : Matrix (Fin n) (Fin s) ℝ) :
    ‖stackCols Y - (naiveBlockMatrix s Φ α).toEuclideanLin (stackCols B)‖ ^ 2 =
      mrhsFrobeniusObj Φ Y α B := by
  rw [naiveBlockMatrix_toEuclideanLin_stackCols, mrhsFrobeniusObj,
    frobenius_norm_sq_eq_norm_stackCols_sq]
  rfl

/-- Golub–LeVeque stacked orthogonal-complement residual vector
`z(α) = (P_{Φ(α)}^⊥ y_1, …, P_{Φ(α)}^⊥ y_s)` (`eq:THz(a)`). -/
noncomputable def golubLeVequeResidual {p m n s : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin s) ℝ) (α : EuclideanSpace ℝ (Fin p)) :
    PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2 (fun k : Fin s ↦ (orthProjPerp (Φ α)).toEuclideanLin (colVec Y k))

@[simp]
theorem golubLeVequeResidual_apply {p m n s : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin s) ℝ) (α : EuclideanSpace ℝ (Fin p)) (k : Fin s) :
    golubLeVequeResidual Φ Y α k = (orthProjPerp (Φ α)).toEuclideanLin (colVec Y k) :=
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Equivalence between the squared Frobenius norm `‖P_{Φ(α)}^⊥ Y‖_F²` and the squared Euclidean
norm `‖z(α)‖₂²` of the Golub–LeVeque residual vector (`eq:THreducedProblemMATRIX`,
`eq:THz(a)`). -/
theorem golubLeVeque_frobenius_eq_norm_sq {p m n s : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin s) ℝ) (α : EuclideanSpace ℝ (Fin p)) :
    ‖orthProjPerp (Φ α) * Y‖ ^ 2 = ‖golubLeVequeResidual Φ Y α‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_colVec, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [colVec_mul, golubLeVequeResidual_apply]

/-- Optimal linear parameter matrix `B̂(α) = Φ(α)† Y ∈ ℝ^{n × s}` for equal-size MRHS. -/
noncomputable def mrhsOptimalLinearMatrix {p m n s : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin s) ℝ) (α : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin n) (Fin s) ℝ :=
  (Φ α).pinv * Y

theorem colVec_mrhsOptimalLinearMatrix {p m n s : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin s) ℝ) (α : EuclideanSpace ℝ (Fin p)) (k : Fin s) :
    colVec (mrhsOptimalLinearMatrix Φ Y α) k = vpOptimalLinear Φ (colVec Y k) α :=
  colVec_mul (Φ α).pinv Y k

open scoped Matrix.Norms.Frobenius in
/-- Orthogonal decomposition of the matrix Frobenius objective into the Golub–LeVeque reduced
objective `‖P_{Φ(α)}^⊥ Y‖_F²` and the linear optimality defect (`ssec:GOLUB`). -/
theorem mrhsFrobeniusObj_eq_golubLeVeque_add {p m n s : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin s) ℝ) (α : EuclideanSpace ℝ (Fin p))
    (B : Matrix (Fin n) (Fin s) ℝ) :
    mrhsFrobeniusObj Φ Y α B =
      ‖orthProjPerp (Φ α) * Y‖ ^ 2 + ‖Φ α * (B - mrhsOptimalLinearMatrix Φ Y α)‖ ^ 2 := by
  rw [mrhsFrobeniusObj_eq_sum_col_norm_sq, frobenius_norm_sq_eq_sum_colVec,
    frobenius_norm_sq_eq_sum_colVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_sub_eq_vpFunctional_add Φ (colVec Y k) α (colVec B k), colVec_mul,
    colVec_mul, colVec_sub, colVec_mrhsOptimalLinearMatrix]
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Global optimality equivalence for the equal-size Golub–LeVeque reduction
(`eq:THmatrixMINforMRHS` and `eq:THreducedProblemMATRIX`). -/
theorem mrhs_globalMinimizer_iff {p m n s : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin s) ℝ) (α₀ : EuclideanSpace ℝ (Fin p)) :
    (∀ α : EuclideanSpace ℝ (Fin p),
        ‖orthProjPerp (Φ α₀) * Y‖ ^ 2 ≤ ‖orthProjPerp (Φ α) * Y‖ ^ 2) ↔
      (∀ (α : EuclideanSpace ℝ (Fin p)) (B : Matrix (Fin n) (Fin s) ℝ),
        mrhsFrobeniusObj Φ Y α₀ (mrhsOptimalLinearMatrix Φ Y α₀) ≤
          mrhsFrobeniusObj Φ Y α B) := by
  have hval : ∀ α, mrhsFrobeniusObj Φ Y α (mrhsOptimalLinearMatrix Φ Y α) =
      ‖orthProjPerp (Φ α) * Y‖ ^ 2 := by
    intro α
    rw [mrhsFrobeniusObj_eq_golubLeVeque_add, sub_self, Matrix.mul_zero, norm_zero]
    ring
  simp_rw [hval]
  constructor
  · intro hmin α B
    rw [mrhsFrobeniusObj_eq_golubLeVeque_add]
    exact (hmin α).trans (le_add_of_nonneg_right (sq_nonneg _))
  · intro hjoint α
    simpa [hval] using hjoint α (mrhsOptimalLinearMatrix Φ Y α)

open scoped Matrix.Norms.Frobenius in
/-- Kaufman's QR Frobenius identity `‖Q₂(α)ᵀ Y‖_F² = ‖P_{Φ(α)}^⊥ Y‖_F²` for equal-size MRHS
(`ssec:KAUFMAN`). -/
theorem kaufman_mrhs_frobenius_eq {p m n r s : ℕ}
    {Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin r) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ}
    (Y : Matrix (Fin m) (Fin s) ℝ) (α : EuclideanSpace ℝ (Fin p))
    (h : IsThinQR (Φ α) Q₁ Q₂ R₁) :
    ‖Q₂ᵀ * Y‖ ^ 2 = ‖orthProjPerp (Φ α) * Y‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_colVec, frobenius_norm_sq_eq_sum_colVec]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [colVec_mul, colVec_mul]
  exact (h.vpFunctional_eq (colVec Y _) α).symm

/-! ### Generalized Varying-Size, Varying-Model MRHS (Sections 2.3 and 3.2) -/

/-- Block-diagonal linear operator `G(α)` mapping per-dataset linear parameters
`β = (β_k)_{k ∈ ι}` to the stacked model prediction `(Φ_k(α) β_k)_{k ∈ ι}`
(`subsec:ModificationsforMRHS`). -/
noncomputable def genNaiveBlockLin {ι : Type*} {p n : ℕ} {m : ι → ℕ}
    (Φ : ∀ k : ι, EuclideanSpace ℝ (Fin p) → Matrix (Fin (m k)) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin p)) :
    (ι → EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
      PiLp 2 (fun k : ι ↦ EuclideanSpace ℝ (Fin (m k))) where
  toFun β := WithLp.toLp 2 (fun k ↦ (Φ k α).toEuclideanLin (β k))
  map_add' β₁ β₂ := by
    ext k
    simp [map_add]
  map_smul' c β := by
    ext k
    simp [map_smul]

@[simp]
theorem genNaiveBlockLin_apply {ι : Type*} {p n : ℕ} {m : ι → ℕ}
    (Φ : ∀ k : ι, EuclideanSpace ℝ (Fin p) → Matrix (Fin (m k)) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin p)) (β : ι → EuclideanSpace ℝ (Fin n)) (k : ι) :
    genNaiveBlockLin Φ α β k = (Φ k α).toEuclideanLin (β k) :=
  rfl

/-- Per-dataset optimal linear parameter vector `β̂_k(α) = Φ_k(α)† y_k` (`eq:ALfinalbetas`). -/
noncomputable def genVpOptimalLinear {ι : Type*} {p n : ℕ} {m : ι → ℕ}
    (Φ : ∀ k : ι, EuclideanSpace ℝ (Fin p) → Matrix (Fin (m k)) (Fin n) ℝ)
    (y : ∀ k : ι, EuclideanSpace ℝ (Fin (m k)))
    (α : EuclideanSpace ℝ (Fin p)) (k : ι) :
    EuclideanSpace ℝ (Fin n) :=
  (Φ k α).pinv.toEuclideanLin (y k)

@[simp]
theorem genVpOptimalLinear_apply {ι : Type*} {p n : ℕ} {m : ι → ℕ}
    (Φ : ∀ k : ι, EuclideanSpace ℝ (Fin p) → Matrix (Fin (m k)) (Fin n) ℝ)
    (y : ∀ k : ι, EuclideanSpace ℝ (Fin (m k)))
    (α : EuclideanSpace ℝ (Fin p)) (k : ι) :
    genVpOptimalLinear Φ y α k = vpOptimalLinear (Φ k) (y k) α :=
  rfl

/-- Generalized stacked orthogonal-complement residual vector
`z(α) = (P_{Φ_k(α)}^⊥ y_k)_{k ∈ ι}` for varying dataset sizes `m_k` and models `Φ_k`
(`eq:THz(a)NEW`). -/
noncomputable def genVpResidual {ι : Type*} {p n : ℕ} {m : ι → ℕ}
    (Φ : ∀ k : ι, EuclideanSpace ℝ (Fin p) → Matrix (Fin (m k)) (Fin n) ℝ)
    (y : ∀ k : ι, EuclideanSpace ℝ (Fin (m k)))
    (α : EuclideanSpace ℝ (Fin p)) :
    PiLp 2 (fun k : ι ↦ EuclideanSpace ℝ (Fin (m k))) :=
  WithLp.toLp 2 (fun k ↦ (orthProjPerp (Φ k α)).toEuclideanLin (y k))

@[simp]
theorem genVpResidual_apply {ι : Type*} {p n : ℕ} {m : ι → ℕ}
    (Φ : ∀ k : ι, EuclideanSpace ℝ (Fin p) → Matrix (Fin (m k)) (Fin n) ℝ)
    (y : ∀ k : ι, EuclideanSpace ℝ (Fin (m k)))
    (α : EuclideanSpace ℝ (Fin p)) (k : ι) :
    genVpResidual Φ y α k = (orthProjPerp (Φ k α)).toEuclideanLin (y k) :=
  rfl

/-- Expansion of the squared generalized residual norm `‖z(α)‖₂²` as the sum of individual
variable projection functionals (`eq:THz(a)NEW`, `subsec:ModificationsforMRHS`). -/
theorem genVpResidual_norm_sq_eq {ι : Type*} [Fintype ι] {p n : ℕ} {m : ι → ℕ}
    (Φ : ∀ k : ι, EuclideanSpace ℝ (Fin p) → Matrix (Fin (m k)) (Fin n) ℝ)
    (y : ∀ k : ι, EuclideanSpace ℝ (Fin (m k)))
    (α : EuclideanSpace ℝ (Fin p)) :
    ‖genVpResidual Φ y α‖ ^ 2 = ∑ k : ι, vpFunctional (Φ k) (y k) α := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- Orthogonal decomposition of the generalized varying-size, varying-model separable least
squares objective into `‖z(α)‖₂²` and the per-dataset linear optimality defects
(`subsec:Extentions to GL`, `subsec:ModificationsforMRHS`). -/
theorem genMrhs_norm_sq_eq_vp_add {ι : Type*} [Fintype ι] {p n : ℕ} {m : ι → ℕ}
    (Φ : ∀ k : ι, EuclideanSpace ℝ (Fin p) → Matrix (Fin (m k)) (Fin n) ℝ)
    (y : ∀ k : ι, EuclideanSpace ℝ (Fin (m k)))
    (α : EuclideanSpace ℝ (Fin p)) (β : ι → EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 y - genNaiveBlockLin Φ α β‖ ^ 2 =
      ‖genVpResidual Φ y α‖ ^ 2 +
        ∑ k : ι, ‖(Φ k α).toEuclideanLin (β k - genVpOptimalLinear Φ y α k)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, genVpResidual_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  exact norm_sub_eq_vpFunctional_add (Φ _) (y _) α (β _)

/-- Global minimizer equivalence for the generalized varying-size, varying-model variable
projection reduction (`subsec:ModificationsforMRHS`, `eq:ALfinalbetas`). -/
theorem genVp_globalMinimizer_iff {ι : Type*} [Fintype ι] {p n : ℕ} {m : ι → ℕ}
    (Φ : ∀ k : ι, EuclideanSpace ℝ (Fin p) → Matrix (Fin (m k)) (Fin n) ℝ)
    (y : ∀ k : ι, EuclideanSpace ℝ (Fin (m k)))
    (α₀ : EuclideanSpace ℝ (Fin p)) :
    (∀ α, ‖genVpResidual Φ y α₀‖ ^ 2 ≤ ‖genVpResidual Φ y α‖ ^ 2) ↔
      (∀ α β,
        ‖WithLp.toLp 2 y - genNaiveBlockLin Φ α₀ (genVpOptimalLinear Φ y α₀)‖ ^ 2 ≤
          ‖WithLp.toLp 2 y - genNaiveBlockLin Φ α β‖ ^ 2) := by
  have hval : ∀ α,
      ‖WithLp.toLp 2 y - genNaiveBlockLin Φ α (genVpOptimalLinear Φ y α)‖ ^ 2 =
        ‖genVpResidual Φ y α‖ ^ 2 := by
    intro α
    rw [genMrhs_norm_sq_eq_vp_add]
    simp
  simp_rw [hval]
  constructor
  · intro hmin α β
    rw [genMrhs_norm_sq_eq_vp_add]
    exact (hmin α).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · intro hjoint α
    simpa [hval] using hjoint α (genVpOptimalLinear Φ y α)

/-- Generalized Kaufman QR residual vector `(Q_{2,k}(α)ᵀ y_k)_{k ∈ ι}` for varying dataset sizes
`m_k` (`subsec:ModificationsforMRHS`). -/
noncomputable def genKaufmanResidual {ι : Type*} {m r : ι → ℕ}
    (Q₂ : ∀ k : ι, Matrix (Fin (m k)) (Fin (r k)) ℝ)
    (y : ∀ k : ι, EuclideanSpace ℝ (Fin (m k))) :
    PiLp 2 (fun k : ι ↦ EuclideanSpace ℝ (Fin (r k))) :=
  WithLp.toLp 2 (fun k ↦ (Q₂ k)ᵀ.toEuclideanLin (y k))

@[simp]
theorem genKaufmanResidual_apply {ι : Type*} {m r : ι → ℕ}
    (Q₂ : ∀ k : ι, Matrix (Fin (m k)) (Fin (r k)) ℝ)
    (y : ∀ k : ι, EuclideanSpace ℝ (Fin (m k))) (k : ι) :
    genKaufmanResidual Q₂ y k = (Q₂ k)ᵀ.toEuclideanLin (y k) :=
  rfl

/-- Equivalence between the squared Euclidean norms of the generalized Kaufman QR residual and
the generalized Golub–LeVeque residual (`subsec:ModificationsforMRHS`). -/
theorem genKaufman_norm_sq_eq {ι : Type*} [Fintype ι] {p n : ℕ} {m r : ι → ℕ}
    {Φ : ∀ k : ι, EuclideanSpace ℝ (Fin p) → Matrix (Fin (m k)) (Fin n) ℝ}
    {Q₁ : ∀ k : ι, Matrix (Fin (m k)) (Fin n) ℝ}
    {Q₂ : ∀ k : ι, Matrix (Fin (m k)) (Fin (r k)) ℝ}
    {R₁ : ι → Matrix (Fin n) (Fin n) ℝ}
    (y : ∀ k : ι, EuclideanSpace ℝ (Fin (m k)))
    (α : EuclideanSpace ℝ (Fin p))
    (h : ∀ k : ι, IsThinQR (Φ k α) (Q₁ k) (Q₂ k) (R₁ k)) :
    ‖genKaufmanResidual Q₂ y‖ ^ 2 = ‖genVpResidual Φ y α‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, genVpResidual_norm_sq_eq]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  exact ((h _).vpFunctional_eq (y _) α).symm

/-! ### Differentiability and Partial Derivatives of `genVpResidual` (`eq:THdz(a)/dalnew`) -/

/-- Fréchet derivative of the generalized multiple-RHS residual vector `z(α)` at `α`, assembled
from the Fréchet derivatives of the per-dataset orthogonal-complement projectors
`P_{Φ_k(α)}^⊥` (`eq:THdz(a)/dalnew`). -/
noncomputable def genVpResidualFDeriv {ι : Type*} {p n : ℕ} {m : ι → ℕ}
    (Φ : ∀ k : ι, EuclideanSpace ℝ (Fin p) → Matrix (Fin (m k)) (Fin n) ℝ)
    (y : ∀ k : ι, EuclideanSpace ℝ (Fin (m k)))
    (α : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] PiLp 2 (fun k : ι ↦ EuclideanSpace ℝ (Fin (m k))) :=
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun k : ι ↦ EuclideanSpace ℝ (Fin (m k)))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k ↦
      (LinearMap.toContinuousLinearMap
        { toFun := fun A : Matrix (Fin (m k)) (Fin (m k)) ℝ ↦ A.toEuclideanLin (y k)
          map_add' := fun A B ↦ by simp [map_add]
          map_smul' := fun c A ↦ by simp [map_smul] }).comp
        (fderiv ℝ (fun x ↦ orthProjPerp (Φ k x)) α))

private theorem hasFDerivAt_clm_comp {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    {f : E → F} {f' : E →L[𝕜] F} {x : E}
    (L : F →L[𝕜] G) (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun z ↦ L (f z)) (L.comp f') x := by
  rw [hasFDerivAt_iff_isLittleOTVS]
  refine (L.isBigOTVS_fun_comp.trans_isLittleOTVS hf.isLittleOTVS).congr_left fun x' ↦ ?_
  simp [map_sub]

/-- Fréchet differentiability of `genVpResidual Φ y` at `α` when each projector map
`x ↦ P_{Φ_k(x)}^⊥` is differentiable at `α` (`eq:THdz(a)/dalnew`). -/
theorem hasFDerivAt_genVpResidual {ι : Type*} [Finite ι] {p n : ℕ} {m : ι → ℕ}
    (Φ : ∀ k : ι, EuclideanSpace ℝ (Fin p) → Matrix (Fin (m k)) (Fin n) ℝ)
    (y : ∀ k : ι, EuclideanSpace ℝ (Fin (m k)))
    (α : EuclideanSpace ℝ (Fin p))
    (hΦ : ∀ k : ι, DifferentiableAt ℝ (fun x ↦ orthProjPerp (Φ k x)) α) :
    HasFDerivAt (genVpResidual Φ y) (genVpResidualFDeriv Φ y α) α := by
  let _ := Fintype.ofFinite ι
  have hpi := hasFDerivAt_pi.mpr fun k ↦ hasFDerivAt_clm_comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun A : Matrix (Fin (m k)) (Fin (m k)) ℝ ↦ A.toEuclideanLin (y k)
        map_add' := fun A B ↦ by simp [map_add]
        map_smul' := fun c A ↦ by simp [map_smul] })
    (hΦ k).hasFDerivAt
  exact hasFDerivAt_clm_comp
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun k : ι ↦ EuclideanSpace ℝ (Fin (m k)))).symm.toContinuousLinearMap hpi

/-- The `l`-th partial derivative column `∂z(α)/∂α_l` of the generalized residual vector
(`eq:THdz(a)/dalnew`, evaluated in the repaired ambient space
`PiLp 2 (fun k : ι ↦ EuclideanSpace ℝ (Fin (m k)))`). -/
theorem genVpResidual_partial_eq {ι : Type*} {p n : ℕ} {m : ι → ℕ}
    (Φ : ∀ k : ι, EuclideanSpace ℝ (Fin p) → Matrix (Fin (m k)) (Fin n) ℝ)
    (y : ∀ k : ι, EuclideanSpace ℝ (Fin (m k)))
    (α : EuclideanSpace ℝ (Fin p)) (l : Fin p) :
    genVpResidualFDeriv Φ y α (EuclideanSpace.single l 1) =
      WithLp.toLp 2 (fun k ↦
        (fderiv ℝ (fun x ↦ orthProjPerp (Φ k x)) α
          (EuclideanSpace.single l 1)).toEuclideanLin (y k)) :=
  rfl

/-- Evaluation of `fderiv ℝ (genVpResidual Φ y) α` along the `l`-th coordinate basis vector
under per-dataset differentiability (`eq:THdz(a)/dalnew`). -/
theorem fderiv_genVpResidual_partial_eq {ι : Type*} [Finite ι] {p n : ℕ} {m : ι → ℕ}
    (Φ : ∀ k : ι, EuclideanSpace ℝ (Fin p) → Matrix (Fin (m k)) (Fin n) ℝ)
    (y : ∀ k : ι, EuclideanSpace ℝ (Fin (m k)))
    (α : EuclideanSpace ℝ (Fin p))
    (hΦ : ∀ k : ι, DifferentiableAt ℝ (fun x ↦ orthProjPerp (Φ k x)) α)
    (l : Fin p) :
    fderiv ℝ (genVpResidual Φ y) α (EuclideanSpace.single l 1) =
      WithLp.toLp 2 (fun k ↦
        (fderiv ℝ (fun x ↦ orthProjPerp (Φ k x)) α
          (EuclideanSpace.single l 1)).toEuclideanLin (y k)) := by
  let _ := Fintype.ofFinite ι
  rw [(hasFDerivAt_genVpResidual Φ y α hΦ).fderiv, genVpResidual_partial_eq]

end

end Papers.arxiv_2401_02301
