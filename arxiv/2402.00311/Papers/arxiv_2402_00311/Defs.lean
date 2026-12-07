module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yinjun Wang, Haixiang Lan, and Yinyu Ye, "A Tuning-Free Primal-Dual Splitting Algorithm for
Large-Scale Semidefinite Programming", arXiv:2402.00311, https://arxiv.org/abs/2402.00311.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Optimization.Conic.CuttingPlane
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.MonotoneOperator.NonstationaryDRS

/-!
# Standard-Form SDP Setup, KKT Conditions, and Generic Adaptive PDHG

Core definitions and foundational bridges for Wang, Lan, and Ye,
*A Tuning-Free Primal-Dual Splitting Algorithm for Large-Scale Semidefinite Programming*
(`arXiv:2402.00311`, Section 2.1–2.2 and Section 3.1):

1. **Linear constraint map and adjoint**: `sdpForwardOp A` ($\mathcal{A}(X)_i = \langle A_i, X
   \rangle_F$), `sdpAdjointOp A` ($\mathcal{A}^T(y) = \sum_i y_i A_i$), adjoint duality, Gram
   matrix `sdpGramMatrix A`, operator-norm squared `sdpOpNormSq A`, and exact identifications with
   $\lVert \mathcal{A}^T \mathcal{A} \rVert_{\mathrm{op}}$, $\lambda_{\max}(\mathcal{A}
   \mathcal{A}^T)$, and $\lambda_{\max}(\mathcal{A}^T \mathcal{A})$.
2. **Standard-form SDP, nonsmooth reformulation, and KKT optimality**: `sdpObj`, `sdpPrimalSet`,
   `sdpAffineSet`, `sdpNonsmoothObj`, primal equivalence with `Matrix.IsSdpPrimalFeasible`,
   `IsSdpKktPair`, `IsSdpSubdiffKkt`, equivalence `isSdpSubdiffKkt_iff_exists_isSdpKktPair`, and
   duality-gap optimality certification.
3. **Generic Adaptive PDHG (Algorithm 1) and stopping residuals**: `pdhgStep`, `pdhgSeq`,
   `pdhgPrimalResidual`, `pdhgDualResidual`, subdifferential membership of residuals, and
   exact zero-residual equivalence with `IsSdpKktPair`.

## Main declarations

Unless prefixed by a root namespace, declarations live in namespace `Papers.arxiv_2402_00311`:

- `sdpForwardOp`, `sdpAdjointOp`, `inner_sdpForwardOp_eq_inner_sdpAdjointOp`,
  `adjoint_sdpForwardOp`, `sdpGramMatrix`, `sdpSelfAdjointGram`, `sdpOpNormSq`,
  `opNorm_sdpSelfAdjointGram`, `sdpOpNormSq_eq_eigenvalues₀_zero`,
  `sdpOpNormSq_eq_symmEigenvalues_zero`.
- `sdpObj`, `sdpPrimalSet`, `sdpAffineSet`, `sdpNonsmoothObj`, `IsSdpKktPair`,
  `IsSdpSubdiffKkt`, `isSdpSubdiffKkt_iff_exists_isSdpKktPair`, `IsSdpKktPair.isMinOn_sdpObj`.
- `pdhgStep`, `pdhgSeq`, `pdhgPrimalResidual`, `pdhgDualResidual`,
  `pdhgPrimalResidual_mem_subdiff`, `isSdpKktPair_of_pdhgPrimalResidual_eq_zero`,
  `isSdpKktPair_of_pdhgStep_residuals_eq_zero`, `pdhgStep_eq_self_iff_isSdpKktPair`,
  `pdhgPrimalResidual_eq_zero_and_pdhgDualResidual_eq_zero_iff`.

## Source correspondence

- `Algm_Conv.tex`: linear mapping $\mathcal{A}, \mathcal{A}^T$,
  primal SDP Eq. (1) (lines 11–18), nonsmooth reformulation Eq. (2) (lines 20–23),
  and Algorithm 1 (lines 67–80).
- `Experiments.tex` (lines 52–56): PDHG primal and dual stopping residuals $p^{k+1}, d^{k+1}$.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_00311

/-! ### Linear Constraint Mapping, Adjoint, and Spectral Norm -/

section LinearOperators

variable {n m : ℕ}

/-- Linear constraint operator $\mathcal{A} : \mathbb{S}^{n \times n} \to \mathbb{R}^m$ sending
`X : Matrix.SymmFrobenius (Fin n)` to the vector of Frobenius inner products
`i ↦ inner ℝ (A i) X`. -/
noncomputable def sdpForwardOp (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 (fun i ↦ inner ℝ (A i) X)
      map_add' := fun X Y ↦ by ext i; exact inner_add_right (A i) X Y
      map_smul' := fun r X ↦ by ext i; exact real_inner_smul_right (A i) X r }

/-- Definitional formula for `sdpForwardOp`. -/
theorem sdpForwardOp_def (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (X : Matrix.SymmFrobenius (Fin n)) :
    sdpForwardOp A X = WithLp.toLp 2 (fun i ↦ inner ℝ (A i) X) := by rfl

/-- Coordinatewise evaluation of `sdpForwardOp`. -/
@[simp, grind =]
theorem sdpForwardOp_apply (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (X : Matrix.SymmFrobenius (Fin n)) (i : Fin m) :
    (sdpForwardOp A X).ofLp i = inner ℝ (A i) X := by rfl

/-- Entrywise Frobenius trace formula for `(sdpForwardOp A X).ofLp i`. -/
theorem sdpForwardOp_toMatrix_apply (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (X : Matrix.SymmFrobenius (Fin n)) (i : Fin m) :
    (sdpForwardOp A X).ofLp i = ((A i).toMatrix * X.toMatrix).trace := by
  rw [sdpForwardOp_apply, Matrix.SymmFrobenius.inner_eq_trace_mul]

/-- Adjoint linear operator $\mathcal{A}^T : \mathbb{R}^m \to \mathbb{S}^{n \times n}$ sending
`y : EuclideanSpace ℝ (Fin m)` to `∑ i, y.ofLp i • A i`. -/
noncomputable def sdpAdjointOp (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix.SymmFrobenius (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ ∑ i : Fin m, y.ofLp i • A i
      map_add' := fun y₁ y₂ ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }

/-- Definitional formula for `sdpAdjointOp`. -/
theorem sdpAdjointOp_def (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    sdpAdjointOp A y = ∑ i : Fin m, y.ofLp i • A i := by rfl

/-- Evaluation formula for `sdpAdjointOp`. -/
@[simp, grind =]
theorem sdpAdjointOp_apply (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    sdpAdjointOp A y = ∑ i : Fin m, y.ofLp i • A i := by rfl

/-- Matrix-level expansion of `(sdpAdjointOp A y).toMatrix`. -/
theorem toMatrix_sdpAdjointOp (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    (sdpAdjointOp A y).toMatrix = ∑ i : Fin m, y.ofLp i • (A i).toMatrix := by
  simp only [sdpAdjointOp_apply, map_sum, map_smul]

/-- Adjoint inner-product pairing identity $\langle \mathcal{A}(X), y \rangle =
\langle X, \mathcal{A}^T(y) \rangle_F$. -/
theorem inner_sdpForwardOp_eq_inner_sdpAdjointOp (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (X : Matrix.SymmFrobenius (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (sdpForwardOp A X) y = inner ℝ X (sdpAdjointOp A y) := by
  rw [PiLp.inner_apply, sdpAdjointOp_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, sdpForwardOp_apply, real_inner_smul_right,
    real_inner_comm (A i) X]

/-- The Hilbert-space adjoint of `sdpForwardOp A` is `sdpAdjointOp A`. -/
@[simp]
theorem adjoint_sdpForwardOp (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    ContinuousLinearMap.adjoint (sdpForwardOp A) = sdpAdjointOp A := by
  ext y : 1
  refine ext_inner_left ℝ fun X ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_sdpForwardOp_eq_inner_sdpAdjointOp]

/-- The Hilbert-space adjoint of `sdpAdjointOp A` is `sdpForwardOp A`. -/
@[simp]
theorem adjoint_sdpAdjointOp (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    ContinuousLinearMap.adjoint (sdpAdjointOp A) = sdpForwardOp A := by
  rw [← adjoint_sdpForwardOp A, ContinuousLinearMap.adjoint_adjoint]

/-- The $m \times m$ constraint Gram matrix $\mathcal{A}\mathcal{A}^T$ with $(i, j)$-entry
$\langle A_i, A_j \rangle_F$. -/
noncomputable def sdpGramMatrix (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (A i) (A j)

/-- Definitional formula for `sdpGramMatrix`. -/
theorem sdpGramMatrix_def (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    sdpGramMatrix A = Matrix.of fun i j ↦ inner ℝ (A i) (A j) := by rfl

/-- Entry `(i, j)` of `sdpGramMatrix A`. -/
@[simp, grind =]
theorem sdpGramMatrix_apply (A : Fin m → Matrix.SymmFrobenius (Fin n)) (i j : Fin m) :
    sdpGramMatrix A i j = inner ℝ (A i) (A j) := by rfl

/-- `sdpGramMatrix A` is symmetric. -/
theorem isSymm_sdpGramMatrix (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    (sdpGramMatrix A).IsSymm := by
  ext i j
  exact real_inner_comm (A i) (A j)

/-- `sdpGramMatrix A` is Hermitian. -/
theorem isHermitian_sdpGramMatrix (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    (sdpGramMatrix A).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_sdpGramMatrix A)

/-- Action of `(sdpGramMatrix A).toEuclideanLin` coincides with
`sdpForwardOp A ∘ sdpAdjointOp A`. -/
theorem toEuclideanLin_sdpGramMatrix (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    (sdpGramMatrix A).toEuclideanLin y = sdpForwardOp A (sdpAdjointOp A y) := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    WithLp.ofLp_toLp, sdpForwardOp_apply, sdpAdjointOp_apply, inner_sum, real_inner_smul_right]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [sdpGramMatrix_apply, mul_comm]

/-- `sdpGramMatrix A` is positive semidefinite. -/
theorem posSemidef_sdpGramMatrix (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    (sdpGramMatrix A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_sdpGramMatrix A) fun y ↦ ?_
  have h1 : star y ⬝ᵥ (sdpGramMatrix A *ᵥ y) =
      inner ℝ (WithLp.toLp 2 y) ((sdpGramMatrix A).toEuclideanLin (WithLp.toLp 2 y)) := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, star_trivial, mul_comm]
  rw [h1, toEuclideanLin_sdpGramMatrix, real_inner_comm,
    inner_sdpForwardOp_eq_inner_sdpAdjointOp, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Self-adjoint Gram operator $\mathcal{A}^T \mathcal{A} : \mathbb{S}^{n \times n} \to
\mathbb{S}^{n \times n}$. -/
noncomputable def sdpSelfAdjointGram (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    Matrix.SymmFrobenius (Fin n) →L[ℝ] Matrix.SymmFrobenius (Fin n) :=
  (sdpAdjointOp A).comp (sdpForwardOp A)

/-- Definitional formula for `sdpSelfAdjointGram`. -/
theorem sdpSelfAdjointGram_def (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    sdpSelfAdjointGram A = (sdpAdjointOp A).comp (sdpForwardOp A) := by rfl

/-- Evaluation formula for `sdpSelfAdjointGram`. -/
@[simp, grind =]
theorem sdpSelfAdjointGram_apply (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (X : Matrix.SymmFrobenius (Fin n)) :
    sdpSelfAdjointGram A X = sdpAdjointOp A (sdpForwardOp A X) := by rfl

/-- `sdpSelfAdjointGram A` is symmetric on `Matrix.SymmFrobenius (Fin n)`. -/
theorem isSymmetric_sdpSelfAdjointGram (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    (sdpSelfAdjointGram A : Matrix.SymmFrobenius (Fin n) →ₗ[ℝ]
      Matrix.SymmFrobenius (Fin n)).IsSymmetric := fun X Y ↦ by
  simp only [ContinuousLinearMap.coe_coe, sdpSelfAdjointGram_apply,
    ← inner_sdpForwardOp_eq_inner_sdpAdjointOp, real_inner_comm]

/-- Spectral norm squared $\lVert \mathcal{A} \rVert_{\mathrm{op}}^2$, equal to
$\lambda_{\max}(\mathcal{A}^T \mathcal{A})$ whenever $n \ge 1$ and $m \ge 1$ and well-defined
without division-by-zero hazards for all dimensions including $m = 0$ or $n = 0$. -/
noncomputable def sdpOpNormSq (A : Fin m → Matrix.SymmFrobenius (Fin n)) : ℝ :=
  ‖sdpForwardOp A‖ ^ 2

/-- Definitional formula for `sdpOpNormSq`. -/
theorem sdpOpNormSq_def (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    sdpOpNormSq A = ‖sdpForwardOp A‖ ^ 2 := by rfl

/-- `sdpOpNormSq A` is always nonnegative. -/
theorem sdpOpNormSq_nonneg (A : Fin m → Matrix.SymmFrobenius (Fin n)) : 0 ≤ sdpOpNormSq A :=
  sq_nonneg _

/-- Operator norm bound $\lVert \mathcal{A}(X) \rVert^2 \le \lVert \mathcal{A}
\rVert_{\mathrm{op}}^2 \lVert X \rVert_F^2$. -/
theorem norm_sdpForwardOp_sq_le (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (X : Matrix.SymmFrobenius (Fin n)) :
    ‖sdpForwardOp A X‖ ^ 2 ≤ sdpOpNormSq A * ‖X‖ ^ 2 := by
  have h := (sdpForwardOp A).le_opNorm X
  calc ‖sdpForwardOp A X‖ ^ 2 ≤ (‖sdpForwardOp A‖ * ‖X‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = sdpOpNormSq A * ‖X‖ ^ 2 := by rw [sdpOpNormSq_def, mul_pow]

/-- Operator norm bound $\lVert \mathcal{A}^T(y) \rVert_F^2 \le \lVert \mathcal{A}
\rVert_{\mathrm{op}}^2 \lVert y \rVert^2$. -/
theorem norm_sdpAdjointOp_sq_le (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖sdpAdjointOp A y‖ ^ 2 ≤ sdpOpNormSq A * ‖y‖ ^ 2 := by
  have hadj : ‖sdpAdjointOp A‖ = ‖sdpForwardOp A‖ := by
    rw [← adjoint_sdpForwardOp A]
    exact ContinuousLinearMap.adjoint.norm_map (sdpForwardOp A)
  have h := (sdpAdjointOp A).le_opNorm y
  rw [hadj] at h
  calc ‖sdpAdjointOp A y‖ ^ 2 ≤ (‖sdpForwardOp A‖ * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = sdpOpNormSq A * ‖y‖ ^ 2 := by rw [sdpOpNormSq_def, mul_pow]

/-- Quadratic bound $\langle X, \mathcal{A}^T\mathcal{A}(X) \rangle_F \le
\lVert \mathcal{A} \rVert_{\mathrm{op}}^2 \lVert X \rVert_F^2$. -/
theorem inner_sdpSelfAdjointGram_le (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (X : Matrix.SymmFrobenius (Fin n)) :
    inner ℝ X (sdpSelfAdjointGram A X) ≤ sdpOpNormSq A * ‖X‖ ^ 2 := by
  rw [sdpSelfAdjointGram_apply, ← inner_sdpForwardOp_eq_inner_sdpAdjointOp,
    real_inner_self_eq_norm_sq]
  exact norm_sdpForwardOp_sq_le A X

/-- Operator norm of $\mathcal{A}^T \mathcal{A}$ equals `sdpOpNormSq A`. -/
theorem opNorm_sdpSelfAdjointGram (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    ‖sdpSelfAdjointGram A‖ = sdpOpNormSq A := by
  rw [sdpSelfAdjointGram_def, ← adjoint_sdpForwardOp A,
    ContinuousLinearMap.norm_adjoint_comp_self, sdpOpNormSq_def, sq]

/-- `sdpOpNormSq A = 0` iff every constraint matrix `A i` vanishes. -/
theorem sdpOpNormSq_eq_zero_iff (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    sdpOpNormSq A = 0 ↔ A = 0 := by
  rw [sdpOpNormSq_def, sq_eq_zero_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · have hzero : (sdpForwardOp A (A i)).ofLp i = 0 := by
      have hnorm : ‖sdpForwardOp A (A i)‖ = 0 := le_antisymm
        (by simpa [h] using (sdpForwardOp A).le_opNorm (A i)) (norm_nonneg _)
      rw [norm_eq_zero.mp hnorm]
      rfl
    rw [sdpForwardOp_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hzero
    exact hzero
  · have h0 : sdpForwardOp A = 0 := by
      ext X i
      simp [sdpForwardOp_apply, h]
    rw [h0, ContinuousLinearMap.opNorm_zero]

/-- `sdpOpNormSq A > 0` iff `A ≠ 0`. -/
theorem sdpOpNormSq_pos_iff (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    0 < sdpOpNormSq A ↔ A ≠ 0 :=
  ⟨fun h hA ↦ by rw [(sdpOpNormSq_eq_zero_iff A).mpr hA] at h; exact lt_irrefl 0 h,
    fun h ↦ lt_of_le_of_ne (sdpOpNormSq_nonneg A)
      (fun h0 ↦ h ((sdpOpNormSq_eq_zero_iff A).mp h0.symm))⟩

/-- Guard equivalence for $R < 1 / \lambda_{\max}(\mathcal{A}^T \mathcal{A})$ whenever
$A \ne 0$. -/
theorem mul_sdpOpNormSq_lt_one_iff {A : Fin m → Matrix.SymmFrobenius (Fin n)} (hA : A ≠ 0)
    {R : ℝ} :
    R * sdpOpNormSq A < 1 ↔ R < 1 / sdpOpNormSq A :=
  (lt_div_iff₀ ((sdpOpNormSq_pos_iff A).mpr hA)).symm

/-- For $m \ge 1$, `sdpOpNormSq A` equals the largest eigenvalue $\lambda_{\max}(\mathcal{A}
\mathcal{A}^T)$ of the $m \times m$ Gram matrix `sdpGramMatrix A`. -/
theorem sdpOpNormSq_eq_eigenvalues₀_zero [NeZero m]
    (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    sdpOpNormSq A = (isHermitian_sdpGramMatrix A).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  set lamMax := (isHermitian_sdpGramMatrix A).eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_sdpGramMatrix A)
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  let u₀ : EuclideanSpace ℝ (Fin m) := b ⟨0, Fintype.card_pos⟩
  have hu₀ : ‖u₀‖ = 1 := b.orthonormal.1 ⟨0, Fintype.card_pos⟩
  have heig : (sdpGramMatrix A).toEuclideanLin u₀ = lamMax • u₀ :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
  have hquad : ‖sdpAdjointOp A u₀‖ ^ 2 = lamMax := by
    rw [← real_inner_self_eq_norm_sq, ← inner_sdpForwardOp_eq_inner_sdpAdjointOp,
      real_inner_comm, ← toEuclideanLin_sdpGramMatrix, heig, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
  have hlam : 0 ≤ lamMax := hquad ▸ sq_nonneg _
  have hle : sdpOpNormSq A ≤ lamMax := by
    have hnorm : ‖sdpAdjointOp A‖ ≤ Real.sqrt lamMax := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦ ?_
      have hray :=
        (isHermitian_sdpGramMatrix A).inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq y
      rw [toEuclideanLin_sdpGramMatrix, real_inner_comm, inner_sdpForwardOp_eq_inner_sdpAdjointOp,
        real_inner_self_eq_norm_sq] at hray
      have hsq : ‖sdpAdjointOp A y‖ ^ 2 ≤ (Real.sqrt lamMax * ‖y‖) ^ 2 := by
        rwa [mul_pow, Real.sq_sqrt hlam]
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsq
    have hadj : ‖sdpForwardOp A‖ = ‖sdpAdjointOp A‖ := by
      rw [← adjoint_sdpForwardOp A]
      exact (ContinuousLinearMap.adjoint.norm_map (sdpForwardOp A)).symm
    rw [sdpOpNormSq_def, hadj, sq]
    calc ‖sdpAdjointOp A‖ * ‖sdpAdjointOp A‖
        ≤ Real.sqrt lamMax * Real.sqrt lamMax :=
          mul_self_le_mul_self (ContinuousLinearMap.opNorm_nonneg _) hnorm
      _ = lamMax := Real.mul_self_sqrt hlam
  have hge : lamMax ≤ sdpOpNormSq A := by
    have hbd := norm_sdpAdjointOp_sq_le A u₀
    rw [hquad, hu₀, one_pow, mul_one] at hbd
    exact hbd
  exact le_antisymm hle hge

/-- Whenever $d = \dim \mathbb{S}^n > 0$, `sdpOpNormSq A` equals the largest eigenvalue of the
self-adjoint operator `sdpSelfAdjointGram A` ($\mathcal{A}^T \mathcal{A}$) on
`Matrix.SymmFrobenius (Fin n)`. -/
theorem sdpOpNormSq_eq_symmEigenvalues_zero
    (A : Fin m → Matrix.SymmFrobenius (Fin n))
    {d : ℕ} (hd : Module.finrank ℝ (Matrix.SymmFrobenius (Fin n)) = d)
    (hd_pos : 0 < d) :
    sdpOpNormSq A = (isSymmetric_sdpSelfAdjointGram A).eigenvalues hd ⟨0, hd_pos⟩ := by
  let _ : NeZero d := ⟨hd_pos.ne'⟩
  set T := (sdpSelfAdjointGram A : Matrix.SymmFrobenius (Fin n) →ₗ[ℝ]
    Matrix.SymmFrobenius (Fin n))
  have hT := isSymmetric_sdpSelfAdjointGram A
  set b := hT.eigenvectorBasis hd
  set lam0 := hT.eigenvalues hd ⟨0, hd_pos⟩
  have hle : sdpOpNormSq A ≤ lam0 := by
    have hle_all : ∀ X : Matrix.SymmFrobenius (Fin n), ‖sdpForwardOp A X‖ ^ 2 ≤ lam0 * ‖X‖ ^ 2 := by
      intro X
      have hparseval : ∑ k : Fin d, ‖b.repr X k‖ ^ 2 = ‖X‖ ^ 2 := by
        simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right X
      have hdiag : inner ℝ X (T X) = ∑ k : Fin d, hT.eigenvalues hd k * ‖b.repr X k‖ ^ 2 := by
        rw [← b.sum_inner_mul_inner X (T X)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk := hT.apply_eigenvectorBasis hd k
        rw [RCLike.ofReal_real_eq_id, id_eq] at hk
        have hsym : inner ℝ (b k) (T X) = inner ℝ (T (b k)) X := (hT (b k) X).symm
        rw [hsym, hk, real_inner_smul_left, real_inner_comm X (b k), b.repr_apply_apply,
          Real.norm_eq_abs, sq_abs]
        rw [real_inner_comm X (b k)]
        ring
      have hquad : inner ℝ X (T X) = ‖sdpForwardOp A X‖ ^ 2 := by
        change inner ℝ X (sdpSelfAdjointGram A X) = _
        rw [sdpSelfAdjointGram_apply, ← inner_sdpForwardOp_eq_inner_sdpAdjointOp,
          real_inner_self_eq_norm_sq]
      rw [← hquad, hdiag, ← hparseval, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
        (hT.eigenvalues_antitone hd (Fin.zero_le k)) (sq_nonneg _)
    have hlam0_nn : 0 ≤ lam0 := by
      have h0 := hle_all (b ⟨0, hd_pos⟩)
      have hb0 : ‖b ⟨0, hd_pos⟩‖ = 1 := b.orthonormal.1 ⟨0, hd_pos⟩
      rw [hb0, one_pow, mul_one] at h0
      exact (sq_nonneg _).trans h0
    have hnorm : ‖sdpForwardOp A‖ ≤ Real.sqrt lam0 :=
      ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun X ↦
        le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) <| by
          rw [mul_pow, Real.sq_sqrt hlam0_nn]
          exact hle_all X
    rw [sdpOpNormSq_def, sq]
    calc ‖sdpForwardOp A‖ * ‖sdpForwardOp A‖
        ≤ Real.sqrt lam0 * Real.sqrt lam0 :=
          mul_self_le_mul_self (ContinuousLinearMap.opNorm_nonneg _) hnorm
      _ = lam0 := Real.mul_self_sqrt hlam0_nn
  have hge : lam0 ≤ sdpOpNormSq A := by
    let u₀ := b ⟨0, hd_pos⟩
    have hu₀ : ‖u₀‖ = 1 := b.orthonormal.1 ⟨0, hd_pos⟩
    have heig : T u₀ = lam0 • u₀ := hT.apply_eigenvectorBasis hd ⟨0, hd_pos⟩
    have hquad : inner ℝ u₀ (T u₀) = lam0 := by
      rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
    have hbd := inner_sdpSelfAdjointGram_le A u₀
    change inner ℝ u₀ (T u₀) ≤ _ at hbd
    rw [hquad, hu₀, one_pow, mul_one] at hbd
    exact hbd
  exact le_antisymm hle hge

end LinearOperators

/-! ### Standard-Form SDP, Nonsmooth Reformulation, and KKT Conditions -/

section StandardFormSDP

variable {n m : ℕ}

/-- Linear SDP objective $\langle C, X \rangle_F = \mathrm{tr}(C X)$. -/
noncomputable def sdpObj (C X : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  inner ℝ C X

/-- Definitional formula for `sdpObj`. -/
theorem sdpObj_def (C X : Matrix.SymmFrobenius (Fin n)) : sdpObj C X = inner ℝ C X := by rfl

/-- Equality with `Matrix.sdpPrimalObj` on underlying matrices. -/
theorem sdpObj_eq_sdpPrimalObj (C X : Matrix.SymmFrobenius (Fin n)) :
    sdpObj C X = Matrix.sdpPrimalObj C.toMatrix X.toMatrix :=
  Matrix.SymmFrobenius.inner_eq_trace_mul C X

/-- Affine constraint set $\{X \in \mathbb{S}^n \mid \mathcal{A}(X) = b\}$. -/
def sdpAffineSet (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : Set (Matrix.SymmFrobenius (Fin n)) :=
  {X | sdpForwardOp A X = b}

/-- Definitional formula for `sdpAffineSet`. -/
theorem sdpAffineSet_def (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    sdpAffineSet A b = {X | sdpForwardOp A X = b} := by rfl

/-- Membership characterization for `sdpAffineSet`. -/
@[simp, grind =]
theorem mem_sdpAffineSet_iff {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} {X : Matrix.SymmFrobenius (Fin n)} :
    X ∈ sdpAffineSet A b ↔ sdpForwardOp A X = b := by rfl

/-- `sdpAffineSet A b` is convex. -/
theorem convex_sdpAffineSet (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : Convex ℝ (sdpAffineSet A b) := by
  intro X₁ hX₁ X₂ hX₂ a₁ a₂ _ _ hab
  rw [mem_sdpAffineSet_iff] at hX₁ hX₂ ⊢
  rw [map_add, map_smul, map_smul, hX₁, hX₂, ← add_smul, hab, one_smul]

/-- `sdpAffineSet A b` is closed. -/
theorem isClosed_sdpAffineSet (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : IsClosed (sdpAffineSet A b) :=
  isClosed_singleton.preimage (sdpForwardOp A).continuous

/-- Standard-form SDP primal feasible set $\{X \in \mathbb{S}_+^n \mid \mathcal{A}(X) = b\}$. -/
def sdpPrimalSet (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : Set (Matrix.SymmFrobenius (Fin n)) :=
  {X | X ∈ ProperCone.psdCone (Fin n) ∧ sdpForwardOp A X = b}

/-- Definitional formula for `sdpPrimalSet`. -/
theorem sdpPrimalSet_def (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    sdpPrimalSet A b = {X | X ∈ ProperCone.psdCone (Fin n) ∧ sdpForwardOp A X = b} := by rfl

/-- Membership characterization for `sdpPrimalSet`. -/
@[simp, grind =]
theorem mem_sdpPrimalSet_iff {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} {X : Matrix.SymmFrobenius (Fin n)} :
    X ∈ sdpPrimalSet A b ↔ X ∈ ProperCone.psdCone (Fin n) ∧ sdpForwardOp A X = b := by rfl

/-- Bridge to `Matrix.IsSdpPrimalFeasible` on underlying matrices. -/
theorem mem_sdpPrimalSet_iff_isSdpPrimalFeasible {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} {X : Matrix.SymmFrobenius (Fin n)} :
    X ∈ sdpPrimalSet A b ↔
      Matrix.IsSdpPrimalFeasible (fun i ↦ (A i).toMatrix) b.ofLp X.toMatrix := by
  rw [mem_sdpPrimalSet_iff, ProperCone.mem_psdCone_iff, Matrix.isSdpPrimalFeasible_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h i ↦ by rw [← h, sdpForwardOp_toMatrix_apply],
      fun h ↦ by ext i; rw [sdpForwardOp_toMatrix_apply, h i]⟩

/-- `sdpPrimalSet A b` is the intersection of `ProperCone.psdCone (Fin n)` and
`sdpAffineSet A b`. -/
theorem sdpPrimalSet_eq_inter (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    sdpPrimalSet A b = (ProperCone.psdCone (Fin n) : Set _) ∩ sdpAffineSet A b := by rfl

/-- `sdpPrimalSet A b` is convex. -/
theorem convex_sdpPrimalSet (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : Convex ℝ (sdpPrimalSet A b) :=
  (ProperCone.psdCone (Fin n)).convex.inter (convex_sdpAffineSet A b)

/-- `sdpPrimalSet A b` is closed. -/
theorem isClosed_sdpPrimalSet (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : IsClosed (sdpPrimalSet A b) :=
  (ProperCone.psdCone (Fin n)).isClosed.inter (isClosed_sdpAffineSet A b)

/-- Nonsmooth reformulation objective
$\langle C, X \rangle_F + \mathbb{I}_{\mathbb{S}_+^n}(X) + \mathbb{I}_{=b}(\mathcal{A}(X))$
from Eq. (2) of the paper. -/
noncomputable def sdpNonsmoothObj (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C X : Matrix.SymmFrobenius (Fin n)) : EReal :=
  (sdpObj C X : EReal) +
    MonotoneOperator.indicatorEReal (ProperCone.psdCone (Fin n) : Set _) X +
    MonotoneOperator.indicatorEReal ({b} : Set (EuclideanSpace ℝ (Fin m))) (sdpForwardOp A X)

/-- On primal-feasible `X ∈ sdpPrimalSet A b`, `sdpNonsmoothObj` equals `sdpObj C X`. -/
theorem sdpNonsmoothObj_eq_of_mem {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ sdpPrimalSet A b) :
    sdpNonsmoothObj A b C X = (sdpObj C X : EReal) := by
  rw [sdpNonsmoothObj, MonotoneOperator.indicatorEReal_of_mem hX.1,
    MonotoneOperator.indicatorEReal_of_mem (Set.mem_singleton_iff.mpr hX.2), add_zero, add_zero]

private lemma indicatorEReal_ne_bot' {α : Type*} (S : Set α) (x : α) :
    MonotoneOperator.indicatorEReal S x ≠ ⊥ := by
  rw [MonotoneOperator.indicatorEReal_def]
  split_ifs <;> simp

/-- Outside `sdpPrimalSet A b`, `sdpNonsmoothObj` evaluates to `⊤`. -/
theorem sdpNonsmoothObj_eq_top_of_notMem {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∉ sdpPrimalSet A b) :
    sdpNonsmoothObj A b C X = ⊤ := by
  rw [sdpNonsmoothObj]
  by_cases h1 : X ∈ (ProperCone.psdCone (Fin n) : Set _)
  · have h2 : sdpForwardOp A X ∉ ({b} : Set (EuclideanSpace ℝ (Fin m))) := fun hm ↦
      hX ⟨h1, Set.mem_singleton_iff.mp hm⟩
    rw [MonotoneOperator.indicatorEReal_of_notMem h2,
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _,
        indicatorEReal_ne_bot' _ _⟩)]
  · rw [MonotoneOperator.indicatorEReal_of_notMem h1,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (indicatorEReal_ne_bot' _ _)]

/-- Equivalence of global minimizers between the constrained SDP Eq. (1) (`Algm_Conv.tex`,
lines 11–18) and its nonsmooth reformulation Eq. (2) (`Algm_Conv.tex`, lines 20–23). -/
theorem isMinOn_sdpObj_iff_isMinOn_sdpNonsmoothObj
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {C X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ sdpPrimalSet A b) :
    IsMinOn (sdpObj C) (sdpPrimalSet A b) X ↔
      IsMinOn (sdpNonsmoothObj A b C) Set.univ X := by
  rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun h Y _ ↦ ?_, fun h Y hY ↦ ?_⟩
  · by_cases hY : Y ∈ sdpPrimalSet A b
    · rw [sdpNonsmoothObj_eq_of_mem hX, sdpNonsmoothObj_eq_of_mem hY, EReal.coe_le_coe_iff]
      exact h Y hY
    · rw [sdpNonsmoothObj_eq_top_of_notMem hY]
      exact le_top
  · have hle := h Y (Set.mem_univ Y)
    rwa [sdpNonsmoothObj_eq_of_mem hX, sdpNonsmoothObj_eq_of_mem hY, EReal.coe_le_coe_iff] at hle

/-- KKT optimality predicate for a primal-dual pair `(X, y)` of the standard-form SDP
Eq. (1) (`Algm_Conv.tex`, lines 11–18):
1. `X ∈ ProperCone.psdCone (Fin n)` and `sdpForwardOp A X = b` (primal feasibility);
2. `C + sdpAdjointOp A y ∈ ProperCone.psdCone (Fin n)` (dual feasibility);
3. `inner ℝ (C + sdpAdjointOp A y) X = 0` (complementary slackness). -/
def IsSdpKktPair (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C X : Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  X ∈ ProperCone.psdCone (Fin n) ∧ sdpForwardOp A X = b ∧
    C + sdpAdjointOp A y ∈ ProperCone.psdCone (Fin n) ∧
    inner ℝ (C + sdpAdjointOp A y) X = 0

/-- Definitional unfolding of `IsSdpKktPair`. -/
theorem isSdpKktPair_def (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C X : Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    IsSdpKktPair A b C X y =
      (X ∈ ProperCone.psdCone (Fin n) ∧ sdpForwardOp A X = b ∧
        C + sdpAdjointOp A y ∈ ProperCone.psdCone (Fin n) ∧
        inner ℝ (C + sdpAdjointOp A y) X = 0) := by rfl

/-- Characterization of `IsSdpKktPair`. -/
@[simp, grind =]
theorem isSdpKktPair_iff {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} :
    IsSdpKktPair A b C X y ↔
      X ∈ ProperCone.psdCone (Fin n) ∧ sdpForwardOp A X = b ∧
        C + sdpAdjointOp A y ∈ ProperCone.psdCone (Fin n) ∧
        inner ℝ (C + sdpAdjointOp A y) X = 0 := by rfl

/-- A KKT pair `(X, y)` yields dual feasibility `Matrix.IsSdpDualFeasible` of `y.ofLp` for cost
`-C.toMatrix`. -/
theorem IsSdpKktPair.isSdpDualFeasible {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (h : IsSdpKktPair A b C X y) :
    Matrix.IsSdpDualFeasible (fun i ↦ (A i).toMatrix) (-C.toMatrix) y.ofLp := by
  rw [Matrix.isSdpDualFeasible_iff, Matrix.sdpSlack_def, sub_neg_eq_add,
    ← toMatrix_sdpAdjointOp, ← map_add, add_comm (sdpAdjointOp A y) C]
  exact ProperCone.mem_psdCone_iff.mp h.2.2.1

/-- Zero duality gap identity for a KKT pair `(X, y)`:
`sdpObj C X = -Matrix.sdpDualObj b.ofLp y.ofLp`. -/
theorem IsSdpKktPair.duality_gap_zero {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (h : IsSdpKktPair A b C X y) :
    sdpObj C X = -Matrix.sdpDualObj b.ofLp y.ofLp := by
  have h1 : inner ℝ (C + sdpAdjointOp A y) X = 0 := h.2.2.2
  rw [inner_add_left, real_inner_comm X (sdpAdjointOp A y),
    ← inner_sdpForwardOp_eq_inner_sdpAdjointOp, h.2.1] at h1
  have hdual : inner ℝ b y = Matrix.sdpDualObj b.ofLp y.ofLp := by
    rw [Matrix.sdpDualObj_def, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
  change sdpObj C X + inner ℝ b y = 0 at h1
  linarith

/-- Any KKT point `X` globally minimizes `sdpObj C` over the primal feasible set `sdpPrimalSet A b`.
-/
theorem IsSdpKktPair.isMinOn_sdpObj {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (h : IsSdpKktPair A b C X y) :
    IsMinOn (sdpObj C) (sdpPrimalSet A b) X := by
  intro Z hZ
  have hZ' := mem_sdpPrimalSet_iff_isSdpPrimalFeasible.mp hZ
  have hweak := Matrix.sdp_weak_duality hZ' h.isSdpDualFeasible
  rw [Matrix.sdpPrimalObj_def, Matrix.neg_mul, Matrix.trace_neg, ← Matrix.sdpPrimalObj_def,
    ← sdpObj_eq_sdpPrimalObj] at hweak
  change sdpObj C X ≤ sdpObj C Z
  linarith [h.duality_gap_zero]

/-- Fixed-point projection characterization of KKT pairs: for `α > 0`, `IsSdpKktPair A b C X y`
iff `sdpForwardOp A X = b` and
`(ProperCone.psdCone (Fin n)).proj (X - α • (sdpAdjointOp A y + C)) = X`. -/
theorem isSdpKktPair_iff_proj_eq {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {α : ℝ} (hα : 0 < α) :
    IsSdpKktPair A b C X y ↔
      sdpForwardOp A X = b ∧
        (ProperCone.psdCone (Fin n)).proj (X - α • (sdpAdjointOp A y + C)) = X := by
  conv_rhs => rw [and_congr_right fun _ ↦ eq_comm]
  rw [isSdpKktPair_iff, ProperCone.eq_proj_iff, ProperCone.mem_polar_psdCone_iff]
  have hsub : X - α • (sdpAdjointOp A y + C) - X = -(α • (C + sdpAdjointOp A y)) := by
    rw [add_comm C]; abel
  rw [hsub, neg_neg, inner_neg_left, real_inner_smul_left,
    neg_eq_zero, mul_eq_zero, or_iff_right hα.ne',
    show α • (C + sdpAdjointOp A y) ∈ ProperCone.psdCone (Fin n) ↔
      C + sdpAdjointOp A y ∈ ProperCone.psdCone (Fin n) from
      ⟨fun hm ↦ by simpa only [smul_smul, inv_mul_cancel₀ hα.ne', one_smul] using
          (ProperCone.psdCone (Fin n)).smul_mem hm (inv_nonneg.mpr hα.le),
        fun hm ↦ (ProperCone.psdCone (Fin n)).smul_mem hm hα.le⟩]
  tauto

/-- Subdifferential KKT inclusion from the theorems in Section 2.2:
$0 \in C + \partial \mathbb{I}_{\mathbb{S}_+^n}(X) + \partial_X \mathbb{I}_{=b}(\mathcal{A}(X))$.
-/
def IsSdpSubdiffKkt (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C X : Matrix.SymmFrobenius (Fin n)) : Prop :=
  (0 : Matrix.SymmFrobenius (Fin n)) ∈
    MonotoneOperator.shiftValOp
      (MonotoneOperator.opAdd
        (TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius (Fin n)))
          (MonotoneOperator.indicatorEReal (ProperCone.psdCone (Fin n) : Set _)))
        (TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius (Fin n)))
          (fun Z ↦ MonotoneOperator.indicatorEReal ({b} : Set (EuclideanSpace ℝ (Fin m)))
            (sdpForwardOp A Z))))
      C X

/-- Definitional unfolding of `IsSdpSubdiffKkt`. -/
theorem isSdpSubdiffKkt_def (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C X : Matrix.SymmFrobenius (Fin n)) :
    IsSdpSubdiffKkt A b C X =
      ((0 : Matrix.SymmFrobenius (Fin n)) ∈
        MonotoneOperator.shiftValOp
          (MonotoneOperator.opAdd
            (TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius (Fin n)))
              (MonotoneOperator.indicatorEReal (ProperCone.psdCone (Fin n) : Set _)))
            (TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius (Fin n)))
              (fun Z ↦ MonotoneOperator.indicatorEReal ({b} : Set (EuclideanSpace ℝ (Fin m)))
                (sdpForwardOp A Z))))
          C X) := by rfl

private lemma indicatorEReal_comp_sdpForwardOp (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    (fun Z : Matrix.SymmFrobenius (Fin n) ↦
        MonotoneOperator.indicatorEReal ({b} : Set (EuclideanSpace ℝ (Fin m))) (sdpForwardOp A Z)) =
      MonotoneOperator.indicatorEReal (sdpAffineSet A b) := by
  funext Z
  by_cases hZ : sdpForwardOp A Z = b
  · rw [MonotoneOperator.indicatorEReal_of_mem (Set.mem_singleton_iff.mpr hZ),
      MonotoneOperator.indicatorEReal_of_mem hZ]
  · rw [MonotoneOperator.indicatorEReal_of_notMem (fun hm ↦ hZ (Set.mem_singleton_iff.mp hm)),
      MonotoneOperator.indicatorEReal_of_notMem hZ]

/-- Every KKT pair `(X, y)` satisfies the subdifferential KKT inclusion
`IsSdpSubdiffKkt A b C X`. -/
theorem IsSdpKktPair.isSdpSubdiffKkt {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (h : IsSdpKktPair A b C X y) :
    IsSdpSubdiffKkt A b C X := by
  rw [isSdpSubdiffKkt_def, indicatorEReal_comp_sdpForwardOp,
    MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone,
    MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone,
    MonotoneOperator.mem_shiftValOp_iff]
  simp only [MonotoneOperator.mem_opAdd_iff]
  refine ⟨-(C + sdpAdjointOp A y) + sdpAdjointOp A y,
    ⟨-(C + sdpAdjointOp A y), ?_, sdpAdjointOp A y, ?_, rfl⟩, by abel⟩
  · rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨h.1, fun Z hZ ↦ ?_⟩
    rw [inner_neg_left, inner_sub_right, h.2.2.2, sub_zero, neg_nonpos]
    exact ProperCone.inner_nonneg_of_mem_psdCone h.2.2.1 hZ
  · rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨h.2.1, fun Z hZ ↦ ?_⟩
    rw [real_inner_comm, ← inner_sdpForwardOp_eq_inner_sdpAdjointOp, map_sub, hZ, h.2.1,
      sub_self, inner_zero_left]

/-- Exact equivalence between the subdifferential KKT inclusion `IsSdpSubdiffKkt A b C X` and
existence of a dual KKT multiplier `y` satisfying `IsSdpKktPair A b C X y`. -/
theorem isSdpSubdiffKkt_iff_exists_isSdpKktPair {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)} :
    IsSdpSubdiffKkt A b C X ↔ ∃ y : EuclideanSpace ℝ (Fin m), IsSdpKktPair A b C X y := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hy⟩ ↦ hy.isSdpSubdiffKkt⟩
  rw [isSdpSubdiffKkt_def, indicatorEReal_comp_sdpForwardOp,
    MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone,
    MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone,
    MonotoneOperator.mem_shiftValOp_iff] at h
  simp only [MonotoneOperator.mem_opAdd_iff] at h
  obtain ⟨_, ⟨u, hu, w, hw, rfl⟩, hsum⟩ := h
  rw [VariationalAnalysis.mem_convexNormalCone_iff] at hu hw
  have hw_orth : w ∈ (sdpForwardOp A).toLinearMap.kerᗮ := by
    intro h hker
    rw [LinearMap.mem_ker] at hker
    have hker' : sdpForwardOp A h = 0 := hker
    have hp : inner ℝ w ((X + h) - X) ≤ 0 := hw.2 (X + h) (by
      change sdpForwardOp A (X + h) = b
      rw [map_add, hw.1, hker', add_zero])
    have hn : inner ℝ w ((X - h) - X) ≤ 0 := hw.2 (X - h) (by
      change sdpForwardOp A (X - h) = b
      rw [map_sub, hw.1, hker', sub_zero])
    rw [add_sub_cancel_left] at hp
    rw [sub_sub_cancel_left, inner_neg_right] at hn
    rw [real_inner_comm]
    linarith
  have hw_range : w ∈ (sdpAdjointOp A).toLinearMap.range := by
    rw [← adjoint_sdpForwardOp A, ← ContinuousLinearMap.adjoint_toLinearMap,
      ← LinearMap.orthogonal_ker]
    exact hw_orth
  obtain ⟨y, hy⟩ := hw_range
  change sdpAdjointOp A y = w at hy
  have hu_eq : u = -(C + sdpAdjointOp A y) := by
    rw [hy]
    exact eq_neg_of_add_eq_zero_left (by rw [← hsum]; abel)
  refine ⟨y, hu.1, hw.1, ?_, ?_⟩
  · rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    intro Z hZ
    have hineq := hu.2 (X + Z) ((ProperCone.psdCone (Fin n)).add_mem hu.1 hZ)
    rw [hu_eq, add_sub_cancel_left, inner_neg_left, neg_nonpos] at hineq
    exact hineq
  · have h1 := hu.2 0 (ProperCone.psdCone (Fin n)).zero_mem
    have h2 := hu.2 ((2 : ℝ) • X) ((ProperCone.psdCone (Fin n)).smul_mem hu.1 zero_le_two)
    rw [hu_eq, zero_sub, inner_neg_left, inner_neg_right, neg_neg] at h1
    rw [hu_eq, show (2 : ℝ) • X - X = X by rw [two_smul]; abel, inner_neg_left, neg_nonpos] at h2
    linarith

end StandardFormSDP

/-! ### Generic Adaptive PDHG (Algorithm 1) and Stopping Residuals -/

section PDHGDefinitions

variable {n m : ℕ}

/-- One step of Generic Adaptive PDHG (Algorithm 1) with step sizes
`α, β` and extrapolation parameter `θ`:
- `XNext = Proj_{S_+^n}(X - α (A^T(y) + C))`
- `yNext = y + β (A(XNext + θ (XNext - X)) - b)`. -/
noncomputable def pdhgStep (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (α β θ : ℝ) (X : Matrix.SymmFrobenius (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let XNext := (ProperCone.psdCone (Fin n)).proj (X - α • (sdpAdjointOp A y + C))
  let yNext := y + β • (sdpForwardOp A (XNext + θ • (XNext - X)) - b)
  (XNext, yNext)

/-- Definitional unfolding of `pdhgStep`. -/
theorem pdhgStep_def (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (α β θ : ℝ) (X : Matrix.SymmFrobenius (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    pdhgStep A b C α β θ X y =
      let XNext := (ProperCone.psdCone (Fin n)).proj (X - α • (sdpAdjointOp A y + C))
      (XNext, y + β • (sdpForwardOp A (XNext + θ • (XNext - X)) - b)) := by rfl

/-- First component of `pdhgStep`. -/
@[simp, grind =]
theorem pdhgStep_fst (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (α β θ : ℝ) (X : Matrix.SymmFrobenius (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    (pdhgStep A b C α β θ X y).1 =
      (ProperCone.psdCone (Fin n)).proj (X - α • (sdpAdjointOp A y + C)) := by rfl

/-- Second component of `pdhgStep`. -/
@[simp, grind =]
theorem pdhgStep_snd (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (α β θ : ℝ) (X : Matrix.SymmFrobenius (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    (pdhgStep A b C α β θ X y).2 =
      y + β • (sdpForwardOp A ((pdhgStep A b C α β θ X y).1 +
        θ • ((pdhgStep A b C α β θ X y).1 - X)) - b) := by rfl

/-- Sequence of Generic Adaptive PDHG (Algorithm 1) iterates starting from `(X₀, y₀)` with
schedules `α, β, θ : ℕ → ℝ`. -/
noncomputable def pdhgSeq (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (α β θ : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m)
  | 0 => (X₀, y₀)
  | k + 1 =>
    let cur := pdhgSeq A b C α β θ X₀ y₀ k
    pdhgStep A b C (α k) (β k) (θ k) cur.1 cur.2

/-- Initial iterate of `pdhgSeq`. -/
@[simp, grind =]
theorem pdhgSeq_zero (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (α β θ : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m)) :
    pdhgSeq A b C α β θ X₀ y₀ 0 = (X₀, y₀) := by rfl

/-- Recursive step of `pdhgSeq`. -/
@[simp, grind =]
theorem pdhgSeq_succ (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (α β θ : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m))
    (k : ℕ) :
    pdhgSeq A b C α β θ X₀ y₀ (k + 1) =
      pdhgStep A b C (α k) (β k) (θ k)
        (pdhgSeq A b C α β θ X₀ y₀ k).1 (pdhgSeq A b C α β θ X₀ y₀ k).2 := by rfl

/-- Primal PDHG residual $p^{k+1} = \alpha_k^{-1}(X^k - X^{k+1}) - \mathcal{A}^T(y^k - y^{k+1})$
from Section 2.2 (Algorithms 2–3) and Section 3.1. -/
noncomputable def pdhgPrimalResidual (A : Fin m → Matrix.SymmFrobenius (Fin n)) (α : ℝ)
    (XCurr XNext : Matrix.SymmFrobenius (Fin n)) (yCurr yNext : EuclideanSpace ℝ (Fin m)) :
    Matrix.SymmFrobenius (Fin n) :=
  α⁻¹ • (XCurr - XNext) - sdpAdjointOp A (yCurr - yNext)

/-- Definitional formula for `pdhgPrimalResidual`. -/
theorem pdhgPrimalResidual_def (A : Fin m → Matrix.SymmFrobenius (Fin n)) (α : ℝ)
    (XCurr XNext : Matrix.SymmFrobenius (Fin n)) (yCurr yNext : EuclideanSpace ℝ (Fin m)) :
    pdhgPrimalResidual A α XCurr XNext yCurr yNext =
      α⁻¹ • (XCurr - XNext) - sdpAdjointOp A (yCurr - yNext) := by rfl

/-- Dual PDHG residual $d^{k+1} = \beta_k^{-1}(y^k - y^{k+1}) - \mathcal{A}(X^k - X^{k+1})$
from Section 2.2 (Algorithm 2) and Section 3.1. -/
noncomputable def pdhgDualResidual (A : Fin m → Matrix.SymmFrobenius (Fin n)) (β : ℝ)
    (XCurr XNext : Matrix.SymmFrobenius (Fin n)) (yCurr yNext : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  β⁻¹ • (yCurr - yNext) - sdpForwardOp A (XCurr - XNext)

/-- Definitional formula for `pdhgDualResidual`. -/
theorem pdhgDualResidual_def (A : Fin m → Matrix.SymmFrobenius (Fin n)) (β : ℝ)
    (XCurr XNext : Matrix.SymmFrobenius (Fin n)) (yCurr yNext : EuclideanSpace ℝ (Fin m)) :
    pdhgDualResidual A β XCurr XNext yCurr yNext =
      β⁻¹ • (yCurr - yNext) - sdpForwardOp A (XCurr - XNext) := by rfl

/-- Primal residual inclusion (Section 3.1): whenever `0 < α` and
`XNext = (ProperCone.psdCone (Fin n)).proj (XCurr - α • (sdpAdjointOp A yCurr + C))`, the
residual satisfies `pdhgPrimalResidual A α XCurr XNext yCurr yNext = C + v + sdpAdjointOp A yNext`
for some `v ∈ VariationalAnalysis.convexNormalCone (ProperCone.psdCone (Fin n)) XNext`. -/
theorem pdhgPrimalResidual_mem_subdiff {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {C : Matrix.SymmFrobenius (Fin n)} {α : ℝ} (hα : 0 < α)
    {XCurr XNext : Matrix.SymmFrobenius (Fin n)} {yCurr yNext : EuclideanSpace ℝ (Fin m)}
    (hX : XNext = (ProperCone.psdCone (Fin n)).proj (XCurr - α • (sdpAdjointOp A yCurr + C))) :
    ∃ v ∈ VariationalAnalysis.convexNormalCone (ProperCone.psdCone (Fin n) : Set _) XNext,
      pdhgPrimalResidual A α XCurr XNext yCurr yNext = C + v + sdpAdjointOp A yNext := by
  have hnorm := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
    (ProperCone.psdCone (Fin n)).nonempty (ProperCone.psdCone (Fin n)).isClosed
    (ProperCone.psdCone (Fin n)).convex (XCurr - α • (sdpAdjointOp A yCurr + C))
  rw [VariationalAnalysis.nearestPointProj_properCone_eq_proj, ← hX] at hnorm
  have hscaled := VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.mpr hα.le) hnorm
  refine ⟨α⁻¹ • ((XCurr - α • (sdpAdjointOp A yCurr + C)) - XNext), hscaled, ?_⟩
  rw [pdhgPrimalResidual_def, show (XCurr - α • (sdpAdjointOp A yCurr + C)) - XNext =
      (XCurr - XNext) - α • (sdpAdjointOp A yCurr + C) by abel,
    smul_sub α⁻¹ (XCurr - XNext), smul_smul, inv_mul_cancel₀ hα.ne', one_smul, map_sub]
  abel

/-- Dual residual formula along `pdhgStep`: for `β ≠ 0`,
`pdhgDualResidual A β XCurr st.1 yCurr st.2 =
  b - sdpForwardOp A st.1 + (1 - θ) • sdpForwardOp A (st.1 - XCurr)`. -/
theorem pdhgDualResidual_eq_of_pdhgStep {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)} {α β θ : ℝ} (hβ : β ≠ 0)
    (XCurr : Matrix.SymmFrobenius (Fin n)) (yCurr : EuclideanSpace ℝ (Fin m)) :
    let st := pdhgStep A b C α β θ XCurr yCurr
    pdhgDualResidual A β XCurr st.1 yCurr st.2 =
      b - sdpForwardOp A st.1 + (1 - θ) • sdpForwardOp A (st.1 - XCurr) := by
  dsimp only
  rw [pdhgDualResidual_def, pdhgStep_snd, sub_add_cancel_left, smul_neg, inv_smul_smul₀ hβ,
    map_add, map_smul, show XCurr - (pdhgStep A b C α β θ XCurr yCurr).1 =
      -((pdhgStep A b C α β θ XCurr yCurr).1 - XCurr) by abel, map_neg, sub_neg_eq_add,
    sub_smul, one_smul]
  abel

/-- Zero primal residual plus primal feasibility `sdpForwardOp A XNext = b` guarantees KKT
optimality `IsSdpKktPair A b C XNext yNext`. -/
theorem isSdpKktPair_of_pdhgPrimalResidual_eq_zero {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} {C XCurr XNext : Matrix.SymmFrobenius (Fin n)}
    {yCurr yNext : EuclideanSpace ℝ (Fin m)} {α : ℝ} (hα : 0 < α)
    (hX : XNext = (ProperCone.psdCone (Fin n)).proj (XCurr - α • (sdpAdjointOp A yCurr + C)))
    (hp : pdhgPrimalResidual A α XCurr XNext yCurr yNext = 0)
    (hb : sdpForwardOp A XNext = b) :
    IsSdpKktPair A b C XNext yNext := by
  obtain ⟨v, hv, hv_eq⟩ := pdhgPrimalResidual_mem_subdiff hα hX
  rw [hp] at hv_eq
  have hv_id : v = -(C + sdpAdjointOp A yNext) := by
    rw [← sub_eq_zero, show v - -(C + sdpAdjointOp A yNext) = C + v + sdpAdjointOp A yNext by abel,
      ← hv_eq]
  have hv' : -(C + sdpAdjointOp A yNext) ∈
      VariationalAnalysis.convexNormalCone (ProperCone.psdCone (Fin n) : Set _) XNext := by
    rwa [← hv_id]
  rw [VariationalAnalysis.mem_convexNormalCone_iff] at hv'
  refine ⟨hv'.1, hb, ?_, ?_⟩
  · rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    intro Z hZ
    have hin := hv'.2 (XNext + Z) ((ProperCone.psdCone (Fin n)).add_mem hv'.1 hZ)
    rwa [add_sub_cancel_left, inner_neg_left, neg_nonpos] at hin
  · have h0 := hv'.2 0 (ProperCone.psdCone (Fin n)).zero_mem
    have h2 := hv'.2 ((2 : ℝ) • XNext) ((ProperCone.psdCone (Fin n)).smul_mem hv'.1 zero_le_two)
    rw [zero_sub, inner_neg_left, inner_neg_right, neg_neg] at h0
    rw [show (2 : ℝ) • XNext - XNext = XNext by rw [two_smul]; abel, inner_neg_left,
      neg_nonpos] at h2
    linarith

/-- Vanishing primal and dual residuals at a `θ = 1` step guarantee that the output `(st.1, st.2)`
is a KKT pair `IsSdpKktPair A b C st.1 st.2`. -/
theorem isSdpKktPair_of_pdhgStep_residuals_eq_zero
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {C XCurr : Matrix.SymmFrobenius (Fin n)} {yCurr : EuclideanSpace ℝ (Fin m)}
    {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0)
    (hp : pdhgPrimalResidual A α XCurr (pdhgStep A b C α β 1 XCurr yCurr).1
      yCurr (pdhgStep A b C α β 1 XCurr yCurr).2 = 0)
    (hd : pdhgDualResidual A β XCurr (pdhgStep A b C α β 1 XCurr yCurr).1
      yCurr (pdhgStep A b C α β 1 XCurr yCurr).2 = 0) :
    IsSdpKktPair A b C (pdhgStep A b C α β 1 XCurr yCurr).1
      (pdhgStep A b C α β 1 XCurr yCurr).2 := by
  have hdual := pdhgDualResidual_eq_of_pdhgStep (A := A) (b := b) (C := C) (α := α)
    (θ := 1) hβ XCurr yCurr
  dsimp only at hdual
  rw [hd, sub_self, zero_smul, add_zero] at hdual
  exact isSdpKktPair_of_pdhgPrimalResidual_eq_zero hα rfl hp (sub_eq_zero.mp hdual.symm).symm

/-- Fixed points of `pdhgStep A b C α β θ` (`0 < α`, `β ≠ 0`) coincide exactly with KKT pairs
`IsSdpKktPair A b C X y`. -/
theorem pdhgStep_eq_self_iff_isSdpKktPair
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {C X : Matrix.SymmFrobenius (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    {α β : ℝ} (θ : ℝ) (hα : 0 < α) (hβ : β ≠ 0) :
    pdhgStep A b C α β θ X y = (X, y) ↔ IsSdpKktPair A b C X y := by
  have hf : (pdhgStep A b C α β θ X y).1 = X →
      ((pdhgStep A b C α β θ X y).2 = y ↔ sdpForwardOp A X = b) := fun hX ↦ by
    rw [pdhgStep_snd, hX, sub_self, smul_zero, add_zero, add_eq_left, smul_eq_zero,
      or_iff_right hβ, sub_eq_zero]
  rw [Prod.ext_iff, isSdpKktPair_iff_proj_eq hα, ← pdhgStep_fst (A := A) (b := b) (C := C)
    (α := α) (β := β) (θ := θ) (X := X) (y := y)]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hf h1).mp h2, h1⟩, fun ⟨hb, h1⟩ ↦ ⟨h1, (hf h1).mpr hb⟩⟩

/-- At any fixed point of `pdhgStep`, both primal and dual residuals vanish, and conversely zero
residuals at a stationary point characterize KKT optimality. -/
theorem pdhgPrimalResidual_eq_zero_and_pdhgDualResidual_eq_zero_iff
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {C X : Matrix.SymmFrobenius (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    {α β : ℝ} (θ : ℝ) (hα : 0 < α) (hβ : β ≠ 0) :
    let st := pdhgStep A b C α β θ X y
    (st.1 = X ∧ st.2 = y ∧
        pdhgPrimalResidual A α X st.1 y st.2 = 0 ∧
        pdhgDualResidual A β X st.1 y st.2 = 0) ↔
      IsSdpKktPair A b C X y := by
  dsimp only
  constructor
  · rintro ⟨h1, h2, -, -⟩
    exact (pdhgStep_eq_self_iff_isSdpKktPair θ hα hβ).mp (Prod.ext h1 h2)
  · intro hkkt
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp ((pdhgStep_eq_self_iff_isSdpKktPair θ hα hβ).mpr hkkt)
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [pdhgPrimalResidual_def, h1, h2, sub_self, sub_self, smul_zero, map_zero, sub_zero]
    · rw [pdhgDualResidual_def, h1, h2, sub_self, sub_self, smul_zero, map_zero, sub_zero]

end PDHGDefinitions

end Papers.arxiv_2402_00311
