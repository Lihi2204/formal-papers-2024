module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose C. Garay, Hannah Mohr, Daniel
   Peterseim, Christoph Zimmer, "Hierarchical Super-Localized Orthogonal Decomposition Method",
   arXiv:2407.18671v1, https://arxiv.org/abs/2407.18671v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18671.Defs
public import Papers.arxiv_2407_18671.MeshHierarchy
public import Papers.arxiv_2407_18671.PatchTrace
public import Papers.arxiv_2407_18671.StiffnessConditioning
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient

/-!
# Compression Stages of the Sparse-Compressed HSLOD Solution Operator

Formalizes the four-stage sparse compression framework and error analysis from Section 4 of
`arXiv:2407.18671`: Stage 1 (`stage1Op`), Stage 2 (`stage2Op`, Lemma 4.5, Theorem 4.6), Stage 3
(`stage3Matrix`, `stage3Op`, Eq. 4.12, CG block-column convergence, Krylov graph-distance sparsity,
repaired Cartesian CG sparsity Eq. 4.11, load-vector estimate Eq. 4.15, Theorem 4.9), and Stage 4
(`stage4Op`, repaired Eq. 4.17 `matrix-difference-2-norm-bound-by-max`, repaired Theorem 4.10).
Overall compression (Theorem 4.11, Eq. 4.19) and Remark 4.12 (`sum_levelGalerkinSol_eq_stage2Op`)
are formalized in `CompressionError.lean`.

## Main declarations

* `loadVec`, `reconstruct`, `compressedOp`, `stage1Op`, `stage2Op`, `stage3Op`, `stage4Op`:
  discrete load, reconstruction, and compressed solution operators $\mathcal{R}$, $\mathcal{L}$,
  $\hat{\mathcal{S}}$, $\check{\mathcal{S}}$, $\bar{\mathcal{S}}$, $\mathcal{S}_\epsilon$.
* `blockDiagMatrix`, `diagBlock`, `offBlockDiag`, `offBlockRow`: block-diagonal extraction and
  off-block-diagonal perturbation submatrices.
* `stage1Op_eq_galerkinSolOp`, `energyNorm_stage1Op_le`, `posDef_diagBlock_of_posDef`,
  `posDef_blockDiagMatrix_of_posDef`, `blockDiagMatrix_inv_apply`,
  `l2_opNorm_blockDiagMatrix_eq_sup_maxEigenvalue`.
* `norm_sub_blockDiag_sol_le`, `energyNorm_stage1Op_sub_stage2Op_le`: Lemma 4.5 and Theorem 4.6.
* `stage3Matrix`, `stage3Op`, `cg_block_col_error_le`, `supportFinset`, `graphReachable`,
  `support_pow_mulVec_single_subset`, `support_mem_krylovSubspace_subset`,
  `cgIterate_support_subset_graphReachable`, `card_support_cgIterate_le`,
  `card_support_stage3Matrix_col_le`, `graphReachable_cartesian_chebyshev_le`,
  `card_graphReachable_cartesian_le`, `card_support_cgIterate_cartesian_le`,
  `norm_loadVec_sq_le`, `energyNorm_compressedOp_sub_le`, `energyNorm_stage2Op_sub_stage3Op_le`,
  `l2_opNorm_blockDiag_inv_sub_stage3Matrix_le`, `energyNorm_stage2Op_sub_stage3Op_cg_le`:
  CG convergence, Krylov sparsity, repaired Eq. 4.11, and Theorem 4.9.
* `thresholdMatrix`, `discardedMatrix`, `maxRowColNNZ`, `l2_opNorm_thresholdMatrix_sub_le`,
  `maxRowColNNZ_discarded_le_orig`, `energyNorm_stage3Op_sub_stage4Op_le`: repaired Eq. 4.17
  and Theorem 4.10.

## Source correspondence

Formalizes Section 4 (`Right-Lin-Tr`, `S-hat-operator-def`, `S-check-def`,
`lem:discrading-off-block-entries`, `Error-Estimate-4`, `nnz-bound`,
`S-third-compression-operator`, `Thm:Third-compression`, `Rf-bound`,
`matrix-difference-2-norm-bound-by-max`, `Fourth-compression-operator`, and Theorem 4.10) of
`arXiv:2407.18671`.

## Formalization notes

* **Repair of `Eq. 4.11` (`nnz-bound`)**: `Eq. 4.11` states an $O(k m_j^2)$ sparsity bound
  for CG iterates on a uniform Cartesian mesh, which fails for $d = 3$ and for $d = 2$ at large $k$
  because the Chebyshev ball grows as $O(k^d m_j^d)$ (also note the Krylov path length after $k \ge
  1$
  CG steps is $k - 1$). The sharp general $d$-dimensional bound $(2^d - 1)(4(k - 1)m_j + 1)^d$ is
  proved in `card_graphReachable_cartesian_le` and `card_support_cgIterate_cartesian_le`.
* **Repair of `Eq. 4.17` (`matrix-difference-2-norm-bound-by-max`) and Theorem 4.10**: the
  manuscript defines $N_\epsilon$ using the retained thresholded matrix $\mathbb{S}_\epsilon$; the
  sharp valid factor is `maxRowColNNZ (discardedMatrix S ε)`, bounded by `maxRowColNNZ S`. See
  `Papers/arxiv-2407.18671/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2407_18671

open scoped Real InnerProductSpace ENNReal Matrix
open MeasureTheory Metric Set TopologicalSpace TauCeti

/-! ### Private Euclidean-norm and matrix helpers -/

section PrivateHelpers

open scoped Matrix.Norms.L2Operator

private lemma toLp_norm_sq_eq_dotProduct {I : Type*} [Fintype I] (x : I → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma toEuclideanLin_toLp {I J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix I J ℝ) (x : J → ℝ) :
    M.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 (M *ᵥ x) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma norm_toLp_mulVec_le {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℝ) (x : J → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ := by
  rw [← toEuclideanLin_toLp, Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.le_opNorm M.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 x)

private lemma dotProduct_mulVec_le_l2_opNorm_mul_norm_sq {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (x : I → ℝ) :
    x ⬝ᵥ M *ᵥ x ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ ^ 2 := by
  have hinner : x ⬝ᵥ M *ᵥ x = ⟪WithLp.toLp 2 x, WithLp.toLp 2 (M *ᵥ x)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
  rw [hinner]
  calc ⟪WithLp.toLp 2 x, WithLp.toLp 2 (M *ᵥ x)⟫_ℝ
      ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 (M *ᵥ x)‖ := real_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 x‖ * (‖M‖ * ‖WithLp.toLp 2 x‖) :=
          mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le M x) (norm_nonneg _)
    _ = ‖M‖ * ‖WithLp.toLp 2 x‖ ^ 2 := by ring

private lemma toLp_sigma_norm_sq {B : Type*} [Fintype B] {κ : B → Type*} [∀ ℓ, Fintype (κ ℓ)]
    (x : (Σ ℓ : B, κ ℓ) → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ ℓ : B, ‖WithLp.toLp 2 (fun i : κ ℓ ↦ x ⟨ℓ, i⟩)‖ ^ 2 := by
  simp_rw [toLp_norm_sq_eq_dotProduct, dotProduct]
  exact Fintype.sum_sigma fun p : Σ ℓ : B, κ ℓ ↦ x p * x p

private lemma matrix_mul_inv_self_of_posDef {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

private lemma matrix_inv_mul_self_of_posDef {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

private lemma exists_unit_maxEigenvector {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) :
    ∃ v : I → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ A *ᵥ v = hA.maxEigenvalue := by
  obtain ⟨k, hk⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : I → ℝ := (hA.eigenvectorBasis k).ofLp
  have hv_dot : v ⬝ᵥ v = 1 := by
    rw [← toLp_norm_sq_eq_dotProduct]
    exact (congrArg (· ^ 2) (hA.eigenvectorBasis.norm_eq_one k)).trans (one_pow 2)
  have hv_eig : A *ᵥ v = hA.maxEigenvalue • v := by simpa [v, hk] using hA.mulVec_eigenvectorBasis k
  exact ⟨v, hv_dot, by rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]⟩

end PrivateHelpers

/-! ### Section 4: Compressed Solution Operator Framework -/

section CompressionFramework

variable {n : ℕ}

/-- The load-vector map $\mathcal{R} : L^2(\Omega) \to \mathbb{R}^I$ defined by
$(\mathcal{R} f)_i = (f, \hat{\varphi}_i)_{L^2(\Omega)}$ (Eq. `Right-Lin-Tr`). -/
noncomputable def loadVec (E : EllipticCoefficient n) {I : Type*}
    (φ : I → W1p0 volume E.domain 2) (f : Lp ℝ 2 (volume.restrict E.domSet)) : I → ℝ :=
  fun i ↦ ⟪f, W1p.value (φ i : W1p volume E.domain 2)⟫_ℝ

theorem loadVec_def (E : EllipticCoefficient n) {I : Type*}
    (φ : I → W1p0 volume E.domain 2) (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    loadVec E φ f = fun i ↦ ⟪f, W1p.value (φ i : W1p volume E.domain 2)⟫_ℝ := by rfl

@[simp] theorem loadVec_apply (E : EllipticCoefficient n) {I : Type*}
    (φ : I → W1p0 volume E.domain 2) (f : Lp ℝ 2 (volume.restrict E.domSet)) (i : I) :
    loadVec E φ f i = ⟪f, W1p.value (φ i : W1p volume E.domain 2)⟫_ℝ := by rfl

/-- The linear reconstruction operator $\mathcal{L}(\mathbf{c}) = \sum_i c_i \hat{\varphi}_i$. -/
noncomputable def reconstruct {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {I : Type*} [Fintype I] (φ : I → W1p0 volume Ω 2) (c : I → ℝ) : W1p0 volume Ω 2 :=
  ∑ i : I, c i • φ i

theorem reconstruct_def {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {I : Type*} [Fintype I] (φ : I → W1p0 volume Ω 2) (c : I → ℝ) :
    reconstruct φ c = ∑ i : I, c i • φ i := by rfl

@[simp] theorem reconstruct_coe {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {I : Type*} [Fintype I] (φ : I → W1p0 volume Ω 2) (c : I → ℝ) :
    (reconstruct φ c : W1p volume Ω 2) = ∑ i : I, c i • (φ i).1 := by
  rw [reconstruct_def]
  exact Submodule.coe_sum (W1p0 volume Ω 2) (fun i ↦ c i • φ i) Finset.univ

private lemma sum_smul_add_eq {M : Type*} [AddCommGroup M] [Module ℝ M] {I : Type*} [Fintype I]
    (v : I → M) (c₁ c₂ : I → ℝ) :
    (∑ i : I, c₁ i • v i) + (∑ i : I, c₂ i • v i) = ∑ i : I, (c₁ + c₂) i • v i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.add_apply, add_smul]

private lemma sum_smul_sub_eq {M : Type*} [AddCommGroup M] [Module ℝ M] {I : Type*} [Fintype I]
    (v : I → M) (c₁ c₂ : I → ℝ) :
    (∑ i : I, c₁ i • v i) - (∑ i : I, c₂ i • v i) = ∑ i : I, (c₁ - c₂) i • v i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.sub_apply, sub_smul]

private lemma sum_smul_single_eq {M : Type*} [AddCommGroup M] [Module ℝ M] {I : Type*}
    [Fintype I] [DecidableEq I] (v : I → M) (j : I) :
    (∑ i : I, (Pi.single j (1 : ℝ) : I → ℝ) i • v i) = v j := by
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, one_smul]
  · intro i _ hne; rw [Pi.single_eq_of_ne hne, zero_smul]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Generic compressed solution operator $\mathcal{S} = \mathcal{L} \circ \mathfrak{S} \circ
\mathcal{R}$ associated with a matrix $\mathbb{S} \in \mathbb{R}^{I \times I}$. -/
noncomputable def compressedOp (E : EllipticCoefficient n) {I : Type*} [Fintype I]
    (φ : I → W1p0 volume E.domain 2) (S : Matrix I I ℝ)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) : W1p0 volume E.domain 2 :=
  reconstruct φ (S *ᵥ loadVec E φ f)

theorem compressedOp_def (E : EllipticCoefficient n) {I : Type*} [Fintype I]
    (φ : I → W1p0 volume E.domain 2) (S : Matrix I I ℝ)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    compressedOp E φ S f = reconstruct φ (S *ᵥ loadVec E φ f) := by rfl

theorem compressedOp_coe (E : EllipticCoefficient n) {I : Type*} [Fintype I]
    (φ : I → W1p0 volume E.domain 2) (S : Matrix I I ℝ)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    (compressedOp E φ S f : W1p volume E.domain 2) =
      ∑ i : I, (S *ᵥ loadVec E φ f) i • (φ i).1 := by
  simp only [compressedOp_def, reconstruct_coe]

theorem compressedOp_sub_coe (E : EllipticCoefficient n) {I : Type*} [Fintype I]
    (φ : I → W1p0 volume E.domain 2) (S₁ S₂ : Matrix I I ℝ)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    (compressedOp E φ S₁ f : W1p volume E.domain 2) -
        (compressedOp E φ S₂ f : W1p volume E.domain 2) =
      ∑ i : I, ((S₁ - S₂) *ᵥ loadVec E φ f) i • (φ i).1 := by
  calc (compressedOp E φ S₁ f : W1p volume E.domain 2) -
          (compressedOp E φ S₂ f : W1p volume E.domain 2)
      = (∑ i : I, (S₁ *ᵥ loadVec E φ f) i • (φ i).1) -
          (∑ i : I, (S₂ *ᵥ loadVec E φ f) i • (φ i).1) :=
        congrArg₂ (· - ·) (compressedOp_coe E φ S₁ f) (compressedOp_coe E φ S₂ f)
    _ = ∑ i : I, ((S₁ *ᵥ loadVec E φ f) - (S₂ *ᵥ loadVec E φ f)) i • (φ i).1 :=
        sum_smul_sub_eq (fun i ↦ (φ i).1) _ _
    _ = ∑ i : I, ((S₁ - S₂) *ᵥ loadVec E φ f) i • (φ i).1 :=
        congrArg (fun v : I → ℝ ↦ ∑ i : I, v i • (φ i).1)
          (Matrix.sub_mulVec S₁ S₂ (loadVec E φ f)).symm

/-- Stage-1 compressed solution operator $\hat{\mathcal{S}} = \mathcal{L} \circ
\hat{\mathbb{A}}_{H_L}^{-1} \circ \mathcal{R}$ (Eq. `S-hat-operator-def`). -/
noncomputable def stage1Op (E : EllipticCoefficient n) {I : Type*} [Fintype I] [DecidableEq I]
    (φ : I → W1p0 volume E.domain 2) (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    W1p0 volume E.domain 2 :=
  compressedOp E φ (stiffnessMatrix E φ)⁻¹ f

theorem stage1Op_def (E : EllipticCoefficient n) {I : Type*} [Fintype I] [DecidableEq I]
    (φ : I → W1p0 volume E.domain 2) (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    stage1Op E φ f = compressedOp E φ (stiffnessMatrix E φ)⁻¹ f := by rfl

/-- The span of a family of $H^1_0(\Omega)$ basis functions lies inside $H^1_0(\Omega)$. -/
theorem span_basis_le_w1p0 {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {I : Type*}
    (φ : I → W1p0 volume Ω 2) :
    Submodule.span ℝ (Set.range fun i : I ↦ (φ i).1) ≤ W1p0 volume Ω 2 := by
  rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (φ i).2

/-- The span of a finite family of $H^1_0(\Omega)$ basis functions is closed in $H^1(\Omega)$. -/
theorem isClosed_span_basis {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {I : Type*} [Finite I]
    (φ : I → W1p0 volume Ω 2) :
    IsClosed (Submodule.span ℝ (Set.range fun i : I ↦ (φ i).1) : Set (W1p volume Ω 2)) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun i : I ↦ (φ i).1)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  exact Submodule.isClosed_of_finiteDimensional _

private lemma dotProduct_add_single_sub {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (c : I → ℝ) (j : I) :
    (c + Pi.single j (1 : ℝ)) ⬝ᵥ A *ᵥ (c + Pi.single j (1 : ℝ)) -
      c ⬝ᵥ A *ᵥ c - (Pi.single j (1 : ℝ)) ⬝ᵥ A *ᵥ (Pi.single j (1 : ℝ)) =
      2 * (A *ᵥ c) j := by
  have he1 : Pi.single j (1 : ℝ) ⬝ᵥ A *ᵥ c = (A *ᵥ c) j := by
    simp [dotProduct, Pi.single_apply]
  have he2 : c ⬝ᵥ A *ᵥ Pi.single j (1 : ℝ) = (A *ᵥ c) j := by
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : A i j = A j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq j) i
    rw [hij, mul_comm]
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, he1, he2]
  ring

private lemma energyNorm_reconstruct_sq (E : EllipticCoefficient n) {I : Type*} [Fintype I]
    (φ : I → W1p0 volume E.domain 2) (c : I → ℝ) :
    E.energyNorm (reconstruct φ c : W1p volume E.domain 2) ^ 2 =
      c ⬝ᵥ stiffnessMatrix E φ *ᵥ c := by
  rw [reconstruct_coe]
  exact energyNorm_sum_smul_sq_eq_dotProduct E φ c

private lemma energyForm_reconstruct_basis (E : EllipticCoefficient n) {I : Type*} [Fintype I]
    (φ : I → W1p0 volume E.domain 2) (c : I → ℝ) (j : I) :
    E.energyForm (reconstruct φ c : W1p volume E.domain 2) (φ j).1 =
      (stiffnessMatrix E φ *ᵥ c) j := by
  classical
  have hpol := E.energyForm_add_self (reconstruct φ c : W1p volume E.domain 2) (φ j).1
  have hsum : (reconstruct φ c : W1p volume E.domain 2) + (φ j).1 =
      ∑ i : I, (c + (Pi.single j (1 : ℝ) : I → ℝ)) i • (φ i).1 := by
    calc (reconstruct φ c : W1p volume E.domain 2) + (φ j).1
        = (∑ i : I, c i • (φ i).1) +
            (∑ i : I, (Pi.single j (1 : ℝ) : I → ℝ) i • (φ i).1) :=
          congrArg₂ (· + ·) (reconstruct_coe φ c) (sum_smul_single_eq (fun i ↦ (φ i).1) j).symm
      _ = ∑ i : I, (c + (Pi.single j (1 : ℝ) : I → ℝ)) i • (φ i).1 :=
          sum_smul_add_eq (fun i ↦ (φ i).1) c (Pi.single j (1 : ℝ) : I → ℝ)
  have hu : E.energyForm (reconstruct φ c : W1p volume E.domain 2)
      (reconstruct φ c : W1p volume E.domain 2) = c ⬝ᵥ stiffnessMatrix E φ *ᵥ c :=
    (E.energyNorm_sq _).symm.trans (energyNorm_reconstruct_sq E φ c)
  have hv : E.energyForm (φ j).1 (φ j).1 =
      (Pi.single j (1 : ℝ) : I → ℝ) ⬝ᵥ stiffnessMatrix E φ *ᵥ (Pi.single j (1 : ℝ) : I → ℝ) :=
    (E.energyNorm_sq (φ j).1).symm.trans <|
      (congrArg (fun x ↦ E.energyNorm x ^ 2)
        (sum_smul_single_eq (fun i ↦ (φ i).1) j).symm).trans
        (energyNorm_sum_smul_sq_eq_dotProduct E φ (Pi.single j (1 : ℝ) : I → ℝ))
  have huv : E.energyForm ((reconstruct φ c : W1p volume E.domain 2) + (φ j).1)
      ((reconstruct φ c : W1p volume E.domain 2) + (φ j).1) =
      (c + (Pi.single j (1 : ℝ) : I → ℝ)) ⬝ᵥ
        stiffnessMatrix E φ *ᵥ (c + (Pi.single j (1 : ℝ) : I → ℝ)) :=
    (E.energyNorm_sq _).symm.trans <|
      (congrArg (fun x ↦ E.energyNorm x ^ 2) hsum).trans
        (energyNorm_sum_smul_sq_eq_dotProduct E φ (c + (Pi.single j (1 : ℝ) : I → ℝ)))
  have hdiff := dotProduct_add_single_sub (stiffnessMatrix_isHermitian E φ) c j
  linarith

private lemma energyForm_stage1Op_basis (E : EllipticCoefficient n) {I : Type*} [Fintype I]
    [DecidableEq I] {φ : I → W1p0 volume E.domain 2} (hφ : LinearIndependent ℝ φ)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) (j : I) :
    E.energyForm (stage1Op E φ f : W1p volume E.domain 2) (φ j).1 =
      ⟪f, W1p.value (φ j).1⟫_ℝ := by
  have hA : (stiffnessMatrix E φ).PosDef := stiffnessMatrix_posDef_of_linearIndependent E hφ
  have h1 : E.energyForm (stage1Op E φ f : W1p volume E.domain 2) (φ j).1 =
      (stiffnessMatrix E φ *ᵥ ((stiffnessMatrix E φ)⁻¹ *ᵥ loadVec E φ f)) j := by
    rw [stage1Op_def, compressedOp_def]
    exact energyForm_reconstruct_basis E φ _ j
  have h2 : stiffnessMatrix E φ *ᵥ ((stiffnessMatrix E φ)⁻¹ *ᵥ loadVec E φ f) =
      loadVec E φ f := by
    rw [Matrix.mulVec_mulVec, matrix_mul_inv_self_of_posDef hA, Matrix.one_mulVec]
  rw [h1, h2, loadVec_apply]

private lemma energyForm_eq_inner_of_mem_span (E : EllipticCoefficient n) {I : Type*}
    (φ : I → W1p0 volume E.domain 2) (f : Lp ℝ 2 (volume.restrict E.domSet))
    (u : W1p volume E.domain 2)
    (hbasis : ∀ j : I, E.energyForm u (φ j).1 = ⟪f, W1p.value (φ j).1⟫_ℝ)
    {v : W1p volume E.domain 2}
    (hv : v ∈ Submodule.span ℝ (Set.range fun i : I ↦ (φ i).1)) :
    E.energyForm u v = ⟪f, W1p.value v⟫_ℝ := by
  induction hv using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨j, rfl⟩; exact hbasis j
  | zero => rw [E.energyForm_zero_right, ← W1p.valueL_apply, map_zero, inner_zero_right]
  | add x y _ _ hx hy =>
      rw [E.energyForm_add_right, ← W1p.valueL_apply, map_add, W1p.valueL_apply,
        W1p.valueL_apply, inner_add_right, hx, hy]
  | smul a x _ hx =>
      rw [E.energyForm_smul_right, ← W1p.valueL_apply, map_smul, W1p.valueL_apply,
        real_inner_smul_right, hx]

private lemma mem_span_reconstruct_coe (E : EllipticCoefficient n) {I : Type*} [Fintype I]
    (φ : I → W1p0 volume E.domain 2) (c : I → ℝ) :
    (reconstruct φ c : W1p volume E.domain 2) ∈
      Submodule.span ℝ (Set.range fun i : I ↦ (φ i).1) := by
  rw [reconstruct_coe]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Equivalence of Stage 1 and Galerkin solution**: when `φ` is linearly independent,
$\hat{\mathcal{S}} f$ coincides with the Galerkin solution in $\mathrm{span}\{\hat{\varphi}_i\}$.
-/
theorem stage1Op_eq_galerkinSolOp (E : EllipticCoefficient n) {I : Type*} [Fintype I]
    [DecidableEq I] {φ : I → W1p0 volume E.domain 2} (hφ : LinearIndependent ℝ φ)
    (hW : Submodule.span ℝ (Set.range fun i : I ↦ (φ i).1) ≤ W1p0 volume E.domain 2)
    (hclosed : IsClosed (Submodule.span ℝ (Set.range fun i : I ↦ (φ i).1) :
      Set (W1p volume E.domain 2)))
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    (stage1Op E φ f : W1p volume E.domain 2) = (E.galerkinSolOp _ hW hclosed f).1 := by
  have hmem : (stage1Op E φ f : W1p volume E.domain 2) ∈
      Submodule.span ℝ (Set.range fun i : I ↦ (φ i).1) := by
    rw [stage1Op_def, compressedOp_def]
    exact mem_span_reconstruct_coe E φ _
  have hvar : ∀ v ∈ Submodule.span ℝ (Set.range fun i : I ↦ (φ i).1),
      E.energyForm (stage1Op E φ f : W1p volume E.domain 2) v = ⟪f, W1p.value v⟫_ℝ :=
    fun _ hv ↦ energyForm_eq_inner_of_mem_span E φ f _
      (energyForm_stage1Op_basis E hφ f) hv
  exact congrArg Subtype.val
    (E.eq_galerkinSolOp _ hW hclosed
      (u := ⟨(stage1Op E φ f : W1p volume E.domain 2), hmem⟩) hvar)

/-- Energy stability bound for the Stage-1 operator:
$\|\hat{\mathcal{S}} f\|_a \le \frac{\mathrm{diam}(\Omega)}{\pi \sqrt{\alpha}} \|f\|_{L^2(\Omega)}$.
-/
theorem energyNorm_stage1Op_le (E : EllipticCoefficient n) {I : Type*} [Fintype I] [DecidableEq I]
    {φ : I → W1p0 volume E.domain 2} (hφ : LinearIndependent ℝ φ)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    E.energyNorm (stage1Op E φ f : W1p volume E.domain 2) ≤
      (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖ := by
  rw [stage1Op_eq_galerkinSolOp E hφ (span_basis_le_w1p0 φ) (isClosed_span_basis φ) f]
  exact E.energyNorm_galerkinSolOp_le _ (span_basis_le_w1p0 φ) (isClosed_span_basis φ) f

end CompressionFramework

/-! ### Block-diagonal extraction, spectral bounds, and inverse structure -/

section BlockDiagStructure

open scoped Matrix.Norms.L2Operator

variable {B : Type*} {κ : B → Type*}

/-- The block-diagonal matrix $\bar{\mathbf{A}}$ retaining only entries with $\ell_1 = \ell_2$. -/
def blockDiagMatrix [DecidableEq B] (A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) :
    Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then A p q else 0

theorem blockDiagMatrix_def [DecidableEq B] (A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) :
    blockDiagMatrix A = Matrix.of fun p q ↦ if p.1 = q.1 then A p q else 0 := by rfl

@[simp] theorem blockDiagMatrix_apply [DecidableEq B]
    (A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) (p q : Σ ℓ : B, κ ℓ) :
    blockDiagMatrix A p q = if p.1 = q.1 then A p q else 0 := by rfl

/-- The $\ell$-th diagonal block $\mathbf{A}_{\ell\ell}$ of a block-indexed matrix $\mathbf{A}$. -/
def diagBlock (A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) (ℓ : B) : Matrix (κ ℓ) (κ ℓ) ℝ :=
  Matrix.of fun i j ↦ A ⟨ℓ, i⟩ ⟨ℓ, j⟩

theorem diagBlock_def (A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) (ℓ : B) :
    diagBlock A ℓ = Matrix.of fun i j ↦ A ⟨ℓ, i⟩ ⟨ℓ, j⟩ := by rfl

@[simp] theorem diagBlock_apply (A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) (ℓ : B)
    (i j : κ ℓ) : diagBlock A ℓ i j = A ⟨ℓ, i⟩ ⟨ℓ, j⟩ := by rfl

/-- The off-block-diagonal perturbation matrix $\delta = \mathbf{A} - \bar{\mathbf{A}}$. -/
def offBlockDiag [DecidableEq B] (A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) :
    Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ :=
  A - blockDiagMatrix A

theorem offBlockDiag_def [DecidableEq B] (A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) :
    offBlockDiag A = A - blockDiagMatrix A := by rfl

@[simp] theorem offBlockDiag_apply [DecidableEq B]
    (A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) (p q : Σ ℓ : B, κ ℓ) :
    offBlockDiag A p q = if p.1 = q.1 then 0 else A p q := by
  simp only [offBlockDiag_def, Matrix.sub_apply, blockDiagMatrix_apply]; split_ifs <;> simp

/-- The $\ell$-th block row $\delta_{\ell}$ of the off-block-diagonal perturbation
$\delta = \mathbf{A} - \bar{\mathbf{A}}$. -/
def offBlockRow [DecidableEq B] (A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) (ℓ : B) :
    Matrix (κ ℓ) (Σ ℓ' : B, κ ℓ') ℝ :=
  Matrix.of fun i q ↦ offBlockDiag A ⟨ℓ, i⟩ q

theorem offBlockRow_def [DecidableEq B] (A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) (ℓ : B) :
    offBlockRow A ℓ = Matrix.of fun i q ↦ offBlockDiag A ⟨ℓ, i⟩ q := by rfl

@[simp] theorem offBlockRow_apply [DecidableEq B]
    (A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) (ℓ : B) (i : κ ℓ) (q : Σ ℓ' : B, κ ℓ') :
    offBlockRow A ℓ i q = offBlockDiag A ⟨ℓ, i⟩ q := by rfl

/-- Stage-2 compressed solution operator $\check{\mathcal{S}} = \mathcal{L} \circ
\check{\mathbb{A}}_{H_L}^{-1} \circ \mathcal{R}$ (Eq. `S-check-def`). -/
noncomputable def stage2Op {n : ℕ} [Fintype B] [DecidableEq B]
    [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    (E : EllipticCoefficient n) (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) : W1p0 volume E.domain 2 :=
  compressedOp E φ (blockDiagMatrix (stiffnessMatrix E φ))⁻¹ f

theorem stage2Op_def {n : ℕ} [Fintype B] [DecidableEq B]
    [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    (E : EllipticCoefficient n) (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    stage2Op E φ f = compressedOp E φ (blockDiagMatrix (stiffnessMatrix E φ))⁻¹ f := by rfl

private lemma isHermitian_diagBlock_of_isHermitian
    {A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ} (hA : A.IsHermitian) (ℓ : B) :
    (diagBlock A ℓ).IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq ⟨ℓ, i⟩) ⟨ℓ, j⟩

private lemma isHermitian_blockDiagMatrix_of_isHermitian [DecidableEq B]
    {A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ} (hA : A.IsHermitian) :
    (blockDiagMatrix A).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, blockDiagMatrix_apply]
  by_cases h : p.1 = q.1
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h.symm h',
      ite_eq_left_iff.mpr fun h' ↦ absurd h h']
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq p) q
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm h,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

private lemma blockDiagMatrix_mulVec_apply [Fintype B] [DecidableEq B] [∀ ℓ, Fintype (κ ℓ)]
    (A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) (x : (Σ ℓ : B, κ ℓ) → ℝ) (ℓ : B) (i : κ ℓ) :
    (blockDiagMatrix A *ᵥ x) ⟨ℓ, i⟩ = (diagBlock A ℓ *ᵥ fun j ↦ x ⟨ℓ, j⟩) i := by
  simp only [Matrix.mulVec, dotProduct, blockDiagMatrix_apply, diagBlock_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single ℓ]
  · simp
  · intro ℓ' _ hne; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

private lemma dotProduct_blockDiagMatrix_mulVec [Fintype B] [DecidableEq B] [∀ ℓ, Fintype (κ ℓ)]
    (A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) (x : (Σ ℓ : B, κ ℓ) → ℝ) :
    x ⬝ᵥ blockDiagMatrix A *ᵥ x =
      ∑ ℓ : B, (fun i ↦ x ⟨ℓ, i⟩) ⬝ᵥ diagBlock A ℓ *ᵥ (fun i ↦ x ⟨ℓ, i⟩) := by
  rw [dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [blockDiagMatrix_mulVec_apply]

private def extendBlockVec [DecidableEq B] (ℓ : B) (x : κ ℓ → ℝ) : (Σ ℓ' : B, κ ℓ') → ℝ :=
  fun p ↦ if h : p.1 = ℓ then x (h ▸ p.2) else 0

private lemma dotProduct_extendBlockVec_self [Fintype B] [DecidableEq B] [∀ ℓ, Fintype (κ ℓ)]
    (ℓ : B) (x : κ ℓ → ℝ) : extendBlockVec ℓ x ⬝ᵥ extendBlockVec ℓ x = x ⬝ᵥ x := by
  rw [dotProduct, Fintype.sum_sigma, Finset.sum_eq_single ℓ]
  · simp [extendBlockVec, dotProduct]
  · intro ℓ' _ hne; exact Finset.sum_eq_zero fun j _ ↦ by simp [extendBlockVec, hne]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

private lemma dotProduct_extendBlockVec_mulVec [Fintype B] [DecidableEq B] [∀ ℓ, Fintype (κ ℓ)]
    (A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) (ℓ : B) (x : κ ℓ → ℝ) :
    extendBlockVec ℓ x ⬝ᵥ A *ᵥ extendBlockVec ℓ x = x ⬝ᵥ diagBlock A ℓ *ᵥ x := by
  rw [dotProduct, Fintype.sum_sigma, Finset.sum_eq_single ℓ]
  · simp only [extendBlockVec, dite_true, dotProduct, Matrix.mulVec, diagBlock_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (x i * ·) ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single ℓ]
    · simp
    · intro ℓ' _ hne; exact Finset.sum_eq_zero fun j _ ↦ by simp [hne]
    · intro h; exact absurd (Finset.mem_univ ℓ) h
  · intro ℓ' _ hne; exact Finset.sum_eq_zero fun j _ ↦ by simp [extendBlockVec, hne]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

/-- Every principal diagonal block $\mathbf{A}_{\ell\ell}$ of an SPD matrix $\mathbf{A}$ is SPD.
-/
theorem posDef_diagBlock_of_posDef [Finite B] [∀ ℓ, Finite (κ ℓ)]
    {A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ} (hA : A.PosDef) (ℓ : B) :
    (diagBlock A ℓ).PosDef := by
  classical
  have := Fintype.ofFinite B
  have := fun ℓ' ↦ Fintype.ofFinite (κ ℓ')
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_diagBlock_of_isHermitian hA.isHermitian ℓ, fun x hx ↦ ?_⟩
  rw [star_trivial, ← dotProduct_extendBlockVec_mulVec A ℓ x]
  have hy_ne : extendBlockVec ℓ x ≠ 0 := fun h0 ↦ hx <| funext fun i ↦ by
    simpa [extendBlockVec] using congrFun h0 ⟨ℓ, i⟩
  simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hy_ne

/-- The block-diagonal truncation $\bar{\mathbf{A}}$ of an SPD matrix $\mathbf{A}$ is SPD. -/
theorem posDef_blockDiagMatrix_of_posDef [Finite B] [DecidableEq B] [∀ ℓ, Finite (κ ℓ)]
    {A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ} (hA : A.PosDef) :
    (blockDiagMatrix A).PosDef := by
  have := Fintype.ofFinite B
  have := fun ℓ' ↦ Fintype.ofFinite (κ ℓ')
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_blockDiagMatrix_of_isHermitian hA.isHermitian, fun x hx ↦ ?_⟩
  rw [star_trivial, dotProduct_blockDiagMatrix_mulVec]
  have hex : ∃ ℓ₀ : B, (fun i : κ ℓ₀ ↦ x ⟨ℓ₀, i⟩) ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hx (funext fun ⟨ℓ, i⟩ ↦ congrFun (hnone ℓ) i)
  rcases hex with ⟨ℓ₀, hℓ₀⟩
  have hnonneg : ∀ ℓ : B,
      0 ≤ (fun i : κ ℓ ↦ x ⟨ℓ, i⟩) ⬝ᵥ diagBlock A ℓ *ᵥ (fun i : κ ℓ ↦ x ⟨ℓ, i⟩) := fun ℓ ↦ by
    simpa [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (posDef_diagBlock_of_posDef hA ℓ).posSemidef).2 _
  have hpos : 0 < (fun i : κ ℓ₀ ↦ x ⟨ℓ₀, i⟩) ⬝ᵥ diagBlock A ℓ₀ *ᵥ (fun i : κ ℓ₀ ↦ x ⟨ℓ₀, i⟩) := by
    simpa [star_trivial] using
      (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_diagBlock_of_posDef hA ℓ₀)).2 hℓ₀
  exact Finset.sum_pos' (fun ℓ _ ↦ hnonneg ℓ) ⟨ℓ₀, Finset.mem_univ ℓ₀, hpos⟩

/-- The inverse of a positive-definite block-diagonal matrix is block-diagonal with blocks
$\mathbf{A}_{\ell\ell}^{-1}$. -/
theorem blockDiagMatrix_inv_apply [Fintype B] [DecidableEq B]
    [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    {A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ} (hA : A.PosDef)
    (ℓ₁ : B) (i : κ ℓ₁) (ℓ₂ : B) (j : κ ℓ₂) :
    (blockDiagMatrix A)⁻¹ ⟨ℓ₁, i⟩ ⟨ℓ₂, j⟩ =
      if h : ℓ₁ = ℓ₂ then (diagBlock A ℓ₁)⁻¹ i (h ▸ j) else 0 := by
  let M : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ :=
    Matrix.of fun p q ↦ if h : p.1 = q.1 then (diagBlock A p.1)⁻¹ p.2 (h ▸ q.2) else 0
  have hmul : blockDiagMatrix A * M = 1 := by
    ext ⟨a, ia⟩ ⟨b, ib⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab
        have hinv := matrix_mul_inv_self_of_posDef (posDef_diagBlock_of_posDef hA a)
        simpa [M, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hinv ia) ib
      · simp [M, hab]
    · intro c _ hca; exact Finset.sum_eq_zero fun ic _ ↦ by simp [Ne.symm hca]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [Matrix.inv_eq_right_inv hmul]; rfl

/-- Spectral norm of an SPD block-diagonal matrix:
$\|\bar{\mathbf{A}}\|_2 = \max_{\ell} \lambda_{\max}(\mathbf{A}_{\ell\ell})$. -/
theorem l2_opNorm_blockDiagMatrix_eq_sup_maxEigenvalue [Fintype B] [DecidableEq B] [Nonempty B]
    [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)] [∀ ℓ, Nonempty (κ ℓ)]
    {A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ} (hA : A.PosDef) :
    ‖blockDiagMatrix A‖ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun ℓ ↦ (posDef_diagBlock_of_posDef hA ℓ).isHermitian.maxEigenvalue) := by
  let hBD : (blockDiagMatrix A).PosDef := posDef_blockDiagMatrix_of_posDef hA
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun ℓ ↦ (posDef_diagBlock_of_posDef hA ℓ).isHermitian.maxEigenvalue)
  have : Nonempty (Σ ℓ : B, κ ℓ) := by
    obtain ⟨ℓ₀⟩ := ‹Nonempty B›; obtain ⟨i₀⟩ := ‹∀ ℓ, Nonempty (κ ℓ)› ℓ₀; exact ⟨⟨ℓ₀, i₀⟩⟩
  rw [hBD.posSemidef.l2_opNorm_eq_maxEigenvalue]
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv_dot, hquad⟩ := exists_unit_maxEigenvector hBD.isHermitian
    rw [← hquad, dotProduct_blockDiagMatrix_mulVec]
    calc ∑ ℓ : B, (fun i ↦ v ⟨ℓ, i⟩) ⬝ᵥ diagBlock A ℓ *ᵥ (fun i ↦ v ⟨ℓ, i⟩)
        ≤ ∑ ℓ : B, (posDef_diagBlock_of_posDef hA ℓ).isHermitian.maxEigenvalue *
            ((fun i ↦ v ⟨ℓ, i⟩) ⬝ᵥ fun i ↦ v ⟨ℓ, i⟩) :=
          Finset.sum_le_sum fun ℓ _ ↦
            (posDef_diagBlock_of_posDef hA ℓ).isHermitian.dotProduct_le_maxEigenvalue_mul _
      _ ≤ ∑ ℓ : B, M * ((fun i ↦ v ⟨ℓ, i⟩) ⬝ᵥ fun i ↦ v ⟨ℓ, i⟩) :=
          Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun ℓ' ↦ (posDef_diagBlock_of_posDef hA ℓ').isHermitian.maxEigenvalue)
              (Finset.mem_univ ℓ)) (by rw [← toLp_norm_sq_eq_dotProduct]; exact sq_nonneg _)
      _ = M * (v ⬝ᵥ v) := by rw [← Finset.mul_sum, dotProduct, Fintype.sum_sigma]; rfl
      _ = M := by rw [hv_dot, mul_one]
  · refine Finset.sup'_le Finset.univ_nonempty _ fun ℓ _ ↦ ?_
    obtain ⟨u, hu_dot, hq_u⟩ :=
      exists_unit_maxEigenvector (posDef_diagBlock_of_posDef hA ℓ).isHermitian
    have hle := hBD.isHermitian.dotProduct_le_maxEigenvalue_mul (extendBlockVec ℓ u)
    have hdiag_bd : diagBlock (blockDiagMatrix A) ℓ = diagBlock A ℓ := by ext i j; simp
    rwa [dotProduct_extendBlockVec_mulVec, hdiag_bd, hq_u,
      dotProduct_extendBlockVec_self, hu_dot, mul_one] at hle

end BlockDiagStructure

/-! ### Section 4.2: Lemma 4.5 and Theorem 4.6 -/

section Stage2Error

open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
  {κ : B → Type*} [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]

private lemma energyNorm_sum_sq_le_block_add_off (E : EllipticCoefficient n)
    (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2) (c : (Σ ℓ : B, κ ℓ) → ℝ) :
    E.energyNorm (∑ p : Σ ℓ : B, κ ℓ, c p • (φ p).1) ^ 2 ≤
      (‖blockDiagMatrix (stiffnessMatrix E φ)‖ + ‖offBlockDiag (stiffnessMatrix E φ)‖) *
        ‖WithLp.toLp 2 c‖ ^ 2 := by
  let A := stiffnessMatrix E φ
  rw [energyNorm_sum_smul_sq_eq_dotProduct]
  have hsplit : stiffnessMatrix E φ = blockDiagMatrix A + offBlockDiag A := by
    rw [offBlockDiag_def, add_sub_cancel]
  conv_lhs => rw [hsplit]
  rw [Matrix.add_mulVec, dotProduct_add, add_mul]
  exact add_le_add (dotProduct_mulVec_le_l2_opNorm_mul_norm_sq _ c)
    (dotProduct_mulVec_le_l2_opNorm_mul_norm_sq _ c)

/-- **Lemma 4.5 (`lem:discrading-off-block-entries`, Eq. `Error-Estimate-Perturbed-LinSys`)**:
for an SPD matrix $\mathbf{A}$, block-diagonal truncation $\bar{\mathbf{A}}$, and solutions
$\mathbf{A}\mathbf{x} = \mathbf{b}$ and $\bar{\mathbf{A}}\bar{\mathbf{x}} = \mathbf{b}$,
$$\|\mathbf{x} - \bar{\mathbf{x}}\|_2 \le
  \Bigl(\sum_\ell \lambda_{\min}(\mathbf{A}_{\ell\ell})^{-2}
    \|\delta_\ell\|_2^2 \|\mathbf{x}\|_2^2\Bigr)^{1/2}.$$ -/
theorem norm_sub_blockDiag_sol_le [∀ ℓ, Nonempty (κ ℓ)]
    {A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ} (hA : A.PosDef)
    {b x xbar : (Σ ℓ : B, κ ℓ) → ℝ}
    (hx : A *ᵥ x = b) (hxbar : blockDiagMatrix A *ᵥ xbar = b) :
    ‖WithLp.toLp 2 (x - xbar)‖ ≤
      Real.sqrt (∑ ℓ : B,
        ((posDef_diagBlock_of_posDef hA ℓ).isHermitian.minEigenvalue)⁻¹ ^ 2 *
          ‖offBlockRow A ℓ‖ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [toLp_sigma_norm_sq]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hAℓ : (diagBlock A ℓ).PosDef := posDef_diagBlock_of_posDef hA ℓ
  have hsys : diagBlock A ℓ *ᵥ (fun i : κ ℓ ↦ (x - xbar) ⟨ℓ, i⟩) = -(offBlockRow A ℓ *ᵥ x) := by
    funext i
    have h1 : (A *ᵥ x) ⟨ℓ, i⟩ = (blockDiagMatrix A *ᵥ xbar) ⟨ℓ, i⟩ := by rw [hx, hxbar]
    have h2 : (A *ᵥ x) ⟨ℓ, i⟩ =
        (blockDiagMatrix A *ᵥ x) ⟨ℓ, i⟩ + (offBlockRow A ℓ *ᵥ x) i := by
      have hsplit : A = blockDiagMatrix A + offBlockDiag A := by
        rw [offBlockDiag_def, add_sub_cancel]
      conv_lhs => rw [hsplit, Matrix.add_mulVec, Pi.add_apply]
      rfl
    have h4 : (diagBlock A ℓ *ᵥ (fun j : κ ℓ ↦ (x - xbar) ⟨ℓ, j⟩)) i =
        (blockDiagMatrix A *ᵥ x) ⟨ℓ, i⟩ - (blockDiagMatrix A *ᵥ xbar) ⟨ℓ, i⟩ := by
      rw [blockDiagMatrix_mulVec_apply, blockDiagMatrix_mulVec_apply, ← Pi.sub_apply,
        ← Matrix.mulVec_sub]; rfl
    rw [Pi.neg_apply, h4]; linarith
  have hdiff : (fun i : κ ℓ ↦ (x - xbar) ⟨ℓ, i⟩) =
      -((diagBlock A ℓ)⁻¹ *ᵥ (offBlockRow A ℓ *ᵥ x)) := by
    have hmul := congrArg ((diagBlock A ℓ)⁻¹ *ᵥ ·) hsys
    rwa [Matrix.mulVec_mulVec, matrix_inv_mul_self_of_posDef hAℓ, Matrix.one_mulVec,
      Matrix.mulVec_neg] at hmul
  have hnorm : ‖WithLp.toLp 2 (fun i : κ ℓ ↦ (x - xbar) ⟨ℓ, i⟩)‖ ≤
      hAℓ.isHermitian.minEigenvalue⁻¹ * ‖offBlockRow A ℓ‖ * ‖WithLp.toLp 2 x‖ := by
    rw [hdiff, show WithLp.toLp 2 (-((diagBlock A ℓ)⁻¹ *ᵥ (offBlockRow A ℓ *ᵥ x))) =
        -WithLp.toLp 2 ((diagBlock A ℓ)⁻¹ *ᵥ (offBlockRow A ℓ *ᵥ x)) from rfl, norm_neg]
    calc ‖WithLp.toLp 2 ((diagBlock A ℓ)⁻¹ *ᵥ (offBlockRow A ℓ *ᵥ x))‖
        ≤ ‖(diagBlock A ℓ)⁻¹‖ * ‖WithLp.toLp 2 (offBlockRow A ℓ *ᵥ x)‖ := norm_toLp_mulVec_le _ _
      _ = hAℓ.isHermitian.minEigenvalue⁻¹ * ‖WithLp.toLp 2 (offBlockRow A ℓ *ᵥ x)‖ := by
            rw [hAℓ.l2_opNorm_inv_eq_inv_minEigenvalue]
      _ ≤ hAℓ.isHermitian.minEigenvalue⁻¹ * (‖offBlockRow A ℓ‖ * ‖WithLp.toLp 2 x‖) :=
            mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le _ _)
              (inv_nonneg.mpr hAℓ.minEigenvalue_pos.le)
      _ = hAℓ.isHermitian.minEigenvalue⁻¹ * ‖offBlockRow A ℓ‖ * ‖WithLp.toLp 2 x‖ := by ring
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

private lemma energyNorm_compressedOp_sub_sq_le (E : EllipticCoefficient n)
    (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2)
    (S₁ S₂ : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    E.energyNorm ((compressedOp E φ S₁ f : W1p volume E.domain 2) -
        (compressedOp E φ S₂ f : W1p volume E.domain 2)) ^ 2 ≤
      (‖blockDiagMatrix (stiffnessMatrix E φ)‖ + ‖offBlockDiag (stiffnessMatrix E φ)‖) *
        ‖WithLp.toLp 2 ((S₁ - S₂) *ᵥ loadVec E φ f)‖ ^ 2 := by
  rw [compressedOp_sub_coe]
  exact energyNorm_sum_sq_le_block_add_off E φ _

private lemma norm_sub_blockDiag_inv_mulVec_sq_le [∀ ℓ, Nonempty (κ ℓ)]
    {A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ} (hA : A.PosDef)
    (b : (Σ ℓ : B, κ ℓ) → ℝ) :
    ‖WithLp.toLp 2 ((A⁻¹ - (blockDiagMatrix A)⁻¹) *ᵥ b)‖ ^ 2 ≤
      (∑ ℓ : B, ‖offBlockRow A ℓ‖ ^ 2 /
        (posDef_diagBlock_of_posDef hA ℓ).isHermitian.minEigenvalue ^ 2) *
        ‖WithLp.toLp 2 (A⁻¹ *ᵥ b)‖ ^ 2 := by
  have hBD : (blockDiagMatrix A).PosDef := posDef_blockDiagMatrix_of_posDef hA
  have hc₁ : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, matrix_mul_inv_self_of_posDef hA, Matrix.one_mulVec]
  have hc₂ : blockDiagMatrix A *ᵥ ((blockDiagMatrix A)⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, matrix_mul_inv_self_of_posDef hBD, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_blockDiag_sol_le hA hc₁ hc₂) 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hsq
  refine hsq.trans_eq ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_stage1Coeff_sq_le {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (E : EllipticCoefficient n) {φ : I → W1p0 volume E.domain 2}
    (hφ : LinearIndependent ℝ φ) (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    let hA : (stiffnessMatrix E φ).PosDef := stiffnessMatrix_posDef_of_linearIndependent E hφ
    ‖WithLp.toLp 2 ((stiffnessMatrix E φ)⁻¹ *ᵥ loadVec E φ f)‖ ^ 2 ≤
      (Metric.diam E.domSet * ‖f‖ /
        (π * Real.sqrt (hA.isHermitian.minEigenvalue * E.alpha))) ^ 2 := by
  intro hA
  have hmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  have hlow : hA.isHermitian.minEigenvalue *
      ‖WithLp.toLp 2 ((stiffnessMatrix E φ)⁻¹ *ᵥ loadVec E φ f)‖ ^ 2 ≤
      E.energyNorm (stage1Op E φ f : W1p volume E.domain 2) ^ 2 := by
    rw [toLp_norm_sq_eq_dotProduct, stage1Op_def, compressedOp_coe,
      energyNorm_sum_smul_sq_eq_dotProduct]
    exact hA.isHermitian.minEigenvalue_mul_dotProduct_le _
  have hstab := pow_le_pow_left₀ (E.energyNorm_nonneg _) (energyNorm_stage1Op_le E hφ f) 2
  refine ((le_div_iff₀' hmin_pos).mpr (hlow.trans hstab)).trans_eq ?_
  simp only [div_pow, mul_pow,
    Real.sq_sqrt (mul_nonneg hmin_pos.le E.alpha_pos.le), Real.sq_sqrt E.alpha_pos.le]
  field_simp [Real.pi_pos.ne', E.alpha_pos.ne', hmin_pos.ne']

private lemma le_sqrt_mul_of_sq_le_chain {e M d S c R : ℝ}
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hR : 0 ≤ R)
    (h1 : e ^ 2 ≤ M * d) (h2 : d ≤ S * c) (h3 : c ≤ R ^ 2) :
    e ≤ Real.sqrt (M * S) * R := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hR)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hM hS)]
  calc e ^ 2 ≤ M * d := h1
    _ ≤ M * (S * c) := mul_le_mul_of_nonneg_left h2 hM
    _ = M * S * c := by ring
    _ ≤ M * S * R ^ 2 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hM hS)

/-- **Theorem 4.6 (`Error-Estimate-4`)**: energy-norm error between Stage 1 ($\hat{\mathcal{S}}$)
and Stage 2 ($\check{\mathcal{S}}$) when discarding off-block-diagonal stiffness entries. -/
theorem energyNorm_stage1Op_sub_stage2Op_le [Nonempty B] [∀ ℓ, Nonempty (κ ℓ)]
    (E : EllipticCoefficient n) {φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2}
    (hφ : LinearIndependent ℝ φ) (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    let hA : (stiffnessMatrix E φ).PosDef := stiffnessMatrix_posDef_of_linearIndependent E hφ
    have : Nonempty (Σ ℓ : B, κ ℓ) := by
      obtain ⟨ℓ₀⟩ := ‹Nonempty B›; obtain ⟨i₀⟩ := ‹∀ ℓ, Nonempty (κ ℓ)› ℓ₀; exact ⟨⟨ℓ₀, i₀⟩⟩
    E.energyNorm ((stage1Op E φ f : W1p volume E.domain 2) -
        (stage2Op E φ f : W1p volume E.domain 2)) ≤
      Real.sqrt
        ((Finset.univ.sup' Finset.univ_nonempty
            (fun ℓ ↦ (posDef_diagBlock_of_posDef hA ℓ).isHermitian.maxEigenvalue) +
            ‖offBlockDiag (stiffnessMatrix E φ)‖) *
          ∑ ℓ : B,
            ‖offBlockRow (stiffnessMatrix E φ) ℓ‖ ^ 2 /
              (posDef_diagBlock_of_posDef hA ℓ).isHermitian.minEigenvalue ^ 2) *
        (Metric.diam E.domSet * ‖f‖ /
          (π * Real.sqrt (hA.isHermitian.minEigenvalue * E.alpha))) := by
  intro hA
  have : Nonempty (Σ ℓ : B, κ ℓ) := by
    obtain ⟨ℓ₀⟩ := ‹Nonempty B›; obtain ⟨i₀⟩ := ‹∀ ℓ, Nonempty (κ ℓ)› ℓ₀; exact ⟨⟨ℓ₀, i₀⟩⟩
  rw [← l2_opNorm_blockDiagMatrix_eq_sup_maxEigenvalue hA]
  refine le_sqrt_mul_of_sq_le_chain
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (div_nonneg (mul_nonneg Metric.diam_nonneg (norm_nonneg _))
      (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)))
    ?_ (norm_sub_blockDiag_inv_mulVec_sq_le hA (loadVec E φ f)) (norm_stage1Coeff_sq_le E hφ f)
  rw [stage1Op_def, stage2Op_def]
  exact energyNorm_compressedOp_sub_sq_le E φ _ _ f

end Stage2Error

/-! ### Section 4.3: CG Sparsity, Repaired Eq. 4.11, Stage-3 Operator (Eq. 4.12), and Theorem 4.9 -/

section Stage3CGAndSparsity

variable {n : ℕ}

/-- **CG block-column convergence bound (Sec. 4.3)**: applying the Conjugate Gradient method to
the $\ell$-th diagonal block $\hat{\mathbb{A}}_{\ell\ell}^{(H_L)}$ with right-hand side
$\mathbf{e}_i$ yields the standard condition-number error decay in the block energy norm. -/
theorem cg_block_col_error_le {B : Type*} [Finite B]
    {κ : B → Type*} [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)] [∀ ℓ, Nonempty (κ ℓ)]
    (E : EllipticCoefficient n) {φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2}
    (hφ : LinearIndependent ℝ φ) (ℓ : B) (i : κ ℓ)
    (x₀ : EuclideanSpace ℝ (κ ℓ)) (k : ℕ) :
    let Aℓ := diagBlock (stiffnessMatrix E φ) ℓ
    let x_star := Aℓ⁻¹.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))
    Aℓ.energyNorm (Aℓ.cgIterate (EuclideanSpace.single i (1 : ℝ)) x₀ k - x_star) ≤
      2 * ((Real.sqrt Aℓ.l2CondNumber - 1) / (Real.sqrt Aℓ.l2CondNumber + 1)) ^ k *
        Aℓ.energyNorm (x₀ - x_star) :=
  Matrix.energyNorm_cgIterate_sub_le_l2CondNumber
    (posDef_diagBlock_of_posDef (stiffnessMatrix_posDef_of_linearIndependent E hφ) ℓ)
    (EuclideanSpace.single i (1 : ℝ)) x₀ k

/-- Finite support $\{i \in I : f(i) \ne 0\}$ of a real-valued function on a finite type. -/
noncomputable def supportFinset {I : Type*} [Fintype I] (f : I → ℝ) : Finset I :=
  @Finset.filter I (fun i ↦ f i ≠ 0) (fun _ ↦ Classical.propDecidable _) Finset.univ

theorem supportFinset_def {I : Type*} [Fintype I] (f : I → ℝ) :
    supportFinset f =
      @Finset.filter I (fun i ↦ f i ≠ 0) (fun _ ↦ Classical.propDecidable _) Finset.univ := by rfl

@[simp] theorem mem_supportFinset {I : Type*} [Fintype I] (f : I → ℝ) (i : I) :
    i ∈ supportFinset f ↔ f i ≠ 0 := by simp [supportFinset]

/-- Vertices reachable from `i` in at most `k` directed steps in the sparsity graph of `M`
(where `u → v` is an edge whenever `M v u ≠ 0`). -/
noncomputable def graphReachable {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (i : I) : ℕ → Finset I
  | 0 => {i}
  | k + 1 =>
      graphReachable M i k ∪
        (graphReachable M i k).biUnion (fun u ↦ supportFinset fun v ↦ M v u)

@[simp] theorem graphReachable_zero {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (i : I) : graphReachable M i 0 = {i} := by rw [graphReachable]

theorem graphReachable_succ {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (i : I) (k : ℕ) :
    graphReachable M i (k + 1) =
      graphReachable M i k ∪
        (graphReachable M i k).biUnion (fun u ↦ supportFinset fun v ↦ M v u) := by
  rw [graphReachable]

theorem subset_graphReachable_succ {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (i : I) (k : ℕ) :
    graphReachable M i k ⊆ graphReachable M i (k + 1) := by
  rw [graphReachable_succ]; exact Finset.subset_union_left

theorem graphReachable_mono {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (i : I) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    graphReachable M i k₁ ⊆ graphReachable M i k₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (subset_graphReachable_succ M i _)

/-- Every nonzero entry of $M^r \mathbf{e}_i$ lies within graph distance $r$ of vertex $i$. -/
theorem support_pow_mulVec_single_subset {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (i : I) :
    ∀ (r : ℕ) (v : I), ((M ^ r) *ᵥ Pi.single i (1 : ℝ)) v ≠ 0 → v ∈ graphReachable M i r := by
  intro r
  induction r with
  | zero =>
      intro v hv
      rw [pow_zero, Matrix.one_mulVec] at hv
      have hvi : v = i := by by_contra hne; exact hv (Pi.single_eq_of_ne hne _)
      simp [hvi]
  | succ r ih =>
      intro v hv
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct] at hv
      obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
      rw [graphReachable_succ]
      refine Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨u, ih u (right_ne_zero_of_mul hu), ?_⟩)
      exact (mem_supportFinset _ _).mpr (left_ne_zero_of_mul hu)

private lemma toEuclideanLin_pow_apply {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (j : ℕ) (x : EuclideanSpace ℝ I) :
    (M.toEuclideanLin ^ j) x = (M ^ j).toEuclideanLin x := by
  induction j with
  | zero => ext v; simp [Matrix.toEuclideanLin]
  | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
      ext v; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Every vector in the Krylov subspace $\mathcal{K}_k(M, \mathbf{e}_i)$ ($k \ge 1$) is supported
on `graphReachable M i (k - 1)`. -/
theorem support_mem_krylovSubspace_subset {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (i : I) {k : ℕ} (_hk : 1 ≤ k) {w : EuclideanSpace ℝ I}
    (hw : w ∈ Module.End.krylovSubspace M.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)) k)
    {v : I} (hv : w v ≠ 0) :
    v ∈ graphReachable M i (k - 1) := by
  rw [Module.End.krylovSubspace_def] at hw
  revert v hv
  induction hw using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨j, hj, rfl⟩
      intro v hv
      dsimp only at hv
      have hsingle : EuclideanSpace.single i (1 : ℝ) = WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by
        ext u; simp [EuclideanSpace.single, Pi.single_apply]
      rw [toEuclideanLin_pow_apply, hsingle, toEuclideanLin_toLp] at hv
      exact graphReachable_mono M i (Nat.le_sub_one_of_lt hj)
        (support_pow_mulVec_single_subset M i j v hv)
  | zero => intro _ hv; exact absurd rfl hv
  | add x y _ _ hx hy =>
      intro v hv
      by_cases hxv : x v = 0
      · exact hy fun hyv ↦ hv (by simp [hxv, hyv])
      · exact hx hxv
  | smul c x _ hx => intro v hv; exact hx fun hxv ↦ hv (by simp [hxv])

/-- **Krylov graph-distance sparsity bound (Sec. 4.3, Remark 4.8)**: starting CG at
$\mathbf{x}_0 = 0$ for $M \mathbf{c} = \mathbf{e}_i$, the support of the $k$-th iterate ($k \ge 1$)
is contained in `graphReachable M i (k - 1)`. -/
theorem cgIterate_support_subset_graphReachable {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.PosDef) (i : I) {k : ℕ} (hk : 1 ≤ k) :
    supportFinset (fun v ↦ M.cgIterate (EuclideanSpace.single i (1 : ℝ)) 0 k v) ⊆
      graphReachable M i (k - 1) := by
  intro v hv
  rw [mem_supportFinset] at hv
  have hmem := Matrix.cgIterate_sub_mem_krylovSubspace hM (EuclideanSpace.single i (1 : ℝ)) 0 k
  simp only [sub_zero, map_zero] at hmem
  exact support_mem_krylovSubspace_subset M i hk hmem hv

/-- **Nonzero count bound for CG iterates (Sec. 4.3, Remark 4.8)**: for $M \succ 0$ and
$\mathbf{x}_0 = 0$, $\mathrm{nnz}(\mathbf{c}^{(i,k)}) \le |\mathrm{graphReachable}(M, i, k - 1)|$
for every $k \ge 1$ (and $\mathbf{c}^{(i,0)} = 0$). -/
theorem card_support_cgIterate_le {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.PosDef) (i : I) {k : ℕ} (hk : 1 ≤ k) :
    (supportFinset (fun v ↦ M.cgIterate (EuclideanSpace.single i (1 : ℝ)) 0 k v)).card ≤
      (graphReachable M i (k - 1)).card :=
  Finset.card_le_card (cgIterate_support_subset_graphReachable hM i hk)

/-- Every vertex reachable in at most `s` steps on a $d$-dimensional Cartesian box
`(Fin d → Fin N) × κ` whose matrix edges satisfy Chebyshev ($\ell^\infty$) step bound `r₀`
remains within Chebyshev distance `s * r₀` of the starting cell `p.1`. -/
theorem graphReachable_cartesian_chebyshev_le {d N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix ((Fin d → Fin N) × κ) ((Fin d → Fin N) × κ) ℝ} {r₀ : ℕ}
    (hM : ∀ u v : (Fin d → Fin N) × κ, M v u ≠ 0 →
      ∀ c : Fin d, |(v.1 c : ℤ) - (u.1 c : ℤ)| ≤ (r₀ : ℤ))
    (p : (Fin d → Fin N) × κ) :
    ∀ s : ℕ, ∀ q ∈ graphReachable M p s,
      ∀ c : Fin d, |(q.1 c : ℤ) - (p.1 c : ℤ)| ≤ (s : ℤ) * (r₀ : ℤ) := by
  intro s
  induction s with
  | zero => intro q hq c; rw [graphReachable_zero, Finset.mem_singleton] at hq; subst hq; simp
  | succ s ih =>
      intro q hq c
      rw [graphReachable_succ, Finset.mem_union, Finset.mem_biUnion] at hq
      rcases hq with hq | ⟨u, hu, hqu⟩
      · have hle := ih q hq c; have hr : (0 : ℤ) ≤ r₀ := Int.natCast_nonneg r₀
        push_cast; linarith
      · rw [mem_supportFinset] at hqu
        have h1 := hM u q hqu c; have h2 := ih u hu c
        have htri := abs_add_le ((q.1 c : ℤ) - u.1 c) ((u.1 c : ℤ) - p.1 c)
        rw [sub_add_sub_cancel] at htri; push_cast; linarith

/-- **Repaired Cartesian CG graph-reachability bound (repairing `Eq. 4.11`, `nnz-bound`)**:
on a $d$-dimensional Cartesian box `(Fin d → Fin N) × κ` with `Fintype.card κ ≤ 2^d - 1` and
Chebyshev ($\ell^\infty$) edge radius `r₀`, at most $(2^d - 1)(2 s r_0 + 1)^d$ vertices are
reachable in `s` steps. (Literal `Eq. 4.11` gives $O(k m_j^2)$, which is exceeded by the true
$O(k^d m_j^d)$ growth for $d = 3$ and for $d = 2$ at large $k$.) -/
theorem card_graphReachable_cartesian_le {d N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card κ ≤ 2 ^ d - 1)
    {M : Matrix ((Fin d → Fin N) × κ) ((Fin d → Fin N) × κ) ℝ} {r₀ : ℕ}
    (hM : ∀ u v : (Fin d → Fin N) × κ, M v u ≠ 0 →
      ∀ c : Fin d, |(v.1 c : ℤ) - (u.1 c : ℤ)| ≤ (r₀ : ℤ))
    (p : (Fin d → Fin N) × κ) (s : ℕ) :
    (graphReachable M p s).card ≤ (2 ^ d - 1) * (2 * s * r₀ + 1) ^ d := by
  let R : ℤ := (s : ℤ) * r₀
  let interval : Fin d → Finset ℤ := fun c ↦ Finset.Icc ((p.1 c : ℤ) - R) ((p.1 c : ℤ) + R)
  let box : Finset (Fin d → ℤ) := Fintype.piFinset interval
  let toCoord : (Fin d → Fin N) × κ → (Fin d → ℤ) × κ := fun q ↦ (fun c ↦ (q.1 c : ℤ), q.2)
  have hinj : Function.Injective toCoord := fun ⟨x₁, k₁⟩ ⟨x₂, k₂⟩ h ↦ by
    obtain ⟨hx, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (funext fun c ↦ Fin.ext (by exact_mod_cast congrFun hx c)) rfl
  have himg : (graphReachable M p s).image toCoord ⊆ box ×ˢ (Finset.univ : Finset κ) := by
    rintro y hy; rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun c ↦ ?_, Finset.mem_univ _⟩
    have hdist := abs_le.mp (graphReachable_cartesian_chebyshev_le hM p s q hq c)
    exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hcard_int : ∀ c : Fin d, (interval c).card = 2 * s * r₀ + 1 := fun c ↦ by
    dsimp [interval]; rw [Int.card_Icc]
    have hpos : (p.1 c : ℤ) + R + 1 - ((p.1 c : ℤ) - R) = ((2 * s * r₀ + 1 : ℕ) : ℤ) := by
      dsimp [R]; ring
    rw [hpos, Int.toNat_natCast]
  calc (graphReachable M p s).card
      = ((graphReachable M p s).image toCoord).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (box ×ˢ (Finset.univ : Finset κ)).card := Finset.card_le_card himg
    _ = (2 * s * r₀ + 1) ^ d * Fintype.card κ := by
          rw [Finset.card_product, Finset.card_univ]; dsimp [box]
          rw [Fintype.card_piFinset]; simp [hcard_int]
    _ ≤ (2 ^ d - 1) * (2 * s * r₀ + 1) ^ d := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hκ

/-- **Repaired `Eq. 4.11` (`nnz-bound`) for CG iterates on a $d$-dimensional Cartesian block**:
for $M \succ 0$ on `(Fin d → Fin N) × κ` with `Fintype.card κ ≤ 2^d - 1` and Chebyshev overlap
radius $r_0 = 2 m_j$, for $k \ge 1$ starting from $\mathbf{x}_0 = 0$,
$$\mathrm{nnz}(\mathbf{c}^{(p,k)}) \le (2^d - 1)\bigl(4(k - 1) m_j + 1\bigr)^d.$$ -/
theorem card_support_cgIterate_cartesian_le {d N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card κ ≤ 2 ^ d - 1)
    {M : Matrix ((Fin d → Fin N) × κ) ((Fin d → Fin N) × κ) ℝ} (hM_pd : M.PosDef) {m_j : ℕ}
    (hM_edge : ∀ u v : (Fin d → Fin N) × κ, M v u ≠ 0 →
      ∀ c : Fin d, |(v.1 c : ℤ) - (u.1 c : ℤ)| ≤ (2 * m_j : ℤ))
    (p : (Fin d → Fin N) × κ) {k : ℕ} (hk : 1 ≤ k) :
    (supportFinset fun v ↦ M.cgIterate (EuclideanSpace.single p (1 : ℝ)) 0 k v).card ≤
      (2 ^ d - 1) * (4 * (k - 1) * m_j + 1) ^ d := by
  refine (card_support_cgIterate_le hM_pd p hk).trans ?_
  calc (graphReachable M p (k - 1)).card
      ≤ (2 ^ d - 1) * (2 * (k - 1) * (2 * m_j) + 1) ^ d :=
        card_graphReachable_cartesian_le hκ hM_edge p (k - 1)
    _ = (2 ^ d - 1) * (4 * (k - 1) * m_j + 1) ^ d := by ring_nf

/-- Stage-3 CG-approximated block-diagonal inverse matrix $\mathbb{S}^{(k)}$ (Sec. 4.3, Eq. 4.12):
column `q = ⟨ℓ, j⟩` in block `ℓ` is the $k$-th CG iterate for
$\hat{\mathbb{A}}_{\ell\ell}^{(H_L)} \mathbf{c} = \mathbf{e}_j$ starting from $0$, and entries
outside the diagonal blocks are `0`. -/
noncomputable def stage3Matrix {B : Type*} [DecidableEq B] {κ : B → Type*}
    [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    (E : EllipticCoefficient n) (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2)
    (k : ℕ) : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ :=
  Matrix.of fun p q ↦ if h : p.1 = q.1 then
    (diagBlock (stiffnessMatrix E φ) q.1).cgIterate (EuclideanSpace.single q.2 (1 : ℝ)) 0 k
      (h ▸ p.2) else 0

theorem stage3Matrix_def {B : Type*} [DecidableEq B] {κ : B → Type*}
    [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    (E : EllipticCoefficient n) (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2) (k : ℕ) :
    stage3Matrix E φ k = Matrix.of fun p q ↦ if h : p.1 = q.1 then
      (diagBlock (stiffnessMatrix E φ) q.1).cgIterate (EuclideanSpace.single q.2 (1 : ℝ)) 0 k
        (h ▸ p.2) else 0 := by rfl

@[simp] theorem stage3Matrix_apply {B : Type*} [DecidableEq B] {κ : B → Type*}
    [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    (E : EllipticCoefficient n) (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2)
    (k : ℕ) (p q : Σ ℓ : B, κ ℓ) :
    stage3Matrix E φ k p q = if h : p.1 = q.1 then
      (diagBlock (stiffnessMatrix E φ) q.1).cgIterate (EuclideanSpace.single q.2 (1 : ℝ)) 0 k
        (h ▸ p.2) else 0 := by rfl

theorem stage3Matrix_apply_same {B : Type*} [DecidableEq B] {κ : B → Type*}
    [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    (E : EllipticCoefficient n) (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2)
    (k : ℕ) (ℓ : B) (i j : κ ℓ) :
    stage3Matrix E φ k ⟨ℓ, i⟩ ⟨ℓ, j⟩ =
      (diagBlock (stiffnessMatrix E φ) ℓ).cgIterate (EuclideanSpace.single j (1 : ℝ)) 0 k i := by
  simp

/-- Stage-3 compressed solution operator $\bar{\mathcal{S}} = \mathcal{L} \circ
\bar{\mathfrak{S}} \circ \mathcal{R}$ using $\mathbb{S}^{(k)} = \mathrm{stage3Matrix}$
(`Eq. 4.12`, `S-third-compression-operator`). -/
noncomputable def stage3Op {B : Type*} [Fintype B] [DecidableEq B] {κ : B → Type*}
    [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    (E : EllipticCoefficient n) (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2)
    (k : ℕ) (f : Lp ℝ 2 (volume.restrict E.domSet)) : W1p0 volume E.domain 2 :=
  compressedOp E φ (stage3Matrix E φ k) f

theorem stage3Op_def {B : Type*} [Fintype B] [DecidableEq B] {κ : B → Type*}
    [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    (E : EllipticCoefficient n) (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2)
    (k : ℕ) (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    stage3Op E φ k f = compressedOp E φ (stage3Matrix E φ k) f := by rfl

theorem stage3Op_apply {B : Type*} [Fintype B] [DecidableEq B] {κ : B → Type*}
    [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    (E : EllipticCoefficient n) (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2)
    (k : ℕ) (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    stage3Op E φ k f = reconstruct φ (stage3Matrix E φ k *ᵥ loadVec E φ f) := by rfl

/-- Column sparsity of `stage3Matrix`: for $k \ge 1$, column `q = ⟨ℓ, j⟩` has at most
`|(graphReachable (diagBlock (stiffnessMatrix E φ) ℓ) j (k - 1))|` nonzeros. -/
theorem card_support_stage3Matrix_col_le {B : Type*} [Fintype B] [DecidableEq B]
    {κ : B → Type*} [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    (E : EllipticCoefficient n) {φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2}
    (hφ : LinearIndependent ℝ φ) (ℓ : B) (j : κ ℓ) {k : ℕ} (hk : 1 ≤ k) :
    (supportFinset fun p : Σ ℓ' : B, κ ℓ' ↦ stage3Matrix E φ k p ⟨ℓ, j⟩).card ≤
      (graphReachable (diagBlock (stiffnessMatrix E φ) ℓ) j (k - 1)).card := by
  have hAℓ : (diagBlock (stiffnessMatrix E φ) ℓ).PosDef :=
    posDef_diagBlock_of_posDef (stiffnessMatrix_posDef_of_linearIndependent E hφ) ℓ
  have hsub : supportFinset (fun p : Σ ℓ' : B, κ ℓ' ↦ stage3Matrix E φ k p ⟨ℓ, j⟩) ⊆
      (supportFinset fun i : κ ℓ ↦
        (diagBlock (stiffnessMatrix E φ) ℓ).cgIterate (EuclideanSpace.single j (1 : ℝ)) 0 k i).map
        ⟨Sigma.mk ℓ, sigma_mk_injective⟩ := by
    intro ⟨ℓ', i⟩ hp; rw [mem_supportFinset, stage3Matrix_apply] at hp
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ; exact Finset.mem_map.mpr ⟨i, (mem_supportFinset _ _).mpr (by simpa using hp), rfl⟩
    · simp [hℓ] at hp
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_map _).le.trans (card_support_cgIterate_le hAℓ j hk))

private lemma inner_eq_inner_restrictL2_of_supp (E : EllipticCoefficient n)
    {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (f v : Lp ℝ 2 (volume.restrict E.domSet))
    (hsupp : ∀ᵐ x ∂volume.restrict E.domSet,
      x ∉ (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) → (v : _ → ℝ) x = 0) :
    ⟪f, v⟫_ℝ = ⟪E.restrictL2 hω f, E.restrictL2 hω v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have hcongr : (fun x ↦ ⟪(f : _ → ℝ) x, (v : _ → ℝ) x⟫_ℝ) =ᵐ[volume.restrict E.domSet]
      (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (fun x ↦ ⟪(f : _ → ℝ) x, (v : _ → ℝ) x⟫_ℝ) := by
    filter_upwards [hsupp] with x hx
    by_cases hxi : x ∈ (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) <;> simp [hxi, hx]
  rw [integral_congr_ae hcongr, integral_indicator ω.isOpen.measurableSet,
    Measure.restrict_restrict ω.isOpen.measurableSet,
    inter_eq_left.mpr (SetLike.coe_subset_coe.mpr hω)]
  refine integral_congr_ae ?_
  filter_upwards [E.restrictL2_coeFn_ae hω f, E.restrictL2_coeFn_ae hω v] with x h1 h2
  rw [h1, h2]

private lemma loadVec_entry_sq_le (E : EllipticCoefficient n)
    (ψ : W1p0 volume E.domain 2) (hnorm : E.energyNorm (ψ : W1p volume E.domain 2) = 1)
    {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (hsupp : ∀ᵐ x ∂volume.restrict E.domSet,
      x ∉ (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        W1p.value (ψ : W1p volume E.domain 2) x = 0)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    ⟪f, W1p.value (ψ : W1p volume E.domain 2)⟫_ℝ ^ 2 ≤
      (Metric.diam E.domSet ^ 2 / (π ^ 2 * E.alpha)) * ‖E.restrictL2 hω f‖ ^ 2 := by
  have habs : |⟪f, W1p.value (ψ : W1p volume E.domain 2)⟫_ℝ| ≤
      (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖E.restrictL2 hω f‖ := by
    rw [inner_eq_inner_restrictL2_of_supp E hω f _ hsupp]
    calc |⟪E.restrictL2 hω f, E.restrictL2 hω (W1p.value ψ.1)⟫_ℝ|
        ≤ ‖E.restrictL2 hω f‖ * ‖E.restrictL2 hω (W1p.value ψ.1)‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ ‖E.restrictL2 hω f‖ * ‖W1p.value ψ.1‖ :=
            mul_le_mul_of_nonneg_left (E.norm_restrictL2_le hω _) (norm_nonneg _)
      _ ≤ ‖E.restrictL2 hω f‖ *
            ((Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * E.energyNorm ψ.1) :=
            mul_le_mul_of_nonneg_left
              (E.norm_value_le_diam_div_pi_sqrt_alpha_mul_energyNorm ψ) (norm_nonneg _)
      _ = (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖E.restrictL2 hω f‖ := by
            rw [hnorm, mul_one, mul_comm]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rwa [sq_abs, mul_pow, div_pow, mul_pow, Real.sq_sqrt E.alpha_pos.le] at hsq

private lemma norm_restrictL2_sq_eq_integral_indicator (E : EllipticCoefficient n)
    {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hω : ω ≤ E.domain)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    ‖E.restrictL2 hω f‖ ^ 2 =
      ∫ x in E.domSet, (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (fun y ↦ ((f : _ → ℝ) y) ^ 2) x := by
  rw [← real_inner_self_eq_norm_sq (E.restrictL2 hω f), L2.inner_def,
    integral_indicator ω.isOpen.measurableSet,
    Measure.restrict_restrict ω.isOpen.measurableSet,
    inter_eq_left.mpr (SetLike.coe_subset_coe.mpr hω)]
  refine integral_congr_ae ?_
  filter_upwards [E.restrictL2_coeFn_ae hω f] with x hx
  rw [hx]; simp [sq]

private lemma sum_norm_restrictL2_sq_le {I : Type*} [Fintype I]
    (E : EllipticCoefficient n)
    (Ω_i : I → Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hΩ : ∀ i : I, Ω_i i ≤ E.domain)
    {M_ov : ℝ}
    (hoverlap : ∀ᵐ x ∂volume.restrict E.domSet,
      (∑ i : I,
        (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M_ov)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    ∑ i : I, ‖E.restrictL2 (hΩ i) f‖ ^ 2 ≤ M_ov * ‖f‖ ^ 2 := by
  have hint_f : Integrable (fun x ↦ ((f : _ → ℝ) x) ^ 2) (volume.restrict E.domSet) :=
    (Lp.memLp f).integrable_sq
  have hint_i : ∀ i : I, Integrable ((Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
      (fun y ↦ ((f : _ → ℝ) y) ^ 2)) (volume.restrict E.domSet) :=
    fun i ↦ hint_f.indicator (Ω_i i).isOpen.measurableSet
  have hrhs : M_ov * ‖f‖ ^ 2 = ∫ x in E.domSet, M_ov * ((f : _ → ℝ) x) ^ 2 := by
    rw [integral_const_mul, ← real_inner_self_eq_norm_sq f, L2.inner_def]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [sq])
  have hsum_eq : ∑ i : I, ‖E.restrictL2 (hΩ i) f‖ ^ 2 =
      ∫ x in E.domSet, ∑ i : I,
        (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (fun y ↦ ((f : _ → ℝ) y) ^ 2) x := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hint_i i)]
    exact Finset.sum_congr rfl fun i _ ↦ norm_restrictL2_sq_eq_integral_indicator E (hΩ i) f
  rw [hsum_eq, hrhs]
  refine integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i)
    (hint_f.const_mul M_ov) ?_
  filter_upwards [hoverlap] with x hx
  have hsum_ind :
      (∑ i : I, (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (fun y ↦ ((f : _ → ℝ) y) ^ 2) x) =
        (∑ i : I, (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (fun _ ↦ (1 : ℝ)) x) * ((f : _ → ℝ) x) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hxi : x ∈ (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))) <;> simp [hxi]
  rw [hsum_ind]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

/-- **Load-vector norm estimate (`Eq. 4.15`, `Rf-bound`)**: for energy-normalized basis functions
supported on open patches $\Omega_i \subseteq \Omega$ with overlap multiplicity at most
$M_{\mathrm{ov}}$,
$$\|\mathcal{R} f\|_2^2 \le \frac{\mathrm{diam}(\Omega)^2}{\pi^2 \alpha} M_{\mathrm{ov}}
  \|f\|_{L^2(\Omega)}^2.$$ -/
theorem norm_loadVec_sq_le {I : Type*} [Fintype I]
    (E : EllipticCoefficient n) (φ : I → W1p0 volume E.domain 2)
    (hnorm : ∀ i : I, E.energyNorm (φ i : W1p volume E.domain 2) = 1)
    (Ω_i : I → Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hΩ : ∀ i : I, Ω_i i ≤ E.domain)
    (hsupp : ∀ i : I, ∀ᵐ x ∂volume.restrict E.domSet,
      x ∉ (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        W1p.value (φ i : W1p volume E.domain 2) x = 0)
    {M_ov : ℝ} (_hM_ov : 0 ≤ M_ov)
    (hoverlap : ∀ᵐ x ∂volume.restrict E.domSet,
      (∑ i : I,
        (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M_ov)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    ‖WithLp.toLp 2 (loadVec E φ f)‖ ^ 2 ≤
      (Metric.diam E.domSet ^ 2 / (π ^ 2 * E.alpha)) * M_ov * ‖f‖ ^ 2 := by
  rw [toLp_norm_sq_eq_dotProduct]
  calc loadVec E φ f ⬝ᵥ loadVec E φ f = ∑ i : I, (loadVec E φ f i) ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ i : I, (Metric.diam E.domSet ^ 2 / (π ^ 2 * E.alpha)) * ‖E.restrictL2 (hΩ i) f‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ loadVec_entry_sq_le E (φ i) (hnorm i) (hΩ i) (hsupp i) f
    _ = (Metric.diam E.domSet ^ 2 / (π ^ 2 * E.alpha)) * ∑ i : I, ‖E.restrictL2 (hΩ i) f‖ ^ 2 := by
          rw [Finset.mul_sum]
    _ ≤ (Metric.diam E.domSet ^ 2 / (π ^ 2 * E.alpha)) * (M_ov * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_norm_restrictL2_sq_le E Ω_i hΩ hoverlap f)
            (div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) E.alpha_pos.le))
    _ = (Metric.diam E.domSet ^ 2 / (π ^ 2 * E.alpha)) * M_ov * ‖f‖ ^ 2 := by ring

section OperatorDiff

open scoped Matrix.Norms.L2Operator

private lemma le_sqrt_mul_prod_of_sq_le {e M d δ M_ov D α F : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hMov : 0 ≤ M_ov) (hD : 0 ≤ D) (hα : 0 < α) (hF : 0 ≤ F)
    (h1 : e ^ 2 ≤ M * d) (h2 : d ≤ δ ^ 2 * ((D ^ 2 / (π ^ 2 * α)) * M_ov * F ^ 2)) :
    e ≤ Real.sqrt M * δ * Real.sqrt M_ov * (D / (π * Real.sqrt α)) * F := by
  refine le_of_sq_le_sq ?_ (by have := Real.pi_pos; positivity)
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM, Real.sq_sqrt hMov, div_pow, mul_pow,
    Real.sq_sqrt hα.le]
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 hM)).trans_eq (by ring)

/-- **Unified operator-difference energy estimate** (used for Theorems 4.9 and 4.10): for any
two matrices `S₁`, `S₂` with `‖S₁ - S₂‖ ≤ δ`,
$$\|\mathcal{S}_1 f - \mathcal{S}_2 f\|_a \le
  \Bigl(\max_\ell \lambda_{\max}(\hat{\mathbb{A}}_{\ell\ell}^{(H_L)}) + \|\delta_{H_L}\|_2
  \Bigr)^{1/2} \delta \sqrt{M_{\mathrm{ov}}} \frac{\mathrm{diam}(\Omega)}{\pi\sqrt{\alpha}}
  \|f\|_{L^2(\Omega)}.$$ -/
theorem energyNorm_compressedOp_sub_le {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    {κ : B → Type*} [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)] [∀ ℓ, Nonempty (κ ℓ)]
    (E : EllipticCoefficient n) {φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2}
    (hφ : LinearIndependent ℝ φ)
    (hnorm : ∀ p : Σ ℓ : B, κ ℓ, E.energyNorm (φ p : W1p volume E.domain 2) = 1)
    (Ω_p : (Σ ℓ : B, κ ℓ) → Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ : ∀ p : Σ ℓ : B, κ ℓ, Ω_p p ≤ E.domain)
    (hsupp : ∀ p : Σ ℓ : B, κ ℓ, ∀ᵐ x ∂volume.restrict E.domSet,
      x ∉ (Ω_p p : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        W1p.value (φ p : W1p volume E.domain 2) x = 0)
    {M_ov : ℝ} (hM_ov : 0 ≤ M_ov)
    (hoverlap : ∀ᵐ x ∂volume.restrict E.domSet,
      (∑ p : Σ ℓ : B, κ ℓ,
        (Ω_p p : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M_ov)
    {S₁ S₂ : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ} {δ : ℝ} (hS : ‖S₁ - S₂‖ ≤ δ)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    let hA : (stiffnessMatrix E φ).PosDef := stiffnessMatrix_posDef_of_linearIndependent E hφ
    E.energyNorm ((compressedOp E φ S₁ f : W1p volume E.domain 2) -
        (compressedOp E φ S₂ f : W1p volume E.domain 2)) ≤
      Real.sqrt
        (Finset.univ.sup' Finset.univ_nonempty
            (fun ℓ ↦ (posDef_diagBlock_of_posDef hA ℓ).isHermitian.maxEigenvalue) +
          ‖offBlockDiag (stiffnessMatrix E φ)‖) *
        δ * Real.sqrt M_ov * (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖ := by
  intro hA
  have hδ : 0 ≤ δ := le_trans (norm_nonneg (S₁ - S₂)) hS
  have hd_le : ‖WithLp.toLp 2 ((S₁ - S₂) *ᵥ loadVec E φ f)‖ ≤
      δ * ‖WithLp.toLp 2 (loadVec E φ f)‖ :=
    (norm_toLp_mulVec_le (S₁ - S₂) (loadVec E φ f)).trans
      (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  have hd_sq : ‖WithLp.toLp 2 ((S₁ - S₂) *ᵥ loadVec E φ f)‖ ^ 2 ≤
      δ ^ 2 * ((Metric.diam E.domSet ^ 2 / (π ^ 2 * E.alpha)) * M_ov * ‖f‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hd_le 2
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (norm_loadVec_sq_le E φ hnorm Ω_p hΩ hsupp hM_ov hoverlap f) (sq_nonneg δ))
  rw [← l2_opNorm_blockDiagMatrix_eq_sup_maxEigenvalue hA]
  exact le_sqrt_mul_prod_of_sq_le
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ hM_ov Metric.diam_nonneg E.alpha_pos
    (norm_nonneg _) (energyNorm_compressedOp_sub_sq_le E φ S₁ S₂ f) hd_sq

/-- **Theorem 4.9 (`Thm:Third-compression`, Eq. 4.13 `Third-Compression-Estimate-Statement`)**:
energy-norm error between Stage 2 ($\check{\mathcal{S}}$) and Stage 3 ($\bar{\mathcal{S}}$) when
$\|\check{\mathbb{A}}_{H_L}^{-1} - \mathbb{S}^{(k)}\|_2 \le \delta^{\mathrm{CG}}$. -/
theorem energyNorm_stage2Op_sub_stage3Op_le {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    {κ : B → Type*} [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)] [∀ ℓ, Nonempty (κ ℓ)]
    (E : EllipticCoefficient n) {φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2}
    (hφ : LinearIndependent ℝ φ)
    (hnorm : ∀ p : Σ ℓ : B, κ ℓ, E.energyNorm (φ p : W1p volume E.domain 2) = 1)
    (Ω_p : (Σ ℓ : B, κ ℓ) → Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ : ∀ p : Σ ℓ : B, κ ℓ, Ω_p p ≤ E.domain)
    (hsupp : ∀ p : Σ ℓ : B, κ ℓ, ∀ᵐ x ∂volume.restrict E.domSet,
      x ∉ (Ω_p p : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        W1p.value (φ p : W1p volume E.domain 2) x = 0)
    {M_ov : ℝ} (hM_ov : 0 ≤ M_ov)
    (hoverlap : ∀ᵐ x ∂volume.restrict E.domSet,
      (∑ p : Σ ℓ : B, κ ℓ,
        (Ω_p p : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M_ov)
    {S_k : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ} {δ_CG : ℝ}
    (hSk : ‖(blockDiagMatrix (stiffnessMatrix E φ))⁻¹ - S_k‖ ≤ δ_CG)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    let hA : (stiffnessMatrix E φ).PosDef := stiffnessMatrix_posDef_of_linearIndependent E hφ
    E.energyNorm ((stage2Op E φ f : W1p volume E.domain 2) -
        (compressedOp E φ S_k f : W1p volume E.domain 2)) ≤
      Real.sqrt
        (Finset.univ.sup' Finset.univ_nonempty
            (fun ℓ ↦ (posDef_diagBlock_of_posDef hA ℓ).isHermitian.maxEigenvalue) +
          ‖offBlockDiag (stiffnessMatrix E φ)‖) *
        δ_CG * Real.sqrt M_ov * (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖ :=
  energyNorm_compressedOp_sub_le E hφ hnorm Ω_p hΩ hsupp hM_ov hoverlap hSk f

/-- **Theorem 4.9 (`Thm:Third-compression`, Eq. 4.12–4.13) for concrete `stage3Op`**:
energy-norm error between Stage 2 ($\check{\mathcal{S}}$) and `stage3Op E φ k` when
$\|\check{\mathbb{A}}_{H_L}^{-1} -
  \mathrm{stage3Matrix}\,E\,\varphi\,k\|_2 \le \delta^{\mathrm{CG}}$. -/
theorem energyNorm_stage2Op_sub_stage3Op_cg_le {B : Type*} [Fintype B] [DecidableEq B]
    [Nonempty B] {κ : B → Type*} [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    [∀ ℓ, Nonempty (κ ℓ)] (E : EllipticCoefficient n)
    {φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2} (hφ : LinearIndependent ℝ φ)
    (hnorm : ∀ p : Σ ℓ : B, κ ℓ, E.energyNorm (φ p : W1p volume E.domain 2) = 1)
    (Ω_p : (Σ ℓ : B, κ ℓ) → Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ : ∀ p : Σ ℓ : B, κ ℓ, Ω_p p ≤ E.domain)
    (hsupp : ∀ p : Σ ℓ : B, κ ℓ, ∀ᵐ x ∂volume.restrict E.domSet,
      x ∉ (Ω_p p : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        W1p.value (φ p : W1p volume E.domain 2) x = 0)
    {M_ov : ℝ} (hM_ov : 0 ≤ M_ov)
    (hoverlap : ∀ᵐ x ∂volume.restrict E.domSet,
      (∑ p : Σ ℓ : B, κ ℓ,
        (Ω_p p : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M_ov)
    (k : ℕ) {δ_CG : ℝ}
    (hSk : ‖(blockDiagMatrix (stiffnessMatrix E φ))⁻¹ - stage3Matrix E φ k‖ ≤ δ_CG)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    let hA : (stiffnessMatrix E φ).PosDef := stiffnessMatrix_posDef_of_linearIndependent E hφ
    E.energyNorm ((stage2Op E φ f : W1p volume E.domain 2) -
        (stage3Op E φ k f : W1p volume E.domain 2)) ≤
      Real.sqrt
        (Finset.univ.sup' Finset.univ_nonempty
            (fun ℓ ↦ (posDef_diagBlock_of_posDef hA ℓ).isHermitian.maxEigenvalue) +
          ‖offBlockDiag (stiffnessMatrix E φ)‖) *
        δ_CG * Real.sqrt M_ov * (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖ :=
  energyNorm_stage2Op_sub_stage3Op_le E hφ hnorm Ω_p hΩ hsupp hM_ov hoverlap hSk f

end OperatorDiff

end Stage3CGAndSparsity

/-! ### Section 4.4: Entrywise Thresholding, Repaired Eq. 4.17, and Repaired Theorem 4.10 -/

section Stage4Thresholding

open scoped Matrix.Norms.L2Operator

variable {I J : Type*}

/-- Entrywise thresholding $\mathbb{S}_\epsilon$: zeroes entries with $|S_{ij}| < \epsilon$. -/
noncomputable def thresholdMatrix (S : Matrix I J ℝ) (ε : ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ if |S i j| < ε then 0 else S i j

theorem thresholdMatrix_def (S : Matrix I J ℝ) (ε : ℝ) :
    thresholdMatrix S ε = Matrix.of fun i j ↦ if |S i j| < ε then 0 else S i j := by rfl

@[simp] theorem thresholdMatrix_apply (S : Matrix I J ℝ) (ε : ℝ) (i : I) (j : J) :
    thresholdMatrix S ε i j = if |S i j| < ε then 0 else S i j := by rfl

/-- The discarded part $S - \mathbb{S}_\epsilon$ containing the entries removed by thresholding. -/
noncomputable def discardedMatrix (S : Matrix I J ℝ) (ε : ℝ) : Matrix I J ℝ :=
  S - thresholdMatrix S ε

theorem discardedMatrix_def (S : Matrix I J ℝ) (ε : ℝ) :
    discardedMatrix S ε = S - thresholdMatrix S ε := by rfl

@[simp] theorem discardedMatrix_apply (S : Matrix I J ℝ) (ε : ℝ) (i : I) (j : J) :
    discardedMatrix S ε i j = if |S i j| < ε then S i j else 0 := by
  simp only [discardedMatrix_def, Matrix.sub_apply, thresholdMatrix_apply]; split_ifs <;> simp

/-- Maximum number of nonzero entries in any row or column of a finite matrix `M`. -/
noncomputable def maxRowColNNZ [Fintype I] [Fintype J] (M : Matrix I J ℝ) : ℕ :=
  max (Finset.univ.sup fun i : I ↦ (supportFinset fun j : J ↦ M i j).card)
      (Finset.univ.sup fun j : J ↦ (supportFinset fun i : I ↦ M i j).card)

theorem maxRowColNNZ_def [Fintype I] [Fintype J] (M : Matrix I J ℝ) :
    maxRowColNNZ M =
      max (Finset.univ.sup fun i : I ↦ (supportFinset fun j : J ↦ M i j).card)
          (Finset.univ.sup fun j : J ↦ (supportFinset fun i : I ↦ M i j).card) := by rfl

/-- Stage-4 compressed solution operator $\mathcal{S}_\epsilon = \mathcal{L} \circ
\mathfrak{S}_\epsilon \circ \mathcal{R}$ (Eq. `Fourth-compression-operator`). -/
noncomputable def stage4Op {n : ℕ} [Fintype I] (E : EllipticCoefficient n)
    (φ : I → W1p0 volume E.domain 2) (S : Matrix I I ℝ) (ε : ℝ)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) : W1p0 volume E.domain 2 :=
  compressedOp E φ (thresholdMatrix S ε) f

theorem stage4Op_def {n : ℕ} [Fintype I] (E : EllipticCoefficient n)
    (φ : I → W1p0 volume E.domain 2) (S : Matrix I I ℝ) (ε : ℝ)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    stage4Op E φ S ε f = compressedOp E φ (thresholdMatrix S ε) f := by rfl

/-- The maximum row/column nonzero count of the discarded matrix never exceeds that of `S`. -/
theorem maxRowColNNZ_discarded_le_orig [Fintype I] [Fintype J] (S : Matrix I J ℝ) (ε : ℝ) :
    maxRowColNNZ (discardedMatrix S ε) ≤ maxRowColNNZ S := by
  rw [maxRowColNNZ_def, maxRowColNNZ_def]
  refine max_le_max (Finset.sup_mono_fun fun i _ ↦ Finset.card_le_card fun j hj ↦ ?_)
    (Finset.sup_mono_fun fun j _ ↦ Finset.card_le_card fun i hi ↦ ?_)
  · rw [mem_supportFinset] at hj ⊢; intro h0; exact hj (by simp [h0])
  · rw [mem_supportFinset] at hi ⊢; intro h0; exact hi (by simp [h0])

private lemma sum_abs_le_card_support_mul {K : Type*} [Fintype K] (g : K → ℝ) {ε : ℝ}
    (hg : ∀ k : K, |g k| ≤ ε) : ∑ k : K, ‖g k‖ ≤ ((supportFinset g).card : ℝ) * ε := by
  have hsum : ∑ k : K, ‖g k‖ = ∑ k ∈ supportFinset g, ‖g k‖ :=
    (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      rw [mem_supportFinset, not_not] at hk; rw [hk, norm_zero]).symm
  rw [hsum]
  calc ∑ k ∈ supportFinset g, ‖g k‖ ≤ ∑ _k ∈ supportFinset g, ε :=
        Finset.sum_le_sum fun k _ ↦ by rw [Real.norm_eq_abs]; exact hg k
    _ = ((supportFinset g).card : ℝ) * ε := by simp

/-- **Repaired Eq. 4.17 (`matrix-difference-2-norm-bound-by-max`, Sec. 4.4)**:
for any $\epsilon \ge 0$ and matrix $S$,
$$\|\mathbb{S}_\epsilon - S\|_2 \le N_\epsilon^{\mathrm{disc}}\,\epsilon,$$
where $N_\epsilon^{\mathrm{disc}} = \mathrm{maxRowColNNZ}(S - \mathbb{S}_\epsilon)$ is the maximum
number of discarded nonzero entries in any row or column. -/
theorem l2_opNorm_thresholdMatrix_sub_le [Fintype I] [Fintype J] [DecidableEq J]
    (S : Matrix I J ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖thresholdMatrix S ε - S‖ ≤ (maxRowColNNZ (discardedMatrix S ε) : ℝ) * ε := by
  have hneg : thresholdMatrix S ε - S = -discardedMatrix S ε := by rw [discardedMatrix_def, neg_sub]
  have hentry : ∀ i j, |discardedMatrix S ε i j| ≤ ε := fun i j ↦ by
    rw [discardedMatrix_apply]; split_ifs with hlt <;> [exact hlt.le; simpa]
  rw [hneg]
  refine Matrix.l2_opNorm_le_of_rowL1_of_colL1 (-discardedMatrix S ε)
    (mul_nonneg (Nat.cast_nonneg _) hε) (fun i ↦ ?_) (fun j ↦ ?_)
  · rw [Matrix.rowL1Norm_neg, Matrix.rowL1Norm_def]
    refine (sum_abs_le_card_support_mul _ (hentry i)).trans (mul_le_mul_of_nonneg_right ?_ hε)
    exact_mod_cast le_trans (Finset.le_sup
      (f := fun i' : I ↦ (supportFinset fun j : J ↦ discardedMatrix S ε i' j).card)
      (Finset.mem_univ i)) (le_max_left _ _)
  · rw [Matrix.colL1Norm_neg, Matrix.colL1Norm_def]
    refine (sum_abs_le_card_support_mul _ (fun i ↦ hentry i j)).trans
      (mul_le_mul_of_nonneg_right ?_ hε)
    exact_mod_cast le_trans (Finset.le_sup
      (f := fun j' : J ↦ (supportFinset fun i : I ↦ discardedMatrix S ε i j').card)
      (Finset.mem_univ j)) (le_max_right _ _)

/-- **Repaired Theorem 4.10 (Sec. 4.4)**: energy-norm error between Stage 3
($\bar{\mathcal{S}}$) and Stage 4 ($\mathcal{S}_\epsilon$) with the sharp discarded-entry count
$N_\epsilon^{\mathrm{disc}} = \mathrm{maxRowColNNZ}(S_k - \mathbb{S}_\epsilon)$. -/
theorem energyNorm_stage3Op_sub_stage4Op_le {n : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    [Nonempty B] {κ : B → Type*} [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    [∀ ℓ, Nonempty (κ ℓ)] (E : EllipticCoefficient n)
    {φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2} (hφ : LinearIndependent ℝ φ)
    (hnorm : ∀ p : Σ ℓ : B, κ ℓ, E.energyNorm (φ p : W1p volume E.domain 2) = 1)
    (Ω_p : (Σ ℓ : B, κ ℓ) → Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ : ∀ p : Σ ℓ : B, κ ℓ, Ω_p p ≤ E.domain)
    (hsupp : ∀ p : Σ ℓ : B, κ ℓ, ∀ᵐ x ∂volume.restrict E.domSet,
      x ∉ (Ω_p p : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        W1p.value (φ p : W1p volume E.domain 2) x = 0)
    {M_ov : ℝ} (hM_ov : 0 ≤ M_ov)
    (hoverlap : ∀ᵐ x ∂volume.restrict E.domSet,
      (∑ p : Σ ℓ : B, κ ℓ,
        (Ω_p p : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M_ov)
    (S_k : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    let hA : (stiffnessMatrix E φ).PosDef := stiffnessMatrix_posDef_of_linearIndependent E hφ
    E.energyNorm ((compressedOp E φ S_k f : W1p volume E.domain 2) -
        (stage4Op E φ S_k ε f : W1p volume E.domain 2)) ≤
      Real.sqrt
        (Finset.univ.sup' Finset.univ_nonempty
            (fun ℓ ↦ (posDef_diagBlock_of_posDef hA ℓ).isHermitian.maxEigenvalue) +
          ‖offBlockDiag (stiffnessMatrix E φ)‖) *
        ((maxRowColNNZ (discardedMatrix S_k ε) : ℝ) * ε) * Real.sqrt M_ov *
        (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖ := by
  have hS : ‖S_k - thresholdMatrix S_k ε‖ ≤ (maxRowColNNZ (discardedMatrix S_k ε) : ℝ) * ε := by
    rw [norm_sub_rev]; exact l2_opNorm_thresholdMatrix_sub_le S_k hε
  exact energyNorm_compressedOp_sub_le E hφ hnorm Ω_p hΩ hsupp hM_ov hoverlap hS f

end Stage4Thresholding

end Papers.arxiv_2407_18671
