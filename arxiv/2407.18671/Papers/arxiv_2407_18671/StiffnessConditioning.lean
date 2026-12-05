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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2407_18671.Defs
public import Papers.arxiv_2407_18671.MeshHierarchy
import Mathlib.Algebra.Order.Chebyshev

/-!
# Riesz Basis Bounds, Stiffness Block Conditioning, and Projection Eigenvalue Estimates

Formalizes the spectral and conditioning analysis of the HSLOD stiffness blocks from Sections 3.2,
3.3, and Appendix B of `arXiv:2407.18671`, standardized on `Matrix.IsHermitian.minEigenvalue`,
`Matrix.IsHermitian.maxEigenvalue`, and `Matrix.l2CondNumber`.

## Main declarations

* `gramMatrix`, `riesz_basis_inequality`, `riesz_basis_inequality_of_linearIndependent`:
  Lemma `Riesz-basis` with sharp Gram-matrix eigenvalues and attainment witnesses.
* `stiffnessMatrix`, `energy_riesz_inequality`, `norm_coeff_le_inv_sqrt_minEigenvalue`,
  `one_le_maxEigenvalue_stiffnessMatrix`, `maxEigenvalue_stiffnessMatrix_le_overlap`,
  `maxEigenvalue_stiffnessMatrix_lt_card_of_linearIndependent`: energy-norm Riesz bounds,
  coefficient norm bound, Gershgorin overlap bound, and strict `< n_e` bound for linearly
  independent energy-normalized families when $n_e \ge 2$.
* `projMatrix`, `scaledProjMatrix`, `minEigenvalue_stiffnessMatrix_ge_of_l2Proj_eq_zero`,
  `minEigenvalue_stiffnessMatrix_ge_poincare`, `l2CondNumber_stiffnessMatrix_le_of_l2Proj_eq_zero`,
  `l2CondNumber_stiffnessMatrix_le_poincare`: Theorem `HSLOD-Stiffness-Blocks-condnum-estimate`.
* `energyNorm_sum_smul_le_of_normalized`, `minEigenvalue_transpose_mul_diagonal_ge`,
  `inv_minEigenvalue_transpose_mul_diagonal_le`, `idealBlockMatrix`,
  `minEigenvalue_idealBlockMatrix_eq`, `blockDiagIdealMatrix`,
  `minEigenvalue_blockDiagIdealMatrix_eq`, `transpose_mul_self_idealProjMatrix_eq`,
  `minEigenvalue_transpose_mul_self_one_add_ge`, `qr_rescaling_invariance_and_swap`:
  Appendix B projection decoupling, ideal block spectrum, level-0 perturbation, and QR rescaling.

## Source correspondence

Formalizes Lemma `Riesz-basis`, Section 3.2 coefficient and spectral bounds, Theorem
`HSLOD-Stiffness-Blocks-condnum-estimate`, Remarks `Remark-basis-well-behavior-measure` and QR
rescaling, and Appendix `Appendix-Eigen-Estimate-for-mesh-indep` of `arXiv:2407.18671`.
-/

public section

open scoped Real InnerProductSpace ENNReal Matrix
open MeasureTheory Metric Set TopologicalSpace TauCeti

namespace Papers.arxiv_2407_18671

/-! ### Spectral helpers for real symmetric matrices -/

section SpectralHelpers

variable {m κ : Type*}

/-- For any real matrix `A`, `Aᵀ * A` is Hermitian (symmetric). -/
theorem transpose_mul_self_isHermitian [Fintype m] (A : Matrix m κ ℝ) : (Aᵀ * A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- For any real matrix `A`, `Aᵀ * A` is positive semidefinite. -/
theorem transpose_mul_self_posSemidef [Fintype m] [Finite κ] (A : Matrix m κ ℝ) :
    (Aᵀ * A).PosSemidef := by
  have := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨transpose_mul_self_isHermitian A, fun x ↦ ?_⟩
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Any real diagonal matrix is Hermitian. -/
theorem isHermitian_diagonal_real [DecidableEq κ] (d : κ → ℝ) :
    (Matrix.diagonal d).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]

/-- Real scalar multiplication preserves `IsHermitian`. -/
theorem isHermitian_smul_real {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- For a real positive-definite matrix `A`, `A.l2CondNumber = λ_max(A) / λ_min(A)`. -/
theorem l2CondNumber_eq_maxEigenvalue_div_minEigenvalue [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix κ κ ℝ} (hA : A.PosDef) :
    A.l2CondNumber = hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue := by
  open Matrix.Norms.L2Operator in
  rw [Matrix.l2CondNumber_def, hA.l2_opNorm_mul_l2_opNorm_inv]

private lemma real_dotProduct_self_eq_sum_sq [Fintype κ] (x : κ → ℝ) :
    x ⬝ᵥ x = ∑ i : κ, (x i) ^ 2 := by simp [dotProduct, sq]

private lemma dotProduct_single_one_self [Fintype κ] [DecidableEq κ] (i : κ) :
    (Pi.single i (1 : ℝ) : κ → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp [dotProduct, Pi.single_apply]

private lemma dotProduct_single_one_mulVec [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ) (i : κ) :
    (Pi.single i (1 : ℝ) : κ → ℝ) ⬝ᵥ A *ᵥ Pi.single i 1 = A i i := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

private lemma exists_unit_eigenvector_of_eq [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.IsHermitian) {μ : ℝ} (hμ : ∃ k, hA.eigenvalues k = μ) :
    ∃ v : κ → ℝ, v ≠ 0 ∧ v ⬝ᵥ v = 1 ∧ A *ᵥ v = μ • v ∧ v ⬝ᵥ A *ᵥ v = μ := by
  obtain ⟨k, hk⟩ := hμ
  have hnorm : ‖hA.eigenvectorBasis k‖ ^ 2 = 1 := by
    rw [hA.eigenvectorBasis.norm_eq_one k, one_pow]
  have hdot : (hA.eigenvectorBasis k).ofLp ⬝ᵥ (hA.eigenvectorBasis k).ofLp = 1 := by
    rw [EuclideanSpace.norm_sq_eq] at hnorm; simpa [dotProduct, Real.norm_eq_abs, sq] using hnorm
  have heig : A *ᵥ (hA.eigenvectorBasis k).ofLp = μ • (hA.eigenvectorBasis k).ofLp := by
    simpa [hk] using hA.mulVec_eigenvectorBasis k
  refine ⟨(hA.eigenvectorBasis k).ofLp, fun h0 ↦ ?_, hdot, heig, ?_⟩
  · rw [h0, dotProduct_zero] at hdot; exact zero_ne_one hdot
  · rw [heig, dotProduct_smul, smul_eq_mul, hdot, mul_one]

private lemma le_minEigenvalue_of_forall_le [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix κ κ ℝ} (hA : A.IsHermitian) {μ : ℝ}
    (h : ∀ x : κ → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x) : μ ≤ hA.minEigenvalue := by
  obtain ⟨v, _, hv_dot, _, hv_quad⟩ :=
    exists_unit_eigenvector_of_eq hA hA.isLeast_range_eigenvalues_minEigenvalue.1
  have h1 := h v; rw [hv_dot, mul_one, hv_quad] at h1; exact h1

private lemma quad_riesz_bounds [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix κ κ ℝ} (hA : A.PosSemidef) (q : (κ → ℝ) → ℝ)
    (hq : ∀ c : κ → ℝ, q c = c ⬝ᵥ A *ᵥ c) :
    0 ≤ hA.isHermitian.minEigenvalue ∧
      hA.isHermitian.minEigenvalue ≤ hA.isHermitian.maxEigenvalue ∧
      (∀ c : κ → ℝ, hA.isHermitian.minEigenvalue * ∑ i : κ, (c i) ^ 2 ≤ q c ∧
          q c ≤ hA.isHermitian.maxEigenvalue * ∑ i : κ, (c i) ^ 2) ∧
      (∃ c : κ → ℝ, c ≠ 0 ∧ q c = hA.isHermitian.minEigenvalue * ∑ i : κ, (c i) ^ 2) ∧
      (∃ c : κ → ℝ, c ≠ 0 ∧ q c = hA.isHermitian.maxEigenvalue * ∑ i : κ, (c i) ^ 2) := by
  refine ⟨hA.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hA,
    hA.isHermitian.minEigenvalue_le_maxEigenvalue, fun c ↦ ?_, ?_, ?_⟩
  · rw [hq c, ← real_dotProduct_self_eq_sum_sq]
    exact ⟨hA.isHermitian.minEigenvalue_mul_dotProduct_le c,
      hA.isHermitian.dotProduct_le_maxEigenvalue_mul c⟩
  · obtain ⟨v, hv_ne, hv_dot, _, hv_quad⟩ := exists_unit_eigenvector_of_eq hA.isHermitian
      hA.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    exact ⟨v, hv_ne, by rw [hq v, ← real_dotProduct_self_eq_sum_sq, hv_dot, mul_one, hv_quad]⟩
  · obtain ⟨v, hv_ne, hv_dot, _, hv_quad⟩ := exists_unit_eigenvector_of_eq hA.isHermitian
      hA.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    exact ⟨v, hv_ne, by rw [hq v, ← real_dotProduct_self_eq_sum_sq, hv_dot, mul_one, hv_quad]⟩

/-- Nonnegative scalar multiplication scales `minEigenvalue` linearly. -/
theorem minEigenvalue_smul_of_nonneg [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix κ κ ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    (isHermitian_smul_real hA c).minEigenvalue = c * hA.minEigenvalue := by
  refine le_antisymm ?_ (le_minEigenvalue_of_forall_le _ fun x ↦ ?_)
  · obtain ⟨v, _, hv_dot, _, hv_quad⟩ :=
      exists_unit_eigenvector_of_eq hA hA.isLeast_range_eigenvalues_minEigenvalue.1
    have h1 := (isHermitian_smul_real hA c).minEigenvalue_mul_dotProduct_le v
    rw [hv_dot, mul_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hv_quad] at h1; exact h1
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.minEigenvalue_mul_dotProduct_le x) hc

private lemma minEigenvalue_smul_transpose_mul_self [Fintype m] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (A : Matrix m κ ℝ) (s : ℝ) :
    (transpose_mul_self_isHermitian (s • A)).minEigenvalue =
      s ^ 2 * (transpose_mul_self_isHermitian A).minEigenvalue := by
  have hmat : (s • A)ᵀ * (s • A) = (s ^ 2) • (Aᵀ * A) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  rw [(transpose_mul_self_isHermitian (s • A)).minEigenvalue_congr hmat
    (isHermitian_smul_real (transpose_mul_self_isHermitian A) (s ^ 2))]
  exact minEigenvalue_smul_of_nonneg (transpose_mul_self_isHermitian A) (sq_nonneg s)

/-- The smallest eigenvalue of a real diagonal matrix is the minimum diagonal entry. -/
theorem minEigenvalue_diagonal [Fintype κ] [DecidableEq κ] [Nonempty κ] (d : κ → ℝ) :
    (isHermitian_diagonal_real d).minEigenvalue = Finset.univ.inf' Finset.univ_nonempty d := by
  refine le_antisymm (Finset.le_inf' Finset.univ_nonempty d fun i _ ↦ ?_)
    (le_minEigenvalue_of_forall_le _ fun x ↦ ?_)
  · have h1 := (isHermitian_diagonal_real d).minEigenvalue_mul_dotProduct_le
      (Pi.single i (1 : ℝ) : κ → ℝ)
    rw [dotProduct_single_one_self, mul_one, dotProduct_single_one_mulVec,
      Matrix.diagonal_apply_eq] at h1; exact h1
  · rw [real_dotProduct_self_eq_sum_sq, Finset.mul_sum]
    have hq : x ⬝ᵥ Matrix.diagonal d *ᵥ x = ∑ i : κ, d i * (x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hq]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ i)) (sq_nonneg _)

/-- Gershgorin row-sum upper bound on the largest eigenvalue of a real symmetric matrix. -/
theorem maxEigenvalue_le_of_gershgorin [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix κ κ ℝ} (hA : A.IsHermitian) {M : ℝ}
    (hrow : ∀ i : κ, A i i + A.offDiagRowSum i ≤ M) : hA.maxEigenvalue ≤ M := by
  obtain ⟨v, hv_ne, _, hv_eig, _⟩ :=
    exists_unit_eigenvector_of_eq hA hA.isGreatest_range_eigenvalues_maxEigenvalue.1
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul hv_eig hv_ne
  rw [Matrix.mem_gershgorinRowDisk_iff, Real.norm_eq_abs] at hi
  linarith [(abs_le.mp hi).2, hrow i]

end SpectralHelpers

/-! ### Lemma 3.1 (`Riesz-basis`): Gram matrix and energy stiffness matrix -/

section RieszBasis

variable {V κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Gram matrix $\widetilde{\mathbf{B}}_{ij} = (b_i, b_j)_{\mathcal{V}}$ of a family of
vectors in a real inner product space. -/
noncomputable def gramMatrix (b : κ → V) : Matrix κ κ ℝ := Matrix.of fun i j ↦ ⟪b i, b j⟫_ℝ

theorem gramMatrix_def (b : κ → V) : gramMatrix b = Matrix.of fun i j ↦ ⟪b i, b j⟫_ℝ := by rfl

@[simp] theorem gramMatrix_apply (b : κ → V) (i j : κ) : gramMatrix b i j = ⟪b i, b j⟫_ℝ := by rfl

theorem gramMatrix_isHermitian (b : κ → V) : (gramMatrix b).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, real_inner_comm]

/-- Quadratic-form identity $\|\sum_i c_i b_i\|_{\mathcal{V}}^2 =
\mathbf{c}^T \widetilde{\mathbf{B}} \mathbf{c}$. -/
theorem norm_sum_smul_sq_eq_dotProduct_gramMatrix [Fintype κ] (b : κ → V) (c : κ → ℝ) :
    ‖∑ i : κ, c i • b i‖ ^ 2 = c ⬝ᵥ gramMatrix b *ᵥ c := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct, Matrix.mulVec,
    gramMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem gramMatrix_posSemidef [Finite κ] (b : κ → V) : (gramMatrix b).PosSemidef := by
  have := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨gramMatrix_isHermitian b, fun c ↦ ?_⟩
  rw [star_trivial, ← norm_sum_smul_sq_eq_dotProduct_gramMatrix]; exact sq_nonneg _

theorem gramMatrix_posDef_of_linearIndependent [Finite κ] {b : κ → V}
    (hb : LinearIndependent ℝ b) : (gramMatrix b).PosDef := by
  have := Fintype.ofFinite κ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨gramMatrix_isHermitian b, fun c hc ↦ ?_⟩
  rw [star_trivial, ← norm_sum_smul_sq_eq_dotProduct_gramMatrix]
  exact sq_pos_of_pos <| norm_pos_iff.mpr fun h0 ↦
    hc (funext (Fintype.linearIndependent_iff.mp hb c h0))

/-- **Lemma `Riesz-basis` (general finite family)**: sharp two-sided Riesz bounds with Gram-matrix
eigenvalues $0 \le \lambda_{\min}(\widetilde{\mathbf{B}}) \le
\lambda_{\max}(\widetilde{\mathbf{B}})$ and attainment witnesses. -/
theorem riesz_basis_inequality [Fintype κ] [DecidableEq κ] [Nonempty κ] (b : κ → V) :
    let hB := gramMatrix_isHermitian b
    0 ≤ hB.minEigenvalue ∧ hB.minEigenvalue ≤ hB.maxEigenvalue ∧
      (∀ c : κ → ℝ, hB.minEigenvalue * ∑ i : κ, (c i) ^ 2 ≤ ‖∑ i : κ, c i • b i‖ ^ 2 ∧
          ‖∑ i : κ, c i • b i‖ ^ 2 ≤ hB.maxEigenvalue * ∑ i : κ, (c i) ^ 2) ∧
      (∃ c : κ → ℝ, c ≠ 0 ∧ ‖∑ i : κ, c i • b i‖ ^ 2 = hB.minEigenvalue * ∑ i : κ, (c i) ^ 2) ∧
      (∃ c : κ → ℝ, c ≠ 0 ∧ ‖∑ i : κ, c i • b i‖ ^ 2 = hB.maxEigenvalue * ∑ i : κ, (c i) ^ 2) :=
  quad_riesz_bounds (gramMatrix_posSemidef b) _ (norm_sum_smul_sq_eq_dotProduct_gramMatrix b)

/-- **Lemma `Riesz-basis` (linearly independent family / basis)**: strict positivity
$0 < \lambda_{\min}(\widetilde{\mathbf{B}})$ in addition to the sharp Riesz bounds. -/
theorem riesz_basis_inequality_of_linearIndependent [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {b : κ → V} (hb : LinearIndependent ℝ b) :
    let hB := gramMatrix_isHermitian b
    0 < hB.minEigenvalue ∧ hB.minEigenvalue ≤ hB.maxEigenvalue ∧
      (∀ c : κ → ℝ, hB.minEigenvalue * ∑ i : κ, (c i) ^ 2 ≤ ‖∑ i : κ, c i • b i‖ ^ 2 ∧
          ‖∑ i : κ, c i • b i‖ ^ 2 ≤ hB.maxEigenvalue * ∑ i : κ, (c i) ^ 2) ∧
      (∃ c : κ → ℝ, c ≠ 0 ∧ ‖∑ i : κ, c i • b i‖ ^ 2 = hB.minEigenvalue * ∑ i : κ, (c i) ^ 2) ∧
      (∃ c : κ → ℝ, c ≠ 0 ∧ ‖∑ i : κ, c i • b i‖ ^ 2 = hB.maxEigenvalue * ∑ i : κ, (c i) ^ 2) :=
  ⟨(gramMatrix_posDef_of_linearIndependent hb).minEigenvalue_pos, (riesz_basis_inequality b).2⟩

end RieszBasis

section EnergyStiffness

variable {n : ℕ} (E : EllipticCoefficient n) {κ : Type*}

private lemma sum_smul_mem_w1p0 {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} [Fintype κ]
    (φ : κ → W1p0 volume Ω 2) (c : κ → ℝ) :
    (∑ i : κ, c i • (φ i).1) ∈ W1p0 volume Ω 2 :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) (φ i).2

/-- The stiffness (energy Gram) matrix $\hat{\mathbb{A}}_{ij} = a(\varphi_i, \varphi_j)$ of a
family $\varphi : \kappa \to H^1_0(\Omega)$. -/
noncomputable def stiffnessMatrix (φ : κ → W1p0 volume E.domain 2) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ E.energyForm (φ i : W1p volume E.domain 2) (φ j : W1p volume E.domain 2)

theorem stiffnessMatrix_def (φ : κ → W1p0 volume E.domain 2) :
    stiffnessMatrix E φ =
      Matrix.of fun i j ↦
        E.energyForm (φ i : W1p volume E.domain 2) (φ j : W1p volume E.domain 2) := by rfl

@[simp] theorem stiffnessMatrix_apply (φ : κ → W1p0 volume E.domain 2) (i j : κ) :
    stiffnessMatrix E φ i j =
      E.energyForm (φ i : W1p volume E.domain 2) (φ j : W1p volume E.domain 2) := by rfl

theorem stiffnessMatrix_isHermitian (φ : κ → W1p0 volume E.domain 2) :
    (stiffnessMatrix E φ).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, E.energyForm_symm]

/-- Quadratic-form identity $\|\sum_i c_i \varphi_i\|_a^2 = \mathbf{c}^T \hat{\mathbb{A}}
\mathbf{c}$. -/
theorem energyNorm_sum_smul_sq_eq_dotProduct [Fintype κ] (φ : κ → W1p0 volume E.domain 2)
    (c : κ → ℝ) :
    E.energyNorm (∑ i : κ, c i • (φ i : W1p volume E.domain 2)) ^ 2 =
      c ⬝ᵥ stiffnessMatrix E φ *ᵥ c := by
  rw [E.energyNorm_sq, E.energyForm_sum_left]
  simp only [E.energyForm_sum_right, E.energyForm_smul_left, E.energyForm_smul_right, dotProduct,
    Matrix.mulVec, stiffnessMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem stiffnessMatrix_posSemidef [Finite κ] (φ : κ → W1p0 volume E.domain 2) :
    (stiffnessMatrix E φ).PosSemidef := by
  have := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨stiffnessMatrix_isHermitian E φ, fun c ↦ ?_⟩
  rw [star_trivial, ← energyNorm_sum_smul_sq_eq_dotProduct]; exact sq_nonneg _

theorem stiffnessMatrix_posDef_of_linearIndependent [Finite κ]
    {φ : κ → W1p0 volume E.domain 2} (hφ : LinearIndependent ℝ φ) :
    (stiffnessMatrix E φ).PosDef := by
  have := Fintype.ofFinite κ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨stiffnessMatrix_isHermitian E φ, fun c hc ↦ ?_⟩
  rw [star_trivial, ← energyNorm_sum_smul_sq_eq_dotProduct]
  have hφ' : LinearIndependent ℝ (fun i ↦ (φ i : W1p volume E.domain 2)) :=
    hφ.map' (W1p0 volume E.domain 2).subtype (Submodule.ker_subtype _)
  have hsum_ne : ∑ i : κ, c i • (φ i : W1p volume E.domain 2) ≠ 0 :=
    fun h0 ↦ hc (funext (Fintype.linearIndependent_iff.mp hφ' c h0))
  have hne : E.energyNorm (∑ i : κ, c i • (φ i : W1p volume E.domain 2)) ≠ 0 := fun h0 ↦
    hsum_ne <| congrArg Subtype.val <|
      (E.energyNorm_eq_zero_iff ⟨_, sum_smul_mem_w1p0 φ c⟩).mp h0
  exact sq_pos_of_pos (lt_of_le_of_ne (E.energyNorm_nonneg _) (Ne.symm hne))

/-- **Energy-norm Riesz basis inequality**: specialization of Lemma `Riesz-basis` to the energy
bilinear form $a(\cdot, \cdot)$ and stiffness matrix $\hat{\mathbb{A}}$. -/
theorem energy_riesz_inequality [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (φ : κ → W1p0 volume E.domain 2) :
    let hA := stiffnessMatrix_isHermitian E φ
    let q : (κ → ℝ) → ℝ := fun c ↦ E.energyNorm (∑ i : κ, c i • (φ i : W1p volume E.domain 2)) ^ 2
    0 ≤ hA.minEigenvalue ∧ hA.minEigenvalue ≤ hA.maxEigenvalue ∧
      (∀ c : κ → ℝ, hA.minEigenvalue * ∑ i : κ, (c i) ^ 2 ≤ q c ∧
          q c ≤ hA.maxEigenvalue * ∑ i : κ, (c i) ^ 2) ∧
      (∃ c : κ → ℝ, c ≠ 0 ∧ q c = hA.minEigenvalue * ∑ i : κ, (c i) ^ 2) ∧
      (∃ c : κ → ℝ, c ≠ 0 ∧ q c = hA.maxEigenvalue * ∑ i : κ, (c i) ^ 2) :=
  quad_riesz_bounds (stiffnessMatrix_posSemidef E φ) _ (energyNorm_sum_smul_sq_eq_dotProduct E φ)

/-! ### Section 3.2: Coefficient norm bound and normalized stiffness spectral bounds -/

/-- **Coefficient norm bound (Sec. 3.2)**: if $\|\sum_i d_i \theta_i\|_a = 1$ and $\hat{\mathbb{A}}$
is positive definite, then $\|\mathbf{d}\|_2 \le \lambda_{\min}(\hat{\mathbb{A}})^{-1/2} =
\sqrt{\kappa(\hat{\mathbb{A}}) / \lambda_{\max}(\hat{\mathbb{A}})}$. -/
theorem norm_coeff_le_inv_sqrt_minEigenvalue [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {θ : κ → W1p0 volume E.domain 2} (hA : (stiffnessMatrix E θ).PosDef)
    {d : κ → ℝ} (hnorm : E.energyNorm (∑ i : κ, d i • (θ i : W1p volume E.domain 2)) = 1) :
    ‖WithLp.toLp 2 d‖ ≤ 1 / Real.sqrt hA.isHermitian.minEigenvalue ∧
      1 / Real.sqrt hA.isHermitian.minEigenvalue =
        Real.sqrt ((stiffnessMatrix E θ).l2CondNumber / hA.isHermitian.maxEigenvalue) := by
  have hmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  have hmax_pos : 0 < hA.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hmin_pos hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hnorm_sq : ‖WithLp.toLp 2 d‖ ^ 2 = d ⬝ᵥ d := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  constructor
  · have hquad := hA.isHermitian.minEigenvalue_mul_dotProduct_le d
    rw [← energyNorm_sum_smul_sq_eq_dotProduct, hnorm, one_pow, ← hnorm_sq] at hquad
    have hsq : ‖WithLp.toLp 2 d‖ ^ 2 ≤ (1 / Real.sqrt hA.isHermitian.minEigenvalue) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hmin_pos.le]; exact (le_div_iff₀' hmin_pos).mpr hquad
    nlinarith [norm_nonneg (WithLp.toLp 2 d),
      div_nonneg zero_le_one (Real.sqrt_nonneg hA.isHermitian.minEigenvalue)]
  · rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA]
    have hdiv : hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue /
        hA.isHermitian.maxEigenvalue = 1 / hA.isHermitian.minEigenvalue := by
      field_simp [hmax_pos.ne', hmin_pos.ne']
    rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Rayleigh quotient lower bound: $1 \le \lambda_{\max}(\hat{\mathbb{A}})$ for energy-normalized
basis functions. -/
theorem one_le_maxEigenvalue_stiffnessMatrix [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {θ : κ → W1p0 volume E.domain 2}
    (hnorm : ∀ i : κ, E.energyNorm (θ i : W1p volume E.domain 2) = 1) :
    1 ≤ (stiffnessMatrix_isHermitian E θ).maxEigenvalue := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have h1 := (stiffnessMatrix_isHermitian E θ).dotProduct_le_maxEigenvalue_mul
    (Pi.single i₀ (1 : ℝ) : κ → ℝ)
  rw [dotProduct_single_one_self, mul_one, dotProduct_single_one_mulVec, stiffnessMatrix_apply,
    ← E.energyNorm_sq (θ i₀ : W1p volume E.domain 2), hnorm i₀, one_pow] at h1; exact h1

/-- Gershgorin / overlap upper bound: $\lambda_{\max}(\hat{\mathbb{A}}) \le \mathfrak{n}_o$ when
each energy-normalized basis function interacts with at most $\mathfrak{n}_o$ others. -/
theorem maxEigenvalue_stiffnessMatrix_le_overlap [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {θ : κ → W1p0 volume E.domain 2}
    (hnorm : ∀ i : κ, E.energyNorm (θ i : W1p volume E.domain 2) = 1)
    {nOverlap : ℕ}
    (hoverlap : ∀ i : κ,
      (Finset.univ.filter fun j : κ ↦
        E.energyForm (θ i : W1p volume E.domain 2) (θ j : W1p volume E.domain 2) ≠ 0).card ≤
        nOverlap) :
    (stiffnessMatrix_isHermitian E θ).maxEigenvalue ≤ (nOverlap : ℝ) := by
  refine maxEigenvalue_le_of_gershgorin (stiffnessMatrix_isHermitian E θ) fun i ↦ ?_
  have hdiag : stiffnessMatrix E θ i i = 1 := by
    rw [stiffnessMatrix_apply, ← E.energyNorm_sq (θ i : W1p volume E.domain 2), hnorm i, one_pow]
  have hrow : stiffnessMatrix E θ i i + (stiffnessMatrix E θ).offDiagRowSum i =
      ∑ j : κ, |stiffnessMatrix E θ i j| := by
    rw [Matrix.offDiagRowSum_def, ← Finset.add_sum_erase Finset.univ
      (fun j ↦ |stiffnessMatrix E θ i j|) (Finset.mem_univ i)]
    simp only [Real.norm_eq_abs, hdiag, abs_one]
  rw [hrow]
  let s : Finset κ := Finset.univ.filter fun j : κ ↦
    E.energyForm (θ i : W1p volume E.domain 2) (θ j : W1p volume E.domain 2) ≠ 0
  have hsum_eq : ∑ j : κ, |stiffnessMatrix E θ i j| = ∑ j ∈ s, |stiffnessMatrix E θ i j| := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    rw [stiffnessMatrix_apply, hj, abs_zero]
  rw [hsum_eq]
  calc
    ∑ j ∈ s, |stiffnessMatrix E θ i j| ≤ ∑ _j ∈ s, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
      rw [stiffnessMatrix_apply]
      simpa [hnorm i, hnorm j] using
        E.abs_energyForm_le_energyNorm_mul (θ i : W1p volume E.domain 2)
          (θ j : W1p volume E.domain 2)
    _ = (s.card : ℝ) := by simp
    _ ≤ (nOverlap : ℝ) := by exact_mod_cast hoverlap i

/-- General upper bound $1 \le \lambda_{\max}(\hat{\mathbb{A}}) \le n_e$ for energy-normalized
basis functions. -/
theorem maxEigenvalue_stiffnessMatrix_le_card [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {θ : κ → W1p0 volume E.domain 2}
    (hnorm : ∀ i : κ, E.energyNorm (θ i : W1p volume E.domain 2) = 1) :
    1 ≤ (stiffnessMatrix_isHermitian E θ).maxEigenvalue ∧
      (stiffnessMatrix_isHermitian E θ).maxEigenvalue ≤ (Fintype.card κ : ℝ) :=
  ⟨one_le_maxEigenvalue_stiffnessMatrix E hnorm,
    maxEigenvalue_stiffnessMatrix_le_overlap E hnorm fun _ ↦
      (Finset.card_filter_le _ _).trans_eq Finset.card_univ⟩

private lemma energyForm_sub_self (u v : W1p volume E.domain 2) :
    E.energyForm (u - v) (u - v) = E.energyForm u u - 2 * E.energyForm u v + E.energyForm v v := by
  calc
    E.energyForm (u - v) (u - v)
        = E.energyForm u (u - v) - E.energyForm v (u - v) := E.energyForm_sub_left u v (u - v)
    _ = (E.energyForm u u - E.energyForm u v) - (E.energyForm v u - E.energyForm v v) := by
          rw [E.energyForm_sub_right u u v, E.energyForm_sub_right v u v]
    _ = E.energyForm u u - 2 * E.energyForm u v + E.energyForm v v := by
          rw [E.energyForm_symm v u]; ring

/-- **Strict upper bound (Sec. 3.2)**: if $n_e \ge 2$ (`[Nontrivial κ]`) and the energy-normalized
functions $\{\theta_i\}$ are linearly independent, then
$1 \le \lambda_{\max}(\hat{\mathbb{A}}) < n_e$. -/
theorem maxEigenvalue_stiffnessMatrix_lt_card_of_linearIndependent [Fintype κ] [DecidableEq κ]
    [Nontrivial κ] {θ : κ → W1p0 volume E.domain 2} (hθ : LinearIndependent ℝ θ)
    (hnorm : ∀ i : κ, E.energyNorm (θ i : W1p volume E.domain 2) = 1) :
    1 ≤ (stiffnessMatrix_isHermitian E θ).maxEigenvalue ∧
      (stiffnessMatrix_isHermitian E θ).maxEigenvalue < (Fintype.card κ : ℝ) := by
  refine ⟨one_le_maxEigenvalue_stiffnessMatrix E hnorm, ?_⟩
  obtain ⟨v, hv_ne, _, hv_eig, _⟩ := exists_unit_eigenvector_of_eq (stiffnessMatrix_isHermitian E θ)
    (stiffnessMatrix_isHermitian E θ).isGreatest_range_eigenvalues_maxEigenvalue.1
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul hv_eig hv_ne
  rw [Matrix.mem_gershgorinRowDisk_iff, Real.norm_eq_abs] at hi
  have hθ' : LinearIndependent ℝ (fun k ↦ (θ k : W1p volume E.domain 2)) :=
    hθ.map' (W1p0 volume E.domain 2).subtype (Submodule.ker_subtype _)
  have hdiag : stiffnessMatrix E θ i i = 1 := by
    rw [stiffnessMatrix_apply, ← E.energyNorm_sq (θ i : W1p volume E.domain 2), hnorm i, one_pow]
  have hoff_lt : ∀ j ∈ Finset.univ.erase i, |stiffnessMatrix E θ i j| < 1 := by
    intro j hj
    have hij : j ≠ i := Finset.ne_of_mem_erase hj
    let ui : W1p volume E.domain 2 := (θ i : W1p volume E.domain 2)
    let uj : W1p volume E.domain 2 := (θ j : W1p volume E.domain 2)
    have hsub_ne : ui - uj ≠ 0 :=
      fun h0 ↦ hij (hθ'.injective (sub_eq_zero.mp h0)).symm
    have hadd_ne : ui + uj ≠ 0 := by
      intro h0
      let c : κ → ℝ := Pi.single i 1 + Pi.single j 1
      have hsum : ∑ k : κ, c k • (θ k : W1p volume E.domain 2) = 0 := by
        simp only [c, Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul,
          one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact h0
      have hi0 := Fintype.linearIndependent_iff.mp hθ' c hsum i
      simp [c, hij.symm] at hi0
    have hsub_pos : 0 < E.energyNorm (ui - uj) ^ 2 := by
      have hne : E.energyNorm (ui - uj) ≠ 0 := fun h0 ↦
        hsub_ne <| congrArg Subtype.val <|
          (E.energyNorm_eq_zero_iff ⟨ui - uj, Submodule.sub_mem _ (θ i).2 (θ j).2⟩).mp h0
      exact sq_pos_of_pos (lt_of_le_of_ne (E.energyNorm_nonneg _) (Ne.symm hne))
    have hadd_pos : 0 < E.energyNorm (ui + uj) ^ 2 := by
      have hne : E.energyNorm (ui + uj) ≠ 0 := fun h0 ↦
        hadd_ne <| congrArg Subtype.val <|
          (E.energyNorm_eq_zero_iff ⟨ui + uj, Submodule.add_mem _ (θ i).2 (θ j).2⟩).mp h0
      exact sq_pos_of_pos (lt_of_le_of_ne (E.energyNorm_nonneg _) (Ne.symm hne))
    have hni : E.energyForm ui ui = 1 := by
      rw [← E.energyNorm_sq ui, hnorm i, one_pow]
    have hnj : E.energyForm uj uj = 1 := by
      rw [← E.energyNorm_sq uj, hnorm j, one_pow]
    have hsub_eq := energyForm_sub_self E ui uj
    have hadd_eq := E.energyForm_add_self ui uj
    rw [E.energyNorm_sq (ui - uj), hsub_eq, hni, hnj] at hsub_pos
    rw [E.energyNorm_sq (ui + uj), hadd_eq, hni, hnj] at hadd_pos
    rw [stiffnessMatrix_apply, abs_lt]; constructor <;> linarith
  have hcard : 1 < Fintype.card κ := Fintype.one_lt_card
  have hne_erase : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
  have hsum_lt : (stiffnessMatrix E θ).offDiagRowSum i < (Fintype.card κ : ℝ) - 1 := by
    rw [Matrix.offDiagRowSum_def]
    calc
      ∑ j ∈ Finset.univ.erase i, ‖stiffnessMatrix E θ i j‖
          < ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hne_erase fun j hj ↦ by
              simpa [Real.norm_eq_abs] using hoff_lt j hj
      _ = (Fintype.card κ : ℝ) - 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              Nat.cast_sub (by omega), Nat.cast_one]
  linarith [(abs_le.mp hi).2, hdiag]

/-- If two $H^1(\Omega)$ functions have a.e. disjoint gradients on $\Omega$, their energy inner
product vanishes. -/
theorem energyForm_eq_zero_of_ae_disjoint_gradient (u v : W1p volume E.domain 2)
    (hdisj : ∀ᵐ x ∂volume.restrict E.domSet, W1p.gradient u x = 0 ∨ W1p.gradient v x = 0) :
    E.energyForm u v = 0 := by
  rw [E.energyForm_def, TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  have hzero : (fun x ↦ TauCeti.PDE.matrixBilinearForm (E.coeff x)
      (W1p.gradient v x) (W1p.gradient u x)) =ᵐ[volume.restrict E.domSet] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hdisj] with x hx
    rcases hx with hu | hv
    · simp [hu, TauCeti.PDE.matrixBilinearForm_apply]
    · simp [hv]
  rw [integral_congr_ae hzero, integral_zero]

/-- Support-overlap bridge: if each $\varphi_i$ has gradient vanishing a.e. outside $S_i$ and the
indices $j$ whose support $S_j$ overlaps $S_i$ inside $\Omega$ lie in a finite set of size at most
`nOverlap`, then each row of the stiffness matrix has at most `nOverlap` nonzero entries. -/
theorem card_energyForm_ne_zero_le_of_support_overlap [Fintype κ]
    (φ : κ → W1p0 volume E.domain 2)
    (S : κ → Set (EuclideanSpace ℝ (Fin (n + 1))))
    (hsupp : ∀ i : κ, ∀ᵐ x ∂volume.restrict E.domSet,
      x ∉ S i → W1p.gradient (φ i : W1p volume E.domain 2) x = 0)
    {nOverlap : ℕ}
    (hoverlap : ∀ i : κ, ∃ t : Finset κ, t.card ≤ nOverlap ∧
      ∀ j : κ, (S i ∩ S j ∩ E.domSet).Nonempty → j ∈ t) :
    ∀ i : κ,
      (Finset.univ.filter fun j : κ ↦
        E.energyForm (φ i : W1p volume E.domain 2) (φ j : W1p volume E.domain 2) ≠ 0).card ≤
        nOverlap := by
  intro i; obtain ⟨t, ht_card, ht⟩ := hoverlap i
  refine (Finset.card_le_card fun j hj ↦ ?_).trans ht_card
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  refine ht j ?_; by_contra hnot; apply hj
  refine energyForm_eq_zero_of_ae_disjoint_gradient E _ _ ?_
  filter_upwards [hsupp i, hsupp j, ae_restrict_mem E.domain.isOpen.measurableSet] with x hi hj' hx
  by_cases hiS : x ∈ S i
  · exact Or.inr (hj' fun hjS ↦ hnot ⟨x, ⟨hiS, hjS⟩, hx⟩)
  · exact Or.inl (hi hiS)

end EnergyStiffness

/-! ### Theorem 3.3 (`HSLOD-Stiffness-Blocks-condnum-estimate`) -/

section StiffnessBlockConditioning

variable {n L : ℕ} {H₀ : ℝ}

/-- The cell-average projection matrix $\mathbf{P} \in \mathbb{R}^{N_\ell \times |\kappa|}$ with
entries $\mathbf{P}_{T j} = \fint_T \varphi_j$. -/
noncomputable def projMatrix {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1)) {κ : Type*}
    (φ : κ → W1p0 volume Ω 2) : Matrix (ℋ.Idx ℓ) κ ℝ :=
  Matrix.of fun T j ↦
    ⨍ x in ((ℋ.mesh ℓ).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      W1p.value (φ j : W1p volume Ω 2) x

theorem projMatrix_def {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1)) {κ : Type*}
    (φ : κ → W1p0 volume Ω 2) :
    projMatrix ℋ ℓ φ = Matrix.of fun T j ↦
      ⨍ x in ((ℋ.mesh ℓ).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value (φ j : W1p volume Ω 2) x := by rfl

@[simp] theorem projMatrix_apply {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1)) {κ : Type*}
    (φ : κ → W1p0 volume Ω 2) (T : ℋ.Idx ℓ) (j : κ) :
    projMatrix ℋ ℓ φ T j =
      ⨍ x in ((ℋ.mesh ℓ).cell T : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value (φ j : W1p volume Ω 2) x := by rfl

/-- The scaled projection matrix $\hat{\mathbf{P}} = H_\ell^{\frac{d}{2}-1} \mathbf{P}$
($d = n + 1$). -/
noncomputable def scaledProjMatrix {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1)) {κ : Type*}
    (φ : κ → W1p0 volume Ω 2) : Matrix (ℋ.Idx ℓ) κ ℝ :=
  (ℋ.meshSize ℓ) ^ (((n + 1 : ℝ) / 2) - 1) • projMatrix ℋ ℓ φ

theorem scaledProjMatrix_def {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1)) {κ : Type*}
    (φ : κ → W1p0 volume Ω 2) :
    scaledProjMatrix ℋ ℓ φ =
      (ℋ.meshSize ℓ) ^ (((n + 1 : ℝ) / 2) - 1) • projMatrix ℋ ℓ φ := by rfl

@[simp] theorem scaledProjMatrix_apply {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1)) {κ : Type*}
    (φ : κ → W1p0 volume Ω 2) (T : ℋ.Idx ℓ) (j : κ) :
    scaledProjMatrix ℋ ℓ φ T j =
      (ℋ.meshSize ℓ) ^ (((n + 1 : ℝ) / 2) - 1) * projMatrix ℋ ℓ φ T j := by rfl

private lemma rpow_half_sub_one_sq {H : ℝ} (hH : 0 < H) (n : ℕ) :
    (H ^ (((n + 1 : ℝ) / 2) - 1)) ^ 2 = H ^ ((n + 1 : ℝ) - 2) := by
  rw [sq, ← Real.rpow_add hH]; congr 1; ring

private lemma rpow_dim_sub_two_mul_sq {H : ℝ} (hH : 0 < H) (n : ℕ) :
    H ^ ((n + 1 : ℝ) - 2) * H ^ 2 = H ^ (n + 1) := by
  rw [← Real.rpow_natCast H 2, ← Real.rpow_add hH, ← Real.rpow_natCast H (n + 1)]
  congr 1; push_cast; ring

/-- Scaling identity $\lambda_{\min}(\hat{\mathbf{P}}^T \hat{\mathbf{P}}) =
H_\ell^{d-2} \lambda_{\min}(\mathbf{P}^T \mathbf{P})$. -/
theorem minEigenvalue_scaledProjMatrix_eq {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1)) {κ : Type*}
    [Fintype κ] [DecidableEq κ] [Nonempty κ] (φ : κ → W1p0 volume Ω 2) :
    (transpose_mul_self_isHermitian (scaledProjMatrix ℋ ℓ φ)).minEigenvalue =
      (ℋ.meshSize ℓ) ^ ((n + 1 : ℝ) - 2) *
        (transpose_mul_self_isHermitian (projMatrix ℋ ℓ φ)).minEigenvalue := by
  rw [scaledProjMatrix_def, minEigenvalue_smul_transpose_mul_self,
    rpow_half_sub_one_sq (ℋ.meshSize_pos ℓ) n]

private lemma value_sum_smul {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {κ : Type*} [Fintype κ]
    (u : κ → W1p volume Ω 2) (c : κ → ℝ) :
    W1p.value (∑ j : κ, c j • u j) = ∑ j : κ, c j • W1p.value (u j) := by
  rw [← W1p.valueL_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, W1p.valueL_apply]

private lemma proj_lower_bound_norm_value_sq {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1)) {κ : Type*}
    [Fintype κ] [DecidableEq κ] [Nonempty κ] (φ : κ → W1p0 volume Ω 2) (c : κ → ℝ) :
    (ℋ.meshSize ℓ) ^ (n + 1) *
        (transpose_mul_self_isHermitian (projMatrix ℋ ℓ φ)).minEigenvalue * (c ⬝ᵥ c) ≤
      ‖W1p.value (∑ j : κ, c j • (φ j : W1p volume Ω 2))‖ ^ 2 := by
  have hH : 0 < ℋ.meshSize ℓ := ℋ.meshSize_pos ℓ
  have hproj_eq : (ℋ.mesh ℓ).l2Proj (W1p.value (∑ j : κ, c j • (φ j : W1p volume Ω 2))) =
      ∑ j : κ, c j • (ℋ.mesh ℓ).l2Proj (W1p.value (φ j : W1p volume Ω 2)) := by
    rw [value_sum_smul, (ℋ.mesh ℓ).l2Proj_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (ℋ.mesh ℓ).l2Proj_smul _ _
  have hgram : ‖∑ j : κ, c j • (ℋ.mesh ℓ).l2Proj (W1p.value (φ j : W1p volume Ω 2))‖ ^ 2 =
      (ℋ.meshSize ℓ) ^ (n + 1) * (c ⬝ᵥ ((projMatrix ℋ ℓ φ)ᵀ * projMatrix ℋ ℓ φ) *ᵥ c) := by
    refine ((ℋ.mesh ℓ).norm_sum_l2Proj_sq_eq
      (fun j ↦ W1p.value (φ j : W1p volume Ω 2)) c).trans ?_
    rw [ℋ.meshSize_def ℓ, projMatrix_def]
  have hle_quad :=
    (transpose_mul_self_isHermitian (projMatrix ℋ ℓ φ)).minEigenvalue_mul_dotProduct_le c
  calc
    (ℋ.meshSize ℓ) ^ (n + 1) *
        (transpose_mul_self_isHermitian (projMatrix ℋ ℓ φ)).minEigenvalue * (c ⬝ᵥ c)
        = (ℋ.meshSize ℓ) ^ (n + 1) *
            ((transpose_mul_self_isHermitian (projMatrix ℋ ℓ φ)).minEigenvalue * (c ⬝ᵥ c)) := by
          ring
    _ ≤ (ℋ.meshSize ℓ) ^ (n + 1) * (c ⬝ᵥ ((projMatrix ℋ ℓ φ)ᵀ * projMatrix ℋ ℓ φ) *ᵥ c) :=
          mul_le_mul_of_nonneg_left hle_quad (pow_nonneg hH.le _)
    _ = ‖(ℋ.mesh ℓ).l2Proj (W1p.value (∑ j : κ, c j • (φ j : W1p volume Ω 2)))‖ ^ 2 := by
          rw [hproj_eq, hgram]
    _ ≤ ‖W1p.value (∑ j : κ, c j • (φ j : W1p volume Ω 2))‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((ℋ.mesh ℓ).norm_l2Proj_le _) 2

/-- **Theorem `HSLOD-Stiffness-Blocks-condnum-estimate` (smallest eigenvalue, level $\ell > 0$)**:
if $\Pi_{\ell} \varphi_i = 0$ at level $\ell \in \mathrm{Fin}\,L$, then
$\lambda_{\min}(\hat{\mathbb{A}}) \ge \frac{\pi^2 \alpha}{4}
\lambda_{\min}(\hat{\mathbf{P}}^T \hat{\mathbf{P}})$. -/
theorem minEigenvalue_stiffnessMatrix_ge_of_l2Proj_eq_zero
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L)
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (φ : κ → W1p0 volume E.domain 2)
    (hproj : ∀ i : κ,
      (ℋ.mesh ℓ.castSucc).l2Proj (W1p.value (φ i : W1p volume E.domain 2)) = 0) :
    (π ^ 2 * E.alpha / 4) *
        (transpose_mul_self_isHermitian (scaledProjMatrix ℋ ℓ.succ φ)).minEigenvalue ≤
      (stiffnessMatrix_isHermitian E φ).minEigenvalue := by
  have hH : 0 < ℋ.meshSize ℓ.succ := ℋ.meshSize_pos ℓ.succ
  have hHc := ℋ.meshSize_castSucc_eq_two_mul_succ ℓ
  rw [minEigenvalue_scaledProjMatrix_eq]
  refine le_minEigenvalue_of_forall_le (stiffnessMatrix_isHermitian E φ) fun c ↦ ?_
  let u : W1p volume E.domain 2 := ∑ j : κ, c j • (φ j : W1p volume E.domain 2)
  have hproj_u : (ℋ.mesh ℓ.castSucc).l2Proj (W1p.value u) = 0 := by
    rw [show u = ∑ j : κ, c j • (φ j : W1p volume E.domain 2) from rfl,
      value_sum_smul, (ℋ.mesh ℓ.castSucc).l2Proj_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [(ℋ.mesh ℓ.castSucc).l2Proj_smul, hproj j, smul_zero]
  have hnp : ‖W1p.value u‖ ≤ (ℋ.meshSize ℓ.castSucc / π) * ‖W1p.gradient u‖ := by
    have h0 := (ℋ.mesh ℓ.castSucc).norm_sub_l2Proj_le u
    rw [hproj_u, sub_zero, ← ℋ.meshSize_def ℓ.castSucc] at h0; exact h0
  have hnp_sq : ‖W1p.value u‖ ^ 2 ≤
      (4 * (ℋ.meshSize ℓ.succ) ^ 2 / (π ^ 2 * E.alpha)) * (c ⬝ᵥ stiffnessMatrix E φ *ᵥ c) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnp 2
    have hgr : ‖W1p.gradient u‖ ^ 2 ≤ E.energyForm u u / E.alpha :=
      (le_div_iff₀' E.alpha_pos).mpr (E.alpha_mul_norm_gradient_sq_le_energyForm u)
    have hform : E.energyForm u u = c ⬝ᵥ stiffnessMatrix E φ *ᵥ c := by
      rw [← E.energyNorm_sq, energyNorm_sum_smul_sq_eq_dotProduct]
    rw [mul_pow, div_pow, hHc, mul_pow] at h1
    calc
      ‖W1p.value u‖ ^ 2
          ≤ (2 ^ 2 * (ℋ.meshSize ℓ.succ) ^ 2 / π ^ 2) * (E.energyForm u u / E.alpha) :=
            h1.trans (mul_le_mul_of_nonneg_left hgr
              (div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _)))
      _ = (4 * (ℋ.meshSize ℓ.succ) ^ 2 / (π ^ 2 * E.alpha)) *
            (c ⬝ᵥ stiffnessMatrix E φ *ᵥ c) := by rw [hform]; ring
  have hfac_pos : 0 < π ^ 2 * E.alpha / (4 * (ℋ.meshSize ℓ.succ) ^ 2) := by
    have := E.alpha_pos; have := Real.pi_pos; positivity
  have hmul := mul_le_mul_of_nonneg_left
    ((proj_lower_bound_norm_value_sq ℋ ℓ.succ φ c).trans hnp_sq) hfac_pos.le
  have hrhs : (π ^ 2 * E.alpha / (4 * (ℋ.meshSize ℓ.succ) ^ 2)) *
      ((4 * (ℋ.meshSize ℓ.succ) ^ 2 / (π ^ 2 * E.alpha)) *
        (c ⬝ᵥ stiffnessMatrix E φ *ᵥ c)) = c ⬝ᵥ stiffnessMatrix E φ *ᵥ c := by
    field_simp [Real.pi_pos.ne', E.alpha_pos.ne', hH.ne']
  have hlhs : (π ^ 2 * E.alpha / (4 * (ℋ.meshSize ℓ.succ) ^ 2)) *
      ((ℋ.meshSize ℓ.succ) ^ (n + 1) *
        (transpose_mul_self_isHermitian (projMatrix ℋ ℓ.succ φ)).minEigenvalue * (c ⬝ᵥ c)) =
      (π ^ 2 * E.alpha / 4) * ((ℋ.meshSize ℓ.succ) ^ ((n + 1 : ℝ) - 2) *
        (transpose_mul_self_isHermitian (projMatrix ℋ ℓ.succ φ)).minEigenvalue) * (c ⬝ᵥ c) := by
    rw [← rpow_dim_sub_two_mul_sq hH n]; field_simp [hH.ne']
  rw [hlhs, hrhs] at hmul; exact hmul

/-- **Theorem `HSLOD-Stiffness-Blocks-condnum-estimate` (smallest eigenvalue, level $\ell = 0$ /
general $\ell$)**:
$\lambda_{\min}(\hat{\mathbb{A}}) \ge
\frac{\pi^2 \alpha}{\mathrm{diam}(\Omega)^2} H_\ell^2
\lambda_{\min}(\hat{\mathbf{P}}^T \hat{\mathbf{P}})$. -/
theorem minEigenvalue_stiffnessMatrix_ge_poincare
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin (L + 1))
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (φ : κ → W1p0 volume E.domain 2) :
    (π ^ 2 * E.alpha / Metric.diam E.domSet ^ 2) * (ℋ.meshSize ℓ) ^ 2 *
        (transpose_mul_self_isHermitian (scaledProjMatrix ℋ ℓ φ)).minEigenvalue ≤
      (stiffnessMatrix_isHermitian E φ).minEigenvalue := by
  have hH : 0 < ℋ.meshSize ℓ := ℋ.meshSize_pos ℓ
  by_cases hdiam : Metric.diam E.domSet = 0
  · rw [hdiam, zero_pow two_ne_zero, div_zero, zero_mul, zero_mul]
    exact (stiffnessMatrix_isHermitian E φ).posSemidef_iff_minEigenvalue_nonneg.mp
      (stiffnessMatrix_posSemidef E φ)
  · have hdiam_pos : 0 < Metric.diam E.domSet := lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hdiam)
    rw [minEigenvalue_scaledProjMatrix_eq]
    refine le_minEigenvalue_of_forall_le (stiffnessMatrix_isHermitian E φ) fun c ↦ ?_
    have hpf := E.norm_value_le_diam_div_pi_sqrt_alpha_mul_energyNorm
      ⟨∑ j : κ, c j • (φ j : W1p volume E.domain 2), sum_smul_mem_w1p0 φ c⟩
    have hpf_sq : ‖W1p.value (∑ j : κ, c j • (φ j : W1p volume E.domain 2))‖ ^ 2 ≤
        (Metric.diam E.domSet ^ 2 / (π ^ 2 * E.alpha)) * (c ⬝ᵥ stiffnessMatrix E φ *ᵥ c) := by
      have hsq_eq := energyNorm_sum_smul_sq_eq_dotProduct E φ c
      have hreal : ∀ a b : ℝ, 0 ≤ a →
          a ≤ (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * b →
          a ^ 2 ≤ (Metric.diam E.domSet ^ 2 / (π ^ 2 * E.alpha)) * b ^ 2 := by
        intro a b ha hab
        have h1 := pow_le_pow_left₀ ha hab 2
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt E.alpha_pos.le] at h1
        exact h1
      have h2 := hreal _ _ (norm_nonneg _) hpf
      rw [hsq_eq] at h2
      exact h2
    have hfac_pos : 0 < π ^ 2 * E.alpha / Metric.diam E.domSet ^ 2 := by
      have := E.alpha_pos; have := Real.pi_pos; positivity
    have hmul := mul_le_mul_of_nonneg_left
      ((proj_lower_bound_norm_value_sq ℋ ℓ φ c).trans hpf_sq) hfac_pos.le
    have hrhs : (π ^ 2 * E.alpha / Metric.diam E.domSet ^ 2) *
        ((Metric.diam E.domSet ^ 2 / (π ^ 2 * E.alpha)) *
          (c ⬝ᵥ stiffnessMatrix E φ *ᵥ c)) = c ⬝ᵥ stiffnessMatrix E φ *ᵥ c := by
      field_simp [Real.pi_pos.ne', E.alpha_pos.ne', hdiam_pos.ne']
    have hlhs : (π ^ 2 * E.alpha / Metric.diam E.domSet ^ 2) *
        ((ℋ.meshSize ℓ) ^ (n + 1) *
          (transpose_mul_self_isHermitian (projMatrix ℋ ℓ φ)).minEigenvalue * (c ⬝ᵥ c)) =
        (π ^ 2 * E.alpha / Metric.diam E.domSet ^ 2) * (ℋ.meshSize ℓ) ^ 2 *
          ((ℋ.meshSize ℓ) ^ ((n + 1 : ℝ) - 2) *
            (transpose_mul_self_isHermitian (projMatrix ℋ ℓ φ)).minEigenvalue) * (c ⬝ᵥ c) := by
      rw [← rpow_dim_sub_two_mul_sq hH n]; ring
    rw [hlhs, hrhs] at hmul; exact hmul

private lemma l2CondNumber_stiffnessMatrix_le_of_minEigenvalue_ge
    (E : EllipticCoefficient n) {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {φ : κ → W1p0 volume E.domain 2}
    (hnorm : ∀ i : κ, E.energyNorm (φ i : W1p volume E.domain 2) = 1)
    {nOverlap : ℕ}
    (hoverlap : ∀ i : κ,
      (Finset.univ.filter fun j : κ ↦
        E.energyForm (φ i : W1p volume E.domain 2) (φ j : W1p volume E.domain 2) ≠ 0).card ≤
        nOverlap)
    {lb : ℝ} (hlb_pos : 0 < lb) (hlb : lb ≤ (stiffnessMatrix_isHermitian E φ).minEigenvalue) :
    (stiffnessMatrix E φ).PosDef ∧ (stiffnessMatrix E φ).l2CondNumber ≤ (nOverlap : ℝ) / lb := by
  have hpd : (stiffnessMatrix E φ).PosDef :=
    (stiffnessMatrix_isHermitian E φ).posDef_iff_minEigenvalue_pos.mpr (hlb_pos.trans_le hlb)
  refine ⟨hpd, ?_⟩
  rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hpd]
  exact div_le_div₀ (Nat.cast_nonneg _)
    (maxEigenvalue_stiffnessMatrix_le_overlap E hnorm hoverlap) hlb_pos hlb

/-- **Theorem `HSLOD-Stiffness-Blocks-condnum-estimate` (condition number, level $\ell > 0$)**:
mesh-independent condition number bound
$\kappa(\hat{\mathbb{A}}) \le
\frac{4 \mathfrak{n}_{o,\ell}}{\pi^2 \alpha \lambda_{\min}(\hat{\mathbf{P}}^T \hat{\mathbf{P}})}$.
-/
theorem l2CondNumber_stiffnessMatrix_le_of_l2Proj_eq_zero
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L)
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (φ : κ → W1p0 volume E.domain 2)
    (hproj : ∀ i : κ,
      (ℋ.mesh ℓ.castSucc).l2Proj (W1p.value (φ i : W1p volume E.domain 2)) = 0)
    (hnorm : ∀ i : κ, E.energyNorm (φ i : W1p volume E.domain 2) = 1)
    {nOverlap : ℕ}
    (hoverlap : ∀ i : κ,
      (Finset.univ.filter fun j : κ ↦
        E.energyForm (φ i : W1p volume E.domain 2) (φ j : W1p volume E.domain 2) ≠ 0).card ≤
        nOverlap)
    (hPpos : 0 < (transpose_mul_self_isHermitian (scaledProjMatrix ℋ ℓ.succ φ)).minEigenvalue) :
    (stiffnessMatrix E φ).PosDef ∧
      (stiffnessMatrix E φ).l2CondNumber ≤
        (4 * (nOverlap : ℝ)) /
          (π ^ 2 * E.alpha *
            (transpose_mul_self_isHermitian (scaledProjMatrix ℋ ℓ.succ φ)).minEigenvalue) := by
  have hlow_pos : 0 < (π ^ 2 * E.alpha / 4) *
      (transpose_mul_self_isHermitian (scaledProjMatrix ℋ ℓ.succ φ)).minEigenvalue := by
    have := E.alpha_pos; have := Real.pi_pos; positivity
  obtain ⟨hpd, hcond⟩ := l2CondNumber_stiffnessMatrix_le_of_minEigenvalue_ge E hnorm hoverlap
    hlow_pos (minEigenvalue_stiffnessMatrix_ge_of_l2Proj_eq_zero E ℋ ℓ φ hproj)
  refine ⟨hpd, hcond.trans_eq ?_⟩
  field_simp [Real.pi_pos.ne', E.alpha_pos.ne', hPpos.ne']

/-- **Theorem `HSLOD-Stiffness-Blocks-condnum-estimate` (condition number, level $\ell = 0$ /
general $\ell$)**:
$\kappa(\hat{\mathbb{A}}) \le
\frac{\mathrm{diam}(\Omega)^2 \mathfrak{n}_{o,\ell}}{\pi^2 \alpha
\lambda_{\min}(\hat{\mathbf{P}}^T \hat{\mathbf{P}})} H_\ell^{-2}$. -/
theorem l2CondNumber_stiffnessMatrix_le_poincare
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin (L + 1))
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (φ : κ → W1p0 volume E.domain 2)
    (hnorm : ∀ i : κ, E.energyNorm (φ i : W1p volume E.domain 2) = 1)
    {nOverlap : ℕ}
    (hoverlap : ∀ i : κ,
      (Finset.univ.filter fun j : κ ↦
        E.energyForm (φ i : W1p volume E.domain 2) (φ j : W1p volume E.domain 2) ≠ 0).card ≤
        nOverlap)
    (hPpos : 0 < (transpose_mul_self_isHermitian (scaledProjMatrix ℋ ℓ φ)).minEigenvalue) :
    (stiffnessMatrix E φ).PosDef ∧
      (stiffnessMatrix E φ).l2CondNumber ≤
        ((Metric.diam E.domSet ^ 2 * (nOverlap : ℝ)) /
          (π ^ 2 * E.alpha *
            (transpose_mul_self_isHermitian (scaledProjMatrix ℋ ℓ φ)).minEigenvalue)) *
          (ℋ.meshSize ℓ) ^ (-2 : ℤ) := by
  have hH : 0 < ℋ.meshSize ℓ := ℋ.meshSize_pos ℓ
  have hdiam_pos : 0 < Metric.diam E.domSet := by
    by_contra hle
    have hdiam0 : Metric.diam E.domSet = 0 := le_antisymm (not_lt.mp hle) Metric.diam_nonneg
    obtain ⟨i₀⟩ := ‹Nonempty κ›
    have hpf := E.norm_value_le_diam_div_pi_sqrt_alpha_mul_energyNorm (φ i₀)
    rw [hdiam0, zero_div, zero_mul] at hpf
    have hval0 : ‖W1p.value (φ i₀ : W1p volume E.domain 2)‖ = 0 := le_antisymm hpf (norm_nonneg _)
    let e₀ : κ → ℝ := Pi.single i₀ 1
    have hlb := proj_lower_bound_norm_value_sq ℋ ℓ φ e₀
    have hsum : ∑ j : κ, e₀ j • (φ j : W1p volume E.domain 2) = (φ i₀ : W1p volume E.domain 2) := by
      simp [e₀, Pi.single_apply]
    rw [hsum, hval0, zero_pow two_ne_zero, dotProduct_single_one_self, mul_one] at hlb
    have hP0 : 0 < (transpose_mul_self_isHermitian (projMatrix ℋ ℓ φ)).minEigenvalue := by
      rw [minEigenvalue_scaledProjMatrix_eq] at hPpos
      exact pos_of_mul_pos_right hPpos (Real.rpow_nonneg hH.le _)
    linarith [mul_pos (pow_pos hH (n + 1)) hP0]
  have hlow_pos : 0 < (π ^ 2 * E.alpha / Metric.diam E.domSet ^ 2) * (ℋ.meshSize ℓ) ^ 2 *
      (transpose_mul_self_isHermitian (scaledProjMatrix ℋ ℓ φ)).minEigenvalue := by
    have := E.alpha_pos; have := Real.pi_pos; positivity
  obtain ⟨hpd, hcond⟩ := l2CondNumber_stiffnessMatrix_le_of_minEigenvalue_ge E hnorm hoverlap
    hlow_pos (minEigenvalue_stiffnessMatrix_ge_poincare E ℋ ℓ φ)
  refine ⟨hpd, hcond.trans_eq ?_⟩
  rw [zpow_neg, zpow_ofNat]
  field_simp [Real.pi_pos.ne', E.alpha_pos.ne', hdiam_pos.ne', hPpos.ne', hH.ne']

end StiffnessBlockConditioning

/-! ### Appendix B: Projection decoupling, ideal block spectrum, level-0 perturbation, and QR -/

section AppendixB

/-- **Energy norm bound by triangle inequality (Eq. `HSLOD-energy-norm-bound-appdx`)**:
$\|\sum_{T \in S} d_T \theta_T\|_a \le C_\dagger |S| H^{\frac{d}{2}-1}$. -/
theorem energyNorm_sum_smul_le_of_normalized {n : ℕ} (E : EllipticCoefficient n) {ι : Type*}
    (S : Finset ι) (θ : ι → W1p volume E.domain 2) (d : ι → ℝ)
    (hnorm : ∀ T ∈ S, E.energyNorm (θ T) = 1) {C_dagger H : ℝ}
    (hd : ∀ T ∈ S, |d T| ≤ C_dagger * H ^ (((n + 1 : ℝ) / 2) - 1)) :
    E.energyNorm (∑ T ∈ S, d T • θ T) ≤
      C_dagger * (S.card : ℝ) * H ^ (((n + 1 : ℝ) / 2) - 1) := by
  calc
    E.energyNorm (∑ T ∈ S, d T • θ T) ≤ ∑ T ∈ S, E.energyNorm (d T • θ T) := E.energyNorm_sum_le S _
    _ = ∑ T ∈ S, |d T| :=
          Finset.sum_congr rfl fun T hT ↦ by rw [E.energyNorm_smul, hnorm T hT, mul_one]
    _ ≤ ∑ _T ∈ S, C_dagger * H ^ (((n + 1 : ℝ) / 2) - 1) := Finset.sum_le_sum hd
    _ = C_dagger * (S.card : ℝ) * H ^ (((n + 1 : ℝ) / 2) - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Rayleigh quotient decoupling (Appendix B)**: for $\mathbf{P} = \widetilde{\mathbf{P}}
\mathbf{N}$ with $\mathbf{N} = \mathrm{diag}(w)$,
$\lambda_{\min}(\mathbf{P}^T \mathbf{P}) \ge \lambda_{\min}(\widetilde{\mathbf{P}}^T
\widetilde{\mathbf{P}}) \lambda_{\min}(\mathbf{N}^2)$. -/
theorem minEigenvalue_transpose_mul_diagonal_ge {m κ : Type*} [Fintype m] [Fintype κ]
    [DecidableEq κ] [Nonempty κ] (Ptilde : Matrix m κ ℝ) (w : κ → ℝ) :
    (transpose_mul_self_isHermitian Ptilde).minEigenvalue *
        (isHermitian_diagonal_real (fun i ↦ (w i) ^ 2)).minEigenvalue ≤
      (transpose_mul_self_isHermitian (Ptilde * Matrix.diagonal w)).minEigenvalue := by
  have hPtilde_nn : 0 ≤ (transpose_mul_self_isHermitian Ptilde).minEigenvalue :=
    (transpose_mul_self_isHermitian Ptilde).posSemidef_iff_minEigenvalue_nonneg.mp
      (transpose_mul_self_posSemidef Ptilde)
  refine le_minEigenvalue_of_forall_le _ fun x ↦ ?_
  let y : κ → ℝ := Matrix.diagonal w *ᵥ x
  have hquad : x ⬝ᵥ ((Ptilde * Matrix.diagonal w)ᵀ * (Ptilde * Matrix.diagonal w)) *ᵥ x =
      y ⬝ᵥ (Ptildeᵀ * Ptilde) *ᵥ y := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  have hy_dot : y ⬝ᵥ y = x ⬝ᵥ Matrix.diagonal (fun i ↦ (w i) ^ 2) *ᵥ x := by
    simp only [y, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc
    (transpose_mul_self_isHermitian Ptilde).minEigenvalue *
        (isHermitian_diagonal_real (fun i ↦ (w i) ^ 2)).minEigenvalue * (x ⬝ᵥ x)
        = (transpose_mul_self_isHermitian Ptilde).minEigenvalue *
            ((isHermitian_diagonal_real (fun i ↦ (w i) ^ 2)).minEigenvalue * (x ⬝ᵥ x)) := by ring
    _ ≤ (transpose_mul_self_isHermitian Ptilde).minEigenvalue * (y ⬝ᵥ y) := by
          rw [hy_dot]
          exact mul_le_mul_of_nonneg_left
            ((isHermitian_diagonal_real (fun i ↦ (w i) ^ 2)).minEigenvalue_mul_dotProduct_le x)
            hPtilde_nn
    _ ≤ y ⬝ᵥ (Ptildeᵀ * Ptilde) *ᵥ y :=
          (transpose_mul_self_isHermitian Ptilde).minEigenvalue_mul_dotProduct_le y
    _ = x ⬝ᵥ ((Ptilde * Matrix.diagonal w)ᵀ * (Ptilde * Matrix.diagonal w)) *ᵥ x := hquad.symm

/-- Scaled Rayleigh quotient decoupling (Sec. 3.3):
$\lambda_{\min}(\hat{\mathbf{P}}^T \hat{\mathbf{P}}) \ge H^{d-2}
\lambda_{\min}(\widetilde{\mathbf{P}}^T \widetilde{\mathbf{P}}) \lambda_{\min}(\mathbf{N}^2)$. -/
theorem minEigenvalue_scaled_transpose_mul_diagonal_ge {m κ : Type*} [Fintype m] [Fintype κ]
    [DecidableEq κ] [Nonempty κ] (n : ℕ) {H : ℝ} (hH : 0 < H)
    (Ptilde : Matrix m κ ℝ) (w : κ → ℝ) :
    let Phat : Matrix m κ ℝ := H ^ (((n + 1 : ℝ) / 2) - 1) • (Ptilde * Matrix.diagonal w)
    H ^ ((n + 1 : ℝ) - 2) * (transpose_mul_self_isHermitian Ptilde).minEigenvalue *
        (isHermitian_diagonal_real (fun i ↦ (w i) ^ 2)).minEigenvalue ≤
      (transpose_mul_self_isHermitian Phat).minEigenvalue := by
  dsimp only
  rw [minEigenvalue_smul_transpose_mul_self, rpow_half_sub_one_sq hH n, mul_assoc]
  exact mul_le_mul_of_nonneg_left (minEigenvalue_transpose_mul_diagonal_ge Ptilde w)
    (Real.rpow_nonneg hH.le _)

/-- **Equation `Eigen-Min-Estimate-Ptilde` (Appendix B)**: reciprocal bounds on
$\lambda_{\min}(\mathbf{P}^T \mathbf{P})$ and $\lambda_{\min}(\hat{\mathbf{P}}^T \hat{\mathbf{P}})$.
-/
theorem inv_minEigenvalue_transpose_mul_diagonal_le {m κ : Type*} [Fintype m] [Fintype κ]
    [DecidableEq κ] [Nonempty κ] (n : ℕ) {H C_dagger : ℝ} {N_s : ℕ} (hH : 0 < H)
    (Ptilde : Matrix m κ ℝ) (norms : κ → ℝ)
    (hnorms_pos : ∀ i : κ, 0 < norms i)
    (hnorms_le : ∀ i : κ, norms i ≤ C_dagger * (N_s : ℝ) * H ^ (((n + 1 : ℝ) / 2) - 1))
    (hPtilde : 0 < (transpose_mul_self_isHermitian Ptilde).minEigenvalue) :
    let w : κ → ℝ := fun i ↦ (norms i)⁻¹
    let P : Matrix m κ ℝ := Ptilde * Matrix.diagonal w
    let Phat : Matrix m κ ℝ := H ^ (((n + 1 : ℝ) / 2) - 1) • P
    0 < (transpose_mul_self_isHermitian P).minEigenvalue ∧
      ((transpose_mul_self_isHermitian P).minEigenvalue)⁻¹ ≤
        (C_dagger ^ 2 * (N_s : ℝ) ^ 2 * H ^ ((n + 1 : ℝ) - 2)) /
          (transpose_mul_self_isHermitian Ptilde).minEigenvalue ∧
      ((transpose_mul_self_isHermitian Phat).minEigenvalue)⁻¹ ≤
        (C_dagger ^ 2 * (N_s : ℝ) ^ 2) /
          (transpose_mul_self_isHermitian Ptilde).minEigenvalue := by
  dsimp only
  set w : κ → ℝ := fun i ↦ (norms i)⁻¹
  set P : Matrix m κ ℝ := Ptilde * Matrix.diagonal w
  set M : ℝ := C_dagger * (N_s : ℝ) * H ^ (((n + 1 : ℝ) / 2) - 1)
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hM_pos : 0 < M := lt_of_lt_of_le (hnorms_pos i₀) (hnorms_le i₀)
  have hM_sq : M ^ 2 = C_dagger ^ 2 * (N_s : ℝ) ^ 2 * H ^ ((n + 1 : ℝ) - 2) := by
    calc M ^ 2 = C_dagger ^ 2 * (N_s : ℝ) ^ 2 * (H ^ (((n + 1 : ℝ) / 2) - 1)) ^ 2 := by ring
      _ = C_dagger ^ 2 * (N_s : ℝ) ^ 2 * H ^ ((n + 1 : ℝ) - 2) := by rw [rpow_half_sub_one_sq hH n]
  have hN2_ge : (M ^ 2)⁻¹ ≤ (isHermitian_diagonal_real (fun i ↦ (w i) ^ 2)).minEigenvalue := by
    rw [minEigenvalue_diagonal]
    refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    simpa [w, inv_pow] using
      pow_le_pow_left₀ (inv_nonneg.mpr hM_pos.le) (inv_anti₀ (hnorms_pos i) (hnorms_le i)) 2
  have hlow : (transpose_mul_self_isHermitian Ptilde).minEigenvalue * (M ^ 2)⁻¹ ≤
      (transpose_mul_self_isHermitian P).minEigenvalue :=
    (mul_le_mul_of_nonneg_left hN2_ge hPtilde.le).trans
      (minEigenvalue_transpose_mul_diagonal_ge Ptilde w)
  have hlow_pos : 0 < (transpose_mul_self_isHermitian Ptilde).minEigenvalue * (M ^ 2)⁻¹ :=
    mul_pos hPtilde (inv_pos.mpr (sq_pos_of_pos hM_pos))
  have hP_inv : ((transpose_mul_self_isHermitian P).minEigenvalue)⁻¹ ≤
      (C_dagger ^ 2 * (N_s : ℝ) ^ 2 * H ^ ((n + 1 : ℝ) - 2)) /
        (transpose_mul_self_isHermitian Ptilde).minEigenvalue :=
    (inv_anti₀ hlow_pos hlow).trans_eq (by rw [mul_inv, inv_inv, div_eq_inv_mul, hM_sq])
  have hHd_pos : 0 < H ^ ((n + 1 : ℝ) - 2) := Real.rpow_pos_of_pos hH _
  refine ⟨hlow_pos.trans_le hlow, hP_inv, ?_⟩
  rw [minEigenvalue_smul_transpose_mul_self, rpow_half_sub_one_sq hH n, mul_inv]
  calc
    (H ^ ((n + 1 : ℝ) - 2))⁻¹ * ((transpose_mul_self_isHermitian P).minEigenvalue)⁻¹
        ≤ (H ^ ((n + 1 : ℝ) - 2))⁻¹ *
            ((C_dagger ^ 2 * (N_s : ℝ) ^ 2 * H ^ ((n + 1 : ℝ) - 2)) /
              (transpose_mul_self_isHermitian Ptilde).minEigenvalue) :=
          mul_le_mul_of_nonneg_left hP_inv (inv_nonneg.mpr hHd_pos.le)
    _ = (C_dagger ^ 2 * (N_s : ℝ) ^ 2) /
          (transpose_mul_self_isHermitian Ptilde).minEigenvalue := by
          field_simp [hHd_pos.ne', hPtilde.ne']

/-! #### Ideal block eigenvalue (Remark `Remark-basis-well-behavior-measure` & Appendix B) -/

/-- The ideal Gram block $M_\iota = I + J$ with diagonal entries `2` and off-diagonal
entries `1`. -/
def idealBlockMatrix (ι : Type*) [DecidableEq ι] : Matrix ι ι ℝ := 1 + Matrix.of fun _ _ ↦ (1 : ℝ)

theorem idealBlockMatrix_def (ι : Type*) [DecidableEq ι] :
    idealBlockMatrix ι = 1 + Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

@[simp] theorem idealBlockMatrix_apply (ι : Type*) [DecidableEq ι] (i j : ι) :
    idealBlockMatrix ι i j = if i = j then 2 else 1 := by
  simp only [idealBlockMatrix_def, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  split_ifs <;> norm_num

theorem idealBlockMatrix_isHermitian (ι : Type*) [DecidableEq ι] :
    (idealBlockMatrix ι).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, idealBlockMatrix_apply]
  split_ifs <;> simp_all [eq_comm]

private lemma quad_idealBlockMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    x ⬝ᵥ idealBlockMatrix ι *ᵥ x = (x ⬝ᵥ x) + (∑ i : ι, x i) ^ 2 := by
  rw [idealBlockMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]; congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, sq, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

/-- Exact smallest eigenvalue of $I + J$: `1` when $|\iota| \ge 2$ ($d \ge 2$) and `2` when
$|\iota| = 1$ ($d = 1$). -/
theorem minEigenvalue_idealBlockMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (idealBlockMatrix_isHermitian ι).minEigenvalue = if Fintype.card ι = 1 then 2 else 1 := by
  split_ifs with h1
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have huniv : (Finset.univ : Finset ι) = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ i₀, fun j _ ↦ Fintype.card_le_one_iff.mp h1.le j i₀⟩
    refine le_antisymm ?_ (le_minEigenvalue_of_forall_le _ fun x ↦ ?_)
    · have hle := (idealBlockMatrix_isHermitian ι).minEigenvalue_mul_dotProduct_le (fun _ ↦ 1)
      rw [quad_idealBlockMatrix, real_dotProduct_self_eq_sum_sq, huniv] at hle; norm_num at hle
      exact hle
    · rw [quad_idealBlockMatrix, real_dotProduct_self_eq_sum_sq, huniv]; simp [two_mul]
  · refine le_antisymm ?_ (le_minEigenvalue_of_forall_le _ fun x ↦ by
      rw [one_mul, quad_idealBlockMatrix]; linarith [sq_nonneg (∑ i : ι, x i)])
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := ι)
      (by have := Fintype.card_pos (α := ι); omega)
    let v : ι → ℝ := Pi.single a 1 - Pi.single b 1
    have hv_sum : ∑ i : ι, v i = 0 := by simp [v]
    have hv_dot : v ⬝ᵥ v = 2 := by
      rw [real_dotProduct_self_eq_sum_sq]
      have hite : ∀ i : ι, (v i) ^ 2 = (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
        intro i; simp only [v, Pi.sub_apply, Pi.single_apply]; split_ifs <;> simp_all
      simp_rw [hite, Finset.sum_add_distrib]; norm_num
    have hle := (idealBlockMatrix_isHermitian ι).minEigenvalue_mul_dotProduct_le v
    rw [quad_idealBlockMatrix, hv_sum, hv_dot] at hle; linarith

/-- Universal lower bound $\lambda_{\min}(I + J) \ge 1$ for every nonempty finite index type. -/
theorem one_le_minEigenvalue_idealBlockMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    1 ≤ (idealBlockMatrix_isHermitian ι).minEigenvalue := by
  rw [minEigenvalue_idealBlockMatrix_eq]; split_ifs <;> norm_num

/-- Block-diagonal matrix with identical $I + J$ blocks indexed by coarse cells $B$. -/
def blockDiagIdealMatrix (B ι : Type*) [DecidableEq B] [DecidableEq ι] :
    Matrix (B × ι) (B × ι) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then idealBlockMatrix ι p.2 q.2 else 0

theorem blockDiagIdealMatrix_def (B ι : Type*) [DecidableEq B] [DecidableEq ι] :
    blockDiagIdealMatrix B ι =
      Matrix.of fun p q ↦ if p.1 = q.1 then idealBlockMatrix ι p.2 q.2 else 0 := by rfl

@[simp] theorem blockDiagIdealMatrix_apply (B ι : Type*) [DecidableEq B] [DecidableEq ι]
    (p q : B × ι) :
    blockDiagIdealMatrix B ι p q = if p.1 = q.1 then idealBlockMatrix ι p.2 q.2 else 0 := by rfl

theorem blockDiagIdealMatrix_isHermitian (B ι : Type*) [DecidableEq B] [DecidableEq ι] :
    (blockDiagIdealMatrix B ι).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, blockDiagIdealMatrix_apply,
    idealBlockMatrix_apply]
  split_ifs <;> simp_all [eq_comm]

private lemma quad_blockDiagIdealMatrix {B ι : Type*} [Fintype B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] (x : B × ι → ℝ) :
    x ⬝ᵥ blockDiagIdealMatrix B ι *ᵥ x = (x ⬝ᵥ x) + ∑ b : B, (∑ i : ι, x (b, i)) ^ 2 := by
  have hmul : ∀ b i, (blockDiagIdealMatrix B ι *ᵥ x) (b, i) = x (b, i) + ∑ j : ι, x (b, j) := by
    intro b i; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · have hsplit : ∀ j : ι, blockDiagIdealMatrix B ι (b, i) (b, j) * x (b, j) =
          (if i = j then x (b, j) else 0) + x (b, j) := fun j ↦ by
        simp only [blockDiagIdealMatrix_apply, ↓reduceIte, idealBlockMatrix_apply]
        split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]; simp
    · intro b' _ hb'
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [blockDiagIdealMatrix_apply, hb'.symm]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [dotProduct, Fintype.sum_prod_type]; simp_rw [hmul, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [dotProduct, Fintype.sum_prod_type]
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [sq, Finset.sum_mul]

/-- Exact smallest eigenvalue of `blockDiagIdealMatrix`: `1` when $|\iota| \ge 2$ ($d \ge 2$) and
`2` when $|\iota| = 1$ ($d = 1$). -/
theorem minEigenvalue_blockDiagIdealMatrix_eq {B ι : Type*} [Fintype B] [DecidableEq B]
    [Nonempty B] [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (blockDiagIdealMatrix_isHermitian B ι).minEigenvalue =
      if Fintype.card ι = 1 then 2 else 1 := by
  split_ifs with h1
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have huniv : (Finset.univ : Finset ι) = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ i₀, fun j _ ↦ Fintype.card_le_one_iff.mp h1.le j i₀⟩
    refine le_antisymm ?_ (le_minEigenvalue_of_forall_le _ fun x ↦ ?_)
    · obtain ⟨b₀⟩ := ‹Nonempty B›
      let v : B × ι → ℝ := Pi.single (b₀, i₀) 1
      have hle := (blockDiagIdealMatrix_isHermitian B ι).minEigenvalue_mul_dotProduct_le v
      have hv_sum : ∑ b : B, (∑ i : ι, v (b, i)) ^ 2 = 1 := by
        rw [Finset.sum_eq_single b₀]
        · simp [v, huniv]
        · intro b _ hb; simp [v, huniv, hb]
        · intro h; exact absurd (Finset.mem_univ b₀) h
      rw [quad_blockDiagIdealMatrix, dotProduct_single_one_self, hv_sum, mul_one] at hle; linarith
    · rw [quad_blockDiagIdealMatrix, real_dotProduct_self_eq_sum_sq, Fintype.sum_prod_type]
      simp [huniv, two_mul]
  · refine le_antisymm ?_ (le_minEigenvalue_of_forall_le _ fun x ↦ by
      rw [one_mul, quad_blockDiagIdealMatrix]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun (b : B) _ ↦ sq_nonneg (∑ i : ι, x (b, i))])
    obtain ⟨b₀⟩ := ‹Nonempty B›
    obtain ⟨a, c, hac⟩ := Fintype.exists_pair_of_one_lt_card (α := ι)
      (by have := Fintype.card_pos (α := ι); omega)
    let v : B × ι → ℝ := Pi.single (b₀, a) 1 - Pi.single (b₀, c) 1
    have hv_sum : ∀ b : B, ∑ i : ι, v (b, i) = 0 := fun b ↦ by
      simp only [v, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]
      by_cases hb : b = b₀ <;> simp [hb]
    have hv_dot : v ⬝ᵥ v = 2 := by
      rw [real_dotProduct_self_eq_sum_sq]
      have hite : ∀ p : B × ι, (v p) ^ 2 =
          (if p = (b₀, a) then 1 else 0) + (if p = (b₀, c) then 1 else 0) := by
        intro p; simp only [v, Pi.sub_apply, Pi.single_apply]
        split_ifs with h1a h2c
        · exact absurd (Prod.mk.inj (h1a.symm.trans h2c)).2 hac
        · norm_num
        · norm_num
        · norm_num
      simp_rw [hite, Finset.sum_add_distrib]; norm_num
    have hle := (blockDiagIdealMatrix_isHermitian B ι).minEigenvalue_mul_dotProduct_le v
    have hzero : ∑ b : B, (∑ i : ι, v (b, i)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by rw [hv_sum b, zero_pow two_ne_zero]
    rw [quad_blockDiagIdealMatrix, hv_dot, hzero, add_zero] at hle; linarith

/-- Universal lower bound $\lambda_{\min}(\widetilde{\mathbf{P}}^T \widetilde{\mathbf{P}}) \ge 1$
for the ideal block-diagonal matrix. -/
theorem one_le_minEigenvalue_blockDiagIdealMatrix {B ι : Type*} [Fintype B] [DecidableEq B]
    [Nonempty B] [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    1 ≤ (blockDiagIdealMatrix_isHermitian B ι).minEigenvalue := by
  rw [minEigenvalue_blockDiagIdealMatrix_eq]; split_ifs <;> norm_num

/-- Exact realization of Appendix B: if $\widetilde{\mathbf{P}}$ has entries $+1$ on distinct
cells $T_{b,i}$, $-1$ on the coarse-cell reference child $\widetilde{T}_b$, and `0` elsewhere,
then $\widetilde{\mathbf{P}}^T \widetilde{\mathbf{P}} = \mathrm{blockDiagIdealMatrix}\,B\,\iota$.
-/
theorem transpose_mul_self_idealProjMatrix_eq {m B ι : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq B] [DecidableEq ι] (child : B → ι → m) (refChild : B → m)
    (hchild_inj : Function.Injective (fun p : B × ι ↦ child p.1 p.2))
    (href_inj : Function.Injective refChild)
    (hdisj : ∀ (b₁ b₂ : B) (i : ι), child b₁ i ≠ refChild b₂) :
    let Ptilde : Matrix m (B × ι) ℝ :=
      Matrix.of fun K p ↦ if K = child p.1 p.2 then 1 else if K = refChild p.1 then -1 else 0
    Ptildeᵀ * Ptilde = blockDiagIdealMatrix B ι := by
  dsimp only; ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, blockDiagIdealMatrix_apply,
    idealBlockMatrix_apply]
  have hterm : ∀ K : m,
      (if K = child b₁ i₁ then (1 : ℝ) else if K = refChild b₁ then -1 else 0) *
      (if K = child b₂ i₂ then (1 : ℝ) else if K = refChild b₂ then -1 else 0) =
      (if K = child b₁ i₁ ∧ b₁ = b₂ ∧ i₁ = i₂ then 1 else 0) +
      (if K = refChild b₁ ∧ b₁ = b₂ then 1 else 0) := by
    intro K
    by_cases h1 : K = child b₁ i₁
    · subst h1; by_cases h2 : child b₁ i₁ = child b₂ i₂
      · rcases Prod.mk.inj (hchild_inj h2) with ⟨rfl, rfl⟩; simp [hdisj b₁ b₁ i₁]
      · have hne : ¬ (b₁ = b₂ ∧ i₁ = i₂) := by rintro ⟨rfl, rfl⟩; exact h2 rfl
        simp [h2, hne, hdisj b₁ b₁ i₁, hdisj b₁ b₂ i₁]
    · by_cases hr1 : K = refChild b₁
      · subst hr1; by_cases hr2 : refChild b₁ = refChild b₂
        · have hb := href_inj hr2; subst hb; simp [h1, (hdisj b₁ b₁ i₂).symm]
        · have hnb : b₁ ≠ b₂ := fun h ↦ hr2 (congrArg refChild h)
          simp [h1, (hdisj b₂ b₁ i₂).symm, hr2, hnb]
      · simp [h1, hr1]
  simp_rw [hterm, Finset.sum_add_distrib]
  by_cases hb : b₁ = b₂
  · subst hb; by_cases hi : i₁ = i₂
    · subst hi; simp; norm_num
    · simp [hi]
  · simp [hb]

/-! #### Level-0 perturbation bound and QR local orthogonalization rescaling -/

section LevelZeroAndQR

open scoped Matrix.Norms.L2Operator

/-- **Level-0 operator-norm perturbation bound (Appendix B)**: for $\mathbf{C} = I + \delta$ with
$\|\delta\|_2 \le 1$, $\lambda_{\min}(\mathbf{C}^T \mathbf{C}) \ge (1 - \|\delta\|_2)^2$. -/
theorem minEigenvalue_transpose_mul_self_one_add_ge {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (δ : Matrix κ κ ℝ) (hδ : ‖δ‖ ≤ 1) :
    (1 - ‖δ‖) ^ 2 ≤ (transpose_mul_self_isHermitian (1 + δ)).minEigenvalue := by
  refine le_minEigenvalue_of_forall_le _ fun x ↦ ?_
  let xe : EuclideanSpace ℝ κ := WithLp.toLp 2 x
  have hxe_sq : ‖xe‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]; simp [xe, dotProduct, Real.norm_eq_abs, sq]
  have hCx_sq : x ⬝ᵥ ((1 + δ)ᵀ * (1 + δ)) *ᵥ x = ‖(1 + δ).toEuclideanLin xe‖ ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      EuclideanSpace.norm_sq_eq]
    change ∑ i : κ, ((1 + δ) *ᵥ x) i * ((1 + δ) *ᵥ x) i = ∑ i : κ, ‖((1 + δ) *ᵥ x) i‖ ^ 2
    simp [Real.norm_eq_abs, sq]
  have hlin : (1 + δ).toEuclideanLin xe = xe + δ.toEuclideanLin xe := by
    apply WithLp.ofLp_injective 2; change (1 + δ) *ᵥ x = x + δ *ᵥ x
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
  have htri : (1 - ‖δ‖) * ‖xe‖ ≤ ‖(1 + δ).toEuclideanLin xe‖ := by
    have h1 : ‖xe‖ - ‖δ.toEuclideanLin xe‖ ≤ ‖xe + δ.toEuclideanLin xe‖ := by
      simpa using norm_sub_le (xe + δ.toEuclideanLin xe) (δ.toEuclideanLin xe)
    have h2 : ‖δ.toEuclideanLin xe‖ ≤ ‖δ‖ * ‖xe‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) δ).le_opNorm xe
    rw [hlin]; linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hδ) (norm_nonneg xe)) htri 2
  rw [mul_pow, hxe_sq, ← hCx_sq] at hsq; exact hsq

/-- Schur-test operator-norm bound: if every row and column of $\delta$ has at most `s` nonzero
entries and $|\delta_{ij}| \le \delta_s$ ($\delta_s \ge 0$), then $\|\delta\|_2 \le s \delta_s$. -/
theorem l2_opNorm_le_sparse_mul_entry {κ : Type*} [Fintype κ] [DecidableEq κ]
    (δ : Matrix κ κ ℝ) {s : ℕ} {δ_s : ℝ} (hδs : 0 ≤ δ_s)
    (hentry : ∀ i j : κ, |δ i j| ≤ δ_s)
    (hrow : ∀ i : κ, (Finset.univ.filter fun j : κ ↦ δ i j ≠ 0).card ≤ s)
    (hcol : ∀ j : κ, (Finset.univ.filter fun i : κ ↦ δ i j ≠ 0).card ≤ s) :
    ‖δ‖ ≤ (s : ℝ) * δ_s := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg s) hδs) fun x ↦ ?_
  have hsq : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) δ) x‖ ^ 2 ≤ ((s : ℝ) * δ_s * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, mul_pow, EuclideanSpace.norm_sq_eq]
    have hrow_le : ∀ i : κ,
        ‖((Matrix.toEuclideanCLM (𝕜 := ℝ) δ) x) i‖ ^ 2 ≤
          (s : ℝ) * δ_s ^ 2 *
            ∑ j ∈ Finset.univ.filter (fun j : κ ↦ δ i j ≠ 0), (x.ofLp j) ^ 2 := by
      intro i; let R : Finset κ := Finset.univ.filter fun j : κ ↦ δ i j ≠ 0
      have heval : ((Matrix.toEuclideanCLM (𝕜 := ℝ) δ) x) i = ∑ j ∈ R, δ i j * x.ofLp j := by
        change (δ *ᵥ x.ofLp) i = _; rw [Matrix.mulVec, dotProduct]; symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        rw [hj, zero_mul]
      have habs : |∑ j ∈ R, δ i j * x.ofLp j| ≤ δ_s * ∑ j ∈ R, |x.ofLp j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hentry i j) (abs_nonneg _)).trans_eq
          (Finset.mul_sum _ _ _).symm
      have hcs : (∑ j ∈ R, |x.ofLp j|) ^ 2 ≤ (R.card : ℝ) * ∑ j ∈ R, (x.ofLp j) ^ 2 := by
        simpa [sq_abs] using sq_sum_le_card_mul_sum_sq (s := R) (f := fun j ↦ |x.ofLp j|)
      rw [Real.norm_eq_abs, heval]
      calc
        |∑ j ∈ R, δ i j * x.ofLp j| ^ 2
            ≤ (δ_s * ∑ j ∈ R, |x.ofLp j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = δ_s ^ 2 * (∑ j ∈ R, |x.ofLp j|) ^ 2 := mul_pow _ _ _
        _ ≤ δ_s ^ 2 * ((s : ℝ) * ∑ j ∈ R, (x.ofLp j) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (hcs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hrow i)
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (sq_nonneg _)
        _ = (s : ℝ) * δ_s ^ 2 * ∑ j ∈ R, (x.ofLp j) ^ 2 := by ring
    have hswap : ∑ i : κ, ∑ j ∈ Finset.univ.filter (fun j : κ ↦ δ i j ≠ 0), (x.ofLp j) ^ 2 ≤
        (s : ℝ) * ∑ j : κ, ‖x j‖ ^ 2 := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hxj : (x.ofLp j) ^ 2 = ‖x j‖ ^ 2 := by simp [Real.norm_eq_abs]
      rw [hxj]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcol j) (sq_nonneg _)
    calc
      ∑ i : κ, ‖((Matrix.toEuclideanCLM (𝕜 := ℝ) δ) x) i‖ ^ 2
          ≤ (s : ℝ) * δ_s ^ 2 *
              ∑ i : κ, ∑ j ∈ Finset.univ.filter (fun j : κ ↦ δ i j ≠ 0), (x.ofLp j) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hrow_le i
      _ ≤ (s : ℝ) * δ_s ^ 2 * ((s : ℝ) * ∑ j : κ, ‖x j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hswap (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      _ = (s : ℝ) ^ 2 * δ_s ^ 2 * ∑ j : κ, ‖x j‖ ^ 2 := by ring
  nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℝ) δ) x),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg s) hδs) (norm_nonneg x)]

/-- Sparse level-0 perturbation bound (Appendix B): if every row and column of $\delta$ has at most
`s` nonzero entries, $|\delta_{ij}| \le \delta_s$, and $s \delta_s < 1$, then
$0 < (1 - s \delta_s)^2 \le \lambda_{\min}((I + \delta)^T (I + \delta))$. -/
theorem minEigenvalue_transpose_mul_self_one_add_ge_of_sparse {κ : Type*} [Fintype κ]
    [DecidableEq κ] [Nonempty κ] (δ : Matrix κ κ ℝ) {s : ℕ} {δ_s : ℝ} (hδs : 0 ≤ δ_s)
    (hentry : ∀ i j : κ, |δ i j| ≤ δ_s)
    (hrow : ∀ i : κ, (Finset.univ.filter fun j : κ ↦ δ i j ≠ 0).card ≤ s)
    (hcol : ∀ j : κ, (Finset.univ.filter fun i : κ ↦ δ i j ≠ 0).card ≤ s)
    (hsmall : (s : ℝ) * δ_s < 1) :
    0 < (1 - (s : ℝ) * δ_s) ^ 2 ∧
      (1 - (s : ℝ) * δ_s) ^ 2 ≤ (transpose_mul_self_isHermitian (1 + δ)).minEigenvalue := by
  have hnorm := l2_opNorm_le_sparse_mul_entry δ hδs hentry hrow hcol
  have h1 : 0 < 1 - (s : ℝ) * δ_s := sub_pos.mpr hsmall
  exact ⟨sq_pos_of_pos h1,
    (pow_le_pow_left₀ h1.le (sub_le_sub_left hnorm 1) 2).trans
      (minEigenvalue_transpose_mul_self_one_add_ge δ (hnorm.trans hsmall.le))⟩

/-- Zero-diagonal level-0 perturbation bound (Appendix B): if $\delta_{ii} = 0$,
$|\delta_{ij}| \le \delta_s$, and $(N_0 - 1) \delta_s < 1$, then
$0 < (1 - (N_0 - 1) \delta_s)^2 \le \lambda_{\min}((I + \delta)^T (I + \delta))$. -/
theorem minEigenvalue_transpose_mul_self_one_add_ge_of_diag_zero {κ : Type*} [Fintype κ]
    [DecidableEq κ] [Nonempty κ] (δ : Matrix κ κ ℝ) {δ_s : ℝ} (hδs : 0 ≤ δ_s)
    (hdiag : ∀ i : κ, δ i i = 0) (hentry : ∀ i j : κ, |δ i j| ≤ δ_s)
    (hsmall : ((Fintype.card κ - 1 : ℕ) : ℝ) * δ_s < 1) :
    0 < (1 - ((Fintype.card κ - 1 : ℕ) : ℝ) * δ_s) ^ 2 ∧
      (1 - ((Fintype.card κ - 1 : ℕ) : ℝ) * δ_s) ^ 2 ≤
        (transpose_mul_self_isHermitian (1 + δ)).minEigenvalue := by
  refine minEigenvalue_transpose_mul_self_one_add_ge_of_sparse δ hδs hentry ?_ ?_ hsmall
  · intro i
    refine (Finset.card_le_card fun j hj ↦ ?_).trans_eq
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ])
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_erase.mpr ⟨fun h ↦ hj (h ▸ hdiag i), Finset.mem_univ j⟩
  · intro j
    refine (Finset.card_le_card fun i hi ↦ ?_).trans_eq
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ])
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_erase.mpr ⟨fun h ↦ hi (h ▸ hdiag j), Finset.mem_univ i⟩

end LevelZeroAndQR

/-- **QR local orthogonalization rescaling (Sec. 3.3 & Appendix B remarks)**: rescaling
$\widetilde{\mathbf{P}}_{\mathrm{QR}} = H^{-(\frac{d}{2}-1)} \widetilde{\mathbf{P}}$ and
$\mathbf{N}_{\mathrm{QR}} = H^{\frac{d}{2}-1} \mathbf{N}$ swaps $H^{d-2}$ between
$\lambda_{\min}(\widetilde{\mathbf{P}}^T \widetilde{\mathbf{P}})$ and $\lambda_{\min}(\mathbf{N}^2)$
while leaving $\mathbf{P} = \widetilde{\mathbf{P}} \mathbf{N}$ invariant. -/
theorem qr_rescaling_invariance_and_swap {m κ : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (n : ℕ) {H : ℝ} (hH : 0 < H) (Ptilde : Matrix m κ ℝ) (w : κ → ℝ) :
    let s : ℝ := H ^ (((n + 1 : ℝ) / 2) - 1)
    let PtildeQR : Matrix m κ ℝ := s⁻¹ • Ptilde
    let wQR : κ → ℝ := fun i ↦ s * w i
    PtildeQR * Matrix.diagonal wQR = Ptilde * Matrix.diagonal w ∧
      H ^ ((n + 1 : ℝ) - 2) * (transpose_mul_self_isHermitian PtildeQR).minEigenvalue =
        (transpose_mul_self_isHermitian Ptilde).minEigenvalue ∧
      (isHermitian_diagonal_real (fun i ↦ (wQR i) ^ 2)).minEigenvalue =
        H ^ ((n + 1 : ℝ) - 2) * (isHermitian_diagonal_real (fun i ↦ (w i) ^ 2)).minEigenvalue ∧
      (transpose_mul_self_isHermitian (PtildeQR * Matrix.diagonal wQR)).minEigenvalue =
        (transpose_mul_self_isHermitian (Ptilde * Matrix.diagonal w)).minEigenvalue := by
  dsimp only
  set s : ℝ := H ^ (((n + 1 : ℝ) / 2) - 1)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hH _
  have hs_sq : s ^ 2 = H ^ ((n + 1 : ℝ) - 2) := rpow_half_sub_one_sq hH n
  have hHd_pos : 0 < H ^ ((n + 1 : ℝ) - 2) := Real.rpow_pos_of_pos hH _
  have hP_eq : (s⁻¹ • Ptilde) * Matrix.diagonal (fun i ↦ s * w i) = Ptilde * Matrix.diagonal w := by
    ext i j; simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    field_simp [hs_pos.ne']
  have hdiag_mat : Matrix.diagonal (fun i ↦ (s * w i) ^ 2) =
      H ^ ((n + 1 : ℝ) - 2) • Matrix.diagonal (fun i ↦ (w i) ^ 2) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_pow, hs_sq]
    · simp [hij]
  refine ⟨hP_eq, ?_, ?_, (transpose_mul_self_isHermitian _).minEigenvalue_congr
      (by rw [hP_eq]) (transpose_mul_self_isHermitian _)⟩
  · rw [minEigenvalue_smul_transpose_mul_self, inv_pow, hs_sq, ← mul_assoc,
      mul_inv_cancel₀ hHd_pos.ne', one_mul]
  · rw [(isHermitian_diagonal_real _).minEigenvalue_congr hdiag_mat
      (isHermitian_smul_real (isHermitian_diagonal_real (fun i ↦ (w i) ^ 2)) _)]
    exact minEigenvalue_smul_of_nonneg (isHermitian_diagonal_real (fun i ↦ (w i) ^ 2)) hHd_pos.le

end AppendixB

end Papers.arxiv_2407_18671
