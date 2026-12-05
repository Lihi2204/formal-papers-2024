module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Batselier, "Constructing structured
   tensor priors for Bayesian inverse problems", arXiv:2406.17597 (v1),
   https://arxiv.org/abs/2406.17597. Original paper copyright (c) 2024 Kim Batselier, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2406_17597.StructuredTensors
public import TauCeti.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Nullspace Characterization of Structured Tensor Priors (`arXiv:2406.17597v1`)

This module formalizes Section 3 and Subsection 3.1 of Kim Batselier, *Constructing structured
tensor priors for Bayesian inverse problems*, `arXiv:2406.17597v1`
(`ex_article.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_17597.range_mulVecLin_of_isCovSqrtFactor`,
  `Papers.arxiv_2406_17597.ae_mem_constrainedEuclideanSet_iff_of_isCovSqrtFactor`,
  `Papers.arxiv_2406_17597.support_multivariateGaussian_eq_constrainedEuclideanSet_iff`,
  `Papers.arxiv_2406_17597.support_multivariateGaussian_lastModeSumNullMatrix`:
  column-space equality $\mathrm{range}(\boldsymbol{B}) = \mathrm{range}(\boldsymbol{P}_0)$,
  almost-sure constraint satisfaction ($\mathrm{range}(\boldsymbol{B}) \subseteq \ker A$),
  exact measure-support equality ($\mathrm{range}(\boldsymbol{B}) = \ker A$), and specialization
  to $D$-way tensors with prescribed last-mode sums.
* `Papers.arxiv_2406_17597.blockRowStack`,
  `Papers.arxiv_2406_17597.recursiveNullspaceStage`,
  `Papers.arxiv_2406_17597.recursiveNullspaceBasis`,
  `Papers.arxiv_2406_17597.range_recursiveNullspaceBasis`:
  row-partitioned constraint matrix and Golub–Van Loan recursive nullspace algorithm.

## Source correspondence

* Section 3, Theorem 3.1 (`\label{theo:nullspace}`, `ex_article.tex:354-378`) & Example 7.2
  (`ex_article.tex:839-867`):
  `range_toEuclideanLin_of_isCovSqrtFactor`, `range_mulVecLin_of_isCovSqrtFactor`,
  `forall_isLinearConstrained_add_mulVec_iff`, `mul_eq_zero_iff_range_mulVecLin_le_ker`,
  `ae_mem_constrainedEuclideanSet_iff_of_isCovSqrtFactor`,
  `measure_constrainedEuclideanSet_eq_one_iff_of_isCovSqrtFactor`,
  `support_multivariateGaussian_eq_constrainedEuclideanSet_iff`,
  `support_multivariateGaussian_eq_constrainedEuclideanSet_iff_psdSqrt`,
  `prior_mean_and_covMatrix_of_isCovSqrtFactor`,
  `support_multivariateGaussian_lastModeSumNullMatrix`,
  `nullspace_almostSure_vs_support_counterexample`.
* Subsection 3.1, Algorithm 3.1 (`\label{alg:multipleconstraints}`, `ex_article.tex:397-418`):
  `blockRowStack`, `blockRowStack_mulVec_eq_zero_iff`, `ker_mulVecLin_blockRowStack`,
  `range_mul_eq_inf_ker`, `recursiveNullspaceStage`, `recursiveNullspaceBasis`,
  `recursiveNullspaceStep_injective_and_orthonormal`, `range_recursiveNullspaceBasis`,
  `injective_recursiveNullspaceBasis`, `isOrthonormalCols_recursiveNullspaceBasis`.

## Formalization Notes

* In Theorem 3.1 (`\label{theo:nullspace}`, `ex_article.tex:359-378`), the proof derives
  $\boldsymbol{A}\boldsymbol{w}_0 = \boldsymbol{b}$ and
  $\boldsymbol{A}\sqrt{\boldsymbol{P}_0} = 0$, which characterizes subspace inclusion
  $\mathrm{range}(\sqrt{\boldsymbol{P}_0}) \subseteq \ker A$ (almost-sure constraint
  satisfaction), whereas full span equality $\mathrm{range}(\sqrt{\boldsymbol{P}_0}) = \ker A$
  characterizes exact topological support equality $\mathrm{supp}(\mathcal{N}(\boldsymbol{w}_0,
  \boldsymbol{P}_0)) = \{\boldsymbol{w} \mid \boldsymbol{A}\boldsymbol{w} = \boldsymbol{b}\}$;
  see `nullspace_almostSure_vs_support_counterexample`.
-/

public section

namespace Papers.arxiv_2406_17597

open Matrix ProbabilityTheory MeasureTheory
open scoped BigOperators MatrixOrder InnerProductSpace

/-! ### 1. Full characterization of the Gaussian prior distribution -/

private lemma transpose_mulVec_eq_zero_iff {n r : Type*} [Fintype n] [Fintype r]
    (B : Matrix n r ℝ) (x : n → ℝ) :
    Bᵀ *ᵥ x = 0 ↔ (B * Bᵀ) *ᵥ x = 0 := by
  refine ⟨fun h ↦ by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero], fun h ↦ ?_⟩
  apply dotProduct_self_eq_zero.mp
  have hvx : x ᵥ* B = Bᵀ *ᵥ x := by
    rw [← Matrix.transpose_transpose B, Matrix.vecMul_transpose, Matrix.transpose_transpose]
  calc
    (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) = (x ᵥ* B) ⬝ᵥ (Bᵀ *ᵥ x) := by rw [hvx]
    _ = x ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ x)) := (Matrix.dotProduct_mulVec x B (Bᵀ *ᵥ x)).symm
    _ = x ⬝ᵥ ((B * Bᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [h, dotProduct_zero]

private lemma mem_orthogonal_range_toEuclideanLin_iff {n r : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] (M : Matrix n r ℝ) (x : EuclideanSpace ℝ n) :
    x ∈ (LinearMap.range M.toEuclideanLin)ᗮ ↔ Mᵀ *ᵥ x.ofLp = 0 := by
  have hvx : x.ofLp ᵥ* M = Mᵀ *ᵥ x.ofLp := by
    rw [← Matrix.transpose_transpose M, Matrix.vecMul_transpose, Matrix.transpose_transpose]
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hx
    apply dotProduct_self_eq_zero.mp
    have h0 := hx (M.toEuclideanLin (WithLp.toLp 2 (Mᵀ *ᵥ x.ofLp))) ⟨_, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h0
    change x.ofLp ⬝ᵥ (M *ᵥ (Mᵀ *ᵥ x.ofLp)) = 0 at h0
    rwa [Matrix.dotProduct_mulVec, hvx] at h0
  · intro hx u ⟨y, hy⟩
    subst hy
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) = 0
    rw [Matrix.dotProduct_mulVec, hvx, hx, zero_dotProduct]

/-- For any covariance square-root factor `B` satisfying `B * Bᵀ = P₀`, the Euclidean linear
maps of `B` and `P₀` have identical range. -/
theorem range_toEuclideanLin_of_isCovSqrtFactor {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {P₀ : Matrix n n ℝ} {B : Matrix n r ℝ}
    (hB : IsCovSqrtFactor P₀ B) :
    LinearMap.range B.toEuclideanLin = LinearMap.range P₀.toEuclideanLin := by
  rw [← isCovSqrtFactor_iff.mp hB]
  have horth : (LinearMap.range B.toEuclideanLin)ᗮ =
      (LinearMap.range (B * Bᵀ).toEuclideanLin)ᗮ := by
    ext x
    rw [mem_orthogonal_range_toEuclideanLin_iff, mem_orthogonal_range_toEuclideanLin_iff]
    have hsymm : (B * Bᵀ)ᵀ = B * Bᵀ := by simp [Matrix.transpose_mul]
    rw [hsymm]
    exact transpose_mulVec_eq_zero_iff B x.ofLp
  simpa only [Submodule.orthogonal_orthogonal] using congr_arg Submodule.orthogonal horth

private lemma mem_range_mulVecLin_iff_toEuclideanLin {n k : Type*}
    [Fintype k] [DecidableEq k] (M : Matrix n k ℝ) (y : n → ℝ) :
    y ∈ LinearMap.range M.mulVecLin ↔ WithLp.toLp 2 y ∈ LinearMap.range M.toEuclideanLin :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨WithLp.toLp 2 x, by ext i; exact congr_fun hx i⟩,
    fun ⟨x, hx⟩ ↦ ⟨x.ofLp, congr_arg WithLp.ofLp hx⟩⟩

/-- For any covariance square-root factor `B` satisfying `B * Bᵀ = P₀`, the column spaces
`LinearMap.range B.mulVecLin` and `LinearMap.range P₀.mulVecLin` coincide. -/
theorem range_mulVecLin_of_isCovSqrtFactor {n r : Type*} [Fintype n] [Fintype r]
    {P₀ : Matrix n n ℝ} {B : Matrix n r ℝ} (hB : IsCovSqrtFactor P₀ B) :
    LinearMap.range B.mulVecLin = LinearMap.range P₀.mulVecLin := by
  classical
  have heucl := range_toEuclideanLin_of_isCovSqrtFactor hB
  ext y
  rw [mem_range_mulVecLin_iff_toEuclideanLin, heucl, ← mem_range_mulVecLin_iff_toEuclideanLin]

/-- Every affine sample `w₀ + B *ᵥ x` satisfies the linear constraint `A *ᵥ w = b` if and only
if `w₀` satisfies the constraint and `A * B = 0`. -/
theorem forall_isLinearConstrained_add_mulVec_iff {m n r : Type*} [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (b : m → ℝ) (w₀ : n → ℝ) (B : Matrix n r ℝ) :
    (∀ x : r → ℝ, IsLinearConstrained A b (w₀ + B *ᵥ x)) ↔
      IsLinearConstrained A b w₀ ∧ A * B = 0 := by
  classical
  simp only [isLinearConstrained_iff]
  constructor
  · intro h
    have hw₀ : A *ᵥ w₀ = b := by simpa using h 0
    refine ⟨hw₀, ?_⟩
    ext i j
    have hx := h (Pi.single j 1)
    rw [Matrix.mulVec_add, hw₀, Matrix.mulVec_mulVec, add_eq_left] at hx
    simpa [Matrix.mulVec_single_one] using congr_fun hx i
  · rintro ⟨hw₀, hAB⟩ x
    rw [Matrix.mulVec_add, hw₀, Matrix.mulVec_mulVec, hAB, Matrix.zero_mulVec, add_zero]

/-- Matrix annihilation `A * B = 0` is equivalent to column-space inclusion
`LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin`. -/
theorem mul_eq_zero_iff_range_mulVecLin_le_ker {m n r : Type*} [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (B : Matrix n r ℝ) :
    A * B = 0 ↔ LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  classical
  constructor
  · rintro h _ ⟨x, rfl⟩
    change A *ᵥ (B *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  · intro h
    ext i j
    have h0 : A *ᵥ (B *ᵥ Pi.single j (1 : ℝ)) = 0 := h ⟨Pi.single j 1, rfl⟩
    rw [Matrix.mulVec_mulVec] at h0
    simpa [Matrix.mulVec_single_one] using congr_fun h0 i

/-- The affine set `constrainedEuclideanSet A b` of `(A, b)`-constrained vectors in
`EuclideanSpace ℝ n` is closed. -/
theorem isClosed_constrainedEuclideanSet {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed (constrainedEuclideanSet A b) := by
  rw [constrainedEuclideanSet_def]
  have hcont : Continuous (fun w : EuclideanSpace ℝ n ↦ A *ᵥ w.ofLp) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  exact isClosed_eq hcont continuous_const

private lemma mem_support_multivariateGaussian_iff {n : Type*} [Fintype n] [DecidableEq n]
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosSemidef) (w₀ v : EuclideanSpace ℝ n) :
    v ∈ (multivariateGaussian w₀ P₀).support ↔
      (v - w₀).ofLp ∈ LinearMap.range P₀.mulVecLin := by
  rw [TauCeti.Probability.support_multivariateGaussian hP₀ w₀, SetLike.mem_coe,
    AffineSubspace.mem_mk', vsub_eq_sub]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u.ofLp, congr_arg WithLp.ofLp hu⟩,
    fun ⟨u, hu⟩ ↦ ⟨WithLp.toLp 2 u, by ext i; exact congr_fun hu i⟩⟩

/-- Almost every draw from `multivariateGaussian w₀ P₀` belongs to `constrainedEuclideanSet A b`
if and only if `A *ᵥ w₀.ofLp = b` and `A * B = 0`, for any covariance square-root factor `B` of
`P₀`. -/
theorem ae_mem_constrainedEuclideanSet_iff_of_isCovSqrtFactor {m n r : Type*} [Fintype n]
    [DecidableEq n] [Fintype r] (A : Matrix m n ℝ) (b : m → ℝ) (w₀ : EuclideanSpace ℝ n)
    {P₀ : Matrix n n ℝ} {B : Matrix n r ℝ} (hB : IsCovSqrtFactor P₀ B) :
    (∀ᵐ w ∂(multivariateGaussian w₀ P₀), w ∈ constrainedEuclideanSet A b) ↔
      A *ᵥ w₀.ofLp = b ∧ A * B = 0 := by
  have hP₀ : P₀.PosSemidef := posSemidef_of_isCovSqrtFactor hB
  constructor
  · intro hae
    have hsub : (multivariateGaussian w₀ P₀).support ⊆ constrainedEuclideanSet A b :=
      Measure.support_subset_of_isClosed (isClosed_constrainedEuclideanSet A b) hae
    have hw₀ : A *ᵥ w₀.ofLp = b := mem_constrainedEuclideanSet_iff.mp <| hsub <| by
      rw [mem_support_multivariateGaussian_iff hP₀]; simp
    refine ⟨hw₀, (mul_eq_zero_iff_range_mulVecLin_le_ker A B).mpr ?_⟩
    rw [range_mulVecLin_of_isCovSqrtFactor hB]
    intro u hu
    have hv_mem : w₀ + WithLp.toLp 2 u ∈ (multivariateGaussian w₀ P₀).support := by
      rw [mem_support_multivariateGaussian_iff hP₀, add_sub_cancel_left]
      exact hu
    have hv_con := mem_constrainedEuclideanSet_iff.mp (hsub hv_mem)
    change A *ᵥ (w₀.ofLp + u) = b at hv_con
    rwa [Matrix.mulVec_add, hw₀, add_eq_left] at hv_con
  · rintro ⟨hw₀, hAB⟩
    have hker : LinearMap.range P₀.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
      rw [← range_mulVecLin_of_isCovSqrtFactor hB]
      exact (mul_eq_zero_iff_range_mulVecLin_le_ker A B).mp hAB
    filter_upwards [(multivariateGaussian w₀ P₀).support_mem_ae] with w hw
    have hAw : A *ᵥ (w.ofLp - w₀.ofLp) = 0 :=
      hker ((mem_support_multivariateGaussian_iff hP₀ w₀ w).mp hw)
    rw [Matrix.mulVec_sub, hw₀, sub_eq_zero] at hAw
    exact mem_constrainedEuclideanSet_iff.mpr hAw

/-- Probability-one constraint satisfaction under `multivariateGaussian w₀ P₀` is equivalent to
`A *ᵥ w₀.ofLp = b` and `LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin`. -/
theorem measure_constrainedEuclideanSet_eq_one_iff_of_isCovSqrtFactor {m n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] (A : Matrix m n ℝ) (b : m → ℝ)
    (w₀ : EuclideanSpace ℝ n) {P₀ : Matrix n n ℝ} {B : Matrix n r ℝ}
    (hB : IsCovSqrtFactor P₀ B) :
    multivariateGaussian w₀ P₀ (constrainedEuclideanSet A b) = 1 ↔
      A *ᵥ w₀.ofLp = b ∧ LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  rw [← prob_compl_eq_zero_iff (isClosed_constrainedEuclideanSet A b).measurableSet,
    ← mem_ae_iff]
  change (∀ᵐ w ∂(multivariateGaussian w₀ P₀), w ∈ constrainedEuclideanSet A b) ↔ _
  rw [ae_mem_constrainedEuclideanSet_iff_of_isCovSqrtFactor A b w₀ hB,
    mul_eq_zero_iff_range_mulVecLin_le_ker]

/-- Full nullspace-span characterization of the Gaussian prior: for any covariance square-root
factor `B` of `P₀`, the topological support of `multivariateGaussian w₀ P₀` equals
`constrainedEuclideanSet A b` if and only if `A *ᵥ w₀.ofLp = b` and the columns of `B` span the
right nullspace `LinearMap.ker A.mulVecLin`. -/
theorem support_multivariateGaussian_eq_constrainedEuclideanSet_iff {m n r : Type*} [Fintype n]
    [DecidableEq n] [Fintype r] (A : Matrix m n ℝ) (b : m → ℝ) (w₀ : EuclideanSpace ℝ n)
    {P₀ : Matrix n n ℝ} {B : Matrix n r ℝ} (hB : IsCovSqrtFactor P₀ B) :
    (multivariateGaussian w₀ P₀).support = constrainedEuclideanSet A b ↔
      A *ᵥ w₀.ofLp = b ∧ LinearMap.range B.mulVecLin = LinearMap.ker A.mulVecLin := by
  have hP₀ : P₀.PosSemidef := posSemidef_of_isCovSqrtFactor hB
  rw [range_mulVecLin_of_isCovSqrtFactor hB]
  constructor
  · intro hsupp
    have hw₀ : A *ᵥ w₀.ofLp = b := mem_constrainedEuclideanSet_iff.mp <| by
      rw [← hsupp, mem_support_multivariateGaussian_iff hP₀]; simp
    refine ⟨hw₀, ?_⟩
    ext u
    have hv_iff := Set.ext_iff.mp hsupp (w₀ + WithLp.toLp 2 u)
    rw [mem_support_multivariateGaussian_iff hP₀, add_sub_cancel_left,
      mem_constrainedEuclideanSet_iff] at hv_iff
    change u ∈ LinearMap.range P₀.mulVecLin ↔ A *ᵥ (w₀.ofLp + u) = b at hv_iff
    rwa [Matrix.mulVec_add, hw₀, add_eq_left] at hv_iff
  · rintro ⟨hw₀, hrange⟩
    ext v
    rw [mem_support_multivariateGaussian_iff hP₀, hrange, mem_constrainedEuclideanSet_iff]
    change A *ᵥ (v.ofLp - w₀.ofLp) = 0 ↔ A *ᵥ v.ofLp = b
    rw [Matrix.mulVec_sub, hw₀, sub_eq_zero]

/-- Specialization of the support-equality prior characterization to the canonical symmetric
square root `psdSqrt P₀` of a positive semidefinite covariance matrix `P₀`. -/
theorem support_multivariateGaussian_eq_constrainedEuclideanSet_iff_psdSqrt {m n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (w₀ : EuclideanSpace ℝ n)
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosSemidef) :
    (multivariateGaussian w₀ P₀).support = constrainedEuclideanSet A b ↔
      A *ᵥ w₀.ofLp = b ∧
        LinearMap.range (psdSqrt P₀).mulVecLin = LinearMap.ker A.mulVecLin :=
  support_multivariateGaussian_eq_constrainedEuclideanSet_iff A b w₀
    (isCovSqrtFactor_psdSqrt_of_posSemidef hP₀)

/-- Under any covariance square-root factorization `IsCovSqrtFactor P₀ B`, the Gaussian prior
`multivariateGaussian w₀ P₀` has mean `w₀` and covariance matrix `P₀`. -/
theorem prior_mean_and_covMatrix_of_isCovSqrtFactor {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] (w₀ : EuclideanSpace ℝ n) {P₀ : Matrix n n ℝ} {B : Matrix n r ℝ}
    (hB : IsCovSqrtFactor P₀ B) :
    (∫ w, w ∂(multivariateGaussian w₀ P₀) = w₀) ∧
      TauCeti.covMatrix (multivariateGaussian w₀ P₀) = P₀ :=
  ⟨integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian w₀ (posSemidef_of_isCovSqrtFactor hB)⟩

/-- Concrete intended-domain specialization of the nullspace prior characterization to $D$-way
cubical tensors with prescribed last-mode sums (`1 ≤ J`): choosing square-root factor
`B = lastModeSumNullMatrix D J` yields exact Gaussian support equality with
`constrainedEuclideanSet (lastModeSumMatrix D J) b` whenever `lastModeSumMatrix D J *ᵥ w₀ = b`. -/
theorem support_multivariateGaussian_lastModeSumNullMatrix {D J : ℕ} (hJ : 1 ≤ J)
    (b : Fin 1 × Fin (J ^ (D - 1)) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin J × Fin (J ^ (D - 1))))
    (hw₀ : lastModeSumMatrix D J *ᵥ w₀.ofLp = b) :
    (multivariateGaussian w₀
      (lastModeSumNullMatrix D J * (lastModeSumNullMatrix D J)ᵀ)).support =
      constrainedEuclideanSet (lastModeSumMatrix D J) b :=
  (support_multivariateGaussian_eq_constrainedEuclideanSet_iff
    (lastModeSumMatrix D J) b w₀ (isCovSqrtFactor_iff.mpr rfl)).mpr
    ⟨hw₀, range_lastModeSumNullMatrix_eq_ker hJ⟩

/-- Explicit $1 \times 3$ constraint matrix $A = \begin{pmatrix} 1 & 0 & 0 \end{pmatrix}$ used
to separate almost-sure constraint satisfaction from full nullspace support equality. -/
def sepConstraintMatrix : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0]]

theorem sepConstraintMatrix_def :
    sepConstraintMatrix = Matrix.of ![![1, 0, 0]] := by rfl

/-- Explicit $3 \times 1$ covariance square-root factor $B = \begin{pmatrix} 0 & 1 & 0
\end{pmatrix}^T$ spanning a proper nonzero subspace of $\ker A$. -/
def sepSqrtFactor : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of ![![0], ![1], ![0]]

theorem sepSqrtFactor_def :
    sepSqrtFactor = Matrix.of ![![0], ![1], ![0]] := by rfl

/-- Non-degenerate separation witness on `Fin 3`: `P₀ = B * Bᵀ` is nonzero and almost every draw
from `multivariateGaussian 0 P₀` satisfies `A *ᵥ w = 0`, yet `B` spans a proper subspace of
`ker A` so `(multivariateGaussian 0 P₀).support ≠ constrainedEuclideanSet A 0`. -/
theorem nullspace_almostSure_vs_support_counterexample :
    sepSqrtFactor * sepSqrtFactorᵀ ≠ 0 ∧
      (∀ᵐ w ∂(multivariateGaussian 0 (sepSqrtFactor * sepSqrtFactorᵀ)),
        w ∈ constrainedEuclideanSet sepConstraintMatrix 0) ∧
      LinearMap.range sepSqrtFactor.mulVecLin ≠ LinearMap.ker sepConstraintMatrix.mulVecLin ∧
      (multivariateGaussian 0 (sepSqrtFactor * sepSqrtFactorᵀ)).support ≠
        constrainedEuclideanSet sepConstraintMatrix 0 := by
  have hB : IsCovSqrtFactor (sepSqrtFactor * sepSqrtFactorᵀ) sepSqrtFactor :=
    isCovSqrtFactor_iff.mpr rfl
  have hne : sepSqrtFactor * sepSqrtFactorᵀ ≠ 0 := by
    intro h0
    have h11 : (sepSqrtFactor * sepSqrtFactorᵀ) 1 1 = 0 := by rw [h0]; rfl
    norm_num [sepSqrtFactor_def, Matrix.mul_apply] at h11
  have hAB : sepConstraintMatrix * sepSqrtFactor = 0 := by
    ext i j; fin_cases i; fin_cases j
    norm_num [sepConstraintMatrix_def, sepSqrtFactor_def, Matrix.mul_apply, Fin.sum_univ_three]
  have hae : ∀ᵐ w ∂(multivariateGaussian 0 (sepSqrtFactor * sepSqrtFactorᵀ)),
      w ∈ constrainedEuclideanSet sepConstraintMatrix 0 :=
    (ae_mem_constrainedEuclideanSet_iff_of_isCovSqrtFactor _ _ _ hB).mpr ⟨by simp, hAB⟩
  have hneq_range : LinearMap.range sepSqrtFactor.mulVecLin ≠
      LinearMap.ker sepConstraintMatrix.mulVecLin := by
    intro heq
    have hker : (![0, 0, (1 : ℝ)] : Fin 3 → ℝ) ∈
        LinearMap.ker sepConstraintMatrix.mulVecLin := by
      ext i; fin_cases i
      norm_num [sepConstraintMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [← heq] at hker
    rcases hker with ⟨x, hx⟩
    have hx2 := congr_fun hx 2
    norm_num [sepSqrtFactor_def, Matrix.mulVec, dotProduct] at hx2
  refine ⟨hne, hae, hneq_range, ?_⟩
  rw [Ne, support_multivariateGaussian_eq_constrainedEuclideanSet_iff _ _ _ hB]
  exact fun h ↦ hneq_range h.2

/-! ### 2. Block-row partitioning and recursive nullspace computation -/

/-- Row-partitioned block matrix stacking `S` constraint blocks `A s : Matrix (m s) n ℝ` into a
single matrix indexed by `Σ s : Fin S, m s`. -/
def blockRowStack {S : ℕ} {m : Fin S → Type*} {n : Type*}
    (A : (s : Fin S) → Matrix (m s) n ℝ) : Matrix (Σ s : Fin S, m s) n ℝ :=
  Matrix.of (fun idx j ↦ A idx.1 idx.2 j)

theorem blockRowStack_def {S : ℕ} {m : Fin S → Type*} {n : Type*}
    (A : (s : Fin S) → Matrix (m s) n ℝ) :
    blockRowStack A = Matrix.of (fun idx j ↦ A idx.1 idx.2 j) := by rfl

@[simp, grind =]
theorem blockRowStack_apply {S : ℕ} {m : Fin S → Type*} {n : Type*}
    (A : (s : Fin S) → Matrix (m s) n ℝ) (idx : Σ s : Fin S, m s) (j : n) :
    blockRowStack A idx j = A idx.1 idx.2 j := by rfl

/-- A vector lies in the nullspace of `blockRowStack A` if and only if it lies in the nullspace
of every block `A s`. -/
theorem blockRowStack_mulVec_eq_zero_iff {S : ℕ} {m : Fin S → Type*} {n : Type*} [Fintype n]
    (A : (s : Fin S) → Matrix (m s) n ℝ) (w : n → ℝ) :
    blockRowStack A *ᵥ w = 0 ↔ ∀ s : Fin S, A s *ᵥ w = 0 :=
  ⟨fun h s ↦ funext fun i ↦ congr_fun h ⟨s, i⟩,
    fun h ↦ funext fun ⟨s, i⟩ ↦ congr_fun (h s) i⟩

/-- The right nullspace of `blockRowStack A` equals the intersection of the right nullspaces of
its row blocks `A s`. -/
theorem ker_mulVecLin_blockRowStack {S : ℕ} {m : Fin S → Type*} {n : Type*} [Fintype n]
    (A : (s : Fin S) → Matrix (m s) n ℝ) :
    LinearMap.ker (blockRowStack A).mulVecLin = ⨅ s : Fin S, LinearMap.ker (A s).mulVecLin := by
  ext w
  simp [Submodule.mem_iInf, blockRowStack_mulVec_eq_zero_iff]

/-- Golub–Van Loan recursive nullspace intersection step: if the columns of `V₂` span `K` and
the columns of `Z` span `LinearMap.ker (As * V₂).mulVecLin`, then the columns of `V₂ * Z` span
`K ⊓ LinearMap.ker As.mulVecLin`. -/
theorem range_mul_eq_inf_ker {ms n r q : Type*} [Fintype n] [Fintype r] [Fintype q]
    {V₂ : Matrix n r ℝ} {K : Submodule ℝ (n → ℝ)} {As : Matrix ms n ℝ} {Z : Matrix r q ℝ}
    (hV₂ : LinearMap.range V₂.mulVecLin = K)
    (hZ : LinearMap.range Z.mulVecLin = LinearMap.ker (As * V₂).mulVecLin) :
    LinearMap.range (V₂ * Z).mulVecLin = K ⊓ LinearMap.ker As.mulVecLin := by
  ext w
  simp only [Submodule.mem_inf, LinearMap.mem_range, Matrix.mulVecLin_apply, LinearMap.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩
    rw [← Matrix.mulVec_mulVec]
    have hVmem : V₂ *ᵥ (Z *ᵥ u) ∈ K := hV₂ ▸ ⟨Z *ᵥ u, rfl⟩
    have hZmem : Z *ᵥ u ∈ LinearMap.ker (As * V₂).mulVecLin := hZ ▸ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at hZmem
    exact ⟨hVmem, hZmem⟩
  · rintro ⟨hwK, hwAs⟩
    rw [← hV₂] at hwK
    rcases hwK with ⟨y, rfl⟩
    have hy : y ∈ LinearMap.ker (As * V₂).mulVecLin := by
      simpa [Matrix.mulVec_mulVec] using hwAs
    rw [← hZ] at hy
    rcases hy with ⟨u, rfl⟩
    exact ⟨u, (Matrix.mulVec_mulVec u V₂ Z).symm⟩

/-- Intermediate accumulated basis matrix at stage `s : Fin (S + 1)` of the recursive nullspace
algorithm initialized at `V₀` with nullspace update factors `Z`. -/
def recursiveNullspaceStage {S : ℕ} {n : Type*} {r : Fin (S + 1) → Type*} [∀ s, Fintype (r s)]
    (V₀ : Matrix n (r 0) ℝ) (Z : (k : Fin S) → Matrix (r k.castSucc) (r k.succ) ℝ) :
    (s : Fin (S + 1)) → Matrix n (r s) ℝ :=
  Fin.induction V₀ (fun k Vk ↦ Vk * Z k)

theorem recursiveNullspaceStage_def {S : ℕ} {n : Type*} {r : Fin (S + 1) → Type*}
    [∀ s, Fintype (r s)] (V₀ : Matrix n (r 0) ℝ)
    (Z : (k : Fin S) → Matrix (r k.castSucc) (r k.succ) ℝ) :
    recursiveNullspaceStage V₀ Z = Fin.induction V₀ (fun k Vk ↦ Vk * Z k) := by rfl

@[simp, grind =]
theorem recursiveNullspaceStage_zero {S : ℕ} {n : Type*} {r : Fin (S + 1) → Type*}
    [∀ s, Fintype (r s)] (V₀ : Matrix n (r 0) ℝ)
    (Z : (k : Fin S) → Matrix (r k.castSucc) (r k.succ) ℝ) :
    recursiveNullspaceStage V₀ Z 0 = V₀ := by rfl

@[simp, grind =]
theorem recursiveNullspaceStage_succ {S : ℕ} {n : Type*} {r : Fin (S + 1) → Type*}
    [∀ s, Fintype (r s)] (V₀ : Matrix n (r 0) ℝ)
    (Z : (k : Fin S) → Matrix (r k.castSucc) (r k.succ) ℝ) (k : Fin S) :
    recursiveNullspaceStage V₀ Z k.succ =
      recursiveNullspaceStage V₀ Z k.castSucc * Z k := by
  simp [recursiveNullspaceStage]

/-- Final output matrix `V₂` of the `(S + 1)`-block recursive nullspace computation at terminal
stage `Fin.last S`. -/
def recursiveNullspaceBasis {S : ℕ} {n : Type*} {r : Fin (S + 1) → Type*} [∀ s, Fintype (r s)]
    (V₀ : Matrix n (r 0) ℝ) (Z : (k : Fin S) → Matrix (r k.castSucc) (r k.succ) ℝ) :
    Matrix n (r (Fin.last S)) ℝ :=
  recursiveNullspaceStage V₀ Z (Fin.last S)

theorem recursiveNullspaceBasis_def {S : ℕ} {n : Type*} {r : Fin (S + 1) → Type*}
    [∀ s, Fintype (r s)] (V₀ : Matrix n (r 0) ℝ)
    (Z : (k : Fin S) → Matrix (r k.castSucc) (r k.succ) ℝ) :
    recursiveNullspaceBasis V₀ Z = recursiveNullspaceStage V₀ Z (Fin.last S) := by rfl

/-- Single-step injectivity and orthonormality preservation for the recursive nullspace update
`V₂ * Z`. -/
theorem recursiveNullspaceStep_injective_and_orthonormal {n r q : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype q] [DecidableEq q] (V₂ : Matrix n r ℝ) (Z : Matrix r q ℝ) :
    (Function.Injective V₂.mulVec → Function.Injective Z.mulVec →
      Function.Injective (V₂ * Z).mulVec) ∧
    (V₂.IsOrthonormalCols → Z.IsOrthonormalCols → (V₂ * Z).IsOrthonormalCols) := by
  refine ⟨?_, fun hV hZ ↦ hV.mul hZ⟩
  intro hV hZ x y hxy
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
  exact hZ (hV hxy)

/-- Correctness of the `(S + 1)`-block recursive nullspace computation: when `V₀` spans
`ker (A 0)` and each `Z k` spans `ker (A k.succ * V_k)`, the output
`recursiveNullspaceBasis V₀ Z` spans `ker (blockRowStack A)`. -/
theorem range_recursiveNullspaceBasis {S : ℕ} {m : Fin (S + 1) → Type*} {n : Type*} [Fintype n]
    {r : Fin (S + 1) → Type*} [∀ s, Fintype (r s)]
    (A : (s : Fin (S + 1)) → Matrix (m s) n ℝ) (V₀ : Matrix n (r 0) ℝ)
    (Z : (k : Fin S) → Matrix (r k.castSucc) (r k.succ) ℝ)
    (hV₀ : LinearMap.range V₀.mulVecLin = LinearMap.ker (A 0).mulVecLin)
    (hZ : ∀ k : Fin S, LinearMap.range (Z k).mulVecLin =
      LinearMap.ker (A k.succ * recursiveNullspaceStage V₀ Z k.castSucc).mulVecLin) :
    LinearMap.range (recursiveNullspaceBasis V₀ Z).mulVecLin =
      LinearMap.ker (blockRowStack A).mulVecLin := by
  have hstage : ∀ s : Fin (S + 1),
      LinearMap.range (recursiveNullspaceStage V₀ Z s).mulVecLin =
        ⨅ (t : Fin (S + 1)) (_ : t ≤ s), LinearMap.ker (A t).mulVecLin := by
    intro s
    refine Fin.induction ?_ ?_ s
    · rw [recursiveNullspaceStage_zero, hV₀]
      ext w
      simp only [Submodule.mem_iInf]
      exact ⟨fun hw t ht ↦ by rw [Fin.le_zero_iff.mp ht]; exact hw, fun hw ↦ hw 0 le_rfl⟩
    · intro k ih
      rw [recursiveNullspaceStage_succ, range_mul_eq_inf_ker ih (hZ k)]
      ext w
      simp only [Submodule.mem_inf, Submodule.mem_iInf]
      constructor
      · rintro ⟨hk, hsucc⟩ t ht
        by_cases htk : t = k.succ
        · subst htk; exact hsucc
        · refine hk t (Fin.le_iff_val_le_val.mpr ?_)
          have h1 : (t : ℕ) ≤ (k : ℕ) + 1 := Fin.le_iff_val_le_val.mp ht
          have h2 : (t : ℕ) ≠ (k : ℕ) + 1 := Fin.val_ne_of_ne htk
          simp only [Fin.val_castSucc]; omega
      · intro hall
        refine ⟨fun t ht ↦ hall t (Fin.le_iff_val_le_val.mpr ?_), hall k.succ le_rfl⟩
        have h1 : (t : ℕ) ≤ (k : ℕ) := Fin.le_iff_val_le_val.mp ht
        simp only [Fin.val_succ]; omega
  rw [recursiveNullspaceBasis_def, hstage (Fin.last S), ker_mulVecLin_blockRowStack]
  ext w
  simp [Fin.le_last]

/-- If `V₀` and every step factor `Z k` have injective `mulVec` (linearly independent columns),
so does `recursiveNullspaceBasis V₀ Z`. -/
theorem injective_recursiveNullspaceBasis {S : ℕ} {n : Type*}
    {r : Fin (S + 1) → Type*} [∀ s, Fintype (r s)]
    (V₀ : Matrix n (r 0) ℝ) (Z : (k : Fin S) → Matrix (r k.castSucc) (r k.succ) ℝ)
    (hV₀ : Function.Injective V₀.mulVec)
    (hZ : ∀ k : Fin S, Function.Injective (Z k).mulVec) :
    Function.Injective (recursiveNullspaceBasis V₀ Z).mulVec := by
  rw [recursiveNullspaceBasis_def]
  refine Fin.induction hV₀ ?_ (Fin.last S)
  intro k ih x y hxy
  rw [recursiveNullspaceStage_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
  exact hZ k (ih hxy)

/-- If `V₀` and every step factor `Z k` have orthonormal columns, so does
`recursiveNullspaceBasis V₀ Z`. -/
theorem isOrthonormalCols_recursiveNullspaceBasis {S : ℕ} {n : Type*} [Fintype n]
    {r : Fin (S + 1) → Type*} [∀ s, Fintype (r s)] [∀ s, DecidableEq (r s)]
    (V₀ : Matrix n (r 0) ℝ) (Z : (k : Fin S) → Matrix (r k.castSucc) (r k.succ) ℝ)
    (hV₀ : V₀.IsOrthonormalCols) (hZ : ∀ k : Fin S, (Z k).IsOrthonormalCols) :
    (recursiveNullspaceBasis V₀ Z).IsOrthonormalCols := by
  rw [recursiveNullspaceBasis_def]
  refine Fin.induction hV₀ ?_ (Fin.last S)
  intro k ih
  rw [recursiveNullspaceStage_succ]
  exact ih.mul (hZ k)

end Papers.arxiv_2406_17597
