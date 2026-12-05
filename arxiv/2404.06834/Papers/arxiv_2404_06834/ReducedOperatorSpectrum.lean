module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanhang Lei, Zhen Lei, Lei Shi, Chenyu
   Zeng, "An Efficient Deep Learning Approach for Approximating Parameter-to-Solution Maps of
   PDEs", arXiv:2404.06834, https://arxiv.org/abs/2404.06834. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06834.HelmholtzExample

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Reduced Operator Gram Spectrum, Resolvent Perturbation, and Concrete 2D Helmholtz Inhabitation

This module formalizes the spectral theory of reduced POD system matrices $B_\mu = A(\mu) V$,
fixed Gram-scaling constants and resolvent perturbation estimates for approximating
$(B_\mu^T B_\mu)^{-1}$, the transpose-permutation ReLU network construction for $\mu \mapsto
B_\mu^T$, and a concrete non-degenerate 4-node 2D Helmholtz inverse-multiquadric (IMQ) RBF-FD
discretization inhabiting all standing spectral and neural-network realizability hypotheses on
`helmholtzDomain` and `helmholtzParamDomain` under standard Lean axioms:

1. **Gram Spectrum & Resolvent Perturbation**: Rayleigh-quotient equivalence
   `spectrum_subset_Icc_iff_quadratic_bounds`, transpose norm invariance `opNorm_transpose`,
   invertibility/injectivity/Moore--Penrose/least-squares/rank/operator-norm consequences of
   `spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2)`, orthonormal-subspace spectral transfer
   `gram_spectrum_subset_of_orthonormalBasis`, Gram scaling constants `invGramScale` and
   `invGramDelta`, contraction `opNorm_one_sub_invGramScale_smul_le`, and resolvent perturbation
   bounds `opNorm_perturbation_le_one_sub`, `opNorm_invGramScale_smul_inv_one_sub_le`, and
   `opNorm_inv_gram_sub_invGramScale_smul_inv_one_sub_le`.
2. **Transpose Network Construction**: `transposeApproxNet` preserving input dimension, depth, and
   exact $\ell_0$ nonzero parameter count `nnzCount` with isometric error identity
   `opNorm_transpose_sub_transposeApproxNet`.
3. **Concrete 2D Helmholtz Inhabitation**: 4-node ($N_I = N_B = n_{\mathrm{loc}} = n_{\mathrm{POD}}
   = 2$, $\varepsilon_{\mathrm{shape}} = 3$) IMQ RBF-FD discretization on `helmholtzDomain` with
   5-12-13 and 3-4-5 Pythagorean stencils, nonzero `helmholtzConcreteRhs`, uniform Gram bounds
   `spectrum_helmholtzConcreteB_subset` across all $\mu \in \mathcal{D}$ and $V \in \mathcal{W}_2$,
   and exact depth-1 ReLU networks `helmholtzConcretePhiB` and `helmholtzConcretePhiFg`
   (`helmholtzConcrete_joint_inhabitation`).

## Main declarations

* `Papers.arxiv_2404_06834.spectrum_subset_Icc_iff_quadratic_bounds`,
  `Papers.arxiv_2404_06834.opNorm_transpose`,
  `Papers.arxiv_2404_06834.isUnit_transpose_mul_self_of_spectrum_subset`,
  `Papers.arxiv_2404_06834.mulVec_injective_of_spectrum_subset`,
  `Papers.arxiv_2404_06834.le_of_spectrum_subset`,
  `Papers.arxiv_2404_06834.opNorm_le_of_gram_spectrum_subset`,
  `Papers.arxiv_2404_06834.opNorm_transpose_le_of_gram_spectrum_subset`,
  `Papers.arxiv_2404_06834.opNorm_inv_gram_le_of_spectrum_subset`,
  `Papers.arxiv_2404_06834.gram_spectrum_subset_of_orthonormalBasis`
* `Papers.arxiv_2404_06834.invGramScale`, `Papers.arxiv_2404_06834.invGramDelta`,
  `Papers.arxiv_2404_06834.invGramDelta_mem_Ioo`,
  `Papers.arxiv_2404_06834.opNorm_one_sub_invGramScale_smul_le`,
  `Papers.arxiv_2404_06834.opNorm_perturbation_le_one_sub`,
  `Papers.arxiv_2404_06834.opNorm_invGramScale_smul_inv_one_sub_le`,
  `Papers.arxiv_2404_06834.opNorm_inv_gram_sub_invGramScale_smul_inv_one_sub_le`
* `Papers.arxiv_2404_06834.transposeApproxNet`,
  `Papers.arxiv_2404_06834.nnzCount_transposeApproxNet`,
  `Papers.arxiv_2404_06834.opNorm_transpose_sub_transposeApproxNet`
* `Papers.arxiv_2404_06834.helmholtzConcreteNodes`,
  `Papers.arxiv_2404_06834.helmholtzConcreteRhs`,
  `Papers.arxiv_2404_06834.helmholtzConcreteSystemMatrix`,
  `Papers.arxiv_2404_06834.helmholtzConcreteB`,
  `Papers.arxiv_2404_06834.helmholtzBeta`, `Papers.arxiv_2404_06834.helmholtzAlpha`,
  `Papers.arxiv_2404_06834.helmholtzGamma`,
  `Papers.arxiv_2404_06834.spectrum_helmholtzConcreteB_subset`,
  `Papers.arxiv_2404_06834.helmholtzConcretePhiB`,
  `Papers.arxiv_2404_06834.helmholtzConcretePhiFg`,
  `Papers.arxiv_2404_06834.helmholtzConcrete_joint_inhabitation`

## Source correspondence

* Section 4.2 (Assumptions 1--3, Gram scaling $\lambda, \delta$, transpose network $\Phi^{B^T}$,
  and Proposition 3 Term IV--V resolvent perturbation estimates):
  `spectrum_subset_Icc_iff_quadratic_bounds`, `isUnit_transpose_mul_self_of_spectrum_subset`,
  `opNorm_le_of_gram_spectrum_subset`, `opNorm_inv_gram_le_of_spectrum_subset`, `invGramScale`,
  `invGramDelta`, `opNorm_one_sub_invGramScale_smul_le`,
  `opNorm_inv_gram_sub_invGramScale_smul_inv_one_sub_le`, `transposeApproxNet`.
* Section 5 (Eq. (5.1) and Section 5.1 IMQ RBF-FD discretization with $\varepsilon = 3$ on
  `helmholtzDomain` and `helmholtzParamDomain`): `helmholtzConcreteNodes`, `helmholtzConcreteRhs`,
  `helmholtzConcreteSystemMatrix`, `helmholtzConcreteB`, `spectrum_helmholtzConcreteB_subset`,
  `helmholtzConcretePhiB`, `helmholtzConcretePhiFg`, `helmholtzConcrete_joint_inhabitation`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Function
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

namespace Papers.arxiv_2404_06834

/-! ### 1. Rayleigh Quotient Characterization, Gram Spectrum, and Resolvent Bounds -/

private lemma toEuclideanLin_eigenvectorBasis {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (i : Fin n) :
    M.toEuclideanLin (hM.eigenvectorBasis i) = hM.eigenvalues i • hM.eigenvectorBasis i :=
  PiLp.ext fun k ↦ congrFun (hM.mulVec_eigenvectorBasis i) k

private lemma repr_eigenvectorBasis_toEuclideanLin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hM.eigenvectorBasis.repr (M.toEuclideanLin x) i =
      hM.eigenvalues i * hM.eigenvectorBasis.repr x i := by
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  rw [OrthonormalBasis.repr_apply_apply, ← hsymm (hM.eigenvectorBasis i) x,
    toEuclideanLin_eigenvectorBasis hM i, real_inner_smul_left,
    OrthonormalBasis.repr_apply_apply]

private lemma inner_toEuclideanLin_eq_sum_eigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (M.toEuclideanLin x) =
      ∑ i : Fin n, hM.eigenvalues i * (hM.eigenvectorBasis.repr x i) ^ 2 := by
  rw [← hM.eigenvectorBasis.repr.inner_map_map x (M.toEuclideanLin x), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [repr_eigenvectorBasis_toEuclideanLin hM x i, RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_eq_sum_repr_eigenvectorBasis {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, (hM.eigenvectorBasis.repr x i) ^ 2 := by
  rw [← hM.eigenvectorBasis.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]

/-- Rayleigh-quotient spectral theorem characterization for real Hermitian (symmetric) matrices:
the real spectrum of $M$ lies in $[a, b]$ if and only if $a \|x\|_2^2 \le \langle x, M x \rangle
\le b \|x\|_2^2$ holds for every $x \in \mathbb{R}^n$. -/
theorem spectrum_subset_Icc_iff_quadratic_bounds {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (a b : ℝ) :
    spectrum ℝ M ⊆ Set.Icc a b ↔
      ∀ x : EuclideanSpace ℝ (Fin n),
        a * ‖x‖ ^ 2 ≤ inner ℝ x (M.toEuclideanLin x) ∧
          inner ℝ x (M.toEuclideanLin x) ≤ b * ‖x‖ ^ 2 := by
  rw [hM.spectrum_real_eq_range_eigenvalues]
  constructor
  · intro hSpec x
    rw [inner_toEuclideanLin_eq_sum_eigenvalues hM x, norm_sq_eq_sum_repr_eigenvectorBasis hM x,
      Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
    · exact mul_le_mul_of_nonneg_right (hSpec ⟨i, rfl⟩).1 (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right (hSpec ⟨i, rfl⟩).2 (sq_nonneg _)
  · rintro hQuad _ ⟨i, rfl⟩
    have hi := hQuad (hM.eigenvectorBasis i)
    have hnorm : ‖hM.eigenvectorBasis i‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
    have hinner : inner ℝ (hM.eigenvectorBasis i)
        (M.toEuclideanLin (hM.eigenvectorBasis i)) = hM.eigenvalues i := by
      rw [toEuclideanLin_eigenvectorBasis hM i, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
    rw [hnorm, one_pow, mul_one, mul_one, hinner] at hi
    exact hi

/-- Rayleigh-quotient spectral characterization phrased directly in terms of `Matrix.IsSymm`. -/
theorem isSymm_spectrum_subset_Icc_iff_quadratic_bounds {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (a b : ℝ) :
    spectrum ℝ M ⊆ Set.Icc a b ↔
      ∀ x : EuclideanSpace ℝ (Fin n),
        a * ‖x‖ ^ 2 ≤ inner ℝ x (M.toEuclideanLin x) ∧
          inner ℝ x (M.toEuclideanLin x) ≤ b * ‖x‖ ^ 2 :=
  spectrum_subset_Icc_iff_quadratic_bounds
    (by rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]) a b

/-- For a real Hermitian matrix $M$, containment $\sigma(M) \subseteq [-c, c]$ with $c \ge 0$
implies $\|M\|_2 \le c$. -/
theorem opNorm_le_of_isHermitian_of_spectrum_subset {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (hSpec : spectrum ℝ M ⊆ Set.Icc (-c) c) :
    ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).mp ?_
  have hMx : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap M) x)‖ ^ 2 =
      ∑ i : Fin n, (hM.eigenvalues i) ^ 2 * (hM.eigenvectorBasis.repr x i) ^ 2 := by
    change ‖M.toEuclideanLin x‖ ^ 2 = _
    rw [← hM.eigenvectorBasis.repr.norm_map (M.toEuclideanLin x), EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [repr_eigenvectorBasis_toEuclideanLin hM x i, mul_pow]
  rw [hMx, mul_pow, norm_sq_eq_sum_repr_eigenvectorBasis hM x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : hM.eigenvalues i ∈ Set.Icc (-c) c := by
    apply hSpec; rw [hM.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
  have hsq : (hM.eigenvalues i) ^ 2 ≤ c ^ 2 :=
    sq_le_sq.mpr ((abs_le.mpr ⟨hi.1, hi.2⟩).trans_eq (abs_of_nonneg hc).symm)
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Transpose invariance $\|M^T\|_2 = \|M\|_2$ of the $\ell^2$-operator norm for arbitrary real
rectangular matrices. -/
@[simp, grind =]
theorem opNorm_transpose {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-- Gram operator-norm identity $\|M^T M\|_2 = \|M\|_2 \|M\|_2$ for real rectangular matrices. -/
@[simp, grind =]
theorem opNorm_transpose_mul_self {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    ‖Mᵀ * M‖ = ‖M‖ * ‖M‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose_mul_self]

/-- Every real Gram matrix $B^T B$ is Hermitian. -/
theorem isHermitian_transpose_mul_self {N nPOD : ℕ} (B : Matrix (Fin N) (Fin nPOD) ℝ) :
    (Bᵀ * B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Euclidean quadratic-form identity $\langle x, (B^T B) x \rangle = \|B x\|_2^2$. -/
theorem inner_gram_toEuclideanLin {N nPOD : ℕ} (B : Matrix (Fin N) (Fin nPOD) ℝ)
    (x : EuclideanSpace ℝ (Fin nPOD)) :
    inner ℝ x ((Bᵀ * B).toEuclideanLin x) = ‖WithLp.toLp 2 (B *ᵥ x.ofLp)‖ ^ 2 := by
  have hquad := B.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ) x
  have hBx : B.toEuclideanLin x = WithLp.toLp 2 (B *ᵥ x.ofLp) := rfl
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← hBx, real_inner_self_eq_norm_sq] using
    hquad.symm

/-- Two-sided Euclidean vector-norm bounds implied by $\sigma(B^T B) \subseteq [\beta^2, \alpha^2]$
when $\beta \ge 0$ and $\alpha \ge 0$. -/
theorem norm_mulVec_bounds_of_gram_spectrum_subset {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {α β : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2))
    (x : EuclideanSpace ℝ (Fin nPOD)) :
    β * ‖x‖ ≤ ‖WithLp.toLp 2 (B *ᵥ x.ofLp)‖ ∧
      ‖WithLp.toLp 2 (B *ᵥ x.ofLp)‖ ≤ α * ‖x‖ := by
  have hq := (spectrum_subset_Icc_iff_quadratic_bounds
    (isHermitian_transpose_mul_self B) (β ^ 2) (α ^ 2)).mp hSpec x
  rw [inner_gram_toEuclideanLin, ← mul_pow, ← mul_pow] at hq
  exact ⟨(sq_le_sq₀ (mul_nonneg hβ (norm_nonneg x)) (norm_nonneg _)).mp hq.1,
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hα (norm_nonneg x))).mp hq.2⟩

/-- If $\sigma(B^T B) \subseteq [\beta^2, \alpha^2]$ with $\beta > 0$, then $B^T B$ is
invertible. -/
theorem isUnit_transpose_mul_self_of_spectrum_subset {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {α β : ℝ} (hβ : 0 < β)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2)) :
    IsUnit (Bᵀ * B) := by
  have hH := isHermitian_transpose_mul_self B
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hH.det_eq_prod_eigenvalues]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  have hi : hH.eigenvalues i ∈ Set.Icc (β ^ 2) (α ^ 2) := by
    apply hSpec; rw [hH.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
  exact_mod_cast (by linarith [sq_pos_of_pos hβ, hi.1] : hH.eigenvalues i ≠ 0)
/-- If $\sigma(B^T B) \subseteq [\beta^2, \alpha^2]$ with $\beta > 0$, then $B$ has full column
rank (`Function.Injective B.mulVec`). -/
theorem mulVec_injective_of_spectrum_subset {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {α β : ℝ} (hβ : 0 < β)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2)) :
    Function.Injective B.mulVec := by
  rw [← Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective B,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isUnit_transpose_mul_self_of_spectrum_subset hβ hSpec
/-- Under $\sigma(B^T B) \subseteq [\beta^2, \alpha^2]$ with $\beta > 0$,
`moorePenroseFullColRank B` coincides with the Moore--Penrose pseudoinverse `B.pinv`. -/
theorem moorePenroseFullColRank_eq_pinv_of_spectrum_subset {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {α β : ℝ} (hβ : 0 < β)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2)) :
    moorePenroseFullColRank B = B.pinv :=
  moorePenroseFullColRank_eq_pinv (mulVec_injective_of_spectrum_subset hβ hSpec)
/-- Under $\sigma(B^T B) \subseteq [\beta^2, \alpha^2]$ with $\beta > 0$, `parametricCoeff B rhs`
is a Euclidean least-squares minimizer for `(B, rhs)`. -/
theorem isLeastSquaresSol_parametricCoeff_of_spectrum_subset {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {α β : ℝ} (hβ : 0 < β)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2))
    (rhs : EuclideanSpace ℝ (Fin N)) :
    B.IsLeastSquaresSol rhs (parametricCoeff B rhs) :=
  isLeastSquaresSol_parametricCoeff (mulVec_injective_of_spectrum_subset hβ hSpec) rhs
/-- Under $\sigma(B^T B) \subseteq [\beta^2, \alpha^2]$ with $\beta > 0$, `parametricCoeff B rhs`
is the unique Euclidean least-squares solution for `(B, rhs)`. -/
theorem existsUnique_isLeastSquaresSol_of_spectrum_subset {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {α β : ℝ} (hβ : 0 < β)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2))
    (rhs : EuclideanSpace ℝ (Fin N)) :
    ∃! c : EuclideanSpace ℝ (Fin nPOD), B.IsLeastSquaresSol rhs c :=
  existsUnique_isLeastSquaresSol_parametricCoeff (mulVec_injective_of_spectrum_subset hβ hSpec) rhs
/-- Under $\sigma(B^T B) \subseteq [\beta^2, \alpha^2]$ with $\beta > 0$, column rank bounds force
$n_{\mathrm{POD}} \le N$. -/
theorem le_of_spectrum_subset {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {α β : ℝ} (hβ : 0 < β)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2)) :
    nPOD ≤ N := by
  have hdet : IsUnit (Bᵀ * B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_spectrum_subset hβ hSpec)
  have hmul : (Bᵀ * B) * (Bᵀ * B)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hcard : Fintype.card (Fin nPOD) = (1 : Matrix (Fin nPOD) (Fin nPOD) ℝ).rank := by simp
  calc nPOD = Fintype.card (Fin nPOD) := (Fintype.card_fin nPOD).symm
    _ = ((Bᵀ * B) * (Bᵀ * B)⁻¹).rank := by rw [hmul, hcard]
    _ ≤ (Bᵀ * B).rank := Matrix.rank_mul_le_left _ _
    _ ≤ B.rank := Matrix.rank_mul_le_right Bᵀ B
    _ ≤ Fintype.card (Fin N) := B.rank_le_card_height
    _ = N := Fintype.card_fin N
/-- Spectral-norm upper bound $\|B\|_2 \le \alpha$ when $\sigma(B^T B) \subseteq [\beta^2,
\alpha^2]$ and $\alpha \ge 0$. -/
theorem opNorm_le_of_gram_spectrum_subset {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {α β : ℝ} (hα : 0 ≤ α)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2)) :
    ‖B‖ ≤ α := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hα fun x ↦ ?_
  have hq := ((spectrum_subset_Icc_iff_quadratic_bounds
    (isHermitian_transpose_mul_self B) (β ^ 2) (α ^ 2)).mp hSpec x).2
  rw [inner_gram_toEuclideanLin, ← mul_pow] at hq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hα (norm_nonneg x))).mp hq
/-- Transpose spectral-norm upper bound $\|B^T\|_2 \le \alpha$ when $\sigma(B^T B) \subseteq
[\beta^2, \alpha^2]$ and $\alpha \ge 0$. -/
theorem opNorm_transpose_le_of_gram_spectrum_subset {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {α β : ℝ} (hα : 0 ≤ α)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2)) :
    ‖Bᵀ‖ ≤ α := by
  rw [opNorm_transpose]; exact opNorm_le_of_gram_spectrum_subset hα hSpec
/-- Inverse Gram spectral-norm bound $\|(B^T B)^{-1}\|_2 \le \beta^{-2}$ when
$\sigma(B^T B) \subseteq [\beta^2, \alpha^2]$ and $\beta > 0$. -/
theorem opNorm_inv_gram_le_of_spectrum_subset {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {α β : ℝ} (hβ : 0 < β)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2)) :
    ‖(Bᵀ * B)⁻¹‖ ≤ (β ^ 2)⁻¹ := by
  let G := Bᵀ * B
  have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
  have hdet : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (isUnit_transpose_mul_self_of_spectrum_subset hβ hSpec)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hβ2.le) fun x ↦ ?_
  let y : EuclideanSpace ℝ (Fin nPOD) := G⁻¹.toEuclideanLin x
  have hGy : G.toEuclideanLin y = x := PiLp.ext fun i ↦ by
    change (G *ᵥ (G⁻¹ *ᵥ x.ofLp)) i = x.ofLp i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdet, Matrix.one_mulVec]
  have hq := ((spectrum_subset_Icc_iff_quadratic_bounds
    (isHermitian_transpose_mul_self B) (β ^ 2) (α ^ 2)).mp hSpec y).1
  have hle : β ^ 2 * ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := hq.trans (hGy ▸ real_inner_le_norm y x)
  change ‖y‖ ≤ (β ^ 2)⁻¹ * ‖x‖
  rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
  · rw [← hy0]; positivity
  · exact (le_inv_mul_iff₀ hβ2).mpr (by nlinarith)
/-- Spectral-norm bound $\|B^\dagger\|_2 \le \beta^{-2} \alpha$ for `moorePenroseFullColRank B`
under $\sigma(B^T B) \subseteq [\beta^2, \alpha^2]$. -/
theorem opNorm_moorePenroseFullColRank_le_of_spectrum_subset {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {α β : ℝ} (hβ : 0 < β) (hα : 0 ≤ α)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2)) :
    ‖moorePenroseFullColRank B‖ ≤ (β ^ 2)⁻¹ * α := by
  rw [moorePenroseFullColRank_def]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
    (opNorm_inv_gram_le_of_spectrum_subset hβ hSpec)
    (opNorm_transpose_le_of_gram_spectrum_subset hα hSpec)
    (norm_nonneg _) (inv_nonneg.mpr (sq_nonneg β)))
/-- Euclidean norm bound $\|\mathbf{c}_\mu\|_2 \le \beta^{-2} \alpha \|\mathrm{rhs}\|_2$ for
`parametricCoeff B rhs` under $\sigma(B^T B) \subseteq [\beta^2, \alpha^2]$. -/
theorem norm_parametricCoeff_le_of_spectrum_subset {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {α β : ℝ} (hβ : 0 < β) (hα : 0 ≤ α)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2))
    (rhs : EuclideanSpace ℝ (Fin N)) :
    ‖parametricCoeff B rhs‖ ≤ (β ^ 2)⁻¹ * α * ‖rhs‖ :=
  ((moorePenroseFullColRank B).l2_opNorm_mulVec rhs).trans (mul_le_mul_of_nonneg_right
    (opNorm_moorePenroseFullColRank_le_of_spectrum_subset hβ hα hSpec) (norm_nonneg rhs))

/-! #### Fixed Gram Scaling Constants and Contraction Estimate -/

/-- Fixed positive scaling factor $\lambda = (\alpha^2 + \beta^2)^{-1}$ mapping $B^T B$ into a
strict Neumann contraction around $I_{n_{\mathrm{POD}}}$. -/
noncomputable def invGramScale (α β : ℝ) : ℝ := (α ^ 2 + β ^ 2)⁻¹
/-- Definitional formula for `invGramScale`. -/
theorem invGramScale_def (α β : ℝ) : invGramScale α β = (α ^ 2 + β ^ 2)⁻¹ := rfl

/-- Fixed Neumann contraction margin $\delta = \lambda \beta^2 = \beta^2 / (\alpha^2 + \beta^2)$. -/
noncomputable def invGramDelta (α β : ℝ) : ℝ := invGramScale α β * β ^ 2
/-- Definitional formula for `invGramDelta`. -/
theorem invGramDelta_def (α β : ℝ) : invGramDelta α β = invGramScale α β * β ^ 2 := rfl

/-- Strict positivity of `invGramScale α β` whenever $\beta > 0$. -/
theorem invGramScale_pos {α β : ℝ} (hβ : 0 < β) : 0 < invGramScale α β :=
  inv_pos.mpr (by positivity)
/-- Strict positivity of `invGramDelta α β` whenever $\beta > 0$. -/
theorem invGramDelta_pos {α β : ℝ} (hβ : 0 < β) : 0 < invGramDelta α β :=
  mul_pos (invGramScale_pos hβ) (sq_pos_of_pos hβ)

/-- Strict upper bound `invGramDelta α β < 1 / 2` whenever $0 < \beta < \alpha$. -/
theorem invGramDelta_lt_half {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    invGramDelta α β < 1 / 2 := by
  have hsum : 0 < α ^ 2 + β ^ 2 := by positivity
  have hsq : β ^ 2 < α ^ 2 := by
    refine sq_lt_sq.mpr ?_
    rw [abs_of_pos hβ, abs_of_pos (hβ.trans hβα)]; exact hβα
  rw [invGramDelta_def, invGramScale_def, inv_mul_lt_iff₀ hsum]; linarith

/-- Membership `invGramDelta α β ∈ (0, 1 / 2)` whenever $0 < \beta < \alpha$. -/
theorem invGramDelta_mem_Ioo {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    invGramDelta α β ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨invGramDelta_pos hβ, invGramDelta_lt_half hβ hβα⟩

/-- Rescaled Gram contraction bound $\|I_{n_{\mathrm{POD}}} - \lambda B^T B\|_2 \le 1 - \delta$
whenever $\beta > 0$ and $\sigma(B^T B) \subseteq [\beta^2, \alpha^2]$. -/
theorem opNorm_one_sub_invGramScale_smul_le {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {α β : ℝ} (hβ : 0 < β)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2)) :
    ‖(1 : Matrix (Fin nPOD) (Fin nPOD) ℝ) - invGramScale α β • (Bᵀ * B)‖ ≤
      1 - invGramDelta α β := by
  let S : Matrix (Fin nPOD) (Fin nPOD) ℝ := 1 - invGramScale α β • (Bᵀ * B)
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, star_trivial, isHermitian_transpose_mul_self B]
  have h1_sub_eq : 1 - invGramDelta α β = α ^ 2 * invGramScale α β := by
    rw [invGramDelta_def, invGramScale_def]; field_simp; ring
  have hlam_pos : 0 ≤ invGramScale α β := (invGramScale_pos hβ).le
  have hc_nonneg : 0 ≤ 1 - invGramDelta α β := by
    rw [h1_sub_eq]; exact mul_nonneg (sq_nonneg α) hlam_pos
  refine opNorm_le_of_isHermitian_of_spectrum_subset hS_herm hc_nonneg ?_
  rw [spectrum_subset_Icc_iff_quadratic_bounds hS_herm]
  intro x
  have hG := (spectrum_subset_Icc_iff_quadratic_bounds
    (isHermitian_transpose_mul_self B) (β ^ 2) (α ^ 2)).mp hSpec x
  have hSx : inner ℝ x (S.toEuclideanLin x) =
      ‖x‖ ^ 2 - invGramScale α β * inner ℝ x ((Bᵀ * B).toEuclideanLin x) := by
    change inner ℝ x (((1 : Matrix (Fin nPOD) (Fin nPOD) ℝ) -
      invGramScale α β • (Bᵀ * B)).toEuclideanLin x) = _
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
      real_inner_smul_right]
    have h1x : (1 : Matrix (Fin nPOD) (Fin nPOD) ℝ).toEuclideanLin x = x := by
      simp [Matrix.toEuclideanLin]
    rw [h1x, real_inner_self_eq_norm_sq]
  rw [hSx]
  refine ⟨?_, ?_⟩
  · have hub : invGramScale α β * inner ℝ x ((Bᵀ * B).toEuclideanLin x) ≤
        (invGramScale α β * α ^ 2) * ‖x‖ ^ 2 := by
      calc invGramScale α β * inner ℝ x ((Bᵀ * B).toEuclideanLin x)
          ≤ invGramScale α β * (α ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hG.2 hlam_pos
        _ = (invGramScale α β * α ^ 2) * ‖x‖ ^ 2 := by ring
    have hlow_coeff : -(1 - invGramDelta α β) ≤ 1 - invGramScale α β * α ^ 2 := by
      have h1a : 1 - invGramScale α β * α ^ 2 = β ^ 2 * invGramScale α β := by
        rw [invGramScale_def]; field_simp; ring
      rw [h1_sub_eq, h1a]
      nlinarith [sq_nonneg α, sq_nonneg β, hlam_pos]
    have hlow_x := mul_le_mul_of_nonneg_right hlow_coeff (sq_nonneg ‖x‖)
    linarith
  · have hlb : invGramDelta α β * ‖x‖ ^ 2 ≤
        invGramScale α β * inner ℝ x ((Bᵀ * B).toEuclideanLin x) := by
      rw [invGramDelta_def, mul_assoc]; exact mul_le_mul_of_nonneg_left hG.1 hlam_pos
    linarith

/-! #### Neumann Contraction Invertibility and Resolvent Perturbation Estimates -/

private lemma norm_one_sub_mulVec_ge {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    (1 - ‖R‖) * ‖x‖ ≤ ‖(1 - R).toEuclideanLin x‖ := by
  have hsub : (1 - R).toEuclideanLin x = x - R.toEuclideanLin x := by
    rw [map_sub, LinearMap.sub_apply]; simp [Matrix.toEuclideanLin]
  have htri : ‖x‖ ≤ ‖x - R.toEuclideanLin x‖ + ‖R.toEuclideanLin x‖ := by
    simpa using norm_add_le (x - R.toEuclideanLin x) (R.toEuclideanLin x)
  have hRx : ‖R.toEuclideanLin x‖ ≤ ‖R‖ * ‖x‖ := R.l2_opNorm_mulVec x
  rw [hsub]
  linarith

/-- Any square real matrix $R$ with spectral norm $\|R\|_2 < 1$ has invertible $I - R$. -/
theorem isUnit_one_sub_of_opNorm_lt_one {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : ‖R‖ < 1) :
    IsUnit (1 - R) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (u - v)
  have hx0 : (1 - R).toEuclideanLin x = 0 := PiLp.ext fun i ↦ by
    change ((1 - R) *ᵥ (u - v)) i = 0
    rw [Matrix.mulVec_sub, huv, sub_self, Pi.zero_apply]
  have hge := norm_one_sub_mulVec_ge (R := R) x
  rw [hx0, norm_zero] at hge
  have hx_norm : ‖x‖ = 0 := le_antisymm (by nlinarith [norm_nonneg x]) (norm_nonneg x)
  exact sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp hx_norm))

/-- Neumann resolvent norm bound $\|(I - R)^{-1}\|_2 \le c^{-1}$ whenever $\|R\|_2 \le 1 - c$
with $c > 0$. -/
theorem opNorm_inv_one_sub_le {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 < c)
    (hR : ‖R‖ ≤ 1 - c) :
    ‖(1 - R)⁻¹‖ ≤ c⁻¹ := by
  have hdet : IsUnit (1 - R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_opNorm_lt_one (by linarith))
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y ↦ ?_
  let z : EuclideanSpace ℝ (Fin n) := (1 - R)⁻¹.toEuclideanLin y
  have hRz : (1 - R).toEuclideanLin z = y := PiLp.ext fun i ↦ by
    change ((1 - R) *ᵥ ((1 - R)⁻¹ *ᵥ y.ofLp)) i = y.ofLp i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (1 - R) hdet, Matrix.one_mulVec]
  have h1 := norm_one_sub_mulVec_ge (R := R) z
  rw [hRz] at h1
  exact (le_inv_mul_iff₀ hc).mpr
    ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)).trans h1)

/-- If $\sigma(B^T B) \subseteq [\beta^2, \alpha^2]$ with $\beta > 0$ and
$\|(I - \lambda B^T B) - R\|_2 \le \lambda \eta$, then
$\|R\|_2 \le 1 - \lambda (\beta^2 - \eta)$. -/
theorem opNorm_perturbation_le_one_sub {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {R : Matrix (Fin nPOD) (Fin nPOD) ℝ}
    {α β η : ℝ} (hβ : 0 < β)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2))
    (hR : ‖((1 : Matrix (Fin nPOD) (Fin nPOD) ℝ) - invGramScale α β • (Bᵀ * B)) - R‖ ≤
      invGramScale α β * η) :
    ‖R‖ ≤ 1 - invGramScale α β * (β ^ 2 - η) := by
  let S : Matrix (Fin nPOD) (Fin nPOD) ℝ := 1 - invGramScale α β • (Bᵀ * B)
  calc ‖R‖ = ‖S - (S - R)‖ := congrArg norm (sub_sub_cancel S R).symm
    _ ≤ ‖S‖ + ‖S - R‖ := norm_sub_le S (S - R)
    _ ≤ (1 - invGramDelta α β) + invGramScale α β * η :=
        add_le_add (opNorm_one_sub_invGramScale_smul_le hβ hSpec) hR
    _ = 1 - invGramScale α β * (β ^ 2 - η) := by rw [invGramDelta_def]; ring

/-- Under $\eta < \beta^2$, a perturbation $R$ satisfying $\|(I - \lambda B^T B) - R\|_2 \le
\lambda \eta$ is a strict contraction ($\|R\|_2 < 1$) and $I - R$ is invertible. -/
theorem isUnit_one_sub_of_gram_perturbation {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {R : Matrix (Fin nPOD) (Fin nPOD) ℝ}
    {α β η : ℝ} (hβ : 0 < β)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2))
    (hR : ‖((1 : Matrix (Fin nPOD) (Fin nPOD) ℝ) - invGramScale α β • (Bᵀ * B)) - R‖ ≤
      invGramScale α β * η)
    (hη : η < β ^ 2) :
    ‖R‖ < 1 ∧ IsUnit (1 - R) := by
  have hle := opNorm_perturbation_le_one_sub hβ hSpec hR
  have hpos := mul_pos (invGramScale_pos (α := α) hβ) (sub_pos.mpr hη)
  have hlt : ‖R‖ < 1 := by linarith
  exact ⟨hlt, isUnit_one_sub_of_opNorm_lt_one hlt⟩

/-- Scaled resolvent norm bound $\|\lambda (I - R)^{-1}\|_2 \le (\beta^2 - \eta)^{-1}$ when
$\sigma(B^T B) \subseteq [\beta^2, \alpha^2]$, $\|(I - \lambda B^T B) - R\|_2 \le \lambda \eta$,
and $\eta < \beta^2$. -/
theorem opNorm_invGramScale_smul_inv_one_sub_le {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {R : Matrix (Fin nPOD) (Fin nPOD) ℝ}
    {α β η : ℝ} (hβ : 0 < β)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2))
    (hR : ‖((1 : Matrix (Fin nPOD) (Fin nPOD) ℝ) - invGramScale α β • (Bᵀ * B)) - R‖ ≤
      invGramScale α β * η)
    (hη : η < β ^ 2) :
    ‖invGramScale α β • (1 - R)⁻¹‖ ≤ (β ^ 2 - η)⁻¹ := by
  have hlam : 0 < invGramScale α β := invGramScale_pos hβ
  have hsub : 0 < β ^ 2 - η := sub_pos.mpr hη
  have hinv := opNorm_inv_one_sub_le (mul_pos hlam hsub)
    (opNorm_perturbation_le_one_sub hβ hSpec hR)
  rw [norm_smul, Real.norm_of_nonneg hlam.le]
  calc invGramScale α β * ‖(1 - R)⁻¹‖
      ≤ invGramScale α β * (invGramScale α β * (β ^ 2 - η))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hlam.le
    _ = (β ^ 2 - η)⁻¹ := by field_simp [hlam.ne', hsub.ne']

/-- Resolvent perturbation error bound
$\|(B^T B)^{-1} - \lambda (I - R)^{-1}\|_2 \le \beta^{-2} \eta (\beta^2 - \eta)^{-1}$
for any $R$ with $\|(I - \lambda B^T B) - R\|_2 \le \lambda \eta$ and $0 \le \eta < \beta^2$. -/
theorem opNorm_inv_gram_sub_invGramScale_smul_inv_one_sub_le {N nPOD : ℕ}
    {B : Matrix (Fin N) (Fin nPOD) ℝ} {R : Matrix (Fin nPOD) (Fin nPOD) ℝ}
    {α β η : ℝ} (hβ : 0 < β)
    (hSpec : spectrum ℝ (Bᵀ * B) ⊆ Set.Icc (β ^ 2) (α ^ 2))
    (hR : ‖((1 : Matrix (Fin nPOD) (Fin nPOD) ℝ) - invGramScale α β • (Bᵀ * B)) - R‖ ≤
      invGramScale α β * η)
    (hη₀ : 0 ≤ η) (hη : η < β ^ 2) :
    ‖(Bᵀ * B)⁻¹ - invGramScale α β • (1 - R)⁻¹‖ ≤ (β ^ 2)⁻¹ * η * (β ^ 2 - η)⁻¹ := by
  let G : Matrix (Fin nPOD) (Fin nPOD) ℝ := Bᵀ * B
  let lam : ℝ := invGramScale α β
  have hdetG : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (isUnit_transpose_mul_self_of_spectrum_subset hβ hSpec)
  have hdetR : IsUnit (1 - R).det := (Matrix.isUnit_iff_isUnit_det (1 - R)).mp
    (isUnit_one_sub_of_gram_perturbation hβ hSpec hR hη).2
  have hident : G⁻¹ - lam • (1 - R)⁻¹ = G⁻¹ * ((1 - lam • G) - R) * (1 - R)⁻¹ := by
    have hmid : (1 - lam • G) - R = (1 - R) - lam • G := by abel
    rw [hmid, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (1 - R) hdetR, Matrix.mul_one, Matrix.mul_smul,
      Matrix.nonsing_inv_mul G hdetG, Matrix.smul_mul, Matrix.one_mul]
  have hlam_pos : 0 < lam := invGramScale_pos hβ
  have hsub_pos : 0 < β ^ 2 - η := sub_pos.mpr hη
  have hGinv : ‖G⁻¹‖ ≤ (β ^ 2)⁻¹ := opNorm_inv_gram_le_of_spectrum_subset hβ hSpec
  have hRinv : ‖(1 - R)⁻¹‖ ≤ (lam * (β ^ 2 - η))⁻¹ :=
    opNorm_inv_one_sub_le (mul_pos hlam_pos hsub_pos)
      (opNorm_perturbation_le_one_sub hβ hSpec hR)
  rw [hident]
  calc ‖G⁻¹ * ((1 - lam • G) - R) * (1 - R)⁻¹‖
      ≤ ‖G⁻¹ * ((1 - lam • G) - R)‖ * ‖(1 - R)⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖G⁻¹‖ * ‖(1 - lam • G) - R‖) * ‖(1 - R)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ((β ^ 2)⁻¹ * (lam * η)) * (lam * (β ^ 2 - η))⁻¹ :=
        mul_le_mul (mul_le_mul hGinv hR (norm_nonneg _) (inv_nonneg.mpr (sq_nonneg β))) hRinv
          (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (sq_nonneg β)) (mul_nonneg hlam_pos.le hη₀))
    _ = (β ^ 2)⁻¹ * η * (β ^ 2 - η)⁻¹ := by field_simp [hlam_pos.ne', hsub_pos.ne']

/-! #### Orthonormal-Subspace Spectral Transfer -/

/-- **Orthonormal-subspace Gram spectrum transfer**: if $A \in \mathbb{R}^{N \times N}$ satisfies
$\beta \|x\|_2 \le \|A x\|_2 \le \alpha \|x\|_2$ for all $x \in \mathbb{R}^N$ with $\beta \ge 0$,
then for every orthonormal basis matrix $V \in \mathcal{W}_{n_{\mathrm{POD}}}$, the reduced Gram
matrix $(A V)^T (A V)$ satisfies $\sigma((A V)^T (A V)) \subseteq [\beta^2, \alpha^2]$. -/
theorem gram_spectrum_subset_of_orthonormalBasis {N nPOD : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ} (hβ : 0 ≤ β)
    (hA : ∀ x : EuclideanSpace ℝ (Fin N),
      β * ‖x‖ ≤ ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ∧
        ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ α * ‖x‖)
    {V : Matrix (Fin N) (Fin nPOD) ℝ} (hV : V ∈ orthonormalBases N nPOD) :
    spectrum ℝ ((A * V)ᵀ * (A * V)) ⊆ Set.Icc (β ^ 2) (α ^ 2) := by
  rw [spectrum_subset_Icc_iff_quadratic_bounds (isHermitian_transpose_mul_self (A * V))]
  intro c
  rw [inner_gram_toEuclideanLin]
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (V *ᵥ c.ofLp)
  have hx_norm : ‖x‖ = ‖c‖ := norm_mulVec_of_mem_orthonormalBases hV c
  have hAV : WithLp.toLp 2 ((A * V) *ᵥ c.ofLp) = WithLp.toLp 2 (A *ᵥ x.ofLp) :=
    PiLp.ext fun i ↦ congrFun (Matrix.mulVec_mulVec c.ofLp A V).symm i
  rw [hAV, ← hx_norm]
  obtain ⟨hlb, hub⟩ := hA x
  exact ⟨(mul_pow β ‖x‖ 2).symm.trans_le
      (pow_le_pow_left₀ (mul_nonneg hβ (norm_nonneg x)) hlb 2),
    (pow_le_pow_left₀ (norm_nonneg _) hub 2).trans_eq (mul_pow α ‖x‖ 2)⟩

/-! ### 2. Transpose-Approximating ReLU Network Construction (`transposeApproxNet`) -/

/-- ReLU neural network $\Phi^{B^T}$ obtained from $\Phi$ (`hout : Φ.outDim = N * nPOD`) by
postcomposing its output layer with the column-major transpose permutation matrix
`transposePermMatrix N nPOD`. -/
def transposeApproxNet (N nPOD : ℕ) (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = N * nPOD) :
    NeuralNetwork.ANN :=
  (NeuralNetwork.ANN.matrixANN (transposePermMatrix N nPOD)).comp Φ
    ((NeuralNetwork.ANN.inDim_matrixANN _).trans hout.symm)
/-- Definitional formula for `transposeApproxNet`. -/
theorem transposeApproxNet_def (N nPOD : ℕ) (Φ : NeuralNetwork.ANN)
    (hout : Φ.outDim = N * nPOD) :
    transposeApproxNet N nPOD Φ hout =
      (NeuralNetwork.ANN.matrixANN (transposePermMatrix N nPOD)).comp Φ
        ((NeuralNetwork.ANN.inDim_matrixANN _).trans hout.symm) := rfl
/-- Input dimension of `transposeApproxNet` equals `Φ.inDim`. -/
@[simp, grind =]
theorem inDim_transposeApproxNet (N nPOD : ℕ) (Φ : NeuralNetwork.ANN)
    (hout : Φ.outDim = N * nPOD) :
    (transposeApproxNet N nPOD Φ hout).inDim = Φ.inDim :=
  NeuralNetwork.ANN.inDim_comp _ _ _
/-- Output dimension of `transposeApproxNet` equals `nPOD * N`. -/
@[simp, grind =]
theorem outDim_transposeApproxNet (N nPOD : ℕ) (Φ : NeuralNetwork.ANN)
    (hout : Φ.outDim = N * nPOD) :
    (transposeApproxNet N nPOD Φ hout).outDim = nPOD * N :=
  (NeuralNetwork.ANN.outDim_comp _ _ _).trans (NeuralNetwork.ANN.outDim_matrixANN _)
/-- Depth of `transposeApproxNet` equals `Φ.length`. -/
@[simp, grind =]
theorem length_transposeApproxNet (N nPOD : ℕ) (Φ : NeuralNetwork.ANN)
    (hout : Φ.outDim = N * nPOD) :
    (transposeApproxNet N nPOD Φ hout).length = Φ.length := by
  have h1 := Φ.one_le_length
  rw [transposeApproxNet_def, NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN]
  omega
/-- Total $\ell_0$ nonzero parameter count of `transposeApproxNet` equals `nnzCount Φ`. -/
@[simp, grind =]
theorem nnzCount_transposeApproxNet (N nPOD : ℕ) (Φ : NeuralNetwork.ANN)
    (hout : Φ.outDim = N * nPOD) :
    nnzCount (transposeApproxNet N nPOD Φ hout) = nnzCount Φ :=
  nnzCount_transposePermMatrix_comp N nPOD Φ _

/-- Matricizing the Euclidean ReLU realization of `transposeApproxNet` yields the exact matrix
transpose of the matricized realization of `Φ`. -/
theorem matrVec_realizeReluAt_transposeApproxNet {p N nPOD : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = p) (hout : Φ.outDim = N * nPOD)
    (htIn : (transposeApproxNet N nPOD Φ hout).inDim = p :=
      (inDim_transposeApproxNet N nPOD Φ hout).trans hin)
    (htOut : (transposeApproxNet N nPOD Φ hout).outDim = nPOD * N :=
      outDim_transposeApproxNet N nPOD Φ hout)
    (μ : EuclideanSpace ℝ (Fin p)) :
    matrVec (realizeReluAt (transposeApproxNet N nPOD Φ hout) htIn htOut μ) =
      (matrVec (realizeReluAt Φ hin hout μ))ᵀ := by
  subst hin
  exact matrVec_realizeRelu_transposePermMatrix_comp Φ hout _ μ

/-- Isometric spectral-norm error identity for `transposeApproxNet`:
$\|M^T - \mathrm{matr}(R(\Phi^{B^T})(\mu))\|_2 = \|M - \mathrm{matr}(R(\Phi)(\mu))\|_2$. -/
theorem opNorm_transpose_sub_transposeApproxNet {p N nPOD : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = p) (hout : Φ.outDim = N * nPOD)
    (htIn : (transposeApproxNet N nPOD Φ hout).inDim = p :=
      (inDim_transposeApproxNet N nPOD Φ hout).trans hin)
    (htOut : (transposeApproxNet N nPOD Φ hout).outDim = nPOD * N :=
      outDim_transposeApproxNet N nPOD Φ hout)
    (M : Matrix (Fin N) (Fin nPOD) ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    ‖Mᵀ - matrVec (realizeReluAt (transposeApproxNet N nPOD Φ hout) htIn htOut μ)‖ =
      ‖M - matrVec (realizeReluAt Φ hin hout μ)‖ := by
  rw [matrVec_realizeReluAt_transposeApproxNet Φ hin hout htIn htOut μ, ← Matrix.transpose_sub,
    opNorm_transpose]

/-- Uniform approximation transfer from $B_\mu$ to $B_\mu^T$: any ReLU network approximating
$\mu \mapsto B_\mu \in \mathbb{R}^{N \times n_{\mathrm{POD}}}$ on $\mathcal{D}$ within spectral
error $\varepsilon$ induces a ReLU network of identical depth and identical $\ell_0$ parameter
count approximating $\mu \mapsto B_\mu^T \in \mathbb{R}^{n_{\mathrm{POD}} \times N}$ within
$\varepsilon$. -/
theorem exists_transposeApproxNet {p N nPOD : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin p)))
    (B : EuclideanSpace ℝ (Fin p) → Matrix (Fin N) (Fin nPOD) ℝ)
    {ε : ℝ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = p) (hout : Φ.outDim = N * nPOD)
    (herr : ∀ μ ∈ D, ‖B μ - matrVec (realizeReluAt Φ hin hout μ)‖ ≤ ε) :
    ∃ (ΦT : NeuralNetwork.ANN) (htIn : ΦT.inDim = p) (htOut : ΦT.outDim = nPOD * N),
      ΦT.length = Φ.length ∧ nnzCount ΦT = nnzCount Φ ∧
        ∀ μ ∈ D, ‖(B μ)ᵀ - matrVec (realizeReluAt ΦT htIn htOut μ)‖ ≤ ε := by
  refine ⟨transposeApproxNet N nPOD Φ hout,
    (inDim_transposeApproxNet N nPOD Φ hout).trans hin,
    outDim_transposeApproxNet N nPOD Φ hout,
    length_transposeApproxNet N nPOD Φ hout,
    nnzCount_transposeApproxNet N nPOD Φ hout, fun μ hμ ↦ ?_⟩
  rw [opNorm_transpose_sub_transposeApproxNet Φ hin hout]
  exact herr μ hμ

/-! ### 3. Concrete Non-Degenerate 2D Helmholtz IMQ RBF-FD Discretization -/

/-- Two concrete interior nodes $x_0 = (0, 0)$ and $x_1 = (4/9, 0)$ inside `helmholtzDomain`. -/
noncomputable def helmholtzInteriorNodes : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[(0 : ℝ), 0], !₂[(4 / 9 : ℝ), 0]]
/-- Definitional formula for `helmholtzInteriorNodes`. -/
theorem helmholtzInteriorNodes_def :
    helmholtzInteriorNodes = ![!₂[(0 : ℝ), 0], !₂[(4 / 9 : ℝ), 0]] := rfl

/-- Both `helmholtzInteriorNodes` lie strictly inside the open irregular polar domain
`helmholtzDomain`. -/
theorem helmholtzInteriorNodes_mem (i : Fin 2) :
    helmholtzInteriorNodes i ∈ helmholtzDomain := by
  refine ball_subset_helmholtzDomain ?_
  rw [Metric.mem_ball, dist_zero_right]
  refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  fin_cases i
  · simp [helmholtzInteriorNodes, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  · simp [helmholtzInteriorNodes, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num

/-- Two concrete boundary nodes $x_2 = \gamma(0) = (4/5, 0)$ and $x_3 = \gamma(\pi) = (-4/5, 0)$
on `helmholtzBoundaryCurve`. -/
noncomputable def helmholtzBoundaryNodes : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![helmholtzBoundaryCurve 0, helmholtzBoundaryCurve Real.pi]
/-- Definitional formula for `helmholtzBoundaryNodes`. -/
theorem helmholtzBoundaryNodes_def :
    helmholtzBoundaryNodes = ![helmholtzBoundaryCurve 0, helmholtzBoundaryCurve Real.pi] := rfl

/-- Explicit coordinates $x_2 = (4/5, 0)$ of the first boundary node. -/
theorem helmholtzBoundaryNodes_zero_eq :
    helmholtzBoundaryNodes 0 = !₂[(4 / 5 : ℝ), 0] := by
  ext k
  fin_cases k <;> simp [helmholtzBoundaryNodes, helmholtzBoundaryCurve_def,
    helmholtzPolarRadius_def]

/-- Explicit coordinates $x_3 = (-4/5, 0)$ of the second boundary node. -/
theorem helmholtzBoundaryNodes_one_eq :
    helmholtzBoundaryNodes 1 = !₂[-(4 / 5 : ℝ), 0] := by
  have hr : helmholtzPolarRadius Real.pi = 4 / 5 := by
    have h6 : Real.sin (6 * Real.pi) = 0 := by
      rw [show (6 : ℝ) * Real.pi = (6 : ℕ) * Real.pi by norm_num]; exact Real.sin_nat_mul_pi 6
    have h3 : Real.sin (3 * Real.pi) = 0 := by
      rw [show (3 : ℝ) * Real.pi = (3 : ℕ) * Real.pi by norm_num]; exact Real.sin_nat_mul_pi 3
    rw [helmholtzPolarRadius_def, h6, h3]; norm_num
  ext k
  fin_cases k <;> simp [helmholtzBoundaryNodes, helmholtzBoundaryCurve_def, hr]

/-- Both `helmholtzBoundaryNodes` lie on $\partial\Omega$ outside `helmholtzDomain`. -/
theorem helmholtzBoundaryNodes_not_mem (j : Fin 2) :
    helmholtzBoundaryNodes j ∉ helmholtzDomain := by
  fin_cases j <;> exact helmholtzBoundaryCurve_not_mem _

/-- Combined 4-node scatter `helmholtzConcreteNodes : Fin (2 + 2) → EuclideanSpace ℝ (Fin 2)`
ordering the 2 interior nodes followed by the 2 boundary nodes. -/
noncomputable def helmholtzConcreteNodes : Fin (2 + 2) → EuclideanSpace ℝ (Fin 2) :=
  Fin.append helmholtzInteriorNodes helmholtzBoundaryNodes
/-- Definitional formula for `helmholtzConcreteNodes`. -/
theorem helmholtzConcreteNodes_def :
    helmholtzConcreteNodes = Fin.append helmholtzInteriorNodes helmholtzBoundaryNodes := rfl

private lemma helmholtzConcreteNodes_coord_zero :
    (fun idx : Fin 4 ↦ helmholtzConcreteNodes idx 0) = ![0, 4 / 9, 4 / 5, -(4 / 5)] := by
  ext idx; fin_cases idx
  · rfl
  · rfl
  · change helmholtzBoundaryNodes 0 0 = 4 / 5; rw [helmholtzBoundaryNodes_zero_eq]; rfl
  · change helmholtzBoundaryNodes 1 0 = -(4 / 5); rw [helmholtzBoundaryNodes_one_eq]; rfl

private lemma helmholtzConcreteNodes_coord_one (idx : Fin 4) :
    helmholtzConcreteNodes idx 1 = 0 := by
  fin_cases idx
  · rfl
  · rfl
  · change helmholtzBoundaryNodes 0 1 = 0; rw [helmholtzBoundaryNodes_zero_eq]; rfl
  · change helmholtzBoundaryNodes 1 1 = 0; rw [helmholtzBoundaryNodes_one_eq]; rfl

/-- All 4 scatter nodes in `helmholtzConcreteNodes` are pairwise distinct. -/
theorem injective_helmholtzConcreteNodes : Function.Injective helmholtzConcreteNodes := by
  intro i j hij
  have h0 : helmholtzConcreteNodes i 0 = helmholtzConcreteNodes j 0 := congrArg (fun x ↦ x 0) hij
  have hi := congrFun helmholtzConcreteNodes_coord_zero i
  have hj := congrFun helmholtzConcreteNodes_coord_zero j
  dsimp only at hi hj
  rw [hi, hj] at h0
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h0

/-- Local 2-node stencil index maps: stencil `0` is `![0, 3]` (coupling interior node `0` to
boundary node `3`) and stencil `1` is `![1, 0]` (coupling interior node `1` to interior node
`0`). -/
def helmholtzStencilIdx : Fin 2 → Fin 2 → Fin (2 + 2) := ![![0, 3], ![1, 0]]
/-- Definitional formula for `helmholtzStencilIdx`. -/
theorem helmholtzStencilIdx_def : helmholtzStencilIdx = ![![0, 3], ![1, 0]] := rfl

/-- Each local stencil index map `helmholtzStencilIdx i` is injective. -/
theorem injective_helmholtzStencilIdx (i : Fin 2) :
    Function.Injective (helmholtzStencilIdx i) := by
  intro j k hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [helmholtzStencilIdx] at hjk ⊢

/-- Local 2-node Euclidean stencils `helmholtzStencilNodes i j = x_{i_j}`. -/
noncomputable def helmholtzStencilNodes (i : Fin 2) (j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  helmholtzConcreteNodes (helmholtzStencilIdx i j)
/-- Definitional formula for `helmholtzStencilNodes`. -/
theorem helmholtzStencilNodes_def (i j : Fin 2) :
    helmholtzStencilNodes i j = helmholtzConcreteNodes (helmholtzStencilIdx i j) := rfl

/-- Each local stencil `helmholtzStencilNodes i` consists of pairwise distinct nodes in
$\mathbb{R}^2$. -/
theorem injective_helmholtzStencilNodes (i : Fin 2) :
    Function.Injective (helmholtzStencilNodes i) :=
  injective_helmholtzConcreteNodes.comp (injective_helmholtzStencilIdx i)

/-- The center node `j = 0` of each local stencil `i` is `helmholtzInteriorNodes i`. -/
@[simp, grind =]
theorem helmholtzStencilNodes_zero (i : Fin 2) :
    helmholtzStencilNodes i 0 = helmholtzInteriorNodes i := by
  fin_cases i <;> rfl

/-! #### Right-Hand Side Vector `helmholtzConcreteRhs` -/

/-- Concrete 4-component discrete right-hand side vector $[\mathbf{f}; \mathbf{g}] \in \mathbb{R}^4$
evaluating `helmholtzForcing` at `helmholtzInteriorNodes` and `helmholtzBoundaryData` at
`helmholtzBoundaryNodes`. -/
noncomputable def helmholtzConcreteRhs : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Fin.append (fun i ↦ helmholtzForcing (helmholtzInteriorNodes i))
    (fun j ↦ helmholtzBoundaryData (helmholtzBoundaryNodes j)))
/-- Definitional formula for `helmholtzConcreteRhs`. -/
theorem helmholtzConcreteRhs_def :
    helmholtzConcreteRhs =
      WithLp.toLp 2 (Fin.append (fun i ↦ helmholtzForcing (helmholtzInteriorNodes i))
        (fun j ↦ helmholtzBoundaryData (helmholtzBoundaryNodes j))) := rfl

private lemma helmholtzConcreteRhs_coord_eq :
    helmholtzConcreteRhs.ofLp = ![0, 10 * Real.sin (32 / 9), 0, 0] := by
  ext idx; fin_cases idx
  · change helmholtzForcing (helmholtzInteriorNodes 0) = 0
    simp [helmholtzInteriorNodes]
  · change helmholtzForcing (helmholtzInteriorNodes 1) = 10 * Real.sin (32 / 9)
    have h0 : helmholtzInteriorNodes 1 0 = 4 / 9 := rfl
    have h1 : helmholtzInteriorNodes 1 1 = 0 := rfl
    rw [helmholtzForcing_def, h0, h1,
      show (8 : ℝ) * (4 / 9) * (0 - 1) = -(32 / 9 : ℝ) by norm_num, Real.sin_neg]
    ring
  · rfl
  · rfl

/-- `helmholtzConcreteRhs` is strictly nonzero (`helmholtzConcreteRhs 1 = 10 * sin(32 / 9) < 0`
since $\pi < 32/9 < 2\pi$). -/
theorem helmholtzConcreteRhs_ne_zero : helmholtzConcreteRhs ≠ 0 := by
  intro hz
  have h1 : helmholtzConcreteRhs.ofLp 1 = 0 := by rw [hz]; rfl
  rw [helmholtzConcreteRhs_coord_eq] at h1
  dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have hpi_lt : Real.pi < 32 / 9 := by linarith [Real.pi_lt_d2]
  have hlt_2pi : (32 / 9 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_d2]
  have hsin_pos : 0 < Real.sin (32 / 9 - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at hsin_pos
  linarith

/-- Euclidean norm bound `‖helmholtzConcreteRhs‖ ≤ 20`. -/
theorem norm_helmholtzConcreteRhs_le : ‖helmholtzConcreteRhs‖ ≤ 20 := by
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  have hc := helmholtzConcreteRhs_coord_eq
  have h0 : helmholtzConcreteRhs 0 = 0 := congrFun hc 0
  have h1 : helmholtzConcreteRhs 1 = 10 * Real.sin (32 / 9) := congrFun hc 1
  have h2 : helmholtzConcreteRhs 2 = 0 := congrFun hc 2
  have h3 : helmholtzConcreteRhs 3 = 0 := congrFun hc 3
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  nlinarith [Real.sin_sq_le_one (32 / 9)]

/-! #### Exact Rational IMQ Stencil Weights and System Matrix at $\varepsilon = 3$ -/

/-- Local polynomial-free IMQ RBF-FD stencil weights on `helmholtzStencilNodes i` with shape
parameter $\varepsilon = 3$ centered at `helmholtzInteriorNodes i`. -/
noncomputable def helmholtzConcreteWeights
    (Op : (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ))
    (i : Fin 2) : Fin 2 → ℝ :=
  rbfFdWeights imqProfile 3 (helmholtzStencilNodes i) Fin.elim0 Op (helmholtzInteriorNodes i)
/-- Definitional formula for `helmholtzConcreteWeights`. -/
theorem helmholtzConcreteWeights_def
    (Op : (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ)) (i : Fin 2) :
    helmholtzConcreteWeights Op i =
      rbfFdWeights imqProfile 3 (helmholtzStencilNodes i) Fin.elim0 Op
        (helmholtzInteriorNodes i) := rfl

/-- Global $2 \times 4$ Helmholtz RBF-FD stencil matrix $L(\mu)$ at $\varepsilon = 3$. -/
noncomputable def helmholtzConcreteGlobalMatrix (μ : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin (2 + 2)) ℝ :=
  globalStencilMatrix helmholtzStencilIdx (helmholtzConcreteWeights (helmholtzLinearOp μ))
/-- Definitional formula for `helmholtzConcreteGlobalMatrix`. -/
theorem helmholtzConcreteGlobalMatrix_def (μ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzConcreteGlobalMatrix μ =
      globalStencilMatrix helmholtzStencilIdx
        (helmholtzConcreteWeights (helmholtzLinearOp μ)) := rfl

/-- Full $4 \times 4$ Dirichlet RBF-FD system matrix $A(\mu)$ at $\varepsilon = 3$. -/
noncomputable def helmholtzConcreteSystemMatrix (μ : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℝ :=
  rbfFdSystemMatrix (helmholtzConcreteGlobalMatrix μ)
/-- Definitional formula for `helmholtzConcreteSystemMatrix`. -/
theorem helmholtzConcreteSystemMatrix_def (μ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzConcreteSystemMatrix μ = rbfFdSystemMatrix (helmholtzConcreteGlobalMatrix μ) := rfl

/-- Concrete reduced $4 \times 2$ Helmholtz system matrix $B_\mu = A(\mu) V$. -/
noncomputable def helmholtzConcreteB (V : Matrix (Fin 4) (Fin 2) ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 4) (Fin 2) ℝ :=
  reducedMatrix helmholtzConcreteSystemMatrix V μ
/-- Definitional formula for `helmholtzConcreteB`. -/
theorem helmholtzConcreteB_def (V : Matrix (Fin 4) (Fin 2) ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzConcreteB V μ = reducedMatrix helmholtzConcreteSystemMatrix V μ := rfl

private lemma sq_rpow_neg_five_halves {q : ℝ} (hq : 0 < q) :
    (q ^ 2) ^ (-(5 / 2 : ℝ)) = (q⁻¹) ^ 5 := by
  rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq.le,
    show ((2 : ℕ) : ℝ) * -(5 / 2 : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hq.le, Real.rpow_natCast, inv_pow]

private lemma norm_sub_on_xAxis {a b : ℝ} (u v : EuclideanSpace ℝ (Fin 2))
    (hu0 : u 0 = a) (hu1 : u 1 = 0) (hv0 : v 0 = b) (hv1 : v 1 = 0) :
    ‖u - v‖ ^ 2 = (a - b) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [hu0, hu1, hv0, hv1]

private lemma imqProfile_three_dist_eq {a b q : ℝ} (hq : 0 < q)
    (u v : EuclideanSpace ℝ (Fin 2))
    (hu0 : u 0 = a) (hu1 : u 1 = 0) (hv0 : v 0 = b) (hv1 : v 1 = 0)
    (hpyth : 1 + 9 * (a - b) ^ 2 = q ^ 2) :
    imqProfile (3 * ‖u - v‖) = q⁻¹ := by
  rw [imqProfile_eq, mul_pow, norm_sub_on_xAxis u v hu0 hu1 hv0 hv1,
    show (3 : ℝ) ^ 2 = 9 by norm_num, hpyth, Real.sqrt_sq hq.le, one_div]

private lemma helmholtzLinearOp_imq_on_xAxis (μ : EuclideanSpace ℝ (Fin 2))
    {a b q : ℝ} (hq : 0 < q) (y x : EuclideanSpace ℝ (Fin 2))
    (hy0 : y 0 = b) (hy1 : y 1 = 0) (hx0 : x 0 = a) (hx1 : x 1 = 0)
    (hpyth : 1 + 9 * (a - b) ^ 2 = q ^ 2) :
    helmholtzLinearOp μ (rbfAt imqProfile 3 y) x =
      -(9 * (27 * (a - b) ^ 2 - q ^ 2) * (q⁻¹) ^ 5) +
        μ 0 * (9 * q ^ 2 * (q⁻¹) ^ 5) - μ 1 * q⁻¹ := by
  have h1 : 1 + (3 * ‖x - y‖) ^ 2 = q ^ 2 := by
    rw [mul_pow, norm_sub_on_xAxis x y hx0 hx1 hy0 hy1,
      show (3 : ℝ) ^ 2 = 9 by norm_num, hpyth]
  rw [helmholtzLinearOp_rbfAt_imqProfile μ 3 y x, h1, hx0, hy0, hx1, hy1,
    sq_rpow_neg_five_halves hq, Real.sqrt_sq hq.le, one_div]
  ring

private lemma localRbfMatrix_stencil_zero_eq :
    localRbfMatrix imqProfile 3 (helmholtzStencilNodes 0) = !![1, 5 / 13; 5 / 13, 1] := by
  have hx0_0 : helmholtzStencilNodes 0 0 0 = 0 := rfl
  have hx0_1 : helmholtzStencilNodes 0 0 1 = 0 := rfl
  have hx3_0 : helmholtzStencilNodes 0 1 0 = -(4 / 5) :=
    congrFun helmholtzConcreteNodes_coord_zero 3
  have hx3_1 : helmholtzStencilNodes 0 1 1 = 0 := helmholtzConcreteNodes_coord_one 3
  ext j k; fin_cases j <;> fin_cases k
  · simp [localRbfMatrix_apply, imqProfile_eq]
  · change imqProfile (3 * ‖helmholtzStencilNodes 0 0 - helmholtzStencilNodes 0 1‖) = 5 / 13
    rw [imqProfile_three_dist_eq (q := 13 / 5) (by norm_num) _ _ hx0_0 hx0_1 hx3_0 hx3_1
      (by norm_num)]; norm_num
  · change imqProfile (3 * ‖helmholtzStencilNodes 0 1 - helmholtzStencilNodes 0 0‖) = 5 / 13
    rw [imqProfile_three_dist_eq (q := 13 / 5) (by norm_num) _ _ hx3_0 hx3_1 hx0_0 hx0_1
      (by norm_num)]; norm_num
  · simp [localRbfMatrix_apply, imqProfile_eq]

private lemma localRbfMatrix_stencil_one_eq :
    localRbfMatrix imqProfile 3 (helmholtzStencilNodes 1) = !![1, 3 / 5; 3 / 5, 1] := by
  have hx1_0 : helmholtzStencilNodes 1 0 0 = 4 / 9 := rfl
  have hx1_1 : helmholtzStencilNodes 1 0 1 = 0 := rfl
  have hx0_0 : helmholtzStencilNodes 1 1 0 = 0 := rfl
  have hx0_1 : helmholtzStencilNodes 1 1 1 = 0 := rfl
  ext j k; fin_cases j <;> fin_cases k
  · simp [localRbfMatrix_apply, imqProfile_eq]
  · change imqProfile (3 * ‖helmholtzStencilNodes 1 0 - helmholtzStencilNodes 1 1‖) = 3 / 5
    rw [imqProfile_three_dist_eq (q := 5 / 3) (by norm_num) _ _ hx1_0 hx1_1 hx0_0 hx0_1
      (by norm_num)]; norm_num
  · change imqProfile (3 * ‖helmholtzStencilNodes 1 1 - helmholtzStencilNodes 1 0‖) = 3 / 5
    rw [imqProfile_three_dist_eq (q := 5 / 3) (by norm_num) _ _ hx0_0 hx0_1 hx1_0 hx1_1
      (by norm_num)]; norm_num
  · simp [localRbfMatrix_apply, imqProfile_eq]

/-- First interior diagonal stiffness entry
$d_0(\mu) = \frac{311949}{28561} + \frac{1746}{169}\mu_0 - \mu_1$. -/
noncomputable def helmholtzDiag₀ (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  311949 / 28561 + (1746 / 169) * μ 0 - μ 1
/-- Second interior diagonal stiffness entry
$d_1(\mu) = \frac{9837}{625} + \frac{306}{25}\mu_0 - \mu_1$. -/
noncomputable def helmholtzDiag₁ (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  9837 / 625 + (306 / 25) * μ 0 - μ 1
/-- Interior subdiagonal coupling entry $c_{10}(\mu) = -\frac{1404}{125} - \frac{27}{5}\mu_0$. -/
noncomputable def helmholtzOffDiag₁₀ (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1404 / 125) - (27 / 5) * μ 0
/-- Boundary coupling entry $b_{03}(\mu) = -\frac{10980}{2197} - \frac{45}{13}\mu_0$. -/
noncomputable def helmholtzBoundary₀₃ (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(10980 / 2197) - (45 / 13) * μ 0

/-- Exact rational formula for the stencil-0 IMQ RBF-FD weights at $x_0 = (0, 0)$. -/
theorem helmholtzConcreteWeights_zero_eq (μ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzConcreteWeights (helmholtzLinearOp μ) 0 =
      ![helmholtzDiag₀ μ, helmholtzBoundary₀₃ μ] := by
  have hU := isUnit_localRbfMatrix_imq (by norm_num : (0 : ℝ) < 3)
    (injective_helmholtzStencilNodes 0)
  have hsys := imq_rbfFdWeights_system (by norm_num : (0 : ℝ) < 3)
    (injective_helmholtzStencilNodes 0) (helmholtzLinearOp μ) (helmholtzInteriorNodes 0)
  refine (Matrix.mulVec_injective_iff_isUnit.mpr hU) ?_
  rw [helmholtzConcreteWeights_def, hsys, localRbfMatrix_stencil_zero_eq]; symm
  have hx0_0 : helmholtzInteriorNodes 0 0 = 0 := rfl
  have hx0_1 : helmholtzInteriorNodes 0 1 = 0 := rfl
  have hx3_0 : helmholtzStencilNodes 0 1 0 = -(4 / 5) :=
    congrFun helmholtzConcreteNodes_coord_zero 3
  have hx3_1 : helmholtzStencilNodes 0 1 1 = 0 := helmholtzConcreteNodes_coord_one 3
  ext m; fin_cases m
  · change (!![1, 5 / 13; 5 / 13, 1] *ᵥ ![helmholtzDiag₀ μ, helmholtzBoundary₀₃ μ]) 0 =
      helmholtzLinearOp μ (rbfAt imqProfile 3 (helmholtzInteriorNodes 0))
        (helmholtzInteriorNodes 0)
    rw [helmholtzLinearOp_imq_on_xAxis μ (q := 1) zero_lt_one _ _ hx0_0 hx0_1 hx0_0 hx0_1
      (by norm_num)]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, helmholtzDiag₀, helmholtzBoundary₀₃,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · change (!![1, 5 / 13; 5 / 13, 1] *ᵥ ![helmholtzDiag₀ μ, helmholtzBoundary₀₃ μ]) 1 =
      helmholtzLinearOp μ (rbfAt imqProfile 3 (helmholtzStencilNodes 0 1))
        (helmholtzInteriorNodes 0)
    rw [helmholtzLinearOp_imq_on_xAxis μ (q := 13 / 5) (by norm_num) _ _ hx3_0 hx3_1 hx0_0 hx0_1
      (by norm_num)]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, helmholtzDiag₀, helmholtzBoundary₀₃,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Exact rational formula for the stencil-1 IMQ RBF-FD weights at $x_1 = (4/9, 0)$. -/
theorem helmholtzConcreteWeights_one_eq (μ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzConcreteWeights (helmholtzLinearOp μ) 1 =
      ![helmholtzDiag₁ μ, helmholtzOffDiag₁₀ μ] := by
  have hU := isUnit_localRbfMatrix_imq (by norm_num : (0 : ℝ) < 3)
    (injective_helmholtzStencilNodes 1)
  have hsys := imq_rbfFdWeights_system (by norm_num : (0 : ℝ) < 3)
    (injective_helmholtzStencilNodes 1) (helmholtzLinearOp μ) (helmholtzInteriorNodes 1)
  refine (Matrix.mulVec_injective_iff_isUnit.mpr hU) ?_
  rw [helmholtzConcreteWeights_def, hsys, localRbfMatrix_stencil_one_eq]; symm
  have hx1_0 : helmholtzInteriorNodes 1 0 = 4 / 9 := rfl
  have hx1_1 : helmholtzInteriorNodes 1 1 = 0 := rfl
  have hx0_0 : helmholtzStencilNodes 1 1 0 = 0 := rfl
  have hx0_1 : helmholtzStencilNodes 1 1 1 = 0 := rfl
  ext m; fin_cases m
  · change (!![1, 3 / 5; 3 / 5, 1] *ᵥ ![helmholtzDiag₁ μ, helmholtzOffDiag₁₀ μ]) 0 =
      helmholtzLinearOp μ (rbfAt imqProfile 3 (helmholtzInteriorNodes 1))
        (helmholtzInteriorNodes 1)
    rw [helmholtzLinearOp_imq_on_xAxis μ (q := 1) zero_lt_one _ _ hx1_0 hx1_1 hx1_0 hx1_1
      (by norm_num)]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, helmholtzDiag₁, helmholtzOffDiag₁₀,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · change (!![1, 3 / 5; 3 / 5, 1] *ᵥ ![helmholtzDiag₁ μ, helmholtzOffDiag₁₀ μ]) 1 =
      helmholtzLinearOp μ (rbfAt imqProfile 3 (helmholtzStencilNodes 1 1))
        (helmholtzInteriorNodes 1)
    rw [helmholtzLinearOp_imq_on_xAxis μ (q := 5 / 3) (by norm_num) _ _ hx0_0 hx0_1 hx1_0 hx1_1
      (by norm_num)]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, helmholtzDiag₁, helmholtzOffDiag₁₀,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Explicit $2 \times 2$ lower-triangular interior stiffness matrix
$L^I(\mu) = \begin{bmatrix} d_0(\mu) & 0 \\ c_{10}(\mu) & d_1(\mu) \end{bmatrix}$. -/
theorem helmholtzConcreteInteriorStiffness_eq (μ : EuclideanSpace ℝ (Fin 2)) :
    interiorStiffnessMatrix (helmholtzConcreteGlobalMatrix μ) =
      !![helmholtzDiag₀ μ, 0; helmholtzOffDiag₁₀ μ, helmholtzDiag₁ μ] := by
  ext i k
  rw [interiorStiffnessMatrix_apply, helmholtzConcreteGlobalMatrix_def, globalStencilMatrix_def,
    Matrix.of_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;>
    simp [helmholtzStencilIdx, helmholtzConcreteWeights_zero_eq, helmholtzConcreteWeights_one_eq]

/-- Explicit $2 \times 2$ boundary weight matrix
$L^B(\mu) = \begin{bmatrix} 0 & b_{03}(\mu) \\ 0 & 0 \end{bmatrix}$. -/
theorem helmholtzConcreteBoundaryWeight_eq (μ : EuclideanSpace ℝ (Fin 2)) :
    boundaryWeightMatrix (helmholtzConcreteGlobalMatrix μ) =
      !![0, helmholtzBoundary₀₃ μ; 0, 0] := by
  ext i k
  rw [boundaryWeightMatrix_apply, helmholtzConcreteGlobalMatrix_def, globalStencilMatrix_def,
    Matrix.of_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> simp [helmholtzStencilIdx, helmholtzConcreteWeights_zero_eq]

/-- On `helmholtzParamDomain`, the boundary coupling block $L^B(\mu)$ is nonzero
(`b_{03}(μ) < 0`). -/
theorem helmholtzConcreteBoundaryWeight_ne_zero {μ : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ∈ helmholtzParamDomain) :
    boundaryWeightMatrix (helmholtzConcreteGlobalMatrix μ) ≠ 0 := by
  intro hz
  have h01 : boundaryWeightMatrix (helmholtzConcreteGlobalMatrix μ) 0 1 = 0 := by rw [hz]; rfl
  rw [helmholtzConcreteBoundaryWeight_eq] at h01
  dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    helmholtzBoundary₀₃] at h01
  linarith [(mem_helmholtzParamDomain_iff.mp hμ).1.1]

/-- Explicit 4-component action of `helmholtzConcreteSystemMatrix μ` on any $x \in \mathbb{R}^4$. -/
theorem helmholtzConcreteSystemMatrix_mulVec_eq (μ : EuclideanSpace ℝ (Fin 2))
    (x : Fin 4 → ℝ) :
    helmholtzConcreteSystemMatrix μ *ᵥ x =
      ![helmholtzDiag₀ μ * x 0 + helmholtzBoundary₀₃ μ * x 3,
        helmholtzOffDiag₁₀ μ * x 0 + helmholtzDiag₁ μ * x 1,
        x 2,
        x 3] := by
  have hx : x = Fin.append ![x 0, x 1] ![x 2, x 3] := by ext idx; fin_cases idx <;> rfl
  have happ : helmholtzConcreteSystemMatrix μ *ᵥ x =
      Fin.append (helmholtzConcreteGlobalMatrix μ *ᵥ x) ![x 2, x 3] := by
    conv_lhs => rw [hx]
    rw [helmholtzConcreteSystemMatrix_def, rbfFdSystemMatrix_mulVec_append, ← hx]
  rw [happ]
  ext idx; fin_cases idx
  · change (helmholtzConcreteGlobalMatrix μ *ᵥ x) 0 = _
    rw [helmholtzConcreteGlobalMatrix_def, globalStencilMatrix_mulVec_apply, Fin.sum_univ_two,
      helmholtzConcreteWeights_zero_eq]
    simp [helmholtzStencilIdx]
  · change (helmholtzConcreteGlobalMatrix μ *ᵥ x) 1 = _
    rw [helmholtzConcreteGlobalMatrix_def, globalStencilMatrix_mulVec_apply, Fin.sum_univ_two,
      helmholtzConcreteWeights_one_eq]
    simp [helmholtzStencilIdx]; ring
  · rfl
  · rfl

/-! #### Explicit Uniform Spectral Bounds and Exact Depth-1 ReLU Realizability -/

/-- Explicit lower singular-value constant $\beta = 1 / 20$ for the concrete 4-node 2D Helmholtz
IMQ discretization on `helmholtzParamDomain`. -/
noncomputable def helmholtzBeta : ℝ := 1 / 20
/-- Explicit upper singular-value constant $\alpha = 100$ for the concrete 4-node 2D Helmholtz
IMQ discretization on `helmholtzParamDomain`. -/
def helmholtzAlpha : ℝ := 100
/-- Explicit right-hand side Euclidean norm bound $\gamma = 20$ for `helmholtzConcreteRhs`. -/
def helmholtzGamma : ℝ := 20
/-- Strict positivity $0 < \beta_{\mathrm{Helm}}$. -/
theorem helmholtzBeta_pos : 0 < helmholtzBeta := by norm_num [helmholtzBeta]
/-- Strict ordering $\beta_{\mathrm{Helm}} < \alpha_{\mathrm{Helm}}$. -/
theorem helmholtzBeta_lt_helmholtzAlpha : helmholtzBeta < helmholtzAlpha := by
  norm_num [helmholtzBeta, helmholtzAlpha]
/-- Strict positivity $0 < \gamma_{\mathrm{Helm}}$. -/
theorem helmholtzGamma_pos : 0 < helmholtzGamma := by norm_num [helmholtzGamma]

private lemma helmholtzConcrete_coeff_bounds {μ : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ∈ helmholtzParamDomain) :
    (8 ≤ helmholtzDiag₀ μ ∧ helmholtzDiag₀ μ ≤ 53) ∧
      (14 ≤ helmholtzDiag₁ μ ∧ helmholtzDiag₁ μ ≤ 65) ∧
      helmholtzBoundary₀₃ μ ^ 2 ≤ 19 ^ 2 ∧
      helmholtzOffDiag₁₀ μ ^ 2 ≤ 33 ^ 2 := by
  obtain ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ := mem_helmholtzParamDomain_iff.mp hμ
  refine ⟨⟨by unfold helmholtzDiag₀; linarith, by unfold helmholtzDiag₀; linarith⟩,
    ⟨by unfold helmholtzDiag₁; linarith, by unfold helmholtzDiag₁; linarith⟩, ?_, ?_⟩
  · have hb1 : -(19 : ℝ) ≤ helmholtzBoundary₀₃ μ := by unfold helmholtzBoundary₀₃; linarith
    have hb2 : helmholtzBoundary₀₃ μ ≤ 19 := by unfold helmholtzBoundary₀₃; linarith
    nlinarith
  · have hc1 : -(33 : ℝ) ≤ helmholtzOffDiag₁₀ μ := by unfold helmholtzOffDiag₁₀; linarith
    have hc2 : helmholtzOffDiag₁₀ μ ≤ 33 := by unfold helmholtzOffDiag₁₀; linarith
    nlinarith

/-- Uniform two-sided Euclidean norm bounds $\frac{1}{20}\|x\|_2 \le \|A(\mu) x\|_2 \le
100 \|x\|_2$ across all $\mu \in \mathcal{D} = [1/10, 4] \times [0, 2]$ and all $x \in
\mathbb{R}^4$. -/
theorem norm_helmholtzConcreteSystemMatrix_mulVec_bounds {μ : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ∈ helmholtzParamDomain) (x : EuclideanSpace ℝ (Fin 4)) :
    helmholtzBeta * ‖x‖ ≤ ‖WithLp.toLp 2 (helmholtzConcreteSystemMatrix μ *ᵥ x.ofLp)‖ ∧
      ‖WithLp.toLp 2 (helmholtzConcreteSystemMatrix μ *ᵥ x.ofLp)‖ ≤ helmholtzAlpha * ‖x‖ := by
  obtain ⟨⟨hd0_lo, hd0_hi⟩, ⟨hd1_lo, hd1_hi⟩, hb_sq, hc_sq⟩ := helmholtzConcrete_coeff_bounds hμ
  let d₀ := helmholtzDiag₀ μ; let d₁ := helmholtzDiag₁ μ
  let b := helmholtzBoundary₀₃ μ; let c := helmholtzOffDiag₁₀ μ
  let y₀ := d₀ * x 0 + b * x 3; let y₁ := c * x 0 + d₁ * x 1
  have hy_norm : ‖WithLp.toLp 2 (helmholtzConcreteSystemMatrix μ *ᵥ x.ofLp)‖ ^ 2 =
      y₀ ^ 2 + y₁ ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    have hmul := helmholtzConcreteSystemMatrix_mulVec_eq μ x.ofLp
    change ((helmholtzConcreteSystemMatrix μ *ᵥ x.ofLp) 0) ^ 2 +
      ((helmholtzConcreteSystemMatrix μ *ᵥ x.ofLp) 1) ^ 2 +
      ((helmholtzConcreteSystemMatrix μ *ᵥ x.ofLp) 2) ^ 2 +
      ((helmholtzConcreteSystemMatrix μ *ᵥ x.ofLp) 3) ^ 2 = _
    rw [congrFun hmul 0, congrFun hmul 1, congrFun hmul 2, congrFun hmul 3]; rfl
  have hx_norm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  have hd0_sq_lo : 64 ≤ d₀ ^ 2 := by nlinarith
  have hd0_sq_hi : d₀ ^ 2 ≤ 53 ^ 2 := by nlinarith
  have hd1_sq_lo : 196 ≤ d₁ ^ 2 := by nlinarith
  have hd1_sq_hi : d₁ ^ 2 ≤ 65 ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · refine (sq_le_sq₀ (mul_nonneg helmholtzBeta_pos.le (norm_nonneg x)) (norm_nonneg _)).mp ?_
    rw [mul_pow, hy_norm, hx_norm, helmholtzBeta]
    have hx0_eq : d₀ * x 0 = y₀ - b * x 3 := by dsimp [y₀]; ring
    have hx0_bound : 64 * (x 0) ^ 2 ≤ 2 * y₀ ^ 2 + 2 * 19 ^ 2 * (x 3) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hd0_sq_lo (sq_nonneg (x 0))
      have h2 : d₀ ^ 2 * (x 0) ^ 2 = (y₀ - b * x 3) ^ 2 := by
        linear_combination (d₀ * x 0 + (y₀ - b * x 3)) * hx0_eq
      have h3 : (y₀ - b * x 3) ^ 2 ≤ 2 * y₀ ^ 2 + 2 * (b ^ 2 * (x 3) ^ 2) := by
        nlinarith [sq_nonneg (y₀ + b * x 3)]
      have h4 := mul_le_mul_of_nonneg_right hb_sq (sq_nonneg (x 3))
      linarith
    have hx0_simple : (x 0) ^ 2 ≤ y₀ ^ 2 + 12 * (x 3) ^ 2 := by
      linarith [sq_nonneg y₀, sq_nonneg (x 3)]
    have hx1_eq : d₁ * x 1 = y₁ - c * x 0 := by dsimp [y₁]; ring
    have hx1_bound : 196 * (x 1) ^ 2 ≤ 2 * y₁ ^ 2 + 2 * 33 ^ 2 * (x 0) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hd1_sq_lo (sq_nonneg (x 1))
      have h2 : d₁ ^ 2 * (x 1) ^ 2 = (y₁ - c * x 0) ^ 2 := by
        linear_combination (d₁ * x 1 + (y₁ - c * x 0)) * hx1_eq
      have h3 : (y₁ - c * x 0) ^ 2 ≤ 2 * y₁ ^ 2 + 2 * (c ^ 2 * (x 0) ^ 2) := by
        nlinarith [sq_nonneg (y₁ + c * x 0)]
      have h4 := mul_le_mul_of_nonneg_right hc_sq (sq_nonneg (x 0))
      linarith
    have hx1_simple : (x 1) ^ 2 ≤ y₁ ^ 2 + 12 * (x 0) ^ 2 := by
      linarith [sq_nonneg y₁, sq_nonneg (x 0)]
    nlinarith [sq_nonneg y₀, sq_nonneg y₁, sq_nonneg (x 2), sq_nonneg (x 3)]
  · refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (helmholtzBeta_pos.trans helmholtzBeta_lt_helmholtzAlpha).le
        (norm_nonneg x))).mp ?_
    rw [mul_pow, hy_norm, hx_norm, helmholtzAlpha]
    have hy0_sq : y₀ ^ 2 ≤ 2 * (53 ^ 2 * (x 0) ^ 2) + 2 * (19 ^ 2 * (x 3) ^ 2) := by
      have h1 : y₀ ^ 2 ≤ 2 * (d₀ ^ 2 * (x 0) ^ 2) + 2 * (b ^ 2 * (x 3) ^ 2) := by
        dsimp [y₀]; nlinarith [sq_nonneg (d₀ * x 0 - b * x 3)]
      linarith [mul_le_mul_of_nonneg_right hd0_sq_hi (sq_nonneg (x 0)),
        mul_le_mul_of_nonneg_right hb_sq (sq_nonneg (x 3))]
    have hy1_sq : y₁ ^ 2 ≤ 2 * (33 ^ 2 * (x 0) ^ 2) + 2 * (65 ^ 2 * (x 1) ^ 2) := by
      have h1 : y₁ ^ 2 ≤ 2 * (c ^ 2 * (x 0) ^ 2) + 2 * (d₁ ^ 2 * (x 1) ^ 2) := by
        dsimp [y₁]; nlinarith [sq_nonneg (c * x 0 - d₁ * x 1)]
      linarith [mul_le_mul_of_nonneg_right hc_sq (sq_nonneg (x 0)),
        mul_le_mul_of_nonneg_right hd1_sq_hi (sq_nonneg (x 1))]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

/-- For every $\mu \in \mathcal{D}$, the concrete $4 \times 4$ Helmholtz RBF-FD system matrix
`helmholtzConcreteSystemMatrix μ` is invertible. -/
theorem isUnit_helmholtzConcreteSystemMatrix {μ : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ∈ helmholtzParamDomain) :
    IsUnit (helmholtzConcreteSystemMatrix μ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (u - v)
  have hx0 : WithLp.toLp 2 (helmholtzConcreteSystemMatrix μ *ᵥ x.ofLp) = 0 := PiLp.ext fun i ↦ by
    change (helmholtzConcreteSystemMatrix μ *ᵥ (u - v)) i = 0
    rw [Matrix.mulVec_sub, huv, sub_self, Pi.zero_apply]
  have hlb := (norm_helmholtzConcreteSystemMatrix_mulVec_bounds hμ x).1
  rw [hx0, norm_zero] at hlb
  have hnorm0 : ‖x‖ = 0 :=
    le_antisymm (by nlinarith [helmholtzBeta_pos, norm_nonneg x]) (norm_nonneg x)
  exact sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp hnorm0))

/-- For every $\mu \in \mathcal{D}$, the concrete discrete Helmholtz system
$A(\mu) \mathbf{u}_\mu = \mathbf{b}$ admits a unique solution, and that solution is nonzero. -/
theorem existsUnique_nonzero_helmholtzConcreteSol {μ : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ∈ helmholtzParamDomain) :
    ∃! u : Fin 4 → ℝ,
      helmholtzConcreteSystemMatrix μ *ᵥ u = helmholtzConcreteRhs.ofLp ∧ u ≠ 0 := by
  have hU := isUnit_helmholtzConcreteSystemMatrix hμ
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hU
  let A := helmholtzConcreteSystemMatrix μ
  let uSol := A⁻¹ *ᵥ helmholtzConcreteRhs.ofLp
  have hAu : A *ᵥ uSol = helmholtzConcreteRhs.ofLp := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hne : uSol ≠ 0 := fun hz ↦ by
    rw [hz, Matrix.mulVec_zero] at hAu
    exact helmholtzConcreteRhs_ne_zero (PiLp.ext fun i ↦ congrFun hAu.symm i)
  exact ⟨uSol, ⟨hAu, hne⟩, fun w ⟨hw, _⟩ ↦
    (Matrix.mulVec_injective_iff_isUnit.mpr hU) (hw.trans hAu.symm)⟩

/-- **Uniform reduced Gram spectrum containment**: simultaneously for every orthonormal reduced
basis $V \in \mathcal{W}_2$ (`orthonormalBases 4 2`) and every parameter $\mu \in \mathcal{D}$
(`helmholtzParamDomain`), the $2 \times 2$ Gram matrix $B_\mu^T B_\mu$ satisfies
$\sigma(B_\mu^T B_\mu) \subseteq [\beta_{\mathrm{Helm}}^2, \alpha_{\mathrm{Helm}}^2]$. -/
theorem spectrum_helmholtzConcreteB_subset {V : Matrix (Fin 4) (Fin 2) ℝ}
    (hV : V ∈ orthonormalBases 4 2) {μ : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ∈ helmholtzParamDomain) :
    spectrum ℝ ((helmholtzConcreteB V μ)ᵀ * helmholtzConcreteB V μ) ⊆
      Set.Icc (helmholtzBeta ^ 2) (helmholtzAlpha ^ 2) :=
  gram_spectrum_subset_of_orthonormalBasis helmholtzBeta_pos.le
    (norm_helmholtzConcreteSystemMatrix_mulVec_bounds hμ) hV

/-- Right-hand side Euclidean norm bound `‖helmholtzConcreteRhs‖ ≤ helmholtzGamma`. -/
theorem norm_helmholtzConcreteRhs_le_gamma : ‖helmholtzConcreteRhs‖ ≤ helmholtzGamma :=
  norm_helmholtzConcreteRhs_le
/-- The reduced basis manifold `orthonormalBases 4 2` is nonempty. -/
theorem nonempty_orthonormalBases_four_two : (orthonormalBases 4 2).Nonempty :=
  nonempty_orthonormalBases_iff.mpr (by decide)

/-- Explicit depth-1 ReLU neural network $\Phi_V^B$ realizing $\mu \mapsto \mathrm{vec}(B_\mu)$
with zero error for any reduced basis $V \in \mathbb{R}^{4 \times 2}$. -/
noncomputable def helmholtzConcretePhiB (V : Matrix (Fin 4) (Fin 2) ℝ) : NeuralNetwork.ANN :=
  let B₀ := rbfFdSystemMatrix
    (globalStencilMatrix helmholtzStencilIdx (helmholtzConcreteWeights (-partialXXLin))) * V
  let B₁ := rbfFdHomogMatrix
    (globalStencilMatrix helmholtzStencilIdx (helmholtzConcreteWeights (-partialYYLin))) * V
  let B₂ := rbfFdHomogMatrix
    (globalStencilMatrix helmholtzStencilIdx (helmholtzConcreteWeights (-LinearMap.id))) * V
  affineMatrixNet B₀ ![B₁, B₂]
/-- Definitional formula for `helmholtzConcretePhiB`. -/
theorem helmholtzConcretePhiB_def (V : Matrix (Fin 4) (Fin 2) ℝ) :
    helmholtzConcretePhiB V =
      affineMatrixNet
        (rbfFdSystemMatrix
          (globalStencilMatrix helmholtzStencilIdx
            (helmholtzConcreteWeights (-partialXXLin))) * V)
        ![rbfFdHomogMatrix
            (globalStencilMatrix helmholtzStencilIdx
              (helmholtzConcreteWeights (-partialYYLin))) * V,
          rbfFdHomogMatrix
            (globalStencilMatrix helmholtzStencilIdx
              (helmholtzConcreteWeights (-LinearMap.id))) * V] := rfl
/-- Input dimension of `helmholtzConcretePhiB V` equals `2`. -/
@[simp, grind =]
theorem inDim_helmholtzConcretePhiB (V : Matrix (Fin 4) (Fin 2) ℝ) :
    (helmholtzConcretePhiB V).inDim = 2 := rfl
/-- Output dimension of `helmholtzConcretePhiB V` equals `4 * 2`. -/
@[simp, grind =]
theorem outDim_helmholtzConcretePhiB (V : Matrix (Fin 4) (Fin 2) ℝ) :
    (helmholtzConcretePhiB V).outDim = 4 * 2 := rfl
/-- Depth of `helmholtzConcretePhiB V` equals `1`. -/
@[simp, grind =]
theorem length_helmholtzConcretePhiB (V : Matrix (Fin 4) (Fin 2) ℝ) :
    (helmholtzConcretePhiB V).length = 1 := rfl

/-- Total $\ell_0$ nonzero parameter count bound `nnzCount (helmholtzConcretePhiB V) ≤ 24`. -/
theorem nnzCount_helmholtzConcretePhiB_le (V : Matrix (Fin 4) (Fin 2) ℝ) :
    nnzCount (helmholtzConcretePhiB V) ≤ 24 := by
  rw [helmholtzConcretePhiB_def]; exact (nnzCount_affineMatrixNet_le _ _).trans (by decide)
/-- Exact matricized realization `matrVec (realizeRelu (helmholtzConcretePhiB V) μ) =
helmholtzConcreteB V μ` at every $\mu \in \mathbb{R}^2$. -/
@[simp, grind =]
theorem matrVec_realizeRelu_helmholtzConcretePhiB (V : Matrix (Fin 4) (Fin 2) ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    matrVec (realizeRelu (helmholtzConcretePhiB V) μ) = helmholtzConcreteB V μ := by
  unfold helmholtzConcretePhiB
  rw [matrVec_realizeRelu_affineMatrixNet, Fin.sum_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (helmholtzReducedMatrix_affine_decomp 3 helmholtzStencilNodes
    helmholtzInteriorNodes helmholtzStencilIdx V μ).symm
/-- Zero spectral-norm approximation error of `helmholtzConcretePhiB V` at every $\mu \in
\mathbb{R}^2$. -/
theorem opNorm_helmholtzConcreteB_sub_eq_zero (V : Matrix (Fin 4) (Fin 2) ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    ‖helmholtzConcreteB V μ -
        matrVec (realizeReluAt (helmholtzConcretePhiB V)
          (inDim_helmholtzConcretePhiB V) (outDim_helmholtzConcretePhiB V) μ)‖ = 0 := by
  have hr : realizeReluAt (helmholtzConcretePhiB V)
      (inDim_helmholtzConcretePhiB V) (outDim_helmholtzConcretePhiB V) μ =
      realizeRelu (helmholtzConcretePhiB V) μ := rfl
  rw [hr, matrVec_realizeRelu_helmholtzConcretePhiB, sub_self, norm_zero]

/-- Explicit depth-1 ReLU neural network $\Phi^{\mathbf{fg}}$ realizing the right-hand side vector
`helmholtzConcreteRhs` with zero error and at most 4 nonzero parameters. -/
noncomputable def helmholtzConcretePhiFg : NeuralNetwork.ANN :=
  affineVecNet helmholtzConcreteRhs (0 : Fin 2 → EuclideanSpace ℝ (Fin 4))
/-- Definitional formula for `helmholtzConcretePhiFg`. -/
theorem helmholtzConcretePhiFg_def :
    helmholtzConcretePhiFg =
      affineVecNet helmholtzConcreteRhs (0 : Fin 2 → EuclideanSpace ℝ (Fin 4)) := rfl
/-- Input dimension of `helmholtzConcretePhiFg` equals `2`. -/
@[simp, grind =]
theorem inDim_helmholtzConcretePhiFg : helmholtzConcretePhiFg.inDim = 2 := rfl
/-- Output dimension of `helmholtzConcretePhiFg` equals `4`. -/
@[simp, grind =]
theorem outDim_helmholtzConcretePhiFg : helmholtzConcretePhiFg.outDim = 4 := rfl
/-- Depth of `helmholtzConcretePhiFg` equals `1`. -/
@[simp, grind =]
theorem length_helmholtzConcretePhiFg : helmholtzConcretePhiFg.length = 1 := rfl
/-- Total $\ell_0$ nonzero parameter count bound `nnzCount helmholtzConcretePhiFg ≤ 4`. -/
theorem nnzCount_helmholtzConcretePhiFg_le : nnzCount helmholtzConcretePhiFg ≤ 4 := by
  rw [helmholtzConcretePhiFg_def, nnzCount_affineVecNet_zero]
  exact nnzVec_le_dim helmholtzConcreteRhs.ofLp
/-- Exact Euclidean realization `realizeRelu helmholtzConcretePhiFg μ = helmholtzConcreteRhs` at
every $\mu \in \mathbb{R}^2$. -/
@[simp, grind =]
theorem realizeRelu_helmholtzConcretePhiFg (μ : EuclideanSpace ℝ (Fin 2)) :
    realizeRelu helmholtzConcretePhiFg μ = helmholtzConcreteRhs := by
  unfold helmholtzConcretePhiFg; rw [realizeRelu_affineVecNet]; simp
/-- Zero Euclidean approximation error of `helmholtzConcretePhiFg` at every $\mu \in
\mathbb{R}^2$. -/
theorem norm_helmholtzConcreteRhs_sub_eq_zero (μ : EuclideanSpace ℝ (Fin 2)) :
    ‖helmholtzConcreteRhs -
        realizeReluAt helmholtzConcretePhiFg
          inDim_helmholtzConcretePhiFg outDim_helmholtzConcretePhiFg μ‖ = 0 := by
  have hr : realizeReluAt helmholtzConcretePhiFg
      inDim_helmholtzConcretePhiFg outDim_helmholtzConcretePhiFg μ =
      realizeRelu helmholtzConcretePhiFg μ := rfl
  rw [hr, realizeRelu_helmholtzConcretePhiFg, sub_self, norm_zero]

/-- **Joint intended-domain inhabitation for the 2D Helmholtz IMQ RBF-FD benchmark**:
on the genuine irregular polar domain `helmholtzDomain` and parameter box
`helmholtzParamDomain = [1/10, 4] × [0, 2]` with shape parameter $\varepsilon = 3$, $N_I = 2$,
$N_B = 2$, and $n_{\mathrm{POD}} = 2$, all spectral bounds, right-hand side bounds, non-vanishing
discrete solutions, and arbitrary-precision ($\varepsilon > 0$) ReLU realizability bounds hold
simultaneously across all $\mu \in \mathcal{D}$ and all orthonormal reduced bases $V \in
\mathcal{W}_2$. -/
theorem helmholtzConcrete_joint_inhabitation :
    0 < helmholtzBeta ∧ helmholtzBeta < helmholtzAlpha ∧ 0 < helmholtzGamma ∧
      (orthonormalBases 4 2).Nonempty ∧ helmholtzParamDomain.Nonempty ∧
      helmholtzConcreteRhs ≠ 0 ∧ ‖helmholtzConcreteRhs‖ ≤ helmholtzGamma ∧
      (∀ V ∈ orthonormalBases 4 2, ∀ μ ∈ helmholtzParamDomain,
        spectrum ℝ ((helmholtzConcreteB V μ)ᵀ * helmholtzConcreteB V μ) ⊆
          Set.Icc (helmholtzBeta ^ 2) (helmholtzAlpha ^ 2)) ∧
      (∀ (V : Matrix (Fin 4) (Fin 2) ℝ) {ε : ℝ}, 0 < ε →
        (helmholtzConcretePhiB V).length = 1 ∧ nnzCount (helmholtzConcretePhiB V) ≤ 24 ∧
          ∀ μ ∈ helmholtzParamDomain,
            ‖helmholtzConcreteB V μ -
                matrVec (realizeReluAt (helmholtzConcretePhiB V)
                  (inDim_helmholtzConcretePhiB V) (outDim_helmholtzConcretePhiB V) μ)‖ ≤ ε) ∧
      (∀ {ε : ℝ}, 0 < ε →
        helmholtzConcretePhiFg.length = 1 ∧ nnzCount helmholtzConcretePhiFg ≤ 4 ∧
          ∀ μ ∈ helmholtzParamDomain,
            ‖helmholtzConcreteRhs -
                realizeReluAt helmholtzConcretePhiFg
                  inDim_helmholtzConcretePhiFg outDim_helmholtzConcretePhiFg μ‖ ≤ ε) :=
  ⟨helmholtzBeta_pos, helmholtzBeta_lt_helmholtzAlpha, helmholtzGamma_pos,
    nonempty_orthonormalBases_four_two, helmholtzParamDomain_nonempty,
    helmholtzConcreteRhs_ne_zero, norm_helmholtzConcreteRhs_le_gamma,
    fun _ hV _ hμ ↦ spectrum_helmholtzConcreteB_subset hV hμ,
    fun V _ hε ↦ ⟨rfl, nnzCount_helmholtzConcretePhiB_le V,
      fun μ _ ↦ (opNorm_helmholtzConcreteB_sub_eq_zero V μ).trans_le hε.le⟩,
    fun hε ↦ ⟨rfl, nnzCount_helmholtzConcretePhiFg_le,
      fun μ _ ↦ (norm_helmholtzConcreteRhs_sub_eq_zero μ).trans_le hε.le⟩⟩

end Papers.arxiv_2404_06834
