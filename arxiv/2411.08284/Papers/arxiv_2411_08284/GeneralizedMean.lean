module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Feng Sun, Yun-Bin Zhao, Jin-Chuan
   Zhou, Zheng-Hai Huang, "Dynamic thresholding algorithm with memory for linear inverse
   problems", arXiv:2411.08284, https://arxiv.org/abs/2411.08284, DOI:
   https://doi.org/10.1088/1361-6420/ad9d73. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized Mean Functions, Convexity, and DTAM Selection-Ratio Bounds

Generalized mean functions $\Gamma_\theta(z) = \Psi^{-1}(\sum_{i=1}^k \theta_i \phi_i(z_i))$,
centered generalized means $f(z) = \Gamma_\theta(z) - \Gamma_\theta(0)$, benchmark families
(log-sum-exp, shifted power, and $\Delta_{1,1}$/$\Delta_{1,2}$), and Euclidean gradient,
Hessian, spectral, Taylor, and dynamic selection-ratio bounds for DTAM (`arXiv:2411.08284`).

## Main declarations

* **Euclidean calculus & spectrum**: `EuclideanSpace.{coordGrad,coordGrad_def,coordGrad_apply,
  inner_coordGrad_eq_fderiv,coordHessian,coordHessian_def,coordHessian_apply,
  isHermitian_coordHessian,inner_toEuclideanLin_coordHessian}`, `Matrix.{maxSymmEigenval,
  maxSymmEigenval_def,inner_toEuclideanLin_le_maxSymmEigenval,isGreatest_sphere_rayleigh,
  maxSymmEigenval_eq_sSup_sphere,maxSymmEigenval_nonneg,continuousOn_maxSymmEigenval}`.
* **Domains & generalized means**: `Convex.{boxDomain,boxDomain_def,mem_boxDomain_iff,
  isOpen_boxDomain,convex_boxDomain,unitCube,unitCube_def,mem_unitCube_iff,zero_mem_unitCube,
  isCompact_unitCube,convex_unitCube,unitCube_subset_boxDomain,genMean,genMean_def,genMean_mem,
  apply_genMean_eq,genMean_eq_of_apply_eq,centeredGenMean,centeredGenMean_def,
  centeredGenMean_zero}`.
* **Repaired Lemma 2.5**: `Convex.{deriv_pos_of_convexOn_strictMonoOn,deriv_psi_pos,deriv_phi_pos,
  deriv_deriv_phi_pos,phi_pos,psi_genMean_pos,contDiffOn_genMean,contDiffOn_centeredGenMean,
  genMean_lt_genMean_of_le_of_ne,strictMonoOn_genMean_coord,
  centeredGenMean_lt_centeredGenMean_of_le_of_ne,strictMonoOn_centeredGenMean_coord,
  convexOn_genMean,convexOn_centeredGenMean,genMean_convex_strictMono_contDiff}`.
* **Example 2.6**: `Convex.{genMean_exp_eq,genMean_exp_regularity,genMean_shiftedPower_eq,
  genMean_shiftedPower_regularity,delta11,delta11_def,delta12,delta12_def,
  genMean_delta11_delta12_eq,genMean_delta11_delta12_regularity}`.
* **Selection-ratio & Taylor bounds**: `Convex.{minCoordDerivZero,minCoordDerivZero_def,
  maxCubeHessianEigenval,maxCubeHessianEigenval_def,dtamSelectionRatio,dtamSelectionRatio_def,
  minCoordDerivZero_pos,minCoordDerivZero_le_norm_coordGrad,maxCubeHessianEigenval_nonneg,
  dtamSelectionRatio_pos,dtamSelectionRatio_le_one,dtamSelectionRatio_lt_one_iff,
  dtamSelectionRatio_lt_one,centeredGenMean_le_taylor,minCoordDerivZero_mul_norm_le_sum,
  minCoordDerivZero_mul_sum_le_centeredGenMean,dtamSelectionRatio_le_norm_of_ge}`.

## Source correspondence & errata

Anchored to `SZZH_IOP_2024aXr.tex`.
* `\label{lem-GM-fun}` omits $\forall z \in \Lambda^k,\; \sum_i \theta_i \phi_i(z_i) \in
  \Psi(\Lambda)$ needed on bounded/half-bounded $\Lambda$ (e.g. $\Lambda = (-1, 2)$, $\Psi = \phi_i
  = \exp$, $\theta_i = e^2$); we include this explicit hypothesis.
* `\label{lem-rp_Omg_qk}` claims $g(\gamma) < 1$ unconditionally, failing at
  $k = 1, \gamma = 1, \Psi = \phi_1 = \exp, \theta_1 = 1$ ($g(1) = 1$); we prove $g(\gamma) \le 1$
  and characterize $g(\gamma) < 1$ via `dtamSelectionRatio_lt_one_iff`.
-/

public section

namespace Papers.arxiv_2411_08284

open Matrix

open Filter Set
open scoped Topology ContDiff Matrix

namespace EuclideanSpace
/-- Coordinate gradient of `f : EuclideanSpace ℝ (Fin k) → ℝ` at `z`. -/
noncomputable def coordGrad {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (z : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i ↦ fderiv ℝ f z (EuclideanSpace.single i 1)
theorem coordGrad_def {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    coordGrad f z = WithLp.toLp 2 fun i ↦ fderiv ℝ f z (EuclideanSpace.single i 1) := by rfl
@[simp, grind =] theorem coordGrad_apply {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    coordGrad f z i = fderiv ℝ f z (EuclideanSpace.single i 1) := by rfl
private lemma sum_smul_single {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    ∑ i : Fin k, v i • EuclideanSpace.single i (1 : ℝ) = v := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- The Euclidean inner product with `coordGrad f z` reproduces `fderiv ℝ f z`. -/
theorem inner_coordGrad_eq_fderiv {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (z v : EuclideanSpace ℝ (Fin k)) : inner ℝ (coordGrad f z) v = fderiv ℝ f z v := by
  conv_rhs => rw [← sum_smul_single v]
  rw [map_sum]; simp [PiLp.inner_apply, coordGrad_apply]
/-- Coordinate Hessian matrix of `f : EuclideanSpace ℝ (Fin k) → ℝ` at `z`. -/
noncomputable def coordHessian {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (z : EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦
  fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1)
theorem coordHessian_def {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    coordHessian f z = Matrix.of fun i j ↦ fderiv ℝ
      (fun w ↦ fderiv ℝ f w (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1) := by rfl
@[simp, grind =] theorem coordHessian_apply {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (i j : Fin k) : coordHessian f z i j =
      fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1) :=
  by rfl
theorem coordHessian_eq_sndFDeriv {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℝ}
    {z : EuclideanSpace ℝ (Fin k)} (hf : ContDiffAt ℝ 2 f z) (i j : Fin k) : coordHessian f z i j =
    fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hdf := (hf.fderiv_right (le_rfl : (1 + 1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
  let ev : (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  have hcomp : HasFDerivAt (fun w ↦ fderiv ℝ f w (EuclideanSpace.single j 1))
      (ev.comp (fderiv ℝ (fderiv ℝ f) z)) z := ev.hasFDerivAt.comp z hdf.hasFDerivAt
  rw [coordHessian_apply, hcomp.fderiv]; rfl

/-- For any function $f$ that is $C^2$ at $z$, `coordHessian f z` is symmetric (`IsHermitian`). -/
theorem isHermitian_coordHessian {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℝ}
    {z : EuclideanSpace ℝ (Fin k)} (hf : ContDiffAt ℝ 2 f z) : (coordHessian f z).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, coordHessian_eq_sndFDeriv hf]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- For $C^2$ functions at $z$, the quadratic form of `coordHessian f z` equals
`fderiv ℝ (fderiv ℝ f) z u v`. -/
theorem inner_toEuclideanLin_coordHessian {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℝ}
    {z : EuclideanSpace ℝ (Fin k)} (hf : ContDiffAt ℝ 2 f z) (u v : EuclideanSpace ℝ (Fin k)) :
    inner ℝ u ((coordHessian f z).toEuclideanLin v) = fderiv ℝ (fderiv ℝ f) z u v := by
  conv_rhs => rw [← sum_smul_single u, ← sum_smul_single v]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, coordHessian_eq_sndFDeriv hf, map_sum, FunLike.coe_sum,
    Finset.sum_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end EuclideanSpace

namespace Matrix
/-- Largest real eigenvalue of a symmetric (`IsHermitian`) $k \times k$ real matrix, defaulting to
$0$ when $k = 0$ or not Hermitian. -/
noncomputable def maxSymmEigenval {k : ℕ} (H : Matrix (Fin k) (Fin k) ℝ) : ℝ := by
  classical exact if h : Nonempty (Fin k) ∧ H.IsHermitian then
    Finset.univ.sup' (@Finset.univ_nonempty _ _ h.1) h.2.eigenvalues else 0
theorem maxSymmEigenval_def {k : ℕ} (H : Matrix (Fin k) (Fin k) ℝ) :
    maxSymmEigenval H = by
      classical exact if h : Nonempty (Fin k) ∧ H.IsHermitian then
        Finset.univ.sup' (@Finset.univ_nonempty _ _ h.1) h.2.eigenvalues else 0 := by rfl
private lemma maxSymmEigenval_eq_sup' {k : ℕ} (hne : Nonempty (Fin k))
    {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsHermitian) :
    maxSymmEigenval H = Finset.univ.sup' (@Finset.univ_nonempty _ _ hne) hH.eigenvalues := by
  classical exact dite_eq_left_of_eq_true (eq_true (⟨hne, hH⟩ : Nonempty (Fin k) ∧ H.IsHermitian))
private lemma toEuclideanLin_eigenvectorBasis {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.IsHermitian) (i : Fin k) :
    H.toEuclideanLin (hH.eigenvectorBasis i) = (hH.eigenvalues i) • (hH.eigenvectorBasis i) := by
  ext j; simpa [Matrix.toLpLin_apply] using congr_fun (hH.mulVec_eigenvectorBasis i) j
private lemma inner_toEuclideanLin_eq_sum_eigenvalues {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.IsHermitian) (v : EuclideanSpace ℝ (Fin k)) : inner ℝ v (H.toEuclideanLin v) =
      ∑ i : Fin k, hH.eigenvalues i * (inner ℝ (hH.eigenvectorBasis i) v) ^ 2 := by
  conv_lhs => rw [← hH.eigenvectorBasis.sum_repr' v]
  rw [map_sum, inner_sum]; simp only [map_smul, toEuclideanLin_eigenvectorBasis hH, sum_inner,
    inner_smul_left, inner_smul_right, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 i, one_pow]; ring
  · intro j _ hji; rw [hH.eigenvectorBasis.orthonormal.2 hji]; ring
  · intro hi; exact absurd (Finset.mem_univ i) hi
private lemma sum_sq_inner_eigenvectorBasis {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.IsHermitian) (v : EuclideanSpace ℝ (Fin k)) :
    ∑ i : Fin k, (inner ℝ (hH.eigenvectorBasis i) v) ^ 2 = ‖v‖ ^ 2 := by
  rw [← hH.eigenvectorBasis.repr.norm_map v, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [hH.eigenvectorBasis.repr_apply_apply]
/-- Quadratic upper bound $v^\top H v \le \lambda_{\max}(H) \|v\|_2^2$ for Hermitian $H$
($1 \le k$). -/
theorem inner_toEuclideanLin_le_maxSymmEigenval {k : ℕ} (hk : 1 ≤ k)
    {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsHermitian) (v : EuclideanSpace ℝ (Fin k)) :
    inner ℝ v (H.toEuclideanLin v) ≤ maxSymmEigenval H * ‖v‖ ^ 2 := by
  rw [inner_toEuclideanLin_eq_sum_eigenvalues hH v, ← sum_sq_inner_eigenvectorBasis hH v,
    Finset.mul_sum, maxSymmEigenval_eq_sup' ⟨⟨0, hk⟩⟩ hH]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)

/-- For $1 \le k$ and Hermitian $H$, `maxSymmEigenval H` is the greatest Rayleigh quotient
on the unit sphere. -/
theorem isGreatest_sphere_rayleigh {k : ℕ} (hk : 1 ≤ k) {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.IsHermitian) : IsGreatest ((fun u : EuclideanSpace ℝ (Fin k) ↦
      inner ℝ u (H.toEuclideanLin u)) '' Metric.sphere 0 1) (maxSymmEigenval H) := by
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rcases Finset.exists_mem_eq_sup' (@Finset.univ_nonempty _ _ hne) hH.eigenvalues with ⟨i₀, _, hi₀⟩
  refine ⟨⟨hH.eigenvectorBasis i₀, by simp [hH.eigenvectorBasis.orthonormal.1 i₀], ?_⟩, ?_⟩
  · dsimp only; rw [toEuclideanLin_eigenvectorBasis hH i₀, inner_smul_right,
      real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 i₀,
      maxSymmEigenval_eq_sup' hne hH, hi₀]; ring
  · rintro _ ⟨u, hu, rfl⟩; simpa [(by simpa using hu : ‖u‖ = 1)] using
      inner_toEuclideanLin_le_maxSymmEigenval hk hH u

/-- Rayleigh-quotient characterization of `maxSymmEigenval H` over the unit sphere ($1 \le k$). -/
theorem maxSymmEigenval_eq_sSup_sphere {k : ℕ} (hk : 1 ≤ k) {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.IsHermitian) : maxSymmEigenval H = sSup ((fun u : EuclideanSpace ℝ (Fin k) ↦
      inner ℝ u (H.toEuclideanLin u)) '' Metric.sphere 0 1) :=
  (isGreatest_sphere_rayleigh hk hH).csSup_eq.symm
/-- Nonnegativity of `maxSymmEigenval H` whenever the quadratic form of `H` is nonnegative. -/
theorem maxSymmEigenval_nonneg {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hpsd : ∀ v : EuclideanSpace ℝ (Fin k), 0 ≤ inner ℝ v (H.toEuclideanLin v)) :
    0 ≤ maxSymmEigenval H := by
  classical
  by_cases h : Nonempty (Fin k) ∧ H.IsHermitian
  · rcases h with ⟨⟨i₀⟩, hH⟩; rcases (isGreatest_sphere_rayleigh (Nat.one_le_iff_ne_zero.mpr
      (Nat.ne_of_gt i₀.pos)) hH).1 with ⟨u, _, hu_eq⟩; rw [← hu_eq]; exact hpsd u
  · rw [maxSymmEigenval, dite_eq_right_of_eq_false (eq_false h)]
private lemma abs_inner_toEuclideanLin_sub_le {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ)
    {M : ℝ} (hM_nn : 0 ≤ M) (hAB : ∀ i j : Fin k, |A i j - B i j| ≤ M)
    {u : EuclideanSpace ℝ (Fin k)} (hu : ‖u‖ = 1) :
    |inner ℝ u (A.toEuclideanLin u) - inner ℝ u (B.toEuclideanLin u)| ≤ (k : ℝ) ^ 2 * M := by
  have hsub : inner ℝ u (A.toEuclideanLin u) - inner ℝ u (B.toEuclideanLin u) =
      ∑ i : Fin k, ∑ j : Fin k, u i * (A i j - B i j) * u j := by
    rw [← inner_sub_right, ← LinearMap.sub_apply, ← map_sub]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.sub_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub]; refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦
    Finset.abs_sum_le_sum_abs _ _).trans ?_)
  calc ∑ i : Fin k, ∑ j : Fin k, |u i * (A i j - B i j) * u j| ≤ ∑ _i : Fin k, ∑ _j : Fin k, M :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          have hui : |u i| ≤ 1 := by simpa [hu] using PiLp.norm_apply_le u i
          have huj : |u j| ≤ 1 := by simpa [hu] using PiLp.norm_apply_le u j
          rw [abs_mul, abs_mul]; simpa using mul_le_mul (mul_le_mul hui (hAB i j) (abs_nonneg _)
            zero_le_one) huj (abs_nonneg _) (by linarith)
    _ = (k : ℝ) ^ 2 * M := by simp [sq, mul_assoc]

/-- Continuity of `Matrix.maxSymmEigenval` on the subspace of symmetric (`IsHermitian`) matrices. -/
theorem continuousOn_maxSymmEigenval (k : ℕ) : ContinuousOn (Matrix.maxSymmEigenval (k := k))
    {H : Matrix (Fin k) (Fin k) ℝ | H.IsHermitian} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact continuousOn_const.congr fun H _ ↦ by
      classical exact dite_eq_right_of_eq_false (eq_false fun ⟨⟨i⟩, _⟩ ↦ Fin.elim0 i)
  · intro H₁ hH₁; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
    let δ := ε / ((k : ℝ) ^ 2 + 1); have hδ : 0 < δ := by positivity
    let U : Set (Matrix (Fin k) (Fin k) ℝ) := ⋂ i, ⋂ j, {H | |H i j - H₁ i j| < δ}
    have hU : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_lt (((continuous_apply j).comp (continuous_apply i) :
        Continuous (fun H : Matrix (Fin k) (Fin k) ℝ ↦ H i j)).sub continuous_const).abs
        continuous_const
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds (by simp [U, hδ])), self_mem_nhdsWithin]
      with H₂ hU2 hH₂
    have he : ∀ i j, |H₂ i j - H₁ i j| ≤ δ :=
      fun i j ↦ (Set.mem_iInter.mp (Set.mem_iInter.mp hU2 i) j : |H₂ i j - H₁ i j| < δ).le
    have hle : ∀ A B : Matrix (Fin k) (Fin k) ℝ, A.IsHermitian → B.IsHermitian →
        (∀ i j, |A i j - B i j| ≤ δ) → maxSymmEigenval A - maxSymmEigenval B ≤ (k : ℝ) ^ 2 * δ :=
      fun A B hA hB hAB ↦ by
        rcases (isGreatest_sphere_rayleigh hk hA).1 with ⟨u, hu, _⟩
        linarith [(isGreatest_sphere_rayleigh hk hB).2 ⟨u, hu, rfl⟩,
          (le_abs_self _).trans (abs_inner_toEuclideanLin_sub_le A B hδ.le hAB (by simpa using hu))]
    have hdist : dist (maxSymmEigenval H₂) (maxSymmEigenval H₁) ≤ (k : ℝ) ^ 2 * δ := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hle H₁ H₂ hH₁ hH₂ fun i j ↦ abs_sub_comm (H₁ i j) (H₂ i j) ▸ he i j],
        hle H₂ H₁ hH₂ hH₁ he⟩
    calc dist (maxSymmEigenval H₂) (maxSymmEigenval H₁) ≤ (k : ℝ) ^ 2 * δ := hdist
      _ < ((k : ℝ) ^ 2 + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε := mul_div_cancel₀ ε (by positivity)

end Matrix

namespace Convex

/-! ### 1. Box Domain, Unit Cube, Generalized Mean, and Centered Generalized Mean -/
/-- Product box domain $\Lambda^k \subseteq \mathbb{R}^k$ in `EuclideanSpace ℝ (Fin k)`. -/
def boxDomain (Λ : Set ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) := {z | ∀ i : Fin k, z i ∈ Λ}
theorem boxDomain_def (Λ : Set ℝ) (k : ℕ) : boxDomain Λ k = {z | ∀ i : Fin k, z i ∈ Λ} := by rfl
@[simp, grind =] theorem mem_boxDomain_iff {Λ : Set ℝ} {k : ℕ} {z : EuclideanSpace ℝ (Fin k)} :
    z ∈ boxDomain Λ k ↔ ∀ i : Fin k, z i ∈ Λ := by rfl

/-- `boxDomain Λ k` is open whenever `Λ` is open. -/
theorem isOpen_boxDomain {Λ : Set ℝ} {k : ℕ} (hΛ : IsOpen Λ) : IsOpen (boxDomain Λ k) := by
  rw [show boxDomain Λ k = ⋂ i : Fin k, (fun z : EuclideanSpace ℝ (Fin k) ↦ z i) ⁻¹' Λ by
    ext z; simp]
  exact isOpen_iInter_of_finite fun i ↦ hΛ.preimage (PiLp.continuous_apply 2 _ i)
/-- `boxDomain Λ k` is convex whenever `Λ` is convex. -/
theorem convex_boxDomain {Λ : Set ℝ} {k : ℕ} (hΛ : Convex ℝ Λ) : Convex ℝ (boxDomain Λ k) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ hΛ (hx i) (hy i) ha hb hab

/-- Closed Euclidean unit hypercube $[0, 1]^k \subseteq \mathbb{R}^k$. -/
def unitCube (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) := boxDomain (Set.Icc 0 1) k
theorem unitCube_def (k : ℕ) : unitCube k = boxDomain (Set.Icc 0 1) k := by rfl
@[simp, grind =] theorem mem_unitCube_iff {k : ℕ} {z : EuclideanSpace ℝ (Fin k)} :
    z ∈ unitCube k ↔ ∀ i : Fin k, z i ∈ Set.Icc (0 : ℝ) 1 := by rfl
/-- The origin belongs to `unitCube k`. -/
theorem zero_mem_unitCube (k : ℕ) : (0 : EuclideanSpace ℝ (Fin k)) ∈ unitCube k :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- `unitCube k` is compact in `EuclideanSpace ℝ (Fin k)`. -/
theorem isCompact_unitCube (k : ℕ) : IsCompact (unitCube k) :=
  Metric.isCompact_of_isClosed_isBounded
    (by rw [show unitCube k = ⋂ i : Fin k, (fun z : EuclideanSpace ℝ (Fin k) ↦ z i) ⁻¹'
          Set.Icc 0 1 by ext; simp]
        exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i))
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨Real.sqrt k, fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; refine Real.le_sqrt_of_sq_le ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      exact (Finset.sum_le_sum fun i _ ↦ by nlinarith [(hz i).1, (hz i).2]).trans
        (le_of_eq (by simp : (∑ _i : Fin k, (1 : ℝ)) = k))⟩)

/-- `unitCube k` is convex. -/
theorem convex_unitCube (k : ℕ) : Convex ℝ (unitCube k) := convex_boxDomain (convex_Icc 0 1)
/-- Monotonicity of inclusion `[0, 1]^k ⊆ Λ^k` when `[0, 1] ⊆ Λ`. -/
theorem unitCube_subset_boxDomain {Λ : Set ℝ} {k : ℕ} (hΛ : Set.Icc (0 : ℝ) 1 ⊆ Λ) :
    unitCube k ⊆ boxDomain Λ k := fun _ hz i ↦ hΛ (hz i)

/-- Generalized mean $\Gamma_\theta(z) = \Psi^{-1}(\sum_{i=1}^k \theta_i \phi_i(z_i))$
on $\Lambda$. -/
noncomputable def genMean (Λ : Set ℝ) {k : ℕ} (θ : Fin k → ℝ) (Ψ : ℝ → ℝ) (φ : Fin k → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin k)) : ℝ := Function.invFunOn Ψ Λ (∑ i : Fin k, θ i * φ i (z i))
theorem genMean_def (Λ : Set ℝ) {k : ℕ} (θ : Fin k → ℝ) (Ψ : ℝ → ℝ) (φ : Fin k → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin k)) :
    genMean Λ θ Ψ φ z = Function.invFunOn Ψ Λ (∑ i : Fin k, θ i * φ i (z i)) := by rfl

/-- When the weighted sum lies in `Ψ '' Λ`, `genMean Λ θ Ψ φ z` belongs to `Λ`. -/
theorem genMean_mem {Λ : Set ℝ} {k : ℕ} {θ : Fin k → ℝ} {Ψ : ℝ → ℝ} {φ : Fin k → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin k)} (h : (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) :
    genMean Λ θ Ψ φ z ∈ Λ := Function.invFunOn_mem h
/-- Right-inverse identity $\Psi(\Gamma_\theta(z)) = \sum_i \theta_i \phi_i(z_i)$. -/
theorem apply_genMean_eq {Λ : Set ℝ} {k : ℕ} {θ : Fin k → ℝ} {Ψ : ℝ → ℝ} {φ : Fin k → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin k)} (h : (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) :
    Ψ (genMean Λ θ Ψ φ z) = ∑ i : Fin k, θ i * φ i (z i) := Function.invFunOn_eq h
/-- Unique characterization of `genMean Λ θ Ψ φ z` when `Ψ` is strictly increasing on `Λ`. -/
theorem genMean_eq_of_apply_eq {Λ : Set ℝ} {k : ℕ} {θ : Fin k → ℝ} {Ψ : ℝ → ℝ}
    {φ : Fin k → ℝ → ℝ} {z : EuclideanSpace ℝ (Fin k)} (hΨ : StrictMonoOn Ψ Λ) {w : ℝ}
    (hw : w ∈ Λ) (heq : Ψ w = ∑ i : Fin k, θ i * φ i (z i)) : genMean Λ θ Ψ φ z = w :=
  hΨ.injOn (genMean_mem ⟨w, hw, heq⟩) hw ((apply_genMean_eq ⟨w, hw, heq⟩).trans heq.symm)
/-- Centered generalized mean function $f(z) = \Gamma_\theta(z) - \Gamma_\theta(0)$. -/
noncomputable def centeredGenMean (Λ : Set ℝ) {k : ℕ} (θ : Fin k → ℝ) (Ψ : ℝ → ℝ)
    (φ : Fin k → ℝ → ℝ) (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  genMean Λ θ Ψ φ z - genMean Λ θ Ψ φ 0
theorem centeredGenMean_def (Λ : Set ℝ) {k : ℕ} (θ : Fin k → ℝ) (Ψ : ℝ → ℝ) (φ : Fin k → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin k)) :
    centeredGenMean Λ θ Ψ φ z = genMean Λ θ Ψ φ z - genMean Λ θ Ψ φ 0 := by rfl
@[simp, grind =] theorem centeredGenMean_zero (Λ : Set ℝ) {k : ℕ} (θ : Fin k → ℝ) (Ψ : ℝ → ℝ)
    (φ : Fin k → ℝ → ℝ) : centeredGenMean Λ θ Ψ φ 0 = 0 := sub_self _

/-! ### 2. Smoothness, Strict Monotonicity, and Convexity of Generalized Means -/
private lemma differentiableAt_deriv_of_contDiffAt {g : ℝ → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ 2 g t) : DifferentiableAt ℝ (deriv g) t :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t
    (hg.fderiv_right (le_rfl : (1 + 1 : ℕ∞ω) ≤ 2))).differentiableAt one_ne_zero

/-- Any convex, strictly increasing, differentiable function on an open convex set in `ℝ` has
strictly positive derivative everywhere on that set. -/
theorem deriv_pos_of_convexOn_strictMonoOn {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ Λ)
    {g : ℝ → ℝ} (hg_mono : StrictMonoOn g Λ) (hg_diff : DifferentiableOn ℝ g Λ)
    (hg_conv : ConvexOn ℝ Λ g) {t : ℝ} (ht : t ∈ Λ) : 0 < deriv g t := by
  by_contra hle; push Not at hle; rcases Metric.isOpen_iff.mp hΛ_open t ht with ⟨ε, hε, hball⟩
  let t₁ : ℝ := t - ε / 2; have ht₁_lt : t₁ < t := by dsimp [t₁]; linarith
  have ht₁_mem : t₁ ∈ Λ := hball (by
    rw [Metric.mem_ball, Real.dist_eq]; dsimp [t₁]; rw [abs_of_neg (by linarith)]; linarith)
  have hIcc_sub : Set.Icc t₁ t ⊆ Λ := by
    rw [← segment_eq_Icc ht₁_lt.le]; exact hΛ_conv.segment_subset ht₁_mem ht
  have hdiff_at : ∀ x ∈ Λ, DifferentiableAt ℝ g x :=
    fun x hx ↦ (hg_diff x hx).differentiableAt (hΛ_open.mem_nhds hx)
  exact not_lt_of_ge (antitoneOn_of_deriv_nonpos (convex_Icc t₁ t) (hg_diff.continuousOn.mono
    hIcc_sub) (fun x hx ↦ (hdiff_at x (hIcc_sub (interior_subset hx))).differentiableWithinAt)
    (fun x hx ↦ ((hg_conv.monotoneOn_deriv hdiff_at) (hIcc_sub (interior_subset hx)) ht
      (interior_subset hx).2).trans hle) ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt.le)
    (hg_mono ht₁_mem ht ht₁_lt)
theorem deriv_deriv_nonneg_of_convexOn {Λ : Set ℝ} (hΛ_open : IsOpen Λ) {g : ℝ → ℝ}
    (hg_diff : ContDiffOn ℝ 2 g Λ) (hg_conv : ConvexOn ℝ Λ g) {t : ℝ} (ht : t ∈ Λ) :
    0 ≤ deriv (deriv g) t := by
  rw [← derivWithin_of_isOpen hΛ_open ht]
  exact (hg_conv.monotoneOn_deriv fun x hx ↦ ((hg_diff x hx).contDiffAt
    (hΛ_open.mem_nhds hx)).differentiableAt two_ne_zero).derivWithin_nonneg
/-- Strict positivity `0 < deriv Ψ t` on `Λ`. -/
theorem deriv_psi_pos {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ Λ) {Ψ : ℝ → ℝ}
    (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv : ConvexOn ℝ Λ Ψ)
    {t : ℝ} (ht : t ∈ Λ) : 0 < deriv Ψ t := deriv_pos_of_convexOn_strictMonoOn hΛ_open hΛ_conv
  hΨ_mono (hΨ_diff.differentiableOn two_ne_zero) hΨ_conv ht
/-- Strict positivity `0 < deriv (φ i) t` on `Λ`. -/
theorem deriv_phi_pos {k : ℕ} {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ Λ)
    {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ)
    (hφ_diff : ∀ i : Fin k, ContDiffOn ℝ 2 (φ i) Λ)
    (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i)) (i : Fin k) {t : ℝ} (ht : t ∈ Λ) :
    0 < deriv (φ i) t := deriv_pos_of_convexOn_strictMonoOn hΛ_open hΛ_conv (hφ_mono i)
  ((hφ_diff i).differentiableOn two_ne_zero) (hφ_conv i).convexOn ht
/-- Strict positivity `0 < deriv (deriv (φ i)) t` on `Λ` under the curvature condition `hτ`. -/
theorem deriv_deriv_phi_pos {k : ℕ} {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ Λ)
    {Ψ : ℝ → ℝ} {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ)
    (hφ_diff : ∀ i : Fin k, ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ
    (φ i)) (hτ : ∃ τ : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧ (∀ i, ∀ t
    ∈ Λ, (deriv (φ i) t) ^ 2 ≤ τVec i * φ i t * deriv (deriv (φ i)) t) ∧ (∀ t ∈ Λ, τ * Ψ t * deriv
    (deriv Ψ) t ≤ (deriv Ψ t) ^ 2)) (i : Fin k) {t : ℝ} (ht : t ∈ Λ) :
    0 < deriv (deriv (φ i)) t := by
  rcases hτ with ⟨_, τVec, _, _, hφ_ineq, _⟩
  have hsq : 0 < (deriv (φ i) t) ^ 2 :=
    sq_pos_of_pos (deriv_phi_pos hΛ_open hΛ_conv hφ_mono hφ_diff hφ_conv i ht)
  exact lt_of_le_of_ne (deriv_deriv_nonneg_of_convexOn hΛ_open (hφ_diff i) (hφ_conv i).convexOn ht)
    fun h0 ↦ by have hi := hφ_ineq i t ht; rw [← h0, mul_zero] at hi; linarith
/-- Automatic positivity `0 < φ i t` on `Λ` under the curvature condition `hτ`. -/
theorem phi_pos {k : ℕ} {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ Λ) {Ψ : ℝ → ℝ}
    {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀ i : Fin k,
    ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i)) (hτ : ∃ τ : ℝ, ∃
    τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧ (∀ i, ∀ t ∈ Λ, (deriv (φ i) t) ^ 2 ≤
    τVec i * φ i t * deriv (deriv (φ i)) t) ∧ (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤ (deriv Ψ t)
    ^ 2)) (i : Fin k) {t : ℝ} (ht : t ∈ Λ) : 0 < φ i t := by
  rcases hτ with ⟨_, τVec, hτ_pos, _, hφ_ineq, _⟩
  have hprod := (sq_pos_of_pos (deriv_phi_pos hΛ_open hΛ_conv hφ_mono hφ_diff hφ_conv i
    ht)).trans_le (hφ_ineq i t ht)
  have hτd2 := mul_pos (hτ_pos i) (deriv_deriv_phi_pos hΛ_open hΛ_conv hφ_mono hφ_diff hφ_conv
    ⟨_, τVec, hτ_pos, ‹_›, hφ_ineq, ‹_›⟩ i ht); nlinarith
/-- Strict positivity `0 < Ψ (genMean Λ θ Ψ φ z)` for `z ∈ boxDomain Λ k` when `1 ≤ k`. -/
theorem psi_genMean_pos {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ
    Λ) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i) {Ψ : ℝ → ℝ} {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i
    : Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀ i : Fin k, ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀ i
    : Fin k, StrictConvexOn ℝ Λ (φ i)) (hτ : ∃ τ : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀
    i, τVec i ≤ τ) ∧ (∀ i, ∀ t ∈ Λ, (deriv (φ i) t) ^ 2 ≤ τVec i * φ i t * deriv (deriv (φ i)) t)
    ∧ (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤ (deriv Ψ t) ^ 2)) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i
    : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) {z : EuclideanSpace ℝ (Fin k)} (hz : z ∈ boxDomain Λ k) :
    0 < Ψ (genMean Λ θ Ψ φ z) := by
  rw [apply_genMean_eq (hrange z hz)]
  exact Finset.sum_pos (fun i _ ↦
    mul_pos (hθ i) (phi_pos hΛ_open hΛ_conv hφ_mono hφ_diff hφ_conv hτ i (hz i)))
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
/-- Twice continuous differentiability (`ContDiffOn ℝ 2`) of `genMean Λ θ Ψ φ`
on `boxDomain Λ k`. -/
theorem contDiffOn_genMean {k : ℕ} {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ Λ)
    {θ : Fin k → ℝ} {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ)
    (hΨ_conv : ConvexOn ℝ Λ Ψ) {φ : Fin k → ℝ → ℝ} (hφ_diff : ∀ i : Fin k, ContDiffOn ℝ 2 (φ i) Λ)
    (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) :
    ContDiffOn ℝ 2 (genMean Λ θ Ψ φ) (boxDomain Λ k) := fun z hz ↦ by
  let S : EuclideanSpace ℝ (Fin k) → ℝ := fun y ↦ ∑ i : Fin k, θ i * φ i (y i)
  have hS_cd : ContDiffAt ℝ 2 S z := ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul
    (((hφ_diff i).contDiffAt (hΛ_open.mem_nhds (hz i))).comp z
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff.contDiffAt)
  let w := genMean Λ θ Ψ φ z; have hw : w ∈ Λ := genMean_mem (hrange z hz)
  have hΨw : Ψ w = S z := apply_genMean_eq (hrange z hz)
  have hΨ_at : ContDiffAt ℝ 2 Ψ w := hΨ_diff.contDiffAt (hΛ_open.mem_nhds hw)
  have hf' := (hΨ_at.differentiableAt two_ne_zero).hasDerivAt.hasFDerivAt_equiv
    (deriv_psi_pos hΛ_open hΛ_conv hΨ_mono hΨ_diff hΨ_conv hw).ne'
  have hinv_cd := hΨ_at.to_localInverse hf' two_ne_zero
  have hinv_eq : Function.invFunOn Ψ Λ =ᶠ[𝓝 (Ψ w)] hΨ_at.localInverse hf' two_ne_zero := by
    filter_upwards [hinv_cd.continuousAt.eventually
      (by rw [hΨ_at.localInverse_apply_image hf' two_ne_zero]; exact hΛ_open.mem_nhds hw),
      (hΨ_at.hasStrictFDerivAt hf' two_ne_zero).eventually_right_inverse] with y hy hy_eq
    exact hΨ_mono.injOn (Function.invFunOn_mem ⟨_, hy, hy_eq⟩) hy
      ((Function.invFunOn_eq ⟨_, hy, hy_eq⟩).trans hy_eq.symm)
  exact ((by rw [← hΨw]; exact hinv_cd.congr_of_eventuallyEq hinv_eq :
    ContDiffAt ℝ 2 (Function.invFunOn Ψ Λ) (S z)).comp z hS_cd).contDiffWithinAt
/-- Twice continuous differentiability (`ContDiffOn ℝ 2`) of `centeredGenMean Λ θ Ψ φ`. -/
theorem contDiffOn_centeredGenMean {k : ℕ} {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ
    Λ) {θ : Fin k → ℝ} {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ)
    (hΨ_conv : ConvexOn ℝ Λ Ψ) {φ : Fin k → ℝ → ℝ} (hφ_diff : ∀ i : Fin k, ContDiffOn ℝ 2 (φ i) Λ)
    (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) :
    ContDiffOn ℝ 2 (centeredGenMean Λ θ Ψ φ) (boxDomain Λ k) :=
  (contDiffOn_genMean hΛ_open hΛ_conv hΨ_mono hΨ_diff hΨ_conv hφ_diff hrange).sub contDiffOn_const
/-- Strict vector-order monotonicity of `genMean` on `boxDomain Λ k`. -/
theorem genMean_lt_genMean_of_le_of_ne {k : ℕ} {Λ : Set ℝ} {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ
    i) {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k,
    StrictMonoOn (φ i) Λ) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ)
    {z₁ z₂ : EuclideanSpace ℝ (Fin k)} (hz₁ : z₁ ∈ boxDomain Λ k) (hz₂ : z₂ ∈ boxDomain Λ k)
    (hle : ∀ i : Fin k, z₁ i ≤ z₂ i) (hne : z₁ ≠ z₂) : genMean Λ θ Ψ φ z₁ < genMean Λ θ Ψ φ z₂ := by
  have hex : ∃ i₀ : Fin k, z₁ i₀ < z₂ i₀ := by
    by_contra hall; push Not at hall; exact hne (by ext i; exact le_antisymm (hle i) (hall i))
  rcases hex with ⟨i₀, hi₀⟩
  have hsum_lt : ∑ i : Fin k, θ i * φ i (z₁ i) < ∑ i : Fin k, θ i * φ i (z₂ i) :=
    Finset.sum_lt_sum (fun i _ ↦
      mul_le_mul_of_nonneg_left ((hφ_mono i).monotoneOn (hz₁ i) (hz₂ i) (hle i)) (hθ i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hφ_mono i₀ (hz₁ i₀) (hz₂ i₀) hi₀) (hθ i₀)⟩
  rw [← apply_genMean_eq (hrange z₁ hz₁), ← apply_genMean_eq (hrange z₂ hz₂)] at hsum_lt
  by_contra hnot; push Not at hnot
  exact not_le_of_gt hsum_lt
    (hΨ_mono.monotoneOn (genMean_mem (hrange z₂ hz₂)) (genMean_mem (hrange z₁ hz₁)) hnot)
/-- Strict monotonicity of `genMean` in each individual coordinate on `Λ`. -/
theorem strictMonoOn_genMean_coord {k : ℕ} {Λ : Set ℝ} {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i)
    {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k,
    StrictMonoOn (φ i) Λ) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ)
    {z : EuclideanSpace ℝ (Fin k)} (hz : z ∈ boxDomain Λ k) (i : Fin k) :
    StrictMonoOn (fun t : ℝ ↦ genMean Λ θ Ψ φ (z + (t - z i) • EuclideanSpace.single i 1)) Λ :=
  fun t₁ ht₁ t₂ ht₂ hlt ↦ by
    let z₁ := z + (t₁ - z i) • EuclideanSpace.single i (1 : ℝ)
    let z₂ := z + (t₂ - z i) • EuclideanSpace.single i (1 : ℝ)
    have hz₁ : z₁ ∈ boxDomain Λ k := fun j ↦ by
      by_cases hji : j = i; · subst hji; simpa [z₁] using ht₁
      · simpa [z₁, hji] using hz j
    have hz₂ : z₂ ∈ boxDomain Λ k := fun j ↦ by
      by_cases hji : j = i; · subst hji; simpa [z₂] using ht₂
      · simpa [z₂, hji] using hz j
    refine genMean_lt_genMean_of_le_of_ne hθ hΨ_mono hφ_mono hrange hz₁ hz₂ (fun j ↦ ?_) ?_
    · dsimp only [z₁, z₂]; by_cases hji : j = i; · subst hji; simp [hlt.le]
      · simp [hji]
    · intro heq; have hval := congr_arg (fun w : EuclideanSpace ℝ (Fin k) ↦ w i) heq
      dsimp only [z₁, z₂] at hval; simp at hval; linarith
/-- Strict vector-order monotonicity of `centeredGenMean` on `boxDomain Λ k`. -/
theorem centeredGenMean_lt_centeredGenMean_of_le_of_ne {k : ℕ} {Λ : Set ℝ} {θ : Fin k → ℝ} (hθ : ∀
    i : Fin k, 0 < θ i) {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀
    i : Fin k, StrictMonoOn (φ i) Λ) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i))
    ∈ Ψ '' Λ) {z₁ z₂ : EuclideanSpace ℝ (Fin k)} (hz₁ : z₁ ∈ boxDomain Λ k) (hz₂ : z₂ ∈ boxDomain
    Λ k) (hle : ∀ i : Fin k, z₁ i ≤ z₂ i) (hne : z₁ ≠ z₂) : centeredGenMean Λ θ Ψ φ z₁ <
    centeredGenMean Λ θ Ψ φ z₂ :=
  sub_lt_sub_right (genMean_lt_genMean_of_le_of_ne hθ hΨ_mono hφ_mono hrange hz₁ hz₂ hle hne) _
/-- Strict coordinatewise monotonicity of `centeredGenMean` on `Λ`. -/
theorem strictMonoOn_centeredGenMean_coord {k : ℕ} {Λ : Set ℝ} {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0
    < θ i) {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k,
    StrictMonoOn (φ i) Λ) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ)
    {z : EuclideanSpace ℝ (Fin k)} (hz : z ∈ boxDomain Λ k) (i : Fin k) : StrictMonoOn (fun t : ℝ ↦
    centeredGenMean Λ θ Ψ φ (z + (t - z i) • EuclideanSpace.single i 1)) Λ :=
  fun _ ht₁ _ ht₂ hlt ↦ sub_lt_sub_right
    (strictMonoOn_genMean_coord hθ hΨ_mono hφ_mono hrange hz i ht₁ ht₂ hlt) _
private lemma convex_line_preimage {k : ℕ} {Λ : Set ℝ} (hΛ_conv : Convex ℝ Λ)
    (x v : EuclideanSpace ℝ (Fin k)) : Convex ℝ {t : ℝ | x + t • v ∈ boxDomain Λ k} :=
  fun t₁ ht₁ t₂ ht₂ c₁ c₂ hc₁ hc₂ hc i ↦ by
    have hlin : (x + (c₁ • t₁ + c₂ • t₂) • v) i = c₁ * (x + t₁ • v) i + c₂ * (x + t₂ • v) i := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc x i + (c₁ * t₁ + c₂ * t₂) * v i = (c₁ + c₂) * x i + (c₁ * t₁ + c₂ * t₂) * v i := by
            rw [hc, one_mul]
        _ = c₁ * (x i + t₁ * v i) + c₂ * (x i + t₂ * v i) := by ring
    rw [hlin]; exact hΛ_conv (ht₁ i) (ht₂ i) hc₁ hc₂ hc
/-- Convexity (`ConvexOn ℝ (boxDomain Λ k)`) of `genMean Λ θ Ψ φ` under the curvature condition
`hτ` and range inclusion `hrange`. -/
theorem convexOn_genMean {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ
    Λ) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i) {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ)
    (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv : ConvexOn ℝ Λ Ψ) {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i :
    Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀ i : Fin k, ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀ i :
    Fin k, StrictConvexOn ℝ Λ (φ i)) (hτ : ∃ τ : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i,
    τVec i ≤ τ) ∧ (∀ i, ∀ t ∈ Λ, (deriv (φ i) t) ^ 2 ≤ τVec i * φ i t * deriv (deriv (φ i)) t) ∧
    (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤ (deriv Ψ t) ^ 2)) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i :
    Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) : ConvexOn ℝ (boxDomain Λ k) (genMean Λ θ Ψ φ) := by
  have hg_cd := contDiffOn_genMean hΛ_open hΛ_conv hΨ_mono hΨ_diff hΨ_conv hφ_diff hrange
  refine ⟨convex_boxDomain hΛ_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let v := y - x; let h : ℝ → ℝ := fun t ↦ genMean Λ θ Ψ φ (x + t • v)
  let I : Set ℝ := {t : ℝ | x + t • v ∈ boxDomain Λ k}
  have hI : IsOpen I :=
    (isOpen_boxDomain hΛ_open).preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hh : ContDiffOn ℝ 2 h I :=
    hg_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn (fun _ ht ↦ ht)
  have hh_at : ∀ t ∈ I, ContDiffAt ℝ 2 h t := fun t ht ↦ (hh t ht).contDiffAt (hI.mem_nhds ht)
  have hh_conv : ConvexOn ℝ I h := by
    refine convexOn_of_deriv2_nonneg' (convex_line_preimage hΛ_conv x v)
      (hh.differentiableOn two_ne_zero)
      (fun t ht ↦ (differentiableAt_deriv_of_contDiffAt (hh_at t ht)).differentiableWithinAt)
      fun t ht ↦ ?_
    have h1ev : ∀ᶠ s in 𝓝 t,
        deriv Ψ (h s) * deriv h s = ∑ i : Fin k, θ i * deriv (φ i) (x i + s * v i) * v i := by
      filter_upwards [hI.mem_nhds ht] with s hs
      have h_id : (fun u ↦ ∑ i : Fin k, θ i * φ i (x i + u * v i)) =ᶠ[𝓝 s] fun u ↦ Ψ (h u) := by
        filter_upwards [hI.mem_nhds hs] with u hu; exact (apply_genMean_eq (hrange _ hu)).symm
      have hlhs : HasDerivAt (fun u ↦ Ψ (h u)) (deriv Ψ (h s) * deriv h s) s :=
        ((hΨ_diff.contDiffAt (hΛ_open.mem_nhds (genMean_mem (hrange _ hs)))).differentiableAt
          two_ne_zero).hasDerivAt.comp s ((hh_at s hs).differentiableAt two_ne_zero).hasDerivAt
      have hrhs : HasDerivAt (fun u ↦ ∑ i : Fin k, θ i * φ i (x i + u * v i))
          (∑ i : Fin k, θ i * deriv (φ i) (x i + s * v i) * v i) s :=
        HasDerivAt.fun_sum fun i _ ↦ by
          have hφs := ((hφ_diff i).contDiffAt (hΛ_open.mem_nhds (hs i))).differentiableAt
            two_ne_zero
          simpa [mul_assoc] using (hφs.hasDerivAt.comp s (by
            simpa using ((hasDerivAt_id s).mul_const (v i)).const_add (x i) :
            HasDerivAt (fun u : ℝ ↦ x i + u * v i) (v i) s)).const_mul (θ i)
      exact (hlhs.congr_of_eventuallyEq h_id).unique hrhs
    let w := h t; let z := x + t • v; have hw : w ∈ Λ := genMean_mem (hrange z ht)
    have hlhs2 := (by
      have hd1 := (differentiableAt_deriv_of_contDiffAt
        (hΨ_diff.contDiffAt (hΛ_open.mem_nhds hw))).hasDerivAt
      change HasDerivAt (deriv Ψ ∘ h) (deriv (deriv Ψ) (h t) * deriv h t) t
      exact hd1.comp t ((hh_at t ht).differentiableAt two_ne_zero).hasDerivAt :
      HasDerivAt (fun s ↦ deriv Ψ (h s)) (deriv (deriv Ψ) w * deriv h t) t).mul
      (differentiableAt_deriv_of_contDiffAt (hh_at t ht)).hasDerivAt
    have hrhs2 : HasDerivAt (fun s ↦ ∑ i : Fin k, θ i * deriv (φ i) (x i + s * v i) * v i)
        (∑ i : Fin k, θ i * deriv (deriv (φ i)) (z i) * (v i) ^ 2) t :=
      HasDerivAt.fun_sum fun i _ ↦ by
        have hdφ := differentiableAt_deriv_of_contDiffAt
          ((hφ_diff i).contDiffAt (hΛ_open.mem_nhds (ht i)))
        simpa [z, sq, mul_assoc] using ((hdφ.hasDerivAt.comp t (by
          simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (x i) :
          HasDerivAt (fun s : ℝ ↦ x i + s * v i) (v i) t)).const_mul (θ i)).mul_const (v i)
    have hB := (hlhs2.congr_of_eventuallyEq (EventuallyEq.symm h1ev)).unique hrhs2
    have hA : deriv Ψ w * deriv h t = ∑ i : Fin k, θ i * deriv (φ i) (z i) * v i :=
      h1ev.self_of_nhds
    have h_tau := hτ; rcases hτ with ⟨τ, τVec, hτp, hτle, hφ_in, hΨ_in⟩
    have hτ_pos := (hτp ⟨0, hk⟩).trans_le (hτle ⟨0, hk⟩)
    have hdΨ := deriv_psi_pos hΛ_open hΛ_conv hΨ_mono hΨ_diff hΨ_conv hw
    have hΨw := psi_genMean_pos hk hΛ_open hΛ_conv hθ hφ_mono hφ_diff hφ_conv h_tau hrange ht
    let S := ∑ i : Fin k, θ i * φ i (z i); let A := ∑ i : Fin k, θ i * deriv (φ i) (z i) * v i
    let B := ∑ i : Fin k, θ i * deriv (deriv (φ i)) (z i) * (v i) ^ 2
    have hS : Ψ w = S := apply_genMean_eq (hrange z ht)
    let p : Fin k → ℝ := fun i ↦ Real.sqrt (θ i * φ i (z i))
    let q : Fin k → ℝ := fun i ↦ Real.sqrt (θ i / φ i (z i)) * deriv (φ i) (z i) * v i
    have hpq : ∑ i : Fin k, p i * q i = A := Finset.sum_congr rfl fun i _ ↦ by
      have hφi : 0 < φ i (z i) := phi_pos hΛ_open hΛ_conv hφ_mono hφ_diff hφ_conv h_tau i (ht i)
      have hm : Real.sqrt (θ i * φ i (z i)) * Real.sqrt (θ i / φ i (z i)) = θ i := by
        rw [← Real.sqrt_mul (mul_nonneg (hθ i).le hφi.le), show θ i * φ i (z i) *
          (θ i / φ i (z i)) = (θ i) ^ 2 by field_simp [hφi.ne'], Real.sqrt_sq (hθ i).le]
      calc p i * q i = (Real.sqrt (θ i * φ i (z i)) * Real.sqrt (θ i / φ i (z i))) *
            deriv (φ i) (z i) * v i := by dsimp [p, q]; ring
        _ = θ i * deriv (φ i) (z i) * v i := by rw [hm]
    have hp2 : ∑ i : Fin k, (p i) ^ 2 = S := Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt
      (mul_pos (hθ i) (phi_pos hΛ_open hΛ_conv hφ_mono hφ_diff hφ_conv h_tau i (ht i))).le
    have hq2 : ∑ i : Fin k, (q i) ^ 2 ≤ τ * B := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hφi : 0 < φ i (z i) := phi_pos hΛ_open hΛ_conv hφ_mono hφ_diff hφ_conv h_tau i (ht i)
      have hcurv := (hφ_in i (z i) (ht i)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hτle i) hφi.le)
        (deriv_deriv_phi_pos hΛ_open hΛ_conv hφ_mono hφ_diff hφ_conv h_tau i (ht i)).le)
      rw [show (q i) ^ 2 = (θ i / φ i (z i)) * (deriv (φ i) (z i)) ^ 2 * (v i) ^ 2 by
        dsimp [q]; rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos (hθ i) hφi).le]]
      have hst := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcurv
        (div_pos (hθ i) hφi).le) (sq_nonneg (v i))
      have hc : (θ i / φ i (z i)) * (τ * φ i (z i) * deriv (deriv (φ i)) (z i)) * (v i) ^ 2 =
          τ * (θ i * deriv (deriv (φ i)) (z i) * (v i) ^ 2) := by field_simp [hφi.ne']
      linarith
    have hcs : A ^ 2 ≤ S * (τ * B) := by
      rw [← hpq, ← hp2]; exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p q).trans
        (mul_le_mul_of_nonneg_left hq2 (by rw [hp2, ← hS]; exact hΨw.le))
    have hΨc := mul_le_mul_of_nonneg_right (hΨ_in w hw) (sq_nonneg A)
    have hid : τ * Ψ w * (deriv Ψ w) ^ 3 * deriv (deriv h) t =
        (deriv Ψ w) ^ 2 * (S * (τ * B)) - (τ * Ψ w * deriv (deriv Ψ) w) * A ^ 2 := by
      rw [hS] at *; linear_combination τ * S * (deriv Ψ w) ^ 2 * hB -
        τ * S * deriv (deriv Ψ) w * (deriv Ψ w * deriv h t + A) * hA
    change 0 ≤ deriv (deriv h) t; exact nonneg_of_mul_nonneg_right (by rw [hid]; nlinarith)
      (by positivity)
  have h0_I : (0 : ℝ) ∈ I := by
    change x + (0 : ℝ) • v ∈ boxDomain Λ k; rw [zero_smul, add_zero]; exact hx
  have h1_I : (1 : ℝ) ∈ I := by
    change x + (1 : ℝ) • v ∈ boxDomain Λ k; rw [show x + (1 : ℝ) • v = y by simp [v]]; exact hy
  have hseg : a • x + b • y = x + b • v := by
    rw [(by linarith : a = 1 - b)]; simp only [v, sub_smul, one_smul, smul_sub]; abel
  have h01 := hh_conv.2 h0_I h1_I ha hb hab
  simpa [h, hseg, (by simp [h] : h 0 = genMean Λ θ Ψ φ x),
    (by simp [h, v] : h 1 = genMean Λ θ Ψ φ y)] using h01
/-- Convexity (`ConvexOn ℝ (boxDomain Λ k)`) of `centeredGenMean Λ θ Ψ φ`. -/
theorem convexOn_centeredGenMean {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv :
    Convex ℝ Λ) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i) {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ
    Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv : ConvexOn ℝ Λ Ψ) {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀
    i : Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀ i : Fin k, ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀
    i : Fin k, StrictConvexOn ℝ Λ (φ i)) (hτ : ∃ τ : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀
    i, τVec i ≤ τ) ∧ (∀ i, ∀ t ∈ Λ, (deriv (φ i) t) ^ 2 ≤ τVec i * φ i t * deriv (deriv (φ i)) t)
    ∧ (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤ (deriv Ψ t) ^ 2)) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i
    : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) : ConvexOn ℝ (boxDomain Λ k) (centeredGenMean Λ θ Ψ φ) := by
  have hgm := convexOn_genMean hk hΛ_open hΛ_conv hθ hΨ_mono hΨ_diff hΨ_conv hφ_mono hφ_diff
    hφ_conv hτ hrange
  refine ⟨hgm.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle := hgm.2 hx hy ha hb hab
  have hlin : a • (genMean Λ θ Ψ φ x - genMean Λ θ Ψ φ 0) +
      b • (genMean Λ θ Ψ φ y - genMean Λ θ Ψ φ 0) =
      a * genMean Λ θ Ψ φ x + b * genMean Λ θ Ψ φ y - genMean Λ θ Ψ φ 0 := by
    simp only [smul_eq_mul]; linear_combination -genMean Λ θ Ψ φ 0 * hab
  simp only [centeredGenMean]; rw [hlin]; simp only [smul_eq_mul] at hle; linarith
/-- Combined statement of repaired generalized-mean regularity on `boxDomain Λ k`. -/
theorem genMean_convex_strictMono_contDiff {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open : IsOpen Λ)
    (hΛ_conv : Convex ℝ Λ) (hΛ_Icc : Set.Icc (0 : ℝ) 1 ⊆ Λ) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 <
    θ i) {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv :
    ConvexOn ℝ Λ Ψ) {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀
    i : Fin k, ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i)) (hτ : ∃ τ
    : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧ (∀ i, ∀ t ∈ Λ, (deriv (φ i)
    t) ^ 2 ≤ τVec i * φ i t * deriv (deriv (φ i)) t) ∧ (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤
    (deriv Ψ t) ^ 2)) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) :
    unitCube k ⊆ boxDomain Λ k ∧ ConvexOn ℝ (boxDomain Λ k) (genMean Λ θ Ψ φ) ∧ (∀ z₁ ∈ boxDomain Λ
    k, ∀ z₂ ∈ boxDomain Λ k, (∀ i : Fin k, z₁ i ≤ z₂ i) → z₁ ≠ z₂ → genMean Λ θ Ψ φ z₁ < genMean Λ
    θ Ψ φ z₂) ∧ ContDiffOn ℝ 2 (genMean Λ θ Ψ φ) (boxDomain Λ k) :=
  ⟨unitCube_subset_boxDomain hΛ_Icc, convexOn_genMean hk hΛ_open hΛ_conv hθ hΨ_mono hΨ_diff hΨ_conv
    hφ_mono hφ_diff hφ_conv hτ hrange, fun _ hz₁ _ hz₂ hle hne ↦
    genMean_lt_genMean_of_le_of_ne hθ hΨ_mono hφ_mono hrange hz₁ hz₂ hle hne,
    contDiffOn_genMean hΛ_open hΛ_conv hΨ_mono hΨ_diff hΨ_conv hφ_diff hrange⟩

end Convex

end Papers.arxiv_2411_08284
