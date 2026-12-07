module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Finite Sample Analysis
   and Bounds of Generalization Error of Gradient Descent in In-Context Linear Regression",
   arXiv:2405.02462, https://arxiv.org/abs/2405.02462. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02462.LeastSquaresOver
public import Papers.arxiv_2405_02462.OrthonormalMoments

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.MatrixNormal.Basic

/-!
# Section 4: Under-Parametrized Least-Squares Generalization Error

Formalizes the under-parametrized (`N ≤ n` noiseless, `N + 1 < n` first moment, `N + 3 < n`
second moment, variance, and Chebyshev concentration) generalization error results of Section 4
(`\label{thm:LSQ}`, `ex_article.tex:336, 339–340, 402–498`) and Section 2 (`ex_article.tex:108`)
of Karthik Duraisamy (`arXiv:2405.02462v2`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.02462».integral_norm_sq_orthComplProj_matrixNormal`,
  `integral_norm_pow_four_orthComplProj_matrixNormal`: Second and fourth moments of
  `‖(1 - X * X.pinv) b‖` via Grassmannian pushforward and `O(n)`-Haar column moments.
* `Papers.«arxiv-2405.02462».integral_trace_inv_transpose_mul_mul_norm_sq_orthComplProj`:
  Cross-term factorization `𝔼[tr((Xᵀ X)⁻¹) ‖(1 - X X⁺) b‖²]` proved via left `O(n)`-invariance
  of `stdGaussianMatrixMeasure` and right-invariance of `orthogonalHaarProbMeasure`.
* `Papers.«arxiv-2405.02462».expected_lsqScalarPointwiseLoss_zero_noise_under`,
  `expected_sq_lsqScalarPointwiseLoss_zero_noise_under`,
  `variance_lsqScalarPointwiseLoss_zero_noise_under`,
  `chebyshev_lsqScalarPointwiseLoss_zero_noise_under`: Noiseless (`σ = 0`, `N ≤ n`, `0 < n`)
  exact moments, variance, and Chebyshev bounds.
* `Papers.«arxiv-2405.02462».expected_lsqScalarPointwiseLoss_under`,
  `expected_lsqPointwiseLoss_under`, `expected_sq_lsqScalarPointwiseLoss_under`,
  `variance_lsqScalarPointwiseLoss_under`, `chebyshev_lsqScalarPointwiseLoss_under`,
  `chebyshev_one_sub_delta_lsqScalarPointwiseLoss_under`: Under-parametrized first and second
  moments, variance, and Chebyshev concentration (`\label{thm:LSQ}` and Section 2 previews).
-/

public section

namespace Papers.arxiv_2405_02462

open MeasureTheory ProbabilityTheory
open TauCeti.Probability (matrixNormalMeasure)
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal ENNReal

private noncomputable abbrev μMN (n N : ℕ) :=
  matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1

private lemma hasLaw_mn_id (n N : ℕ) :
    HasLaw (fun X : Matrix (Fin n) (Fin N) ℝ ↦ X) (μMN n N) (μMN n N) := HasLaw.id

variable {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### 1. Under-parametrized Grassmannian and `O(n)`-invariance moments (`N ≤ n`) -/

private noncomputable def orthProjMap (n N : ℕ) (hk : N ≤ n) (G : Matrix (Fin n) (Fin N) ℝ) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - N) :=
  orthComplProjEquiv n N hk (rangeProjOrStd n N hk G)

private lemma measurable_orthProjMap (hk : N ≤ n) : Measurable (orthProjMap n N hk) :=
  (orthComplProjEquiv n N hk).continuous.measurable.comp (measurable_rangeProjOrStd n N hk)

private lemma map_orthProjMap_stdGaussianMatrixMeasure (hk : N ≤ n) :
    (stdGaussianMatrixMeasure n N).map (orthProjMap n N hk) =
      grassmannianMeasure n (n - N) (Nat.sub_le n N) := by
  change (stdGaussianMatrixMeasure n N).map
    (orthComplProjEquiv n N hk ∘ rangeProjOrStd n N hk) = _
  rw [← Measure.map_map (orthComplProjEquiv n N hk).continuous.measurable
      (measurable_rangeProjOrStd n N hk),
    map_rangeProjOrStd_stdGaussianMatrixMeasure_eq_grassmannianMeasure,
    (measurePreserving_orthComplProj n N hk).map_eq]

private lemma starProjection_norm_sq_le {r : ℕ}
    (Q : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) r) (b : EuclideanSpace ℝ (Fin n)) :
    ‖Q.1 b‖ ^ 2 ≤ ‖b‖ ^ 2 := by
  let W := LinearMap.range Q.1.toLinearMap
  have hQ : Q.1 = W.starProjection :=
    (starProjection_range_eq_self_of_mem_projectionGrassmannian Q.2).symm
  rw [hQ]
  linarith [Submodule.norm_sq_eq_add_norm_sq_starProjection b W, sq_nonneg ‖Wᗮ.starProjection b‖]

private lemma norm_sq_orthConjProj_stdCoordProj {k' : ℕ} (hk' : k' ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    ‖(orthConjProj Q (stdCoordProj n k' hk')).1 b‖ ^ 2 =
      ∑ i : Fin k', ⟪b, stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hk' i)⟫_ℝ ^ 2 := by
  let U := orthToLinearIsometryEquiv Q
  rw [orthConjProj_apply]
  change ‖U ((stdCoordProj n k' hk').1 (U.symm b))‖ ^ 2 = _
  rw [U.norm_map, EuclideanSpace.norm_sq_eq]
  have hcoord (j : Fin n) : ‖((stdCoordProj n k' hk').1 (U.symm b)) j‖ ^ 2 =
      if j.val < k' then ((U.symm b).ofLp j) ^ 2 else 0 := by
    rw [Real.norm_eq_abs, sq_abs]
    change (((stdCoordProj n k' hk').1 (U.symm b)).ofLp j) ^ 2 = _
    rw [stdCoordProj_apply_ofLp]; split_ifs <;> simp
  simp_rw [hcoord]
  let emb : Fin k' ↪ Fin n := ⟨Fin.castLE hk', Fin.castLE_injective hk'⟩
  have hsum : (∑ j : Fin n, if j.val < k' then ((U.symm b).ofLp j) ^ 2 else 0) =
      ∑ i : Fin k', ((U.symm b).ofLp (Fin.castLE hk' i)) ^ 2 := by
    calc (∑ j : Fin n, if j.val < k' then ((U.symm b).ofLp j) ^ 2 else 0)
        = ∑ j ∈ Finset.univ.map emb, if j.val < k' then ((U.symm b).ofLp j) ^ 2 else 0 := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
          simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
            not_exists, emb] at hj
          have hnot : ¬ j.val < k' := fun hlt ↦ hj ⟨j.val, hlt⟩ rfl
          simp [hnot]
      _ = ∑ i : Fin k', ((U.symm b).ofLp (Fin.castLE hk' i)) ^ 2 := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [emb, i.isLt]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : (U.symm b).ofLp (Fin.castLE hk' i) =
      ⟪b, stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hk' i)⟫_ℝ := by
    have hs : stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hk' i) =
        U (EuclideanSpace.single (Fin.castLE hk' i) (1 : ℝ)) := by
      dsimp only [U]
      rw [orthToLinearIsometryEquiv_single]
      ext a; simp [Matrix.col_apply]
    have hflip := (U.inner_map_map (EuclideanSpace.single (Fin.castLE hk' i) (1 : ℝ))
      (U.symm b)).symm
    rw [U.apply_symm_apply] at hflip
    rw [hs, real_inner_comm, ← hflip, EuclideanSpace.inner_single_left]; simp
  rw [hcol]

private lemma norm_stiefelCol_orth (Q : Matrix.orthogonalGroup (Fin n) ℝ) (j : Fin n) :
    ‖stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) j‖ = 1 := by
  have hs : stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) j =
      orthToLinearIsometryEquiv Q (EuclideanSpace.single j (1 : ℝ)) := by
    rw [orthToLinearIsometryEquiv_single]; ext a; simp [Matrix.col_apply]
  have h1 : ‖EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hnorm : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
    nlinarith [norm_nonneg (EuclideanSpace.single j (1 : ℝ))]
  rw [hs, (orthToLinearIsometryEquiv Q).norm_map, hnorm]

private lemma integrable_orth_stiefel_sq (b : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    Integrable (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
      ⟪b, stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) j⟫_ℝ ^ 2) (Matrix.orthogonalHaarProb n) := by
  refine Integrable.of_bound ((continuous_const.inner
    ((continuous_stiefelCol j).comp continuous_subtype_val)).pow 2).aestronglyMeasurable
    (‖b‖ ^ 2) (Filter.Eventually.of_forall fun Q ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have hcs := abs_real_inner_le_norm b (stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) j)
  rw [norm_stiefelCol_orth, mul_one] at hcs
  exact pow_le_pow_left₀ (abs_nonneg _) hcs 2

private lemma integrable_orth_stiefel_sq_mul_sq (b : EuclideanSpace ℝ (Fin n)) (j l : Fin n) :
    Integrable (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
      ⟪b, stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) j⟫_ℝ ^ 2 *
        ⟪b, stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) l⟫_ℝ ^ 2) (Matrix.orthogonalHaarProb n) := by
  have hm : Measurable fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
      ⟪b, stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) j⟫_ℝ ^ 2 *
        ⟪b, stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) l⟫_ℝ ^ 2 :=
    (((continuous_const.inner ((continuous_stiefelCol j).comp continuous_subtype_val)).pow 2).mul
      ((continuous_const.inner
        ((continuous_stiefelCol l).comp continuous_subtype_val)).pow 2)).measurable
  refine Integrable.of_bound hm.aestronglyMeasurable (‖b‖ ^ 4)
    (Filter.Eventually.of_forall fun Q ↦ ?_)
  have hj := abs_real_inner_le_norm b (stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) j)
  have hl := abs_real_inner_le_norm b (stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) l)
  rw [norm_stiefelCol_orth, mul_one] at hj hl
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hj 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _),
    ← sq_abs ⟪b, stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) j⟫_ℝ,
    ← sq_abs ⟪b, stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) l⟫_ℝ]
  calc |⟪b, stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) j⟫_ℝ| ^ 2 *
        |⟪b, stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) l⟫_ℝ| ^ 2
      ≤ ‖b‖ ^ 2 * ‖b‖ ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    _ = ‖b‖ ^ 4 := by ring

private lemma integral_norm_sq_orthConjProj_stdCoordProj {k' : ℕ} (hk' : k' ≤ n)
    (b : EuclideanSpace ℝ (Fin n)) :
    ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      ‖(orthConjProj Q (stdCoordProj n k' hk')).1 b‖ ^ 2 ∂orthogonalHaarProbMeasure n =
      ‖b‖ ^ 2 * ((k' : ℝ) / (n : ℝ)) := by
  rw [← orthogonalHaarProb_eq_orthogonalHaarProbMeasure n]
  simp_rw [norm_sq_orthConjProj_stdCoordProj hk']
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_orth_stiefel_sq b (Fin.castLE hk' i)]
  simp_rw [integral_sq_inner_orthogonalHaarProb]
  simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma integral_norm_pow_four_orthConjProj_stdCoordProj {k' : ℕ} (hk' : k' ≤ n)
    (hn : 0 < n) (b : EuclideanSpace ℝ (Fin n)) :
    ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      ‖(orthConjProj Q (stdCoordProj n k' hk')).1 b‖ ^ 4 ∂orthogonalHaarProbMeasure n =
      ‖b‖ ^ 4 * (((k' : ℝ) * ((k' : ℝ) + 2)) / ((n : ℝ) * ((n : ℝ) + 2))) := by
  rw [← orthogonalHaarProb_eq_orthogonalHaarProbMeasure n]
  let f (i : Fin k') (Q : Matrix.orthogonalGroup (Fin n) ℝ) : ℝ :=
    ⟪b, stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hk' i)⟫_ℝ ^ 2
  have hexp (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
      ‖(orthConjProj Q (stdCoordProj n k' hk')).1 b‖ ^ 4 =
        ∑ i : Fin k', ∑ j : Fin k', f i Q * f j Q := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, norm_sq_orthConjProj_stdCoordProj hk', sq,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    integrable_orth_stiefel_sq_mul_sq b (Fin.castLE hk' i) (Fin.castLE hk' j)]
  have hinner (i : Fin k') :
      (∫ Q, (∑ j : Fin k', f i Q * f j Q) ∂Matrix.orthogonalHaarProb n) =
        ‖b‖ ^ 4 * (((k' : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 2))) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_orth_stiefel_sq_mul_sq b (Fin.castLE hk' i) (Fin.castLE hk' j)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : (∫ Q, f i Q * f i Q ∂Matrix.orthogonalHaarProb n) =
        ‖b‖ ^ 4 * (3 / ((n : ℝ) * ((n : ℝ) + 2))) := by
      simp_rw [f, show ∀ Q,
          ⟪b, stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hk' i)⟫_ℝ ^ 2 *
            ⟪b, stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hk' i)⟫_ℝ ^ 2 =
          ⟪b, stiefelCol (Q : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hk' i)⟫_ℝ ^ 4 from
        fun Q ↦ by ring]
      exact integral_pow_four_inner_orthogonalHaarProb b (Fin.castLE hk' i)
    have hoff (j : Fin k') (hj : j ∈ Finset.univ.erase i) :
        (∫ Q, f i Q * f j Q ∂Matrix.orthogonalHaarProb n) =
          ‖b‖ ^ 4 * (1 / ((n : ℝ) * ((n : ℝ) + 2))) := by
      have hne : Fin.castLE hk' i ≠ Fin.castLE hk' j :=
        fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.castLE_injective hk' h).symm
      exact integral_sq_inner_mul_sq_inner_orthogonalHaarProb b hne
    rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by have := i.isLt; omega : 1 ≤ k'), Nat.cast_one]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hn_ne, hn2_ne]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma measurable_one_sub_mul_pinv_norm_sq (b : EuclideanSpace ℝ (Fin n)) :
    Measurable fun G : Matrix (Fin n) (Fin N) ℝ ↦ ‖(1 - G * G.pinv).toEuclideanLin b‖ ^ 2 := by
  have heq : (fun G : Matrix (Fin n) (Fin N) ℝ ↦ (1 - G * G.pinv).toEuclideanLin b) =
      fun G ↦ WithLp.toLp 2 fun i ↦
        b.ofLp i - ∑ j : Fin n, (∑ r : Fin N, G i r * G.pinv r j) * b.ofLp j := by
    ext G i
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.sub_apply]
  have hm : Measurable fun G : Matrix (Fin n) (Fin N) ℝ ↦ (1 - G * G.pinv).toEuclideanLin b := by
    rw [heq]
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_)
    refine measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    exact (Finset.measurable_sum Finset.univ fun r _ ↦
      (Matrix.measurable_apply (i := i) (j := r)).mul
        ((Matrix.measurable_apply (i := r) (j := j)).comp measurable_pinv)).mul measurable_const
  exact (hm.norm).pow_const 2

private lemma ae_norm_sq_one_sub_mul_pinv_eq_orthProjMap (hk : N ≤ n)
    (b : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ G ∂stdGaussianMatrixMeasure n N,
      ‖(1 - G * G.pinv).toEuclideanLin b‖ ^ 2 = ‖(orthProjMap n N hk G).1 b‖ ^ 2 := by
  filter_upwards [ae_finrank_range_stdGaussianMatrixMeasure n N hk] with G hG
  rw [one_sub_mul_pinv_toEuclideanLin_eq_orthComplProj hk hG]; rfl

/-- Integrability of `‖(1 - X * X.pinv) b‖²` when `X ~ matrixNormalMeasure 0 1 1`. -/
theorem integrable_norm_sq_orthComplProj_matrixNormal {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (b : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ ‖(1 - X ω * (X ω).pinv).toEuclideanLin b‖ ^ 2) P := by
  have : IsFiniteMeasure P := hX.isFiniteMeasure_iff.mpr inferInstance
  exact Integrable.of_bound
    ((measurable_one_sub_mul_pinv_norm_sq b).aestronglyMeasurable.comp_aemeasurable hX.aemeasurable)
    (‖b‖ ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact one_sub_mul_pinv_norm_sq_le (X ω) b)

/-- Expected squared norm `𝔼[‖(1 - X * X.pinv) b‖²] = ‖b‖² (1 - N / n)` for `N ≤ n`, `0 < n`. -/
theorem integral_norm_sq_orthComplProj_matrixNormal {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (hNn : N ≤ n) (hn : 0 < n)
    (b : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, ‖(1 - X ω * (X ω).pinv).toEuclideanLin b‖ ^ 2 ∂P =
      ‖b‖ ^ 2 * (1 - (N : ℝ) / (n : ℝ)) := by
  have hcomp := hX.integral_comp (measurable_one_sub_mul_pinv_norm_sq b).aestronglyMeasurable
  dsimp only [Function.comp_def] at hcomp
  rw [hcomp, ← stdGaussianMatrixMeasure_eq_matrixNormalMeasure,
    integral_congr_ae (ae_norm_sq_one_sub_mul_pinv_eq_orthProjMap hNn b)]
  have hcont : Continuous fun Q : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - N) ↦
      ‖Q.1 b‖ ^ 2 :=
    (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) b).continuous.comp
      continuous_subtype_val).norm).pow 2
  have h1 : (∫ G, ‖(orthProjMap n N hNn G).1 b‖ ^ 2 ∂stdGaussianMatrixMeasure n N) =
      ∫ Q, ‖Q.1 b‖ ^ 2 ∂grassmannianMeasure n (n - N) (Nat.sub_le n N) := by
    rw [← map_orthProjMap_stdGaussianMatrixMeasure hNn,
      integral_map (measurable_orthProjMap hNn).aemeasurable hcont.aestronglyMeasurable]
  rw [h1, grassmannianMeasure_def,
    integral_map (measurable_orthConjProj_left _).aemeasurable hcont.aestronglyMeasurable,
    integral_norm_sq_orthConjProj_stdCoordProj (Nat.sub_le n N) b, Nat.cast_sub hNn]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne]

/-- Integrability of `‖(1 - X * X.pinv) b‖⁴` when `X ~ matrixNormalMeasure 0 1 1`. -/
theorem integrable_norm_pow_four_orthComplProj_matrixNormal {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (b : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ ‖(1 - X ω * (X ω).pinv).toEuclideanLin b‖ ^ 4) P := by
  have : IsFiniteMeasure P := hX.isFiniteMeasure_iff.mpr inferInstance
  have hm : Measurable fun G : Matrix (Fin n) (Fin N) ℝ ↦
      ‖(1 - G * G.pinv).toEuclideanLin b‖ ^ 4 := by
    simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul] using
      (measurable_one_sub_mul_pinv_norm_sq b).pow_const 2
  exact Integrable.of_bound (hm.aestronglyMeasurable.comp_aemeasurable hX.aemeasurable) (‖b‖ ^ 4)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (one_sub_mul_pinv_norm_sq_le (X ω) b) 2)

/-- Expected fourth norm `𝔼[‖(1 - X * X.pinv) b‖⁴] = ‖b‖⁴ (n - N)(n - N + 2)/(n(n + 2))`. -/
theorem integral_norm_pow_four_orthComplProj_matrixNormal {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (hNn : N ≤ n) (hn : 0 < n)
    (b : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, ‖(1 - X ω * (X ω).pinv).toEuclideanLin b‖ ^ 4 ∂P =
      ‖b‖ ^ 4 * (((n : ℝ) - (N : ℝ)) * ((n : ℝ) - (N : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 2))) := by
  have hm : Measurable fun G : Matrix (Fin n) (Fin N) ℝ ↦
      ‖(1 - G * G.pinv).toEuclideanLin b‖ ^ 4 := by
    simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul] using
      (measurable_one_sub_mul_pinv_norm_sq b).pow_const 2
  have hae : ∀ᵐ G ∂stdGaussianMatrixMeasure n N,
      ‖(1 - G * G.pinv).toEuclideanLin b‖ ^ 4 = ‖(orthProjMap n N hNn G).1 b‖ ^ 4 := by
    filter_upwards [ae_norm_sq_one_sub_mul_pinv_eq_orthProjMap hNn b] with G hG
    calc ‖(1 - G * G.pinv).toEuclideanLin b‖ ^ 4
        = (‖(1 - G * G.pinv).toEuclideanLin b‖ ^ 2) ^ 2 := by ring
      _ = (‖(orthProjMap n N hNn G).1 b‖ ^ 2) ^ 2 := by rw [hG]
      _ = ‖(orthProjMap n N hNn G).1 b‖ ^ 4 := by ring
  have hcomp := hX.integral_comp hm.aestronglyMeasurable
  dsimp only [Function.comp_def] at hcomp
  rw [hcomp, ← stdGaussianMatrixMeasure_eq_matrixNormalMeasure, integral_congr_ae hae]
  have hcont : Continuous fun Q : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - N) ↦
      ‖Q.1 b‖ ^ 4 :=
    (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) b).continuous.comp
      continuous_subtype_val).norm).pow 4
  have h1 : (∫ G, ‖(orthProjMap n N hNn G).1 b‖ ^ 4 ∂stdGaussianMatrixMeasure n N) =
      ∫ Q, ‖Q.1 b‖ ^ 4 ∂grassmannianMeasure n (n - N) (Nat.sub_le n N) := by
    rw [← map_orthProjMap_stdGaussianMatrixMeasure hNn,
      integral_map (measurable_orthProjMap hNn).aemeasurable hcont.aestronglyMeasurable]
  rw [h1, grassmannianMeasure_def,
    integral_map (measurable_orthConjProj_left _).aemeasurable hcont.aestronglyMeasurable,
    integral_norm_pow_four_orthConjProj_stdCoordProj (Nat.sub_le n N) hn b, Nat.cast_sub hNn]

private lemma measurePreserving_orth_mul_stdGaussianMatrix (n N : ℕ) :
    MeasurePreserving
      (fun p : Matrix.orthogonalGroup (Fin n) ℝ × Matrix (Fin n) (Fin N) ℝ ↦
        (p.1 : Matrix (Fin n) (Fin n) ℝ) * p.2)
      ((orthogonalHaarProbMeasure n).prod (stdGaussianMatrixMeasure n N))
      (stdGaussianMatrixMeasure n N) := by
  let Φ : Matrix.orthogonalGroup (Fin n) ℝ × Matrix (Fin n) (Fin N) ℝ →
      Matrix (Fin n) (Fin N) ℝ := fun p ↦ (p.1 : Matrix (Fin n) (Fin n) ℝ) * p.2
  have hΦ : Measurable Φ :=
    ((continuous_subtype_val.comp continuous_fst).matrix_mul continuous_snd).measurable
  refine ⟨hΦ, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hΦ hs, Measure.prod_apply (hΦ hs)]
  have hQ (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
      stdGaussianMatrixMeasure n N (Prod.mk Q ⁻¹' (Φ ⁻¹' s)) =
        stdGaussianMatrixMeasure n N s := by
    change stdGaussianMatrixMeasure n N
      ((fun G ↦ (Q : Matrix (Fin n) (Fin n) ℝ) * G) ⁻¹' s) = _
    rw [← Measure.map_apply (measurePreserving_mul_stdGaussianMatrixMeasure n N Q).measurable hs,
      (measurePreserving_mul_stdGaussianMatrixMeasure n N Q).map_eq]
  simp_rw [hQ, lintegral_const, measure_univ, mul_one]

private lemma measurable_trace_inv_transpose_mul (n N : ℕ) :
    Measurable fun G : Matrix (Fin n) (Fin N) ℝ ↦ ((Gᵀ * G)⁻¹).trace := by
  have hGtG : Measurable fun G : Matrix (Fin n) (Fin N) ℝ ↦ Gᵀ * G :=
    TauCeti.measurable_matrix_mul.comp
      (continuous_id.matrix_transpose.measurable.prodMk measurable_id)
  have hInv : Measurable fun G : Matrix (Fin n) (Fin N) ℝ ↦ (Gᵀ * G)⁻¹ :=
    TauCeti.measurable_matrix_inv.comp hGtG
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (Matrix.measurable_apply (i := i) (j := i)).comp hInv

private lemma trace_inv_orth_mul_eq (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin N) ℝ) :
    ((((Q : Matrix (Fin n) (Fin n) ℝ) * G)ᵀ * ((Q : Matrix (Fin n) (Fin n) ℝ) * G))⁻¹).trace =
      ((Gᵀ * G)⁻¹).trace := by
  have hQQ : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.2
  rw [Matrix.transpose_mul, Matrix.mul_assoc Gᵀ,
    ← Matrix.mul_assoc (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ (Q : Matrix (Fin n) (Fin n) ℝ) G,
    hQQ, Matrix.one_mul]

private lemma cross_term_bridge {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (hn : N + 1 < n)
    (b : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ (((X ω)ᵀ * X ω)⁻¹).trace *
        ‖(1 - X ω * (X ω).pinv).toEuclideanLin b‖ ^ 2) P ∧
      (∫ ω, (((X ω)ᵀ * X ω)⁻¹).trace *
          ‖(1 - X ω * (X ω).pinv).toEuclideanLin b‖ ^ 2 ∂P) =
        ((N : ℝ) / ((n : ℝ) - (N : ℝ) - 1)) * (‖b‖ ^ 2 * (1 - (N : ℝ) / (n : ℝ))) := by
  have hk : N ≤ n := by omega
  have hnpos : 0 < n := by omega
  let μ := stdGaussianMatrixMeasure n N
  let γ := orthogonalHaarProbMeasure n
  let f₁ : Matrix (Fin n) (Fin N) ℝ → ℝ := fun G ↦ ((Gᵀ * G)⁻¹).trace
  let g₂ : Matrix (Fin n) (Fin N) ℝ → ℝ := fun G ↦ ‖(orthProjMap n N hk G).1 b‖ ^ 2
  have hf₁_m : Measurable f₁ := measurable_trace_inv_transpose_mul n N
  have hg₂_m : Measurable g₂ := by
    have hcont : Continuous fun Q : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - N) ↦
        ‖Q.1 b‖ ^ 2 :=
      (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) b).continuous.comp
        continuous_subtype_val).norm).pow 2
    exact hcont.measurable.comp (measurable_orthProjMap hk)
  have hg₂_le (G : Matrix (Fin n) (Fin N) ℝ) : g₂ G ≤ ‖b‖ ^ 2 :=
    starProjection_norm_sq_le (orthProjMap n N hk G) b
  have hf₁_int : Integrable f₁ μ := by
    dsimp only [μ]
    rw [stdGaussianMatrixMeasure_eq_matrixNormalMeasure]
    exact integrable_trace_inv_transpose_mul_matrixNormal (hasLaw_mn_id n N) hn
  have hf₁g₂_int : Integrable (fun G ↦ f₁ G * g₂ G) μ := by
    refine (hf₁_int.norm.const_mul (‖b‖ ^ 2)).mono' (hf₁_m.mul hg₂_m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun G ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (show 0 ≤ g₂ G from sq_nonneg _), mul_comm |f₁ G|]
    exact mul_le_mul_of_nonneg_right (hg₂_le G) (abs_nonneg _)
  have hae_fg : (fun G ↦ f₁ G * ‖(1 - G * G.pinv).toEuclideanLin b‖ ^ 2) =ᵐ[μ]
      fun G ↦ f₁ G * g₂ G := by
    filter_upwards [ae_norm_sq_one_sub_mul_pinv_eq_orthProjMap hk b] with G hG
    rw [hG]
  have hm_prod : Measurable fun G : Matrix (Fin n) (Fin N) ℝ ↦
      f₁ G * ‖(1 - G * G.pinv).toEuclideanLin b‖ ^ 2 :=
    hf₁_m.mul (measurable_one_sub_mul_pinv_norm_sq b)
  have hint_raw : Integrable (fun G ↦ f₁ G * ‖(1 - G * G.pinv).toEuclideanLin b‖ ^ 2) μ :=
    hf₁g₂_int.congr hae_fg.symm
  have hint_P : Integrable
      (fun ω ↦ f₁ (X ω) * ‖(1 - X ω * (X ω).pinv).toEuclideanLin b‖ ^ 2) P := by
    have hint_mn : Integrable (fun G ↦ f₁ G * ‖(1 - G * G.pinv).toEuclideanLin b‖ ^ 2)
        (μMN n N) := by
      dsimp only [μMN]
      rwa [← stdGaussianMatrixMeasure_eq_matrixNormalMeasure]
    exact (integrable_map_measure hm_prod.aestronglyMeasurable hX.aemeasurable).mp
      (hX.map_eq.symm ▸ hint_mn)
  refine ⟨hint_P, ?_⟩
  have hcomp := hX.integral_comp hm_prod.aestronglyMeasurable
  dsimp only [Function.comp_def] at hcomp
  rw [hcomp, ← stdGaussianMatrixMeasure_eq_matrixNormalMeasure, integral_congr_ae hae_fg]
  let Φ : Matrix.orthogonalGroup (Fin n) ℝ × Matrix (Fin n) (Fin N) ℝ →
      Matrix (Fin n) (Fin N) ℝ := fun p ↦ (p.1 : Matrix (Fin n) (Fin n) ℝ) * p.2
  have hmp : MeasurePreserving Φ (γ.prod μ) μ :=
    measurePreserving_orth_mul_stdGaussianMatrix n N
  have hF_int : Integrable (fun p ↦ f₁ (Φ p) * g₂ (Φ p)) (γ.prod μ) :=
    hmp.integrable_comp_of_integrable hf₁g₂_int
  have hF_eq : (∫ G, f₁ G * g₂ G ∂μ) = ∫ p, f₁ (Φ p) * g₂ (Φ p) ∂(γ.prod μ) := by
    have hm_fg : AEStronglyMeasurable (fun G ↦ f₁ G * g₂ G) (Measure.map Φ (γ.prod μ)) :=
      (hf₁_m.mul hg₂_m).aestronglyMeasurable
    nth_rw 1 [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hm_fg
  rw [hF_eq, integral_prod_symm _ hF_int]
  let c : ℝ := ‖b‖ ^ 2 * (1 - (N : ℝ) / (n : ℝ))
  have hcollapse : ∀ᵐ G ∂μ, (∫ Q, f₁ (Φ (Q, G)) * g₂ (Φ (Q, G)) ∂γ) = f₁ G * c := by
    filter_upwards [ae_finrank_range_stdGaussianMatrixMeasure n N hk] with G hG
    have hinner : (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        f₁ (Φ (Q, G)) * g₂ (Φ (Q, G))) = fun Q ↦
        f₁ G * ‖(orthConjProj Q (orthProjMap n N hk G)).1 b‖ ^ 2 := by
      ext Q
      dsimp only [Φ, f₁, g₂, orthProjMap]
      rw [trace_inv_orth_mul_eq Q G, rangeProjOrStd_mul_of_finrank_eq hk Q hG,
        orthComplProjEquiv_orthConjProj]
    rw [hinner, integral_const_mul]
    congr 1
    obtain ⟨R, hR⟩ := exists_orthConjProj_eq (stdCoordProj n (n - N) (Nat.sub_le n N))
      (orthProjMap n N hk G)
    have hR_eq : (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        ‖(orthConjProj Q (orthProjMap n N hk G)).1 b‖ ^ 2) = fun Q ↦
        ‖(orthConjProj (Q * R) (stdCoordProj n (n - N) (Nat.sub_le n N))).1 b‖ ^ 2 := by
      ext Q; rw [← hR, orthConjProj_mul]
    rw [hR_eq, integral_mul_right_eq_self (μ := γ)
      (fun Q ↦ ‖(orthConjProj Q (stdCoordProj n (n - N) (Nat.sub_le n N))).1 b‖ ^ 2) R,
      integral_norm_sq_orthConjProj_stdCoordProj (Nat.sub_le n N) b, Nat.cast_sub hk]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
    dsimp only [c]; field_simp [hn_ne]
  rw [integral_congr_ae hcollapse, integral_mul_const]
  have hf₁_val : (∫ G, f₁ G ∂μ) = (N : ℝ) / ((n : ℝ) - (N : ℝ) - 1) := by
    dsimp only [μ]
    rw [stdGaussianMatrixMeasure_eq_matrixNormalMeasure]
    exact integral_trace_inv_transpose_mul_matrixNormal (hasLaw_mn_id n N) hn
  rw [hf₁_val]

/-- Integrability of `tr((Xᵀ X)⁻¹) ‖(1 - X X.pinv) b‖²` under `matrixNormalMeasure 0 1 1`
(`N + 1 < n`). -/
theorem integrable_trace_inv_transpose_mul_mul_norm_sq_orthComplProj
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (hn : N + 1 < n) (b : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ (((X ω)ᵀ * X ω)⁻¹).trace *
      ‖(1 - X ω * (X ω).pinv).toEuclideanLin b‖ ^ 2) P :=
  (cross_term_bridge hX hn b).1

/-- Cross-term factorization `𝔼[tr((Xᵀ X)⁻¹) ‖(1 - X X.pinv) b‖²]` for `N + 1 < n`. -/
theorem integral_trace_inv_transpose_mul_mul_norm_sq_orthComplProj
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (hn : N + 1 < n) (b : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, (((X ω)ᵀ * X ω)⁻¹).trace *
        ‖(1 - X ω * (X ω).pinv).toEuclideanLin b‖ ^ 2 ∂P =
      ((N : ℝ) / ((n : ℝ) - (N : ℝ) - 1)) * (‖b‖ ^ 2 * (1 - (N : ℝ) / (n : ℝ))) :=
  (cross_term_bridge hX hn b).2

/-! ### 2. Under-parametrized `thm:LSQ`, noiseless regime, variance, and Chebyshev bounds -/

section ScalarUnder
variable (w₀ w₁ : EuclideanSpace ℝ (Fin n))
  {X : Ω → Matrix (Fin n) (Fin N) ℝ} {z : Ω → EuclideanSpace ℝ (Fin N)}
  {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → ℝ}
  (hLaw : HasLaw (fun ω ↦ (X ω, z ω, xHat ω, zHat ω))
    ((matrixNormalMeasure 0 1 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)))) P)
include hLaw

private lemma under_zero_noise_first_bridge (hNn : N ≤ n) (hn : 0 < n) :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω)) P ∧
      (∫ ω, lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω) ∂P) =
        ‖w₁ - w₀‖ ^ 2 * (1 - (N : ℝ) / (n : ℝ)) := by
  have hId := hasLaw_mn_id n N
  have hi := integrable_norm_sq_orthComplProj_matrixNormal hId (w₁ - w₀)
  have hbr := lsqScalarPointwiseLoss_prod_integral_eq w₀ w₁ hLaw 0 hi
    (Filter.Eventually.of_forall fun _ ↦ by ring)
  refine ⟨hbr.1, hbr.2.trans ?_⟩
  exact integral_norm_sq_orthComplProj_matrixNormal hId hNn hn (w₁ - w₀)

/-- Integrability of noiseless under-parametrized (`N ≤ n`, `0 < n`) scalar least-squares loss. -/
theorem integrable_lsqScalarPointwiseLoss_zero_noise_under (hNn : N ≤ n) (hn : 0 < n) :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω)) P :=
  (under_zero_noise_first_bridge w₀ w₁ hLaw hNn hn).1

/-- Expected noiseless under-parametrized (`N ≤ n`, `0 < n`) scalar least-squares loss. -/
theorem expected_lsqScalarPointwiseLoss_zero_noise_under (hNn : N ≤ n) (hn : 0 < n) :
    ∫ ω, lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω) ∂P =
      ‖w₁ - w₀‖ ^ 2 * (1 - (N : ℝ) / (n : ℝ)) :=
  (under_zero_noise_first_bridge w₀ w₁ hLaw hNn hn).2

private lemma under_zero_noise_second_bridge (hNn : N ≤ n) (hn : 0 < n) :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω) ^ 2) P ∧
      (∫ ω, lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω) ^ 2 ∂P) =
        3 * ‖w₁ - w₀‖ ^ 4 *
          (((n : ℝ) - (N : ℝ)) * ((n : ℝ) - (N : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 2))) := by
  have hId := hasLaw_mn_id n N
  have hi := (integrable_norm_pow_four_orthComplProj_matrixNormal hId (w₁ - w₀)).const_mul 3
  have hbr := sq_lsqScalarPointwiseLoss_prod_integral_eq w₀ w₁ hLaw 0 hi
    (Filter.Eventually.of_forall fun _ ↦ by ring)
  refine ⟨hbr.1, hbr.2.trans ?_⟩
  rw [integral_const_mul, integral_norm_pow_four_orthComplProj_matrixNormal hId hNn hn (w₁ - w₀)]
  ring

/-- Integrability of squared noiseless under-parametrized (`N ≤ n`, `0 < n`) scalar loss. -/
theorem integrable_sq_lsqScalarPointwiseLoss_zero_noise_under (hNn : N ≤ n) (hn : 0 < n) :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω) ^ 2) P :=
  (under_zero_noise_second_bridge w₀ w₁ hLaw hNn hn).1

/-- Exact second moment of noiseless under-parametrized (`N ≤ n`, `0 < n`) scalar loss. -/
theorem expected_sq_lsqScalarPointwiseLoss_zero_noise_under (hNn : N ≤ n) (hn : 0 < n) :
    ∫ ω, lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω) ^ 2 ∂P =
      3 * ‖w₁ - w₀‖ ^ 4 *
        (((n : ℝ) - (N : ℝ)) * ((n : ℝ) - (N : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 2))) :=
  (under_zero_noise_second_bridge w₀ w₁ hLaw hNn hn).2

private lemma under_first_moment_bridge (hn : N + 1 < n) (σ : ℝ) :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω)) P ∧
      (∫ ω, lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ∂P) =
        ‖w₁ - w₀‖ ^ 2 * (1 - (N : ℝ) / (n : ℝ)) +
          σ ^ 2 * (1 + (N : ℝ) / ((n : ℝ) - (N : ℝ) - 1)) := by
  have hId := hasLaw_mn_id n N
  have i1 := integrable_norm_sq_orthComplProj_matrixNormal hId (w₁ - w₀)
  have i2 := ((integrable_const (1 : ℝ)).fun_add
    (integrable_trace_inv_transpose_mul_matrixNormal hId hn)).const_mul (σ ^ 2)
  have hbr := lsqScalarPointwiseLoss_prod_integral_eq w₀ w₁ hLaw σ (i1.fun_add i2) (by
    filter_upwards [ae_mulVec_injective_matrixNormal hId (by omega)] with X' hX'
    rw [Matrix.trace_mul_comm X'.pinvᵀ X'.pinv,
      pinv_mul_pinv_transpose_eq_inv_transpose_mul hX'])
  refine ⟨hbr.1, hbr.2.trans ?_⟩
  rw [integral_add i1 i2, integral_norm_sq_orthComplProj_matrixNormal hId (by omega) (by omega),
    integral_const_mul, integral_add (integrable_const (1 : ℝ))
      (integrable_trace_inv_transpose_mul_matrixNormal hId hn),
    integral_const, integral_trace_inv_transpose_mul_matrixNormal hId hn]
  simp

/-- Integrability of under-parametrized (`N + 1 < n`) scalar least-squares test loss. -/
theorem integrable_lsqScalarPointwiseLoss_under (hn : N + 1 < n) (σ : ℝ) :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω)) P :=
  (under_first_moment_bridge w₀ w₁ hLaw hn σ).1

/-- Expected generalization error of under-parametrized (`N + 1 < n`) scalar least squares
(`\label{thm:LSQ}`, `ex_article.tex:336`). -/
theorem expected_lsqScalarPointwiseLoss_under (hn : N + 1 < n) (σ : ℝ) :
    ∫ ω, lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ∂P =
      ‖w₁ - w₀‖ ^ 2 * (1 - (N : ℝ) / (n : ℝ)) +
        σ ^ 2 * (1 + (N : ℝ) / ((n : ℝ) - (N : ℝ) - 1)) :=
  (under_first_moment_bridge w₀ w₁ hLaw hn σ).2

private lemma under_second_moment_bridge (hn : N + 3 < n) (σ : ℝ) :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ^ 2) P ∧
      (∫ ω, lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ^ 2 ∂P) =
        σ ^ 4 * (3 * ((n : ℝ) - 1) * ((n : ℝ) - 3) /
            (((n : ℝ) - (N : ℝ) - 1) * ((n : ℝ) - (N : ℝ) - 3))) +
          6 * σ ^ 2 * ‖w₁ - w₀‖ ^ 2 *
            (((n : ℝ) - 1) * ((n : ℝ) - (N : ℝ)) / ((n : ℝ) * ((n : ℝ) - (N : ℝ) - 1))) +
          3 * ‖w₁ - w₀‖ ^ 4 *
            (((n : ℝ) - (N : ℝ)) * ((n : ℝ) - (N : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 2))) := by
  have hId := hasLaw_mn_id n N
  let b := w₁ - w₀
  have i1 := (integrable_trace_sq_inv_transpose_mul_matrixNormal hId hn).const_mul (6 * σ ^ 4)
  have i2 := (integrable_sq_trace_inv_transpose_mul_matrixNormal hId hn).const_mul (3 * σ ^ 4)
  have i3 := (integrable_norm_pow_four_orthComplProj_matrixNormal hId b).const_mul 3
  have i4 :=
    (integrable_trace_inv_transpose_mul_mul_norm_sq_orthComplProj hId (by omega) b).const_mul
      (6 * σ ^ 2)
  have i5 := (integrable_trace_inv_transpose_mul_matrixNormal hId (by omega)).const_mul (6 * σ ^ 4)
  have i6 := (integrable_norm_sq_orthComplProj_matrixNormal hId b).const_mul (6 * σ ^ 2)
  have i7 := integrable_const (μ := μMN n N) (3 * σ ^ 4)
  have hi := (((((i1.fun_add i2).fun_add i3).fun_add i4).fun_add i5).fun_add i6).fun_add i7
  have hbr := sq_lsqScalarPointwiseLoss_prod_integral_eq w₀ w₁ hLaw σ hi (by
    filter_upwards [ae_mulVec_injective_matrixNormal hId (by omega)] with X' hX'
    have htr1 : (X'.pinvᵀ * X'.pinv).trace = ((X'ᵀ * X')⁻¹).trace := by
      rw [Matrix.trace_mul_comm X'.pinvᵀ X'.pinv, pinv_mul_pinv_transpose_eq_inv_transpose_mul hX']
    have htr2 : ((X'.pinvᵀ * X'.pinv) * (X'.pinvᵀ * X'.pinv)).trace =
        (((X'ᵀ * X')⁻¹) * ((X'ᵀ * X')⁻¹)).trace := by
      rw [Matrix.mul_assoc X'.pinvᵀ, Matrix.trace_mul_comm X'.pinvᵀ,
        ← Matrix.mul_assoc X'.pinv, Matrix.mul_assoc (X'.pinv * X'.pinvᵀ),
        pinv_mul_pinv_transpose_eq_inv_transpose_mul hX']
    dsimp only [b]; rw [htr1, htr2]; ring)
  refine ⟨hbr.1, hbr.2.trans ?_⟩
  rw [integral_add (((((i1.fun_add i2).fun_add i3).fun_add i4).fun_add i5).fun_add i6) i7,
    integral_add ((((i1.fun_add i2).fun_add i3).fun_add i4).fun_add i5) i6,
    integral_add (((i1.fun_add i2).fun_add i3).fun_add i4) i5,
    integral_add ((i1.fun_add i2).fun_add i3) i4,
    integral_add (i1.fun_add i2) i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const,
    integral_trace_sq_inv_transpose_mul_matrixNormal hId hn,
    integral_sq_trace_inv_transpose_mul_matrixNormal hId hn,
    integral_norm_pow_four_orthComplProj_matrixNormal hId (by omega) (by omega) b,
    integral_trace_inv_transpose_mul_mul_norm_sq_orthComplProj hId (by omega) b,
    integral_trace_inv_transpose_mul_matrixNormal hId (by omega),
    integral_norm_sq_orthComplProj_matrixNormal hId (by omega) (by omega) b]
  have : (N : ℝ) + 3 < n := by exact_mod_cast hn
  simp only [probReal_univ, one_smul]
  dsimp only [b]
  field_simp [(by linarith : (n : ℝ) - N - 1 ≠ 0), (by linarith : (n : ℝ) - N - 3 ≠ 0),
    (by linarith : (n : ℝ) - N ≠ 0), (by linarith : (n : ℝ) ≠ 0),
    (by linarith : (n : ℝ) + 2 ≠ 0)]
  ring

/-- Integrability of squared under-parametrized (`N + 3 < n`) scalar least-squares loss. -/
theorem integrable_sq_lsqScalarPointwiseLoss_under (hn : N + 3 < n) (σ : ℝ) :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ^ 2) P :=
  (under_second_moment_bridge w₀ w₁ hLaw hn σ).1

/-- Exact second moment of under-parametrized (`N + 3 < n`) scalar least-squares test loss
(`\label{thm:LSQ}`, `ex_article.tex:339–340`). -/
theorem expected_sq_lsqScalarPointwiseLoss_under (hn : N + 3 < n) (σ : ℝ) :
    ∫ ω, lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ^ 2 ∂P =
      σ ^ 4 * (3 * ((n : ℝ) - 1) * ((n : ℝ) - 3) /
          (((n : ℝ) - (N : ℝ) - 1) * ((n : ℝ) - (N : ℝ) - 3))) +
        6 * σ ^ 2 * ‖w₁ - w₀‖ ^ 2 *
          (((n : ℝ) - 1) * ((n : ℝ) - (N : ℝ)) / ((n : ℝ) * ((n : ℝ) - (N : ℝ) - 1))) +
        3 * ‖w₁ - w₀‖ ^ 4 *
          (((n : ℝ) - (N : ℝ)) * ((n : ℝ) - (N : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 2))) :=
  (under_second_moment_bridge w₀ w₁ hLaw hn σ).2

/-- `MemLp ... 2 P` for under-parametrized (`N + 3 < n`) scalar least-squares loss. -/
theorem memLp_two_lsqScalarPointwiseLoss_under (hn : N + 3 < n) (σ : ℝ) :
    MemLp (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω)) 2 P :=
  (memLp_two_iff_integrable_sq ((by fun_prop : Measurable fun p : Matrix (Fin n) (Fin N) ℝ ×
      EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n) × ℝ ↦ lsqScalarPointwiseLoss w₀ w₁
      σ p.1 p.2.1 p.2.2.1 p.2.2.2).aestronglyMeasurable.comp_aemeasurable
    hLaw.aemeasurable)).mpr (integrable_sq_lsqScalarPointwiseLoss_under w₀ w₁ hLaw hn σ)

/-- Exact variance of under-parametrized (`N + 3 < n`) scalar least-squares test loss. -/
theorem variance_lsqScalarPointwiseLoss_under [IsProbabilityMeasure P] (hn : N + 3 < n) (σ : ℝ) :
    variance (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω)) P =
      2 * σ ^ 4 * ((n : ℝ) - 1) * (((n : ℝ) - (N : ℝ)) * ((n : ℝ) - 4) + 3) /
          (((n : ℝ) - (N : ℝ) - 1) ^ 2 * ((n : ℝ) - (N : ℝ) - 3)) +
        4 * σ ^ 2 * ‖w₁ - w₀‖ ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) - (N : ℝ)) /
          ((n : ℝ) * ((n : ℝ) - (N : ℝ) - 1)) +
        2 * ‖w₁ - w₀‖ ^ 4 * ((n : ℝ) - (N : ℝ)) *
            ((n : ℝ) * ((n : ℝ) - (N : ℝ) + 2) + (N : ℝ)) /
          ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) := by
  rw [variance_eq_sub (memLp_two_lsqScalarPointwiseLoss_under w₀ w₁ hLaw hn σ)]
  change (∫ ω, lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ^ 2 ∂P) -
      (∫ ω, lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ∂P) ^ 2 = _
  rw [expected_sq_lsqScalarPointwiseLoss_under w₀ w₁ hLaw hn σ,
    expected_lsqScalarPointwiseLoss_under w₀ w₁ hLaw (by omega) σ]
  have : (N : ℝ) + 3 < n := by exact_mod_cast hn
  field_simp [(by linarith : (n : ℝ) - N - 1 ≠ 0), (by linarith : (n : ℝ) - N - 3 ≠ 0),
    (by linarith : (n : ℝ) ≠ 0), (by linarith : (n : ℝ) + 2 ≠ 0)]
  ring

/-- Chebyshev tail bound for under-parametrized (`N + 3 < n`) scalar least-squares test loss. -/
theorem chebyshev_lsqScalarPointwiseLoss_under [IsProbabilityMeasure P] (hn : N + 3 < n) (σ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) -
        (‖w₁ - w₀‖ ^ 2 * (1 - (N : ℝ) / (n : ℝ)) +
          σ ^ 2 * (1 + (N : ℝ) / ((n : ℝ) - (N : ℝ) - 1)))|} ≤
      (2 * σ ^ 4 * ((n : ℝ) - 1) * (((n : ℝ) - (N : ℝ)) * ((n : ℝ) - 4) + 3) /
            (((n : ℝ) - (N : ℝ) - 1) ^ 2 * ((n : ℝ) - (N : ℝ) - 3)) +
          4 * σ ^ 2 * ‖w₁ - w₀‖ ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) - (N : ℝ)) /
            ((n : ℝ) * ((n : ℝ) - (N : ℝ) - 1)) +
          2 * ‖w₁ - w₀‖ ^ 4 * ((n : ℝ) - (N : ℝ)) *
              ((n : ℝ) * ((n : ℝ) - (N : ℝ) + 2) + (N : ℝ)) /
            ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) / ε ^ 2 := by
  have h := chebyshev_real_of_memLp (memLp_two_lsqScalarPointwiseLoss_under w₀ w₁ hLaw hn σ) hε
  rwa [expected_lsqScalarPointwiseLoss_under w₀ w₁ hLaw (by omega) σ,
    variance_lsqScalarPointwiseLoss_under w₀ w₁ hLaw hn σ] at h

/-- High-probability (`1 - δ`) Chebyshev bound for under-parametrized (`N + 3 < n`) scalar least
squares. -/
theorem chebyshev_one_sub_delta_lsqScalarPointwiseLoss_under [IsProbabilityMeasure P]
    (hn : N + 3 < n) (σ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ≤
      (‖w₁ - w₀‖ ^ 2 * (1 - (N : ℝ) / (n : ℝ)) +
        σ ^ 2 * (1 + (N : ℝ) / ((n : ℝ) - (N : ℝ) - 1))) +
        Real.sqrt ((2 * σ ^ 4 * ((n : ℝ) - 1) * (((n : ℝ) - (N : ℝ)) * ((n : ℝ) - 4) + 3) /
              (((n : ℝ) - (N : ℝ) - 1) ^ 2 * ((n : ℝ) - (N : ℝ) - 3)) +
            4 * σ ^ 2 * ‖w₁ - w₀‖ ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) - (N : ℝ)) /
              ((n : ℝ) * ((n : ℝ) - (N : ℝ) - 1)) +
            2 * ‖w₁ - w₀‖ ^ 4 * ((n : ℝ) - (N : ℝ)) *
                ((n : ℝ) * ((n : ℝ) - (N : ℝ) + 2) + (N : ℝ)) /
              ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) / δ)} := by
  have h := chebyshev_one_sub_delta_of_memLp
    (memLp_two_lsqScalarPointwiseLoss_under w₀ w₁ hLaw hn σ) hδ
  rwa [expected_lsqScalarPointwiseLoss_under w₀ w₁ hLaw (by omega) σ,
    variance_lsqScalarPointwiseLoss_under w₀ w₁ hLaw hn σ] at h

/-- `MemLp ... 2 P` for noiseless under-parametrized (`N ≤ n`, `0 < n`) scalar least squares. -/
theorem memLp_two_lsqScalarPointwiseLoss_zero_noise_under (hNn : N ≤ n) (hn : 0 < n) :
    MemLp (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω)) 2 P :=
  (memLp_two_iff_integrable_sq ((by fun_prop : Measurable fun p : Matrix (Fin n) (Fin N) ℝ ×
      EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n) × ℝ ↦ lsqScalarPointwiseLoss w₀ w₁
      0 p.1 p.2.1 p.2.2.1 p.2.2.2).aestronglyMeasurable.comp_aemeasurable
    hLaw.aemeasurable)).mpr
    (integrable_sq_lsqScalarPointwiseLoss_zero_noise_under w₀ w₁ hLaw hNn hn)

/-- Exact variance of noiseless under-parametrized (`N ≤ n`, `0 < n`) scalar least-squares loss. -/
theorem variance_lsqScalarPointwiseLoss_zero_noise_under [IsProbabilityMeasure P] (hNn : N ≤ n)
    (hn : 0 < n) :
    variance (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω)) P =
      2 * ‖w₁ - w₀‖ ^ 4 * ((n : ℝ) - (N : ℝ)) *
          ((n : ℝ) * ((n : ℝ) - (N : ℝ) + 2) + (N : ℝ)) /
        ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) := by
  rw [variance_eq_sub (memLp_two_lsqScalarPointwiseLoss_zero_noise_under w₀ w₁ hLaw hNn hn)]
  change (∫ ω, lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω) ^ 2 ∂P) -
      (∫ ω, lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω) ∂P) ^ 2 = _
  rw [expected_sq_lsqScalarPointwiseLoss_zero_noise_under w₀ w₁ hLaw hNn hn,
    expected_lsqScalarPointwiseLoss_zero_noise_under w₀ w₁ hLaw hNn hn]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn_ne, hn2_ne]; ring

/-- Chebyshev tail bound for noiseless under-parametrized (`N ≤ n`, `0 < n`) scalar least
squares. -/
theorem chebyshev_lsqScalarPointwiseLoss_zero_noise_under [IsProbabilityMeasure P] (hNn : N ≤ n)
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω) -
        ‖w₁ - w₀‖ ^ 2 * (1 - (N : ℝ) / (n : ℝ))|} ≤
      (2 * ‖w₁ - w₀‖ ^ 4 * ((n : ℝ) - (N : ℝ)) *
          ((n : ℝ) * ((n : ℝ) - (N : ℝ) + 2) + (N : ℝ)) /
        ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) / ε ^ 2 := by
  have h := chebyshev_real_of_memLp
    (memLp_two_lsqScalarPointwiseLoss_zero_noise_under w₀ w₁ hLaw hNn hn) hε
  rwa [expected_lsqScalarPointwiseLoss_zero_noise_under w₀ w₁ hLaw hNn hn,
    variance_lsqScalarPointwiseLoss_zero_noise_under w₀ w₁ hLaw hNn hn] at h

/-- High-probability (`1 - δ`) Chebyshev bound for noiseless under-parametrized (`N ≤ n`, `0 < n`)
scalar least squares. -/
theorem chebyshev_one_sub_delta_lsqScalarPointwiseLoss_zero_noise_under [IsProbabilityMeasure P]
    (hNn : N ≤ n) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω) ≤
      ‖w₁ - w₀‖ ^ 2 * (1 - (N : ℝ) / (n : ℝ)) +
        Real.sqrt ((2 * ‖w₁ - w₀‖ ^ 4 * ((n : ℝ) - (N : ℝ)) *
            ((n : ℝ) * ((n : ℝ) - (N : ℝ) + 2) + (N : ℝ)) /
          ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) / δ)} := by
  have h := chebyshev_one_sub_delta_of_memLp
    (memLp_two_lsqScalarPointwiseLoss_zero_noise_under w₀ w₁ hLaw hNn hn) hδ
  rwa [expected_lsqScalarPointwiseLoss_zero_noise_under w₀ w₁ hLaw hNn hn,
    variance_lsqScalarPointwiseLoss_zero_noise_under w₀ w₁ hLaw hNn hn] at h
end ScalarUnder

private lemma integrable_norm_sq_mul_one_sub_mul_pinv (A : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun X' : Matrix (Fin n) (Fin N) ℝ ↦ ‖A * (1 - X' * X'.pinv)‖ ^ 2) (μMN n N) := by
  simp_rw [norm_sq_mul_one_sub_mul_pinv_eq_sum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_norm_sq_orthComplProj_matrixNormal (hasLaw_mn_id n N) (WithLp.toLp 2 (A i))

private lemma integral_norm_sq_mul_one_sub_mul_pinv (A : Matrix (Fin m) (Fin n) ℝ)
    (hNn : N ≤ n) (hn : 0 < n) :
    ∫ X' : Matrix (Fin n) (Fin N) ℝ, ‖A * (1 - X' * X'.pinv)‖ ^ 2 ∂μMN n N =
      ‖A‖ ^ 2 * (1 - (N : ℝ) / (n : ℝ)) := by
  have hId := hasLaw_mn_id n N
  simp_rw [norm_sq_mul_one_sub_mul_pinv_eq_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_norm_sq_orthComplProj_matrixNormal hId (WithLp.toLp 2 (A i))]
  simp_rw [integral_norm_sq_orthComplProj_matrixNormal hId hNn hn, ← Finset.sum_mul,
    frobenius_norm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

section MultiUnder
variable (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
  {X : Ω → Matrix (Fin n) (Fin N) ℝ} {Z : Ω → Matrix (Fin m) (Fin N) ℝ}
  {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → EuclideanSpace ℝ (Fin m)}
  (hLaw : HasLaw (fun ω ↦ (X ω, Z ω, xHat ω, zHat ω))
    ((matrixNormalMeasure 0 1 1).prod ((matrixNormalMeasure 0 1 1).prod
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin m)))))) P)
include hLaw

private lemma under_multi_moment_bridge (hn : N + 1 < n) :
    Integrable (fun ω ↦ lsqPointwiseLoss W₀ W₁ σ (X ω) (Z ω) (xHat ω) (zHat ω)) P ∧
      (∫ ω, lsqPointwiseLoss W₀ W₁ σ (X ω) (Z ω) (xHat ω) (zHat ω) ∂P) =
        ‖W₁ - W₀‖ ^ 2 * (1 - (N : ℝ) / (n : ℝ)) +
          (m : ℝ) * σ ^ 2 * (1 + (N : ℝ) / ((n : ℝ) - (N : ℝ) - 1)) := by
  have hId := hasLaw_mn_id n N
  have i1 := integrable_norm_sq_mul_one_sub_mul_pinv (N := N) (W₁ - W₀)
  have i2 := ((integrable_const (1 : ℝ)).fun_add
    (integrable_trace_inv_transpose_mul_matrixNormal hId hn)).const_mul ((m : ℝ) * σ ^ 2)
  have hbr := lsqPointwiseLoss_prod_integral_eq W₀ W₁ σ hLaw (i1.fun_add i2) (by
    filter_upwards [ae_mulVec_injective_matrixNormal hId (by omega)] with X' hX'
    rw [Matrix.trace_mul_comm X'.pinvᵀ X'.pinv,
      pinv_mul_pinv_transpose_eq_inv_transpose_mul hX'])
  refine ⟨hbr.1, hbr.2.trans ?_⟩
  rw [integral_add i1 i2,
    integral_norm_sq_mul_one_sub_mul_pinv (N := N) (W₁ - W₀) (by omega) (by omega),
    integral_const_mul, integral_add (integrable_const (1 : ℝ))
      (integrable_trace_inv_transpose_mul_matrixNormal hId hn),
    integral_const, integral_trace_inv_transpose_mul_matrixNormal hId hn]
  simp

/-- Integrability of under-parametrized (`N + 1 < n`) multi-output least-squares loss. -/
theorem integrable_lsqPointwiseLoss_under (hn : N + 1 < n) :
    Integrable (fun ω ↦ lsqPointwiseLoss W₀ W₁ σ (X ω) (Z ω) (xHat ω) (zHat ω)) P :=
  (under_multi_moment_bridge W₀ W₁ σ hLaw hn).1

/-- Expected generalization error of under-parametrized (`N + 1 < n`) multi-output least squares
(`\label{thm:LSQ}`, `ex_article.tex:336`). -/
theorem expected_lsqPointwiseLoss_under (hn : N + 1 < n) :
    ∫ ω, lsqPointwiseLoss W₀ W₁ σ (X ω) (Z ω) (xHat ω) (zHat ω) ∂P =
      ‖W₁ - W₀‖ ^ 2 * (1 - (N : ℝ) / (n : ℝ)) +
        (m : ℝ) * σ ^ 2 * (1 + (N : ℝ) / ((n : ℝ) - (N : ℝ) - 1)) :=
  (under_multi_moment_bridge W₀ W₁ σ hLaw hn).2
end MultiUnder

end Papers.arxiv_2405_02462
