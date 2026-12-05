module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhao Zhang, Zhecheng Sheng, Zhexiao Lin,
   Chen Jiang, Dongyeop Kang, "BBScoreV2: Learning Time-Evolution and Latent Alignment from
   Stochastic Representation", arXiv:2405.17764 (v4), https://arxiv.org/abs/2405.17764. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2405_17764.Model
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Contrastive Learning Sequence Encoder (`arXiv:2405.17764v4`, Section 3.2)

This module formalizes the Contrastive Learning (CL) sequence encoder objective and its isotropic
Brownian-bridge marginal distribution properties from Zhang, Sheng, Lin, Jiang, and Kang
(`arXiv:2405.17764v4`, Section 3.2, Eqs. (1)–(2)), proved under standard Lean axioms:

1. **Isotropic Brownian-bridge marginal variance and triplet score (`clMarginalVar`,
   `clTripletScore`)**:
   - The marginal conditional variance `σ² = t * (T - t) / T` and the triplet compatibility score
     `d(x₀, x_t, x_T; f) = -(1 / (2 σ²)) ‖f(x_t) - ((1 - t / T) f(x₀) + (t / T) f(x_T))‖₂²`,
     establishing nonpositivity for `0 < t < T`, exact vanishing if and only if `f(x_t)` lies on
     the linear endpoint chord `seqMeanAt (f x₀) (f xT) T t`, exact equality with the log-density
     ratio of `N(seqMeanAt (f x₀) (f xT) T t, σ² I_d)` relative to its mode, and the marginal
     Gaussian law of `bridgeSeqProcess` under `Wmat = 1`.
2. **Sample, time-indexed batch, empirical batch, and population InfoNCE losses (`clSampleLoss`,
   `clTimedSampleLoss`, `clBatchContrastiveLoss`, `clExpectedLoss`, `clTimedExpectedLoss`)**:
   - Fixed-time contrastive sample loss `clSampleLoss` and batch average `clBatchContrastiveLoss`
     over `B : Finset (X × X × X)`, together with the time-indexed batch generalization
     `clTimedSampleLoss` over `B : Finset (X × ℝ × X × X)` in which each sampled tuple
     `(x₀', t', xt', xT') ∈ B` carries its own interior time `t'`.
   - Log-sum-exp decompositions, nonnegativity whenever the positive anchor tuple belongs to `B`,
     and exact vanishing if and only if `B` is the singleton containing the positive tuple.
   - Population expectation contrastive losses `clExpectedLoss` and `clTimedExpectedLoss` matching
     `L_CL = E[-log(exp d(x₀, x_t, x_T; f) / ∑ exp d(x₀', x_{t'}', x_T'; f))]`, with nonnegativity
     under almost-sure batch membership.
3. **Concrete two-dimensional witness (`exists_fin2_clTimedSampleLoss_pos`)**:
   - Explicit `Fin 2` witness exhibiting a positive chord-aligned anchor with zero triplet score
     and strictly positive multi-sample contrastive loss.

## Main declarations

* `Papers.«arxiv-2405.17764».clMarginalVar`, `Papers.«arxiv-2405.17764».clMarginalVar_pos`
* `Papers.«arxiv-2405.17764».clTripletScore`, `Papers.«arxiv-2405.17764».clTripletScore_nonpos`,
  `Papers.«arxiv-2405.17764».clTripletScore_eq_zero_iff`,
  `Papers.«arxiv-2405.17764».clTripletScore_eq_log_gaussian_ratio`,
  `Papers.«arxiv-2405.17764».hasLaw_bridgeSeqProcess_eval_one`
* `Papers.«arxiv-2405.17764».clSampleLoss`, `Papers.«arxiv-2405.17764».clSampleLoss_nonneg`,
  `Papers.«arxiv-2405.17764».clSampleLoss_eq_zero_iff`,
  `Papers.«arxiv-2405.17764».clBatchContrastiveLoss`,
  `Papers.«arxiv-2405.17764».clBatchContrastiveLoss_nonneg`
* `Papers.«arxiv-2405.17764».clTimedSampleLoss`,
  `Papers.«arxiv-2405.17764».clTimedSampleLoss_nonneg`,
  `Papers.«arxiv-2405.17764».clTimedSampleLoss_eq_zero_iff`
* `Papers.«arxiv-2405.17764».clExpectedLoss`, `Papers.«arxiv-2405.17764».clExpectedLoss_nonneg`,
  `Papers.«arxiv-2405.17764».clTimedExpectedLoss`,
  `Papers.«arxiv-2405.17764».clTimedExpectedLoss_nonneg`
* `Papers.«arxiv-2405.17764».exists_fin2_clTimedSampleLoss_pos`

## Source correspondence

* `acl_latex.tex` (`arXiv:2405.17764v4`, EMNLP 2025, Section 3.2 `Contrastive learning encoder`,
  Eqs. (1)–(2)).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_17764

/-! ### Isotropic Brownian-Bridge Variance and Triplet Compatibility Score -/

section CLEncoder

/-- Marginal conditional variance `σ² = t * (T - t) / T` of a standard Brownian bridge on `[0, T]`
at time `t`. -/
def clMarginalVar (T t : ℝ) : ℝ :=
  t * (T - t) / T

/-- Unfolding lemma for `clMarginalVar`. -/
theorem clMarginalVar_def (T t : ℝ) : clMarginalVar T t = t * (T - t) / T := by rfl

/-- At `t = 0`, `clMarginalVar T 0` equals `0`. -/
@[simp, grind =]
theorem clMarginalVar_zero (T : ℝ) : clMarginalVar T 0 = 0 := by
  simp [clMarginalVar_def]

/-- At `t = T`, `clMarginalVar T T` equals `0`. -/
@[simp, grind =]
theorem clMarginalVar_self (T : ℝ) : clMarginalVar T T = 0 := by
  simp [clMarginalVar_def]

/-- Nonnegativity of `clMarginalVar T t` for `0 ≤ t ≤ T`. -/
theorem clMarginalVar_nonneg {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    0 ≤ clMarginalVar T t := by
  have hT : 0 ≤ T := le_trans ht htT
  have hsub : 0 ≤ T - t := sub_nonneg.mpr htT
  rw [clMarginalVar_def]
  positivity

/-- Strict positivity of `clMarginalVar T t` on the open interior `0 < t < T`. -/
theorem clMarginalVar_pos {T t : ℝ} (ht : 0 < t) (htT : t < T) :
    0 < clMarginalVar T t := by
  have hT : 0 < T := lt_trans ht htT
  have hsub : 0 < T - t := sub_pos.mpr htT
  rw [clMarginalVar_def]
  positivity

/-- Contrastive learning triplet compatibility score
`d(x₀, x_t, x_T; f) = -(1 / (2 σ²)) ‖f(x_t) - ((1 - t / T) f(x₀) + (t / T) f(x_T))‖₂²`
with `σ² = clMarginalVar T t`. -/
def clTripletScore {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T t : ℝ) (x₀ xt xT : X) : ℝ :=
  -(1 / (2 * clMarginalVar T t)) *
    ∑ r : Fin d, (f xt r - ((1 - t / T) * f x₀ r + (t / T) * f xT r)) ^ 2

/-- Unfolding lemma for `clTripletScore`. -/
theorem clTripletScore_def {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T t : ℝ) (x₀ xt xT : X) :
    clTripletScore f T t x₀ xt xT =
      -(1 / (2 * clMarginalVar T t)) *
        ∑ r : Fin d, (f xt r - ((1 - t / T) * f x₀ r + (t / T) * f xT r)) ^ 2 := by rfl

/-- Rewrites `clTripletScore` at an integer horizon `T : ℕ` in terms of `seqMeanAt`. -/
theorem clTripletScore_eq_seqMeanAt {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T : ℕ) (t : ℝ)
    (x₀ xt xT : X) :
    clTripletScore f (T : ℝ) t x₀ xt xT =
      -(1 / (2 * clMarginalVar (T : ℝ) t)) *
        ∑ r : Fin d, (f xt r - seqMeanAt (f x₀) (f xT) T t r) ^ 2 := by
  rw [clTripletScore_def]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [seqMeanAt_eq_convex]

/-- Nonpositivity of `clTripletScore` for `0 < t < T`. -/
theorem clTripletScore_nonpos {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) {T t : ℝ}
    (ht : 0 < t) (htT : t < T) (x₀ xt xT : X) :
    clTripletScore f T t x₀ xt xT ≤ 0 := by
  have hvar : 0 < clMarginalVar T t := clMarginalVar_pos ht htT
  have hcoeff : 0 ≤ 1 / (2 * clMarginalVar T t) := by positivity
  have hsum : 0 ≤ ∑ r : Fin d, (f xt r - ((1 - t / T) * f x₀ r + (t / T) * f xT r)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [clTripletScore_def, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg hcoeff hsum)

/-- For `0 < t < T`, `clTripletScore f T t x₀ xt xT = 0` holds if and only if `f xt` equals the
convex endpoint interpolation `(1 - t / T) * f x₀ + (t / T) * f xT` coordinatewise. -/
theorem clTripletScore_eq_zero_iff_real {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) {T t : ℝ}
    (ht : 0 < t) (htT : t < T) (x₀ xt xT : X) :
    clTripletScore f T t x₀ xt xT = 0 ↔
      ∀ r : Fin d, f xt r = (1 - t / T) * f x₀ r + (t / T) * f xT r := by
  have hvar : 0 < clMarginalVar T t := clMarginalVar_pos ht htT
  have hcoeff_pos : 0 < 1 / (2 * clMarginalVar T t) := by positivity
  have hcoeff_ne : -(1 / (2 * clMarginalVar T t)) ≠ 0 := neg_ne_zero.mpr hcoeff_pos.ne'
  rw [clTripletScore_def, mul_eq_zero, or_iff_right hcoeff_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h r ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h r (Finset.mem_univ r))), fun h r _ ↦ ?_⟩
  rw [h r, sub_self, sq, mul_zero]

/-- For `T : ℕ` and `0 < t < T`, `clTripletScore f T t x₀ xt xT = 0` holds if and only if
`f xt = seqMeanAt (f x₀) (f xT) T t`. -/
theorem clTripletScore_eq_zero_iff {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) {T : ℕ} {t : ℝ}
    (ht : 0 < t) (htT : t < (T : ℝ)) (x₀ xt xT : X) :
    clTripletScore f (T : ℝ) t x₀ xt xT = 0 ↔ f xt = seqMeanAt (f x₀) (f xT) T t := by
  rw [clTripletScore_eq_zero_iff_real f ht htT x₀ xt xT, funext_iff]
  refine forall_congr' fun r ↦ ?_
  rw [seqMeanAt_eq_convex]

/-- **Isotropic Gaussian log-density ratio identity (real horizon)**: for `0 < t < T`,
`clTripletScore f T t x₀ xt xT` equals the log-ratio of the isotropic multivariate Gaussian density
`N(μ, clMarginalVar T t • I_d)` at `f xt` versus its mode `μ`. -/
theorem clTripletScore_eq_log_gaussian_ratio_real {X : Type*} {d : ℕ} (f : X → Fin d → ℝ)
    {T t : ℝ} (ht : 0 < t) (htT : t < T) (x₀ xt xT : X) :
    let μ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun r ↦ (1 - t / T) * f x₀ r + (t / T) * f xT r)
    let covMat : Matrix (Fin d) (Fin d) ℝ :=
      clMarginalVar T t • (1 : Matrix (Fin d) (Fin d) ℝ)
    clTripletScore f T t x₀ xt xT =
      Real.log (multivariateGaussianPDFReal μ covMat (WithLp.toLp 2 (f xt)) /
        multivariateGaussianPDFReal μ covMat μ) := by
  intro μ covMat
  have hvar : 0 < clMarginalVar T t := clMarginalVar_pos ht htT
  have hcov : covMat.PosDef := Matrix.PosDef.one.smul hvar
  have hconst_pos :
      0 < (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * covMat.det ^ (-(1 : ℝ) / 2) := by
    have hdet : 0 < covMat.det := hcov.det_pos
    positivity
  have hmode :
      multivariateGaussianPDFReal μ covMat μ =
        (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * covMat.det ^ (-(1 : ℝ) / 2) := by
    simp [multivariateGaussianPDFReal_def]
  have hratio :
      multivariateGaussianPDFReal μ covMat (WithLp.toLp 2 (f xt)) /
        multivariateGaussianPDFReal μ covMat μ =
        Real.exp (-⟪WithLp.toLp 2 (f xt) - μ,
          covMat⁻¹.toEuclideanLin (WithLp.toLp 2 (f xt) - μ)⟫ / 2) := by
    rw [hmode, multivariateGaussianPDFReal_def, mul_div_cancel_left₀ _ hconst_pos.ne']
  have hquad :
      ⟪WithLp.toLp 2 (f xt) - μ, covMat⁻¹.toEuclideanLin (WithLp.toLp 2 (f xt) - μ)⟫ =
        (clMarginalVar T t)⁻¹ *
          ∑ r : Fin d, (f xt r - ((1 - t / T) * f x₀ r + (t / T) * f xT r)) ^ 2 := by
    rw [← mahalanobisSq_def, mahalanobisSq_smul_left hvar μ 1 (WithLp.toLp 2 (f xt)),
      mahalanobisSq_one, EuclideanSpace.real_norm_sq_eq]
    congr 1
  rw [hratio, Real.log_exp, hquad, clTripletScore_def]
  field_simp [hvar.ne']

/-- **Isotropic Gaussian log-density ratio identity**: for `T : ℕ` and `0 < t < T`,
`clTripletScore f T t x₀ xt xT` equals the log-ratio of the isotropic multivariate Gaussian density
`N(seqMeanAt (f x₀) (f xT) T t, clMarginalVar T t • I_d)` at `f xt` versus its mode. -/
theorem clTripletScore_eq_log_gaussian_ratio {X : Type*} {d : ℕ} (f : X → Fin d → ℝ)
    {T : ℕ} {t : ℝ} (ht : 0 < t) (htT : t < (T : ℝ)) (x₀ xt xT : X) :
    let μ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (seqMeanAt (f x₀) (f xT) T t)
    let covMat : Matrix (Fin d) (Fin d) ℝ :=
      clMarginalVar (T : ℝ) t • (1 : Matrix (Fin d) (Fin d) ℝ)
    clTripletScore f (T : ℝ) t x₀ xt xT =
      Real.log (multivariateGaussianPDFReal μ covMat (WithLp.toLp 2 (f xt)) /
        multivariateGaussianPDFReal μ covMat μ) := by
  intro μ covMat
  have hμ : μ = WithLp.toLp 2 (fun r ↦ (1 - t / (T : ℝ)) * f x₀ r + (t / (T : ℝ)) * f xT r) := by
    ext r
    exact seqMeanAt_eq_convex (f x₀) (f xT) T t r
  simpa only [← hμ] using clTripletScore_eq_log_gaussian_ratio_real f ht htT x₀ xt xT

/-- **Isotropic Brownian bridge marginal law**: when `Wmat = 1` (corresponding to `Σ = I_d`),
the time-`t` slice of `bridgeSeqProcess T d s₀ sT 1 W` has the isotropic multivariate Gaussian law
`N(seqMeanAt s₀ sT T t, clMarginalVar T t • I_d)`. -/
theorem hasLaw_bridgeSeqProcess_eval_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T)
    (s₀ sT : Fin d → ℝ) (t : Fin (T + 1)) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (bridgeSeqProcess T d s₀ sT 1 W ω t))
      (multivariateGaussian (WithLp.toLp 2 (seqMeanAt s₀ sT T (t.1 : ℝ)))
        (clMarginalVar (T : ℝ) (t.1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have := hW.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
  · have ht_eq : t = 0 := Fin.ext ht0
    subst ht_eq
    have hmean : seqMeanAt s₀ sT T ((0 : Fin (T + 1)).1 : ℝ) = s₀ := by
      simp [seqMeanAt_zero]
    rw [hmean, Fin.val_zero, Nat.cast_zero, clMarginalVar_zero, zero_smul,
      TauCeti.Probability.multivariateGaussian_zero_right]
    have hconst : HasLaw (fun _ : Ω ↦ WithLp.toLp 2 s₀)
        (Measure.dirac (WithLp.toLp 2 s₀)) P := ⟨measurable_const.aemeasurable, by simp⟩
    refine hconst.congr ?_
    filter_upwards [ae_bridgeSeqProcess_zero hW s₀ sT 1] with ω h0
    rw [h0]
  · by_cases htT : t.1 = T
    · have ht_eq : t = Fin.last T := Fin.ext htT
      subst ht_eq
      have hT_ne : T ≠ 0 := by omega
      have hmean : seqMeanAt s₀ sT T ((Fin.last T).1 : ℝ) = sT := by
        simpa using seqMeanAt_self s₀ sT hT_ne
      rw [hmean, Fin.val_last, clMarginalVar_self, zero_smul,
        TauCeti.Probability.multivariateGaussian_zero_right]
      have hfun : (fun ω ↦ WithLp.toLp 2 (bridgeSeqProcess T d s₀ sT 1 W ω (Fin.last T))) =
          fun _ ↦ WithLp.toLp 2 sT := by
        ext ω r
        rw [bridgeSeqProcess_last (by omega)]
      rw [hfun]
      exact ⟨measurable_const.aemeasurable, by simp⟩
    · have ht_lt : t.1 < T := by omega
      let j : Fin (T - 1) := ⟨t.1 - 1, by omega⟩
      have hj_succ : (⟨j.1 + 1, by omega⟩ : Fin (T + 1)) = t := by
        ext
        dsimp [j]
        omega
      have hj_nat : j.1 + 1 = t.1 := by
        dsimp [j]
        omega
      have hj_cast : (j.1 : ℝ) + 1 = (t.1 : ℝ) := by
        exact_mod_cast hj_nat
      have hmat := hasLaw_seqInteriorMatrix_bridgeSeqProcess hW hT s₀ sT 1
      have hcol_meas : Measurable (fun X : Matrix (Fin d) (Fin (T - 1)) ℝ ↦
          (WithLp.toLp 2 fun r : Fin d ↦ X r j : EuclideanSpace ℝ (Fin d))) := by fun_prop
      have h1_eq : (1 : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
        simp
      have hcol_law : HasLaw (fun X : Matrix (Fin d) (Fin (T - 1)) ℝ ↦
            (WithLp.toLp 2 fun r : Fin d ↦ X r j : EuclideanSpace ℝ (Fin d)))
          (multivariateGaussian (WithLp.toLp 2 fun r : Fin d ↦ seqMeanMatrixOf s₀ sT T r j)
            (bridgeCovMatrix T j j • (1 : Matrix (Fin d) (Fin d) ℝ)))
          (matrixNormalMeasure (seqMeanMatrixOf s₀ sT T)
            ((1 : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ)
            (bridgeCovMatrix T)) := by
        refine ⟨hcol_meas.aemeasurable, ?_⟩
        rw [h1_eq]
        exact map_col_matrixNormalMeasure (seqMeanMatrixOf s₀ sT T)
          Matrix.PosSemidef.one (bridgeCovMatrix_posDef hT).posSemidef j
      have hcomp := hcol_law.fun_comp hmat
      have hmean_eq : (WithLp.toLp 2 fun r : Fin d ↦ seqMeanMatrixOf s₀ sT T r j) =
          WithLp.toLp 2 (seqMeanAt s₀ sT T (t.1 : ℝ)) := by
        ext r
        simp [seqMeanMatrixOf_apply, hj_cast]
      have hvar_eq : bridgeCovMatrix T j j = clMarginalVar (T : ℝ) (t.1 : ℝ) := by
        simp [bridgeCovMatrix_apply, clMarginalVar_def, hj_cast]
      have hfn_eq : (fun ω ↦ (WithLp.toLp 2 fun r : Fin d ↦
            seqInteriorMatrix (bridgeSeqProcess T d s₀ sT 1 W ω) r j)) =
          fun ω ↦ WithLp.toLp 2 (bridgeSeqProcess T d s₀ sT 1 W ω t) := by
        ext ω r
        simp [seqInteriorMatrix_apply, hj_succ]
      rwa [hmean_eq, hvar_eq, hfn_eq] at hcomp

/-! ### InfoNCE Sample, Timed-Batch, Empirical-Batch, and Population Losses -/

/-- Contrastive learning sample loss
`-log (exp (d(x₀, x_t, x_T; f)) / ∑_{(x₀', x_t', x_T') ∈ B} exp (d(x₀', x_t', x_T'; f)))`
for a triplet `(x₀, xt, xT)` over a finite batch `B : Finset (X × X × X)`. -/
def clSampleLoss {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T t : ℝ)
    (B : Finset (X × X × X)) (x₀ xt xT : X) : ℝ :=
  -Real.log (Real.exp (clTripletScore f T t x₀ xt xT) /
    ∑ p ∈ B, Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2))

/-- Unfolding lemma for `clSampleLoss`. -/
theorem clSampleLoss_def {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T t : ℝ)
    (B : Finset (X × X × X)) (x₀ xt xT : X) :
    clSampleLoss f T t B x₀ xt xT =
      -Real.log (Real.exp (clTripletScore f T t x₀ xt xT) /
        ∑ p ∈ B, Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2)) := by rfl

/-- Log-sum-exp form of `clSampleLoss` over a nonempty batch `B`. -/
theorem clSampleLoss_eq_log_sum_exp_sub {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T t : ℝ)
    {B : Finset (X × X × X)} (hB : B.Nonempty) (x₀ xt xT : X) :
    clSampleLoss f T t B x₀ xt xT =
      Real.log (∑ p ∈ B, Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2)) -
        clTripletScore f T t x₀ xt xT := by
  obtain ⟨p₀, hp₀⟩ := hB
  have hsum_pos : 0 < ∑ p ∈ B, Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2) :=
    lt_of_lt_of_le (Real.exp_pos _)
      (Finset.single_le_sum
        (f := fun p : X × X × X ↦ Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2))
        (fun _ _ ↦ (Real.exp_pos _).le) hp₀)
  rw [clSampleLoss_def, Real.log_div (Real.exp_pos _).ne' hsum_pos.ne', Real.log_exp]
  ring

/-- Nonnegativity of `clSampleLoss` whenever `(x₀, xt, xT) ∈ B`. -/
theorem clSampleLoss_nonneg {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T t : ℝ)
    {B : Finset (X × X × X)} {x₀ xt xT : X} (hmem : (x₀, xt, xT) ∈ B) :
    0 ≤ clSampleLoss f T t B x₀ xt xT := by
  have hnum_pos : 0 < Real.exp (clTripletScore f T t x₀ xt xT) := Real.exp_pos _
  have hle_sum :
      Real.exp (clTripletScore f T t x₀ xt xT) ≤
        ∑ p ∈ B, Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2) :=
    Finset.single_le_sum
      (f := fun p : X × X × X ↦ Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2))
      (fun _ _ ↦ (Real.exp_pos _).le) hmem
  have hsum_pos : 0 < ∑ p ∈ B, Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2) :=
    lt_of_lt_of_le hnum_pos hle_sum
  have hdiv_nonneg :
      0 ≤ Real.exp (clTripletScore f T t x₀ xt xT) /
        ∑ p ∈ B, Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2) :=
    (div_pos hnum_pos hsum_pos).le
  have hdiv_le_one :
      Real.exp (clTripletScore f T t x₀ xt xT) /
        ∑ p ∈ B, Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2) ≤ 1 :=
    (div_le_one hsum_pos).mpr hle_sum
  rw [clSampleLoss_def]
  exact neg_nonneg.mpr (Real.log_nonpos hdiv_nonneg hdiv_le_one)

/-- For `(x₀, xt, xT) ∈ B`, `clSampleLoss f T t B x₀ xt xT = 0` holds if and only if
`B = {(x₀, xt, xT)}`. -/
theorem clSampleLoss_eq_zero_iff {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T t : ℝ)
    {B : Finset (X × X × X)} {x₀ xt xT : X} (hmem : (x₀, xt, xT) ∈ B) :
    clSampleLoss f T t B x₀ xt xT = 0 ↔ B = {(x₀, xt, xT)} := by
  classical
  have hnum_pos : 0 < Real.exp (clTripletScore f T t x₀ xt xT) := Real.exp_pos _
  have hle_sum :
      Real.exp (clTripletScore f T t x₀ xt xT) ≤
        ∑ p ∈ B, Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2) :=
    Finset.single_le_sum
      (f := fun p : X × X × X ↦ Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2))
      (fun _ _ ↦ (Real.exp_pos _).le) hmem
  have hsum_pos : 0 < ∑ p ∈ B, Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2) :=
    lt_of_lt_of_le hnum_pos hle_sum
  have hdiv_pos :
      0 < Real.exp (clTripletScore f T t x₀ xt xT) /
        ∑ p ∈ B, Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2) :=
    div_pos hnum_pos hsum_pos
  rw [clSampleLoss_def, neg_eq_zero, Real.log_eq_zero]
  simp only [hdiv_pos.ne', false_or, show ¬(Real.exp (clTripletScore f T t x₀ xt xT) /
    ∑ p ∈ B, Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2) = -1) by linarith, or_false]
  rw [div_eq_one_iff_eq hsum_pos.ne']
  have hsplit := Finset.add_sum_erase B
    (fun p : X × X × X ↦ Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2)) hmem
  constructor
  · intro heq
    have herase :
        ∑ p ∈ B.erase (x₀, xt, xT), Real.exp (clTripletScore f T t p.1 p.2.1 p.2.2) = 0 := by
      linarith [hsplit]
    have hall : ∀ p ∈ B, p = (x₀, xt, xT) := by
      intro p hp
      by_contra hne
      have hp_er : p ∈ B.erase (x₀, xt, xT) := Finset.mem_erase.mpr ⟨hne, hp⟩
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun q _ ↦ (Real.exp_pos _).le)).mp herase p hp_er
      exact (Real.exp_pos _).ne' hterm
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, hall⟩
  · intro hB
    rw [hB]
    simp

/-- Empirical batch contrastive loss `(∑ p ∈ B, clSampleLoss f T t B p.1 p.2.1 p.2.2) / B.card`. -/
def clBatchContrastiveLoss {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T t : ℝ)
    (B : Finset (X × X × X)) : ℝ :=
  (∑ p ∈ B, clSampleLoss f T t B p.1 p.2.1 p.2.2) / (B.card : ℝ)

/-- Unfolding lemma for `clBatchContrastiveLoss`. -/
theorem clBatchContrastiveLoss_def {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T t : ℝ)
    (B : Finset (X × X × X)) :
    clBatchContrastiveLoss f T t B =
      (∑ p ∈ B, clSampleLoss f T t B p.1 p.2.1 p.2.2) / (B.card : ℝ) := by rfl

/-- Nonnegativity of `clBatchContrastiveLoss` for any finite batch `B`. -/
theorem clBatchContrastiveLoss_nonneg {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T t : ℝ)
    (B : Finset (X × X × X)) :
    0 ≤ clBatchContrastiveLoss f T t B := by
  rw [clBatchContrastiveLoss_def]
  exact div_nonneg (Finset.sum_nonneg fun _ hp ↦ clSampleLoss_nonneg f T t hp)
    (Nat.cast_nonneg B.card)

/-- Time-indexed contrastive sample loss
`-log (exp (d(x₀, x_t, x_T; f)) / ∑_{(x₀', t', x_{t'}', x_T') ∈ B} exp (d(x₀', x_{t'}', x_T'; f)))`
where each sampled batch element `(x₀', t', xt', xT') ∈ B` carries its own interior time `t'`. -/
def clTimedSampleLoss {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T : ℝ)
    (B : Finset (X × ℝ × X × X)) (x₀ : X) (t : ℝ) (xt xT : X) : ℝ :=
  -Real.log (Real.exp (clTripletScore f T t x₀ xt xT) /
    ∑ p ∈ B, Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2))

/-- Unfolding lemma for `clTimedSampleLoss`. -/
theorem clTimedSampleLoss_def {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T : ℝ)
    (B : Finset (X × ℝ × X × X)) (x₀ : X) (t : ℝ) (xt xT : X) :
    clTimedSampleLoss f T B x₀ t xt xT =
      -Real.log (Real.exp (clTripletScore f T t x₀ xt xT) /
        ∑ p ∈ B, Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2)) := by rfl

/-- Log-sum-exp form of `clTimedSampleLoss` over a nonempty timed batch `B`. -/
theorem clTimedSampleLoss_eq_log_sum_exp_sub {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T : ℝ)
    {B : Finset (X × ℝ × X × X)} (hB : B.Nonempty) (x₀ : X) (t : ℝ) (xt xT : X) :
    clTimedSampleLoss f T B x₀ t xt xT =
      Real.log (∑ p ∈ B, Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2)) -
        clTripletScore f T t x₀ xt xT := by
  obtain ⟨p₀, hp₀⟩ := hB
  have hsum_pos : 0 < ∑ p ∈ B, Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2) :=
    lt_of_lt_of_le (Real.exp_pos _)
      (Finset.single_le_sum
        (f := fun p : X × ℝ × X × X ↦ Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2))
        (fun _ _ ↦ (Real.exp_pos _).le) hp₀)
  rw [clTimedSampleLoss_def, Real.log_div (Real.exp_pos _).ne' hsum_pos.ne', Real.log_exp]
  ring

/-- Nonnegativity of `clTimedSampleLoss` whenever `(x₀, t, xt, xT) ∈ B`. -/
theorem clTimedSampleLoss_nonneg {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T : ℝ)
    {B : Finset (X × ℝ × X × X)} {x₀ : X} {t : ℝ} {xt xT : X}
    (hmem : (x₀, t, xt, xT) ∈ B) :
    0 ≤ clTimedSampleLoss f T B x₀ t xt xT := by
  have hnum_pos : 0 < Real.exp (clTripletScore f T t x₀ xt xT) := Real.exp_pos _
  have hle_sum :
      Real.exp (clTripletScore f T t x₀ xt xT) ≤
        ∑ p ∈ B, Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2) :=
    Finset.single_le_sum
      (f := fun p : X × ℝ × X × X ↦ Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2))
      (fun _ _ ↦ (Real.exp_pos _).le) hmem
  have hsum_pos : 0 < ∑ p ∈ B, Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2) :=
    lt_of_lt_of_le hnum_pos hle_sum
  have hdiv_nonneg :
      0 ≤ Real.exp (clTripletScore f T t x₀ xt xT) /
        ∑ p ∈ B, Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2) :=
    (div_pos hnum_pos hsum_pos).le
  have hdiv_le_one :
      Real.exp (clTripletScore f T t x₀ xt xT) /
        ∑ p ∈ B, Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2) ≤ 1 :=
    (div_le_one hsum_pos).mpr hle_sum
  rw [clTimedSampleLoss_def]
  exact neg_nonneg.mpr (Real.log_nonpos hdiv_nonneg hdiv_le_one)

/-- For `(x₀, t, xt, xT) ∈ B`, `clTimedSampleLoss f T B x₀ t xt xT = 0` holds if and only if
`B = {(x₀, t, xt, xT)}`. -/
theorem clTimedSampleLoss_eq_zero_iff {X : Type*} {d : ℕ} (f : X → Fin d → ℝ) (T : ℝ)
    {B : Finset (X × ℝ × X × X)} {x₀ : X} {t : ℝ} {xt xT : X}
    (hmem : (x₀, t, xt, xT) ∈ B) :
    clTimedSampleLoss f T B x₀ t xt xT = 0 ↔ B = {(x₀, t, xt, xT)} := by
  classical
  have hnum_pos : 0 < Real.exp (clTripletScore f T t x₀ xt xT) := Real.exp_pos _
  have hle_sum :
      Real.exp (clTripletScore f T t x₀ xt xT) ≤
        ∑ p ∈ B, Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2) :=
    Finset.single_le_sum
      (f := fun p : X × ℝ × X × X ↦ Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2))
      (fun _ _ ↦ (Real.exp_pos _).le) hmem
  have hsum_pos : 0 < ∑ p ∈ B, Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2) :=
    lt_of_lt_of_le hnum_pos hle_sum
  have hdiv_pos :
      0 < Real.exp (clTripletScore f T t x₀ xt xT) /
        ∑ p ∈ B, Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2) :=
    div_pos hnum_pos hsum_pos
  rw [clTimedSampleLoss_def, neg_eq_zero, Real.log_eq_zero]
  simp only [hdiv_pos.ne', false_or, show ¬(Real.exp (clTripletScore f T t x₀ xt xT) /
    ∑ p ∈ B, Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2) = -1) by linarith, or_false]
  rw [div_eq_one_iff_eq hsum_pos.ne']
  have hsplit := Finset.add_sum_erase B
    (fun p : X × ℝ × X × X ↦ Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2)) hmem
  constructor
  · intro heq
    have herase :
        ∑ p ∈ B.erase (x₀, t, xt, xT),
          Real.exp (clTripletScore f T p.2.1 p.1 p.2.2.1 p.2.2.2) = 0 := by
      linarith [hsplit]
    have hall : ∀ p ∈ B, p = (x₀, t, xt, xT) := by
      intro p hp
      by_contra hne
      have hp_er : p ∈ B.erase (x₀, t, xt, xT) := Finset.mem_erase.mpr ⟨hne, hp⟩
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun q _ ↦ (Real.exp_pos _).le)).mp herase p hp_er
      exact (Real.exp_pos _).ne' hterm
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, hall⟩
  · intro hB
    rw [hB]
    simp

/-- Population expectation contrastive loss
`E[-log (exp (d(x₀, x_t, x_T; f)) / ∑_{(x₀', x_t', x_T') ∈ B} exp (d(x₀', x_t', x_T'; f)))]`
with respect to a measure `P` on `Ω`. -/
def clExpectedLoss {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (f : X → Fin d → ℝ) (T t : Ω → ℝ) (B : Ω → Finset (X × X × X))
    (x₀ xt xT : Ω → X) : ℝ :=
  ∫ ω, clSampleLoss f (T ω) (t ω) (B ω) (x₀ ω) (xt ω) (xT ω) ∂P

/-- Unfolding lemma for `clExpectedLoss`. -/
theorem clExpectedLoss_def {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (f : X → Fin d → ℝ) (T t : Ω → ℝ) (B : Ω → Finset (X × X × X))
    (x₀ xt xT : Ω → X) :
    clExpectedLoss P f T t B x₀ xt xT =
      ∫ ω, clSampleLoss f (T ω) (t ω) (B ω) (x₀ ω) (xt ω) (xT ω) ∂P := by rfl

/-- Nonnegativity of `clExpectedLoss` whenever `(x₀ ω, xt ω, xT ω) ∈ B ω` holds `P`-almost
everywhere. -/
theorem clExpectedLoss_nonneg {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (f : X → Fin d → ℝ) (T t : Ω → ℝ) (B : Ω → Finset (X × X × X))
    (x₀ xt xT : Ω → X) (hmem : ∀ᵐ ω ∂P, (x₀ ω, xt ω, xT ω) ∈ B ω) :
    0 ≤ clExpectedLoss P f T t B x₀ xt xT := by
  rw [clExpectedLoss_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hmem] with ω hω
  exact clSampleLoss_nonneg f (T ω) (t ω) hω

/-- Population expectation contrastive loss over a random time-indexed batch
`B : Ω → Finset (X × ℝ × X × X)`. -/
def clTimedExpectedLoss {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (f : X → Fin d → ℝ) (T : Ω → ℝ) (B : Ω → Finset (X × ℝ × X × X))
    (x₀ : Ω → X) (t : Ω → ℝ) (xt xT : Ω → X) : ℝ :=
  ∫ ω, clTimedSampleLoss f (T ω) (B ω) (x₀ ω) (t ω) (xt ω) (xT ω) ∂P

/-- Unfolding lemma for `clTimedExpectedLoss`. -/
theorem clTimedExpectedLoss_def {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (f : X → Fin d → ℝ) (T : Ω → ℝ) (B : Ω → Finset (X × ℝ × X × X))
    (x₀ : Ω → X) (t : Ω → ℝ) (xt xT : Ω → X) :
    clTimedExpectedLoss P f T B x₀ t xt xT =
      ∫ ω, clTimedSampleLoss f (T ω) (B ω) (x₀ ω) (t ω) (xt ω) (xT ω) ∂P := by rfl

/-- Nonnegativity of `clTimedExpectedLoss` whenever `(x₀ ω, t ω, xt ω, xT ω) ∈ B ω` holds
`P`-almost everywhere. -/
theorem clTimedExpectedLoss_nonneg {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (f : X → Fin d → ℝ) (T : Ω → ℝ) (B : Ω → Finset (X × ℝ × X × X))
    (x₀ : Ω → X) (t : Ω → ℝ) (xt xT : Ω → X)
    (hmem : ∀ᵐ ω ∂P, (x₀ ω, t ω, xt ω, xT ω) ∈ B ω) :
    0 ≤ clTimedExpectedLoss P f T B x₀ t xt xT := by
  rw [clTimedExpectedLoss_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hmem] with ω hω
  exact clTimedSampleLoss_nonneg f (T ω) hω

end CLEncoder

/-! ### Concrete Two-Dimensional Non-Vacuity Witness -/

section CLWitness

/-- **Concrete `Fin 2` contrastive loss witness**: on `ℝ²` (`d = 2`) with identity encoder,
horizon `T = 4`, positive chord-aligned anchor `(![0, 0], 2, ![1, 1], ![2, 2])`, and an off-chord
batch sample at interior time `t' = 1`, the anchor triplet compatibility score vanishes while the
two-element timed contrastive loss is strictly positive. -/
theorem exists_fin2_clTimedSampleLoss_pos :
    Nontrivial (Fin 2) ∧
      ∃ (B : Finset ((Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)))
        (x₀ xt xT : Fin 2 → ℝ),
        (x₀, (2 : ℝ), xt, xT) ∈ B ∧
        clTripletScore id (4 : ℝ) 2 x₀ xt xT = 0 ∧
        0 < clTimedSampleLoss id (4 : ℝ) B x₀ 2 xt xT := by
  classical
  let x₀ : Fin 2 → ℝ := ![0, 0]
  let xt : Fin 2 → ℝ := ![1, 1]
  let xT : Fin 2 → ℝ := ![2, 2]
  let pPos : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) := (x₀, 2, xt, xT)
  let pNeg : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) := (x₀, 1, xt, xT)
  let B : Finset ((Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) := {pPos, pNeg}
  have hmem : pPos ∈ B := by simp [B]
  have hne_pair : pPos ≠ pNeg := by
    intro h
    have ht : (2 : ℝ) = 1 := congrArg (fun p ↦ p.2.1) h
    norm_num at ht
  have hnot_sing : B ≠ {pPos} := by
    intro hB
    have hmem_neg : pNeg ∈ B := by simp [B]
    rw [hB, Finset.mem_singleton] at hmem_neg
    exact hne_pair hmem_neg.symm
  have hscore : clTripletScore id (4 : ℝ) 2 x₀ xt xT = 0 := by
    rw [clTripletScore_eq_zero_iff_real id (by norm_num) (by norm_num)]
    intro r
    fin_cases r <;> norm_num [x₀, xt, xT]
  have hnonneg : 0 ≤ clTimedSampleLoss id (4 : ℝ) B x₀ 2 xt xT :=
    clTimedSampleLoss_nonneg id 4 hmem
  have hne_zero : clTimedSampleLoss id (4 : ℝ) B x₀ 2 xt xT ≠ 0 := by
    intro h0
    exact hnot_sing ((clTimedSampleLoss_eq_zero_iff id 4 hmem).mp h0)
  exact ⟨inferInstance, B, x₀, xt, xT, hmem, hscore, lt_of_le_of_ne hnonneg hne_zero.symm⟩

end CLWitness

end Papers.arxiv_2405_17764

end
