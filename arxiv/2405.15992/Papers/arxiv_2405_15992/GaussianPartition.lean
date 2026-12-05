module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v1),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Papers.arxiv_2405_15992.CubePartition
public import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Smooth
public import TauCeti.Probability.Quantile

/-!
# Gaussian Knothe–Rosenblatt Map, Bumps, and $L^p_{\rho_d}$ Embeddings (`arXiv:2405.15992v1`)

This module formalizes Appendix C.2.1 (`subsec:partition_rd`, `paper.tex` lines 1163–1227) and the
canonical $L^p_{\rho_d}$ embedding and bump-combination infrastructure for the standard
$d$-dimensional Gaussian measure $\rho_d$ (`ProbabilityTheory.stdGaussian`):

* The 1D standard Gaussian CDF `stdGaussianCDF` ($\xi : \mathbb{R} \to (0, 1)$), smoothness,
  strict monotonicity, and uniform global bounds on `iteratedDeriv m stdGaussianCDF`.
* The Knothe–Rosenblatt transport `knotheRosenblattGaussian d` ($\xi_d : \mathbb{R}^d \to
  (0, 1)^d$), proving `measurePreserving_knotheRosenblattGaussian` and
  `instIsOpenPosMeasureStdGaussian`.
* Stretched Gaussian bump functions `shiftedGaussianBump hd γ j` ($\tilde{\phi}_{\gamma,j} =
  \phi_{\gamma,j} \circ \xi_d$) with support containment, uniform $C^k$ bound
  `abs_multiPartialDeriv_shiftedGaussianBump_le` (eq. C.10), and $L^p_{\rho_d}$ plateau bound
  `eLpNorm_shiftedGaussianBump_ge` (eq. C.11).
* Canonical bounded-continuous embedding `bcfToGaussianLp`, well-defined point evaluation
  `gaussianPointEval`, unit-ball boundedness lemmas, and bump-combination norms
  `sumGaussianBumps`, `eLpNorm_sumGaussianBumps_ge_top`, and `eLpNorm_sumGaussianBumps_ge_fin`.

## Main declarations

* `Papers.«arxiv-2405.15992».stdGaussianCDF`,
  `Papers.«arxiv-2405.15992».knotheRosenblattGaussian`,
  `Papers.«arxiv-2405.15992».measurePreserving_knotheRosenblattGaussian`,
  `Papers.«arxiv-2405.15992».instIsOpenPosMeasureStdGaussian`
* `Papers.«arxiv-2405.15992».gaussianBumpFactor`,
  `Papers.«arxiv-2405.15992».shiftedGaussianBump`,
  `Papers.«arxiv-2405.15992».gaussianBumpChainConst`,
  `Papers.«arxiv-2405.15992».abs_multiPartialDeriv_shiftedGaussianBump_le`,
  `Papers.«arxiv-2405.15992».abs_multiPartialDeriv_sum_shiftedGaussianBump_le`,
  `Papers.«arxiv-2405.15992».eLpNorm_shiftedGaussianBump_ge`
* `Papers.«arxiv-2405.15992».bcfToGaussianLp`,
  `Papers.«arxiv-2405.15992».gaussianPointEval`,
  `Papers.«arxiv-2405.15992».isBounded_image_ckRdUnitBall`,
  `Papers.«arxiv-2405.15992».isBounded_gaussianWkpUnitBallLp_of_le`,
  `Papers.«arxiv-2405.15992».isBounded_gaussianWkpContUnitBallLp_of_le`
* `Papers.«arxiv-2405.15992».sumGaussianBumps`,
  `Papers.«arxiv-2405.15992».sumGaussianBumpsBCF`,
  `Papers.«arxiv-2405.15992».sumGaussianBumps_mem_ckRdUnitBall`,
  `Papers.«arxiv-2405.15992».sumGaussianBumps_memGaussianWkpUnitBall`,
  `Papers.«arxiv-2405.15992».eLpNorm_sumGaussianBumps_ge_top`,
  `Papers.«arxiv-2405.15992».eLpNorm_sumGaussianBumps_ge_fin`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v1`):
  - Section 2.2.2 (lines 246–248): Knothe–Rosenblatt CDF map $\xi_d$.
  - Appendix C.2.1 (`subsec:partition_rd`, lines 1163–1227): stretched bumps
    $\tilde{\phi}_{\gamma,j}$, eqs. (C.10)–(C.11).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory ProbabilityTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal ContDiff Topology BoundedContinuousFunction Polynomial

/-! ### Standard Gaussian CDF and Derivative Bounds -/

/-- Standard 1D Gaussian cumulative distribution function
$\xi(t) = \int_{-\infty}^t (2\pi)^{-1/2} e^{-y^2/2}\,\mathrm{d}y$. -/
def stdGaussianCDF (t : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t

theorem stdGaussianCDF_def (t : ℝ) :
    stdGaussianCDF t = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t := by rfl

theorem stdGaussianCDF_pos (t : ℝ) : 0 < stdGaussianCDF t :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t

theorem stdGaussianCDF_lt_one (t : ℝ) : stdGaussianCDF t < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero t

theorem stdGaussianCDF_mem_Ioo (t : ℝ) : stdGaussianCDF t ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨stdGaussianCDF_pos t, stdGaussianCDF_lt_one t⟩

theorem strictMono_stdGaussianCDF : StrictMono stdGaussianCDF :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

theorem contDiff_stdGaussianCDF {n : ℕ∞} : ContDiff ℝ n stdGaussianCDF :=
  TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero

theorem continuous_stdGaussianCDF : Continuous stdGaussianCDF :=
  (contDiff_stdGaussianCDF (n := (⊤ : ℕ∞))).continuous

theorem deriv_stdGaussianCDF (t : ℝ) :
    deriv stdGaussianCDF t = ProbabilityTheory.gaussianPDFReal 0 1 t :=
  (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).deriv

theorem deriv_stdGaussianCDF_fun :
    deriv stdGaussianCDF = ProbabilityTheory.gaussianPDFReal 0 1 :=
  funext deriv_stdGaussianCDF

private def gaussianDerivPoly : ℕ → ℝ[X]
  | 0 => 1
  | r + 1 => Polynomial.derivative (gaussianDerivPoly r) - Polynomial.X * gaussianDerivPoly r

private lemma iteratedDeriv_gaussianPDFReal (r : ℕ) (t : ℝ) :
    iteratedDeriv r (ProbabilityTheory.gaussianPDFReal 0 1) t =
      (gaussianDerivPoly r).eval t * ProbabilityTheory.gaussianPDFReal 0 1 t := by
  induction r generalizing t with
  | zero => simp [gaussianDerivPoly]
  | succ r ih =>
    have hfun : iteratedDeriv r (ProbabilityTheory.gaussianPDFReal 0 1) =
        fun y : ℝ ↦ (gaussianDerivPoly r).eval y * ProbabilityTheory.gaussianPDFReal 0 1 y :=
      funext ih
    rw [iteratedDeriv_succ, hfun]
    have h1 : DifferentiableAt ℝ (fun y : ℝ ↦ (gaussianDerivPoly r).eval y) t :=
      (gaussianDerivPoly r).differentiableAt
    have h2 : DifferentiableAt ℝ (ProbabilityTheory.gaussianPDFReal 0 1) t :=
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t).differentiableAt
    have h2' : deriv (ProbabilityTheory.gaussianPDFReal 0 1) t =
        -t * ProbabilityTheory.gaussianPDFReal 0 1 t := by
      simpa using (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t).deriv
    rw [deriv_fun_mul h1 h2, (gaussianDerivPoly r).deriv, h2', gaussianDerivPoly]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    ring

private def gaussianDerivPolyAbsSum (p : ℝ[X]) : ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|

private lemma abs_eval_le_gaussianDerivPolyAbsSum (p : ℝ[X]) (t : ℝ) :
    |p.eval t| ≤ gaussianDerivPolyAbsSum p * (1 + |t|) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [gaussianDerivPolyAbsSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : |t| ≤ 1 + |t| := by linarith [abs_nonneg t]
  exact (pow_le_pow_left₀ (abs_nonneg t) h1 i).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- Explicit global uniform bound on `|iteratedDeriv m stdGaussianCDF t|` across all `t : ℝ`. -/
def stdGaussianCDFDerivBound : ℕ → ℝ
  | 0 => 1
  | r + 1 =>
    max 1 (gaussianDerivPolyAbsSum (gaussianDerivPoly r) *
      (((Nat.factorial (gaussianDerivPoly r).natDegree : ℝ) /
        (1 / 4 : ℝ) ^ (gaussianDerivPoly r).natDegree) * Real.exp (1 / 2)) *
      (Real.sqrt (2 * Real.pi))⁻¹)

theorem one_le_stdGaussianCDFDerivBound (m : ℕ) : 1 ≤ stdGaussianCDFDerivBound m := by
  cases m with
  | zero => exact le_rfl
  | succ r => exact le_max_left _ _

theorem stdGaussianCDFDerivBound_pos (m : ℕ) : 0 < stdGaussianCDFDerivBound m :=
  zero_lt_one.trans_le (one_le_stdGaussianCDFDerivBound m)

theorem abs_iteratedDeriv_stdGaussianCDF_le (m : ℕ) (t : ℝ) :
    |iteratedDeriv m stdGaussianCDF t| ≤ stdGaussianCDFDerivBound m := by
  cases m with
  | zero =>
    rw [iteratedDeriv_zero, abs_of_pos (stdGaussianCDF_pos t)]
    exact (stdGaussianCDF_lt_one t).le.trans (one_le_stdGaussianCDFDerivBound 0)
  | succ r =>
    rw [iteratedDeriv_succ', deriv_stdGaussianCDF_fun, iteratedDeriv_gaussianPDFReal,
      TauCeti.Probability.gaussianPDFReal_zero_one, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
      abs_of_pos (Real.exp_pos _)]
    have hpoly := abs_eval_le_gaussianDerivPolyAbsSum (gaussianDerivPoly r) t
    have htau : (1 + |t|) ^ (gaussianDerivPoly r).natDegree *
          Real.exp (-(1 / 2 : ℝ) * |t| ^ 2) ≤
        (Nat.factorial (gaussianDerivPoly r).natDegree : ℝ) /
          (1 / 2 / 2 : ℝ) ^ (gaussianDerivPoly r).natDegree * Real.exp (1 / 2) :=
      TauCeti.one_add_pow_mul_exp_neg_mul_sq_le
        (a := (1 / 2 : ℝ)) (by norm_num) (gaussianDerivPoly r).natDegree
    rw [show (1 / 2 : ℝ) / 2 = (1 / 4 : ℝ) by norm_num] at htau
    rw [show -(t ^ 2 / 2) = -(1 / 2 : ℝ) * |t| ^ 2 by rw [sq_abs]; ring]
    have hnn_sum : 0 ≤ gaussianDerivPolyAbsSum (gaussianDerivPoly r) :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : |(gaussianDerivPoly r).eval t| * Real.exp (-(1 / 2 : ℝ) * |t| ^ 2) ≤
        gaussianDerivPolyAbsSum (gaussianDerivPoly r) *
          (((Nat.factorial (gaussianDerivPoly r).natDegree : ℝ) /
            (1 / 4 : ℝ) ^ (gaussianDerivPoly r).natDegree) * Real.exp (1 / 2)) :=
      (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htau hnn_sum)
    rw [show |(gaussianDerivPoly r).eval t| * ((Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * |t| ^ 2)) =
      (|(gaussianDerivPoly r).eval t| * Real.exp (-(1 / 2 : ℝ) * |t| ^ 2)) *
        (Real.sqrt (2 * Real.pi))⁻¹ by ring]
    exact (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans
      (by rw [stdGaussianCDFDerivBound]; exact le_max_right _ _)

/-! ### Knothe–Rosenblatt Transport and Open-Positivity of `stdGaussian` -/

/-- Knothe–Rosenblatt coordinate transport $\xi_d : \mathbb{R}^d \to (0, 1)^d$, defined
componentwise by $(\xi_d(x))_i = \xi(x_i)$. -/
def knotheRosenblattGaussian (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ stdGaussianCDF (x i))

theorem knotheRosenblattGaussian_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    knotheRosenblattGaussian d x = WithLp.toLp 2 (fun i : Fin d ↦ stdGaussianCDF (x i)) := by rfl

@[simp]
theorem knotheRosenblattGaussian_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    knotheRosenblattGaussian d x i = stdGaussianCDF (x i) := by rfl

theorem continuous_knotheRosenblattGaussian (d : ℕ) :
    Continuous (knotheRosenblattGaussian d) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun i ↦ continuous_stdGaussianCDF.comp (PiLp.continuous_apply 2 _ i))

theorem measurable_knotheRosenblattGaussian (d : ℕ) :
    Measurable (knotheRosenblattGaussian d) :=
  (continuous_knotheRosenblattGaussian d).measurable

theorem contDiff_knotheRosenblattGaussian {d : ℕ} {n : ℕ∞} :
    ContDiff ℝ n (knotheRosenblattGaussian d) := by
  have heq : knotheRosenblattGaussian d =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm ∘
        fun x : EuclideanSpace ℝ (Fin d) ↦ fun i : Fin d ↦ stdGaussianCDF (x i) := rfl
  rw [heq]
  refine ContinuousLinearMap.contDiff
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap |>.comp ?_
  exact contDiff_pi.mpr fun i ↦
    contDiff_stdGaussianCDF.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem knotheRosenblattGaussian_mem_unitOpenCube (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    knotheRosenblattGaussian d x ∈ (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [SetLike.mem_coe, mem_unitOpenCube]
  intro i
  exact stdGaussianCDF_mem_Ioo (x i)

theorem injective_knotheRosenblattGaussian (d : ℕ) :
    Function.Injective (knotheRosenblattGaussian d) := by
  intro x y hxy
  ext i
  exact strictMono_stdGaussianCDF.injective (congrArg (fun z ↦ z i) hxy)

/-- The Knothe–Rosenblatt map $\xi_d$ pushes `stdGaussian (EuclideanSpace ℝ (Fin d))` forward
onto `volume.restrict (unitOpenCube d)`. -/
theorem measurePreserving_knotheRosenblattGaussian (d : ℕ) :
    MeasurePreserving (knotheRosenblattGaussian d)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hnull : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  refine ⟨measurable_knotheRosenblattGaussian d, ?_⟩
  have hcomp : knotheRosenblattGaussian d = (WithLp.toLp 2) ∘
      (fun y : Fin d → ℝ ↦ fun i : Fin d ↦ stdGaussianCDF (y i)) ∘ WithLp.ofLp := rfl
  have hm1 : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hm2 : Measurable (fun y : Fin d → ℝ ↦ fun i : Fin d ↦ stdGaussianCDF (y i)) :=
    measurable_pi_iff.mpr fun i ↦ continuous_stdGaussianCDF.measurable.comp (measurable_pi_apply i)
  have hm3 : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hmap_ofLp : (stdGaussian (EuclideanSpace ℝ (Fin d))).map WithLp.ofLp =
      Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map hm1 hm3]
    change ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map id) = _
    rw [Measure.map_id]
  have hmap_cdf : (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)).map
      (fun y : Fin d → ℝ ↦ fun i : Fin d ↦ stdGaussianCDF (y i)) =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [Measure.pi_map_pi (fun _ ↦ continuous_stdGaussianCDF.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ ↦ Measure.cdf_map_eq_volume_restrict (gaussianReal 0 1))
  have hpi_restrict :
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) =
      (volume : Measure (Fin d → ℝ)).restrict (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) := by
    rw [← Measure.restrict_pi_pi, ← volume_pi]
    exact Measure.restrict_congr_set (Measure.pi_Ioo_ae_eq_pi_Icc (s := Set.univ)
      (f := fun _ ↦ (0 : ℝ)) (g := fun _ ↦ (1 : ℝ))).symm
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) =
      Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1 := by
    ext y; simp [SetLike.mem_coe, mem_unitOpenCube]
  have hmap_vol : ((volume : Measure (Fin d → ℝ)).restrict
      (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1)).map (WithLp.toLp 2) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) := by
    ext s hs
    have hcube : MeasurableSet (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) :=
      (unitOpenCube d).isOpen.measurableSet
    rw [Measure.map_apply hm3 hs, Measure.restrict_apply (hs.preimage hm3),
      Measure.restrict_apply hs, ← hpre, ← Set.preimage_inter,
      ← Measure.map_apply hm3 (hs.inter hcube), (PiLp.volume_preserving_toLp (Fin d)).map_eq]
  rw [hcomp, ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1, hmap_ofLp,
    hmap_cdf, hpi_restrict, hmap_vol]

/-- `stdGaussian (EuclideanSpace ℝ (Fin d))` gives positive measure to every nonempty open set,
so continuous functions agreeing `stdGaussian`-a.e. are identical everywhere. -/
scoped instance instIsOpenPosMeasureStdGaussian (d : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).IsOpenPosMeasure := by
  have hac : (volume : Measure (EuclideanSpace ℝ (Fin d))) ≪
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    exact MeasureTheory.absolutelyContinuous_withDensity_ofReal (by fun_prop)
      (.of_forall fun _ ↦ by positivity)
  exact hac.isOpenPosMeasure

/-! ### Stretched Gaussian Bumps and Derivative Bounds (Eq. C.10) -/

/-- 1D stretched Gaussian bump factor $\sigma_\gamma(s_i \xi(t) - c_{j,i})$. -/
def gaussianBumpFactor {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ) (j : Fin (cubeCellCount hd N))
    (i : Fin d) (t : ℝ) : ℝ :=
  shiftedBumpFactor hd γ j i (stdGaussianCDF t)

theorem gaussianBumpFactor_def {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ) (j : Fin (cubeCellCount hd N))
    (i : Fin d) (t : ℝ) :
    gaussianBumpFactor hd γ j i t = shiftedBumpFactor hd γ j i (stdGaussianCDF t) := by rfl

/-- Stretched Gaussian bump $\tilde{\phi}_{\gamma,j}(x) = \phi_{\gamma,j}(\xi_d(x))$. -/
def shiftedGaussianBump {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ) (j : Fin (cubeCellCount hd N))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  shiftedCubeBump hd γ j (knotheRosenblattGaussian d x)

theorem shiftedGaussianBump_def {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ) (j : Fin (cubeCellCount hd N))
    (x : EuclideanSpace ℝ (Fin d)) :
    shiftedGaussianBump hd γ j x = shiftedCubeBump hd γ j (knotheRosenblattGaussian d x) := by rfl

theorem shiftedGaussianBump_eq_prod {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (j : Fin (cubeCellCount hd N)) (x : EuclideanSpace ℝ (Fin d)) :
    shiftedGaussianBump hd γ j x = ∏ i : Fin d, gaussianBumpFactor hd γ j i (x i) := by
  rw [shiftedGaussianBump_def, shiftedCubeBump_def]; rfl

theorem contDiff_gaussianBumpFactor {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (j : Fin (cubeCellCount hd N)) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (gaussianBumpFactor hd γ j i) :=
  (contDiff_shiftedBumpFactor hd γ j i).comp contDiff_stdGaussianCDF

theorem contDiff_shiftedGaussianBump {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (j : Fin (cubeCellCount hd N)) {n : ℕ∞} :
    ContDiff ℝ n (shiftedGaussianBump hd γ j) :=
  (contDiff_shiftedCubeBump hd γ j).comp
    ((contDiff_knotheRosenblattGaussian (n := (⊤ : ℕ∞))).of_le (by simp))

theorem shiftedGaussianBump_nonneg {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (j : Fin (cubeCellCount hd N)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ shiftedGaussianBump hd γ j x :=
  shiftedCubeBump_nonneg hd γ j _

theorem shiftedGaussianBump_le_one {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (j : Fin (cubeCellCount hd N)) (x : EuclideanSpace ℝ (Fin d)) :
    shiftedGaussianBump hd γ j x ≤ 1 :=
  shiftedCubeBump_le_one hd γ j _

theorem shiftedGaussianBump_eq_one_of_mem {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ1 : γ < 1) (j : Fin (cubeCellCount hd N)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : knotheRosenblattGaussian d x ∈ plateauSubBox hd γ j) :
    shiftedGaussianBump hd γ j x = 1 :=
  shiftedCubeBump_eq_one_of_mem_plateauSubBox hd hN hγ1 j hx

/-! #### Inductive 1D Chain-Rule Bounds for Composition with `stdGaussianCDF` -/

private def cdfChainWeights : ℕ → ℕ → ℝ → ℝ
  | 0, r, _ => if r = 0 then 1 else 0
  | ℓ + 1, r, t =>
      (if r = 0 then 0 else cdfChainWeights ℓ (r - 1) t * deriv stdGaussianCDF t) +
        deriv (cdfChainWeights ℓ r) t

private lemma contDiff_cdfChainWeights :
    ∀ ℓ r : ℕ, ContDiff ℝ (⊤ : ℕ∞) (cdfChainWeights ℓ r)
  | 0, _ => contDiff_const
  | ℓ + 1, r => by
    have hfun : cdfChainWeights (ℓ + 1) r = fun t ↦
        (if r = 0 then 0 else cdfChainWeights ℓ (r - 1) t * deriv stdGaussianCDF t) +
          deriv (cdfChainWeights ℓ r) t := funext fun _ ↦ rfl
    rw [hfun]
    have h2 := (contDiff_infty_iff_deriv.mp (contDiff_cdfChainWeights ℓ r)).2
    by_cases hr : r = 0
    · simpa [hr] using h2
    · have h1 : ContDiff ℝ (⊤ : ℕ∞)
          (fun t ↦ cdfChainWeights ℓ (r - 1) t * deriv stdGaussianCDF t) := by
        rw [deriv_stdGaussianCDF_fun]
        exact (contDiff_cdfChainWeights ℓ (r - 1)).mul
          (TauCeti.Probability.contDiff_gaussianPDFReal 0 1)
      simpa [hr] using h1.add h2

private lemma cdfChainWeights_zero_of_gt :
    ∀ (ℓ r : ℕ), ℓ < r → ∀ t : ℝ, cdfChainWeights ℓ r t = 0
  | 0, r, hr, t => by simp [cdfChainWeights, Nat.ne_of_gt hr]
  | ℓ + 1, r, hr, t => by
    have h1 := cdfChainWeights_zero_of_gt ℓ r (Nat.lt_of_succ_lt hr)
    have h2 := cdfChainWeights_zero_of_gt ℓ (r - 1) (by omega) t
    have hd : deriv (cdfChainWeights ℓ r) t = 0 := by rw [funext h1]; simp
    simp [cdfChainWeights, show r ≠ 0 by omega, h2, hd]

private lemma cdfChainWeights_zero_index :
    ∀ (ℓ : ℕ), 0 < ℓ → ∀ t : ℝ, cdfChainWeights ℓ 0 t = 0
  | 0, h0, _ => (Nat.lt_irrefl 0 h0).elim
  | 1, _, t => by
    have h0 : cdfChainWeights 0 0 = fun _ ↦ (1 : ℝ) := funext fun _ ↦ rfl
    change 0 + deriv (cdfChainWeights 0 0) t = 0
    rw [h0, deriv_const, zero_add]
  | ℓ + 2, _, t => by
    have h0 : cdfChainWeights (ℓ + 1) 0 = fun _ ↦ (0 : ℝ) :=
      funext (cdfChainWeights_zero_index (ℓ + 1) (Nat.zero_lt_succ ℓ))
    change 0 + deriv (cdfChainWeights (ℓ + 1) 0) t = 0
    rw [h0, deriv_const, zero_add]

private lemma iteratedDeriv_comp_stdGaussianCDF (F : ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ∀ (ℓ : ℕ) (t : ℝ),
      iteratedDeriv ℓ (fun s ↦ F (stdGaussianCDF s)) t =
        ∑ r ∈ Finset.range (ℓ + 1), iteratedDeriv r F (stdGaussianCDF t) * cdfChainWeights ℓ r t
  | 0, t => by simp [cdfChainWeights]
  | ℓ + 1, t => by
    have hfun : iteratedDeriv ℓ (fun s ↦ F (stdGaussianCDF s)) = fun s ↦
        ∑ r ∈ Finset.range (ℓ + 1),
          iteratedDeriv r F (stdGaussianCDF s) * cdfChainWeights ℓ r s :=
      funext (iteratedDeriv_comp_stdGaussianCDF F hF ℓ)
    rw [iteratedDeriv_succ, hfun]
    have hterm : ∀ r ∈ Finset.range (ℓ + 1),
        HasDerivAt (fun s ↦ iteratedDeriv r F (stdGaussianCDF s) * cdfChainWeights ℓ r s)
          ((iteratedDeriv (r + 1) F (stdGaussianCDF t) * deriv stdGaussianCDF t) *
              cdfChainWeights ℓ r t +
            iteratedDeriv r F (stdGaussianCDF t) * deriv (cdfChainWeights ℓ r) t) t := by
      intro r _
      have hFr : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv r F) := by
        rw [iteratedDeriv_eq_iterate]; exact hF.iterate_deriv r
      have hF_deriv : HasDerivAt (iteratedDeriv r F)
          (iteratedDeriv (r + 1) F (stdGaussianCDF t)) (stdGaussianCDF t) := by
        rw [iteratedDeriv_succ]; exact (hFr.differentiable (by simp) _).hasDerivAt
      have hcdf := (contDiff_stdGaussianCDF (n := (⊤ : ℕ∞)).differentiable (by simp) t).hasDerivAt
      have hw := ((contDiff_cdfChainWeights ℓ r).differentiable (by simp) t).hasDerivAt
      exact (hF_deriv.comp t hcdf).mul hw
    rw [(HasDerivAt.fun_sum hterm).deriv, Finset.sum_add_distrib]
    have hshift : (∑ r ∈ Finset.range (ℓ + 1),
        (iteratedDeriv (r + 1) F (stdGaussianCDF t) * deriv stdGaussianCDF t) *
          cdfChainWeights ℓ r t) =
        ∑ r ∈ Finset.range (ℓ + 2), iteratedDeriv r F (stdGaussianCDF t) *
          (if r = 0 then 0 else cdfChainWeights ℓ (r - 1) t * deriv stdGaussianCDF t) := by
      rw [Finset.sum_range_succ' (n := ℓ + 1)]
      simp only [ite_true, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      ring
    have hext : (∑ r ∈ Finset.range (ℓ + 1),
        iteratedDeriv r F (stdGaussianCDF t) * deriv (cdfChainWeights ℓ r) t) =
        ∑ r ∈ Finset.range (ℓ + 2),
          iteratedDeriv r F (stdGaussianCDF t) * deriv (cdfChainWeights ℓ r) t := by
      rw [Finset.sum_range_succ (n := ℓ + 1)]
      have hgt0 : cdfChainWeights ℓ (ℓ + 1) = fun _ ↦ (0 : ℝ) :=
        funext (cdfChainWeights_zero_of_gt ℓ (ℓ + 1) (Nat.lt_succ_self ℓ))
      rw [hgt0, deriv_const, mul_zero, add_zero]
    rw [hshift, hext, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [cdfChainWeights]; ring

private def cdfChainDerivBound : ℕ → ℕ → ℝ
  | 0, _ => 1
  | ℓ + 1, m =>
      (∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * cdfChainDerivBound ℓ i * stdGaussianCDFDerivBound (m - i + 1)) +
        cdfChainDerivBound ℓ (m + 1)

private lemma cdfChainDerivBound_nonneg : ∀ ℓ m : ℕ, 0 ≤ cdfChainDerivBound ℓ m
  | 0, _ => zero_le_one
  | ℓ + 1, m => add_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cdfChainDerivBound_nonneg ℓ i))
        (stdGaussianCDFDerivBound_pos (m - i + 1)).le)
      (cdfChainDerivBound_nonneg ℓ (m + 1))

private lemma abs_iteratedDeriv_cdfChainWeights_le :
    ∀ ℓ r m : ℕ, ∀ t : ℝ, |iteratedDeriv m (cdfChainWeights ℓ r) t| ≤ cdfChainDerivBound ℓ m
  | 0, r, m, t => by
    cases m with
    | zero => by_cases hr : r = 0 <;> simp [cdfChainWeights, cdfChainDerivBound, hr]
    | succ m =>
      have hc : cdfChainWeights 0 r = fun _ ↦ (if r = 0 then (1 : ℝ) else 0) := funext fun _ ↦ rfl
      rw [hc, iteratedDeriv_const]; simp [cdfChainDerivBound]
  | ℓ + 1, r, m, t => by
    have hfun : cdfChainWeights (ℓ + 1) r =
        (fun y : ℝ ↦
          if r = 0 then 0 else cdfChainWeights ℓ (r - 1) y * deriv stdGaussianCDF y) +
          deriv (cdfChainWeights ℓ r) := funext fun _ ↦ rfl
    have hderiv_cd := (contDiff_infty_iff_deriv.mp (contDiff_cdfChainWeights ℓ r)).2
    have hc := deriv_stdGaussianCDF_fun
    have hterm1_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦
        if r = 0 then 0 else cdfChainWeights ℓ (r - 1) y * deriv stdGaussianCDF y) := by
      by_cases hr : r = 0
      · simpa [hr] using contDiff_const
      · simpa [hr, hc] using (contDiff_cdfChainWeights ℓ (r - 1)).mul
          (TauCeti.Probability.contDiff_gaussianPDFReal 0 1)
    rw [hfun, iteratedDeriv_add (hterm1_cd.contDiffAt.of_le (by simp))
      (hderiv_cd.contDiffAt.of_le (by simp))]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases hr : r = 0
      · have hz : (fun y : ℝ ↦
            if r = 0 then 0 else cdfChainWeights ℓ (r - 1) y * deriv stdGaussianCDF y) =
            fun _ : ℝ ↦ (0 : ℝ) := funext fun y ↦ by simp [hr]
        rw [hz, iteratedDeriv_const]; simp only [ite_self, abs_zero]
        exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cdfChainDerivBound_nonneg ℓ i))
            (stdGaussianCDFDerivBound_pos (m - i + 1)).le
      · have heq : (fun y : ℝ ↦
            if r = 0 then 0 else cdfChainWeights ℓ (r - 1) y * deriv stdGaussianCDF y) =
            cdfChainWeights ℓ (r - 1) * deriv stdGaussianCDF := funext fun y ↦ by simp [hr]
        have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (deriv stdGaussianCDF) := by
          rw [hc]; exact TauCeti.Probability.contDiff_gaussianPDFReal 0 1
        rw [heq, iteratedDeriv_mul ((contDiff_cdfChainWeights ℓ (r - 1)).contDiffAt.of_le (by simp))
          (hcd2.contDiffAt.of_le (by simp))]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul, abs_mul, Nat.abs_cast]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (abs_iteratedDeriv_cdfChainWeights_le ℓ (r - 1) i t)
            (Nat.cast_nonneg _))
          (by rw [← iteratedDeriv_succ']; exact abs_iteratedDeriv_stdGaussianCDF_le (m - i + 1) t)
          (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (cdfChainDerivBound_nonneg ℓ i))
    · rw [← iteratedDeriv_succ']; exact abs_iteratedDeriv_cdfChainWeights_le ℓ r (m + 1) t

/-- Uniform 1D chain-rule constant for derivatives of order `≤ k` composed with
`stdGaussianCDF`. -/
def gaussianBumpChainConst1D (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
    fun ℓ ↦ max 1 (((ℓ : ℝ) + 1) * cdfChainDerivBound ℓ 0)

theorem one_le_gaussianBumpChainConst1D (k : ℕ) : 1 ≤ gaussianBumpChainConst1D k :=
  (le_max_left 1 _).trans
    (Finset.le_sup' (fun ℓ : ℕ ↦ max 1 (((ℓ : ℝ) + 1) * cdfChainDerivBound ℓ 0))
      (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

/-- Dimension-independent chain-rule factor $H(k)$ for stretched Gaussian bumps. -/
def gaussianBumpChainConst (k : ℕ) : ℝ :=
  (gaussianBumpChainConst1D k) ^ k

theorem one_le_gaussianBumpChainConst (k : ℕ) : 1 ≤ gaussianBumpChainConst k :=
  one_le_pow₀ (one_le_gaussianBumpChainConst1D k)

theorem gaussianBumpChainConst_pos (k : ℕ) : 0 < gaussianBumpChainConst k :=
  zero_lt_one.trans_le (one_le_gaussianBumpChainConst k)

private lemma abs_iteratedDeriv_comp_stdGaussianCDF_le {k ℓ : ℕ} (hℓ : ℓ ≤ k)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) {M : ℝ} (hM0 : 0 ≤ M)
    (hFbd : ∀ r : ℕ, 1 ≤ r → r ≤ ℓ → ∀ u : ℝ, |iteratedDeriv r F u| ≤ M) (t : ℝ) :
    |iteratedDeriv ℓ (fun s ↦ F (stdGaussianCDF s)) t| ≤
      if ℓ = 0 then |F (stdGaussianCDF t)| else gaussianBumpChainConst1D k * M := by
  cases ℓ with
  | zero => simp
  | succ ℓ' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [iteratedDeriv_comp_stdGaussianCDF F hF (ℓ' + 1) t]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ r ∈ Finset.range (ℓ' + 2),
        |iteratedDeriv r F (stdGaussianCDF t) * cdfChainWeights (ℓ' + 1) r t| ≤
          cdfChainDerivBound (ℓ' + 1) 0 * M := by
      intro r hr
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [cdfChainWeights_zero_index (ℓ' + 1) (Nat.zero_lt_succ ℓ') t, mul_zero, abs_zero]
        exact mul_nonneg (cdfChainDerivBound_nonneg (ℓ' + 1) 0) hM0
      · rw [abs_mul, mul_comm]
        exact mul_le_mul (by simpa using abs_iteratedDeriv_cdfChainWeights_le (ℓ' + 1) r 0 t)
          (hFbd r (Nat.pos_of_ne_zero hr0) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) _)
          (abs_nonneg _) (cdfChainDerivBound_nonneg (ℓ' + 1) 0)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hle : (((ℓ' + 1 : ℕ) : ℝ) + 1) * cdfChainDerivBound (ℓ' + 1) 0 ≤
        gaussianBumpChainConst1D k :=
      (le_max_right 1 _).trans (Finset.le_sup'
        (fun m : ℕ ↦ max 1 (((m : ℝ) + 1) * cdfChainDerivBound m 0))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ)))
    have hsum_eq : (↑(ℓ' + 2) : ℝ) * (cdfChainDerivBound (ℓ' + 1) 0 * M) =
        ((((ℓ' + 1 : ℕ) : ℝ) + 1) * cdfChainDerivBound (ℓ' + 1) 0) * M := by
      push_cast; ring
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_right hle hM0

theorem iteratedDeriv_gaussianBumpFactor_eq_zero_of_notMem {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ1 : γ < 1) (j : Fin (cubeCellCount hd N)) (i : Fin d) (ℓ : ℕ) {t : ℝ}
    (ht : stdGaussianCDF t ∉ Set.Ioo
      (((cubeCellCoords hd j i : ℕ) : ℝ) / (cubeGridSide hd N i : ℝ))
      ((((cubeCellCoords hd j i : ℕ) : ℝ) + 1) / (cubeGridSide hd N i : ℝ))) :
    iteratedDeriv ℓ (gaussianBumpFactor hd γ j i) t = 0 := by
  have heq : gaussianBumpFactor hd γ j i =
      fun s ↦ shiftedBumpFactor hd γ j i (stdGaussianCDF s) := rfl
  rw [heq, iteratedDeriv_comp_stdGaussianCDF _ (contDiff_shiftedBumpFactor hd γ j i) ℓ t]
  exact Finset.sum_eq_zero fun r _ ↦ by
    rw [iteratedDeriv_shiftedBumpFactor_eq_zero_of_notMem hd hN hγ1 j i r ht, zero_mul]

theorem multiPartialDeriv_shiftedGaussianBump_eq_zero_of_notMem {d N : ℕ} (hd : 1 ≤ d)
    (hN : 1 ≤ N) {γ : ℝ} (hγ1 : γ < 1) (j : Fin (cubeCellCount hd N)) (ν : Fin d → ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : knotheRosenblattGaussian d x ∉ openSubBox hd j) :
    multiPartialDeriv ν (shiftedGaussianBump hd γ j) x = 0 := by
  have hex : ∃ i₀ : Fin d, stdGaussianCDF (x i₀) ∉ Set.Ioo
      (((cubeCellCoords hd j i₀ : ℕ) : ℝ) / (cubeGridSide hd N i₀ : ℝ))
      ((((cubeCellCoords hd j i₀ : ℕ) : ℝ) + 1) / (cubeGridSide hd N i₀ : ℝ)) := by
    by_contra! hall
    exact hx (mem_openSubBox_iff.mpr hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hprod : shiftedGaussianBump hd γ j =
      fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, gaussianBumpFactor hd γ j i (y i) :=
    funext (shiftedGaussianBump_eq_prod hd γ j)
  rw [hprod, multiPartialDeriv_sepProd]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀)
    (iteratedDeriv_gaussianBumpFactor_eq_zero_of_notMem hd hN hγ1 j i₀ (ν i₀) hi₀)

theorem shiftedGaussianBump_eq_zero_of_notMem {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ1 : γ < 1) (j : Fin (cubeCellCount hd N))
    {x : EuclideanSpace ℝ (Fin d)} (hx : knotheRosenblattGaussian d x ∉ openSubBox hd j) :
    shiftedGaussianBump hd γ j x = 0 := by
  simpa [multiPartialDeriv_zero] using
    multiPartialDeriv_shiftedGaussianBump_eq_zero_of_notMem hd hN hγ1 j 0 hx

private def plateauBumpBetaSup (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ plateauBumpBeta

private lemma one_le_plateauBumpBetaSup (k : ℕ) : 1 ≤ plateauBumpBetaSup k :=
  (one_le_plateauBumpBeta 0).trans
    (Finset.le_sup' plateauBumpBeta (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

private lemma abs_iteratedDeriv_shiftedBumpFactor_le_uniform {d N k ℓ r : ℕ} (hd : 1 ≤ d)
    (hN : 1 ≤ N) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (j : Fin (cubeCellCount hd N)) (i : Fin d)
    (hℓ : ℓ ≤ k) (_hr1 : 1 ≤ r) (hrℓ : r ≤ ℓ) (u : ℝ) :
    |iteratedDeriv r (shiftedBumpFactor hd γ j i) u| ≤
      (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ ℓ * plateauBumpBetaSup k / (1 - γ) ^ ℓ := by
  let S : ℝ := 2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hS1 : 1 ≤ S := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
    linarith
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  let g : ℝ → ℝ := fun z ↦ plateauBump γ (z - ((cubeCellCoords hd j i : ℕ) : ℝ))
  have hder : iteratedDeriv r (shiftedBumpFactor hd γ j i) u =
      (cubeGridSide hd N i : ℝ) ^ r *
        iteratedDeriv r (plateauBump γ)
          ((cubeGridSide hd N i : ℝ) * u - ((cubeCellCoords hd j i : ℕ) : ℝ)) := by
    have hfun_eq : shiftedBumpFactor hd γ j i =
        fun s : ℝ ↦ g ((cubeGridSide hd N i : ℝ) * s) :=
      funext fun _ ↦ shiftedBumpFactor_def _ _ _ _ _
    rw [hfun_eq]
    have h1 : iteratedDeriv r (fun s : ℝ ↦ g ((cubeGridSide hd N i : ℝ) * s)) u =
        (cubeGridSide hd N i : ℝ) ^ r * iteratedDeriv r g ((cubeGridSide hd N i : ℝ) * u) := by
      simpa [smul_eq_mul] using congrFun (TauCeti.iteratedDeriv_comp_mul_left
        r (cubeGridSide hd N i : ℝ) g) u
    have h2 : iteratedDeriv r g ((cubeGridSide hd N i : ℝ) * u) =
        iteratedDeriv r (plateauBump γ)
          ((cubeGridSide hd N i : ℝ) * u - ((cubeCellCoords hd j i : ℕ) : ℝ)) :=
      congrFun (iteratedDeriv_comp_sub_const r (plateauBump γ)
        ((cubeCellCoords hd j i : ℕ) : ℝ)) _
    exact h1.trans (by rw [h2])
  rw [hder, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  have hside : (cubeGridSide hd N i : ℝ) ^ r ≤ S ^ ℓ :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (cubeGridSide_cast_le hd hN i) r).trans
      (pow_le_pow_right₀ hS1 hrℓ)
  have hbump := abs_iteratedDeriv_plateauBump_le hγ0 hγ1 r
    ((cubeGridSide hd N i : ℝ) * u - ((cubeCellCoords hd j i : ℕ) : ℝ))
  have hbeta : plateauBumpBeta r ≤ plateauBumpBetaSup k :=
    Finset.le_sup' plateauBumpBeta (Finset.mem_range.mpr (Nat.lt_succ_of_le (hrℓ.trans hℓ)))
  have hbump' : |iteratedDeriv r (plateauBump γ)
      ((cubeGridSide hd N i : ℝ) * u - ((cubeCellCoords hd j i : ℕ) : ℝ))| ≤
      plateauBumpBetaSup k / (1 - γ) ^ ℓ :=
    hbump.trans (div_le_div₀ ((one_le_plateauBumpBetaSup k).trans' zero_le_one) hbeta
      (pow_pos h1m ℓ) (pow_le_pow_of_le_one h1m.le (by linarith) hrℓ))
  exact (mul_le_mul hside hbump' (abs_nonneg _) (pow_nonneg (zero_le_one.trans hS1) _)).trans_eq
    (by ring)

/-- Combined dimension-independent $C^k$ derivative constant $H(k)\Gamma(k)$ for stretched
Gaussian bumps. -/
def gaussianBumpDerivConst (k : ℕ) : ℝ :=
  gaussianBumpChainConst k * (plateauBumpBetaSup k) ^ k

theorem one_le_gaussianBumpDerivConst (k : ℕ) : 1 ≤ gaussianBumpDerivConst k :=
  one_le_mul_of_one_le_of_one_le (one_le_gaussianBumpChainConst k)
    (one_le_pow₀ (one_le_plateauBumpBetaSup k))

theorem gaussianBumpDerivConst_pos (k : ℕ) : 0 < gaussianBumpDerivConst k :=
  zero_lt_one.trans_le (one_le_gaussianBumpDerivConst k)

/-- Derivative bound for Gaussian-stretched bumps $\tilde{\phi}_{\gamma,j}$:
$|D^\nu \tilde{\phi}_{\gamma,j}(x)| \le C(k) (2 N^{1/d})^k / (1 - \gamma)^k$ for all
$|\nu|_1 \le k$. -/
theorem abs_multiPartialDeriv_shiftedGaussianBump_le {d N k : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (j : Fin (cubeCellCount hd N))
    {ν : Fin d → ℕ} (hν : ν ∈ multiIndexFinset d k) (x : EuclideanSpace ℝ (Fin d)) :
    |multiPartialDeriv ν (shiftedGaussianBump hd γ j) x| ≤
      gaussianBumpDerivConst k *
        (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k := by
  have hprod : shiftedGaussianBump hd γ j =
      fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, gaussianBumpFactor hd γ j i (y i) :=
    funext (shiftedGaussianBump_eq_prod hd γ j)
  rw [hprod, multiPartialDeriv_sepProd, Finset.abs_prod]
  let S : ℝ := 2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hS1 : 1 ≤ S := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
    linarith
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have hlen_sum : ∑ i : Fin d, ν i ≤ k := by
    simpa [multiIndexLen_def] using mem_multiIndexFinset_iff.mp hν
  let C1 : ℝ := gaussianBumpChainConst1D k * plateauBumpBetaSup k
  have hC1 : 1 ≤ C1 :=
    one_le_mul_of_one_le_of_one_le (one_le_gaussianBumpChainConst1D k) (one_le_plateauBumpBetaSup k)
  have hfactor : ∀ i : Fin d,
      |iteratedDeriv (ν i) (gaussianBumpFactor hd γ j i) (x i)| ≤
        S ^ (ν i) * ((if ν i = 0 then (1 : ℝ) else C1) / (1 - γ) ^ (ν i)) := by
    intro i
    have hνi : ν i ≤ k :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hlen_sum
    have hM0 : 0 ≤ S ^ (ν i) * plateauBumpBetaSup k / (1 - γ) ^ (ν i) := by
      have := (one_le_plateauBumpBetaSup k).trans' zero_le_one
      have := zero_le_one.trans hS1
      positivity
    have hbd := abs_iteratedDeriv_comp_stdGaussianCDF_le hνi
      (contDiff_shiftedBumpFactor hd γ j i) hM0
      (fun r hr1 hrℓ u ↦
        abs_iteratedDeriv_shiftedBumpFactor_le_uniform hd hN hγ0 hγ1 j i hνi hr1 hrℓ u) (x i)
    change |iteratedDeriv (ν i) (fun s ↦ shiftedBumpFactor hd γ j i (stdGaussianCDF s)) (x i)| ≤ _
    refine hbd.trans ?_
    by_cases h0 : ν i = 0
    · simp only [h0, ↓reduceIte, pow_zero, one_mul, div_one, shiftedBumpFactor_def,
        abs_of_nonneg (plateauBump_nonneg _ _)]
      exact plateauBump_le_one _ _
    · simp only [h0, ↓reduceIte, C1]; ring_nf; exact le_rfl
  let Tset : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ ν i ≠ 0
  have hT_card : Tset.card ≤ k := by
    have hsum : Tset.card ≤ ∑ i ∈ Tset, ν i := by
      simpa using Finset.sum_le_sum fun i hi ↦
        Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hi).2
    exact hsum.trans ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hlen_sum)
  have hconst_prod : (∏ i : Fin d, if ν i = 0 then (1 : ℝ) else C1) ≤
      gaussianBumpDerivConst k := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
      show Finset.univ.filter (fun i : Fin d ↦ ¬ν i = 0) = Tset from rfl,
      gaussianBumpDerivConst, gaussianBumpChainConst, ← mul_pow]
    exact pow_le_pow_right₀ hC1 hT_card
  have hden : (1 - γ) ^ k ≤ ∏ i : Fin d, (1 - γ) ^ (ν i) := by
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one h1m.le (by linarith) hlen_sum
  calc
    (∏ i : Fin d, |iteratedDeriv (ν i) (gaussianBumpFactor hd γ j i) (x i)|)
      ≤ ∏ i : Fin d, (S ^ (ν i) * ((if ν i = 0 then (1 : ℝ) else C1) / (1 - γ) ^ (ν i))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hfactor i
    _ = (∏ i : Fin d, S ^ (ν i)) *
          ((∏ i : Fin d, if ν i = 0 then (1 : ℝ) else C1) / ∏ i : Fin d, (1 - γ) ^ (ν i)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
    _ ≤ S ^ k * (gaussianBumpDerivConst k / (1 - γ) ^ k) :=
        mul_le_mul (by rw [Finset.prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ hS1 hlen_sum)
          (div_le_div₀ (gaussianBumpDerivConst_pos k).le hconst_prod (pow_pos h1m k) hden)
          (div_nonneg (Finset.prod_nonneg fun i _ ↦ by
            split_ifs <;> linarith [zero_le_one.trans hC1])
            (Finset.prod_nonneg fun i _ ↦ pow_nonneg h1m.le _))
          (pow_nonneg (zero_le_one.trans hS1) _)
    _ = gaussianBumpDerivConst k * S ^ k / (1 - γ) ^ k := by ring

theorem multiPartialDeriv_sum_shiftedGaussianBump {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (α : Fin (cubeCellCount hd N) → ℝ) (ν : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    multiPartialDeriv ν
        (fun y ↦ ∑ j : Fin (cubeCellCount hd N), α j * shiftedGaussianBump hd γ j y) x =
      ∑ j : Fin (cubeCellCount hd N), α j * multiPartialDeriv ν (shiftedGaussianBump hd γ j) x := by
  have heq : (fun y ↦ ∑ j : Fin (cubeCellCount hd N), α j * shiftedGaussianBump hd γ j y) =
      fun y ↦ ∑ j : Fin (cubeCellCount hd N),
        α j * ∏ i : Fin d, gaussianBumpFactor hd γ j i (y i) :=
    funext fun y ↦ Finset.sum_congr rfl fun j _ ↦ by rw [shiftedGaussianBump_eq_prod]
  rw [heq]
  refine (multiPartialDeriv_sum_sepProd Finset.univ α (fun j i ↦ gaussianBumpFactor hd γ j i)
    (fun j _ i ↦ contDiff_gaussianBumpFactor hd γ j i) ν x).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 1
  have hprod : shiftedGaussianBump hd γ j =
      fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, gaussianBumpFactor hd γ j i (y i) :=
    funext (shiftedGaussianBump_eq_prod hd γ j)
  rw [hprod, multiPartialDeriv_sepProd]

theorem abs_multiPartialDeriv_sum_shiftedGaussianBump_le {d N k : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {α : Fin (cubeCellCount hd N) → ℝ} {A : ℝ}
    (hA0 : 0 ≤ A) (hα : ∀ j : Fin (cubeCellCount hd N), |α j| ≤ A)
    {ν : Fin d → ℕ} (hν : ν ∈ multiIndexFinset d k) (x : EuclideanSpace ℝ (Fin d)) :
    |multiPartialDeriv ν
        (fun y ↦ ∑ j : Fin (cubeCellCount hd N), α j * shiftedGaussianBump hd γ j y) x| ≤
      A * (gaussianBumpDerivConst k *
        (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k) := by
  rw [multiPartialDeriv_sum_shiftedGaussianBump]
  by_cases hex : ∃ j₀ : Fin (cubeCellCount hd N), knotheRosenblattGaussian d x ∈ openSubBox hd j₀
  · obtain ⟨j₀, hj₀⟩ := hex
    have hsingle : (∑ j : Fin (cubeCellCount hd N),
        α j * multiPartialDeriv ν (shiftedGaussianBump hd γ j) x) =
        α j₀ * multiPartialDeriv ν (shiftedGaussianBump hd γ j₀) x := by
      refine Finset.sum_eq_single j₀ (fun j _ hjne ↦ ?_)
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)
      rw [multiPartialDeriv_shiftedGaussianBump_eq_zero_of_notMem hd hN hγ1 j ν
        (Set.disjoint_left.mp (pairwise_disjoint_openSubBox hd hN hjne.symm) hj₀), mul_zero]
    rw [hsingle, abs_mul]
    exact mul_le_mul (hα j₀)
      (abs_multiPartialDeriv_shiftedGaussianBump_le hd hN hγ0 hγ1 j₀ hν x) (abs_nonneg _) hA0
  · push Not at hex
    have hzero : (∑ j : Fin (cubeCellCount hd N),
        α j * multiPartialDeriv ν (shiftedGaussianBump hd γ j) x) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [multiPartialDeriv_shiftedGaussianBump_eq_zero_of_notMem hd hN hγ1 j ν (hex j), mul_zero]
    rw [hzero, abs_zero]
    have := gaussianBumpDerivConst_pos k
    have : 0 < 1 - γ := sub_pos.mpr hγ1
    positivity

theorem gaussian_plateauSubBox_measure {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (j : Fin (cubeCellCount hd N)) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) (knotheRosenblattGaussian d ⁻¹' plateauSubBox hd γ j) =
      ENNReal.ofReal (γ ^ d / (cubeCellCount hd N : ℝ)) := by
  have hm := measurableSet_plateauSubBox hd γ j
  rw [(measurePreserving_knotheRosenblattGaussian d).measure_preimage hm.nullMeasurableSet,
    Measure.restrict_apply hm]
  have hsub : plateauSubBox hd γ j ⊆ (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) :=
    (plateauSubBox_subset_openSubBox hd hN hγ1 j).trans (openSubBox_subset_unitOpenCube hd hN j)
  rw [Set.inter_eq_left.mpr hsub, volume_plateauSubBox hd hγ0.le j]

/-- Plateau $L^p_{\rho_d}$ lower bound for `shiftedGaussianBump` via measure preservation
along `knotheRosenblattGaussian`: $\|\tilde{\phi}_{\gamma,j}\|_{L^p_{\rho_d}} \ge
(\gamma^d / M)^{1/p}$. -/
theorem eLpNorm_shiftedGaussianBump_ge {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (p : ℝ≥0∞) (hp : 0 < p)
    (j : Fin (cubeCellCount hd N)) :
    ENNReal.ofReal ((γ ^ d / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal) ≤
      eLpNorm (shiftedGaussianBump hd γ j) p (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hcd : AEStronglyMeasurable (shiftedCubeBump hd γ j)
      (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) :=
    (contDiff_shiftedCubeBump hd γ j (n := (⊤ : ℕ∞))).continuous.aestronglyMeasurable
  rw [show shiftedGaussianBump hd γ j = shiftedCubeBump hd γ j ∘ knotheRosenblattGaussian d
      from rfl, eLpNorm_comp_measurePreserving hcd (measurePreserving_knotheRosenblattGaussian d)]
  have hind : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖(plateauSubBox hd γ j).indicator (fun _ ↦ (1 : ℝ)) y‖ ≤ ‖shiftedCubeBump hd γ j y‖ := by
    intro y
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (shiftedCubeBump_nonneg hd γ j y)]
    by_cases hy : y ∈ plateauSubBox hd γ j
    · simp [hy, shiftedCubeBump_eq_one_of_mem_plateauSubBox hd hN hγ1 j hy]
    · simp [hy, shiftedCubeBump_nonneg hd γ j y]
  have hmono : eLpNorm ((plateauSubBox hd γ j).indicator (fun _ ↦ (1 : ℝ))) p
      (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) ≤
      eLpNorm (shiftedCubeBump hd γ j) p
        (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) :=
    eLpNorm_mono (aestronglyMeasurable_const.indicator (measurableSet_plateauSubBox hd γ j)) hind
  refine le_trans ?_ hmono
  have hsub : plateauSubBox hd γ j ⊆ (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) :=
    (plateauSubBox_subset_openSubBox hd hN hγ1 j).trans (openSubBox_subset_unitOpenCube hd hN j)
  have hmeas : (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))))
      (plateauSubBox hd γ j) = ENNReal.ofReal (γ ^ d / (cubeCellCount hd N : ℝ)) := by
    rw [Measure.restrict_apply (measurableSet_plateauSubBox hd γ j),
      Set.inter_eq_left.mpr hsub, volume_plateauSubBox hd hγ0.le j]
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · have hpos : (0 : ℝ≥0∞) < volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))
        (plateauSubBox hd γ j) := by
      have hM : (0 : ℝ) < cubeCellCount hd N :=
        Nat.cast_pos.mpr (lt_of_lt_of_le hN (le_cubeCellCount hd))
      rw [hmeas, ENNReal.ofReal_pos]
      exact div_pos (pow_pos hγ0 d) hM
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, ENNReal.ofReal_one]
    rw [eLpNorm_indicator_const' (measurableSet_plateauSubBox hd γ j).nullMeasurableSet
      hpos.ne' (by simp)]
    simp
  · rw [eLpNorm_indicator_const (measurableSet_plateauSubBox hd γ j).nullMeasurableSet
      hp.ne' hp_top, hmeas, eNorm_one, one_mul, one_div, ← ENNReal.toReal_inv,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg (pow_nonneg hγ0.le d) (Nat.cast_nonneg _))
        ENNReal.toReal_nonneg]

/-! ### Canonical $L^p_{\rho_d}$ Embedding, Point Evaluation, and Boundedness -/

/-- Canonical embedding of bounded continuous functions `EuclideanSpace ℝ (Fin d) →ᵇ ℝ` into
`Lp ℝ p (stdGaussian (EuclideanSpace ℝ (Fin d)))`. -/
def bcfToGaussianLp (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (EuclideanSpace ℝ (Fin d) →ᵇ ℝ) →L[ℝ] Lp ℝ p (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  BoundedContinuousFunction.toLp p (stdGaussian (EuclideanSpace ℝ (Fin d))) ℝ

theorem bcfToGaussianLp_def (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    bcfToGaussianLp d p =
      BoundedContinuousFunction.toLp p (stdGaussian (EuclideanSpace ℝ (Fin d))) ℝ := by rfl

theorem bcfToGaussianLp_coeFn {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    (bcfToGaussianLp d p g : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[stdGaussian _] g :=
  BoundedContinuousFunction.coeFn_toLp p (stdGaussian (EuclideanSpace ℝ (Fin d))) ℝ g

theorem bcfToGaussianLp_injective (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (bcfToGaussianLp d p) :=
  BoundedContinuousFunction.toLp_injective (stdGaussian (EuclideanSpace ℝ (Fin d)))

theorem bcfToGaussianLp_norm_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ‖bcfToGaussianLp d p g‖ ≤ ‖g‖ := by
  have hop : ‖bcfToGaussianLp d p‖ ≤ 1 := by
    have hnorm := BoundedContinuousFunction.toLp_norm_le
      (E := ℝ) (𝕜 := ℝ) (p := p) (stdGaussian (EuclideanSpace ℝ (Fin d)))
    have huniv : measureUnivNNReal (stdGaussian (EuclideanSpace ℝ (Fin d))) = 1 := by
      ext; simp [measureUnivNNReal]
    rw [huniv, NNReal.coe_one, Real.one_rpow] at hnorm
    simpa [bcfToGaussianLp] using hnorm
  exact (ContinuousLinearMap.le_opNorm (bcfToGaussianLp d p) g).trans
    (mul_le_of_le_one_left (norm_nonneg g) hop)

/-- Canonical point evaluation of an element `h : Lp ℝ p (stdGaussian (EuclideanSpace ℝ (Fin d)))`:
if `h` agrees `stdGaussian`-a.e. with a continuous function on `ℝ^d`, that representative is unique
everywhere by `instIsOpenPosMeasureStdGaussian` (`Continuous.ae_eq_iff_eq`). -/
def gaussianPointEval {d : ℕ} {p : ℝ≥0∞}
    (h : Lp ℝ p (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hex : ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous g ∧ (h : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[stdGaussian _] g
    then (Classical.choose hex) x else 0

theorem gaussianPointEval_eq_of_continuous {d : ℕ} {p : ℝ≥0∞}
    {h : Lp ℝ p (stdGaussian (EuclideanSpace ℝ (Fin d)))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    (hae : (h : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[stdGaussian _] g)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianPointEval h x = g x := by
  classical
  have hex : ∃ g' : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous g' ∧ (h : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[stdGaussian _] g' := ⟨g, hg, hae⟩
  rw [gaussianPointEval, dite_eq_left_of_eq_true (eq_true hex)]
  have hspec := Classical.choose_spec hex
  exact congrFun ((hspec.1.ae_eq_iff_eq (stdGaussian _) hg).mp (hspec.2.symm.trans hae)) x

theorem gaussianPointEval_bcfToGaussianLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianPointEval (bcfToGaussianLp d p g) x = g x :=
  gaussianPointEval_eq_of_continuous g.continuous (bcfToGaussianLp_coeFn g) x

theorem isBounded_image_ckRdUnitBall (d k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Bornology.IsBounded (bcfToGaussianLp d p '' ckRdUnitBall d k) := by
  refine (bcfToGaussianLp d p).lipschitzWith.isBounded_image ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ)]
  refine ⟨1, fun g hg ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, BoundedContinuousFunction.norm_le zero_le_one]
  intro x
  have h0 := (mem_ckRdUnitBall_iff.mp hg).2 0 (by simp [mem_multiIndexFinset_iff]) x
  simpa [multiPartialDeriv_zero, Real.norm_eq_abs] using h0

private lemma eLpNorm_zero_le_one_of_memGaussianWkpUnitBall {d k : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemGaussianWkpUnitBall d k q f) :
    eLpNorm f q (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ 1 := by
  obtain ⟨D, -, hweak, hnorm⟩ := memGaussianWkpUnitBall_iff.mp hf
  have hD0 : D 0 =ᵐ[volume.restrict Set.univ] f := (hasWeakMultiDeriv_iff.mp hweak).1
  rw [Measure.restrict_univ] at hD0
  have hac : stdGaussian (EuclideanSpace ℝ (Fin d)) ≪ volume := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  rw [← eLpNorm_congr_ae (hac.ae_eq hD0)]
  have h0mem : (0 : Fin d → ℕ) ∈ multiIndexFinset d k := by simp [mem_multiIndexFinset_iff]
  rw [multiDerivSobolevENorm_def] at hnorm
  split_ifs at hnorm with hq_top
  · subst hq_top
    exact (le_biSup (fun ν ↦ eLpNorm (D ν) ⊤ (stdGaussian _)) h0mem).trans hnorm
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
    have hpow := ENNReal.rpow_le_rpow hnorm hq_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne',
      ENNReal.rpow_one, ENNReal.one_rpow] at hpow
    have hterm : eLpNorm (D 0) q (stdGaussian _) ^ q.toReal ≤ 1 :=
      (Finset.single_le_sum (f := fun ν ↦ eLpNorm (D ν) q (stdGaussian _) ^ q.toReal)
        (fun _ _ ↦ by positivity) h0mem).trans hpow
    have hback := ENNReal.rpow_le_rpow hterm (one_div_nonneg.mpr hq_pos.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one,
      ENNReal.one_rpow] at hback

theorem isBounded_gaussianWkpUnitBallLp_of_le (d k : ℕ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    [Fact (1 ≤ p)] :
    Bornology.IsBounded (gaussianWkpUnitBallLp d k q p) := by
  rw [Metric.isBounded_iff_subset_closedBall
    (0 : Lp ℝ p (stdGaussian (EuclideanSpace ℝ (Fin d))))]
  refine ⟨1, fun h hh ↦ ?_⟩
  obtain ⟨f, hf, hae⟩ := mem_gaussianWkpUnitBallLp_iff.mp hh
  have hp_le : eLpNorm (h : EuclideanSpace ℝ (Fin d) → ℝ) p
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ 1 := by
    rw [eLpNorm_congr_ae hae]
    exact (eLpNorm_le_eLpNorm_of_exponent_le hpq).trans
      (eLpNorm_zero_le_one_of_memGaussianWkpUnitBall (hp.trans hpq) hf)
  rw [Metric.mem_closedBall, dist_zero_right, Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp_le)

theorem isBounded_gaussianWkpContUnitBallLp_of_le (d k : ℕ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p ≤ q) [Fact (1 ≤ p)] :
    Bornology.IsBounded (gaussianWkpContUnitBallLp d k q p) :=
  (isBounded_gaussianWkpUnitBallLp_of_le d k hp hpq).subset fun _ hh ↦
    let ⟨g, hg, hae⟩ := mem_gaussianWkpContUnitBallLp_iff.mp hh
    mem_gaussianWkpUnitBallLp_iff.mpr ⟨g, hg, hae⟩

/-! ### Gaussian Bump Combinations and $L^p_{\rho_d}$ Lower Bounds -/

/-- Linear combination $\sum_j \alpha_j \tilde{\phi}_{\gamma,j}$ of stretched Gaussian bumps. -/
def sumGaussianBumps {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ) (α : Fin (cubeCellCount hd N) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin (cubeCellCount hd N), α j * shiftedGaussianBump hd γ j x

theorem sumGaussianBumps_def {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ) (α : Fin (cubeCellCount hd N) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sumGaussianBumps hd γ α x =
      ∑ j : Fin (cubeCellCount hd N), α j * shiftedGaussianBump hd γ j x := by rfl

theorem multiPartialDeriv_sumGaussianBumps {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (α : Fin (cubeCellCount hd N) → ℝ) (ν : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    multiPartialDeriv ν (sumGaussianBumps hd γ α) x =
      ∑ j : Fin (cubeCellCount hd N), α j * multiPartialDeriv ν (shiftedGaussianBump hd γ j) x :=
  multiPartialDeriv_sum_shiftedGaussianBump hd γ α ν x

theorem contDiff_sumGaussianBumps {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (α : Fin (cubeCellCount hd N) → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (sumGaussianBumps hd γ α) :=
  ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_shiftedGaussianBump hd γ j)

theorem abs_sumGaussianBumps_le {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {γ : ℝ} (hγ1 : γ < 1)
    {α : Fin (cubeCellCount hd N) → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hα : ∀ j : Fin (cubeCellCount hd N), |α j| ≤ A)
    (x : EuclideanSpace ℝ (Fin d)) :
    |sumGaussianBumps hd γ α x| ≤ A := by
  by_cases hex : ∃ j₀ : Fin (cubeCellCount hd N), knotheRosenblattGaussian d x ∈ openSubBox hd j₀
  · obtain ⟨j₀, hj₀⟩ := hex
    have hsingle : sumGaussianBumps hd γ α x = α j₀ * shiftedGaussianBump hd γ j₀ x := by
      rw [sumGaussianBumps]
      refine Finset.sum_eq_single j₀ (fun j _ hjne ↦ ?_)
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)
      rw [shiftedGaussianBump_eq_zero_of_notMem hd hN hγ1 j
        (Set.disjoint_left.mp (pairwise_disjoint_openSubBox hd hN hjne.symm) hj₀), mul_zero]
    rw [hsingle, abs_mul, abs_of_nonneg (shiftedGaussianBump_nonneg hd γ j₀ x)]
    exact (mul_le_mul_of_nonneg_right (hα j₀) (shiftedGaussianBump_nonneg hd γ j₀ x)).trans
      (mul_le_of_le_one_right hA0 (shiftedGaussianBump_le_one hd γ j₀ x))
  · push Not at hex
    have hzero : sumGaussianBumps hd γ α x = 0 := by
      rw [sumGaussianBumps]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [shiftedGaussianBump_eq_zero_of_notMem hd hN hγ1 j (hex j), mul_zero]
    rw [hzero, abs_zero]
    exact hA0

/-- `sumGaussianBumps hd γ α` packaged as a `BoundedContinuousFunction`. -/
def sumGaussianBumpsBCF {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {γ : ℝ} (hγ1 : γ < 1)
    {α : Fin (cubeCellCount hd N) → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hα : ∀ j : Fin (cubeCellCount hd N), |α j| ≤ A) :
    EuclideanSpace ℝ (Fin d) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (sumGaussianBumps hd γ α)
    (contDiff_sumGaussianBumps hd γ α).continuous A
    fun x ↦ by simpa [Real.norm_eq_abs] using abs_sumGaussianBumps_le hd hN hγ1 hA0 hα x

@[simp]
theorem sumGaussianBumpsBCF_coeFn {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {γ : ℝ} (hγ1 : γ < 1)
    {α : Fin (cubeCellCount hd N) → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hα : ∀ j : Fin (cubeCellCount hd N), |α j| ≤ A) :
    (sumGaussianBumpsBCF hd hN hγ1 hA0 hα : EuclideanSpace ℝ (Fin d) → ℝ) =
      sumGaussianBumps hd γ α := by rfl

theorem bcf_mem_ckRdUnitBall_of_sumGaussianBumps {d N k : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {α : Fin (cubeCellCount hd N) → ℝ} {A : ℝ}
    (hA0 : 0 ≤ A) (hα : ∀ j : Fin (cubeCellCount hd N), |α j| ≤ A)
    (hder : A * (gaussianBumpDerivConst k *
      (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k) ≤ 1)
    {g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ}
    (hg : (g : EuclideanSpace ℝ (Fin d) → ℝ) = sumGaussianBumps hd γ α) :
    g ∈ ckRdUnitBall d k := by
  rw [mem_ckRdUnitBall_iff]
  refine ⟨?_, fun ν hν x ↦ ?_⟩
  · rw [hg]; exact (contDiff_sumGaussianBumps hd γ α).of_le (by simp)
  · rw [hg]
    exact (abs_multiPartialDeriv_sum_shiftedGaussianBump_le hd hN hγ0 hγ1 hA0 hα hν x).trans hder

theorem sumGaussianBumps_mem_ckRdUnitBall {d N k : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {α : Fin (cubeCellCount hd N) → ℝ} {A : ℝ}
    (hA0 : 0 ≤ A) (hα : ∀ j : Fin (cubeCellCount hd N), |α j| ≤ A)
    (hder : A * (gaussianBumpDerivConst k *
      (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k) ≤ 1) :
    sumGaussianBumpsBCF hd hN hγ1 hA0 hα ∈ ckRdUnitBall d k := by
  rw [mem_ckRdUnitBall_iff]
  have hfun : (sumGaussianBumpsBCF hd hN hγ1 hA0 hα : EuclideanSpace ℝ (Fin d) → ℝ) =
      sumGaussianBumps hd γ α := rfl
  refine ⟨?_, fun ν hν x ↦ ?_⟩
  · rw [hfun]; exact (contDiff_sumGaussianBumps hd γ α).of_le (by simp)
  · rw [hfun]
    exact (abs_multiPartialDeriv_sum_shiftedGaussianBump_le hd hN hγ0 hγ1 hA0 hα hν x).trans hder

theorem sumGaussianBumps_memGaussianWkpUnitBall {d N k : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (q : ℝ≥0∞) (hq : 1 ≤ q)
    {α : Fin (cubeCellCount hd N) → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hα : ∀ j : Fin (cubeCellCount hd N), |α j| ≤ A)
    (hder : ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
      (A * (gaussianBumpDerivConst k *
        (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k)) ≤ 1) :
    MemGaussianWkpUnitBall d k q (sumGaussianBumps hd γ α) := by
  let f := sumGaussianBumps hd γ α
  let D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ := fun ν ↦ multiPartialDeriv ν f
  let M : ℝ := A * (gaussianBumpDerivConst k *
    (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k)
  have hM0 : 0 ≤ M := by
    have := gaussianBumpDerivConst_pos k
    have : 0 < 1 - γ := sub_pos.mpr hγ1
    positivity
  have hD_bd : ∀ ν ∈ multiIndexFinset d k, ∀ x : EuclideanSpace ℝ (Fin d), |D ν x| ≤ M :=
    fun ν hν x ↦ abs_multiPartialDeriv_sum_shiftedGaussianBump_le hd hN hγ0 hγ1 hA0 hα hν x
  have hD_cd : ∀ ν : Fin d → ℕ, ContDiff ℝ (⊤ : ℕ∞) (D ν) :=
    fun ν ↦ contDiff_multiPartialDeriv ν (contDiff_sumGaussianBumps hd γ α)
  have hD_memLp : ∀ ν ∈ multiIndexFinset d k,
      MemLp (D ν) q (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun ν hν ↦
    MemLp.of_bound (hD_cd ν).continuous.aestronglyMeasurable M
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hD_bd ν hν x)
  have hD_eLp : ∀ ν ∈ multiIndexFinset d k,
      eLpNorm (D ν) q (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal M := by
    intro ν hν
    have hle := eLpNorm_le_of_ae_bound (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
      (p := q) (hD_cd ν).continuous.aestronglyMeasurable
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hD_bd ν hν x)
    have huniv : (stdGaussian (EuclideanSpace ℝ (Fin d))) Set.univ = 1 := measure_univ
    rwa [huniv, ENNReal.one_rpow, one_mul] at hle
  rw [memGaussianWkpUnitBall_iff]
  refine ⟨D, hD_memLp,
    hasWeakMultiDeriv_of_contDiff k MeasurableSet.univ (contDiff_sumGaussianBumps hd γ α), ?_⟩
  rw [multiDerivSobolevENorm_def]
  split_ifs with hq_top
  · subst hq_top
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, one_mul, mul_zero] at hder
    exact iSup₂_le fun ν hν ↦ (hD_eLp ν hν).trans (ENNReal.ofReal_le_one.mpr hder)
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
    have hcard : ((multiIndexFinset d k).card : ℝ) ≤ ((k : ℝ) + 1) * (d : ℝ) ^ k := by
      exact_mod_cast card_multiIndexFinset_le hd k
    have h1 : (∑ ν ∈ multiIndexFinset d k, eLpNorm (D ν) q (stdGaussian _) ^ q.toReal) ≤
        ∑ _ν ∈ multiIndexFinset d k, ENNReal.ofReal M ^ q.toReal :=
      Finset.sum_le_sum fun ν hν ↦ ENNReal.rpow_le_rpow (hD_eLp ν hν) hq_pos.le
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_rpow_of_nonneg hM0 hq_pos.le,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
    have hsum_le := h1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hM0 _)))
    have hpow := ENNReal.rpow_le_rpow hsum_le (one_div_nonneg.mpr hq_pos.le)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq_pos.le)] at hpow
    refine hpow.trans ?_
    rw [ENNReal.ofReal_le_one]
    have hrhs : ((((k : ℝ) + 1) * (d : ℝ) ^ k) * M ^ q.toReal) ^ (1 / q.toReal) =
        ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * M := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hM0 _),
        Real.mul_rpow (by positivity) (pow_nonneg (Nat.cast_nonneg d) _),
        ← Real.rpow_mul hM0, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
        ← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg d),
        one_div, ENNReal.toReal_inv]
    rwa [hrhs]

theorem sumGaussianBumps_eq_on_openSubBox {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ1 : γ < 1) (α : Fin (cubeCellCount hd N) → ℝ)
    (j : Fin (cubeCellCount hd N)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : knotheRosenblattGaussian d x ∈ openSubBox hd j) :
    sumGaussianBumps hd γ α x = α j * shiftedGaussianBump hd γ j x := by
  rw [sumGaussianBumps]
  refine Finset.sum_eq_single j (fun j' _ hjne ↦ ?_)
    (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)
  rw [shiftedGaussianBump_eq_zero_of_notMem hd hN hγ1 j'
    (Set.disjoint_left.mp (pairwise_disjoint_openSubBox hd hN hjne.symm) hx), mul_zero]

theorem sumGaussianBumps_eq_on_plateauSubBox {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ1 : γ < 1) (α : Fin (cubeCellCount hd N) → ℝ)
    (j : Fin (cubeCellCount hd N)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : knotheRosenblattGaussian d x ∈ plateauSubBox hd γ j) :
    sumGaussianBumps hd γ α x = α j := by
  rw [sumGaussianBumps_eq_on_openSubBox hd hN hγ1 α j
      (plateauSubBox_subset_openSubBox hd hN hγ1 j hx),
    shiftedGaussianBump_eq_one_of_mem hd hN hγ1 j hx, mul_one]

theorem eLpNorm_sumGaussianBumps_ge_top {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (α : Fin (cubeCellCount hd N) → ℝ)
    (j : Fin (cubeCellCount hd N)) :
    ENNReal.ofReal |α j| ≤
      eLpNorm (sumGaussianBumps hd γ α) ⊤ (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let S : Set (EuclideanSpace ℝ (Fin d)) := knotheRosenblattGaussian d ⁻¹' plateauSubBox hd γ j
  have hS_pos : 0 < μ S := by
    have hM : (0 : ℝ) < cubeCellCount hd N :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hN (le_cubeCellCount hd))
    rw [gaussian_plateauSubBox_measure hd hN hγ0 hγ1 j, ENNReal.ofReal_pos]
    exact div_pos (pow_pos hγ0 d) hM
  have hcd : AEStronglyMeasurable (sumGaussianBumps hd γ α) μ :=
    (contDiff_sumGaussianBumps hd γ α).continuous.aestronglyMeasurable
  rw [eLpNorm_exponent_top hcd, eLpNormEssSup_eq_essSup_eNorm, essSup_eq_sInf]
  refine le_sInf fun a ha ↦ ?_
  by_contra! hlt
  have hsub : S ⊆ {x | a < ‖sumGaussianBumps hd γ α x‖ₑ} := fun x hx ↦ by
    simpa [sumGaussianBumps_eq_on_plateauSubBox hd hN hγ1 α j hx,
      Real.eNorm_eq_ofReal_abs] using hlt
  exact hS_pos.ne' (measure_mono_null hsub ha)

theorem eLpNorm_sumGaussianBumps_ge_fin {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (α : Fin (cubeCellCount hd N) → ℝ) (T : Finset (Fin (cubeCellCount hd N))) :
    ENNReal.ofReal ((γ ^ d / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal *
        (∑ j ∈ T, |α j| ^ p.toReal) ^ (p⁻¹).toReal) ≤
      eLpNorm (sumGaussianBumps hd γ α) p (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
    (contDiff_sumGaussianBumps hd γ α).continuous.aestronglyMeasurable]
  let E : Fin (cubeCellCount hd N) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ knotheRosenblattGaussian d ⁻¹' plateauSubBox hd γ j
  have hE_meas : ∀ j, MeasurableSet (E j) := fun j ↦
    (measurableSet_plateauSubBox hd γ j).preimage (measurable_knotheRosenblattGaussian d)
  have hE_disj : Set.PairwiseDisjoint (↑T) E := fun j _ j' _ hjne ↦
    Set.disjoint_left.mpr fun x hxj hxj' ↦ Set.disjoint_left.mp
      (pairwise_disjoint_openSubBox hd hN hjne)
      (plateauSubBox_subset_openSubBox hd hN hγ1 j hxj)
      (plateauSubBox_subset_openSubBox hd hN hγ1 j' hxj')
  have hE_eq : ∀ j ∈ T, (∫⁻ x in E j, ‖sumGaussianBumps hd γ α x‖ₑ ^ p.toReal ∂μ) =
      ENNReal.ofReal (γ ^ d / (cubeCellCount hd N : ℝ) * |α j| ^ p.toReal) := by
    intro j _
    have hcongr : Set.EqOn (fun x ↦ ‖sumGaussianBumps hd γ α x‖ₑ ^ p.toReal)
        (fun _ ↦ ENNReal.ofReal (|α j| ^ p.toReal)) (E j) := fun x hx ↦ by
      dsimp only
      rw [sumGaussianBumps_eq_on_plateauSubBox hd hN hγ1 α j hx,
        Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    rw [setLIntegral_congr_fun (hE_meas j) hcongr, setLIntegral_const,
      gaussian_plateauSubBox_measure hd hN hγ0 hγ1 j,
      mul_comm, ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hγ0.le d) (Nat.cast_nonneg _))]
  have hbase_nn : 0 ≤ γ ^ d / (cubeCellCount hd N : ℝ) :=
    div_nonneg (pow_nonneg hγ0.le d) (Nat.cast_nonneg _)
  have hsum_nn : 0 ≤ ∑ j ∈ T, |α j| ^ p.toReal :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsum_lint : ENNReal.ofReal (γ ^ d / (cubeCellCount hd N : ℝ) *
        ∑ j ∈ T, |α j| ^ p.toReal) ≤
      ∫⁻ x, ‖sumGaussianBumps hd γ α x‖ₑ ^ p.toReal ∂μ := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      mul_nonneg hbase_nn (Real.rpow_nonneg (abs_nonneg _) _)]
    calc
      ∑ j ∈ T, ENNReal.ofReal (γ ^ d / (cubeCellCount hd N : ℝ) * |α j| ^ p.toReal)
        = ∑ j ∈ T, ∫⁻ x in E j, ‖sumGaussianBumps hd γ α x‖ₑ ^ p.toReal ∂μ :=
          Finset.sum_congr rfl fun j hj ↦ (hE_eq j hj).symm
      _ = ∫⁻ x in ⋃ j ∈ T, E j, ‖sumGaussianBumps hd γ α x‖ₑ ^ p.toReal ∂μ :=
          (lintegral_biUnion_finset hE_disj (fun j _ ↦ hE_meas j) _).symm
      _ ≤ ∫⁻ x, ‖sumGaussianBumps hd γ α x‖ₑ ^ p.toReal ∂μ := setLIntegral_le_lintegral _ _
  have hpow := ENNReal.rpow_le_rpow hsum_lint (one_div_nonneg.mpr hp_pos.le)
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hbase_nn hsum_nn) (one_div_nonneg.mpr hp_pos.le),
    Real.mul_rpow hbase_nn hsum_nn] at hpow
  simpa only [one_div, ENNReal.toReal_inv] using hpow

/-! ### Exponent Calibration Helpers -/

/-- Calibration parameter $\gamma \in (0, 1)$ balancing plateau volume against derivative growth. -/
def gaussianGamma (d k : ℕ) (p : ℝ≥0∞) : ℝ :=
  if k = 0 then (1 / 2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  else if p = ⊤ then 1 / 2
  else (d : ℝ) / ((k : ℝ) * p.toReal + (d : ℝ))

theorem gaussianGamma_pos {d k : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    0 < gaussianGamma d k p := by
  have _ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [gaussianGamma]
  split_ifs with hk hp_top
  · positivity
  · norm_num
  · have _ : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    positivity

theorem gaussianGamma_lt_one {d k : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    gaussianGamma d k p < 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [gaussianGamma]
  split_ifs with hk hp_top
  · exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  · norm_num
  · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    rw [div_lt_one (by positivity)]
    linarith [mul_pos hk_pos hp_pos]

theorem inv_one_sub_gaussianGamma_pow_le {d k : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    (1 - gaussianGamma d k p) ^ (-(k : ℝ)) ≤
      (2 : ℝ) ^ k * (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    by_cases hp_top : p = ⊤
    · subst hp_top
      rw [show gaussianGamma d k ⊤ = 1 / 2 by simp [gaussianGamma, hk]]
      have h12 : (1 - (1 / 2 : ℝ)) ^ (-(k : ℝ)) = (2 : ℝ) ^ k := by
        rw [show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
          Real.rpow_neg (by norm_num), inv_inv, Real.rpow_natCast]
      rw [h12]
      simp [Real.rpow_natCast]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
      have hγ : gaussianGamma d k p = (d : ℝ) / ((k : ℝ) * p.toReal + (d : ℝ)) := by
        simp [gaussianGamma, hk, hp_top]
      have h1m : (1 - gaussianGamma d k p)⁻¹ = 1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ) := by
        rw [hγ, ENNReal.toReal_inv]; field_simp; ring
      have h1m_pos : 0 < 1 - gaussianGamma d k p := sub_pos.mpr (gaussianGamma_lt_one hd p hp)
      rw [Real.rpow_neg h1m_pos.le, ← Real.inv_rpow h1m_pos.le, h1m]
      exact le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) (one_le_pow₀ (by norm_num))

theorem gaussianGamma_rpow_inv_ge {d k : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    (1 / 2 : ℝ) * Real.exp (-(k : ℝ)) ≤ (gaussianGamma d k p ^ d) ^ (p⁻¹).toReal := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hk : k = 0
  · subst hk
    have hγd : gaussianGamma d 0 p ^ d = 1 / 2 := by
      rw [show gaussianGamma d 0 p = (1 / 2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) by simp [gaussianGamma],
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    have hp_inv_le : (p⁻¹).toReal ≤ 1 := by
      rw [ENNReal.toReal_inv]
      by_cases hp_top : p = ⊤
      · simp [hp_top]
      · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp)
    rw [hγd]
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp_inv_le
  · have _ : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    by_cases hp_top : p = ⊤
    · subst hp_top
      have hpos : 0 < gaussianGamma d k ⊤ ^ d := pow_pos (gaussianGamma_pos hd ⊤ hp) d
      simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero]
      linarith [Real.exp_le_one_iff.mpr (by linarith : -(k : ℝ) ≤ 0)]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
      have hγ : gaussianGamma d k p = (d : ℝ) / ((k : ℝ) * p.toReal + (d : ℝ)) := by
        simp [gaussianGamma, hk, hp_top]
      have hγ0 : 0 < gaussianGamma d k p := gaussianGamma_pos hd p hp
      have hinv : (gaussianGamma d k p)⁻¹ = 1 + (k : ℝ) * p.toReal / (d : ℝ) := by
        rw [hγ]; field_simp; ring
      have hpow_le : (1 + (k : ℝ) * p.toReal / (d : ℝ)) ^ ((d : ℝ) / p.toReal) ≤
          Real.exp k := by
        have hexp_base : 1 + (k : ℝ) * p.toReal / (d : ℝ) ≤
            Real.exp ((k : ℝ) * p.toReal / (d : ℝ)) := by
          linarith [Real.add_one_le_exp ((k : ℝ) * p.toReal / (d : ℝ))]
        have h1 := Real.rpow_le_rpow (by positivity) hexp_base
          (by positivity : 0 ≤ (d : ℝ) / p.toReal)
        rw [← Real.exp_mul, show (k : ℝ) * p.toReal / (d : ℝ) * ((d : ℝ) / p.toReal) = k by
          field_simp [hd_pos.ne', hp_pos.ne']] at h1
        exact h1
      have hlhs : (gaussianGamma d k p ^ d) ^ (p⁻¹).toReal =
          ((1 + (k : ℝ) * p.toReal / (d : ℝ)) ^ ((d : ℝ) / p.toReal))⁻¹ := by
        have hgamm_inv : (gaussianGamma d k p ^ ((d : ℝ) * p.toReal⁻¹))⁻¹ =
            (1 + (k : ℝ) * p.toReal / (d : ℝ)) ^ ((d : ℝ) / p.toReal) := by
          rw [← Real.inv_rpow hγ0.le, hinv, ← div_eq_mul_inv]
        rw [ENNReal.toReal_inv, ← Real.rpow_natCast, ← Real.rpow_mul hγ0.le, ← hgamm_inv, inv_inv]
      rw [hlhs]
      have hhalf : (1 / 2 : ℝ) * Real.exp (-(k : ℝ)) ≤ Real.exp (-(k : ℝ)) := by
        linarith [(Real.exp_pos (-(k : ℝ))).le]
      rw [Real.exp_neg] at hhalf ⊢
      exact hhalf.trans (inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hpow_le)

theorem derivConst_mul_pow_le {d k N n cN : ℕ} (hd : 1 ≤ d)
    (hNn : N ≤ cN * n) (hcN : 1 ≤ cN) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    gaussianBumpDerivConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k /
        (1 - gaussianGamma d k p) ^ k ≤
      gaussianBumpDerivConst k * ((4 : ℝ) * (cN : ℝ)) ^ k *
        ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
          (n : ℝ) ^ ((k : ℝ) / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1m_pos : 0 < 1 - gaussianGamma d k p := sub_pos.mpr (gaussianGamma_lt_one hd p hp)
  have hinv := inv_one_sub_gaussianGamma_pow_le hd (k := k) p hp
  have hN_rpow : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤
      (cN : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    have h1 := (Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast hNn)
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (d : ℝ))).trans_eq
      (Real.mul_rpow (Nat.cast_nonneg cN) (Nat.cast_nonneg n))
    have hcN_le : (cN : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (cN : ℝ) := by
      have hcN1 : (1 : ℝ) ≤ (cN : ℝ) := by exact_mod_cast hcN
      have hd1 : (1 : ℝ) / (d : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast hd) (Nat.cast_nonneg d)
      simpa using Real.rpow_le_rpow_of_exponent_le hcN1 hd1
    exact h1.trans (mul_le_mul_of_nonneg_right hcN_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hpowN : (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k ≤
      (2 * (cN : ℝ)) ^ k * (n : ℝ) ^ ((k : ℝ) / (d : ℝ)) := by
    have h1 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hN_rpow zero_le_two) k
    have hn_pow : ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k = (n : ℝ) ^ ((k : ℝ) / (d : ℝ)) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))),
        ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1; ring
    rw [mul_pow, mul_pow, mul_pow, hn_pow] at h1
    simpa only [mul_pow, mul_assoc] using h1
  have hden : ((1 - gaussianGamma d k p) ^ k)⁻¹ = (1 - gaussianGamma d k p) ^ (-(k : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_neg h1m_pos.le]
  rw [div_eq_mul_inv, hden]
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hpowN (gaussianBumpDerivConst_pos k).le) hinv
    (Real.rpow_nonneg h1m_pos.le _) (by have := (gaussianBumpDerivConst_pos k).le; positivity)
  refine hmul.trans_eq ?_
  rw [show ((4 : ℝ) * (cN : ℝ)) ^ k = (2 * (cN : ℝ)) ^ k * (2 : ℝ) ^ k by
    rw [← mul_pow]; congr 1; ring]
  ring

theorem gaussian_widthRate_mul_inv_le {d k n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (p q : ℝ≥0∞) :
    widthLowerRate d k p q n *
        ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
          (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ))) ≤ 1 := by
  by_cases hk : k = 0
  · subst hk; rw [widthLowerRate_def]; simp
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have _ : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hbase : 0 < 1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ) := by positivity
    rw [widthLowerRate_def, ite_eq_right hk]
    refine le_of_eq ?_
    calc
      (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (-(k : ℝ)) *
          (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) *
          ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
            (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))
        = ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (-(k : ℝ)) *
            (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ)) *
          ((d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal)) *
          ((n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ))) := by ring
      _ = 1 := by
        rw [← Real.rpow_add hbase, neg_add_cancel, Real.rpow_zero,
          ← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero,
          ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul, one_mul]

theorem gaussian_cellCount_rpow_inv_ge {d n N : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hN_ge : n ≤ N) (hN_le : N ≤ 2 * n) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    (1 / 4 : ℝ) ≤ ((n : ℝ) / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal := by
  have hM_le : cubeCellCount hd N ≤ 4 * n :=
    (cubeCellCount_le_two_mul hd (hn.trans hN_ge)).trans (by omega)
  have hM_pos : (0 : ℝ) < cubeCellCount hd N :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (hn.trans hN_ge) (le_cubeCellCount hd))
  have hratio : (1 / 4 : ℝ) ≤ (n : ℝ) / (cubeCellCount hd N : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hM_pos]
    have hM_le' : (cubeCellCount hd N : ℝ) ≤ (4 : ℝ) * (n : ℝ) := by exact_mod_cast hM_le
    linarith
  have hp_inv_le : (p⁻¹).toReal ≤ 1 := by
    rw [ENNReal.toReal_inv]
    by_cases hp_top : p = ⊤
    · simp [hp_top]
    · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp)
  exact ((Real.rpow_one _).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp_inv_le)).trans
    (Real.rpow_le_rpow (by norm_num) hratio ENNReal.toReal_nonneg)

theorem widthLowerRate_le_one {d k n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (p q : ℝ≥0∞) :
    widthLowerRate d k p q n ≤ 1 := by
  by_cases hk : k = 0
  · rw [widthLowerRate_def]; simp [hk]
  · have h1 : (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (-(k : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [show 0 ≤ (d : ℝ) * (p⁻¹).toReal / (k : ℝ) by positivity]) (by linarith)
    have h2 : (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd)
        (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg))
    have h3 : (n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
        (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg d)))
    rw [widthLowerRate_def, ite_eq_right hk]
    have h12 : (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (-(k : ℝ)) *
        (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg d) _)).trans
        (by simpa using h2)
    exact (mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans
      (by simpa using h3)

end Papers.arxiv_2405_15992

end
