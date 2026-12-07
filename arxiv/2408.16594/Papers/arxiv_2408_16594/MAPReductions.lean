module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Flock, Y Dong, F Uribe, O Zahm,
   "Continuous Gaussian mixture solution for linear Bayesian inversion with application to
   Laplace priors", arXiv:2408.16594, https://arxiv.org/abs/2408.16594, DOI:
   https://doi.org/10.1088/1361-6420/add6cf. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2408_16594.DimensionReduction

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# MAP Approximation, Sparse Block/Woodbury Reductions & Bayesian LASSO

This module formalizes Section 3.2.2 (`Equations (26)--(28)` and `Algorithm 3`), Section 3.3
(`Equation (29)`), Section 4 rate and smoothed-Laplace Hessian formulas (`\label{eq:delta}`,
`\label{sec:1D_approx_sam_2}`), and Appendix C.2 (`\label{proof:pos_mixing_lap_max}`,
`Equations (34)--(35)`) of Flock, Dong, Uribe, and Zahm (`arXiv:2408.16594v1`) under standard
Lean axioms:

1. **MAP-approximated posterior mixing density (`Section 3.2.2`, Equations `(26)--(28)`)**:
   `mapActiveSet`, `mapMarginalMixingUnnorm`, `mapMarginalMixingDensity`,
   `mapJointMixingDensity`, `mapApproxPosteriorDensity`, `mapNegLogPosteriorHessianBlock`,
   positivity and unit-integral normalization on $\mathbb{R}_{>0}^d$, and exact identification
   with $[-\nabla^2 \log \pi(w^{\mathrm{MAP}} \mid y)]_{[\mathcal{I}, \mathcal{I}]}$.
2. **Sparse block & Woodbury reductions (`Appendix C.2`, Equations `(34)--(35)`)**:
   `activeWhitenedGram`, `coordSplitPerm_whitenedGram_conj`,
   `det_whitenedGram_eq_det_activeBlock`, `inv_whitenedGram_eq_activeBlock`,
   `capacitanceMat_eq_add_selectRows`, `woodbury_capacitance_inv`, and
   `exists_sparse_block_erratum_counterexample`.
3. **Bayesian LASSO, Section 4 formulas, errata counterexamples, and non-vacuity**:
   `bayesianLasso_posterior_equivalence`, `besovWaveletRate`,
   `smoothedLaplacePotential`, `smoothedLaplaceHessianDiag`,
   `smoothedLaplaceHessian_hasDerivAt`, `exists_bayesianLasso_precision_and_rate_counterexample`,
   `exists_smoothedLaplace_hessian_counterexample`, and
   `exists_nondegenerate_laplace_inverse_problem_witness`.
-/

public section

noncomputable section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_16594

/-! ### Section 3.2.2 & Appendix C.2: MAP Approximation, Sparse Block & Woodbury Reductions -/

section MAPDefs

variable {d : Type*}

/-- Active support index set $\mathcal{I} = \{i \in \{1, \dots, d\} \mid w^{\mathrm{MAP}}_i > 0\}$
(`Section 3.2.2`, Equation `(27)`). -/
def mapActiveSet [Fintype d] (wMAP : d → ℝ) : Finset d := Finset.univ.filter (fun i ↦ 0 < wMAP i)

/-- Membership characterization for `mapActiveSet`. -/
@[simp] theorem mem_mapActiveSet_iff [Fintype d] (wMAP : d → ℝ) (i : d) :
    i ∈ mapActiveSet wMAP ↔ 0 < wMAP i := by unfold mapActiveSet; simp

/-- Any coordinate outside `mapActiveSet wMAP` vanishes when $w^{\mathrm{MAP}} \in
\mathbb{R}_{\ge 0}^d$. -/
theorem mapActiveSet_eq_zero_of_nonneg_of_notMem [Fintype d] {wMAP : d → ℝ}
    (hwMAP : ∀ k, 0 ≤ wMAP k) {j : d} (hj : j ∉ mapActiveSet wMAP) : wMAP j = 0 := by
  rw [mem_mapActiveSet_iff, not_lt] at hj
  exact le_antisymm hj (hwMAP j)

/-- Unnormalized MAP-approximated marginal posterior mixing density on $\mathbb{R}_{>0}^r$
(`Section 3.2.2`, Equation `(28)`). -/
def mapMarginalMixingUnnorm (I : Finset d) (wMAP_I : {i // i ∈ I} → ℝ)
    (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) (w_I : {i // i ∈ I} → ℝ) : ℝ :=
  if ∀ i : {i // i ∈ I}, 0 < w_I i then
    Real.exp (-(1 / 2 : ℝ) * ((w_I - wMAP_I) ⬝ᵥ (precMAP *ᵥ (w_I - wMAP_I))))
  else 0

/-- Unfolding lemma for `mapMarginalMixingUnnorm`. -/
theorem mapMarginalMixingUnnorm_def (I : Finset d) (wMAP_I : {i // i ∈ I} → ℝ)
    (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) (w_I : {i // i ∈ I} → ℝ) :
    mapMarginalMixingUnnorm I wMAP_I precMAP w_I =
      if ∀ i : {i // i ∈ I}, 0 < w_I i then
        Real.exp (-(1 / 2 : ℝ) * ((w_I - wMAP_I) ⬝ᵥ (precMAP *ᵥ (w_I - wMAP_I))))
      else 0 := by unfold mapMarginalMixingUnnorm; rfl

/-- `mapMarginalMixingUnnorm` is everywhere nonnegative. -/
theorem mapMarginalMixingUnnorm_nonneg (I : Finset d) (wMAP_I : {i // i ∈ I} → ℝ)
    (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) (w_I : {i // i ∈ I} → ℝ) :
    0 ≤ mapMarginalMixingUnnorm I wMAP_I precMAP w_I := by
  rw [mapMarginalMixingUnnorm_def]
  split_ifs
  · exact Real.exp_nonneg _
  · exact le_rfl

/-- `mapMarginalMixingUnnorm` is strictly positive on $\mathbb{R}_{>0}^r$. -/
theorem mapMarginalMixingUnnorm_pos_of_pos (I : Finset d) (wMAP_I : {i // i ∈ I} → ℝ)
    (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) {w_I : {i // i ∈ I} → ℝ}
    (hw_I : ∀ i : {i // i ∈ I}, 0 < w_I i) :
    0 < mapMarginalMixingUnnorm I wMAP_I precMAP w_I := by
  rw [mapMarginalMixingUnnorm_def]
  simp [hw_I, Real.exp_pos]

/-- Normalized MAP-approximated marginal posterior mixing density
$\tilde\pi_r^{\mathrm{MAP}}(w_{\mathcal{I}} \mid y)$ (`Section 3.2.2`, Equation `(28)`). -/
def mapMarginalMixingDensity (I : Finset d) (wMAP_I : {i // i ∈ I} → ℝ)
    (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) (w_I : {i // i ∈ I} → ℝ) : ℝ :=
  mapMarginalMixingUnnorm I wMAP_I precMAP w_I /
    ∫ u_I : {i // i ∈ I} → ℝ, mapMarginalMixingUnnorm I wMAP_I precMAP u_I

/-- Unfolding lemma for `mapMarginalMixingDensity`. -/
theorem mapMarginalMixingDensity_def (I : Finset d) (wMAP_I : {i // i ∈ I} → ℝ)
    (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) (w_I : {i // i ∈ I} → ℝ) :
    mapMarginalMixingDensity I wMAP_I precMAP w_I =
      mapMarginalMixingUnnorm I wMAP_I precMAP w_I /
        ∫ u_I : {i // i ∈ I} → ℝ, mapMarginalMixingUnnorm I wMAP_I precMAP u_I := by
  unfold mapMarginalMixingDensity; rfl

/-- `mapMarginalMixingDensity` is everywhere nonnegative. -/
theorem mapMarginalMixingDensity_nonneg (I : Finset d) (wMAP_I : {i // i ∈ I} → ℝ)
    (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) (w_I : {i // i ∈ I} → ℝ) :
    0 ≤ mapMarginalMixingDensity I wMAP_I precMAP w_I :=
  div_nonneg (mapMarginalMixingUnnorm_nonneg I wMAP_I precMAP w_I)
    (integral_nonneg fun u_I ↦ mapMarginalMixingUnnorm_nonneg I wMAP_I precMAP u_I)

/-- MAP-approximated joint posterior mixing density
$\tilde\pi_r^{\mathrm{MAP}}(w \mid y) = \tilde{\pi}_r^{\mathrm{MAP}}(w_{\mathcal{I}} \mid y)\,
\pi(w_{\mathcal{J}})$ supported on $w \in \mathbb{R}_{>0}^d$ (`Section 3.2.2`, Equation `(27)`).
-/
def mapJointMixingDensity [Fintype d] (I : Finset d) (lam : d → ℝ) (wMAP_I : {i // i ∈ I} → ℝ)
    (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) (w : d → ℝ) : ℝ := by
  classical
  exact if ∀ j : {j // j ∉ I}, 0 < w j.1 then
    mapMarginalMixingDensity I wMAP_I precMAP (fun i : {i // i ∈ I} ↦ w i.1) *
      expMixingDensity (fun j : {j // j ∉ I} ↦ lam j.1) (fun j : {j // j ∉ I} ↦ w j.1)
  else 0

/-- Unfolding lemma for `mapJointMixingDensity`. -/
theorem mapJointMixingDensity_def [Fintype d] (I : Finset d) (lam : d → ℝ)
    (wMAP_I : {i // i ∈ I} → ℝ) (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) (w : d → ℝ) :
    mapJointMixingDensity I lam wMAP_I precMAP w = by
      classical
      exact if ∀ j : {j // j ∉ I}, 0 < w j.1 then
        mapMarginalMixingDensity I wMAP_I precMAP (fun i : {i // i ∈ I} ↦ w i.1) *
          expMixingDensity (fun j : {j // j ∉ I} ↦ lam j.1) (fun j : {j // j ∉ I} ↦ w j.1)
      else 0 := by
  unfold mapJointMixingDensity; rfl

/-- `mapJointMixingDensity` vanishes outside the strictly positive orthant $\mathbb{R}_{>0}^d$. -/
theorem mapJointMixingDensity_eq_zero_of_not_pos [Fintype d] (I : Finset d) (lam : d → ℝ)
    (wMAP_I : {i // i ∈ I} → ℝ) (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ)
    {w : d → ℝ} (hw : ¬ ∀ k : d, 0 < w k) :
    mapJointMixingDensity I lam wMAP_I precMAP w = 0 := by
  classical
  rw [mapJointMixingDensity_def]
  split_ifs with hJ
  · have hI : ¬ ∀ i : {i // i ∈ I}, 0 < w i.1 := fun hI ↦ hw fun k ↦
      if hk : k ∈ I then hI ⟨k, hk⟩ else hJ ⟨k, hk⟩
    rw [mapMarginalMixingDensity_def, mapMarginalMixingUnnorm_def]
    split_ifs; simp
  · rfl

/-- `mapJointMixingDensity` is everywhere nonnegative whenever $\lambda_j \ge 0$ for
$j \notin \mathcal{I}$. -/
theorem mapJointMixingDensity_nonneg [Fintype d] (I : Finset d) {lam : d → ℝ}
    (hlam_J : ∀ j ∉ I, 0 ≤ lam j) (wMAP_I : {i // i ∈ I} → ℝ)
    (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) (w : d → ℝ) :
    0 ≤ mapJointMixingDensity I lam wMAP_I precMAP w := by
  classical
  rw [mapJointMixingDensity_def]
  split_ifs
  · refine mul_nonneg (mapMarginalMixingDensity_nonneg I wMAP_I precMAP _) ?_
    rw [expMixingDensity_def]
    exact Finset.prod_nonneg fun j _ ↦ mul_nonneg (hlam_J j.1 j.2) (Real.exp_nonneg _)
  · exact le_rfl

/-- MAP-approximated posterior density $\tilde\pi_r^{\mathrm{MAP}}(x \mid y)$
(`Section 3.2.2`, Equation `(28)`). -/
def mapApproxPosteriorDensity {X : Type*} [Fintype d] (μ_leb : Measure (d → ℝ)) (I : Finset d)
    (lam : d → ℝ) (wMAP_I : {i // i ∈ I} → ℝ)
    (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) (πX_WY : (d → ℝ) → X → ℝ) (x : X) : ℝ :=
  ∫ w, πX_WY w x * mapJointMixingDensity I lam wMAP_I precMAP w ∂μ_leb

/-- Unfolding lemma for `mapApproxPosteriorDensity`. -/
theorem mapApproxPosteriorDensity_def {X : Type*} [Fintype d] (μ_leb : Measure (d → ℝ))
    (I : Finset d) (lam : d → ℝ) (wMAP_I : {i // i ∈ I} → ℝ)
    (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) (πX_WY : (d → ℝ) → X → ℝ) (x : X) :
    mapApproxPosteriorDensity μ_leb I lam wMAP_I precMAP πX_WY x =
      ∫ w, πX_WY w x * mapJointMixingDensity I lam wMAP_I precMAP w ∂μ_leb := by
  unfold mapApproxPosteriorDensity; rfl

/-- `mapApproxPosteriorDensity` is nonnegative whenever $\lambda_j \ge 0$ for $j \notin \mathcal{I}$
and $\pi(x \mid w, y) \ge 0$. -/
theorem mapApproxPosteriorDensity_nonneg {X : Type*} [Fintype d] (μ_leb : Measure (d → ℝ))
    (I : Finset d) {lam : d → ℝ} (hlam_J : ∀ j ∉ I, 0 ≤ lam j) (wMAP_I : {i // i ∈ I} → ℝ)
    (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) {πX_WY : (d → ℝ) → X → ℝ}
    (hk_nn : ∀ w x, 0 ≤ πX_WY w x) (x : X) :
    0 ≤ mapApproxPosteriorDensity μ_leb I lam wMAP_I precMAP πX_WY x :=
  integral_nonneg fun w ↦
    mul_nonneg (hk_nn w x) (mapJointMixingDensity_nonneg I hlam_J wMAP_I precMAP w)

end MAPDefs

section MAPNormalizationAndHessian

/-- Measurability of `mapMarginalMixingUnnorm`. -/
theorem measurable_mapMarginalMixingUnnorm {d : Type*} (I : Finset d) (wMAP_I : {i // i ∈ I} → ℝ)
    (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) :
    Measurable (mapMarginalMixingUnnorm I wMAP_I precMAP) := by
  have hset : MeasurableSet {w_I : {i // i ∈ I} → ℝ | ∀ i : {i // i ∈ I}, 0 < w_I i} := by
    rw [show {w_I : {i // i ∈ I} → ℝ | ∀ i : {i // i ∈ I}, 0 < w_I i} =
        ⋂ i : {i // i ∈ I}, {w_I | 0 < w_I i} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  have hcont : Continuous (fun w_I : {i // i ∈ I} → ℝ ↦
      Real.exp (-(1 / 2 : ℝ) * ((w_I - wMAP_I) ⬝ᵥ (precMAP *ᵥ (w_I - wMAP_I))))) := by
    simp only [dotProduct, mulVec]; fun_prop
  rw [show mapMarginalMixingUnnorm I wMAP_I precMAP =
      {w_I : {i // i ∈ I} → ℝ | ∀ i : {i // i ∈ I}, 0 < w_I i}.indicator
        (fun w_I ↦ Real.exp (-(1 / 2 : ℝ) * ((w_I - wMAP_I) ⬝ᵥ (precMAP *ᵥ (w_I - wMAP_I))))) from
      funext fun w_I ↦ by simp [mapMarginalMixingUnnorm_def, Set.indicator]]
  exact hcont.measurable.indicator hset

/-- Integrability of the truncated Gaussian unnormalized density `mapMarginalMixingUnnorm` on
$\{i \mid i \in \mathcal{I}\} \to \mathbb{R}$ whenever `precMAP.PosDef`. -/
theorem integrable_mapMarginalMixingUnnorm {d : Type*} (I : Finset d) (wMAP_I : {i // i ∈ I} → ℝ)
    {precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ} (hprec : precMAP.PosDef) :
    Integrable (mapMarginalMixingUnnorm I wMAP_I precMAP) volume := by
  classical
  let S : Matrix {i // i ∈ I} {i // i ∈ I} ℝ := precMAP⁻¹
  have hS : S.PosDef := hprec.inv
  have hS_inv : S⁻¹ = precMAP :=
    Matrix.nonsing_inv_nonsing_inv precMAP (isUnit_iff_ne_zero.mpr hprec.det_pos.ne')
  let m : EuclideanSpace ℝ {i // i ∈ I} := WithLp.toLp 2 wMAP_I
  let g : EuclideanSpace ℝ {i // i ∈ I} → ℝ := TauCeti.Probability.multivariateGaussianPDFReal m S
  have hg_int_eucl : Integrable g volume := by
    have hprob : IsProbabilityMeasure (ProbabilityTheory.multivariateGaussian m S) :=
      inferInstance
    have hdens := TauCeti.Probability.multivariateGaussian_eq_withDensity hS m
    have hlint : ∫⁻ x, TauCeti.Probability.multivariateGaussianPDF m S x ∂volume ≠ ⊤ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hdens]
      exact measure_ne_top _ _
    have hint_toReal : Integrable
        (fun x ↦ (ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x)).toReal)
        volume :=
      (integrable_toReal_iff
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)).mpr
        (by simpa [TauCeti.Probability.multivariateGaussianPDF_def] using hlint)
    exact hint_toReal.congr (ae_of_all _ fun x ↦
      ENNReal.toReal_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S x))
  have hg_int : Integrable (fun w_I : {i // i ∈ I} → ℝ ↦ g (WithLp.toLp 2 w_I)) volume :=
    (PiLp.volume_preserving_toLp (ι := {i // i ∈ I})).integrable_comp_of_integrable hg_int_eucl
  let C : ℝ := (2 * Real.pi) ^ ((Fintype.card {i // i ∈ I} : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)
  have hC_pos : 0 < C := by
    have hdet : 0 < S.det := hS.det_pos
    dsimp only [C]; positivity
  refine (hg_int.const_mul C).mono'
    (measurable_mapMarginalMixingUnnorm I wMAP_I precMAP).aestronglyMeasurable ?_
  filter_upwards with w_I
  rw [Real.norm_of_nonneg (mapMarginalMixingUnnorm_nonneg I wMAP_I precMAP w_I),
    mapMarginalMixingUnnorm_def]
  split_ifs
  · dsimp only [g, C, m]
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    have hinner : inner ℝ (WithLp.toLp 2 w_I - WithLp.toLp 2 wMAP_I)
        (S⁻¹.toEuclideanLin (WithLp.toLp 2 w_I - WithLp.toLp 2 wMAP_I)) =
        (w_I - wMAP_I) ⬝ᵥ (precMAP *ᵥ (w_I - wMAP_I)) := by
      rw [hS_inv]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact dotProduct_comm _ _
    rw [hinner]
    have h1 : (2 * Real.pi) ^ ((Fintype.card {i // i ∈ I} : ℝ) / 2) *
        (2 * Real.pi) ^ (-(Fintype.card {i // i ∈ I} : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity)]; ring_nf; exact Real.rpow_zero _
    have h2 : S.det ^ ((1 : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hS.det_pos]; norm_num
    refine le_of_eq ?_
    calc Real.exp (-(1 / 2 : ℝ) * ((w_I - wMAP_I) ⬝ᵥ (precMAP *ᵥ (w_I - wMAP_I))))
        = ((2 * Real.pi) ^ ((Fintype.card {i // i ∈ I} : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Fintype.card {i // i ∈ I} : ℝ) / 2)) *
          (S.det ^ ((1 : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
          Real.exp (-((w_I - wMAP_I) ⬝ᵥ (precMAP *ᵥ (w_I - wMAP_I))) / 2) := by
            rw [h1, h2, one_mul, one_mul]; congr 1; ring
      _ = (2 * Real.pi) ^ ((Fintype.card {i // i ∈ I} : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2) *
          ((2 * Real.pi) ^ (-(Fintype.card {i // i ∈ I} : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-((w_I - wMAP_I) ⬝ᵥ (precMAP *ᵥ (w_I - wMAP_I))) / 2)) := by
            ring
  · exact mul_nonneg hC_pos.le (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)

/-- Strictly positive normalizing constant for `mapMarginalMixingUnnorm` whenever
`precMAP.PosDef`. -/
theorem integral_mapMarginalMixingUnnorm_pos {d : Type*} (I : Finset d) (wMAP_I : {i // i ∈ I} → ℝ)
    {precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ} (hprec : precMAP.PosDef) :
    0 < ∫ u_I : {i // i ∈ I} → ℝ, mapMarginalMixingUnnorm I wMAP_I precMAP u_I := by
  let box : Set ({i // i ∈ I} → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hbox_vol : volume box = 1 := by
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ioo]
  have hint_all := integrable_mapMarginalMixingUnnorm I wMAP_I hprec
  have hle : (∫ u_I in box, mapMarginalMixingUnnorm I wMAP_I precMAP u_I) ≤
      ∫ u_I, mapMarginalMixingUnnorm I wMAP_I precMAP u_I :=
    setIntegral_le_integral hint_all (ae_of_all _ (mapMarginalMixingUnnorm_nonneg I wMAP_I precMAP))
  have hbox_pos : 0 < ∫ u_I in box, mapMarginalMixingUnnorm I wMAP_I precMAP u_I := by
    refine lt_of_le_of_ne
      (setIntegral_nonneg hbox_meas fun u_I _ ↦ mapMarginalMixingUnnorm_nonneg I wMAP_I precMAP u_I)
      (Ne.symm fun hzero ↦ ?_)
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ (mapMarginalMixingUnnorm_nonneg I wMAP_I precMAP))
      hint_all.integrableOn).mp hzero
    have hae' : (volume.restrict box)
        {u_I | ¬ mapMarginalMixingUnnorm I wMAP_I precMAP u_I = 0} = 0 := hae
    rw [Measure.restrict_apply' hbox_meas] at hae'
    have hsub : box ⊆ {u_I | ¬ mapMarginalMixingUnnorm I wMAP_I precMAP u_I = 0} ∩ box := by
      intro u_I hu_I
      refine ⟨?_, hu_I⟩
      exact (mapMarginalMixingUnnorm_pos_of_pos I wMAP_I precMAP fun i ↦ (hu_I i trivial).1).ne'
    have hvol0 : volume box = 0 := measure_mono_null hsub hae'
    rw [hbox_vol] at hvol0
    exact one_ne_zero hvol0
  exact lt_of_lt_of_le hbox_pos hle

/-- Measurability of `mapMarginalMixingDensity`. -/
theorem measurable_mapMarginalMixingDensity {d : Type*} (I : Finset d) (wMAP_I : {i // i ∈ I} → ℝ)
    (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) :
    Measurable (mapMarginalMixingDensity I wMAP_I precMAP) :=
  (measurable_mapMarginalMixingUnnorm I wMAP_I precMAP).div_const _

/-- Integrability of `mapMarginalMixingDensity` when `precMAP.PosDef`. -/
theorem integrable_mapMarginalMixingDensity {d : Type*} (I : Finset d) (wMAP_I : {i // i ∈ I} → ℝ)
    {precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ} (hprec : precMAP.PosDef) :
    Integrable (mapMarginalMixingDensity I wMAP_I precMAP) volume :=
  (integrable_mapMarginalMixingUnnorm I wMAP_I hprec).div_const _

/-- Unit-integral normalization $\int \tilde\pi_r^{\mathrm{MAP}}(w_{\mathcal{I}} \mid y)\,
\mathrm{d}w_{\mathcal{I}} = 1$ (`Section 3.2.2`, Equation `(28)`). -/
theorem integral_mapMarginalMixingDensity_eq_one {d : Type*} (I : Finset d)
    (wMAP_I : {i // i ∈ I} → ℝ) {precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ}
    (hprec : precMAP.PosDef) :
    ∫ w_I : {i // i ∈ I} → ℝ, mapMarginalMixingDensity I wMAP_I precMAP w_I = 1 := by
  simp_rw [mapMarginalMixingDensity_def]
  rw [integral_div, div_self (integral_mapMarginalMixingUnnorm_pos I wMAP_I hprec).ne']

private lemma prod_exponentialPDFReal_integrable_and_integral_eq_one {κ : Type*} [Fintype κ]
    {r : κ → ℝ} (hr : ∀ j, 0 < r j) :
    Integrable (fun u : κ → ℝ ↦ ∏ j, ProbabilityTheory.exponentialPDFReal (r j) (u j)) volume ∧
      (∫ u : κ → ℝ, ∏ j, ProbabilityTheory.exponentialPDFReal (r j) (u j)) = 1 := by
  have h1d : ∀ c : ℝ, 0 < c →
      Integrable (ProbabilityTheory.exponentialPDFReal c) volume ∧
        (∫ t : ℝ, ProbabilityTheory.exponentialPDFReal c t) = 1 := by
    intro c hc
    have hp : IsProbabilityMeasure (ProbabilityTheory.expMeasure c) :=
      isProbabilityMeasure_expMeasure hc
    have hdens := TauCeti.Probability.expMeasure_eq_withDensity c
    have hlint : ∫⁻ t, ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal c t) ∂volume = 1 := by
      change ∫⁻ t, ProbabilityTheory.exponentialPDF c t ∂volume = 1
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hdens, measure_univ]
    have hint_toReal : Integrable
        (fun t : ℝ ↦ (ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal c t)).toReal) volume :=
      (integrable_toReal_iff
        (ProbabilityTheory.measurable_exponentialPDFReal c).ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)).mpr
        (by rw [hlint]; exact ENNReal.one_ne_top)
    have hint : Integrable (ProbabilityTheory.exponentialPDFReal c) volume :=
      hint_toReal.congr (ae_of_all _ fun t ↦
        ENNReal.toReal_ofReal (ProbabilityTheory.exponentialPDFReal_nonneg hc t))
    have hval : (∫ t : ℝ, ProbabilityTheory.exponentialPDFReal c t) = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ (ProbabilityTheory.exponentialPDFReal_nonneg hc))
          (ProbabilityTheory.measurable_exponentialPDFReal c).aestronglyMeasurable,
        hlint, ENNReal.toReal_one]
    exact ⟨hint, hval⟩
  have hfin : ∀ (n : ℕ) (s : Fin n → ℝ), (∀ j, 0 < s j) →
      Integrable (fun u : Fin n → ℝ ↦ ∏ j, ProbabilityTheory.exponentialPDFReal (s j) (u j))
        volume ∧
        (∫ u : Fin n → ℝ, ∏ j, ProbabilityTheory.exponentialPDFReal (s j) (u j)) = 1 := by
    intro n
    induction n with
    | zero =>
      intro s _
      have hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) :=
        ⟨by rw [Measure.pi_univ]; simp⟩
      rw [MeasureTheory.volume_pi]
      exact ⟨integrable_const 1, by simp⟩
    | succ n ih =>
      intro s hs
      rcases h1d (s 0) (hs 0) with ⟨hint_head, hval_head⟩
      rcases ih (fun j ↦ s j.succ) (fun j ↦ hs j.succ) with ⟨hint_tail, hval_tail⟩
      let pe := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have mp : MeasurePreserving pe volume (volume.prod volume) := by
        convert MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hprod_eq :
          (fun u : Fin (n + 1) → ℝ ↦ ∏ j, ProbabilityTheory.exponentialPDFReal (s j) (u j)) =
          (fun q : ℝ × (Fin n → ℝ) ↦
            ProbabilityTheory.exponentialPDFReal (s 0) q.1 *
              ∏ j : Fin n, ProbabilityTheory.exponentialPDFReal (s j.succ) (q.2 j)) ∘ pe := by
        ext u
        change (∏ j, ProbabilityTheory.exponentialPDFReal (s j) (u j)) =
          ProbabilityTheory.exponentialPDFReal (s 0) (u 0) *
            ∏ j : Fin n, ProbabilityTheory.exponentialPDFReal (s j.succ) (u j.succ)
        exact Fin.prod_univ_succ _
      rw [hprod_eq]
      refine ⟨mp.integrable_comp_of_integrable (hint_head.mul_prod hint_tail), ?_⟩
      dsimp only [Function.comp_def]
      rw [mp.integral_comp' (g := fun q : ℝ × (Fin n → ℝ) ↦
          ProbabilityTheory.exponentialPDFReal (s 0) q.1 *
            ∏ j : Fin n, ProbabilityTheory.exponentialPDFReal (s j.succ) (q.2 j)),
        MeasureTheory.integral_prod_mul (f := ProbabilityTheory.exponentialPDFReal (s 0))
          (g := fun v : Fin n → ℝ ↦
            ∏ j : Fin n, ProbabilityTheory.exponentialPDFReal (s j.succ) (v j)),
        hval_head, hval_tail, mul_one]
  rcases hfin (Fintype.card κ) (fun k ↦ r ((Fintype.equivFin κ).symm k))
    (fun k ↦ hr _) with ⟨hint_fin, hval_fin⟩
  let e := Fintype.equivFin κ
  let pe := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card κ) ↦ ℝ) e
  have mp : MeasurePreserving pe volume volume :=
    ⟨pe.measurable, by
      simp only [MeasureTheory.volume_pi]
      exact MeasureTheory.Measure.pi_map_piCongrLeft e
        (fun _ : Fin (Fintype.card κ) ↦ (volume : Measure ℝ))⟩
  have hprod_eq :
      (fun u : κ → ℝ ↦ ∏ j, ProbabilityTheory.exponentialPDFReal (r j) (u j)) =
      (fun v : Fin (Fintype.card κ) → ℝ ↦
        ∏ k, ProbabilityTheory.exponentialPDFReal (r (e.symm k)) (v k)) ∘ pe := by
    ext u
    simp only [Function.comp_apply]
    refine Eq.trans ?_ (e.prod_comp fun k : Fin (Fintype.card κ) ↦
      ProbabilityTheory.exponentialPDFReal (r (e.symm k)) (pe u k))
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hpe_apply : pe u (e j) = u j := by
      dsimp only [pe, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      simp
    simp [hpe_apply]
  rw [hprod_eq]
  refine ⟨mp.integrable_comp_of_integrable hint_fin, ?_⟩
  dsimp only [Function.comp_def]
  rw [mp.integral_comp' (g := fun v : Fin (Fintype.card κ) → ℝ ↦
      ∏ k, ProbabilityTheory.exponentialPDFReal (r (e.symm k)) (v k)), hval_fin]

/-- Measurability of `mapJointMixingDensity`. -/
theorem measurable_mapJointMixingDensity {d : Type*} [Fintype d] (I : Finset d) (lam : d → ℝ)
    (wMAP_I : {i // i ∈ I} → ℝ) (precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) :
    Measurable (mapJointMixingDensity I lam wMAP_I precMAP) := by
  classical
  have hset : MeasurableSet {w : d → ℝ | ∀ j : {j // j ∉ I}, 0 < w j.1} := by
    rw [show {w : d → ℝ | ∀ j : {j // j ∉ I}, 0 < w j.1} =
        ⋂ j : {j // j ∉ I}, {w | 0 < w j.1} by ext; simp]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j.1)
  have hm1 : Measurable
      (fun w : d → ℝ ↦ mapMarginalMixingDensity I wMAP_I precMAP (fun i : {i // i ∈ I} ↦ w i.1)) :=
    (measurable_mapMarginalMixingDensity I wMAP_I precMAP).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
  have hm2 : Measurable
      (fun w : d → ℝ ↦
        expMixingDensity (fun j : {j // j ∉ I} ↦ lam j.1) (fun j : {j // j ∉ I} ↦ w j.1)) := by
    simp only [expMixingDensity_def]
    refine Finset.measurable_prod Finset.univ fun j _ ↦ measurable_const.mul ?_
    exact Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply j.1))
  rw [show mapJointMixingDensity I lam wMAP_I precMAP =
      {w : d → ℝ | ∀ j : {j // j ∉ I}, 0 < w j.1}.indicator
        (fun w ↦ mapMarginalMixingDensity I wMAP_I precMAP (fun i : {i // i ∈ I} ↦ w i.1) *
          expMixingDensity (fun j : {j // j ∉ I} ↦ lam j.1) (fun j : {j // j ∉ I} ↦ w j.1)) from
      funext fun w ↦ by simp [mapJointMixingDensity_def, Set.indicator]]
  exact (hm1.mul hm2).indicator hset

/-- Integrability and unit-integral normalization $\int \tilde\pi_r^{\mathrm{MAP}}(w \mid y)\,
\mathrm{d}w = 1$ on $\mathbb{R}^d$ whenever $\Sigma_{\mathrm{MAP}}^{-1} \succ 0$ and
$\lambda_j > 0$ for $j \notin \mathcal{I}$ (`Section 3.2.2`, Equation `(27)`). -/
theorem integrable_and_integral_mapJointMixingDensity_eq_one {d : Type*} [Fintype d]
    (I : Finset d) {lam : d → ℝ} (hlam_J : ∀ j ∉ I, 0 < lam j) (wMAP_I : {i // i ∈ I} → ℝ)
    {precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ} (hprec : precMAP.PosDef) :
    Integrable (mapJointMixingDensity I lam wMAP_I precMAP) volume ∧
      (∫ w : d → ℝ, mapJointMixingDensity I lam wMAP_I precMAP w) = 1 := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : d ↦ ℝ) (fun k ↦ k ∈ I)
  have mp0 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : d ↦ (volume : Measure ℝ)) (fun k ↦ k ∈ I)
  rw [Subsingleton.elim (Subtype.fintype (fun k ↦ k ∈ I)) (Finset.Subtype.fintype I)] at mp0
  have mp : MeasurePreserving e volume (volume.prod volume) := by
    convert mp0
  let fI : ({i // i ∈ I} → ℝ) → ℝ := mapMarginalMixingDensity I wMAP_I precMAP
  let gJ : ({j // j ∉ I} → ℝ) → ℝ :=
    fun w_J ↦ ∏ j : {j // j ∉ I}, ProbabilityTheory.exponentialPDFReal (lam j.1) (w_J j)
  have hfI_int : Integrable fI volume := integrable_mapMarginalMixingDensity I wMAP_I hprec
  have hgJ := prod_exponentialPDFReal_integrable_and_integral_eq_one
    (fun j : {j // j ∉ I} ↦ hlam_J j.1 j.2)
  have hprod_int : Integrable (fun q : ({i // i ∈ I} → ℝ) × ({j // j ∉ I} → ℝ) ↦ fI q.1 * gJ q.2)
      (volume.prod volume) :=
    hfI_int.mul_prod hgJ.1
  have hae : (fun q : ({i // i ∈ I} → ℝ) × ({j // j ∉ I} → ℝ) ↦
      mapJointMixingDensity I lam wMAP_I precMAP (e.symm q)) =ᵐ[volume.prod volume]
      fun q ↦ fI q.1 * gJ q.2 := by
    have hnull : ∀ j : {j // j ∉ I},
        ∀ᵐ q ∂(volume.prod volume : Measure (({i // i ∈ I} → ℝ) × ({j // j ∉ I} → ℝ))),
          q.2 j ≠ 0 := by
      intro j
      rw [ae_iff]
      have hset_eq : {q : ({i // i ∈ I} → ℝ) × ({j // j ∉ I} → ℝ) | ¬ q.2 j ≠ 0} =
          (Set.univ : Set ({i // i ∈ I} → ℝ)) ×ˢ {w_J : {j // j ∉ I} → ℝ | w_J j = 0} := by
        ext q; simp
      have hzero_J : (volume : Measure ({j // j ∉ I} → ℝ))
          {w_J : {j // j ∉ I} → ℝ | w_J j = 0} = 0 := by
        have hpi_eq : {w_J : {j // j ∉ I} → ℝ | w_J j = 0} =
            Set.pi Set.univ fun k ↦ if k = j then ({0} : Set ℝ) else Set.univ := by
          ext w_J; simp
        rw [hpi_eq, MeasureTheory.volume_pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      rw [hset_eq, MeasureTheory.Measure.prod_prod, hzero_J, mul_zero]
    filter_upwards [ae_all_iff.mpr hnull] with ⟨w_I, w_J⟩ hwJ_ne
    have he1 : (fun i : {i // i ∈ I} ↦ e.symm (w_I, w_J) i.1) = w_I := by
      ext ⟨i, hi⟩; simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hi]
    have he2 : ∀ j : {j // j ∉ I}, e.symm (w_I, w_J) j.1 = w_J j := by
      intro ⟨j, hj⟩; simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hj]
    rw [mapJointMixingDensity_def, he1]
    simp_rw [he2]
    dsimp only [fI, gJ]
    split_ifs with hpos
    · rw [expMixingDensity_def]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      unfold ProbabilityTheory.exponentialPDFReal ProbabilityTheory.gammaPDFReal
      simp [(hpos j).le, Real.rpow_one, Real.Gamma_one]
    · push Not at hpos
      obtain ⟨j₀, hj₀⟩ := hpos
      have hj₀_lt : w_J j₀ < 0 := lt_of_le_of_ne hj₀ (hwJ_ne j₀)
      have hprod0 : (∏ j : {j // j ∉ I},
          ProbabilityTheory.exponentialPDFReal (lam j.1) (w_J j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by
          unfold ProbabilityTheory.exponentialPDFReal ProbabilityTheory.gammaPDFReal
          simp [not_le_of_gt hj₀_lt])
      rw [hprod0, mul_zero]
  have hcomp_int : Integrable (fun q ↦ mapJointMixingDensity I lam wMAP_I precMAP (e.symm q))
      (volume.prod volume) := hprod_int.congr hae.symm
  have hmain_int : Integrable (mapJointMixingDensity I lam wMAP_I precMAP) volume := by
    have hcomp' : Integrable ((mapJointMixingDensity I lam wMAP_I precMAP ∘ e.symm) ∘ e) volume :=
      mp.integrable_comp_of_integrable hcomp_int
    simpa [Function.comp_def] using hcomp'
  refine ⟨hmain_int, ?_⟩
  have mp_symm : MeasurePreserving e.symm (volume.prod volume) volume := by
    have heq_map : Measure.map e.symm (volume.prod volume) = volume := by
      rw [← mp.map_eq, Measure.map_map e.symm.measurable e.measurable]
      simp [Function.comp_def]
    exact ⟨e.symm.measurable, heq_map⟩
  have heq_int : (∫ w : d → ℝ, mapJointMixingDensity I lam wMAP_I precMAP w) =
      ∫ q, mapJointMixingDensity I lam wMAP_I precMAP (e.symm q) ∂(volume.prod volume) := by
    rw [← mp_symm.map_eq,
      integral_map e.symm.measurable.aemeasurable
        (mp_symm.map_eq.symm ▸
          (measurable_mapJointMixingDensity I lam wMAP_I precMAP).aestronglyMeasurable)]
  rw [heq_int, integral_congr_ae hae, MeasureTheory.integral_prod_mul,
    integral_mapMarginalMixingDensity_eq_one I wMAP_I hprec, hgJ.2, mul_one]

/-- Normalization of the MAP-approximated posterior density $\tilde\pi_r^{\mathrm{MAP}}(x \mid y)$
to a probability density with respect to $\mu_0$ (`Section 3.2.2`, Equation `(28)`). -/
theorem integral_mapApproxPosteriorDensity_eq_one {d X : Type*} [Fintype d]
    [MeasurableSpace X] {μ₀ : Measure X} [SigmaFinite μ₀] (I : Finset d)
    {lam : d → ℝ} (hlam_J : ∀ j ∉ I, 0 < lam j)
    (wMAP_I : {i // i ∈ I} → ℝ) {precMAP : Matrix {i // i ∈ I} {i // i ∈ I} ℝ}
    (hprec : precMAP.PosDef) {πX_WY : (d → ℝ) → X → ℝ}
    (hk_int_one : ∀ w, ∫ x, πX_WY w x ∂μ₀ = 1)
    (hjoint_int : Integrable
      (Function.uncurry fun x w ↦ πX_WY w x * mapJointMixingDensity I lam wMAP_I precMAP w)
      (μ₀.prod volume)) :
    ∫ x, mapApproxPosteriorDensity volume I lam wMAP_I precMAP πX_WY x ∂μ₀ = 1 := by
  simp_rw [mapApproxPosteriorDensity_def]
  rw [integral_integral_swap hjoint_int]
  simp_rw [integral_mul_const, hk_int_one, one_mul]
  exact (integrable_and_integral_mapJointMixingDensity_eq_one I hlam_J wMAP_I hprec).2

end MAPNormalizationAndHessian

section MAPHessianPrecision

variable {m d : Type*} [Fintype m] [Fintype d] [DecidableEq m] [DecidableEq d]

/-- Active-block negative log-posterior Hessian precision matrix
$\Sigma_{\mathrm{MAP}}^{-1} = [-\nabla^2 \log \pi(w^{\mathrm{MAP}} \mid y)]_{[\mathcal{I},
\mathcal{I}]} \in \mathbb{R}^{r \times r}$ (`Section 3.2.2`, Equation `(28)`, line 663). -/
def mapNegLogPosteriorHessianBlock (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ)
    (I : Finset d) (wMAP : d → ℝ) : Matrix {i // i ∈ I} {i // i ∈ I} ℝ :=
  Matrix.of fun i₁ i₂ ↦
    zVec A Sigma_obs y wMAP i₁.1 * (capacitanceMat A Sigma_obs wMAP)⁻¹ i₁.1 i₂.1 *
        zVec A Sigma_obs y wMAP i₂.1 -
      (1 / 2 : ℝ) * ((capacitanceMat A Sigma_obs wMAP)⁻¹ i₁.1 i₂.1) ^ 2

/-- Entrywise evaluation of `mapNegLogPosteriorHessianBlock`. -/
@[simp] theorem mapNegLogPosteriorHessianBlock_apply (A : Matrix m d ℝ)
    (Sigma_obs : Matrix m m ℝ) (y : m → ℝ) (I : Finset d) (wMAP : d → ℝ)
    (i₁ i₂ : {i // i ∈ I}) :
    mapNegLogPosteriorHessianBlock A Sigma_obs y I wMAP i₁ i₂ =
      zVec A Sigma_obs y wMAP i₁.1 * (capacitanceMat A Sigma_obs wMAP)⁻¹ i₁.1 i₂.1 *
          zVec A Sigma_obs y wMAP i₂.1 -
        (1 / 2 : ℝ) * ((capacitanceMat A Sigma_obs wMAP)⁻¹ i₁.1 i₂.1) ^ 2 := by
  unfold mapNegLogPosteriorHessianBlock; rfl

/-- When $\hat{A} = A^\top \Sigma_{\mathrm{obs}}^{-1} A \succ 0$ and $w \in \mathbb{R}_{\ge 0}^d$
(including boundary MAP points with $w_j = 0$ for $j \notin \mathcal{I}$), the capacitance matrix
$C(w) = \hat{A}^{-1} + \Lambda_w$ is positive definite. -/
theorem capacitanceMat_posDef_of_nonneg {A : Matrix m d ℝ} {Sigma_obs : Matrix m m ℝ}
    (hAhat : (gramObs A Sigma_obs).PosDef) {w : d → ℝ} (hw : ∀ k, 0 ≤ w k) :
    (capacitanceMat A Sigma_obs w).PosDef := by
  rw [capacitanceMat_def]
  exact hAhat.inv.add_posSemidef (Matrix.PosSemidef.diagonal hw)

/-- Symmetry of `mapNegLogPosteriorHessianBlock` when $\hat{A} \succ 0$ and
$w^{\mathrm{MAP}} \in \mathbb{R}_{\ge 0}^d$. -/
theorem mapNegLogPosteriorHessianBlock_isSymm {A : Matrix m d ℝ} {Sigma_obs : Matrix m m ℝ}
    (hAhat : (gramObs A Sigma_obs).PosDef) (y : m → ℝ) (I : Finset d) {wMAP : d → ℝ}
    (hwMAP : ∀ k, 0 ≤ wMAP k) :
    (mapNegLogPosteriorHessianBlock A Sigma_obs y I wMAP)ᵀ =
      mapNegLogPosteriorHessianBlock A Sigma_obs y I wMAP := by
  have hC := capacitanceMat_posDef_of_nonneg hAhat hwMAP
  have hCinv : (capacitanceMat A Sigma_obs wMAP)⁻¹.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hC.inv.1
  ext i₁ i₂
  simp only [Matrix.transpose_apply, mapNegLogPosteriorHessianBlock_apply, hCinv.apply i₂.1 i₁.1]
  ring

/-- **Identification of `mapNegLogPosteriorHessianBlock` with
$[-\nabla^2 \log \pi(w^{\mathrm{MAP}} \mid y)]_{[\mathcal{I}, \mathcal{I}]}$**
(`Section 3.2.2`, Equation `(28)`, line 663): for $\hat{A} \succ 0$ and $w^{\mathrm{MAP}} \in
\mathbb{R}_{>0}^d$, the $(i_1, i_2)$ entry of `mapNegLogPosteriorHessianBlock` equals
$-\partial_{w_{i_2}} (\nabla \log \pi(w^{\mathrm{MAP}} \mid y))_{i_1}$. -/
theorem hasDerivAt_gradLogPosteriorMixingUnnorm_eq_neg_mapHessianBlock (A : Matrix m d ℝ)
    {Sigma_obs : Matrix m m ℝ} (hAhat : (gramObs A Sigma_obs).PosDef) (y : m → ℝ) (lam : d → ℝ)
    (I : Finset d) {wMAP : d → ℝ} (hwMAP : ∀ k, 0 < wMAP k) (i₁ i₂ : {i // i ∈ I}) :
    HasDerivAt
      (fun t ↦ gradLogPosteriorMixingUnnorm A Sigma_obs y lam (Function.update wMAP i₂.1 t) i₁.1)
      (-mapNegLogPosteriorHessianBlock A Sigma_obs y I wMAP i₁ i₂) (wMAP i₂.1) := by
  convert hasDerivAt_gradLogPosteriorMixingUnnorm_coord A hAhat y lam hwMAP i₁.1 i₂.1 using 1
  rw [mapNegLogPosteriorHessianBlock_apply]
  ring

end MAPHessianPrecision

section AppendixC2Reductions

variable {m d : Type*} [Fintype m] [Fintype d] [DecidableEq m] [DecidableEq d]

/-- Active-block whitened Gram matrix
$B_{\mathrm{sparse}} := P_{\mathcal{I}} \Lambda_w^{1/2} \hat{A} \Lambda_w^{1/2}
P_{\mathcal{I}}^\top + I_r \in \mathbb{R}^{r \times r}$ (`Appendix C.2`, line 1242, repaired
with $+ I_r$ and $P_{\mathcal{I}}$). -/
def activeWhitenedGram (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (I : Finset d)
    (w : d → ℝ) : Matrix {i // i ∈ I} {i // i ∈ I} ℝ :=
  selectRows I * sqrtDiag w * gramObs A Sigma_obs * sqrtDiag w * (selectRows I)ᵀ + 1

/-- Unfolding lemma for `activeWhitenedGram`. -/
theorem activeWhitenedGram_def (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (I : Finset d)
    (w : d → ℝ) :
    activeWhitenedGram A Sigma_obs I w =
      selectRows I * sqrtDiag w * gramObs A Sigma_obs * sqrtDiag w * (selectRows I)ᵀ + 1 := by
  unfold activeWhitenedGram; rfl

/-- For $\Sigma_{\mathrm{obs}} \succ 0$, `activeWhitenedGram A Sigma_obs I w` is positive definite
for every $w : d \to \mathbb{R}$. -/
theorem activeWhitenedGram_posDef (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) (I : Finset d) (w : d → ℝ) :
    (activeWhitenedGram A Sigma_obs I w).PosDef := by
  rw [activeWhitenedGram_def, add_comm]
  have hS_symm : (sqrtDiag w)ᴴ = sqrtDiag w := by
    rw [sqrtDiag_def, Matrix.conjTranspose_eq_transpose_of_trivial]; exact Matrix.isSymm_diagonal _
  have hmid : (sqrtDiag w * gramObs A Sigma_obs * sqrtDiag w).PosSemidef := by
    have h := (gramObs_posSemidef A hSigma).conjTranspose_mul_mul_same (sqrtDiag w)
    rwa [hS_symm] at h
  exact Matrix.PosDef.one.add_posSemidef (by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hmid.mul_mul_conjTranspose_same (selectRows I))

private lemma sqrtDiag_gramObs_zero_right (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ)
    {w : d → ℝ} {a b : d} (hb : w b = 0) :
    (sqrtDiag w * gramObs A Sigma_obs * sqrtDiag w) a b = 0 := by
  rw [sqrtDiag_def, Matrix.mul_diagonal]; simp [hb]

private lemma sqrtDiag_gramObs_zero_left (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ)
    {w : d → ℝ} {a b : d} (ha : w a = 0) :
    (sqrtDiag w * gramObs A Sigma_obs * sqrtDiag w) a b = 0 := by
  rw [sqrtDiag_def, Matrix.mul_assoc, Matrix.diagonal_mul]; simp [ha]

private lemma coordSplitPerm_conj_apply' (I : Finset d) (M : Matrix d d ℝ)
    (u₁ u₂ : {i // i ∈ I} ⊕ {j // j ∉ I}) :
    (coordSplitPerm I * M * (coordSplitPerm I)ᵀ) u₁ u₂ =
      M (coordSplitEquiv I u₁) (coordSplitEquiv I u₂) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordSplitPerm_apply, ite_mul, mul_ite,
    one_mul, zero_mul, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ (coordSplitEquiv I u₂)]; simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_ite_eq Finset.univ (coordSplitEquiv I u₁)]; simp

private lemma det_coordSplitPerm_conj' (I : Finset d) (M : Matrix d d ℝ) :
    (coordSplitPerm I * M * (coordSplitPerm I)ᵀ).det = M.det := by
  rw [show coordSplitPerm I * M * (coordSplitPerm I)ᵀ =
      M.reindex (coordSplitEquiv I).symm (coordSplitEquiv I).symm from
    Matrix.ext fun u₁ u₂ ↦ by simp [coordSplitPerm_conj_apply'], Matrix.det_reindex_self]

private lemma inv_coordSplitPerm_conj' (I : Finset d) (M : Matrix d d ℝ)
    (B : Matrix ({i // i ∈ I} ⊕ {j // j ∉ I}) ({i // i ∈ I} ⊕ {j // j ∉ I}) ℝ)
    (hB : IsUnit B) (hconj : coordSplitPerm I * M * (coordSplitPerm I)ᵀ = B) :
    M⁻¹ = (coordSplitPerm I)ᵀ * B⁻¹ * coordSplitPerm I := by
  have hB_inv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hM_eq : M = (coordSplitPerm I)ᵀ * B * coordSplitPerm I := by
    rw [← hconj]; simp only [← Matrix.mul_assoc, coordSplitPerm_transpose_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc, coordSplitPerm_transpose_mul, Matrix.mul_one]
  refine Matrix.inv_eq_right_inv ?_
  calc M * ((coordSplitPerm I)ᵀ * B⁻¹ * coordSplitPerm I)
      = (coordSplitPerm I)ᵀ * (B * (coordSplitPerm I * (coordSplitPerm I)ᵀ) * B⁻¹) *
          coordSplitPerm I := by rw [hM_eq]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [coordSplitPerm_mul_transpose, Matrix.mul_one, hB_inv, Matrix.mul_one,
          coordSplitPerm_transpose_mul]

/-- **Appendix C.2 sparse block permutation factorization** (`line 1240`): when $w$ is supported
on $\mathcal{I}$ ($w_j = 0$ for all $j \notin \mathcal{I}$), conjugating $W(w)$ by $P$ yields
$\mathrm{diag}(B_{\mathrm{sparse}}, I_{d-r})$. -/
theorem coordSplitPerm_whitenedGram_conj (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ)
    (I : Finset d) {w : d → ℝ} (hw_supp : ∀ j ∉ I, w j = 0) :
    coordSplitPerm I * whitenedGram A Sigma_obs w * (coordSplitPerm I)ᵀ =
      Matrix.fromBlocks (activeWhitenedGram A Sigma_obs I w) 0 0 1 := by
  ext (i₁ | j₁) (i₂ | j₂)
  · simp only [coordSplitPerm_conj_apply', coordSplitEquiv_apply_inl, whitenedGram_apply,
      Matrix.fromBlocks_apply₁₁, activeWhitenedGram_def, Matrix.add_apply, Matrix.one_apply,
      Subtype.ext_iff]
    congr 1; rw [← coordSplitEquiv_apply_inl I i₁, ← coordSplitEquiv_apply_inl I i₂,
      ← coordSplitPerm_conj_apply' I (sqrtDiag w * gramObs A Sigma_obs * sqrtDiag w)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, coordSplitPerm_apply, selectRows_apply,
      coordSplitEquiv_apply_inl, Matrix.mul_assoc]
  · simp [coordSplitPerm_conj_apply', whitenedGram_apply,
      sqrtDiag_gramObs_zero_right A Sigma_obs (hw_supp j₂.1 j₂.2),
      show i₁.1 ≠ j₂.1 from fun h ↦ j₂.2 (h ▸ i₁.2)]
  · simp [coordSplitPerm_conj_apply', whitenedGram_apply,
      sqrtDiag_gramObs_zero_left A Sigma_obs (hw_supp j₁.1 j₁.2),
      show j₁.1 ≠ i₂.1 from fun h ↦ j₁.2 (h ▸ i₂.2)]
  · simp [coordSplitPerm_conj_apply', whitenedGram_apply,
      sqrtDiag_gramObs_zero_left A Sigma_obs (hw_supp j₁.1 j₁.2),
      Matrix.one_apply, Subtype.ext_iff]

/-- **Appendix C.2 sparse determinant reduction** (`line 1244`): when $w_j = 0$ for all
$j \notin \mathcal{I}$, $\det(W(w)) = \det(B_{\mathrm{sparse}})$. -/
theorem det_whitenedGram_eq_det_activeBlock (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ)
    (I : Finset d) {w : d → ℝ} (hw_supp : ∀ j ∉ I, w j = 0) :
    (whitenedGram A Sigma_obs w).det = (activeWhitenedGram A Sigma_obs I w).det := by
  rw [← det_coordSplitPerm_conj' I, coordSplitPerm_whitenedGram_conj A Sigma_obs I hw_supp,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- **Appendix C.2 sparse inverse reduction** (`line 1247`): when $\Sigma_{\mathrm{obs}} \succ 0$
and $w_j = 0$ for all $j \notin \mathcal{I}$,
$W(w)^{-1} = P^\top \mathrm{diag}(B_{\mathrm{sparse}}^{-1}, I_{d-r}) P$. -/
theorem inv_whitenedGram_eq_activeBlock (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) (I : Finset d) {w : d → ℝ} (hw_supp : ∀ j ∉ I, w j = 0) :
    (whitenedGram A Sigma_obs w)⁻¹ =
      (coordSplitPerm I)ᵀ *
        Matrix.fromBlocks (activeWhitenedGram A Sigma_obs I w)⁻¹ 0 0 1 * coordSplitPerm I := by
  have hB : (activeWhitenedGram A Sigma_obs I w).PosDef := activeWhitenedGram_posDef A hSigma I w
  have hblk_unit : IsUnit (Matrix.fromBlocks (activeWhitenedGram A Sigma_obs I w)
      (0 : Matrix {i // i ∈ I} {j // j ∉ I} ℝ) 0 (1 : Matrix {j // j ∉ I} {j // j ∉ I} ℝ)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]; exact hB.det_pos.ne'))
  have hinv_blk : (Matrix.fromBlocks (activeWhitenedGram A Sigma_obs I w)
      (0 : Matrix {i // i ∈ I} {j // j ∉ I} ℝ) 0 (1 : Matrix {j // j ∉ I} {j // j ∉ I} ℝ))⁻¹ =
      Matrix.fromBlocks (activeWhitenedGram A Sigma_obs I w)⁻¹ 0 0 1 :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.fromBlocks_multiply]
      simp [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne')])
  rw [← hinv_blk]; exact inv_coordSplitPerm_conj' I _ _ hblk_unit
    (coordSplitPerm_whitenedGram_conj A Sigma_obs I hw_supp)

/-- **Erratum counterexample for Appendix C.2, line 1242**: the printed formula
$B = P \Lambda_{w_{\mathcal{I}}}^{1/2} \hat{A} \Lambda_{w_{\mathcal{I}}}^{1/2} P^\top$ omits $+ I_r$
(and uses $P$ instead of $P_{\mathcal{I}}$). On $d = \mathrm{Fin}\,2$, $\mathcal{I} = \{0\}$,
$w = [1, 0]^\top$, $A = I_2$, $\Sigma_{\mathrm{obs}} = I_2$, $\det(W(w)) = \det(B_{\mathrm{sparse}})
= 2$, whereas $\det(P_{\mathcal{I}} \Lambda_w^{1/2} \hat{A} \Lambda_w^{1/2} P_{\mathcal{I}}^\top)
= 1 \ne 2$. -/
theorem exists_sparse_block_erratum_counterexample :
    ∃ (I : Finset (Fin 2)) (A Sigma_obs : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ),
      Sigma_obs.PosDef ∧ (∀ j ∉ I, w j = 0) ∧
      (whitenedGram A Sigma_obs w).det = 2 ∧ (activeWhitenedGram A Sigma_obs I w).det = 2 ∧
      (selectRows I * sqrtDiag w * gramObs A Sigma_obs * sqrtDiag w * (selectRows I)ᵀ).det ≠
        (whitenedGram A Sigma_obs w).det := by
  let I : Finset (Fin 2) := {0}; let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Sigma_obs : Matrix (Fin 2) (Fin 2) ℝ := 1; let w : Fin 2 → ℝ := ![1, 0]
  have hw_supp : ∀ j ∉ I, w j = 0 := fun j hj ↦ by
    fin_cases j
    · exact absurd (Finset.mem_singleton_self 0) hj
    · rfl
  have hdet_w : (whitenedGram A Sigma_obs w).det = 2 := by
    have heq : whitenedGram A Sigma_obs w = Matrix.diagonal ![2, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [gramObs_def, sqrtDiag_def, A, Sigma_obs, w]
      norm_num
    rw [heq, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hdet_unshifted :
      (selectRows I * sqrtDiag w * gramObs A Sigma_obs * sqrtDiag w * (selectRows I)ᵀ).det = 1 := by
    let _ : Unique {i // i ∈ I} := ⟨⟨0, Finset.mem_singleton_self 0⟩,
      fun ⟨i, hi⟩ ↦ by have hi0 : i = 0 := Finset.mem_singleton.mp hi; subst hi0; rfl⟩
    simp [Matrix.det_unique, selectRows_apply, sqrtDiag_def, gramObs_def, A, Sigma_obs, w, I,
      Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨I, A, Sigma_obs, w, Matrix.PosDef.one, hw_supp, hdet_w,
    by rw [← det_whitenedGram_eq_det_activeBlock A Sigma_obs I hw_supp, hdet_w],
    by rw [hdet_unshifted, hdet_w]; norm_num⟩

/-- **Appendix C.2 active-support capacitance decomposition** (`line 1259`): when $w_j = 0$ for
all $j \notin \mathcal{I}$, $\hat{A}^{-1} + \Lambda_w = \hat{A}^{-1} + P_{\mathcal{I}}^\top
\Lambda_{w_{\mathcal{I}}} P_{\mathcal{I}}$. -/
theorem capacitanceMat_eq_add_selectRows (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ)
    (I : Finset d) {w : d → ℝ} (hw_supp : ∀ j ∉ I, w j = 0) :
    capacitanceMat A Sigma_obs w =
      (gramObs A Sigma_obs)⁻¹ +
        (selectRows I)ᵀ * Matrix.diagonal (fun i : {i // i ∈ I} ↦ w i.1) * selectRows I := by
  rw [capacitanceMat_def]; congr 1; ext k₁ k₂
  rw [Matrix.mul_apply]
  by_cases hk₁ : k₁ ∈ I
  · have hsum : (∑ x : {i // i ∈ I},
        ((selectRows I)ᵀ * Matrix.diagonal (fun i : {i // i ∈ I} ↦ w i.1)) k₁ x *
          selectRows I x k₂) =
        if k₁ = k₂ then w k₁ else 0 := by
      rw [Finset.sum_eq_single ⟨k₁, hk₁⟩]
      · rw [Matrix.mul_diagonal, Matrix.transpose_apply, selectRows_apply, selectRows_apply]
        by_cases h12 : k₁ = k₂ <;> simp [h12]
      · intro x _ hx
        rw [Matrix.mul_diagonal, Matrix.transpose_apply, selectRows_apply]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.ext h) hx), zero_mul, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum]; simp only [Matrix.diagonal_apply]
  · have hsum : (∑ x : {i // i ∈ I},
        ((selectRows I)ᵀ * Matrix.diagonal (fun i : {i // i ∈ I} ↦ w i.1)) k₁ x *
          selectRows I x k₂) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, selectRows_apply]
      have hxne : x.1 ≠ k₁ := fun h ↦ hk₁ (h ▸ x.2)
      simp [hxne]
    rw [hsum]; simp only [Matrix.diagonal_apply]
    by_cases h12 : k₁ = k₂
    · subst h12; simp [hw_supp k₁ hk₁]
    · simp [h12]

/-- **Appendix C.2 Woodbury capacitance inverse identity** (`Equation (35)`, line 1263): when
$\hat{A} = A^\top \Sigma_{\mathrm{obs}}^{-1} A \succ 0$ and $w_{\mathcal{I}} \in \mathbb{R}_{>0}^r$,
$(\hat{A}^{-1} + P_{\mathcal{I}}^\top \Lambda_{w_{\mathcal{I}}} P_{\mathcal{I}})^{-1} =
\hat{A} - \hat{A} P_{\mathcal{I}}^\top (\Lambda_{w_{\mathcal{I}}}^{-1} + P_{\mathcal{I}} \hat{A}
P_{\mathcal{I}}^\top)^{-1} P_{\mathcal{I}} \hat{A}$. -/
theorem woodbury_capacitance_inv (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hAhat : (gramObs A Sigma_obs).PosDef) (I : Finset d)
    {w_I : {i // i ∈ I} → ℝ} (hw_I : ∀ i, 0 < w_I i) :
    ((gramObs A Sigma_obs)⁻¹ + (selectRows I)ᵀ * Matrix.diagonal w_I * selectRows I)⁻¹ =
      gramObs A Sigma_obs -
        gramObs A Sigma_obs * (selectRows I)ᵀ *
          (Matrix.diagonal (fun i ↦ (w_I i)⁻¹) +
            selectRows I * gramObs A Sigma_obs * (selectRows I)ᵀ)⁻¹ *
          selectRows I * gramObs A Sigma_obs := by
  have hwood := hAhat.inv.woodbury_inv_eq_sub (Matrix.PosDef.diagonal hw_I) (selectRows I)
  have hinv_inv : ((gramObs A Sigma_obs)⁻¹)⁻¹ = gramObs A Sigma_obs :=
    Matrix.nonsing_inv_nonsing_inv (gramObs A Sigma_obs) (isUnit_iff_ne_zero.mpr hAhat.det_pos.ne')
  have hdiag_inv : (Matrix.diagonal w_I)⁻¹ = Matrix.diagonal (fun i ↦ (w_I i)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij; exact mul_inv_cancel₀ (hw_I i).ne'
      · rfl)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hinv_inv, hdiag_inv] at hwood

end AppendixC2Reductions

/-! ### Section 3.3, Section 4 Formulas, Errata Counterexamples & Non-Vacuity Witness -/

section BayesianLassoAndSection4

variable {m d : Type*} [Fintype m] [Fintype d] [DecidableEq m] [DecidableEq d]

/-- **Section 3.3 Bayesian LASSO posterior precision equivalence** (`Equation (29)`): under
$\Sigma_{\mathrm{obs}} = \sigma^2 I_m$ ($\sigma > 0$) and prior covariance $\sigma^2 \Lambda_w$,
the conditional posterior precision is $\sigma^{-2}(A^\top A + \Lambda_w^{-1})$ (repairing
$\sigma^{-1}$ in line 707), and for constant $\delta_i = \delta_0$ the rate is $\delta_0^2 / 2$. -/
theorem bayesianLasso_posterior_equivalence (A : Matrix m d ℝ) {σ : ℝ} (hσ : 0 < σ)
    {w : d → ℝ} (hw : ∀ i, 0 < w i) (δ₀ : ℝ) :
    gramObs A (σ ^ 2 • (1 : Matrix m m ℝ)) + (σ ^ 2 • Matrix.diagonal w)⁻¹ =
        (σ ^ 2)⁻¹ • (Aᵀ * A + Matrix.diagonal (fun i ↦ (w i)⁻¹)) ∧
      (∀ i : d, expMixingRate (fun _ : d ↦ δ₀) i = δ₀ ^ 2 / 2) := by
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hinv_id : (σ ^ 2 • (1 : Matrix m m ℝ))⁻¹ = (σ ^ 2)⁻¹ • 1 :=
    Matrix.inv_eq_right_inv
      (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hσ2, one_smul, Matrix.mul_one])
  have hinv_diag : (σ ^ 2 • Matrix.diagonal w)⁻¹ = (σ ^ 2)⁻¹ • Matrix.diagonal (fun i ↦ (w i)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hσ2, one_smul]
      ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij; exact mul_inv_cancel₀ (hw i).ne'
      · rfl)
  refine ⟨?_, fun _ ↦ expMixingRate_def _ _⟩
  rw [gramObs_def, hinv_id, hinv_diag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← smul_add]

/-- **Erratum counterexample for Section 3.3, lines 703 & 707**:
1. Line 707 prints $\sigma^{-1}[A^\top A + \Lambda_w^{-1}]$ instead of
   $\sigma^{-2}[A^\top A + \Lambda_w^{-1}]$ ($\frac{3}{4} \ne \frac{3}{8}$ at
   $\sigma = 2, A = I_1, w = [2]$).
2. Line 703 prints $\frac{\delta^2}{2}\exp(-\frac{\delta^2 w_i^2}{2})$ instead of
   $\frac{\delta^2}{2}\exp(-\frac{\delta^2 w_i}{2})$ ($\frac{1}{2} e^{-2} \ne \frac{1}{2} e^{-1}$ at
   $\delta = 1, w_1 = 2$). -/
theorem exists_bayesianLasso_precision_and_rate_counterexample :
    ∃ (σ δ₀ : ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ) (w : Fin 1 → ℝ),
      0 < σ ∧ 0 < δ₀ ∧ (∀ i, 0 < w i) ∧
      gramObs A (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) + (σ ^ 2 • Matrix.diagonal w)⁻¹ ≠
        σ⁻¹ • (Aᵀ * A + Matrix.diagonal (fun i ↦ (w i)⁻¹)) ∧
      (δ₀ ^ 2 / 2) * Real.exp (-(δ₀ ^ 2 * (w 0) ^ 2 / 2)) ≠
        (δ₀ ^ 2 / 2) * Real.exp (-(δ₀ ^ 2 * w 0 / 2)) := by
  refine ⟨2, 1, 1, fun _ ↦ 2, by norm_num, by norm_num, fun _ ↦ by norm_num, ?_, by norm_num⟩
  intro heq; have h00 := congrFun (congrFun heq 0) 0; simp [gramObs_def] at h00; norm_num at h00

/-- Besov-$\mathcal{B}_{11}^1$ wavelet scale rate parameter $\delta_i = 2^{\ell(i)/2}$
(`Section 4.1`, Equation `(30)` / `\label{eq:delta}`). -/
def besovWaveletRate {ι : Type*} (level : ι → ℝ) (i : ι) : ℝ := (2 : ℝ) ^ (level i / 2)

/-- Unfolding lemma for `besovWaveletRate`. -/
theorem besovWaveletRate_def {ι : Type*} (level : ι → ℝ) (i : ι) :
    besovWaveletRate level i = (2 : ℝ) ^ (level i / 2) := by unfold besovWaveletRate; rfl

/-- Positivity of `besovWaveletRate`. -/
theorem besovWaveletRate_pos {ι : Type*} (level : ι → ℝ) (i : ι) :
    0 < besovWaveletRate level i := Real.rpow_pos_of_pos zero_lt_two _

/-- Induced exponential mixing rate $\lambda_i = \delta_i^2 / 2 = 2^{\ell(i) - 1}$ for
Besov-$\mathcal{B}_{11}^1$ wavelet rate parameters. -/
theorem expMixingRate_besovWaveletRate {ι : Type*} (level : ι → ℝ) (i : ι) :
    expMixingRate (besovWaveletRate level) i = (2 : ℝ) ^ (level i - 1) := by
  rw [expMixingRate_def, besovWaveletRate_def, ← Real.rpow_natCast ((2 : ℝ) ^ (level i / 2)) 2,
    ← Real.rpow_mul zero_le_two, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
    Real.rpow_sub zero_lt_two, Real.rpow_one]

/-- Corner-rounded Laplace potential $\phi_{\delta, \gamma}(x) = \delta \sqrt{x^2 + \gamma}$
(`Section 4.2.2`, line 951). -/
def smoothedLaplacePotential (δ γ x : ℝ) : ℝ := δ * Real.sqrt (x ^ 2 + γ)

/-- Unfolding lemma for `smoothedLaplacePotential`. -/
theorem smoothedLaplacePotential_def (δ γ x : ℝ) :
    smoothedLaplacePotential δ γ x = δ * Real.sqrt (x ^ 2 + γ) := by
  unfold smoothedLaplacePotential; rfl

/-- Exact second derivative $\phi_{\delta, \gamma}''(x) =
\frac{\delta \gamma}{(x^2 + \gamma)^{3/2}}$ (`Section 4.2.2`, line 957). -/
def smoothedLaplaceHessianDiag (δ γ x : ℝ) : ℝ := δ * γ / ((x ^ 2 + γ) ^ ((3 : ℝ) / 2))

/-- Unfolding lemma for `smoothedLaplaceHessianDiag`. -/
theorem smoothedLaplaceHessianDiag_def (δ γ x : ℝ) :
    smoothedLaplaceHessianDiag δ γ x = δ * γ / ((x ^ 2 + γ) ^ ((3 : ℝ) / 2)) := by
  unfold smoothedLaplaceHessianDiag; rfl

private lemma hasDerivAt_real_sqrt {u : ℝ} (hu : 0 < u) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := by
  have h := Real.hasDerivAt_rpow_const (x := u) (p := (1 : ℝ) / 2) (Or.inl hu.ne')
  rw [show (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) = Real.sqrt from
    funext fun x ↦ (Real.sqrt_eq_rpow x).symm] at h
  convert h using 1
  rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hu.le,
    ← Real.sqrt_eq_rpow]; ring

/-- First derivative of `smoothedLaplacePotential`: $\frac{\mathrm{d}}{\mathrm{d}x}
\delta\sqrt{x^2 + \gamma} = \frac{\delta x}{\sqrt{x^2 + \gamma}}$. -/
theorem hasDerivAt_smoothedLaplacePotential (δ : ℝ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    HasDerivAt (smoothedLaplacePotential δ γ) (δ * x / Real.sqrt (x ^ 2 + γ)) x := by
  have hu_pos : 0 < x ^ 2 + γ := by positivity
  have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 + γ) (2 * x ^ 1) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const γ
  have h2 := ((hasDerivAt_real_sqrt hu_pos).comp x hquad).const_mul δ
  dsimp only [Function.comp_def] at h2
  rw [show smoothedLaplacePotential δ γ = fun t ↦ δ * Real.sqrt (t ^ 2 + γ) from
    funext fun _ ↦ smoothedLaplacePotential_def _ _ _]
  convert h2 using 1; field_simp [(Real.sqrt_pos.mpr hu_pos).ne']

/-- **Exact second derivative of the corner-rounded Laplace potential** (`Section 4.2.2`, line 957):
for $\gamma > 0$, $\frac{\mathrm{d}^2}{\mathrm{d}x^2} \delta\sqrt{x^2 + \gamma} =
\frac{\delta \gamma}{(x^2 + \gamma)^{3/2}}$. -/
theorem smoothedLaplaceHessian_hasDerivAt (δ : ℝ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    HasDerivAt (fun t ↦ δ * t / Real.sqrt (t ^ 2 + γ)) (smoothedLaplaceHessianDiag δ γ x) x := by
  have hu_pos : 0 < x ^ 2 + γ := by positivity
  have hrt_ne : Real.sqrt (x ^ 2 + γ) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 + γ) (2 * x ^ 1) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const γ
  have hden : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + γ)) (x / Real.sqrt (x ^ 2 + γ)) x := by
    have hcomp := (hasDerivAt_real_sqrt hu_pos).comp x hquad
    dsimp only [Function.comp_def] at hcomp; convert hcomp using 1; field_simp [hrt_ne]
  convert (by simpa using (hasDerivAt_id x).const_mul δ : HasDerivAt (fun t : ℝ ↦ δ * t) δ x).div
    hden hrt_ne using 1
  rw [smoothedLaplaceHessianDiag_def,
    show (x ^ 2 + γ) ^ ((3 : ℝ) / 2) = (x ^ 2 + γ) * Real.sqrt (x ^ 2 + γ) by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hu_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]]
  have hsq : Real.sqrt (x ^ 2 + γ) ^ 2 = x ^ 2 + γ := Real.sq_sqrt hu_pos.le
  field_simp [hu_pos.ne', hrt_ne]; rw [hsq]; ring

/-- **Erratum counterexample for Section 4.2.2, line 957**:
at $x = 0$, $\delta = 1$, $\gamma = 4$, $\frac{\delta \gamma}{(x^2 + \gamma)^{3/2}} = \frac{1}{2}$
whereas the printed $\delta \gamma / \sqrt{x^2 + \gamma} = 2$. -/
theorem exists_smoothedLaplace_hessian_counterexample :
    ∃ (δ γ x : ℝ), 0 < δ ∧ 0 < γ ∧
      smoothedLaplaceHessianDiag δ γ x = 1 / 2 ∧
      δ * γ / Real.sqrt (x ^ 2 + γ) = 2 ∧
      smoothedLaplaceHessianDiag δ γ x ≠ δ * γ / Real.sqrt (x ^ 2 + γ) := by
  have hval : smoothedLaplaceHessianDiag 1 4 0 = 1 / 2 := by
    rw [smoothedLaplaceHessianDiag_def, show ((0 : ℝ) ^ 2 + 4) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul zero_le_two]; norm_num
  have hsrc : (1 : ℝ) * 4 / Real.sqrt ((0 : ℝ) ^ 2 + 4) = 2 := by
    rw [show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨1, 4, 0, by norm_num, by norm_num, hval, hsrc, by rw [hval, hsrc]; norm_num⟩

end BayesianLassoAndSection4

section MAPWitness

private lemma gramObs_transpose_of_symm' {m d : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hS : Sigma_obsᵀ = Sigma_obs) : (gramObs A Sigma_obs)ᵀ = gramObs A Sigma_obs := by
  rw [gramObs_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hS, Matrix.mul_assoc]

/-- **Joint non-vacuous domain witness**: constructs a concrete $2 \times 2$ non-diagonal linear
Bayesian inverse problem verifying positive definiteness of $\Sigma_{\mathrm{obs}}$, $\hat{A}$, and
$W(w)$, non-vanishing gradient, Woodbury capacitance inversion, Schur determinant identity, and
positive definiteness of the MAP active-block Hessian precision `mapNegLogPosteriorHessianBlock`
along with unit-integral normalization of `mapJointMixingDensity`. -/
theorem exists_nondegenerate_laplace_inverse_problem_witness :
    ∃ (A Sigma_obs : Matrix (Fin 2) (Fin 2) ℝ) (y δ w wMAP : Fin 2 → ℝ),
      Sigma_obs.PosDef ∧ (gramObs A Sigma_obs).PosDef ∧ 0 < (whitenedGram A Sigma_obs w).det ∧
      gradLogPosteriorMixingUnnorm A Sigma_obs y (expMixingRate δ) w 0 ≠ 0 ∧
      ((gramObs A Sigma_obs)⁻¹ + (selectRows ({0} : Finset (Fin 2)))ᵀ *
          Matrix.diagonal (fun _ : {i // i ∈ ({0} : Finset (Fin 2))} ↦ (1 : ℝ)) *
          selectRows ({0} : Finset (Fin 2)))⁻¹ =
        gramObs A Sigma_obs - gramObs A Sigma_obs * (selectRows ({0} : Finset (Fin 2)))ᵀ *
          (Matrix.diagonal (fun _ : {i // i ∈ ({0} : Finset (Fin 2))} ↦ (1 : ℝ)⁻¹) +
            selectRows ({0} : Finset (Fin 2)) * gramObs A Sigma_obs *
              (selectRows ({0} : Finset (Fin 2)))ᵀ)⁻¹ *
          selectRows ({0} : Finset (Fin 2)) * gramObs A Sigma_obs ∧
      (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (Real.exp
          (ccsPriorPlugInV (expMixingRate δ) ({0} : Finset (Fin 2)) (fun _ ↦ 0) k))⁻¹)).det =
        (ccsPlugInBlockD A Sigma_obs (expMixingRate δ) ({0} : Finset (Fin 2))).det *
          (ccsSchurComplement A Sigma_obs (expMixingRate δ) ({0} : Finset (Fin 2))
            (fun _ ↦ 0)).det ∧
      (mapNegLogPosteriorHessianBlock A Sigma_obs ![10, 0] (mapActiveSet wMAP) wMAP).PosDef ∧
      (∫ u : Fin 2 → ℝ, mapJointMixingDensity (mapActiveSet wMAP) (expMixingRate δ)
        (fun i : {i // i ∈ mapActiveSet wMAP} ↦ wMAP i.1)
        (mapNegLogPosteriorHessianBlock A Sigma_obs ![10, 0] (mapActiveSet wMAP) wMAP) u) = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 3]
  let Sigma_obs : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1 / 2; 1 / 2, 2]
  let y : Fin 2 → ℝ := 0; let δ : Fin 2 → ℝ := ![2, 3]
  let w : Fin 2 → ℝ := ![1, 2]; let wMAP : Fin 2 → ℝ := ![1, 0]
  have hS_symm : Sigma_obsᵀ = Sigma_obs := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Sigma_obs]
  have hSigma : Sigma_obs.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]; exact hS_symm) fun x hx ↦ ?_
    rw [star_trivial]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Sigma_obs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply]
    rcases (by by_contra! hall; exact hx (funext fun i ↦ by fin_cases i <;> simp [hall.1, hall.2]) :
        x 0 ≠ 0 ∨ x 1 ≠ 0) with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]
  have hAhat : (gramObs A Sigma_obs).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
          exact gramObs_transpose_of_symm' A hS_symm) fun x hx ↦ ?_
    have hAx_ne : A *ᵥ x ≠ 0 := fun h0 ↦ by
      have r0 := congrFun h0 0; have r1 := congrFun h0 1
      simp [A, mulVec, dotProduct, Fin.sum_univ_two] at r0 r1
      exact hx (funext fun i ↦ by fin_cases i <;> simp <;> linarith)
    have hquad := hSigma.inv.dotProduct_mulVec_pos hAx_ne; rw [star_trivial] at hquad ⊢
    rwa [gramObs_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have hw_nonneg : ∀ i : Fin 2, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hwMAP_nonneg : ∀ i : Fin 2, 0 ≤ wMAP i := fun i ↦ by fin_cases i <;> norm_num [wMAP]
  have hI_eq : mapActiveSet wMAP = ({0} : Finset (Fin 2)) := by
    ext i; fin_cases i <;> simp [wMAP]
  have hlam_J : ∀ j ∉ mapActiveSet wMAP, 0 < expMixingRate δ j := fun j hj ↦ by
    rw [hI_eq] at hj
    fin_cases j
    · exact absurd (Finset.mem_singleton_self 0) hj
    · rw [expMixingRate_def]; norm_num [δ]
  have hhess_posDef :
      (mapNegLogPosteriorHessianBlock A Sigma_obs ![10, 0] (mapActiveSet wMAP) wMAP).PosDef := by
    have hsymm := mapNegLogPosteriorHessianBlock_isSymm hAhat ![10, 0] (mapActiveSet wMAP)
      hwMAP_nonneg
    have hSigma_inv : Sigma_obs⁻¹ = !![8 / 15, -(2 / 15); -(2 / 15), 8 / 15] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Sigma_obs, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply] <;>
        norm_num
    have hAhat_eq : gramObs A Sigma_obs = !![32 / 15, 26 / 15; 26 / 15, 68 / 15] := by
      rw [gramObs_def, hSigma_inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.of_apply] <;>
        norm_num
    have hAhat_inv : (gramObs A Sigma_obs)⁻¹ =
        !![17 / 25, -(13 / 50); -(13 / 50), 8 / 25] := by
      rw [hAhat_eq]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.of_apply] <;> norm_num
    have hC_eq : capacitanceMat A Sigma_obs wMAP =
        !![42 / 25, -(13 / 50); -(13 / 50), 8 / 25] := by
      rw [capacitanceMat_def, hAhat_inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [wMAP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]; norm_num
    have hC_inv : (capacitanceMat A Sigma_obs wMAP)⁻¹ =
        !![32 / 47, 26 / 47; 26 / 47, 168 / 47] := by
      rw [hC_eq]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.of_apply] <;> norm_num
    have hdiag_gt : 1 < mapNegLogPosteriorHessianBlock A Sigma_obs ![10, 0]
        (mapActiveSet wMAP) wMAP ⟨0, by simp [hI_eq]⟩ ⟨0, by simp [hI_eq]⟩ := by
      rw [mapNegLogPosteriorHessianBlock_apply, zVec_def, projObs_def, hSigma_inv, hAhat_inv,
        hC_inv]
      simp [A, mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
      norm_num
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]; exact hsymm) fun x hx ↦ ?_
    rw [star_trivial]
    have hx0 : x ⟨0, by simp [hI_eq]⟩ ≠ 0 := fun h0 ↦ hx (funext fun ⟨i, hi⟩ ↦ by
      rw [hI_eq, Finset.mem_singleton] at hi; subst hi; exact h0)
    have hsum : ∀ f : {i // i ∈ mapActiveSet wMAP} → ℝ,
        (∑ i, f i) = f ⟨0, by simp [hI_eq]⟩ := fun f ↦
      Finset.sum_eq_single (⟨0, by simp [hI_eq]⟩ : {i // i ∈ mapActiveSet wMAP})
        (fun ⟨i, hi⟩ _ hne ↦ absurd (Subtype.ext (by
          rw [hI_eq, Finset.mem_singleton] at hi; exact hi)) hne)
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
    simp only [dotProduct, mulVec, hsum]
    nlinarith [sq_pos_of_ne_zero hx0]
  refine ⟨A, Sigma_obs, y, δ, w, wMAP, hSigma, hAhat, det_whitenedGram_pos A hSigma w, ?_,
    woodbury_capacitance_inv A hAhat ({0} : Finset (Fin 2)) (fun _ ↦ zero_lt_one),
    schur_det_logCoord A hSigma ({0} : Finset (Fin 2)) (hI_eq ▸ hlam_J) (fun _ ↦ 0),
    hhess_posDef,
    (integrable_and_integral_mapJointMixingDensity_eq_one (mapActiveSet wMAP) hlam_J
      (fun i : {i // i ∈ mapActiveSet wMAP} ↦ wMAP i.1) hhess_posDef).2⟩
  have hC_pos : (capacitanceMat A Sigma_obs w).PosDef :=
    capacitanceMat_posDef_of_nonneg hAhat hw_nonneg
  have hCinv_00 : 0 < (capacitanceMat A Sigma_obs w)⁻¹ 0 0 := by
    have hq := hC_pos.inv.dotProduct_mulVec_pos
      (show (![1, 0] : Fin 2 → ℝ) ≠ 0 from fun h ↦ by have h0 := congrFun h 0; simp at h0)
    simpa [star_trivial, dotProduct, mulVec, Fin.sum_univ_two] using hq
  rw [gradLogPosteriorMixingUnnorm_def, zVec_def, projObs_def]
  simp only [y, δ, expMixingRate_def, Matrix.mulVec_zero, Pi.zero_apply,
    zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, Matrix.cons_val_zero]; linarith

end MAPWitness

end Papers.arxiv_2408_16594
