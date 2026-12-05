module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour Jamoussi, Giuseppe Serra, Photios A.
   Stavrou, Marios Kountouris, "Information-Geometric Barycenters for Bayesian Federated
   Learning", arXiv:2412.11646 (v1), https://arxiv.org/abs/2412.11646. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11646.Defs
public import Mathlib.MeasureTheory.Measure.LevyConvergence

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hybrid Bayesian Deep Learning Zero-Variance Limit and BFL Baseline Comparisons

This module formalizes two analytical components of Jamoussi, Serra, Stavrou, and Kountouris
(`arXiv:2412.11646v1`) under standard Lean axioms:

1. **Hybrid Bayesian Deep Learning (HBDL) Zero-Variance Deterministic Layer Limit**:
   When client posteriors on a deterministic layer are modeled by isotropic Gaussians
   $\mathcal{N}(\mu_k, \varepsilon I_d)$ with $\varepsilon > 0$, both the reverse-KL barycenter
   (`rklBarycenter`) and the squared 2-Wasserstein barycenter (`w2Barycenter`) simplify in closed
   form to $\mathcal{N}\!\left(\sum_k w_k \mu_k, \varepsilon I_d\right)$. As $\varepsilon \to 0^+$,
   both coordinatewise marginals and full $d$-dimensional multivariate Gaussian measures converge
   weakly (in `MeasureTheory.ProbabilityMeasure`) to the deterministic `FedAvg` Dirac mass
   $\delta_{\sum_k w_k \mu_k}$.

2. **Section 4 Statistical BFL Baseline Comparisons**:
   * **Mean agreement**: `w2Barycenter`, `eaaAggregate`, `gaaAggregate`, and `aalvAggregate` share
     the exact arithmetic mean $\sum_k w_k \mu_{k,j}$, and `rklBarycenter` coincides with the
     arithmetic mean whenever all clients have equal coordinate variance.
   * **Exact variance ordering**: For every coordinate $j$,
     $$\sigma_{\mathrm{RKLB}, j}^2 \le \sigma_{\mathrm{AALV}, j}^2 \le
       \sigma_{\mathrm{WB}, j}^2 \le \sigma_{\mathrm{EAA}, j}^2,$$
     corresponding to the harmonic, geometric, $(1/2)$-power, and arithmetic weighted means of
     client variances, together with $\sigma_{\mathrm{GAA}, j}^2 \le \sigma_{\mathrm{EAA}, j}^2$.

## Source correspondence

* Section 3, HBDL deterministic-layer discussion (`main.tex:313`):
  `rklBarycenter_isotropic`, `w2Barycenter_isotropic`, `tendsto_gaussianReal_zero_var`,
  `tendsto_rklBarycenter_marginal_zero_var`, `tendsto_w2Barycenter_marginal_zero_var`,
  `tendsto_rklBarycenter_multivariate_zero_var`, `tendsto_w2Barycenter_multivariate_zero_var`.
* Section 4, statistical BFL baseline formulas (`main.tex:356-375`):
  `w2Barycenter_mean_eq_eaa`, `eaaAggregate_mean_eq_gaa`, `gaaAggregate_mean_eq_aalv`,
  `rklBarycenter_mean_eq_arithmetic_of_const_var`, `rklBarycenter_var_le_aalvAggregate_var`,
  `aalvAggregate_var_le_w2Barycenter_var`, `w2Barycenter_var_le_eaaAggregate_var`,
  `gaaAggregate_var_le_eaaAggregate_var`, `variance_hierarchy_chain`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2412_11646

public section

/-! ### Simplex Weight Helpers -/

/-- Any simplex weight family has a nonempty client index type. -/
theorem SimplexWeights.nonempty {κ : Type*} [Fintype κ] (w : SimplexWeights κ) : Nonempty κ := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum := w.sum_eq_one
  simp at hsum

/-- Every simplex weight satisfies $w_k \le 1$. -/
theorem SimplexWeights.le_one {κ : Type*} [Fintype κ] (w : SimplexWeights κ) (k : κ) :
    w.weights k ≤ 1 := by
  calc w.weights k
    _ ≤ ∑ i, w.weights i :=
      Finset.single_le_sum (fun i _ ↦ w.nonneg i) (Finset.mem_univ k)
    _ = 1 := w.sum_eq_one

/-! ### HBDL Zero-Variance Deterministic Layer Limit -/

/-- On a deterministic layer modeled by isotropic Gaussian posteriors
$\mathcal{N}(\mu_k, \varepsilon I_d)$ with $\varepsilon > 0$, the reverse-KL barycenter has
exact mean $\sum_k w_k \mu_k$ and isotropic variance $\varepsilon$. -/
theorem rklBarycenter_isotropic {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (μ : κ → ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    rklBarycenter w (fun k ↦ MeanFieldGaussianParams.isotropic (μ k) hε) =
      MeanFieldGaussianParams.isotropic (fun j ↦ ∑ k, w.weights k * μ k j) hε := by
  ext j
  · have hvar : (rklBarycenter w (fun k ↦ MeanFieldGaussianParams.isotropic (μ k) hε)).var j =
        ε := by
      simp only [rklBarycenter_var, MeanFieldGaussianParams.isotropic_var]
      rw [← Finset.sum_mul, w.sum_eq_one, one_mul, inv_inv]
    rw [rklBarycenter_mean, hvar, MeanFieldGaussianParams.isotropic_mean]
    simp only [MeanFieldGaussianParams.isotropic_var, MeanFieldGaussianParams.isotropic_mean]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hε_ne : ε ≠ 0 := hε.ne'
    calc ε * (w.weights k * ε⁻¹ * μ k j)
      _ = (ε * ε⁻¹) * (w.weights k * μ k j) := by ring
      _ = w.weights k * μ k j := by rw [mul_inv_cancel₀ hε_ne, one_mul]
  · simp only [rklBarycenter_var, MeanFieldGaussianParams.isotropic_var]
    rw [← Finset.sum_mul, w.sum_eq_one, one_mul, inv_inv]

/-- On a deterministic layer modeled by isotropic Gaussian posteriors
$\mathcal{N}(\mu_k, \varepsilon I_d)$ with $\varepsilon > 0$, the squared 2-Wasserstein
barycenter has exact mean $\sum_k w_k \mu_k$ and isotropic variance $\varepsilon$. -/
theorem w2Barycenter_isotropic {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (μ : κ → ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    w2Barycenter w (fun k ↦ MeanFieldGaussianParams.isotropic (μ k) hε) =
      MeanFieldGaussianParams.isotropic (fun j ↦ ∑ k, w.weights k * μ k j) hε := by
  ext j
  · rfl
  · simp only [w2Barycenter_var, MeanFieldGaussianParams.isotropic_var]
    rw [← Finset.sum_mul, w.sum_eq_one, one_mul, Real.sq_sqrt hε.le]

/-- Pointwise convergence of characteristic functions of 1D Gaussians $\mathcal{N}(m, v)$ to
the characteristic function of $\delta_m$ as $v \to 0$ in `ℝ≥0`. -/
private theorem tendsto_charFun_gaussianReal_zero_var (m : ℝ) (t : ℝ) :
    Tendsto (fun v : ℝ≥0 ↦ charFun (ProbabilityTheory.gaussianReal m v) t)
      (nhds 0) (nhds (charFun (Measure.dirac m) t)) := by
  simp_rw [ProbabilityTheory.charFun_gaussianReal, MeasureTheory.charFun_dirac]
  have harg : Tendsto
      (fun v : ℝ≥0 ↦ (t : ℂ) * (m : ℂ) * Complex.I - (v : ℂ) * (t : ℂ) ^ 2 / 2)
      (nhds 0) (nhds ((t : ℂ) * (m : ℂ) * Complex.I)) := by
    have hv : Tendsto (fun v : ℝ≥0 ↦ ((v : ℝ) : ℂ)) (nhds 0) (nhds 0) :=
      (Complex.continuous_ofReal.comp NNReal.continuous_coe).tendsto 0
    have hmul : Tendsto (fun v : ℝ≥0 ↦ ((v : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)
        (nhds 0) (nhds 0) := by
      simpa using (hv.mul_const ((t : ℂ) ^ 2)).div_const (2 : ℂ)
    simpa using tendsto_const_nhds.sub hmul
  have hexp : Tendsto
      (fun v : ℝ≥0 ↦ Complex.exp ((t : ℂ) * (m : ℂ) * Complex.I - (v : ℂ) * (t : ℂ) ^ 2 / 2))
      (nhds 0) (nhds (Complex.exp ((t : ℂ) * (m : ℂ) * Complex.I))) :=
    (Complex.continuous_exp.tendsto _).comp harg
  simpa [real_inner_smul_left, mul_comm] using hexp

/-- Weak convergence of 1D Gaussian distributions $\mathcal{N}(m, v)$ to the Dirac point mass
$\delta_m$ in `ProbabilityMeasure ℝ` as $v \to 0$, proved via Lévy's continuity theorem. -/
theorem tendsto_gaussianReal_zero_var (m : ℝ) :
    Tendsto (fun v : ℝ≥0 ↦ (ProbabilityTheory.gaussianReal m v).toProbabilityMeasure)
      (nhds 0) (nhds (Measure.dirac m).toProbabilityMeasure) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro u hu
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  simpa [Function.comp_def] using (tendsto_charFun_gaussianReal_zero_var m t).comp hu

/-- Helper converting a positive real variance parameter $\varepsilon \in (0, \infty)$ into an
`ℝ≥0` convergence to `0` along `nhdsWithin 0 (Set.Ioi 0)`. -/
private theorem tendsto_real_toNNReal_nhdsWithin_Ioi :
    Tendsto Real.toNNReal (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ≥0)) := by
  have hcont : Tendsto Real.toNNReal (nhds (0 : ℝ)) (nhds (0 : ℝ≥0)) := by
    simpa using continuous_real_toNNReal.tendsto (0 : ℝ)
  exact hcont.mono_left nhdsWithin_le_nhds

/-- As $\varepsilon \to 0^+$, the $j$-th coordinate marginal of the reverse-KL barycenter of
isotropic client posteriors $\mathcal{N}(\mu_k, \varepsilon I_d)$ converges weakly to the
deterministic `FedAvg` Dirac mass $\delta_{\sum_k w_k \mu_{k,j}}$. -/
theorem tendsto_rklBarycenter_marginal_zero_var {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (μ : κ → ι → ℝ) (j : ι) :
    Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then
          Measure.toProbabilityMeasure
            (ProbabilityTheory.gaussianReal
              ((rklBarycenter w (fun k ↦ MeanFieldGaussianParams.isotropic (μ k) hε)).mean j)
              ((rklBarycenter w (fun k ↦ MeanFieldGaussianParams.isotropic (μ k) hε)).nnVar j))
        else
          Measure.toProbabilityMeasure (Measure.dirac (∑ k, w.weights k * μ k j)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Measure.toProbabilityMeasure (Measure.dirac (∑ k, w.weights k * μ k j)))) := by
  have hbase : Tendsto
      (fun ε : ℝ ↦
        Measure.toProbabilityMeasure
          (ProbabilityTheory.gaussianReal (∑ k, w.weights k * μ k j) ε.toNNReal))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Measure.toProbabilityMeasure (Measure.dirac (∑ k, w.weights k * μ k j)))) :=
    (tendsto_gaussianReal_zero_var (∑ k, w.weights k * μ k j)).comp
      tendsto_real_toNNReal_nhdsWithin_Ioi
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  split_ifs
  rw [rklBarycenter_isotropic w μ hε]
  have hnn : (MeanFieldGaussianParams.isotropic (fun j ↦ ∑ k, w.weights k * μ k j) hε).nnVar j =
      ε.toNNReal := by
    ext
    simp [Real.coe_toNNReal ε hε.le]
  congr 2
  exact hnn.symm

/-- As $\varepsilon \to 0^+$, the $j$-th coordinate marginal of the squared 2-Wasserstein
barycenter of isotropic client posteriors $\mathcal{N}(\mu_k, \varepsilon I_d)$ converges weakly
to the deterministic `FedAvg` Dirac mass $\delta_{\sum_k w_k \mu_{k,j}}$. -/
theorem tendsto_w2Barycenter_marginal_zero_var {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (μ : κ → ι → ℝ) (j : ι) :
    Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then
          Measure.toProbabilityMeasure
            (ProbabilityTheory.gaussianReal
              ((w2Barycenter w (fun k ↦ MeanFieldGaussianParams.isotropic (μ k) hε)).mean j)
              ((w2Barycenter w (fun k ↦ MeanFieldGaussianParams.isotropic (μ k) hε)).nnVar j))
        else
          Measure.toProbabilityMeasure (Measure.dirac (∑ k, w.weights k * μ k j)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Measure.toProbabilityMeasure (Measure.dirac (∑ k, w.weights k * μ k j)))) := by
  have hbase : Tendsto
      (fun ε : ℝ ↦
        Measure.toProbabilityMeasure
          (ProbabilityTheory.gaussianReal (∑ k, w.weights k * μ k j) ε.toNNReal))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Measure.toProbabilityMeasure (Measure.dirac (∑ k, w.weights k * μ k j)))) :=
    (tendsto_gaussianReal_zero_var (∑ k, w.weights k * μ k j)).comp
      tendsto_real_toNNReal_nhdsWithin_Ioi
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  split_ifs
  rw [w2Barycenter_isotropic w μ hε]
  have hnn : (MeanFieldGaussianParams.isotropic (fun j ↦ ∑ k, w.weights k * μ k j) hε).nnVar j =
      ε.toNNReal := by
    ext
    simp [Real.coe_toNNReal ε hε.le]
  congr 2
  exact hnn.symm

/-- Weak convergence of isotropic $d$-dimensional multivariate Gaussian measures
$\mathcal{N}(m, \varepsilon I_d)$ on `EuclideanSpace ℝ ι` to the Dirac point mass $\delta_m$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_multivariateGaussian_isotropic_zero_var {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) :
    Tendsto
      (fun ε : ℝ ↦
        Measure.toProbabilityMeasure
          (ProbabilityTheory.multivariateGaussian m (Matrix.diagonal fun _ : ι ↦ ε)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Measure.toProbabilityMeasure (Measure.dirac m))) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro u hu
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun x ↦ ?_
  have hpos : ∀ᶠ n in atTop, 0 < u n := hu self_mem_nhdsWithin
  have hu0 : Tendsto u atTop (nhds 0) := tendsto_nhdsWithin_iff.mp hu |>.1
  have harg : Tendsto
      (fun n ↦ (⟪x, m⟫ : ℂ) * Complex.I -
        (u n : ℂ) * ((x.ofLp ⬝ᵥ x.ofLp : ℝ) : ℂ) / 2)
      atTop (nhds ((⟪x, m⟫ : ℂ) * Complex.I)) := by
    have hquad : Tendsto (fun n ↦ (u n : ℂ) * ((x.ofLp ⬝ᵥ x.ofLp : ℝ) : ℂ) / 2)
        atTop (nhds 0) := by
      have huC : Tendsto (fun n ↦ (u n : ℂ)) atTop (nhds 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp hu0
      simpa using (huC.mul_const ((x.ofLp ⬝ᵥ x.ofLp : ℝ) : ℂ)).div_const (2 : ℂ)
    simpa using tendsto_const_nhds.sub hquad
  have hexp : Tendsto
      (fun n ↦ Complex.exp ((⟪x, m⟫ : ℂ) * Complex.I -
        (u n : ℂ) * ((x.ofLp ⬝ᵥ x.ofLp : ℝ) : ℂ) / 2))
      atTop (nhds (charFun (Measure.dirac m) x)) := by
    rw [MeasureTheory.charFun_dirac, real_inner_comm x m]
    exact (Complex.continuous_exp.tendsto _).comp harg
  refine hexp.congr' ?_
  filter_upwards [hpos] with n hn
  have hpsd : (Matrix.diagonal fun _ : ι ↦ u n).PosSemidef :=
    Matrix.PosSemidef.diagonal fun _ ↦ hn.le
  simp [ProbabilityTheory.charFun_multivariateGaussian hpsd x]

/-- Every mean-field Gaussian parameter induces a probability measure on `EuclideanSpace ℝ ι`. -/
instance MeanFieldGaussianParams.instIsProbabilityMeasureToMultivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : MeanFieldGaussianParams ι) :
    IsProbabilityMeasure ψ.toMultivariateGaussian := by
  rw [MeanFieldGaussianParams.toMultivariateGaussian_def]
  infer_instance

/-- Full $d$-dimensional multivariate weak convergence of the reverse-KL barycenter on a
deterministic layer to the deterministic `FedAvg` Dirac mass on `EuclideanSpace ℝ ι`. -/
theorem tendsto_rklBarycenter_multivariate_zero_var {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (w : SimplexWeights κ) (μ : κ → ι → ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then
          Measure.toProbabilityMeasure
            (MeanFieldGaussianParams.toMultivariateGaussian
              (rklBarycenter w (fun k ↦ MeanFieldGaussianParams.isotropic (μ k) hε)))
        else
          Measure.toProbabilityMeasure
            (Measure.dirac (WithLp.toLp 2 fun j ↦ ∑ k, w.weights k * μ k j)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (Measure.toProbabilityMeasure
          (Measure.dirac (WithLp.toLp 2 fun j ↦ ∑ k, w.weights k * μ k j)))) := by
  let m : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j ↦ ∑ k, w.weights k * μ k j
  refine (tendsto_multivariateGaussian_isotropic_zero_var m).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  split_ifs
  rw [rklBarycenter_isotropic w μ hε]
  rfl

/-- Full $d$-dimensional multivariate weak convergence of the squared 2-Wasserstein barycenter on
a deterministic layer to the deterministic `FedAvg` Dirac mass on `EuclideanSpace ℝ ι`. -/
theorem tendsto_w2Barycenter_multivariate_zero_var {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (w : SimplexWeights κ) (μ : κ → ι → ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then
          Measure.toProbabilityMeasure
            (MeanFieldGaussianParams.toMultivariateGaussian
              (w2Barycenter w (fun k ↦ MeanFieldGaussianParams.isotropic (μ k) hε)))
        else
          Measure.toProbabilityMeasure
            (Measure.dirac (WithLp.toLp 2 fun j ↦ ∑ k, w.weights k * μ k j)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (Measure.toProbabilityMeasure
          (Measure.dirac (WithLp.toLp 2 fun j ↦ ∑ k, w.weights k * μ k j)))) := by
  let m : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j ↦ ∑ k, w.weights k * μ k j
  refine (tendsto_multivariateGaussian_isotropic_zero_var m).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  split_ifs
  rw [w2Barycenter_isotropic w μ hε]
  rfl

/-! ### Section 4 Statistical BFL Baseline Comparisons: Mean Agreement -/

/-- `WB` and `EAA` share the exact arithmetic weighted mean. -/
theorem w2Barycenter_mean_eq_eaa {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (w2Barycenter w p).mean j = (eaaAggregate w p).mean j :=
  rfl

/-- `EAA` and `GAA` share the exact arithmetic weighted mean. -/
theorem eaaAggregate_mean_eq_gaa {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (eaaAggregate w p).mean j = (gaaAggregate w p).mean j :=
  rfl

/-- `GAA` and `AALV` share the exact arithmetic weighted mean. -/
theorem gaaAggregate_mean_eq_aalv {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (gaaAggregate w p).mean j = (aalvAggregate w p).mean j :=
  rfl

/-- When all clients share the same coordinate variance $v$, `RKLB` preserves the variance $v$. -/
theorem rklBarycenter_var_of_const_var {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) {v : ℝ} (hv : ∀ k, (p k).var j = v) :
    (rklBarycenter w p).var j = v := by
  simp only [rklBarycenter_var, hv]
  rw [← Finset.sum_mul, w.sum_eq_one, one_mul, inv_inv]

/-- When all clients share the same coordinate variance $v$, `RKLB` reduces to the arithmetic
weighted mean $\sum_k w_k \mu_{k,j}$. -/
theorem rklBarycenter_mean_eq_arithmetic_of_const_var {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) (j : ι) {v : ℝ}
    (hv : ∀ k, (p k).var j = v) :
    (rklBarycenter w p).mean j = ∑ k, w.weights k * (p k).mean j := by
  obtain ⟨k₀⟩ := w.nonempty
  have hv_pos : 0 < v := hv k₀ ▸ (p k₀).var_pos j
  rw [rklBarycenter_mean, rklBarycenter_var_of_const_var w p j hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hv k]
  calc v * (w.weights k * v⁻¹ * (p k).mean j)
    _ = (v * v⁻¹) * (w.weights k * (p k).mean j) := by ring
    _ = w.weights k * (p k).mean j := by rw [mul_inv_cancel₀ hv_pos.ne', one_mul]

/-! ### Section 4 Statistical BFL Baseline Comparisons: Variance Hierarchy -/

/-- **Harmonic $\le$ Geometric variance inequality**:
$\sigma_{\mathrm{RKLB}, j}^2 = \left(\sum_k w_k \sigma_{k,j}^{-2}\right)^{-1} \le
\exp\!\left(\sum_k w_k \log \sigma_{k,j}^2\right) = \sigma_{\mathrm{AALV}, j}^2$. -/
theorem rklBarycenter_var_le_aalvAggregate_var {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (rklBarycenter w p).var j ≤ (aalvAggregate w p).var j := by
  have hjensen : ∑ k, w.weights k * Real.log (((p k).var j)⁻¹) ≤
      Real.log (∑ k, w.weights k * ((p k).var j)⁻¹) :=
    strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (fun k _ ↦ w.nonneg k) w.sum_eq_one
      (fun k _ ↦ Set.mem_Ioi.mpr (inv_pos.mpr ((p k).var_pos j)))
  have hlog_lhs : ∑ k, w.weights k * Real.log (((p k).var j)⁻¹) =
      -(∑ k, w.weights k * Real.log ((p k).var j)) := by
    simp_rw [Real.log_inv, mul_neg, Finset.sum_neg_distrib]
  rw [hlog_lhs] at hjensen
  have hexp : ((aalvAggregate w p).var j)⁻¹ ≤ ∑ k, w.weights k * ((p k).var j)⁻¹ := by
    rw [aalvAggregate_var, ← Real.exp_neg,
      ← Real.exp_log (w.sum_mul_pos fun k ↦ inv_pos.mpr ((p k).var_pos j))]
    exact Real.exp_le_exp.mpr hjensen
  have hpos : 0 < ((aalvAggregate w p).var j)⁻¹ :=
    inv_pos.mpr ((aalvAggregate w p).var_pos j)
  calc (rklBarycenter w p).var j
    _ = (∑ k, w.weights k * ((p k).var j)⁻¹)⁻¹ := rfl
    _ ≤ (((aalvAggregate w p).var j)⁻¹)⁻¹ := inv_anti₀ hpos hexp
    _ = (aalvAggregate w p).var j := inv_inv _

/-- **Geometric $\le$ $(1/2)$-Power variance inequality**:
$\sigma_{\mathrm{AALV}, j}^2 = \exp\!\left(\sum_k w_k \log \sigma_{k,j}^2\right) \le
\left(\sum_k w_k \sigma_{k,j}\right)^2 = \sigma_{\mathrm{WB}, j}^2$. -/
theorem aalvAggregate_var_le_w2Barycenter_var {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (aalvAggregate w p).var j ≤ (w2Barycenter w p).var j := by
  have hjensen : ∑ k, w.weights k * Real.log (Real.sqrt ((p k).var j)) ≤
      Real.log (∑ k, w.weights k * Real.sqrt ((p k).var j)) :=
    strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (fun k _ ↦ w.nonneg k) w.sum_eq_one
      (fun k _ ↦ Set.mem_Ioi.mpr (Real.sqrt_pos.mpr ((p k).var_pos j)))
  have hlog_sqrt : ∑ k, w.weights k * Real.log ((p k).var j) =
      2 * ∑ k, w.weights k * Real.log (Real.sqrt ((p k).var j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.log_sqrt ((p k).var_pos j).le]
    ring
  have h2 : ∑ k, w.weights k * Real.log ((p k).var j) ≤
      2 * Real.log (∑ k, w.weights k * Real.sqrt ((p k).var j)) := by
    rw [hlog_sqrt]
    linarith
  have hs_pos : 0 < ∑ k, w.weights k * Real.sqrt ((p k).var j) :=
    w.sum_mul_pos fun k ↦ Real.sqrt_pos.mpr ((p k).var_pos j)
  calc (aalvAggregate w p).var j
    _ = Real.exp (∑ k, w.weights k * Real.log ((p k).var j)) := rfl
    _ ≤ Real.exp (2 * Real.log (∑ k, w.weights k * Real.sqrt ((p k).var j))) :=
      Real.exp_le_exp.mpr h2
    _ = (Real.exp (Real.log (∑ k, w.weights k * Real.sqrt ((p k).var j)))) ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    _ = (∑ k, w.weights k * Real.sqrt ((p k).var j)) ^ 2 := by
      rw [Real.exp_log hs_pos]
    _ = (w2Barycenter w p).var j := rfl

/-- **$(1/2)$-Power $\le$ Arithmetic variance inequality**:
$\sigma_{\mathrm{WB}, j}^2 = \left(\sum_k w_k \sigma_{k,j}\right)^2 \le
\sum_k w_k \sigma_{k,j}^2 = \sigma_{\mathrm{EAA}, j}^2$. -/
theorem w2Barycenter_var_le_eaaAggregate_var {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (w2Barycenter w p).var j ≤ (eaaAggregate w p).var j := by
  have hjensen := (convexOn_pow (𝕜 := ℝ) 2).map_sum_le
    (fun k _ ↦ w.nonneg k) w.sum_eq_one
    (fun k _ ↦ Set.mem_Ici.mpr (Real.sqrt_nonneg ((p k).var j)))
  calc (w2Barycenter w p).var j
    _ = (∑ k, w.weights k * Real.sqrt ((p k).var j)) ^ 2 := rfl
    _ ≤ ∑ k, w.weights k * Real.sqrt ((p k).var j) ^ 2 := hjensen
    _ = ∑ k, w.weights k * (p k).var j := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.sq_sqrt ((p k).var_pos j).le]
    _ = (eaaAggregate w p).var j := rfl

/-- **`GAA` $\le$ `EAA` variance inequality**:
$\sigma_{\mathrm{GAA}, j}^2 = \sum_k w_k^2 \sigma_{k,j}^2 \le
\sum_k w_k \sigma_{k,j}^2 = \sigma_{\mathrm{EAA}, j}^2$, because $0 \le w_k \le 1$ implies
$w_k^2 \le w_k$. -/
theorem gaaAggregate_var_le_eaaAggregate_var {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (gaaAggregate w p).var j ≤ (eaaAggregate w p).var j := by
  simp only [gaaAggregate_var, eaaAggregate_var]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hw_sq : w.weights k ^ 2 ≤ w.weights k := by
    nlinarith [w.nonneg k, w.le_one k]
  exact mul_le_mul_of_nonneg_right hw_sq ((p k).var_pos j).le

/-- Combined variance hierarchy across `RKLB`, `AALV`, `WB`, and `EAA`:
$\sigma_{\mathrm{RKLB}, j}^2 \le \sigma_{\mathrm{AALV}, j}^2 \le
\sigma_{\mathrm{WB}, j}^2 \le \sigma_{\mathrm{EAA}, j}^2$. -/
theorem variance_hierarchy_chain {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (rklBarycenter w p).var j ≤ (aalvAggregate w p).var j ∧
      (aalvAggregate w p).var j ≤ (w2Barycenter w p).var j ∧
      (w2Barycenter w p).var j ≤ (eaaAggregate w p).var j :=
  ⟨rklBarycenter_var_le_aalvAggregate_var w p j,
   aalvAggregate_var_le_w2Barycenter_var w p j,
   w2Barycenter_var_le_eaaAggregate_var w p j⟩

end

end Papers.arxiv_2412_11646
