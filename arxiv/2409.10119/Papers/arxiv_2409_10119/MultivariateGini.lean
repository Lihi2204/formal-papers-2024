module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Paolo Giudici, Giuseppe
   Toscani, "Extending the Gini Index to Higher Dimensions via Whitening Processes",
   arXiv:2409.10119, https://arxiv.org/abs/2409.10119, DOI: https://doi.org/10.4171/rlm/1050.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10119.MahalanobisAndPCA
public import Papers.arxiv_2409_10119.OrthantPreservation

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# The Multivariate Gini Index and Convex-Combination Decomposition

Univariate and multivariate $\ell_p$ and $\ell_1$ Gini indices induced by scale-stable whitening
processes, the convex-combination decomposition of the ZCA-cor $\ell_1$ Gini index $G_1$ into
univariate Gini indices of the whitened coordinates, exact characterization of when the
decomposition holds, and sharp range bounds in $[0, 1]$.

## Main declarations

- `Papers.arxiv_2409_10119.univariateGini`, `Papers.arxiv_2409_10119.univariateGiniVec`,
  `Papers.arxiv_2409_10119.univariateGiniVec_eq_univariateGini`,
  `Papers.arxiv_2409_10119.integrable_prod_abs_sub`,
  `Papers.arxiv_2409_10119.univariateGini_nonneg`,
  `Papers.arxiv_2409_10119.univariateGini_eq_div_of_ae_nonneg`,
  `Papers.arxiv_2409_10119.integral_prod_abs_sub_le_two_mul_integral`,
  `Papers.arxiv_2409_10119.univariateGini_mem_Icc`,
  `Papers.arxiv_2409_10119.univariateGini_le_one`,
  `Papers.arxiv_2409_10119.univariateGini_map_mul_left`,
  `Papers.arxiv_2409_10119.univariateGini_map_pos_mul`,
  `Papers.arxiv_2409_10119.integral_prod_sq_sub`,
  `Papers.arxiv_2409_10119.sq_integral_prod_abs_sub_le_two_mul_variance`,
  `Papers.arxiv_2409_10119.integral_prod_abs_sub_le_sqrt_two_mul_variance`,
  `Papers.arxiv_2409_10119.integral_prod_abs_sub_pos_of_variance_pos`,
  `Papers.arxiv_2409_10119.integral_id_pos_of_ae_nonneg_of_variance_pos`,
  `Papers.arxiv_2409_10119.map_sub_prod_gaussianReal`,
  `Papers.arxiv_2409_10119.integral_prod_abs_sub_gaussianReal`,
  `Papers.arxiv_2409_10119.univariateGini_gaussianReal`,
  `Papers.arxiv_2409_10119.univariateGini_gaussianReal_one`: univariate Gini index, $[0, 1]$
  bounds on
  $\mathbb{R}_+$, scale invariance, variance/Cauchy–Schwarz bounds, and Gaussian evaluation.
- `Papers.arxiv_2409_10119.multivariateGiniLpWith`,
  `Papers.arxiv_2409_10119.multivariateGiniLpVecWith`,
  `Papers.arxiv_2409_10119.multivariateGiniLpVecWith_eq_multivariateGiniLpWith`,
  `Papers.arxiv_2409_10119.multivariateGiniLp`, `Papers.arxiv_2409_10119.multivariateGiniLpVec`,
  `Papers.arxiv_2409_10119.multivariateGiniLpVec_eq_multivariateGiniLp`,
  `Papers.arxiv_2409_10119.multivariateGiniLpWith_zcaCorrWhitenWith_scale`,
  `Papers.arxiv_2409_10119.multivariateGiniOne`,
  `Papers.arxiv_2409_10119.multivariateGiniOneVec`,
  `Papers.arxiv_2409_10119.multivariateGiniOneVec_eq_multivariateGiniOne`,
  `Papers.arxiv_2409_10119.multivariateGiniOne_eq_multivariateGiniLp_one`,
  `Papers.arxiv_2409_10119.integrable_prod_norm_whitened_sub`,
  `Papers.arxiv_2409_10119.integrable_prod_abs_zcaCorrWhiten_sub`: parametric and canonical
  ZCA-cor
  $\ell_p$ and $\ell_1$ Gini indices on laws and random vectors.
- `Papers.arxiv_2409_10119.whitenedComponentLaw`,
  `Papers.arxiv_2409_10119.whitenedComponentLaw_eq_map`,
  `Papers.arxiv_2409_10119.integral_id_whitenedComponentLaw`,
  `Papers.arxiv_2409_10119.variance_id_whitenedComponentLaw`,
  `Papers.arxiv_2409_10119.integral_prod_abs_sub_whitenedComponentLaw`,
  `Papers.arxiv_2409_10119.integral_prod_sum_abs_zcaCorrWhiten_sub`,
  `Papers.arxiv_2409_10119.integral_prod_sum_abs_zcaCorrWhiten_sub_pos`,
  `Papers.arxiv_2409_10119.integral_prod_sum_abs_zcaCorrWhiten_sub_le_card_mul_sqrt_two`,
  `Papers.arxiv_2409_10119.multivariateGiniOne_eq_convex_combination`,
  `Papers.arxiv_2409_10119.multivariateGiniOneVec_eq_convex_combination`,
  `Papers.arxiv_2409_10119.multivariateGiniOne_eq_convex_combination_iff`,
  `Papers.arxiv_2409_10119.exists_convex_combination_eq_multivariateGiniOne_iff`: whitened
  marginal laws,
  convex-combination decomposition of $G_1$, and sharp $\forall i,\, m_i^* \ne 0$ characterization.
- `Papers.arxiv_2409_10119.decompZeroWhitenedMeanLaw`,
  `Papers.arxiv_2409_10119.multivariateGiniOne_decompZeroWhitenedMeanLaw`,
  `Papers.arxiv_2409_10119.convex_combination_decompZeroWhitenedMeanLaw_eq_and_ne`,
  `Papers.arxiv_2409_10119.multivariateGiniOne_giniExceedsOneLaw`,
  `Papers.arxiv_2409_10119.one_lt_multivariateGiniOne_giniExceedsOneLaw`,
  `Papers.arxiv_2409_10119.giniExceedsOneLaw_counterexample`,
  `Papers.arxiv_2409_10119.whitened_mean_pos_of_ae_nonneg_linearWhitenLaw`,
  `Papers.arxiv_2409_10119.multivariateGiniOne_mem_Icc_of_ae_nonneg_linearWhitenLaw`,
  `Papers.arxiv_2409_10119.multivariateGiniOne_mem_Icc_of_posDefInvSqrt_nonneg`,
  `Papers.arxiv_2409_10119.multivariateGiniOne_mem_Icc_of_covToCorr_offDiag_nonpos`:
  counterexamples at
  vanishing whitened mean ($G_1 = 221 / 625 \ne 221 / 1250$) and positive correlation
  ($G_1 = 16704 / 15379 > 1$), together with sharp repaired $[0, 1]$ theorems.

## Source correspondence

- `main.tex` (`arXiv:2409.10119v1`, Section 3, lines 502–655):
  `\label{sec:Gini}`, Definition 4 ($l_1$ Gini Index, ZCA), and `\label{eq:ginidec}`.

## Formalization Notes

- `arXiv:2409.10119v1`, Section 3, lines 593–633:
  1. Equations `\label{eq:ginidec}` and lines 620–628 divide coordinatewise by $2 |m_i^*|$ for
     $m_i^* = (W_\mu^{\mathrm{ZCA}} \mathbf{m})_i$. Because $W_\mu^{\mathrm{ZCA}}$ can have
     negative off-diagonal entries, strictly positive support and mean do not preclude $m_i^* = 0$
     on a unit-variance whitened coordinate with strictly positive pairwise dispersion. On
     `Papers.arxiv_2409_10119.decompZeroWhitenedMeanLaw` (strictly positive support, mean $(3 / 4,
     1)$,
     positive-definite covariance, whitened mean $(0, 5 / 2)$), $G_1 = 221 / 625$, whereas the
     right-hand side of `\label{eq:ginidec}` equals $221 / 1250$ under every real value assigned to
     the $i = 0$ term. Under positive-definite covariance and $\mathbf{m} \ne \mathbf{0}$,
     `\label{eq:ginidec}` holds (under any real convention at vanishing coordinates) iff
     $m_i^* \ne 0$ for all $i$
     (`Papers.arxiv_2409_10119.exists_convex_combination_eq_multivariateGiniOne_iff`).
  2. Lines 604–607 and 632 claim $0 \le G_1(\mathbf{X}) \le 1$ for non-negative $\mathbf{X}$ by
     citing Theorem 3 to assert
     $W_\mu^{\mathrm{ZCA}} \mathbf{X} \ge 0$.
     On `Papers.arxiv_2409_10119.giniExceedsOneLaw` (non-negative support, mean $(5 / 12, 2 / 5)$,
     positive-definite covariance `Papers.arxiv_2409_10119.corr2425`, whitened mean $(1 / 3, 1 /
     4) > 0$),
     `\label{eq:ginidec}` holds and $G_1(\mathbf{X}) = 16704 / 15379 > 1$.
  3. Repaired statements: when $W_\mu^{\mathrm{ZCA}} \mathbf{X} \ge 0$ a.s. (and for non-negative
     $\mathbf{X}$ whenever $(P^{-1/2})_{ij} \ge 0$ or $P_{ij} \le 0$ for $i \ne j$), every
     $m_i^* > 0$, `\label{eq:ginidec}` holds, and $0 \le G_1(\mathbf{X}) \le 1$
     (`Papers.arxiv_2409_10119.multivariateGiniOne_mem_Icc_of_ae_nonneg_linearWhitenLaw`,
     `Papers.arxiv_2409_10119.multivariateGiniOne_mem_Icc_of_posDefInvSqrt_nonneg`,
     `Papers.arxiv_2409_10119.multivariateGiniOne_mem_Icc_of_covToCorr_offDiag_nonpos`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_10119

/-! ### 1. Univariate Gini index, variance bounds, and real Gaussian evaluation -/

section UnivariateGini

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Univariate Gini index `G(ν) = (∫ |x - y| d(ν × ν)) / (2 |∫ x dν|)` of a Borel measure `ν`. -/
noncomputable def univariateGini (ν : Measure ℝ) : ℝ :=
  (∫ p, |p.1 - p.2| ∂(ν.prod ν)) / (2 * |∫ x, x ∂ν|)

/-- Explicit formula for `univariateGini`. -/
theorem univariateGini_def (ν : Measure ℝ) :
    univariateGini ν = (∫ p, |p.1 - p.2| ∂(ν.prod ν)) / (2 * |∫ x, x ∂ν|) := rfl

/-- Random-variable univariate Gini index `G(X) = (∫ |X ω₁ - X ω₂| d(P × P)) / (2 |∫ X dP|)`. -/
noncomputable def univariateGiniVec (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  (∫ p, |X p.1 - X p.2| ∂(P.prod P)) / (2 * |∫ ω, X ω ∂P|)

/-- Explicit formula for `univariateGiniVec`. -/
theorem univariateGiniVec_def (P : Measure Ω) (X : Ω → ℝ) :
    univariateGiniVec P X = (∫ p, |X p.1 - X p.2| ∂(P.prod P)) / (2 * |∫ ω, X ω ∂P|) := rfl

/-- Law-invariance bridge: `univariateGiniVec P X = univariateGini (P.map X)`. -/
theorem univariateGiniVec_eq_univariateGini {P : Measure Ω} [SigmaFinite P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) : univariateGiniVec P X = univariateGini (P.map X) := by
  have hint₁ : ∫ p, |p.1 - p.2| ∂((P.map X).prod (P.map X)) = ∫ p, |X p.1 - X p.2| ∂(P.prod P) := by
    rw [Measure.map_prod_map_of_aemeasurable P P hX hX,
      integral_map (hX.prodMap hX) (by fun_prop)]; rfl
  have hint₂ : ∫ x, x ∂(P.map X) = ∫ ω, X ω ∂P := integral_map hX aestronglyMeasurable_id
  rw [univariateGini_def, hint₁, hint₂, univariateGiniVec_def]

/-- Integrability of `(x, y) ↦ |x - y|` on `ν.prod ν` for integrable probability measure `ν`. -/
theorem integrable_prod_abs_sub {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : Integrable id ν) :
    Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (ν.prod ν) :=
  (((measurePreserving_fst (μ := ν) (ν := ν)).integrable_comp hν.aestronglyMeasurable).mpr hν |>.sub
    (((measurePreserving_snd (μ := ν) (ν := ν)).integrable_comp hν.aestronglyMeasurable).mpr
      hν)).norm.congr (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Non-negativity of `univariateGini ν`. -/
@[simp] theorem univariateGini_nonneg (ν : Measure ℝ) : 0 ≤ univariateGini ν :=
  div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _))

/-- Non-negativity of `univariateGiniVec P X`. -/
@[simp] theorem univariateGiniVec_nonneg (P : Measure Ω) (X : Ω → ℝ) : 0 ≤ univariateGiniVec P X :=
  div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _))

/-- For a.e. non-negative `ν`, `univariateGini ν = (∫ |x - y| d(ν × ν)) / (2 * ∫ x dν)`. -/
theorem univariateGini_eq_div_of_ae_nonneg {ν : Measure ℝ} (hnn : ∀ᵐ x ∂ν, 0 ≤ x) :
    univariateGini ν = (∫ p, |p.1 - p.2| ∂(ν.prod ν)) / (2 * ∫ x, x ∂ν) := by
  rw [univariateGini_def, abs_of_nonneg (integral_nonneg_of_ae hnn)]

/-- Upper bound `∫ |x - y| d(ν × ν) ≤ 2 * ∫ x dν` on a.e. non-negative probability laws. -/
theorem integral_prod_abs_sub_le_two_mul_integral {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable id ν) (hnn : ∀ᵐ x ∂ν, 0 ≤ x) :
    ∫ p, |p.1 - p.2| ∂(ν.prod ν) ≤ 2 * ∫ x, x ∂ν := by
  have h₁ : Integrable (fun p : ℝ × ℝ ↦ p.1) (ν.prod ν) :=
    ((measurePreserving_fst (μ := ν) (ν := ν)).integrable_comp hν.aestronglyMeasurable).mpr hν
  have h₂ : Integrable (fun p : ℝ × ℝ ↦ p.2) (ν.prod ν) :=
    ((measurePreserving_snd (μ := ν) (ν := ν)).integrable_comp hν.aestronglyMeasurable).mpr hν
  have h12 : Integrable (fun p : ℝ × ℝ ↦ p.1 + p.2) (ν.prod ν) := h₁.add h₂
  have hae : ∀ᵐ p ∂(ν.prod ν), |p.1 - p.2| ≤ p.1 + p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hnn,
      Measure.quasiMeasurePreserving_snd.ae hnn] with p hp₁ hp₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hint₁ : ∫ p : ℝ × ℝ, p.1 ∂(ν.prod ν) = ∫ x, x ∂ν := by
    simpa using integral_prod_mul (μ := ν) (ν := ν) id (fun _ : ℝ ↦ (1 : ℝ))
  have hint₂ : ∫ p : ℝ × ℝ, p.2 ∂(ν.prod ν) = ∫ x, x ∂ν := by
    simpa using integral_prod_mul (μ := ν) (ν := ν) (fun _ : ℝ ↦ (1 : ℝ)) id
  calc ∫ p, |p.1 - p.2| ∂(ν.prod ν)
    _ ≤ ∫ p, p.1 + p.2 ∂(ν.prod ν) := integral_mono_ae (integrable_prod_abs_sub hν) h12 hae
    _ = (∫ p, p.1 ∂(ν.prod ν)) + ∫ p, p.2 ∂(ν.prod ν) := integral_add h₁ h₂
    _ = 2 * ∫ x, x ∂ν := by rw [hint₁, hint₂, two_mul]

/-- Sharp `[0, 1]` range theorem for `univariateGini ν` on `ℝ_+` when `∫ x, x ∂ν ≠ 0`. -/
theorem univariateGini_mem_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : Integrable id ν)
    (hnn : ∀ᵐ x ∂ν, 0 ≤ x) (hm : ∫ x, x ∂ν ≠ 0) :
    0 ≤ univariateGini ν ∧ univariateGini ν ≤ 1 := by
  refine ⟨univariateGini_nonneg ν, ?_⟩
  have hm_pos : 0 < ∫ x, x ∂ν := lt_of_le_of_ne (integral_nonneg_of_ae hnn) hm.symm
  rw [univariateGini_eq_div_of_ae_nonneg hnn, div_le_one (mul_pos two_pos hm_pos)]
  exact integral_prod_abs_sub_le_two_mul_integral hν hnn

/-- Upper bound `univariateGini ν ≤ 1` for integrable a.e. non-negative probability measure `ν`. -/
theorem univariateGini_le_one {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : Integrable id ν)
    (hnn : ∀ᵐ x ∂ν, 0 ≤ x) : univariateGini ν ≤ 1 := by
  by_cases hm : ∫ x, x ∂ν = 0
  · simp [univariateGini_def, hm]
  · exact (univariateGini_mem_Icc hν hnn hm).2

/-- Non-zero scale invariance of `univariateGini` (`c ≠ 0`). -/
theorem univariateGini_map_mul_left {ν : Measure ℝ} [IsProbabilityMeasure ν] {c : ℝ}
    (hc : c ≠ 0) : univariateGini (ν.map (fun x ↦ c * x)) = univariateGini ν := by
  let f : ℝ → ℝ := fun x ↦ c * x
  have hf : Measurable f := measurable_const_mul c
  have hnum : ∫ p, |p.1 - p.2| ∂((ν.map f).prod (ν.map f)) =
      |c| * ∫ p, |p.1 - p.2| ∂(ν.prod ν) := by
    rw [Measure.map_prod_map ν ν hf hf, integral_map (hf.prodMap hf).aemeasurable (by fun_prop)]
    have hfun : (fun p : ℝ × ℝ ↦ |c * p.1 - c * p.2|) = fun p ↦ |c| * |p.1 - p.2| := by
      funext p; rw [← mul_sub, abs_mul]
    exact (congrArg (fun g ↦ ∫ p, g p ∂(ν.prod ν)) hfun).trans (integral_const_mul |c| _)
  have hden : |∫ x, x ∂(ν.map f)| = |c| * |∫ x, x ∂ν| := by
    have hm : ∫ x, x ∂(ν.map f) = ∫ x, c * x ∂ν :=
      integral_map hf.aemeasurable aestronglyMeasurable_id
    rw [hm, integral_const_mul, abs_mul]
  have h2 : 2 * (|c| * |∫ x, x ∂ν|) = |c| * (2 * |∫ x, x ∂ν|) := by ring
  rw [univariateGini_def, hnum, hden, h2, mul_div_mul_left _ _ (abs_ne_zero.mpr hc),
    ← univariateGini_def]

/-- Positive scale invariance of `univariateGini` (`0 < c`). -/
theorem univariateGini_map_pos_mul {ν : Measure ℝ} [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 < c) :
    univariateGini (ν.map (fun x ↦ c * x)) = univariateGini ν :=
  univariateGini_map_mul_left hc.ne'

/-- Pairwise $L^2$ identity: `∫ (x - y)² d(ν × ν) = 2 * Var[id; ν]`. -/
theorem integral_prod_sq_sub {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) :
    ∫ p, (p.1 - p.2) ^ 2 ∂(ν.prod ν) = 2 * Var[id; ν] := by
  have hν₁ : Integrable id ν := hν.integrable one_le_two
  have hν₂ : Integrable (fun x : ℝ ↦ x ^ 2) ν := hν.integrable_sq
  have hfst₂ : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (ν.prod ν) :=
    ((measurePreserving_fst (μ := ν) (ν := ν)).integrable_comp hν₂.aestronglyMeasurable).mpr hν₂
  have hsnd₂ : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (ν.prod ν) :=
    ((measurePreserving_snd (μ := ν) (ν := ν)).integrable_comp hν₂.aestronglyMeasurable).mpr hν₂
  have h12 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) (ν.prod ν) := hfst₂.add hsnd₂
  have hmul : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (ν.prod ν) := hν₁.mul_prod hν₁
  have hexp : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) = fun p ↦ (p.1 ^ 2 + p.2 ^ 2) - 2 * (p.1 * p.2) :=
    by funext p; ring
  have hint₁ : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(ν.prod ν) = ∫ x, x ^ 2 ∂ν := by
    simpa using integral_prod_mul (μ := ν) (ν := ν) (fun x : ℝ ↦ x ^ 2) (fun _ : ℝ ↦ (1 : ℝ))
  have hint₂ : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(ν.prod ν) = ∫ x, x ^ 2 ∂ν := by
    simpa using integral_prod_mul (μ := ν) (ν := ν) (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ x ^ 2)
  have hmul_eq : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(ν.prod ν) = (∫ x, x ∂ν) * ∫ x, x ∂ν :=
    integral_prod_mul (μ := ν) (ν := ν) id id
  rw [hexp, integral_sub h12 (hmul.const_mul 2), integral_add hfst₂ hsnd₂, integral_const_mul,
    hmul_eq, hint₁, hint₂, variance_eq_sub hν]
  simp only [Pi.pow_apply, id_eq]; ring

/-- Cauchy–Schwarz quadratic bound: `(∫ |x - y| d(ν × ν))² ≤ 2 * Var[id; ν]`. -/
theorem sq_integral_prod_abs_sub_le_two_mul_variance {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) : (∫ p, |p.1 - p.2| ∂(ν.prod ν)) ^ 2 ≤ 2 * Var[id; ν] := by
  have h₁ : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 (ν.prod ν) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
      ((measurePreserving_fst (μ := ν) (ν := ν)).map_eq.symm ▸ hν)
  have h₂ : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 (ν.prod ν) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp
      ((measurePreserving_snd (μ := ν) (ν := ν)).map_eq.symm ▸ hν)
  have habs : MemLp (fun p : ℝ × ℝ ↦ |p.1 - p.2|) 2 (ν.prod ν) :=
    (h₁.sub h₂).norm.ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hv := variance_nonneg (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (ν.prod ν)
  rw [variance_eq_sub habs] at hv; simp only [Pi.pow_apply, sq_abs] at hv
  linarith [integral_prod_sq_sub hν]

/-- Square-root Cauchy–Schwarz bound: `∫ |x - y| d(ν × ν) ≤ √(2 * Var[id; ν])`. -/
theorem integral_prod_abs_sub_le_sqrt_two_mul_variance {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) : ∫ p, |p.1 - p.2| ∂(ν.prod ν) ≤ Real.sqrt (2 * Var[id; ν]) := by
  rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact Real.sqrt_le_sqrt (sq_integral_prod_abs_sub_le_two_mul_variance hν)

/-- Strict positivity of expected pairwise absolute difference when `0 < Var[id; ν]`. -/
theorem integral_prod_abs_sub_pos_of_variance_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (hvar : 0 < Var[id; ν]) : 0 < ∫ p, |p.1 - p.2| ∂(ν.prod ν) := by
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ abs_nonneg _) fun h0 ↦ ?_
  have hae : (fun p : ℝ × ℝ ↦ |p.1 - p.2|) =ᵐ[ν.prod ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      (integrable_prod_abs_sub (hν.integrable one_le_two))).mp h0.symm
  have hae_sq : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) =ᵐ[ν.prod ν] 0 :=
    hae.mono fun p hp ↦ by
      simp only [Pi.zero_apply] at hp ⊢; rw [← sq_abs, hp, zero_pow two_ne_zero]
  have hsq0 : ∫ p, (p.1 - p.2) ^ 2 ∂(ν.prod ν) = 0 := integral_eq_zero_of_ae hae_sq
  linarith [integral_prod_sq_sub hν]

/-- Any a.e. non-negative probability law with `MemLp id 2 ν` and `0 < Var[id; ν]` has `0 < ∫ x dν`.
-/
theorem integral_id_pos_of_ae_nonneg_of_variance_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (hnn : ∀ᵐ x ∂ν, 0 ≤ x) (hvar : 0 < Var[id; ν]) : 0 < ∫ x, x ∂ν := by
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h0 ↦ ?_
  have hae : (id : ℝ → ℝ) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn (hν.integrable one_le_two)).mp h0.symm
  have hae_sq : (fun x : ℝ ↦ x ^ 2) =ᵐ[ν] 0 :=
    hae.mono fun x hx ↦ by simp only [id_eq, Pi.zero_apply] at hx ⊢; rw [hx, zero_pow two_ne_zero]
  have hv := variance_eq_sub hν
  simp only [Pi.pow_apply, id_eq, integral_eq_zero_of_ae hae_sq, ← h0, zero_pow two_ne_zero,
    sub_self] at hv
  linarith

/-- Difference law of two independent copies of `gaussianReal m v`. -/
theorem map_sub_prod_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ((gaussianReal m v).prod (gaussianReal m v)).map (fun p : ℝ × ℝ ↦ p.1 - p.2) =
      gaussianReal 0 (v + v) := by
  calc ((gaussianReal m v).prod (gaussianReal m v)).map (fun p : ℝ × ℝ ↦ p.1 - p.2)
    _ = (((gaussianReal m v).prod (gaussianReal m v)).map (Prod.map id Neg.neg)).map
          (fun p : ℝ × ℝ ↦ p.1 + p.2) := by rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    _ = (((gaussianReal m v).map id).prod ((gaussianReal m v).map (fun x ↦ -x))).map
          (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
        rw [Measure.map_prod_map _ _ measurable_id measurable_neg]
    _ = (gaussianReal m v) ∗ (gaussianReal (-m) v) := by
        rw [Measure.map_id, gaussianReal_map_neg]; rfl
    _ = gaussianReal 0 (v + v) := by rw [gaussianReal_conv_gaussianReal, add_neg_cancel]

/-- Expected pairwise absolute difference of `gaussianReal m v`: `2 * √v / √π`. -/
theorem integral_prod_abs_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ p, |p.1 - p.2| ∂((gaussianReal m v).prod (gaussianReal m v)) =
      2 * Real.sqrt (v : ℝ) / Real.sqrt Real.pi := by
  have hmap : ∫ p, |p.1 - p.2| ∂((gaussianReal m v).prod (gaussianReal m v)) =
      ∫ z, |z| ∂(((gaussianReal m v).prod (gaussianReal m v)).map (fun p : ℝ × ℝ ↦ p.1 - p.2)) :=
    (integral_map (by fun_prop) (by fun_prop)).symm
  rw [hmap, map_sub_prod_gaussianReal, TauCeti.Probability.integral_abs_gaussianReal,
    NNReal.coe_add, ← two_mul, ← mul_assoc, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
    Real.sqrt_div' _ Real.pi_pos.le, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]

/-- Closed-form univariate Gini index of `gaussianReal m v` (`m ≠ 0`): `√v / (√π * |m|)`. -/
theorem univariateGini_gaussianReal {m : ℝ} (hm : m ≠ 0) (v : ℝ≥0) :
    univariateGini (gaussianReal m v) = Real.sqrt (v : ℝ) / (Real.sqrt Real.pi * |m|) := by
  have hm' : |m| ≠ 0 := abs_ne_zero.mpr hm
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [univariateGini_def, integral_prod_abs_sub_gaussianReal, integral_id_gaussianReal]; field_simp

/-- Closed-form univariate Gini index of `gaussianReal m 1` (`m ≠ 0`): `(√π * |m|)⁻¹`. -/
theorem univariateGini_gaussianReal_one {m : ℝ} (hm : m ≠ 0) :
    univariateGini (gaussianReal m 1) = (Real.sqrt Real.pi * |m|)⁻¹ := by
  rw [univariateGini_gaussianReal hm 1, NNReal.coe_one, Real.sqrt_one, one_div]

end UnivariateGini

/-! ### 2. Multivariate $\ell_p$ and $\ell_1$ Gini indices (`\label{def:Ginipdef}`, Definition 4) -/

section PiLpHelpers

variable {ι : Type*} [Fintype ι]

private lemma piLp_norm_nonneg' (p : ℝ≥0∞) (v : ι → ℝ) : 0 ≤ ‖WithLp.toLp p v‖ := by
  by_cases hp0 : p = 0
  · subst hp0; rw [PiLp.norm_eq_card]; exact Nat.cast_nonneg _
  · by_cases hptop : p = ∞
    · subst hptop; exact norm_nonneg (WithLp.toLp ∞ v)
    · rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hp0 hptop)]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (v i)) _) _

private lemma measurable_norm_toLp (p : ℝ≥0∞) :
    Measurable (fun x : EuclideanSpace ℝ ι ↦ ‖WithLp.toLp p x.ofLp‖) := by
  by_cases hp0 : p = 0
  · subst hp0; classical
    have hcard : (fun x : EuclideanSpace ℝ ι ↦ ‖WithLp.toLp 0 x.ofLp‖) = fun x ↦ ∑ i : ι,
        Set.indicator {y : EuclideanSpace ℝ ι | y i ≠ 0} (1 : EuclideanSpace ℝ ι → ℝ) x := by
      funext x; rw [PiLp.norm_eq_card]
      trans ↑(Finset.univ.filter (fun i : ι ↦ x i ≠ 0)).card
      · congr 2; ext i; simp
      · rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : x i = 0 <;> simp [hi]
    rw [hcard]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable (measurableSet_singleton (0 : ℝ))).compl
  · by_cases hptop : p = ∞
    · subst hptop
      let e : EuclideanSpace ℝ ι →ₗ[ℝ] WithLp ∞ (ι → ℝ) :=
        (WithLp.linearEquiv ∞ ℝ (ι → ℝ)).symm.toLinearMap.comp
          (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
      exact continuous_norm.measurable.comp e.toContinuousLinearMap.measurable
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      have hsum : (fun x : EuclideanSpace ℝ ι ↦ ‖WithLp.toLp p x.ofLp‖) =
          fun x ↦ (∑ i : ι, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) := by
        funext x; exact PiLp.norm_eq_sum hpos (WithLp.toLp p x.ofLp)
      rw [hsum]
      refine Measurable.pow_const (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) (1 / p.toReal)
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.norm).pow_const p.toReal

end PiLpHelpers

section MultivariateGiniDefs

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Multivariate $\ell_p$ Gini index `G_p^W(μ)` induced by a linear whitening matrix selector `W`.
-/
noncomputable def multivariateGiniLpWith (p : ℝ≥0∞) (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (μ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  (∫ xy, ‖WithLp.toLp p ((W (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)).ofLp‖
    ∂(μ.prod μ)) / (2 * lpMahalanobis p (linearWhitenLaw W) μ)

/-- Explicit formula for `multivariateGiniLpWith`. -/
theorem multivariateGiniLpWith_def (p : ℝ≥0∞) (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (μ : Measure (EuclideanSpace ℝ ι)) :
    multivariateGiniLpWith p W μ =
      (∫ xy, ‖WithLp.toLp p ((W (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)).ofLp‖
        ∂(μ.prod μ)) / (2 * lpMahalanobis p (linearWhitenLaw W) μ) := rfl

/-- Non-negativity of `multivariateGiniLpWith`. -/
@[simp] theorem multivariateGiniLpWith_nonneg (p : ℝ≥0∞) (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (μ : Measure (EuclideanSpace ℝ ι)) : 0 ≤ multivariateGiniLpWith p W μ :=
  div_nonneg (integral_nonneg fun _ ↦ piLp_norm_nonneg' p _)
    (mul_nonneg zero_le_two (lpMahalanobis_nonneg p (linearWhitenLaw W) μ))

/-- Random-vector $\ell_p$ Gini index `G_p^W(X)` induced by whitening selector `W` under `P`. -/
noncomputable def multivariateGiniLpVecWith (p : ℝ≥0∞) (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) : ℝ :=
  (∫ ωω, ‖WithLp.toLp p ((W (TauCeti.covMatrix (P.map X))).toEuclideanLin (X ωω.1 - X ωω.2)).ofLp‖
    ∂(P.prod P)) / (2 * lpMahalanobisVec p W P X)

/-- Explicit formula for `multivariateGiniLpVecWith`. -/
theorem multivariateGiniLpVecWith_def (p : ℝ≥0∞) (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) :
    multivariateGiniLpVecWith p W P X =
      (∫ ωω,
          ‖WithLp.toLp p ((W (TauCeti.covMatrix (P.map X))).toEuclideanLin (X ωω.1 - X ωω.2)).ofLp‖
        ∂(P.prod P)) / (2 * lpMahalanobisVec p W P X) := rfl

/-- Non-negativity of `multivariateGiniLpVecWith`. -/
@[simp] theorem multivariateGiniLpVecWith_nonneg (p : ℝ≥0∞) (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) : 0 ≤ multivariateGiniLpVecWith p W P X :=
  div_nonneg (integral_nonneg fun _ ↦ piLp_norm_nonneg' p _)
    (mul_nonneg zero_le_two (lpMahalanobisVec_nonneg p W P X))

/-- Law-invariance bridge:
`multivariateGiniLpVecWith p W P X = multivariateGiniLpWith p W (P.map X)`. -/
theorem multivariateGiniLpVecWith_eq_multivariateGiniLpWith (p : ℝ≥0∞)
    (W : Matrix ι ι ℝ → Matrix ι ι ℝ) {P : Measure Ω} [SigmaFinite P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEMeasurable X P) :
    multivariateGiniLpVecWith p W P X = multivariateGiniLpWith p W (P.map X) := by
  let L := (W (TauCeti.covMatrix (P.map X))).toEuclideanLin.toContinuousLinearMap
  have hg : Measurable (fun xy : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖WithLp.toLp p ((W (TauCeti.covMatrix (P.map X))).toEuclideanLin (xy.1 - xy.2)).ofLp‖) :=
    (measurable_norm_toLp p).comp (L.measurable.comp (measurable_fst.sub measurable_snd))
  have hint : ∫ xy,
      ‖WithLp.toLp p ((W (TauCeti.covMatrix (P.map X))).toEuclideanLin (xy.1 - xy.2)).ofLp‖
        ∂((P.map X).prod (P.map X)) =
      ∫ ωω,
        ‖WithLp.toLp p ((W (TauCeti.covMatrix (P.map X))).toEuclideanLin (X ωω.1 - X ωω.2)).ofLp‖
        ∂(P.prod P) := by
    rw [Measure.map_prod_map_of_aemeasurable P P hX hX,
      integral_map (hX.prodMap hX) hg.aestronglyMeasurable]; rfl
  rw [multivariateGiniLpWith_def, hint, ← lpMahalanobisVec_eq_lpMahalanobis p W hX,
    multivariateGiniLpVecWith_def]

/-- Representation of `multivariateGiniLpWith p W μ` via `linearWhitenLaw W μ`. -/
theorem multivariateGiniLpWith_eq_of_linearWhitenLaw (p : ℝ≥0∞)
    (W : Matrix ι ι ℝ → Matrix ι ι ℝ) {μ : Measure (EuclideanSpace ℝ ι)} [SigmaFinite μ] :
    multivariateGiniLpWith p W μ =
      (∫ uv, ‖WithLp.toLp p (uv.1 - uv.2).ofLp‖
        ∂((linearWhitenLaw W μ).prod (linearWhitenLaw W μ))) /
      (2 * lpMahalanobis p (linearWhitenLaw W) μ) := by
  let L := (W (TauCeti.covMatrix μ)).toEuclideanLin.toContinuousLinearMap
  have hL : (⇑(W (TauCeti.covMatrix μ)).toEuclideanLin :
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = ⇑L := rfl
  have hprod : (linearWhitenLaw W μ).prod (linearWhitenLaw W μ) =
      (μ.prod μ).map (Prod.map L L) := by
    rw [linearWhitenLaw_def, hL]; exact Measure.map_prod_map μ μ L.measurable L.measurable
  have hg : Measurable (fun uv : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖WithLp.toLp p (uv.1 - uv.2).ofLp‖) :=
    (measurable_norm_toLp p).comp (measurable_fst.sub measurable_snd)
  have hint : ∫ xy, ‖WithLp.toLp p (L xy.1 - L xy.2).ofLp‖ ∂(μ.prod μ) =
      ∫ xy, ‖WithLp.toLp p ((W (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)).ofLp‖
        ∂(μ.prod μ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun xy ↦ by
      change ‖WithLp.toLp p (L xy.1 - L xy.2).ofLp‖ = ‖WithLp.toLp p (L (xy.1 - xy.2)).ofLp‖
      rw [← L.map_sub])
  rw [hprod, integral_map (L.measurable.prodMap L.measurable).aemeasurable hg.aestronglyMeasurable,
    multivariateGiniLpWith_def]
  exact congrArg (· / (2 * lpMahalanobis p (linearWhitenLaw W) μ)) hint.symm

/-- Scale invariance of `multivariateGiniLpWith` for any scale-stable matrix selector `W`. -/
theorem IsScaleStableWhitenMap.multivariateGiniLpWith_map_diagonal (p : ℝ≥0∞)
    {W : Matrix ι ι ℝ → Matrix ι ι ℝ} (hW : IsScaleStableWhitenMap W)
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hS : (TauCeti.covMatrix μ).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    multivariateGiniLpWith p W (μ.map (Matrix.diagonal q).toEuclideanLin) =
      multivariateGiniLpWith p W μ := by
  rw [multivariateGiniLpWith_eq_of_linearWhitenLaw, multivariateGiniLpWith_eq_of_linearWhitenLaw,
    hW.isScaleStableProcess μ hμ hS q hq,
    hW.isScaleStableProcess.lpMahalanobis_map_diagonal p hμ hS hq]

/-- Random-vector scale invariance of `multivariateGiniLpVecWith` for any scale-stable `W`. -/
theorem IsScaleStableWhitenMap.multivariateGiniLpVecWith_scale (p : ℝ≥0∞)
    {W : Matrix ι ι ℝ → Matrix ι ι ℝ} (hW : IsScaleStableWhitenMap W)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P)
    (hS : (TauCeti.covMatrix (P.map X)).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    multivariateGiniLpVecWith p W P (fun ω ↦ (Matrix.diagonal q).toEuclideanLin (X ω)) =
      multivariateGiniLpVecWith p W P X := by
  let LQ := (Matrix.diagonal q).toEuclideanLin.toContinuousLinearMap
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hQX : AEMeasurable (fun ω ↦ (Matrix.diagonal q).toEuclideanLin (X ω)) P :=
    LQ.measurable.comp_aemeasurable hXm
  have hmap : P.map (fun ω ↦ (Matrix.diagonal q).toEuclideanLin (X ω)) =
      (P.map X).map (Matrix.diagonal q).toEuclideanLin :=
    (AEMeasurable.map_map_of_aemeasurable LQ.measurable.aemeasurable hXm).symm
  have hXlp : MemLp id 2 (P.map X) := (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX
  rw [multivariateGiniLpVecWith_eq_multivariateGiniLpWith p W hQX, hmap,
    hW.multivariateGiniLpWith_map_diagonal p hXlp hS hq,
    ← multivariateGiniLpVecWith_eq_multivariateGiniLpWith p W hXm]

/-- Canonical ZCA-cor multivariate $\ell_p$ Gini index `G_p(μ)` induced by `Matrix.zcaCorrWhiten`.
-/
noncomputable def multivariateGiniLp (p : ℝ≥0∞) (μ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  multivariateGiniLpWith p Matrix.zcaCorrWhiten μ

/-- Explicit formula for `multivariateGiniLp`. -/
theorem multivariateGiniLp_def (p : ℝ≥0∞) (μ : Measure (EuclideanSpace ℝ ι)) :
    multivariateGiniLp p μ = multivariateGiniLpWith p Matrix.zcaCorrWhiten μ := rfl

/-- Non-negativity of `multivariateGiniLp`. -/
@[simp] theorem multivariateGiniLp_nonneg (p : ℝ≥0∞) (μ : Measure (EuclideanSpace ℝ ι)) :
    0 ≤ multivariateGiniLp p μ := multivariateGiniLpWith_nonneg p Matrix.zcaCorrWhiten μ

/-- Random-vector canonical ZCA-cor multivariate $\ell_p$ Gini index `G_p(X)`. -/
noncomputable def multivariateGiniLpVec (p : ℝ≥0∞) (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ ι) : ℝ := multivariateGiniLpVecWith p Matrix.zcaCorrWhiten P X

/-- Explicit formula for `multivariateGiniLpVec`. -/
theorem multivariateGiniLpVec_def (p : ℝ≥0∞) (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) :
    multivariateGiniLpVec p P X = multivariateGiniLpVecWith p Matrix.zcaCorrWhiten P X := rfl

/-- Non-negativity of `multivariateGiniLpVec`. -/
@[simp] theorem multivariateGiniLpVec_nonneg (p : ℝ≥0∞) (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ ι) : 0 ≤ multivariateGiniLpVec p P X :=
  multivariateGiniLpVecWith_nonneg p Matrix.zcaCorrWhiten P X

/-- Law-invariance bridge: `multivariateGiniLpVec p P X = multivariateGiniLp p (P.map X)`. -/
theorem multivariateGiniLpVec_eq_multivariateGiniLp (p : ℝ≥0∞) {P : Measure Ω} [SigmaFinite P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEMeasurable X P) :
    multivariateGiniLpVec p P X = multivariateGiniLp p (P.map X) :=
  multivariateGiniLpVecWith_eq_multivariateGiniLpWith p Matrix.zcaCorrWhiten hX

/-- Specializing `multivariateGiniLpWith` to `zcaCorrWhitenWith Matrix.posDefInvSqrt`
recovers `multivariateGiniLp`. -/
theorem multivariateGiniLpWith_zcaCorrWhitenWith_posDefInvSqrt (p : ℝ≥0∞)
    (μ : Measure (EuclideanSpace ℝ ι)) :
    multivariateGiniLpWith p (zcaCorrWhitenWith Matrix.posDefInvSqrt) μ =
      multivariateGiniLp p μ := by
  rw [zcaCorrWhitenWith_posDefInvSqrt, multivariateGiniLp_def]

/-- Scale invariance of `multivariateGiniLpWith p (zcaCorrWhitenWith R)` for every root
selector `R`. -/
theorem multivariateGiniLpWith_zcaCorrWhitenWith_scale (p : ℝ≥0∞)
    (R : Matrix ι ι ℝ → Matrix ι ι ℝ) {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hS : (TauCeti.covMatrix μ).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    multivariateGiniLpWith p (zcaCorrWhitenWith R)
        (μ.map (Matrix.diagonal q).toEuclideanLin) =
      multivariateGiniLpWith p (zcaCorrWhitenWith R) μ :=
  (isScaleStableWhitenMap_zcaCorrWhitenWith R).multivariateGiniLpWith_map_diagonal p hμ hS hq

/-- Random-vector scale invariance of `multivariateGiniLpVecWith p (zcaCorrWhitenWith R)`. -/
theorem multivariateGiniLpVecWith_zcaCorrWhitenWith_scale (p : ℝ≥0∞)
    (R : Matrix ι ι ℝ → Matrix ι ι ℝ) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P)
    (hS : (TauCeti.covMatrix (P.map X)).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    multivariateGiniLpVecWith p (zcaCorrWhitenWith R) P
        (fun ω ↦ (Matrix.diagonal q).toEuclideanLin (X ω)) =
      multivariateGiniLpVecWith p (zcaCorrWhitenWith R) P X :=
  (isScaleStableWhitenMap_zcaCorrWhitenWith R).multivariateGiniLpVecWith_scale p hX hS hq

/-- Scale invariance of `multivariateGiniLp p`. -/
theorem multivariateGiniLp_scale (p : ℝ≥0∞) {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hS : (TauCeti.covMatrix μ).PosDef)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    multivariateGiniLp p (μ.map (Matrix.diagonal q).toEuclideanLin) = multivariateGiniLp p μ :=
  isScaleStableWhitenMap_zcaCorrWhiten.multivariateGiniLpWith_map_diagonal p hμ hS hq

/-- Random-vector scale invariance of `multivariateGiniLpVec p`. -/
theorem multivariateGiniLpVec_scale (p : ℝ≥0∞) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P)
    (hS : (TauCeti.covMatrix (P.map X)).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    multivariateGiniLpVec p P (fun ω ↦ (Matrix.diagonal q).toEuclideanLin (X ω)) =
      multivariateGiniLpVec p P X :=
  isScaleStableWhitenMap_zcaCorrWhiten.multivariateGiniLpVecWith_scale p hX hS hq

/-- Canonical $\ell_1$ ZCA-cor multivariate Gini index `G_1(μ)` (Definition 4). -/
noncomputable def multivariateGiniOne (μ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  (∫ xy, ∑ i : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|
    ∂(μ.prod μ)) /
  (2 * ∑ i : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i|)

/-- Explicit formula for `multivariateGiniOne`. -/
theorem multivariateGiniOne_def (μ : Measure (EuclideanSpace ℝ ι)) :
    multivariateGiniOne μ =
      (∫ xy, ∑ i : ι,
          |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|
        ∂(μ.prod μ)) /
      (2 * ∑ i : ι,
        |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i|) := rfl

/-- Non-negativity of `multivariateGiniOne`. -/
@[simp] theorem multivariateGiniOne_nonneg (μ : Measure (EuclideanSpace ℝ ι)) :
    0 ≤ multivariateGiniOne μ :=
  div_nonneg (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Random-vector $\ell_1$ ZCA-cor multivariate Gini index `G_1(X)` under `P`. -/
noncomputable def multivariateGiniOneVec (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) : ℝ :=
  (∫ ωω, ∑ i : ι,
      |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin (X ωω.1 - X ωω.2)) i|
    ∂(P.prod P)) /
  (2 * ∑ i : ι,
    |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin (∫ ω, X ω ∂P)) i|)

/-- Explicit formula for `multivariateGiniOneVec`. -/
theorem multivariateGiniOneVec_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) :
    multivariateGiniOneVec P X =
      (∫ ωω, ∑ i : ι,
          |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin
            (X ωω.1 - X ωω.2)) i|
        ∂(P.prod P)) /
      (2 * ∑ i : ι,
        |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin (∫ ω, X ω ∂P)) i|) :=
  rfl

/-- Non-negativity of `multivariateGiniOneVec`. -/
@[simp] theorem multivariateGiniOneVec_nonneg (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) :
    0 ≤ multivariateGiniOneVec P X :=
  div_nonneg (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Law-invariance bridge: `multivariateGiniOneVec P X = multivariateGiniOne (P.map X)`. -/
theorem multivariateGiniOneVec_eq_multivariateGiniOne {P : Measure Ω} [SigmaFinite P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEMeasurable X P) :
    multivariateGiniOneVec P X = multivariateGiniOne (P.map X) := by
  let L := (Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin.toContinuousLinearMap
  have hm : Measurable (fun xy : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ∑ i : ι,
      |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin (xy.1 - xy.2)) i|) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp
        (L.measurable.comp (measurable_fst.sub measurable_snd))).norm
  have hint : ∫ xy, ∑ i : ι,
      |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin (xy.1 - xy.2)) i|
        ∂((P.map X).prod (P.map X)) =
      ∫ ωω, ∑ i : ι,
        |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin (X ωω.1 - X ωω.2)) i|
        ∂(P.prod P) := by
    rw [Measure.map_prod_map_of_aemeasurable P P hX hX,
      integral_map (hX.prodMap hX) hm.aestronglyMeasurable]; rfl
  have hmean : ∫ x, x ∂(P.map X) = ∫ ω, X ω ∂P := integral_map hX aestronglyMeasurable_id
  rw [multivariateGiniOne_def, hint, hmean, multivariateGiniOneVec_def]

/-- For `[IsProbabilityMeasure μ]` and `MemLp id 2 μ`,
`multivariateGiniOne μ = multivariateGiniLp 1 μ`. -/
theorem multivariateGiniOne_eq_multivariateGiniLp_one {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    multivariateGiniOne μ = multivariateGiniLp 1 μ := by
  have hnum : (∫ xy, ∑ i : ι,
        |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|
      ∂(μ.prod μ)) =
      ∫ xy, ‖WithLp.toLp 1
          ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)).ofLp‖
        ∂(μ.prod μ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun xy ↦ by
      dsimp only; rw [PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs])
  rw [multivariateGiniOne_def, hnum, ← lpMahalanobis_one_linearWhitenLaw Matrix.zcaCorrWhiten hμ,
    ← multivariateGiniLpWith_def, ← multivariateGiniLp_def]

/-- Random-vector counterpart: `multivariateGiniOneVec P X = multivariateGiniLpVec 1 P X`. -/
theorem multivariateGiniOneVec_eq_multivariateGiniLpVec_one {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) :
    multivariateGiniOneVec P X = multivariateGiniLpVec 1 P X := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hXlp : MemLp id 2 (P.map X) := (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX
  rw [multivariateGiniOneVec_eq_multivariateGiniOne hXm,
    multivariateGiniOne_eq_multivariateGiniLp_one hXlp,
    ← multivariateGiniLpVec_eq_multivariateGiniLp 1 hXm]

/-- Integrability of `xy ↦ ‖WithLp.toLp p ((W (covMatrix μ)) (xy.1 - xy.2)).ofLp‖` on `μ.prod μ`
for `1 ≤ p` and `MemLp id 2 μ`. -/
theorem integrable_prod_norm_whitened_sub {p : ℝ≥0∞} (hp : 1 ≤ p)
    (W : Matrix ι ι ℝ → Matrix ι ι ℝ) {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    Integrable (fun xy : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖WithLp.toLp p ((W (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)).ofLp‖)
      (μ.prod μ) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let L : EuclideanSpace ℝ ι →L[ℝ] WithLp p (ι → ℝ) :=
    ((WithLp.linearEquiv p ℝ (ι → ℝ)).symm.toLinearMap.comp
      ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap.comp
        (W (TauCeti.covMatrix μ)).toEuclideanLin)).toContinuousLinearMap
  have hint := L.integrable_comp (hμ.integrable one_le_two)
  have h₁ :=
    ((measurePreserving_fst (μ := μ) (ν := μ)).integrable_comp hint.aestronglyMeasurable).mpr hint
  have h₂ :=
    ((measurePreserving_snd (μ := μ) (ν := μ)).integrable_comp hint.aestronglyMeasurable).mpr hint
  exact (h₁.sub h₂).norm.congr (Filter.Eventually.of_forall fun xy ↦ by
    change ‖L xy.1 - L xy.2‖ = _; rw [← map_sub]; rfl)

/-- Coordinatewise integrability of `xy ↦ |((W (covMatrix μ)) (xy.1 - xy.2)) i|` on `μ.prod μ`. -/
theorem integrable_prod_abs_whitened_sub (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (i : ι) :
    Integrable (fun xy : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      |((W (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|) (μ.prod μ) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (W (TauCeti.covMatrix μ)).toEuclideanLin.toContinuousLinearMap
  have hint := L.integrable_comp (hμ.integrable one_le_two)
  have h₁ :=
    ((measurePreserving_fst (μ := μ) (ν := μ)).integrable_comp hint.aestronglyMeasurable).mpr hint
  have h₂ :=
    ((measurePreserving_snd (μ := μ) (ν := μ)).integrable_comp hint.aestronglyMeasurable).mpr hint
  exact (h₁.sub h₂).norm.congr (Filter.Eventually.of_forall fun xy ↦ by
    change |L xy.1 - L xy.2| = _; rw [← map_sub]; rfl)

/-- Coordinatewise integrability of `xy ↦ |((zcaCorrWhiten (covMatrix μ)) (xy.1 - xy.2)) i|`. -/
theorem integrable_prod_abs_zcaCorrWhiten_sub {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (i : ι) :
    Integrable (fun xy : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|)
      (μ.prod μ) := integrable_prod_abs_whitened_sub Matrix.zcaCorrWhiten hμ i

/-- Integrability of `xy ↦ ∑ i, |((zcaCorrWhiten (covMatrix μ)) (xy.1 - xy.2)) i|` on `μ.prod μ`. -/
theorem integrable_prod_sum_abs_zcaCorrWhiten_sub {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    Integrable (fun xy : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ∑ i : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|)
      (μ.prod μ) :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_prod_abs_zcaCorrWhiten_sub hμ i

end MultivariateGiniDefs

/-! ### 3. Whitened component laws and convex-combination decomposition -/

section WhitenedDecomposition

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Marginal law of the `i`-th coordinate of `linearWhitenLaw Matrix.zcaCorrWhiten μ`. -/
noncomputable def whitenedComponentLaw (μ : Measure (EuclideanSpace ℝ ι)) (i : ι) : Measure ℝ :=
  (linearWhitenLaw Matrix.zcaCorrWhiten μ).map (fun y : EuclideanSpace ℝ ι ↦ y i)

/-- Explicit formula for `whitenedComponentLaw`. -/
theorem whitenedComponentLaw_def (μ : Measure (EuclideanSpace ℝ ι)) (i : ι) :
    whitenedComponentLaw μ i =
      (linearWhitenLaw Matrix.zcaCorrWhiten μ).map (fun y : EuclideanSpace ℝ ι ↦ y i) := rfl

/-- Pushforward representation `(N_i)_# μ` (lines 620–622). -/
theorem whitenedComponentLaw_eq_map (μ : Measure (EuclideanSpace ℝ ι)) (i : ι) :
    whitenedComponentLaw μ i = μ.map (fun x : EuclideanSpace ℝ ι ↦
      ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin x) i) := by
  let L := (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin.toContinuousLinearMap
  have hpi : Measurable (fun y : EuclideanSpace ℝ ι ↦ y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).measurable
  have hL : (⇑(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin :
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = ⇑L := rfl
  rw [whitenedComponentLaw_def, linearWhitenLaw_def, hL, Measure.map_map hpi L.measurable]; rfl

/-- Law of the `i`-th coordinate of `linearWhitenVec Matrix.zcaCorrWhiten P X` under `P`. -/
theorem map_linearWhitenVec_eval {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hX : AEMeasurable X P) (i : ι) :
    P.map (fun ω ↦ linearWhitenVec Matrix.zcaCorrWhiten P X ω i) =
      whitenedComponentLaw (P.map X) i := by
  let L := (Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin.toContinuousLinearMap
  have hpi : Measurable (fun y : EuclideanSpace ℝ ι ↦ y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).measurable
  have hY : AEMeasurable (linearWhitenVec Matrix.zcaCorrWhiten P X) P :=
    linearWhitenVec_def Matrix.zcaCorrWhiten P X ▸ L.measurable.comp_aemeasurable hX
  rw [whitenedComponentLaw_def, ← map_linearWhitenVec Matrix.zcaCorrWhiten hX,
    AEMeasurable.map_map_of_aemeasurable hpi.aemeasurable hY]; rfl

/-- Univariate Gini index of `(linearWhitenVec Matrix.zcaCorrWhiten P X)_i` equals
`univariateGini (whitenedComponentLaw (P.map X) i)`. -/
theorem univariateGiniVec_linearWhitenVec_eval {P : Measure Ω} [SigmaFinite P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEMeasurable X P) (i : ι) :
    univariateGiniVec P (fun ω ↦ linearWhitenVec Matrix.zcaCorrWhiten P X ω i) =
      univariateGini (whitenedComponentLaw (P.map X) i) := by
  let L := (Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin.toContinuousLinearMap
  have hYi : AEMeasurable (fun ω ↦ linearWhitenVec Matrix.zcaCorrWhiten P X ω i) P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp L.measurable).comp_aemeasurable hX
  rw [univariateGiniVec_eq_univariateGini hYi, map_linearWhitenVec_eval hX i]

/-- `whitenedComponentLaw μ i` is a Borel probability measure when `μ` is. -/
instance isProbabilityMeasure_whitenedComponentLaw (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (i : ι) : IsProbabilityMeasure (whitenedComponentLaw μ i) := by
  rw [whitenedComponentLaw_def]; infer_instance

/-- `whitenedComponentLaw μ i` has finite second moment (`MemLp id 2`) whenever `μ` does. -/
theorem memLp_two_whitenedComponentLaw {μ : Measure (EuclideanSpace ℝ ι)} (hμ : MemLp id 2 μ)
    (i : ι) : MemLp id 2 (whitenedComponentLaw μ i) := by
  have hpi : Measurable (fun y : EuclideanSpace ℝ ι ↦ y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).measurable
  rw [whitenedComponentLaw_def]
  exact (memLp_map_measure_iff aestronglyMeasurable_id hpi.aemeasurable).mpr
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
      (memLp_two_linearWhitenLaw Matrix.zcaCorrWhiten hμ))

/-- Mean of `whitenedComponentLaw μ i`: `∫ u, u ∂(whitenedComponentLaw μ i) = (W_μ^{ZCA} m)_i`. -/
theorem integral_id_whitenedComponentLaw {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (i : ι) :
    ∫ u, u ∂(whitenedComponentLaw μ i) =
      ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i := by
  let ν := linearWhitenLaw Matrix.zcaCorrWhiten μ
  have hpi : Measurable (fun y : EuclideanSpace ℝ ι ↦ y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).measurable
  have hν : Integrable id ν :=
    (memLp_two_linearWhitenLaw Matrix.zcaCorrWhiten hμ).integrable one_le_two
  have hmap : ∫ u, u ∂(ν.map (fun y : EuclideanSpace ℝ ι ↦ y i)) = ∫ y, y i ∂ν :=
    integral_map hpi.aemeasurable aestronglyMeasurable_id
  rw [whitenedComponentLaw_def, hmap]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hν).trans
    (congrArg (fun v : EuclideanSpace ℝ ι ↦ v i)
      (integral_linearWhitenLaw Matrix.zcaCorrWhiten (hμ.integrable one_le_two)))

/-- Every `whitenedComponentLaw μ i` has unit variance when `covMatrix μ` is positive definite. -/
theorem variance_id_whitenedComponentLaw {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hS : (TauCeti.covMatrix μ).PosDef) (i : ι) :
    Var[id; whitenedComponentLaw μ i] = 1 := by
  let ν := linearWhitenLaw Matrix.zcaCorrWhiten μ
  have hm : AEMeasurable (fun y : EuclideanSpace ℝ ι ↦ y i) ν :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.aemeasurable
  rw [whitenedComponentLaw_def, variance_id_map hm, ← covariance_self hm,
    ← TauCeti.covMatrix_apply, (isWhiteningProcess_zcaCorrWhiten μ hμ hS).2.2,
    Matrix.one_apply_eq]

/-- Change-of-variables numerator identity (lines 620–627). -/
theorem integral_prod_abs_sub_whitenedComponentLaw {μ : Measure (EuclideanSpace ℝ ι)}
    [SigmaFinite μ] (i : ι) :
    ∫ u, |u.1 - u.2| ∂((whitenedComponentLaw μ i).prod (whitenedComponentLaw μ i)) =
      ∫ xy, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|
        ∂(μ.prod μ) := by
  let L := (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin.toContinuousLinearMap
  let Ni : EuclideanSpace ℝ ι → ℝ := fun x ↦
    ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin x) i
  have hNi : Measurable Ni := (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp L.measurable
  rw [whitenedComponentLaw_eq_map, Measure.map_prod_map μ μ hNi hNi,
    integral_map (hNi.prodMap hNi).aemeasurable (by fun_prop)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun xy ↦ by
    dsimp only [Prod.map, Ni]; rw [map_sub, PiLp.sub_apply])

/-- Unconditional numerator sum identity across all whitened component laws. -/
theorem integral_prod_sum_abs_zcaCorrWhiten_sub {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    ∫ xy, ∑ i : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|
        ∂(μ.prod μ) =
      ∑ i : ι, ∫ u, |u.1 - u.2| ∂((whitenedComponentLaw μ i).prod (whitenedComponentLaw μ i)) := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_prod_abs_zcaCorrWhiten_sub hμ i]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_prod_abs_sub_whitenedComponentLaw i).symm

/-- Coordinatewise strict positivity of expected whitened pairwise absolute difference. -/
theorem integral_prod_abs_zcaCorrWhiten_sub_pos {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hS : (TauCeti.covMatrix μ).PosDef) (i : ι) :
    0 < ∫ xy, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|
      ∂(μ.prod μ) := by
  rw [← integral_prod_abs_sub_whitenedComponentLaw]
  refine integral_prod_abs_sub_pos_of_variance_pos (memLp_two_whitenedComponentLaw hμ i) ?_
  rw [variance_id_whitenedComponentLaw hμ hS i]; exact one_pos

/-- Coordinatewise `√2` upper bound on expected whitened pairwise absolute difference. -/
theorem integral_prod_abs_zcaCorrWhiten_sub_le_sqrt_two {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hS : (TauCeti.covMatrix μ).PosDef) (i : ι) :
    ∫ xy, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|
        ∂(μ.prod μ) ≤ Real.sqrt 2 := by
  rw [← integral_prod_abs_sub_whitenedComponentLaw]
  have h := integral_prod_abs_sub_le_sqrt_two_mul_variance (memLp_two_whitenedComponentLaw hμ i)
  rwa [variance_id_whitenedComponentLaw hμ hS i, mul_one] at h

/-- Strict positivity of the $\ell_1$ Gini numerator on non-empty `ι` under `PosDef` covariance. -/
theorem integral_prod_sum_abs_zcaCorrWhiten_sub_pos [Nonempty ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hS : (TauCeti.covMatrix μ).PosDef) :
    0 < ∫ xy, ∑ i : ι,
      |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|
      ∂(μ.prod μ) := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_prod_abs_zcaCorrWhiten_sub hμ i]
  exact Finset.sum_pos (fun i _ ↦ integral_prod_abs_zcaCorrWhiten_sub_pos hμ hS i)
    Finset.univ_nonempty

/-- Upper bound `card(ι) * √2` on the $\ell_1$ Gini numerator when `covMatrix μ` is `PosDef`. -/
theorem integral_prod_sum_abs_zcaCorrWhiten_sub_le_card_mul_sqrt_two
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hS : (TauCeti.covMatrix μ).PosDef) :
    ∫ xy, ∑ i : ι,
        |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|
        ∂(μ.prod μ) ≤ (Fintype.card ι : ℝ) * Real.sqrt 2 := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_prod_abs_zcaCorrWhiten_sub hμ i]
  refine (Finset.sum_le_sum fun i _ ↦
    integral_prod_abs_zcaCorrWhiten_sub_le_sqrt_two hμ hS i).trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul]

/-- **Theorem 4 Part 1 — Convex-Combination Decomposition (law form)**:
when every whitened mean coordinate `m_i^* = (W_μ^{ZCA}(∫ x dμ))_i` is non-zero (`ι` non-empty),
the weights `|m_i^*| / ∑_j |m_j^*|` are non-negative, sum to `1`, and decompose
`multivariateGiniOne μ` as the convex combination of `univariateGini (whitenedComponentLaw μ i)`.
-/
theorem multivariateGiniOne_eq_convex_combination [Nonempty ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hmStar : ∀ i : ι,
      ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i ≠ 0) :
    (∀ i : ι,
      0 ≤ |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i| /
        ∑ j : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) j|) ∧
    (∑ i : ι,
      |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i| /
        ∑ j : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) j| =
      1) ∧
    multivariateGiniOne μ =
      ∑ i : ι,
        (|((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i| /
          ∑ j : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) j|) *
        univariateGini (whitenedComponentLaw μ i) := by
  let mStar := (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)
  have hsum_pos : 0 < ∑ j : ι, |mStar j| :=
    Finset.sum_pos (fun j _ ↦ abs_pos.mpr (hmStar j)) Finset.univ_nonempty
  refine ⟨fun i ↦ div_nonneg (abs_nonneg _) hsum_pos.le,
    by rw [← Finset.sum_div, div_self hsum_pos.ne'], ?_⟩
  rw [multivariateGiniOne_def, integral_prod_sum_abs_zcaCorrWhiten_sub hμ]
  change (∑ i : ι, ∫ u, |u.1 - u.2| ∂((whitenedComponentLaw μ i).prod (whitenedComponentLaw μ i))) /
      (2 * ∑ j : ι, |mStar j|) = _
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmi : |mStar i| ≠ 0 := abs_ne_zero.mpr (hmStar i)
  have hS_ne : ∑ j : ι, |mStar j| ≠ 0 := hsum_pos.ne'
  rw [univariateGini_def, integral_id_whitenedComponentLaw hμ i]
  change (∫ u, |u.1 - u.2| ∂((whitenedComponentLaw μ i).prod (whitenedComponentLaw μ i))) /
      (2 * ∑ j : ι, |mStar j|) = (|mStar i| / ∑ j : ι, |mStar j|) *
    ((∫ u, |u.1 - u.2| ∂((whitenedComponentLaw μ i).prod (whitenedComponentLaw μ i))) /
      (2 * |mStar i|))
  field_simp

/-- **Theorem 4 Part 1 — Convex-Combination Decomposition (random-vector form)**. -/
theorem multivariateGiniOneVec_eq_convex_combination [Nonempty ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P)
    (hmStar : ∀ i : ι,
      ((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin (∫ ω, X ω ∂P)) i ≠ 0) :
    (∀ i : ι,
      0 ≤ |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin (∫ ω, X ω ∂P)) i| /
        ∑ j : ι,
          |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin (∫ ω, X ω ∂P)) j|) ∧
    (∑ i : ι,
      |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin (∫ ω, X ω ∂P)) i| /
        ∑ j : ι,
          |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin (∫ ω, X ω ∂P)) j| =
      1) ∧
    multivariateGiniOneVec P X =
      ∑ i : ι,
        (|((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin (∫ ω, X ω ∂P)) i| /
          ∑ j : ι,
            |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin
              (∫ ω, X ω ∂P)) j|) *
        univariateGiniVec P (fun ω ↦ linearWhitenVec Matrix.zcaCorrWhiten P X ω i) := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hXlp : MemLp id 2 (P.map X) := (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX
  have hint : ∫ x, x ∂(P.map X) = ∫ ω, X ω ∂P := integral_map hXm aestronglyMeasurable_id
  have hmStar' : ∀ i : ι,
      ((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin
        (∫ x, x ∂(P.map X))) i ≠ 0 := by simpa only [hint] using hmStar
  rcases multivariateGiniOne_eq_convex_combination hXlp hmStar' with ⟨hnn, hsum, hdec⟩
  simp only [hint] at hnn hsum hdec
  refine ⟨hnn, hsum, ?_⟩
  rw [multivariateGiniOneVec_eq_multivariateGiniOne hXm, hdec]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [univariateGiniVec_linearWhitenVec_eval hXm i]

private lemma multivariateGiniOne_sub_convex_combination_eq {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hS : (TauCeti.covMatrix μ).PosDef)
    (hm : ∫ x, x ∂μ ≠ 0) {g : ι → ℝ}
    (hg : ∀ i : ι,
      ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i ≠ 0 →
        g i = univariateGini (whitenedComponentLaw μ i)) :
    multivariateGiniOne μ -
      ∑ i : ι,
        (|((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i| /
          ∑ j : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) j|) *
        g i =
      (∑ i : ι,
        if ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i = 0 then
          ∫ u, |u.1 - u.2| ∂((whitenedComponentLaw μ i).prod (whitenedComponentLaw μ i))
        else 0) /
      (2 * ∑ j : ι,
        |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) j|) := by
  let mStar := (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)
  have hSpos : 0 < ∑ j : ι, |mStar j| := by
    have hpos := (lpMahalanobis_linearWhitenLaw_pos_iff le_rfl Matrix.zcaCorrWhiten hμ hS
      hS.zcaCorrWhiten_spec.1).mpr hm
    rwa [lpMahalanobis_one_linearWhitenLaw Matrix.zcaCorrWhiten hμ] at hpos
  have hterm : ∀ i : ι, (|mStar i| / ∑ j : ι, |mStar j|) * g i =
      (if mStar i = 0 then 0 else
        ∫ u, |u.1 - u.2| ∂((whitenedComponentLaw μ i).prod (whitenedComponentLaw μ i))) /
      (2 * ∑ j : ι, |mStar j|) := fun i ↦ by
    by_cases hi : mStar i = 0
    · simp [hi]
    · have hmi : |mStar i| ≠ 0 := abs_ne_zero.mpr hi
      have hS_ne : ∑ j : ι, |mStar j| ≠ 0 := hSpos.ne'
      simp only [hi, ↓reduceIte, hg i hi, univariateGini_def, integral_id_whitenedComponentLaw hμ i]
      change (|mStar i| / ∑ j : ι, |mStar j|) *
        ((∫ u, |u.1 - u.2| ∂((whitenedComponentLaw μ i).prod (whitenedComponentLaw μ i))) /
          (2 * |mStar i|)) = _
      field_simp
  rw [multivariateGiniOne_def, integral_prod_sum_abs_zcaCorrWhiten_sub hμ]
  change (∑ i : ι, ∫ u, |u.1 - u.2| ∂((whitenedComponentLaw μ i).prod (whitenedComponentLaw μ i))) /
      (2 * ∑ j : ι, |mStar j|) - ∑ i : ι, (|mStar i| / ∑ j : ι, |mStar j|) * g i =
    (∑ i : ι, if mStar i = 0 then
        ∫ u, |u.1 - u.2| ∂((whitenedComponentLaw μ i).prod (whitenedComponentLaw μ i))
      else 0) / (2 * ∑ j : ι, |mStar j|)
  simp_rw [hterm, ← Finset.sum_div, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : mStar i = 0 <;> simp only [hi, ↓reduceIte, sub_zero, sub_self]

/-- **Convention-independent `iff` characterization of `\label{eq:ginidec}`**: for positive-definite
`covMatrix μ` and `∫ x, x ∂μ ≠ 0`, there exists `g : ι → ℝ` agreeing with
`univariateGini (whitenedComponentLaw μ i)` where `m_i^* ≠ 0` satisfying `\label{eq:ginidec}` iff
`∀ i, m_i^* ≠ 0`. -/
theorem exists_convex_combination_eq_multivariateGiniOne_iff {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hS : (TauCeti.covMatrix μ).PosDef)
    (hm : ∫ x, x ∂μ ≠ 0) :
    (∃ g : ι → ℝ,
      (∀ i : ι,
        ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i ≠ 0 →
          g i = univariateGini (whitenedComponentLaw μ i)) ∧
      multivariateGiniOne μ =
        ∑ i : ι,
          (|((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i| /
            ∑ j : ι,
              |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) j|) *
          g i) ↔
      ∀ i : ι, ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i ≠ 0 := by
  let mStar := (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)
  have hSpos : 0 < ∑ j : ι, |mStar j| := by
    have hpos := (lpMahalanobis_linearWhitenLaw_pos_iff le_rfl Matrix.zcaCorrWhiten hμ hS
      hS.zcaCorrWhiten_spec.1).mpr hm
    rwa [lpMahalanobis_one_linearWhitenLaw Matrix.zcaCorrWhiten hμ] at hpos
  constructor
  · rintro ⟨g, hg, heq⟩ i hi
    have hdiff := multivariateGiniOne_sub_convex_combination_eq hμ hS hm hg
    rw [sub_eq_zero.mpr heq, eq_comm, div_eq_zero_iff, or_iff_left (mul_pos two_pos hSpos).ne',
      Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
        split_ifs <;> [exact integral_nonneg fun _ ↦ abs_nonneg _; exact le_rfl]] at hdiff
    have hi0 := hdiff i (Finset.mem_univ i)
    simp only [show ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i = 0
      from hi, ↓reduceIte, integral_prod_abs_sub_whitenedComponentLaw] at hi0
    exact (integral_prod_abs_zcaCorrWhiten_sub_pos hμ hS i).ne' hi0
  · intro hall
    have hne : Nonempty ι := by
      by_contra h_emp; rw [not_nonempty_iff] at h_emp; exact hm (Subsingleton.elim _ _)
    exact ⟨fun i ↦ univariateGini (whitenedComponentLaw μ i), fun _ _ ↦ rfl,
      (multivariateGiniOne_eq_convex_combination hμ hall).2.2⟩

/-- **Sharp `iff` characterization of `\label{eq:ginidec}`** under `PosDef` covariance and
`∫ x, x ∂μ ≠ 0`. -/
theorem multivariateGiniOne_eq_convex_combination_iff {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hS : (TauCeti.covMatrix μ).PosDef)
    (hm : ∫ x, x ∂μ ≠ 0) :
    multivariateGiniOne μ =
      ∑ i : ι,
        (|((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i| /
          ∑ j : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) j|) *
        univariateGini (whitenedComponentLaw μ i) ↔
      ∀ i : ι, ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i ≠ 0 := by
  refine ⟨fun heq ↦ (exists_convex_combination_eq_multivariateGiniOne_iff hμ hS hm).mp
    ⟨_, fun _ _ ↦ rfl, heq⟩, fun hall ↦ ?_⟩
  have hne : Nonempty ι := by
    by_contra h_emp; rw [not_nonempty_iff] at h_emp; exact hm (Subsingleton.elim _ _)
  exact (multivariateGiniOne_eq_convex_combination hμ hall).2.2

end WhitenedDecomposition

/-! ### 4. Strictly positive counterexample when a whitened mean coordinate vanishes -/

section DecompZeroWhitenedMeanCounterexample

/-- Pairwise ZCA-cor absolute-difference integral is translation invariant. -/
theorem integral_prod_abs_zcaCorrWhiten_sub_map_add_const
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (c : EuclideanSpace ℝ ι) (i : ι) :
    ∫ xy, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map (· + c)))).toEuclideanLin
        (xy.1 - xy.2)) i| ∂((μ.map (· + c)).prod (μ.map (· + c))) =
      ∫ xy, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|
        ∂(μ.prod μ) := by
  let L := (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin.toContinuousLinearMap
  have hcont : Continuous (fun xy : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (L.continuous.comp (continuous_fst.sub continuous_snd))).abs
  rw [covMatrix_map_add_const hμ c,
    Measure.map_prod_map μ μ (measurable_add_const c) (measurable_add_const c),
    integral_map ((measurable_add_const c).prodMap (measurable_add_const c)).aemeasurable
      hcont.measurable.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun xy ↦ by
    dsimp only [Prod.map]; rw [add_sub_add_right_eq_sub])

/-- Translated 4-atom law `posCorrFourPointLaw.map (· + (1/4, 1/2))` on `ℝ²`: strictly positive
support, mean `(3/4, 1)`, positive-definite covariance, and whitened mean `(0, 5/2)`. -/
noncomputable def decompZeroWhitenedMeanLaw : Measure (EuclideanSpace ℝ (Fin 2)) :=
  posCorrFourPointLaw.map (fun x ↦ x + WithLp.toLp 2 ![1 / 4, 1 / 2])

/-- Explicit definition of `decompZeroWhitenedMeanLaw`. -/
theorem decompZeroWhitenedMeanLaw_def :
    decompZeroWhitenedMeanLaw =
      posCorrFourPointLaw.map (fun x ↦ x + WithLp.toLp 2 ![1 / 4, 1 / 2]) := rfl

/-- `decompZeroWhitenedMeanLaw` is a Borel probability measure on `ℝ²`. -/
instance isProbabilityMeasure_decompZeroWhitenedMeanLaw :
    IsProbabilityMeasure decompZeroWhitenedMeanLaw := by
  rw [decompZeroWhitenedMeanLaw_def]; infer_instance

/-- `decompZeroWhitenedMeanLaw` has finite second moment (`MemLp id 2`). -/
theorem memLp_two_id_decompZeroWhitenedMeanLaw : MemLp id 2 decompZeroWhitenedMeanLaw := by
  rw [decompZeroWhitenedMeanLaw_def]
  exact memLp_two_map_add_const memLp_two_id_posCorrFourPointLaw _

/-- `decompZeroWhitenedMeanLaw` is almost surely supported in `(0, ∞)²`. -/
theorem ae_pos_decompZeroWhitenedMeanLaw : ∀ᵐ x ∂decompZeroWhitenedMeanLaw, ∀ i, 0 < x i := by
  have hmset : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 < y i} := by
    have heq : {y : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 < y i} =
        ⋂ i : Fin 2, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioi 0 := by ext y; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).measurable measurableSet_Ioi
  rw [decompZeroWhitenedMeanLaw_def, ae_map_iff (measurable_add_const _).aemeasurable hmset]
  refine ae_nonneg_posCorrFourPointLaw.mono fun x hx i ↦ ?_
  fin_cases i
  · have h0 := hx 0; simp at h0 ⊢; linarith
  · have h1 := hx 1; simp at h1 ⊢; linarith

/-- `decompZeroWhitenedMeanLaw` is almost surely non-negative. -/
theorem ae_nonneg_decompZeroWhitenedMeanLaw : ∀ᵐ x ∂decompZeroWhitenedMeanLaw, ∀ i, 0 ≤ x i :=
  ae_pos_decompZeroWhitenedMeanLaw.mono fun _ hx i ↦ (hx i).le

/-- Exact mean of `decompZeroWhitenedMeanLaw`: `(3 / 4, 1)`. -/
@[simp, grind =] theorem integral_id_decompZeroWhitenedMeanLaw :
    ∫ x, x ∂decompZeroWhitenedMeanLaw = WithLp.toLp 2 ![3 / 4, 1] := by
  rw [decompZeroWhitenedMeanLaw_def,
    integral_map_add_const (memLp_two_id_posCorrFourPointLaw.integrable one_le_two),
    integral_id_posCorrFourPointLaw]
  ext i; fin_cases i <;> norm_num

/-- Exact covariance matrix of `decompZeroWhitenedMeanLaw`. -/
@[simp, grind =] theorem covMatrix_decompZeroWhitenedMeanLaw :
    TauCeti.covMatrix decompZeroWhitenedMeanLaw =
      Matrix.of ![![1 / 4, 6 / 25], ![6 / 25, 1 / 4]] := by
  rw [decompZeroWhitenedMeanLaw_def, covMatrix_map_add_const memLp_two_id_posCorrFourPointLaw,
    covMatrix_posCorrFourPointLaw]

/-- Positive definiteness of `covMatrix decompZeroWhitenedMeanLaw`. -/
theorem posDef_covMatrix_decompZeroWhitenedMeanLaw :
    (TauCeti.covMatrix decompZeroWhitenedMeanLaw).PosDef := by
  rw [decompZeroWhitenedMeanLaw_def, covMatrix_map_add_const memLp_two_id_posCorrFourPointLaw]
  exact posDef_covMatrix_posCorrFourPointLaw

/-- Exact ZCA-cor whitened mean of `decompZeroWhitenedMeanLaw`: `(0, 5 / 2)`. -/
theorem zcaCorrWhiten_integral_id_decompZeroWhitenedMeanLaw :
    (Matrix.zcaCorrWhiten (TauCeti.covMatrix decompZeroWhitenedMeanLaw)).toEuclideanLin
        (∫ x, x ∂decompZeroWhitenedMeanLaw) = WithLp.toLp 2 ![0, 5 / 2] := by
  have hW : Matrix.zcaCorrWhiten (TauCeti.covMatrix decompZeroWhitenedMeanLaw) =
      Matrix.of ![![40 / 7, -(30 / 7)], ![-(30 / 7), 40 / 7]] := by
    rw [decompZeroWhitenedMeanLaw_def, covMatrix_map_add_const memLp_two_id_posCorrFourPointLaw,
      zcaCorrWhiten_covMatrix_posCorrFourPointLaw]
  rw [hW, integral_id_decompZeroWhitenedMeanLaw]
  ext i; fin_cases i <;>
    norm_num [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma integral_prod_abs_zcaCorrWhiten_sub_decompZeroWhitenedMeanLaw (i : Fin 2) :
    ∫ xy, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix decompZeroWhitenedMeanLaw)).toEuclideanLin
        (xy.1 - xy.2)) i| ∂(decompZeroWhitenedMeanLaw.prod decompZeroWhitenedMeanLaw) =
      221 / 250 := by
  rw [decompZeroWhitenedMeanLaw_def,
    integral_prod_abs_zcaCorrWhiten_sub_map_add_const memLp_two_id_posCorrFourPointLaw,
    integral_prod_abs_zcaCorrWhiten_sub_posCorrFourPointLaw]

/-- Exact $\ell_1$ ZCA-cor Gini index of `decompZeroWhitenedMeanLaw`: `221 / 625`. -/
theorem multivariateGiniOne_decompZeroWhitenedMeanLaw :
    multivariateGiniOne decompZeroWhitenedMeanLaw = 221 / 625 := by
  have hsum : ∫ xy, ∑ i : Fin 2,
      |((Matrix.zcaCorrWhiten (TauCeti.covMatrix decompZeroWhitenedMeanLaw)).toEuclideanLin
        (xy.1 - xy.2)) i| ∂(decompZeroWhitenedMeanLaw.prod decompZeroWhitenedMeanLaw) =
      221 / 125 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_prod_abs_zcaCorrWhiten_sub memLp_two_id_decompZeroWhitenedMeanLaw i,
      Fin.sum_univ_two, integral_prod_abs_zcaCorrWhiten_sub_decompZeroWhitenedMeanLaw 0,
      integral_prod_abs_zcaCorrWhiten_sub_decompZeroWhitenedMeanLaw 1]; norm_num
  rw [multivariateGiniOne_def, hsum, zcaCorrWhiten_integral_id_decompZeroWhitenedMeanLaw,
    Fin.sum_univ_two]; norm_num

/-- Exact univariate Gini index of the second whitened coordinate of `decompZeroWhitenedMeanLaw`:
`221 / 1250`. -/
theorem univariateGini_whitenedComponentLaw_one_decompZeroWhitenedMeanLaw :
    univariateGini (whitenedComponentLaw decompZeroWhitenedMeanLaw 1) = 221 / 1250 := by
  rw [univariateGini_def, integral_prod_abs_sub_whitenedComponentLaw,
    integral_prod_abs_zcaCorrWhiten_sub_decompZeroWhitenedMeanLaw 1,
    integral_id_whitenedComponentLaw memLp_two_id_decompZeroWhitenedMeanLaw 1,
    zcaCorrWhiten_integral_id_decompZeroWhitenedMeanLaw]; norm_num

/-- On `decompZeroWhitenedMeanLaw`, for **every** `g : Fin 2 → ℝ` with
`g 1 = univariateGini (whitenedComponentLaw decompZeroWhitenedMeanLaw 1)`, the convex combination
`\label{eq:ginidec}` equals `221 / 1250 ≠ multivariateGiniOne decompZeroWhitenedMeanLaw`. -/
theorem convex_combination_decompZeroWhitenedMeanLaw_eq_and_ne (g : Fin 2 → ℝ)
    (hg : g 1 = univariateGini (whitenedComponentLaw decompZeroWhitenedMeanLaw 1)) :
    (∑ i : Fin 2,
      (|((Matrix.zcaCorrWhiten (TauCeti.covMatrix decompZeroWhitenedMeanLaw)).toEuclideanLin
          (∫ x, x ∂decompZeroWhitenedMeanLaw)) i| /
        ∑ j : Fin 2,
          |((Matrix.zcaCorrWhiten (TauCeti.covMatrix decompZeroWhitenedMeanLaw)).toEuclideanLin
            (∫ x, x ∂decompZeroWhitenedMeanLaw)) j|) * g i = 221 / 1250) ∧
    (∑ i : Fin 2,
      (|((Matrix.zcaCorrWhiten (TauCeti.covMatrix decompZeroWhitenedMeanLaw)).toEuclideanLin
          (∫ x, x ∂decompZeroWhitenedMeanLaw)) i| /
        ∑ j : Fin 2,
          |((Matrix.zcaCorrWhiten (TauCeti.covMatrix decompZeroWhitenedMeanLaw)).toEuclideanLin
            (∫ x, x ∂decompZeroWhitenedMeanLaw)) j|) * g i ≠
      multivariateGiniOne decompZeroWhitenedMeanLaw) := by
  have heval : ∑ i : Fin 2,
      (|((Matrix.zcaCorrWhiten (TauCeti.covMatrix decompZeroWhitenedMeanLaw)).toEuclideanLin
          (∫ x, x ∂decompZeroWhitenedMeanLaw)) i| /
        ∑ j : Fin 2,
          |((Matrix.zcaCorrWhiten (TauCeti.covMatrix decompZeroWhitenedMeanLaw)).toEuclideanLin
            (∫ x, x ∂decompZeroWhitenedMeanLaw)) j|) * g i = 221 / 1250 := by
    rw [zcaCorrWhiten_integral_id_decompZeroWhitenedMeanLaw, Fin.sum_univ_two, Fin.sum_univ_two,
      hg, univariateGini_whitenedComponentLaw_one_decompZeroWhitenedMeanLaw]; norm_num
  refine ⟨heval, ?_⟩
  rw [heval, multivariateGiniOne_decompZeroWhitenedMeanLaw]; norm_num

end DecompZeroWhitenedMeanCounterexample

/-! ### 5. Range bounds $0 \le G_1(\mathbf{X}) \le 1$, counterexample, and repaired theorems -/

section RangeBoundsAndRepairs

/-- Exact $\ell_1$ ZCA-cor Gini index of `giniExceedsOneLaw`: `16704 / 15379`. -/
theorem multivariateGiniOne_giniExceedsOneLaw :
    multivariateGiniOne giniExceedsOneLaw = 16704 / 15379 := by
  rw [multivariateGiniOne_def, integral_prod_abs_zcaCorrWhiten_sub_giniExceedsOneLaw.2.2,
    zcaCorrWhiten_integral_id_giniExceedsOneLaw, Fin.sum_univ_two]; norm_num

/-- `giniExceedsOneLaw` has $\ell_1$ ZCA-cor Gini index strictly exceeding `1`. -/
theorem one_lt_multivariateGiniOne_giniExceedsOneLaw :
    1 < multivariateGiniOne giniExceedsOneLaw := by
  rw [multivariateGiniOne_giniExceedsOneLaw]; norm_num

/-- Complete counterexample summary on `giniExceedsOneLaw`: all standing and local assumptions of
Theorem 4 hold (including strictly positive whitened mean `(1/3, 1/4)`, so `\label{eq:ginidec}`
holds), yet `1 < multivariateGiniOne giniExceedsOneLaw`. -/
theorem giniExceedsOneLaw_counterexample :
    IsProbabilityMeasure giniExceedsOneLaw ∧ MemLp id 2 giniExceedsOneLaw ∧
    (∀ᵐ x ∂giniExceedsOneLaw, ∀ i, 0 ≤ x i) ∧
    (∀ i : Fin 2, 0 < (∫ x, x ∂giniExceedsOneLaw) i) ∧
    (TauCeti.covMatrix giniExceedsOneLaw).PosDef ∧
    (∀ i : Fin 2, 0 < ((Matrix.zcaCorrWhiten (TauCeti.covMatrix giniExceedsOneLaw)).toEuclideanLin
      (∫ x, x ∂giniExceedsOneLaw)) i) ∧
    (multivariateGiniOne giniExceedsOneLaw =
      ∑ i : Fin 2,
        (|((Matrix.zcaCorrWhiten (TauCeti.covMatrix giniExceedsOneLaw)).toEuclideanLin
            (∫ x, x ∂giniExceedsOneLaw)) i| /
          ∑ j : Fin 2,
            |((Matrix.zcaCorrWhiten (TauCeti.covMatrix giniExceedsOneLaw)).toEuclideanLin
              (∫ x, x ∂giniExceedsOneLaw)) j|) *
        univariateGini (whitenedComponentLaw giniExceedsOneLaw i)) ∧
    1 < multivariateGiniOne giniExceedsOneLaw := by
  have hmStar_pos : ∀ i : Fin 2,
      0 < ((Matrix.zcaCorrWhiten (TauCeti.covMatrix giniExceedsOneLaw)).toEuclideanLin
        (∫ x, x ∂giniExceedsOneLaw)) i := fun i ↦ by
    rw [zcaCorrWhiten_integral_id_giniExceedsOneLaw]; fin_cases i <;> norm_num
  refine ⟨inferInstance, memLp_two_id_giniExceedsOneLaw, ae_nonneg_giniExceedsOneLaw,
    fun i ↦ by rw [integral_id_giniExceedsOneLaw]; fin_cases i <;> norm_num,
    posDef_covMatrix_giniExceedsOneLaw, hmStar_pos,
    (multivariateGiniOne_eq_convex_combination memLp_two_id_giniExceedsOneLaw
      fun i ↦ (hmStar_pos i).ne').2.2,
    one_lt_multivariateGiniOne_giniExceedsOneLaw⟩

section RepairedRangeTheorems

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- If `linearWhitenLaw Matrix.zcaCorrWhiten μ` is a.s. non-negative, then every marginal
`whitenedComponentLaw μ i` is supported on `[0, ∞)` a.e. -/
theorem ae_nonneg_whitenedComponentLaw_of_ae_nonneg_linearWhitenLaw
    {μ : Measure (EuclideanSpace ℝ ι)}
    (hW_nn : ∀ᵐ y ∂linearWhitenLaw Matrix.zcaCorrWhiten μ, ∀ i, 0 ≤ y i) (i : ι) :
    ∀ᵐ u ∂whitenedComponentLaw μ i, 0 ≤ u := by
  rw [whitenedComponentLaw_def]
  exact (ae_map_iff (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.aemeasurable measurableSet_Ici).mpr
    (hW_nn.mono fun y hy ↦ hy i)

/-- If `covMatrix μ` is positive definite and `linearWhitenLaw Matrix.zcaCorrWhiten μ` is a.s.
non-negative, then every whitened mean coordinate `m_i^*` is strictly positive. -/
theorem whitened_mean_pos_of_ae_nonneg_linearWhitenLaw {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hS : (TauCeti.covMatrix μ).PosDef)
    (hW_nn : ∀ᵐ y ∂linearWhitenLaw Matrix.zcaCorrWhiten μ, ∀ i, 0 ≤ y i) (i : ι) :
    0 < ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i := by
  rw [← integral_id_whitenedComponentLaw hμ i]
  refine integral_id_pos_of_ae_nonneg_of_variance_pos (memLp_two_whitenedComponentLaw hμ i)
    (ae_nonneg_whitenedComponentLaw_of_ae_nonneg_linearWhitenLaw hW_nn i) ?_
  rw [variance_id_whitenedComponentLaw hμ hS i]; exact one_pos

/-- **Repaired Theorem 4 under non-negative whitened law (law form)**: when `ι` is non-empty,
`covMatrix μ` is positive definite, and `linearWhitenLaw Matrix.zcaCorrWhiten μ` is a.s.
non-negative, every `m_i^* > 0`, `\label{eq:ginidec}` holds, and `0 ≤ multivariateGiniOne μ ≤ 1`.
-/
theorem multivariateGiniOne_mem_Icc_of_ae_nonneg_linearWhitenLaw
    [Nonempty ι] {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hS : (TauCeti.covMatrix μ).PosDef)
    (hW_nn : ∀ᵐ y ∂linearWhitenLaw Matrix.zcaCorrWhiten μ, ∀ i, 0 ≤ y i) :
    (∀ i : ι, 0 < ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i) ∧
    (multivariateGiniOne μ =
      ∑ i : ι,
        (|((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i| /
          ∑ j : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) j|) *
        univariateGini (whitenedComponentLaw μ i)) ∧
    (0 ≤ multivariateGiniOne μ ∧ multivariateGiniOne μ ≤ 1) := by
  have hm_pos := whitened_mean_pos_of_ae_nonneg_linearWhitenLaw hμ hS hW_nn
  rcases multivariateGiniOne_eq_convex_combination hμ (fun i ↦ (hm_pos i).ne') with
    ⟨hw_nn, hw_sum, hdec⟩
  refine ⟨hm_pos, hdec, multivariateGiniOne_nonneg μ, ?_⟩
  rw [hdec, ← hw_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hw_nn i) ?_
  have hm_ne : ∫ u, u ∂(whitenedComponentLaw μ i) ≠ 0 := by
    rw [integral_id_whitenedComponentLaw hμ i]; exact (hm_pos i).ne'
  exact (univariateGini_mem_Icc
    ((memLp_two_whitenedComponentLaw hμ i).integrable one_le_two)
    (ae_nonneg_whitenedComponentLaw_of_ae_nonneg_linearWhitenLaw hW_nn i) hm_ne).2

/-- Random-vector repaired Theorem 4 under a.s. non-negativity of
`linearWhitenVec Matrix.zcaCorrWhiten P X`. -/
theorem multivariateGiniOneVec_mem_Icc_of_ae_nonneg_linearWhitenVec
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 P) (hS : (TauCeti.covMatrix (P.map X)).PosDef)
    (hW_nn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ linearWhitenVec Matrix.zcaCorrWhiten P X ω i) :
    (∀ i : ι, 0 < ((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin
      (∫ ω, X ω ∂P)) i) ∧
    (multivariateGiniOneVec P X =
      ∑ i : ι,
        (|((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin (∫ ω, X ω ∂P)) i| /
          ∑ j : ι,
            |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin
              (∫ ω, X ω ∂P)) j|) *
        univariateGiniVec P (fun ω ↦ linearWhitenVec Matrix.zcaCorrWhiten P X ω i)) ∧
    (0 ≤ multivariateGiniOneVec P X ∧ multivariateGiniOneVec P X ≤ 1) := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hXlp : MemLp id 2 (P.map X) := (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX
  have hint : ∫ x, x ∂(P.map X) = ∫ ω, X ω ∂P := integral_map hXm aestronglyMeasurable_id
  have hW_law : ∀ᵐ y ∂linearWhitenLaw Matrix.zcaCorrWhiten (P.map X), ∀ i, 0 ≤ y i :=
    (ae_nonneg_linearWhitenLaw_iff Matrix.zcaCorrWhiten (P.map X)).mpr <| by
      have hmset : MeasurableSet {x : EuclideanSpace ℝ ι |
          ∀ i, 0 ≤ ((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin x) i} := by
        let L :=
          (Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin.toContinuousLinearMap
        have heq : {x : EuclideanSpace ℝ ι |
            ∀ i, 0 ≤ ((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin x) i} =
            ⋂ i : ι, ((EuclideanSpace.proj (𝕜 := ℝ) i).comp L) ⁻¹' Set.Ici 0 := by ext x; simp [L]
        rw [heq]
        exact MeasurableSet.iInter fun i ↦
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp L).measurable measurableSet_Ici
      exact (ae_map_iff hXm hmset).mpr hW_nn
  rcases multivariateGiniOne_mem_Icc_of_ae_nonneg_linearWhitenLaw hXlp hS hW_law with
    ⟨hm_pos, hdec, hIcc⟩
  simp only [hint, ← multivariateGiniOneVec_eq_multivariateGiniOne hXm] at hm_pos hdec hIcc
  refine ⟨hm_pos, ?_, hIcc⟩
  rw [hdec]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [univariateGiniVec_linearWhitenVec_eval hXm i]

/-- **Non-negative-data corollary under entrywise non-negative `P^{-1/2}` (law form)**. -/
theorem multivariateGiniOne_mem_Icc_of_posDefInvSqrt_nonneg
    [Nonempty ι] {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hS : (TauCeti.covMatrix μ).PosDef) (hnn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i)
    (hP : ∀ i j, 0 ≤ Matrix.posDefInvSqrt (Matrix.covToCorr (TauCeti.covMatrix μ)) i j) :
    (∀ i : ι, 0 < ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i) ∧
    (multivariateGiniOne μ =
      ∑ i : ι,
        (|((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i| /
          ∑ j : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) j|) *
        univariateGini (whitenedComponentLaw μ i)) ∧
    (0 ≤ multivariateGiniOne μ ∧ multivariateGiniOne μ ≤ 1) :=
  multivariateGiniOne_mem_Icc_of_ae_nonneg_linearWhitenLaw hμ hS
    (ae_nonneg_linearWhitenLaw_zcaCorrWhiten_of_posDefInvSqrt_covToCorr_nonneg hS hP hnn)

/-- **Non-negative-data corollary under entrywise non-negative `P^{-1/2}` (random-vector form)**. -/
theorem multivariateGiniOneVec_mem_Icc_of_posDefInvSqrt_nonneg
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 P) (hS : (TauCeti.covMatrix (P.map X)).PosDef) (hnn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X ω i)
    (hP : ∀ i j, 0 ≤ Matrix.posDefInvSqrt (Matrix.covToCorr (TauCeti.covMatrix (P.map X))) i j) :
    (∀ i : ι, 0 < ((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin
      (∫ ω, X ω ∂P)) i) ∧
    (multivariateGiniOneVec P X =
      ∑ i : ι,
        (|((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin (∫ ω, X ω ∂P)) i| /
          ∑ j : ι,
            |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin
              (∫ ω, X ω ∂P)) j|) *
        univariateGiniVec P (fun ω ↦ linearWhitenVec Matrix.zcaCorrWhiten P X ω i)) ∧
    (0 ≤ multivariateGiniOneVec P X ∧ multivariateGiniOneVec P X ≤ 1) :=
  multivariateGiniOneVec_mem_Icc_of_ae_nonneg_linearWhitenVec hX hS
    (ae_nonneg_linearWhitenVec_zcaCorrWhiten_of_posDefInvSqrt_covToCorr_nonneg hS hP hnn)

/-- **Non-negative-data corollary under non-positive off-diagonal correlations (law form)**:
covers all positive-definite correlation matrices with `covToCorr (covMatrix μ) i j ≤ 0` (`i ≠ j`),
including identity and diagonal covariances. -/
theorem multivariateGiniOne_mem_Icc_of_covToCorr_offDiag_nonpos
    [Nonempty ι] {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hS : (TauCeti.covMatrix μ).PosDef) (hnn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i)
    (hoff : ∀ i j, i ≠ j → Matrix.covToCorr (TauCeti.covMatrix μ) i j ≤ 0) :
    (∀ i : ι, 0 < ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i) ∧
    (multivariateGiniOne μ =
      ∑ i : ι,
        (|((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i| /
          ∑ j : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) j|) *
        univariateGini (whitenedComponentLaw μ i)) ∧
    (0 ≤ multivariateGiniOne μ ∧ multivariateGiniOne μ ≤ 1) :=
  multivariateGiniOne_mem_Icc_of_posDefInvSqrt_nonneg hμ hS hnn
    (posDefInvSqrt_nonneg_of_nonpos_offDiag hS.posDef_covToCorr hS.covToCorr_apply_same hoff)

/-- **Non-negative-data corollary under non-positive off-diagonal correlations (random-vector
form)**. -/
theorem multivariateGiniOneVec_mem_Icc_of_covToCorr_offDiag_nonpos
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 P) (hS : (TauCeti.covMatrix (P.map X)).PosDef) (hnn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X ω i)
    (hoff : ∀ i j, i ≠ j → Matrix.covToCorr (TauCeti.covMatrix (P.map X)) i j ≤ 0) :
    (∀ i : ι, 0 < ((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin
      (∫ ω, X ω ∂P)) i) ∧
    (multivariateGiniOneVec P X =
      ∑ i : ι,
        (|((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin (∫ ω, X ω ∂P)) i| /
          ∑ j : ι,
            |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (P.map X))).toEuclideanLin
              (∫ ω, X ω ∂P)) j|) *
        univariateGiniVec P (fun ω ↦ linearWhitenVec Matrix.zcaCorrWhiten P X ω i)) ∧
    (0 ≤ multivariateGiniOneVec P X ∧ multivariateGiniOneVec P X ≤ 1) :=
  multivariateGiniOneVec_mem_Icc_of_posDefInvSqrt_nonneg hX hS hnn
    (posDefInvSqrt_nonneg_of_nonpos_offDiag hS.posDef_covToCorr hS.covToCorr_apply_same hoff)

end RepairedRangeTheorems

end RangeBoundsAndRepairs

end Papers.arxiv_2409_10119
