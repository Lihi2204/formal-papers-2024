module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Carrel, "Neural Laplace for learning
   Stochastic Differential Equations", arXiv:2406.04964 (v1), https://arxiv.org/abs/2406.04964v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04964.LaplaceVariance

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Real-Frequency Exact Variance, $L^2$ Sharpness, Counterexamples, and Wiener-Space Witnesses

This module establishes the closed-form expectation, second moment, and variance of the Laplace
transform norm $\|F(r)\|$ of a Geometric Brownian Motion at real frequencies
$r > \mu + \frac{\sigma^2}{2}$, the failure of $L^2$ integrability on the strip
$\mu < r \le \mu + \frac{\sigma^2}{2}$, the Section 3 low-volatility concentration limit,
counterexamples and universal refutation of the literal sign-flipped inequality in Theorem 2.3
Part 2, and joint intended-domain non-vacuity witnesses on Wiener space
(`arXiv:2406.04964v1`):

1. **Exact second moment and variance on the real half-line $r > \mu + \frac{\sigma^2}{2}$**:
   For real frequencies $s = (r : \mathbb{C})$ with $r > \mu + \frac{\sigma^2}{2}$:
   - $\mathbb{E}[\|F(r)\|] = \frac{|X_0|}{r - \mu}$
     (`integral_norm_gbmLaplaceTransform_ofReal`),
   - $\mathbb{E}[\|F(r)\|^2] = \frac{X_0^2}{(r - \mu)(r - \mu - \sigma^2 / 2)}$
     (`integral_norm_sq_gbmLaplaceTransform_ofReal`),
   - $\mathbb{V}[\|F(r)\|] =
     \frac{X_0^2 \cdot (\sigma^2 / 2)}{(r - \mu)^2 (r - \mu - \sigma^2 / 2)}$
     (`variance_norm_gbmLaplaceTransform_ofReal`).
2. **Exactness of the $L^2$ convergence abscissa $\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2}$**:
   For $X_0 \neq 0$ and real frequency $\mu < r \le \mu + \frac{\sigma^2}{2}$,
   $\|F(r)\| \notin L^2(P)$ (`not_memLp_two_norm_gbmLaplaceTransform_ofReal`).
3. **Section 3 low-volatility concentration limit**:
   As $\sigma \to 0$ (for fixed $X_0, \mu \in \mathbb{R}$ and real $r > \mu$),
   $\mathbb{V}[\|F(r)\|] \to 0$ (`tendsto_variance_norm_gbmLaplaceTransform_ofReal_zero_vol`).
4. **Refutation of the literal sign-flipped inequality in Theorem 2.3 Part 2 and concrete
   Wiener-space non-vacuity witnesses**:
   - For any standard Brownian motion `hB : IsBrownianReal B P` (and concretely on
     `stdWienerInfinitePi` with `gluedWienerProcess`, together with the filtered Itô SDE witness
     `IsItoProcess`), at $X_0 = 1$, $\mu = 1$, $\sigma = 1 > 0$, and $s = \frac{8}{5} \in
     \mathbb{C}$, all standing and local hypotheses of Theorem 2.3 hold ($\sigma = 1 \ge 0$,
     $\mathrm{Re}(s) = \frac{8}{5} > \mu = 1$, $\mathrm{Re}(s) > 0$,
     $\mu - \frac{\sigma^2}{2} = \frac{1}{2} > 0$, and
     $\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2} = \frac{3}{2}$ so $\|F(s)\| \in L^2(P)$), yet
     $\mathbb{V}[\|F(s)\|] = \frac{125}{9} > \frac{5}{16} =
     \frac{\|X_0\|^2}{4\mathrm{Re}(s)(\mu - \sigma^2 / 2)}$
     (`not_literal_variance_bound_gbmLaplaceTransform`,
     `not_forall_literal_variance_bound_gbmLaplaceTransform`,
     `exists_counterexample_literal_theorem_gbm_variance`).
   - Joint intended-domain non-vacuity witness on `stdWienerInfinitePi` including the filtered
     Itô SDE (`exists_wiener_gbmLaplaceTransform_witness`).

## Main declarations

- `Papers.arxiv_2406_04964.norm_gbmLaplaceTransform_ofReal`,
  `Papers.arxiv_2406_04964.integral_norm_gbmLaplaceTransform_ofReal`,
  `Papers.arxiv_2406_04964.integral_norm_sq_gbmLaplaceTransform_ofReal`,
  `Papers.arxiv_2406_04964.variance_norm_gbmLaplaceTransform_ofReal`,
  `Papers.arxiv_2406_04964.not_memLp_two_norm_gbmLaplaceTransform_ofReal`,
  `Papers.arxiv_2406_04964.tendsto_variance_norm_gbmLaplaceTransform_ofReal_zero_vol`.
- `Papers.arxiv_2406_04964.not_literal_variance_bound_gbmLaplaceTransform`,
  `Papers.arxiv_2406_04964.not_forall_literal_variance_bound_gbmLaplaceTransform`,
  `Papers.arxiv_2406_04964.exists_counterexample_literal_theorem_gbm_variance`,
  `Papers.arxiv_2406_04964.exists_wiener_gbmLaplaceTransform_witness`.

## Source correspondence

Corresponds to `report.tex` (`arXiv:2406.04964v1`):
- Section 2.4, Theorem 2.3 (`\label{theorem:gbm}`, Part 2, lines 244–247 & 261–271):
  `integral_norm_sq_gbmLaplaceTransform_ofReal`,
  `variance_norm_gbmLaplaceTransform_ofReal`,
  `not_memLp_two_norm_gbmLaplaceTransform_ofReal`,
  `not_literal_variance_bound_gbmLaplaceTransform`,
  `not_forall_literal_variance_bound_gbmLaplaceTransform`,
  `exists_counterexample_literal_theorem_gbm_variance`.
- Section 3 (*Proposed method*, line 278):
  `tendsto_variance_norm_gbmLaplaceTransform_ofReal_zero_vol`,
  `exists_wiener_gbmLaplaceTransform_witness`.

## Formalization Notes

Formalizes the counterexamples (`not_literal_variance_bound_gbmLaplaceTransform`,
`not_forall_literal_variance_bound_gbmLaplaceTransform`,
`exists_counterexample_literal_theorem_gbm_variance`), the $L^2$-divergence strip
(`not_memLp_two_norm_gbmLaplaceTransform_ofReal`), and the exact real-frequency variance formula
(`variance_norm_gbmLaplaceTransform_ofReal`) for the second part of Theorem 2.3
(`\label{theorem:gbm}`, `report.tex`, lines 244–247). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_04964

open MeasureTheory ProbabilityTheory Filter Set Real Complex TauCeti.Probability
open scoped NNReal ENNReal Topology ProbabilityTheory

noncomputable section

/-! ### Exact second moment and variance for real Laplace frequencies -/

section RealFrequencyExactVariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- At a real Laplace frequency $s = (r : \mathbb{C})$, the norm $\|F(r)(\omega)\|$ equals the
integrated norm $\int_0^\infty \|e^{-rt} X_t(\omega)\|\, dt$ because the exponential factor
$\exp((\mu - \sigma^2 / 2 - r)t + \sigma B_t(\omega))$ is strictly positive for all $t \ge 0$. -/
theorem norm_gbmLaplaceTransform_ofReal (X₀ μ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (r : ℝ) (ω : Ω) :
    ‖gbmLaplaceTransform X₀ μ σ B (r : ℂ) ω‖ =
      ∫ t in Ioi (0 : ℝ),
        ‖cexp (-(r : ℂ) * (t : ℂ)) *
          (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ)‖ := by
  have hlhs : gbmLaplaceTransform X₀ μ σ B (r : ℂ) ω =
      ((X₀ * ∫ t in Ioi (0 : ℝ),
        rexp (-r * t) *
          rexp ((μ - σ ^ 2 / 2) * (t.toNNReal : ℝ) + σ * B t.toNNReal ω) : ℝ) : ℂ) := by
    rw [gbmLaplaceTransform_def]
    have hrew :
        (fun t : ℝ ↦
          cexp (-(r : ℂ) * (t : ℂ)) *
            (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ)) =
        fun t : ℝ ↦
          ((X₀ * (rexp (-r * t) *
            rexp ((μ - σ ^ 2 / 2) * (t.toNNReal : ℝ) + σ * B t.toNNReal ω)) : ℝ) : ℂ) := by
      ext t
      rw [geometricBrownianMotion_def]
      push_cast
      ring
    rw [hrew, integral_complex_ofReal, integral_const_mul]
  have hrhs :
      (∫ t in Ioi (0 : ℝ),
        ‖cexp (-(r : ℂ) * (t : ℂ)) *
          (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ)‖) =
      |X₀| * ∫ t in Ioi (0 : ℝ),
        rexp (-r * t) *
          rexp ((μ - σ ^ 2 / 2) * (t.toNNReal : ℝ) + σ * B t.toNNReal ω) := by
    have hrew :
        (fun t : ℝ ↦
          ‖cexp (-(r : ℂ) * (t : ℂ)) *
            (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ)‖) =
        fun t : ℝ ↦
          |X₀| * (rexp (-r * t) *
            rexp ((μ - σ ^ 2 / 2) * (t.toNNReal : ℝ) + σ * B t.toNNReal ω)) := by
      ext t
      rw [norm_gbmLaplaceIntegrand_eq, Complex.ofReal_re, geometricBrownianMotion_def]
      ring
    rw [hrew, integral_const_mul]
  have hint_nn :
      0 ≤ ∫ t in Ioi (0 : ℝ),
        rexp (-r * t) *
          rexp ((μ - σ ^ 2 / 2) * (t.toNNReal : ℝ) + σ * B t.toNNReal ω) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ by positivity
  rw [hlhs, hrhs, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hint_nn]

/-- **Exact expectation of $\|F(r)\|$ for real $r > \mu$**:
$$\mathbb{E}\left[\|F(r)\|\right] = \frac{|X_0|}{r - \mu}.$$ -/
theorem integral_norm_gbmLaplaceTransform_ofReal (hB : IsBrownianReal B P)
    (X₀ μ σ : ℝ) {r : ℝ} (hr : μ < r) :
    ∫ ω, ‖gbmLaplaceTransform X₀ μ σ B (r : ℂ) ω‖ ∂P = |X₀| / (r - μ) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  simp_rw [norm_gbmLaplaceTransform_ofReal]
  have hnorm_eq (ω : Ω) :
      (∫ t in Ioi (0 : ℝ),
        ‖cexp (-(r : ℂ) * (t : ℂ)) *
          (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ)‖) =
      (gbmLaplaceTransform |X₀| μ σ B (r : ℂ) ω).re := by
    rw [gbmLaplaceTransform_def]
    have hrew :
        (fun t : ℝ ↦
          cexp (-(r : ℂ) * (t : ℂ)) *
            (geometricBrownianMotion |X₀| μ σ B t.toNNReal ω : ℂ)) =
        fun t : ℝ ↦
          ((‖cexp (-(r : ℂ) * (t : ℂ)) *
            (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ)‖ : ℝ) : ℂ) := by
      ext t
      rw [norm_gbmLaplaceIntegrand_eq, Complex.ofReal_re, geometricBrownianMotion_def]
      push_cast
      ring
    rw [hrew, integral_complex_ofReal, Complex.ofReal_re]
  simp_rw [hnorm_eq]
  have hr_re : μ < (r : ℂ).re := by simpa using hr
  have hint := integrable_gbmLaplaceTransform hB |X₀| μ σ hr_re
  have hre_int :
      (∫ ω, (gbmLaplaceTransform |X₀| μ σ B (r : ℂ) ω).re ∂P) =
        (∫ ω, gbmLaplaceTransform |X₀| μ σ B (r : ℂ) ω ∂P).re :=
    Complex.reCLM.integral_comp_comm hint
  rw [hre_int, integral_gbmLaplaceTransform hB |X₀| μ σ hr_re]
  let a : ℝ := |X₀|
  have hcast : ((a : ℂ) / ((r : ℂ) - (μ : ℂ))) = ((a / (r - μ) : ℝ) : ℂ) := by
    push_cast
    rfl
  change ((a : ℂ) / ((r : ℂ) - (μ : ℂ))).re = a / (r - μ)
  rw [hcast, Complex.ofReal_re]

/-- **Exact second moment of $\|F(r)\|$ for real $r > \mu + \frac{\sigma^2}{2}$**:
$$\mathbb{E}\left[\|F(r)\|^2\right] =
  \frac{X_0^2}{(r - \mu)\left(r - \mu - \frac{\sigma^2}{2}\right)}.$$ -/
theorem integral_norm_sq_gbmLaplaceTransform_ofReal (hB : IsBrownianReal B P)
    (X₀ μ σ : ℝ) {r : ℝ} (hr : μ + σ ^ 2 / 2 < r) :
    ∫ ω, ‖gbmLaplaceTransform X₀ μ σ B (r : ℂ) ω‖ ^ 2 ∂P =
      X₀ ^ 2 / ((r - μ) * (r - μ - σ ^ 2 / 2)) := by
  simp_rw [norm_gbmLaplaceTransform_ofReal]
  have hr_re : μ + σ ^ 2 / 2 < (r : ℂ).re := by simpa using hr
  simpa using integral_sq_integral_norm_gbmLaplaceIntegrand hB X₀ μ σ hr_re

/-- **Exact variance of $\|F(r)\|$ for real $r > \mu + \frac{\sigma^2}{2}$**:
$$\mathbb{V}\left[\|F(r)\|\right] =
  \frac{X_0^2 \cdot \frac{\sigma^2}{2}}{(r - \mu)^2 \left(r - \mu - \frac{\sigma^2}{2}\right)}.$$ -/
theorem variance_norm_gbmLaplaceTransform_ofReal (hB : IsBrownianReal B P)
    (X₀ μ σ : ℝ) {r : ℝ} (hr : μ + σ ^ 2 / 2 < r) :
    Var[fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B (r : ℂ) ω‖; P] =
      (X₀ ^ 2 * (σ ^ 2 / 2)) / ((r - μ) ^ 2 * (r - μ - σ ^ 2 / 2)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hr_mu : μ < r := by nlinarith [sq_nonneg σ]
  have hr_re : μ + σ ^ 2 / 2 < (r : ℂ).re := by simpa using hr
  have hmem := memLp_two_norm_gbmLaplaceTransform hB X₀ μ σ hr_re
  rw [variance_eq_sub hmem, Pi.pow_def,
    integral_norm_sq_gbmLaplaceTransform_ofReal hB X₀ μ σ hr,
    integral_norm_gbmLaplaceTransform_ofReal hB X₀ μ σ hr_mu,
    div_pow, sq_abs]
  set d1 : ℝ := r - μ
  set d2 : ℝ := r - μ - σ ^ 2 / 2
  have hd1 : d1 ≠ 0 := by dsimp [d1]; linarith
  have hd2 : d2 ≠ 0 := by dsimp [d2]; linarith
  have hdiff : d1 - d2 = σ ^ 2 / 2 := by dsimp [d1, d2]; ring
  rw [← hdiff]
  field_simp [hd1, hd2]

/-- **Sharpness of the $L^2$ convergence abscissa $\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2}$**:
for any standard Brownian motion `hB : IsBrownianReal B P`, nonzero initial value $X_0 \neq 0$,
and real frequency $r$ in the strip $\mu < r \le \mu + \frac{\sigma^2}{2}$ (which is nonempty
whenever $\sigma \neq 0$, and overlaps the stated hypothesis domain of Theorem 2.3 Part 2 whenever
$\mu > \frac{\sigma^2}{2} > 0$), the Laplace transform norm $\|F(r)\|$ is **not** square-integrable
($\|F(r)\| \notin L^2(P)$). -/
theorem not_memLp_two_norm_gbmLaplaceTransform_ofReal (hB : IsBrownianReal B P)
    {X₀ : ℝ} (hX₀ : X₀ ≠ 0) (μ σ : ℝ) {r : ℝ} (hμr : μ < r) (hr : r ≤ μ + σ ^ 2 / 2) :
    ¬ MemLp (fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B (r : ℂ) ω‖) 2 P := by
  intro hmem
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hint_sq : Integrable (fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B (r : ℂ) ω‖ ^ 2) P :=
    hmem.integrable_sq
  have hfin :
      ∫⁻ ω, ENNReal.ofReal (‖gbmLaplaceTransform X₀ μ σ B (r : ℂ) ω‖ ^ 2) ∂P < ⊤ := by
    have hlt := hint_sq.2
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hlt
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G (t : ℝ) (ω : Ω) : ℝ :=
    geometricBrownianMotion |X₀| μ σ B t.toNNReal ω * rexp (-r * t)
  have hG_nn (t : ℝ) (ω : Ω) : 0 ≤ G t ω := by
    dsimp [G]
    have h1 : 0 ≤ geometricBrownianMotion |X₀| μ σ B t.toNNReal ω := by
      rw [← abs_geometricBrownianMotion]
      exact abs_nonneg _
    positivity
  have hG_meas : AEMeasurable
      (fun p : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal (G p.1.1 p.2 * G p.1.2 p.2)) ((ν.prod ν).prod P) := by
    have hG1 : AEMeasurable (fun p : (ℝ × ℝ) × Ω ↦ G p.1.1 p.2) ((ν.prod ν).prod P) :=
      (aemeasurable_comp_geometricBrownianMotion hB |X₀| μ σ measurable_fst).mul
        (by fun_prop : Measurable fun p : (ℝ × ℝ) × Ω ↦ rexp (-r * p.1.1)).aemeasurable
    have hG2 : AEMeasurable (fun p : (ℝ × ℝ) × Ω ↦ G p.1.2 p.2) ((ν.prod ν).prod P) :=
      (aemeasurable_comp_geometricBrownianMotion hB |X₀| μ σ measurable_snd).mul
        (by fun_prop : Measurable fun p : (ℝ × ℝ) × Ω ↦ rexp (-r * p.1.2)).aemeasurable
    exact (hG1.mul hG2).ennreal_ofReal
  have hae_int : ∀ᵐ ω ∂P, Integrable (fun t : ℝ ↦ G t ω) ν := by
    have hr_re : μ < (r : ℂ).re := by simpa using hμr
    filter_upwards [ae_integrableOn_gbmLaplaceIntegrand hB X₀ μ σ hr_re] with ω hω
    have hrew : (fun t : ℝ ↦ G t ω) =
        fun t : ℝ ↦
          ‖cexp (-(r : ℂ) * (t : ℂ)) *
            (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ)‖ := by
      ext t
      rw [norm_gbmLaplaceIntegrand_eq, Complex.ofReal_re]
    rw [hrew]
    exact hω.norm
  have hsq_ae :
      (fun ω ↦ ENNReal.ofReal (‖gbmLaplaceTransform X₀ μ σ B (r : ℂ) ω‖ ^ 2)) =ᵐ[P]
        fun ω ↦ ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (G q.1 ω * G q.2 ω) ∂(ν.prod ν) := by
    filter_upwards [hae_int] with ω hω
    have hnorm : ‖gbmLaplaceTransform X₀ μ σ B (r : ℂ) ω‖ = ∫ t, G t ω ∂ν := by
      rw [norm_gbmLaplaceTransform_ofReal]
      have hrew :
          (fun t : ℝ ↦
            ‖cexp (-(r : ℂ) * (t : ℂ)) *
              (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ)‖) =
          fun t : ℝ ↦ G t ω := by
        ext t
        rw [norm_gbmLaplaceIntegrand_eq, Complex.ofReal_re]
      rw [hrew]
    have hint_nn : 0 ≤ ∫ t, G t ω ∂ν := integral_nonneg fun t ↦ hG_nn t ω
    rw [hnorm, sq, ENNReal.ofReal_mul hint_nn,
      ofReal_integral_eq_lintegral_ofReal hω (.of_forall fun t ↦ hG_nn t ω),
      ← lintegral_prod_mul hω.aemeasurable.ennreal_ofReal hω.aemeasurable.ennreal_ofReal]
    refine lintegral_congr fun q ↦ ?_
    rw [ENNReal.ofReal_mul (hG_nn q.1 ω)]
  have htonelli :
      (∫⁻ ω, ENNReal.ofReal (‖gbmLaplaceTransform X₀ μ σ B (r : ℂ) ω‖ ^ 2) ∂P) =
        ∫⁻ q : ℝ × ℝ, (∫⁻ ω, ENNReal.ofReal (G q.1 ω * G q.2 ω) ∂P) ∂(ν.prod ν) := by
    rw [lintegral_congr_ae hsq_ae, ← lintegral_prod_symm _ hG_meas, lintegral_prod _ hG_meas]
  have hae_box : ∀ᵐ q : ℝ × ℝ ∂(ν.prod ν), 0 < q.1 ∧ 0 < q.2 :=
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ioi)).and
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioi))
  have hinner_eq : ∀ᵐ q : ℝ × ℝ ∂(ν.prod ν),
      (∫⁻ ω, ENNReal.ofReal (G q.1 ω * G q.2 ω) ∂P) =
        ENNReal.ofReal (X₀ ^ 2 * rexp ((μ - r) * (q.1 + q.2) + σ ^ 2 * min q.1 q.2)) := by
    filter_upwards [hae_box] with q ⟨hq1, hq2⟩
    have hrew : (fun ω : Ω ↦ G q.1 ω * G q.2 ω) =
        fun ω : Ω ↦
          (rexp (-r * q.1) * rexp (-r * q.2)) *
            (geometricBrownianMotion |X₀| μ σ B q.1.toNNReal ω *
              geometricBrownianMotion |X₀| μ σ B q.2.toNNReal ω) := by
      ext ω
      dsimp [G]
      ring
    have hint_q : Integrable (fun ω : Ω ↦ G q.1 ω * G q.2 ω) P := by
      rw [hrew]
      exact (integrable_mul_geometricBrownianMotion hB.toIsPreBrownianReal |X₀| μ σ
        q.1.toNNReal q.2.toNNReal).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_q
      (.of_forall fun ω ↦ mul_nonneg (hG_nn q.1 ω) (hG_nn q.2 ω)),
      integral_congr_ae (.of_forall (congrFun hrew)), integral_const_mul,
      integral_mul_geometricBrownianMotion_eq hB.toIsPreBrownianReal |X₀| μ σ
        q.1.toNNReal q.2.toNNReal,
      sq_abs, Real.coe_toNNReal q.1 hq1.le, Real.coe_toNNReal q.2 hq2.le]
    congr 1
    calc (rexp (-r * q.1) * rexp (-r * q.2)) *
          (X₀ ^ 2 * rexp (μ * (q.1 + q.2) + σ ^ 2 * min q.1 q.2))
        = X₀ ^ 2 * (rexp (-r * q.1) * rexp (-r * q.2) *
            rexp (μ * (q.1 + q.2) + σ ^ 2 * min q.1 q.2)) := by ring
      _ = X₀ ^ 2 * rexp ((μ - r) * (q.1 + q.2) + σ ^ 2 * min q.1 q.2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
  have hcorr_meas : Measurable
      (fun q : ℝ × ℝ ↦
        ENNReal.ofReal (X₀ ^ 2 * rexp ((μ - r) * (q.1 + q.2) + σ ^ 2 * min q.1 q.2))) :=
    (by fun_prop : Continuous _).measurable.ennreal_ofReal
  have htop :
      (∫⁻ q : ℝ × ℝ,
        ENNReal.ofReal (X₀ ^ 2 * rexp ((μ - r) * (q.1 + q.2) + σ ^ 2 * min q.1 q.2)) ∂(ν.prod ν)) =
        ⊤ := by
    rw [lintegral_prod _ hcorr_meas.aemeasurable]
    let c : ℝ := X₀ ^ 2 * rexp (μ - r)
    have hc_pos : 0 < c := mul_pos (sq_pos_of_ne_zero hX₀) (Real.exp_pos _)
    have hinner_ge (t : ℝ) (ht : 0 < t) :
        ENNReal.ofReal c ≤
          ∫⁻ u, ENNReal.ofReal (X₀ ^ 2 * rexp ((μ - r) * (t + u) + σ ^ 2 * min t u)) ∂ν := by
      have hsub : Ioo t (t + 1) ⊆ Ioi (0 : ℝ) := fun u hu ↦ lt_trans ht hu.1
      calc ENNReal.ofReal c
          = ENNReal.ofReal c * volume (Ioo t (t + 1)) := by
              rw [Real.volume_Ioo]
              simp
        _ = ∫⁻ _ in Ioo t (t + 1), ENNReal.ofReal c := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ u in Ioo t (t + 1),
              ENNReal.ofReal (X₀ ^ 2 * rexp ((μ - r) * (t + u) + σ ^ 2 * min t u)) := by
              refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
              apply ENNReal.ofReal_le_ofReal
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg X₀)
              rw [min_eq_left hu.1.le]
              nlinarith [hu.1, hu.2]
        _ ≤ ∫⁻ u in Ioi (0 : ℝ),
              ENNReal.ofReal (X₀ ^ 2 * rexp ((μ - r) * (t + u) + σ ^ 2 * min t u)) :=
              lintegral_mono_set hsub
    have hge_top :
        ⊤ ≤ ∫⁻ t,
          (∫⁻ u, ENNReal.ofReal (X₀ ^ 2 * rexp ((μ - r) * (t + u) + σ ^ 2 * min t u)) ∂ν) ∂ν := by
      calc (⊤ : ℝ≥0∞)
          = ENNReal.ofReal c * volume (Ioi (0 : ℝ)) := by
              rw [Real.volume_Ioi, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
        _ = ∫⁻ _ in Ioi (0 : ℝ), ENNReal.ofReal c := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ t in Ioi (0 : ℝ),
              ∫⁻ u, ENNReal.ofReal (X₀ ^ 2 * rexp ((μ - r) * (t + u) + σ ^ 2 * min t u)) ∂ν :=
              setLIntegral_mono' measurableSet_Ioi fun t ht ↦ hinner_ge t ht
    exact eq_top_iff.mpr hge_top
  rw [htonelli, lintegral_congr_ae hinner_eq, htop] at hfin
  exact lt_irrefl ⊤ hfin

/-- **Section 3 Low-Volatility Concentration Limit**:
for fixed $X_0, \mu \in \mathbb{R}$ and real frequency $r > \mu$, as the volatility $\sigma \to 0$,
$$\mathbb{V}\left[\|F(r)\|\right] \longrightarrow 0.$$ -/
theorem tendsto_variance_norm_gbmLaplaceTransform_ofReal_zero_vol (hB : IsBrownianReal B P)
    (X₀ μ : ℝ) {r : ℝ} (hr : μ < r) :
    Tendsto
      (fun σ : ℝ ↦ Var[fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B (r : ℂ) ω‖; P])
      (𝓝 0) (𝓝 0) := by
  have hopen : IsOpen {σ : ℝ | μ + σ ^ 2 / 2 < r} :=
    isOpen_lt (by fun_prop) continuous_const
  have h0_mem : (0 : ℝ) ∈ {σ : ℝ | μ + σ ^ 2 / 2 < r} := by
    simp [hr]
  have hev :
      (fun σ : ℝ ↦ Var[fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B (r : ℂ) ω‖; P]) =ᶠ[𝓝 0]
      (fun σ : ℝ ↦ (X₀ ^ 2 * (σ ^ 2 / 2)) / ((r - μ) ^ 2 * (r - μ - σ ^ 2 / 2))) := by
    filter_upwards [hopen.mem_nhds h0_mem] with σ hσ
    exact variance_norm_gbmLaplaceTransform_ofReal hB X₀ μ σ hσ
  rw [tendsto_congr' hev]
  have hne : (r - μ) ^ 2 * (r - μ - (0 : ℝ) ^ 2 / 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by linarith)) (by linarith)
  have hcont : ContinuousAt
      (fun σ : ℝ ↦ (X₀ ^ 2 * (σ ^ 2 / 2)) / ((r - μ) ^ 2 * (r - μ - σ ^ 2 / 2))) 0 := by
    fun_prop (disch := exact hne)
  simpa using hcont.tendsto

end RealFrequencyExactVariance

/-! ### Counterexamples to the literal sign-flipped inequality of Theorem 2.3 Part 2 & witnesses -/

section CounterexamplesAndWitnesses

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Concrete refutation of the literal sign-flipped variance bound in Theorem 2.3 Part 2
(`\label{theorem:gbm}`, line 246) on any standard Brownian motion**:
taking $X_0 = 1$, $\mu = 1$, $\sigma = 1 > 0$, and $s = \frac{8}{5} \in \mathbb{C}$, all standing
and local hypotheses of Theorem 2.3 hold:
- $\sigma = 1 \ge 0$ (strictly positive volatility),
- $\mathrm{Re}(s) = \frac{8}{5} > \mu = 1$,
- $\mathrm{Re}(s) = \frac{8}{5} > 0$,
- $\mu - \frac{\sigma^2}{2} = \frac{1}{2} > 0$,
- and $\mathrm{Re}(s) = \frac{8}{5} > \mu + \frac{\sigma^2}{2} = \frac{3}{2}$ so
  $\|F(s)\| \in L^2(P)$,
yet the actual variance is $\mathbb{V}[\|F(s)\|] = \frac{125}{9}$, strictly exceeding the paper's
literal bound $\frac{\|X_0\|^2}{4\mathrm{Re}(s)(\mu - \sigma^2 / 2)} = \frac{5}{16}$. -/
theorem not_literal_variance_bound_gbmLaplaceTransform (hB : IsBrownianReal B P) :
    let X₀ : ℝ := 1
    let μ : ℝ := 1
    let σ : ℝ := 1
    let s : ℂ := (8 / 5 : ℂ)
    0 < σ ∧
      μ < s.re ∧
      0 < s.re ∧
      0 < μ - σ ^ 2 / 2 ∧
      MemLp (fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖) 2 P ∧
      Var[fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖; P] = 125 / 9 ∧
      ‖X₀‖ ^ 2 / (4 * s.re * (μ - σ ^ 2 / 2)) = 5 / 16 ∧
      ¬ (Var[fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖; P] ≤
          ‖X₀‖ ^ 2 / (4 * s.re * (μ - σ ^ 2 / 2))) := by
  dsimp only
  have hs_re : ((8 / 5 : ℂ)).re = (8 / 5 : ℝ) := by norm_num
  have hr : (1 : ℝ) + (1 : ℝ) ^ 2 / 2 < (8 / 5 : ℝ) := by norm_num
  have hs_lp : (1 : ℝ) + (1 : ℝ) ^ 2 / 2 < ((8 / 5 : ℂ)).re := by rw [hs_re]; exact hr
  have hvar :
      Var[fun ω ↦ ‖gbmLaplaceTransform 1 1 1 B ((8 / 5 : ℝ) : ℂ) ω‖; P] = 125 / 9 := by
    rw [variance_norm_gbmLaplaceTransform_ofReal hB 1 1 1 hr]
    norm_num
  have hcast : ((8 / 5 : ℝ) : ℂ) = (8 / 5 : ℂ) := by norm_num
  rw [hcast] at hvar
  refine ⟨by norm_num, by rw [hs_re]; norm_num, by rw [hs_re]; norm_num, by norm_num,
    memLp_two_norm_gbmLaplaceTransform hB 1 1 1 hs_lp, hvar, ?_, ?_⟩
  · rw [hs_re]
    norm_num
  · rw [hvar, hs_re]
    norm_num

/-- **Universal refutation of the literal variance inequality in Theorem 2.3 Part 2
(`\label{theorem:gbm}`, `report.tex`, lines 240–247)**:
for any standard Brownian motion `hB : IsBrownianReal B P`, the universally quantified statement
$$\forall (X_0, \mu, \sigma \in \mathbb{R})\, (s \in \mathbb{C}),\;
  \sigma \ge 0 \to \mathrm{Re}(s) > \mu \to \mathrm{Re}(s) > 0 \to
  \mu - \frac{\sigma^2}{2} > 0 \to
  \mathbb{V}\left[\|F(s)\|\right] \le
  \frac{\|X_0\|^2}{4\mathrm{Re}(s)\left(\mu - \frac{\sigma^2}{2}\right)}$$
is false. -/
theorem not_forall_literal_variance_bound_gbmLaplaceTransform (hB : IsBrownianReal B P) :
    ¬ (∀ (X₀ μ σ : ℝ) (s : ℂ),
        0 ≤ σ →
        μ < s.re →
        0 < s.re →
        0 < μ - σ ^ 2 / 2 →
        Var[fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖; P] ≤
          ‖X₀‖ ^ 2 / (4 * s.re * (μ - σ ^ 2 / 2))) := by
  intro hall
  have hc := not_literal_variance_bound_gbmLaplaceTransform hB
  exact hc.2.2.2.2.2.2.2 (hall 1 1 1 (8 / 5 : ℂ) hc.1.le hc.2.1 hc.2.2.1 hc.2.2.2.1)

/-- **Concrete Wiener-space counterexample to the literal inequality of Theorem 2.3 Part 2** on
`stdWienerInfinitePi` with `gluedWienerProcess`, including the filtered Itô SDE witness
`IsItoProcess` ($dX_t = \mu X_t\,dt + \sigma X_t\,dB_t$). -/
theorem exists_counterexample_literal_theorem_gbm_variance :
    let B := gluedWienerProcess
    let P := stdWienerInfinitePi
    let hmeas : ∀ t : ℝ≥0, StronglyMeasurable (B t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 _ := Filtration.natural B hmeas
    IsBrownianReal B P ∧
      ∃ (X₀ μ σ : ℝ) (s : ℂ),
        IsItoProcess ℱ B P (geometricBrownianMotion X₀ μ σ B)
          (fun t ω ↦ μ * geometricBrownianMotion X₀ μ σ B t ω)
          (fun t ω ↦ σ * geometricBrownianMotion X₀ μ σ B t ω) ∧
        0 < X₀ ∧
        0 < σ ∧
        μ < s.re ∧
        0 < s.re ∧
        0 < μ - σ ^ 2 / 2 ∧
        MemLp (fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖) 2 P ∧
        ¬ (Var[fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖; P] ≤
            ‖X₀‖ ^ 2 / (4 * s.re * (μ - σ ^ 2 / 2))) := by
  have hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hB : IsBrownianReal gluedWienerProcess stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess
  have hBf : IsFilteredPreBrownianReal (Filtration.natural gluedWienerProcess hmeas)
      gluedWienerProcess stdWienerInfinitePi :=
    hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hmeas
  have hBp : IsStronglyPredictable (Filtration.natural gluedWienerProcess hmeas)
      gluedWienerProcess :=
    (Filtration.stronglyAdapted_natural hmeas).isStronglyPredictable_of_continuous
      continuous_gluedWienerProcess
  have hc := not_literal_variance_bound_gbmLaplaceTransform hB
  refine ⟨hB, 1, 1, 1, (8 / 5 : ℂ),
    isItoProcess_geometricBrownianMotion hBf hB.cont hBp 1 1 1,
    one_pos, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩

/-- **Joint intended-domain non-vacuity witness on Wiener space (`stdWienerInfinitePi`)**:
on `stdWienerInfinitePi` with `gluedWienerProcess` and its natural filtration, for a
non-degenerate Geometric Brownian Motion with $X_0 = 1$, $\mu = 1$, $\sigma = 1 > 0$, and
$s = 2 \in \mathbb{C}$ (satisfying $\mathrm{Re}(s) = 2 > \mu + \frac{\sigma^2}{2} = \frac{3}{2} >
\mu = 1$):
- $X_t$ satisfies the Itô SDE $dX_t = X_t\,dt + X_t\,dB_t$ (`IsItoProcess`),
- $\mathbb{E}[X_1] = e$,
- $\mathbb{V}[X_1] = e^2 (e - 1)$,
- $\mathbb{E}[F(2)] = 1$,
- $\mathbb{E}[\|F(2)\|^2] = 2$,
- $\mathbb{V}[\|F(2)\|] = 1$. -/
theorem exists_wiener_gbmLaplaceTransform_witness :
    let B := gluedWienerProcess
    let P := stdWienerInfinitePi
    let hmeas : ∀ t : ℝ≥0, StronglyMeasurable (B t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 _ := Filtration.natural B hmeas
    IsBrownianReal B P ∧
      IsItoProcess ℱ B P (geometricBrownianMotion 1 1 1 B)
        (fun t ω ↦ (1 : ℝ) * geometricBrownianMotion 1 1 1 B t ω)
        (fun t ω ↦ (1 : ℝ) * geometricBrownianMotion 1 1 1 B t ω) ∧
      (∫ ω, geometricBrownianMotion 1 1 1 B 1 ω ∂P = rexp 1) ∧
      (Var[geometricBrownianMotion 1 1 1 B 1; P] = rexp 2 * (rexp 1 - 1)) ∧
      (∫ ω, gbmLaplaceTransform 1 1 1 B (2 : ℂ) ω ∂P = 1) ∧
      (∫ ω, ‖gbmLaplaceTransform 1 1 1 B (2 : ℂ) ω‖ ^ 2 ∂P = 2) ∧
      (Var[fun ω ↦ ‖gbmLaplaceTransform 1 1 1 B (2 : ℂ) ω‖; P] = 1) := by
  have hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hB : IsBrownianReal gluedWienerProcess stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess
  have hBf : IsFilteredPreBrownianReal (Filtration.natural gluedWienerProcess hmeas)
      gluedWienerProcess stdWienerInfinitePi :=
    hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hmeas
  have hBp : IsStronglyPredictable (Filtration.natural gluedWienerProcess hmeas)
      gluedWienerProcess :=
    (Filtration.stronglyAdapted_natural hmeas).isStronglyPredictable_of_continuous
      continuous_gluedWienerProcess
  have hr : (1 : ℝ) + (1 : ℝ) ^ 2 / 2 < (2 : ℝ) := by norm_num
  have hcast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  refine ⟨hB, isItoProcess_geometricBrownianMotion hBf hB.cont hBp 1 1 1, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using integral_geometricBrownianMotion_eq hB.toIsPreBrownianReal 1 1 1 1
  · simpa using variance_geometricBrownianMotion_eq hB.toIsPreBrownianReal 1 1 1 1
  · have h := integral_gbmLaplaceTransform hB 1 1 1 (s := (2 : ℂ)) (by norm_num)
    rw [h]
    norm_num
  · have h := integral_norm_sq_gbmLaplaceTransform_ofReal hB 1 1 1 hr
    rw [hcast] at h
    rw [h]
    norm_num
  · have h := variance_norm_gbmLaplaceTransform_ofReal hB 1 1 1 hr
    rw [hcast] at h
    rw [h]
    norm_num

end CounterexamplesAndWitnesses

end

end Papers.arxiv_2406_04964
