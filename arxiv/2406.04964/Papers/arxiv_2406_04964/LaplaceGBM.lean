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

public import Papers.arxiv_2406_04964.GaussianMoments

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Process Laplace Transform and Theorem 2.3 for Geometric Brownian Motion

This module formalizes the pathwise Laplace transform of a continuous stochastic process
(Section 2.3, lines 228–235) and Theorem 2.3 (`\label{theorem:gbm}`, Section 2.4, lines 238–275)
of Adrien Carrel, *Neural Laplace for learning Stochastic Differential Equations*
(`arXiv:2406.04964v1`):

1. **Pathwise Laplace transform of a stochastic process (Section 2.3, lines 228–235)**:
   Scalar (`processLaplaceTransform`), $D$-dimensional (`vecProcessLaplaceTransform`), and
   Geometric Brownian Motion (`gbmLaplaceTransform`) pathwise Laplace transforms
   $F(s)(\omega) = \int_0^\infty X_t(\omega) e^{-st}\, dt$.
2. **Product measurability of almost-surely continuous processes**:
   Proves that for any process $Y : \mathbb{R}_+ \to \Omega \to \mathbb{R}$ that is pointwise
   `AEMeasurable` and has almost-surely continuous sample paths (in particular any
   `IsBrownianReal B P` and its associated Geometric Brownian Motion), the uncurried map
   $(t, \omega) \mapsto Y_{t.\mathrm{toNNReal}}(\omega)$ is `AEMeasurable` on
   $\mathbb{R} \times \Omega$ with respect to $\mu \times P$ for every $\sigma$-finite measure
   $\mu$ on $\mathbb{R}$, without imposing any extra joint-measurability hypothesis.
3. **Theorem 2.3, Part 1 (`\label{theorem:gbm}`, lines 240–242 & proof lines 252–260)**:
   For any Geometric Brownian Motion $X$ with parameters $X_0, \mu, \sigma \in \mathbb{R}$ driven
   by `hB : IsBrownianReal B P` and any $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \mu$:
   - Joint Fubini integrability of $(t, \omega) \mapsto X_t(\omega) e^{-st}$ on
     $[0, \infty) \times \Omega$ (`integrable_uncurry_gbmLaplaceIntegrand`),
   - Almost-sure pathwise integrability of $t \mapsto X_t(\omega) e^{-st}$ on $[0, \infty)$
     (`ae_integrableOn_gbmLaplaceIntegrand`),
   - $L^1(P)$ integrability of $F(s)$ (`integrable_gbmLaplaceTransform`),
   - Exact expectation formula (`integral_gbmLaplaceTransform`):
     $$\mathbb{E}[F(s)] = \frac{X_0}{s - \mu}.$$
4. **Theorem 2.3, Part 2 — Cauchy–Schwarz Variance Bounds (`\label{theorem:gbm}`, lines 244–247 &
   261–271)**:
   - Master shifted Cauchy–Schwarz bound (`integral_norm_sq_gbmLaplaceTransform_le_cauchy_schwarz`,
     `variance_norm_gbmLaplaceTransform_le_cauchy_schwarz`): for any splitting rate $\alpha > 0$
     with $\mathrm{Re}(s) - \alpha > \mu + \frac{\sigma^2}{2}$, $\|F(s)\| \in L^2(P)$ and
     $$\mathbb{V}\left[\|F(s)\|\right] \le \mathbb{E}\left[\|F(s)\|^2\right] \le
       \frac{X_0^2}{4\alpha(\mathrm{Re}(s) - \alpha - \mu - \frac{\sigma^2}{2})}.$$
   - Direct Cauchy–Schwarz repair at $\alpha = \mathrm{Re}(s)$ when $\mathrm{Re}(s) > 0$ and
     $\mu + \frac{\sigma^2}{2} < 0$ (i.e. $-\mu - \frac{\sigma^2}{2} > 0$, correcting the sign of
     $2\mu t$ in line 267 of `report.tex`):
     $$\mathbb{V}\left[\|F(s)\|\right] \le \mathbb{E}\left[\|F(s)\|^2\right] \le
       \frac{X_0^2}{4\mathrm{Re}(s)(-\mu - \frac{\sigma^2}{2})}.$$
   - Midpoint Cauchy–Schwarz repair at
     $\alpha = \frac{\mathrm{Re}(s) - \mu - \sigma^2 / 2}{2}$ for arbitrary
     $\mu, \sigma \in \mathbb{R}$ (including $\mu - \frac{\sigma^2}{2} > 0$) whenever
     $\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2}$:
     $$\mathbb{V}\left[\|F(s)\|\right] \le \mathbb{E}\left[\|F(s)\|^2\right] \le
       \frac{X_0^2}{(\mathrm{Re}(s) - \mu - \frac{\sigma^2}{2})^2}.$$

## Main declarations

- `Papers.arxiv_2406_04964.processLaplaceTransform`,
  `Papers.arxiv_2406_04964.vecProcessLaplaceTransform`,
  `Papers.arxiv_2406_04964.gbmLaplaceTransform`.
- `Papers.arxiv_2406_04964.aemeasurable_comp_of_ae_continuous`,
  `Papers.arxiv_2406_04964.aemeasurable_uncurry_of_ae_continuous`,
  `Papers.arxiv_2406_04964.aemeasurable_comp_brownian`,
  `Papers.arxiv_2406_04964.aemeasurable_uncurry_brownian`,
  `Papers.arxiv_2406_04964.aemeasurable_comp_geometricBrownianMotion`,
  `Papers.arxiv_2406_04964.aemeasurable_uncurry_geometricBrownianMotion`,
  `Papers.arxiv_2406_04964.aestronglyMeasurable_processLaplaceTransform`,
  `Papers.arxiv_2406_04964.aestronglyMeasurable_vecProcessLaplaceTransform`.
- `Papers.arxiv_2406_04964.integrable_uncurry_gbmLaplaceIntegrand`,
  `Papers.arxiv_2406_04964.ae_integrableOn_gbmLaplaceIntegrand`,
  `Papers.arxiv_2406_04964.integrable_gbmLaplaceTransform`,
  `Papers.arxiv_2406_04964.integral_gbmLaplaceTransform`.
- `Papers.arxiv_2406_04964.memLp_two_norm_gbmLaplaceTransform`,
  `Papers.arxiv_2406_04964.integral_norm_sq_gbmLaplaceTransform_le_cauchy_schwarz`,
  `Papers.arxiv_2406_04964.variance_norm_gbmLaplaceTransform_le_cauchy_schwarz`,
  `Papers.arxiv_2406_04964.integral_norm_sq_gbmLaplaceTransform_le_of_neg_drift`,
  `Papers.arxiv_2406_04964.variance_norm_gbmLaplaceTransform_le_of_neg_drift`,
  `Papers.arxiv_2406_04964.variance_norm_gbmLaplaceTransform_le_midpoint_cauchy_schwarz`.

## Source correspondence

Corresponds to `report.tex` (`arXiv:2406.04964v1`):
- Section 2.3 (lines 228–235): `processLaplaceTransform`, `vecProcessLaplaceTransform`,
  `gbmLaplaceTransform`, `aestronglyMeasurable_processLaplaceTransform`,
  `aestronglyMeasurable_vecProcessLaplaceTransform`.
- Section 2.4, Theorem 2.3 (`\label{theorem:gbm}`, Part 1, lines 240–242 & 252–260):
  `integrable_uncurry_gbmLaplaceIntegrand`, `ae_integrableOn_gbmLaplaceIntegrand`,
  `integrable_gbmLaplaceTransform`, `integral_gbmLaplaceTransform`.
- Section 2.4, Theorem 2.3 (`\label{theorem:gbm}`, Part 2, lines 244–247 & 261–271):
  `integral_norm_sq_gbmLaplaceTransform_le_cauchy_schwarz`,
  `variance_norm_gbmLaplaceTransform_le_cauchy_schwarz`,
  `integral_norm_sq_gbmLaplaceTransform_le_of_neg_drift`,
  `variance_norm_gbmLaplaceTransform_le_of_neg_drift`,
  `variance_norm_gbmLaplaceTransform_le_midpoint_cauchy_schwarz`.

## Formalization Notes

In the proof of the second part of Theorem 2.3 (`report.tex`, lines 266–267), squaring the
stochastic factor $e^{(\mu - \sigma^2 / 2)t + \sigma B_t}$ in the Cauchy–Schwarz inequality
produces the exponent $(2\mu - \sigma^2)t + 2\sigma B_t$ (whose expectation is
$e^{(2\mu + \sigma^2)t}$), but line 267 writes $-\sigma^2 t - 2\mu t + 2\sigma \sqrt{t} B_1$ with
$-2\mu t$ in place of $+2\mu t$. Consequently, the unshifted Cauchy–Schwarz integral in line 269
converges for $\mu + \frac{\sigma^2}{2} < 0$ (yielding denominator
$4\mathrm{Re}(s)(-\mu - \frac{\sigma^2}{2})$), while for general $\mu, \sigma \in \mathbb{R}$ and
$\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2}$ a shifted Cauchy–Schwarz splitting
$e^{-\mathrm{Re}(s)t} = e^{-\alpha t} e^{-(\mathrm{Re}(s)-\alpha)t}$ (or direct double-integral
evaluation in `Papers.arxiv_2406_04964.LaplaceVariance`) is required. See
`README.md#formalization-notes` for details and counterexamples.
-/

public section

namespace Papers.arxiv_2406_04964

open MeasureTheory ProbabilityTheory Filter Set Real Complex TauCeti.Probability
open scoped NNReal ENNReal Topology ProbabilityTheory InnerProductSpace

noncomputable section

/-! ### Section 2.3: Pathwise Laplace transform of a stochastic process -/

section ProcessLaplace

variable {Ω : Type*}

/-- **Pathwise Laplace transform of a real-valued stochastic process**
(Section 2.3, lines 228–235 for $D = 1$):
for $X : \mathbb{R}_+ \to \Omega \to \mathbb{R}$ and $s \in \mathbb{C}$,
$$F(s)(\omega) = \mathcal{L}\{X(\omega)\}(s) = \int_0^\infty e^{-st} X_t(\omega)\, dt,$$
defined directly via the canonical unilateral Laplace transform
`LaplaceTransform.laplaceTransform`. -/
def processLaplaceTransform (X : ℝ≥0 → Ω → ℝ) (s : ℂ) (ω : Ω) : ℂ :=
  LaplaceTransform.laplaceTransform (fun t : ℝ ↦ X t.toNNReal ω) s

/-- Unfolding lemma for `processLaplaceTransform`. -/
theorem processLaplaceTransform_def (X : ℝ≥0 → Ω → ℝ) (s : ℂ) (ω : Ω) :
    processLaplaceTransform X s ω =
      ∫ t in Ioi (0 : ℝ), cexp (-s * (t : ℂ)) * (X t.toNNReal ω : ℂ) := by
  rfl

/-- **$D$-dimensional pathwise Laplace transform of a vector-valued stochastic process**
(Section 2.3, lines 228–235):
for $X : \mathbb{R}_+ \to \Omega \to (\mathrm{Fin}\, D \to \mathbb{R})$ and
$\mathbf{s} : \mathrm{Fin}\, D \to \mathbb{C}$,
$$\mathbf{F}(\mathbf{s})(\omega)_d = \int_0^\infty e^{-s_d t} X_{t,d}(\omega)\, dt.$$ -/
def vecProcessLaplaceTransform {D : ℕ} (X : ℝ≥0 → Ω → Fin D → ℝ) (s : Fin D → ℂ) (ω : Ω) :
    Fin D → ℂ :=
  vecTrajectoryLaplaceTransform (fun t : ℝ ↦ X t.toNNReal ω) s

/-- Unfolding lemma for `vecProcessLaplaceTransform`. -/
theorem vecProcessLaplaceTransform_def {D : ℕ} (X : ℝ≥0 → Ω → Fin D → ℝ) (s : Fin D → ℂ)
    (ω : Ω) :
    vecProcessLaplaceTransform X s ω =
      fun d ↦ processLaplaceTransform (fun t ω' ↦ X t ω' d) (s d) ω := by
  simp only [vecProcessLaplaceTransform, vecTrajectoryLaplaceTransform_def]
  rfl

/-- Componentwise evaluation of `vecProcessLaplaceTransform`. -/
@[simp, grind =]
theorem vecProcessLaplaceTransform_apply {D : ℕ} (X : ℝ≥0 → Ω → Fin D → ℝ) (s : Fin D → ℂ)
    (ω : Ω) (d : Fin D) :
    vecProcessLaplaceTransform X s ω d =
      processLaplaceTransform (fun t ω' ↦ X t ω' d) (s d) ω := by
  simp only [vecProcessLaplaceTransform, vecTrajectoryLaplaceTransform_apply]
  rfl

/-- **Pathwise Laplace transform of a Geometric Brownian Motion** (Section 2.4):
for a Geometric Brownian Motion $X_t = X_0 \exp((\mu - \sigma^2 / 2)t + \sigma B_t)$ and
$s \in \mathbb{C}$,
$$F(s)(\omega) = \int_0^\infty e^{-st} X_t(\omega)\, dt.$$ -/
def gbmLaplaceTransform (X₀ μ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (s : ℂ) (ω : Ω) : ℂ :=
  processLaplaceTransform (geometricBrownianMotion X₀ μ σ B) s ω

/-- Unfolding lemma for `gbmLaplaceTransform`. -/
theorem gbmLaplaceTransform_def (X₀ μ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (s : ℂ) (ω : Ω) :
    gbmLaplaceTransform X₀ μ σ B s ω =
      ∫ t in Ioi (0 : ℝ),
        cexp (-s * (t : ℂ)) * (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ) := by
  rfl

end ProcessLaplace

/-! ### Joint product measurability of almost-surely continuous processes -/

section ProductMeasurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private noncomputable def leftSampleGrid (n : ℕ) (t : ℝ) : ℝ≥0 :=
  (⌊(t.toNNReal : ℝ) * (n + 1 : ℝ)⌋₊ : ℝ≥0) / (n + 1 : ℝ≥0)

private lemma tendsto_leftSampleGrid (t : ℝ) :
    Tendsto (fun n : ℕ ↦ leftSampleGrid n t) atTop (𝓝 t.toNNReal) := by
  apply NNReal.tendsto_coe.mp
  simpa only [Function.comp_def, leftSampleGrid, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_add, NNReal.coe_one, Nat.cast_add, Nat.cast_one] using
    (tendsto_nat_floor_mul_div_atTop t.toNNReal.coe_nonneg).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))

private lemma measurable_gridApproxComp {α : Type*} [MeasurableSpace α] {φ : α → ℝ}
    (hφ : Measurable φ) {F : ℕ → Ω → ℝ} (hF : ∀ k, Measurable (F k)) (n : ℕ) :
    Measurable (fun p : α × Ω ↦ F ⌊((φ p.1).toNNReal : ℝ) * (n + 1 : ℝ)⌋₊ p.2) := by
  have hunc : StronglyMeasurable (Function.uncurry F) :=
    stronglyMeasurable_uncurry_of_countable fun k ↦ (hF k).stronglyMeasurable
  have hidx : Measurable (fun p : α × Ω ↦ (⌊((φ p.1).toNNReal : ℝ) * (n + 1 : ℝ)⌋₊, p.2)) :=
    ((((NNReal.continuous_coe.comp continuous_real_toNNReal).measurable.comp hφ).comp
      measurable_fst).mul_const (n + 1 : ℝ)).nat_floor.prodMk measurable_snd
  exact hunc.measurable.comp hidx

/-- Any stochastic process $Y : \mathbb{R}_+ \to \Omega \to \mathbb{R}$ that is pointwise
`AEMeasurable` and has almost-surely continuous sample paths composes with any measurable time map
$\varphi : \alpha \to \mathbb{R}$ to an `AEMeasurable` map on $\alpha \times \Omega$ under
$\mu \times P$. -/
theorem aemeasurable_comp_of_ae_continuous {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Y : ℝ≥0 → Ω → ℝ} (hYm : ∀ t : ℝ≥0, AEMeasurable (Y t) P)
    (hYc : ∀ᵐ ω ∂P, Continuous (Y · ω)) {φ : α → ℝ} (hφ : Measurable φ) :
    AEMeasurable (fun p : α × Ω ↦ Y (φ p.1).toNNReal p.2) (μ.prod P) := by
  let r (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (n + 1 : ℝ≥0)
  let Ymk (n k : ℕ) : Ω → ℝ := (hYm (r n k)).mk (Y (r n k))
  have hYmk_meas (n k : ℕ) : Measurable (Ymk n k) := (hYm (r n k)).measurable_mk
  have hYmk_ae (n k : ℕ) : Y (r n k) =ᵐ[P] Ymk n k := (hYm (r n k)).ae_eq_mk
  have hg_meas (n : ℕ) :
      Measurable (fun p : α × Ω ↦ Ymk n ⌊((φ p.1).toNNReal : ℝ) * (n + 1 : ℝ)⌋₊ p.2) :=
    measurable_gridApproxComp hφ (hYmk_meas n) n
  have hae_all : ∀ᵐ ω ∂P, Continuous (Y · ω) ∧ ∀ n k : ℕ, Y (r n k) ω = Ymk n k ω :=
    hYc.and (ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ hYmk_ae n k)
  have hae_prod : ∀ᵐ p : α × Ω ∂(μ.prod P),
      Continuous (Y · p.2) ∧ ∀ n k : ℕ, Y (r n k) p.2 = Ymk n k p.2 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_all
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hg_meas n).aemeasurable) ?_
  filter_upwards [hae_prod] with p ⟨hcont, hmk_eq⟩
  have hgev (n : ℕ) :
      Ymk n ⌊((φ p.1).toNNReal : ℝ) * (n + 1 : ℝ)⌋₊ p.2 = Y (leftSampleGrid n (φ p.1)) p.2 :=
    (hmk_eq n ⌊((φ p.1).toNNReal : ℝ) * (n + 1 : ℝ)⌋₊).symm
  simp_rw [hgev]
  exact (hcont.tendsto (φ p.1).toNNReal).comp (tendsto_leftSampleGrid (φ p.1))

/-- Any stochastic process $Y : \mathbb{R}_+ \to \Omega \to \mathbb{R}$ that is pointwise
`AEMeasurable` and has almost-surely continuous sample paths is jointly `AEMeasurable` on
$\mathbb{R} \times \Omega$ under $\mu \times P$. -/
theorem aemeasurable_uncurry_of_ae_continuous {μ : Measure ℝ}
    {Y : ℝ≥0 → Ω → ℝ} (hYm : ∀ t : ℝ≥0, AEMeasurable (Y t) P)
    (hYc : ∀ᵐ ω ∂P, Continuous (Y · ω)) :
    AEMeasurable (fun p : ℝ × Ω ↦ Y p.1.toNNReal p.2) (μ.prod P) :=
  aemeasurable_comp_of_ae_continuous hYm hYc measurable_id

/-- Joint product `AEMeasurable` property of a standard Brownian motion composed with a measurable
time map $\varphi : \alpha \to \mathbb{R}$. -/
theorem aemeasurable_comp_brownian {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hB : IsBrownianReal B P) {φ : α → ℝ} (hφ : Measurable φ) :
    AEMeasurable (fun p : α × Ω ↦ B (φ p.1).toNNReal p.2) (μ.prod P) :=
  aemeasurable_comp_of_ae_continuous hB.aemeasurable hB.cont hφ

/-- Joint product `AEMeasurable` property of a standard Brownian motion `IsBrownianReal B P` on
$\mathbb{R} \times \Omega$. -/
theorem aemeasurable_uncurry_brownian (hB : IsBrownianReal B P) {μ : Measure ℝ} :
    AEMeasurable (fun p : ℝ × Ω ↦ B p.1.toNNReal p.2) (μ.prod P) :=
  aemeasurable_uncurry_of_ae_continuous hB.aemeasurable hB.cont

/-- Joint product `AEMeasurable` property of a Geometric Brownian Motion composed with a measurable
time map $\varphi : \alpha \to \mathbb{R}$. -/
theorem aemeasurable_comp_geometricBrownianMotion {α : Type*} [MeasurableSpace α]
    {ν : Measure α} (hB : IsBrownianReal B P) (X₀ μ σ : ℝ)
    {φ : α → ℝ} (hφ : Measurable φ) :
    AEMeasurable (fun p : α × Ω ↦ geometricBrownianMotion X₀ μ σ B (φ p.1).toNNReal p.2)
      (ν.prod P) := by
  simp_rw [geometricBrownianMotion_def]
  have ht : AEMeasurable (fun p : α × Ω ↦ ((φ p.1).toNNReal : ℝ)) (ν.prod P) :=
    (((NNReal.continuous_coe.comp continuous_real_toNNReal).measurable.comp hφ).comp
      measurable_fst).aemeasurable
  have hBt : AEMeasurable (fun p : α × Ω ↦ B (φ p.1).toNNReal p.2) (ν.prod P) :=
    aemeasurable_comp_brownian hB hφ
  exact ((ht.const_mul (μ - σ ^ 2 / 2)).add (hBt.const_mul σ)).exp.const_mul X₀

/-- Joint product `AEMeasurable` property of a Geometric Brownian Motion on
$\mathbb{R} \times \Omega$. -/
theorem aemeasurable_uncurry_geometricBrownianMotion (hB : IsBrownianReal B P)
    (X₀ μ σ : ℝ) {ν : Measure ℝ} :
    AEMeasurable (fun p : ℝ × Ω ↦ geometricBrownianMotion X₀ μ σ B p.1.toNNReal p.2)
      (ν.prod P) :=
  aemeasurable_comp_geometricBrownianMotion hB X₀ μ σ measurable_id

/-- **Measurability of the scalar stochastic process Laplace transform** (Section 2.3, lines
230–234): for any pointwise `AEMeasurable`, almost-surely continuous real stochastic process $X$ on
a $\sigma$-finite (in particular probability) space $(\Omega, \mathcal{F}, P)$ and any
$s \in \mathbb{C}$, the pathwise Laplace transform $\omega \mapsto F(s)(\omega)$ is a measurable
(`AEStronglyMeasurable`) $\mathbb{C}$-valued random variable. -/
theorem aestronglyMeasurable_processLaplaceTransform [SFinite P]
    {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t : ℝ≥0, AEMeasurable (X t) P)
    (hXc : ∀ᵐ ω ∂P, Continuous (X · ω)) (s : ℂ) :
    AEStronglyMeasurable (processLaplaceTransform X s) P := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hm : AEStronglyMeasurable
      (fun p : ℝ × Ω ↦ cexp (-s * (p.1 : ℂ)) * (X p.1.toNNReal p.2 : ℂ)) (ν.prod P) := by
    have h1 : Measurable (fun p : ℝ × Ω ↦ cexp (-s * (p.1 : ℂ))) := by fun_prop
    have h2 : AEMeasurable (fun p : ℝ × Ω ↦ (X p.1.toNNReal p.2 : ℂ)) (ν.prod P) :=
      Complex.measurable_ofReal.comp_aemeasurable (aemeasurable_uncurry_of_ae_continuous hXm hXc)
    exact (h1.aemeasurable.mul h2).aestronglyMeasurable
  have hswap : AEStronglyMeasurable
      (fun q : Ω × ℝ ↦ cexp (-s * (q.2 : ℂ)) * (X q.2.toNNReal q.1 : ℂ)) (P.prod ν) :=
    hm.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  have hfun : processLaplaceTransform X s =
      fun ω ↦ ∫ t, cexp (-s * (t : ℂ)) * (X t.toNNReal ω : ℂ) ∂ν := by
    ext ω
    rw [processLaplaceTransform_def]
  rw [hfun]
  exact hswap.integral_prod_right'

/-- **Measurability of the $D$-dimensional stochastic process Laplace transform** (Section 2.3,
lines 228–234): for any pointwise `AEMeasurable`, almost-surely continuous $\mathbb{R}^D$-valued
stochastic process $X$ on a $\sigma$-finite (in particular probability) space
$(\Omega, \mathcal{F}, P)$ and any $\mathbf{s} \in \mathbb{C}^D$,
$\omega \mapsto \mathbf{F}(\mathbf{s})(\omega)$ is an `AEStronglyMeasurable`
$\mathbb{C}^D$-valued random variable. -/
theorem aestronglyMeasurable_vecProcessLaplaceTransform [SFinite P] {D : ℕ}
    {X : ℝ≥0 → Ω → Fin D → ℝ} (hXm : ∀ t : ℝ≥0, AEMeasurable (X t) P)
    (hXc : ∀ᵐ ω ∂P, Continuous (X · ω)) (s : Fin D → ℂ) :
    AEStronglyMeasurable (vecProcessLaplaceTransform X s) P := by
  refine (aemeasurable_pi_iff.mpr fun d ↦ ?_).aestronglyMeasurable
  have hXm_d : ∀ t : ℝ≥0, AEMeasurable (fun ω ↦ X t ω d) P :=
    fun t ↦ (measurable_pi_apply d).comp_aemeasurable (hXm t)
  have hXc_d : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω d) :=
    hXc.mono fun _ hcont ↦ (continuous_apply d).comp hcont
  simpa [vecProcessLaplaceTransform_apply] using
    (aestronglyMeasurable_processLaplaceTransform hXm_d hXc_d (s d)).aemeasurable

end ProductMeasurability

/-! ### Section 2.4: Theorem 2.3, Part 1 — Expectation of $F(s)$ -/

section TheoremGBMExpectation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Pointwise norm of the Geometric Brownian Motion Laplace integrand:
$$\|e^{-st} X_t(\omega)\| = \mathrm{geometricBrownianMotion}\ |X_0|\ \mu\ \sigma\ B\ t\ \omega
\cdot e^{-\mathrm{Re}(s)t}.$$ -/
theorem norm_gbmLaplaceIntegrand_eq (X₀ μ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (s : ℂ) (t : ℝ) (ω : Ω) :
    ‖cexp (-s * (t : ℂ)) * (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ)‖ =
      geometricBrownianMotion |X₀| μ σ B t.toNNReal ω * rexp (-s.re * t) := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_geometricBrownianMotion, mul_comm]
  congr 2
  simp

/-- **Fubini joint integrability condition in the proof of Theorem 2.3 (`\label{theorem:gbm}`,
line 259)**:
for any Geometric Brownian Motion $X$ with parameters $X_0, \mu, \sigma \in \mathbb{R}$ driven by
`hB : IsBrownianReal B P` and any $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \mu$, the map
$(t, \omega) \mapsto e^{-st} X_t(\omega)$ is integrable on $(0, \infty) \times \Omega$ with respect
to $(\mathrm{volume}.\mathrm{restrict}\, (\mathrm{Ioi}\, 0)).\mathrm{prod}\, P$. -/
theorem integrable_uncurry_gbmLaplaceIntegrand (hB : IsBrownianReal B P) (X₀ μ σ : ℝ)
    {s : ℂ} (hs : μ < s.re) :
    Integrable
      (fun p : ℝ × Ω ↦
        cexp (-s * (p.1 : ℂ)) * (geometricBrownianMotion X₀ μ σ B p.1.toNNReal p.2 : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hm : AEStronglyMeasurable
      (fun p : ℝ × Ω ↦
        cexp (-s * (p.1 : ℂ)) * (geometricBrownianMotion X₀ μ σ B p.1.toNNReal p.2 : ℂ))
      (ν.prod P) := by
    have h1 : Measurable (fun p : ℝ × Ω ↦ cexp (-s * (p.1 : ℂ))) := by fun_prop
    have h2 : AEMeasurable
        (fun p : ℝ × Ω ↦ (geometricBrownianMotion X₀ μ σ B p.1.toNNReal p.2 : ℂ)) (ν.prod P) :=
      Complex.measurable_ofReal.comp_aemeasurable
        (aemeasurable_uncurry_geometricBrownianMotion hB X₀ μ σ)
    exact (h1.aemeasurable.mul h2).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  have hae_int : ∀ᵐ (t : ℝ) ∂ν, Integrable
      (fun ω : Ω ↦ cexp (-s * (t : ℂ)) * (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ))
      P := by
    refine ae_of_all ν fun t ↦ ?_
    exact ((hB.integrable_geometricBrownianMotion X₀ μ σ t.toNNReal).ofReal).const_mul _
  refine ⟨hae_int, ?_⟩
  have hnorm_eq : ∀ᵐ (t : ℝ) ∂ν,
      (∫ ω : Ω,
        ‖cexp (-s * (t : ℂ)) * (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ)‖ ∂P) =
        |X₀| * rexp (-(s.re - μ) * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    simp_rw [norm_gbmLaplaceIntegrand_eq X₀ μ σ B s t]
    rw [integral_mul_const, integral_geometricBrownianMotion_eq hB.toIsPreBrownianReal,
      Real.coe_toNNReal t ht.le, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [integrable_congr hnorm_eq]
  change IntegrableOn (fun t : ℝ ↦ |X₀| * rexp (-(s.re - μ) * t)) (Ioi (0 : ℝ))
  exact (integrableOn_exp_mul_Ioi (by linarith : -(s.re - μ) < 0) 0).const_mul |X₀|

/-- **Almost-sure pathwise integrability of the GBM Laplace integrand**:
for $\mathrm{Re}(s) > \mu$ and $P$-almost every $\omega \in \Omega$,
$t \mapsto e^{-st} X_t(\omega)$ is integrable on $(0, \infty)$. -/
theorem ae_integrableOn_gbmLaplaceIntegrand (hB : IsBrownianReal B P) (X₀ μ σ : ℝ)
    {s : ℂ} (hs : μ < s.re) :
    ∀ᵐ ω ∂P, IntegrableOn
      (fun t : ℝ ↦ cexp (-s * (t : ℂ)) * (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ))
      (Ioi (0 : ℝ)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact (integrable_uncurry_gbmLaplaceIntegrand hB X₀ μ σ hs).prod_left_ae

/-- **Bochner integrability of the GBM Laplace transform $F(s)$**:
for $\mathrm{Re}(s) > \mu$, $\omega \mapsto F(s)(\omega)$ is integrable under $P$. -/
theorem integrable_gbmLaplaceTransform (hB : IsBrownianReal B P) (X₀ μ σ : ℝ)
    {s : ℂ} (hs : μ < s.re) :
    Integrable (gbmLaplaceTransform X₀ μ σ B s) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact (integrable_uncurry_gbmLaplaceIntegrand hB X₀ μ σ hs).integral_prod_right

/-- **Theorem 2.3, Part 1 (`\label{theorem:gbm}`, line 242): Expectation of the Laplace Transform
of a Geometric Brownian Motion**.
Let $X$ be a Geometric Brownian Motion with parameters $X_0, \mu, \sigma \in \mathbb{R}$ driven by
a standard Brownian motion `hB : IsBrownianReal B P`. For all $s \in \mathbb{C}$ satisfying
$\mathrm{Re}(s) > \mu$,
$$\mathbb{E}\left[F(s)\right] = \frac{X_0}{s - \mu}.$$ -/
theorem integral_gbmLaplaceTransform (hB : IsBrownianReal B P) (X₀ μ σ : ℝ)
    {s : ℂ} (hs : μ < s.re) :
    ∫ ω, gbmLaplaceTransform X₀ μ σ B s ω ∂P = (X₀ : ℂ) / (s - (μ : ℂ)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hint := integrable_uncurry_gbmLaplaceIntegrand hB X₀ μ σ hs
  have hfub :
      (∫ ω : Ω,
        (∫ t in Ioi (0 : ℝ),
          cexp (-s * (t : ℂ)) * (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ)) ∂P) =
      ∫ t in Ioi (0 : ℝ),
        (∫ ω : Ω,
          cexp (-s * (t : ℂ)) * (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ) ∂P) := by
    rw [← integral_prod_symm _ hint, integral_prod _ hint]
  simp_rw [gbmLaplaceTransform_def]
  rw [hfub, ← laplaceTransform_exp_mul X₀ μ hs, LaplaceTransform.laplaceTransform_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [integral_const_mul, integral_complex_ofReal,
    integral_geometricBrownianMotion_eq hB.toIsPreBrownianReal, Real.coe_toNNReal t ht.le]

end TheoremGBMExpectation

/-! ### Section 2.4: Theorem 2.3, Part 2 — Cauchy–Schwarz Variance Bounds -/

section TheoremGBMCauchySchwarz

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Cauchy–Schwarz inequality for square-integrable real functions on a measure space:
$$\left(\int t, f(t) g(t)\, \partial\nu\right)^2 \le
  \left(\int t, f(t)^2\, \partial\nu\right) \left(\int t, g(t)^2\, \partial\nu\right).$$ -/
theorem sq_integral_mul_le_integral_sq_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    (∫ t, f t * g t ∂ν) ^ 2 ≤ (∫ t, f t ^ 2 ∂ν) * (∫ t, g t ^ 2 ∂ν) := by
  have hinner : ∫ t, f t * g t ∂ν = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t hft hgt
    simp [hft, hgt, mul_comm]
  have hnorm_f : ‖hf.toLp f‖ ^ 2 = ∫ t, f t ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with t hft
    simp [hft, sq]
  have hnorm_g : ‖hg.toLp g‖ ^ 2 = ∫ t, g t ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with t hgt
    simp [hgt, sq]
  rw [hinner, ← hnorm_f, ← hnorm_g, ← mul_pow]
  have hcs := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rwa [sq_abs] at hsq

private lemma integral_Ici_exp_neg_two_mul {a : ℝ} (ha : 0 < a) :
    ∫ t in Ici (0 : ℝ), rexp (-2 * a * t) = 1 / (2 * a) := by
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith : -2 * a < 0)]
  simp only [mul_zero, Real.exp_zero]
  ring

private lemma memLp_two_exp_neg_mul_Ici {a : ℝ} (ha : 0 < a) (c : ℝ) :
    MemLp (fun t : ℝ ↦ c * rexp (-a * t)) 2 (volume.restrict (Ici (0 : ℝ))) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ c * rexp (-a * t))
      (volume.restrict (Ici (0 : ℝ))) :=
    (by fun_prop : Continuous _).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  have hsq : (fun t : ℝ ↦ (c * rexp (-a * t)) ^ 2) =
      fun t : ℝ ↦ c ^ 2 * rexp (-2 * a * t) := by
    ext t
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hsq]
  change IntegrableOn (fun t : ℝ ↦ c ^ 2 * rexp (-2 * a * t)) (Ici (0 : ℝ))
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_Ioi (by linarith : -2 * a < 0) 0).const_mul (c ^ 2)

/-- Joint integrability of the squared stochastic factor
$(t, \omega) \mapsto \exp((2\mu - \sigma^2 - 2\beta)t + 2\sigma B_{t.\mathrm{toNNReal}}(\omega))$
on $[0, \infty) \times \Omega$ whenever $\beta > \mu + \frac{\sigma^2}{2}$. -/
private lemma integrable_uncurry_sq_stochastic_factor (hB : IsBrownianReal B P) (μ σ : ℝ)
    {β : ℝ} (hβ : μ + σ ^ 2 / 2 < β) :
    Integrable
      (fun p : ℝ × Ω ↦
        rexp ((2 * μ - σ ^ 2 - 2 * β) * p.1 + 2 * σ * B p.1.toNNReal p.2))
      ((volume.restrict (Ici (0 : ℝ))).prod P) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let ν : Measure ℝ := volume.restrict (Ici (0 : ℝ))
  have hm : AEStronglyMeasurable
      (fun p : ℝ × Ω ↦
        rexp ((2 * μ - σ ^ 2 - 2 * β) * p.1 + 2 * σ * B p.1.toNNReal p.2))
      (ν.prod P) := by
    have h1 : AEMeasurable (fun p : ℝ × Ω ↦ p.1) (ν.prod P) := measurable_fst.aemeasurable
    have h2 : AEMeasurable (fun p : ℝ × Ω ↦ B p.1.toNNReal p.2) (ν.prod P) :=
      aemeasurable_uncurry_brownian hB
    exact (((h1.const_mul (2 * μ - σ ^ 2 - 2 * β)).add
      (h2.const_mul (2 * σ))).exp).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  have hae_int : ∀ᵐ (t : ℝ) ∂ν, Integrable
      (fun ω : Ω ↦ rexp ((2 * μ - σ ^ 2 - 2 * β) * t + 2 * σ * B t.toNNReal ω)) P := by
    refine ae_of_all ν fun t ↦ ?_
    have hrew : (fun ω : Ω ↦ rexp ((2 * μ - σ ^ 2 - 2 * β) * t + 2 * σ * B t.toNNReal ω)) =
        fun ω : Ω ↦ rexp ((2 * μ - σ ^ 2 - 2 * β) * t) * rexp (2 * σ * B t.toNNReal ω) := by
      ext ω
      exact Real.exp_add _ _
    rw [hrew]
    exact (hB.integrable_exp_mul_eval (2 * σ) t.toNNReal).const_mul _
  refine ⟨hae_int, ?_⟩
  have hnorm_eq : ∀ᵐ (t : ℝ) ∂ν,
      (∫ ω : Ω, ‖rexp ((2 * μ - σ ^ 2 - 2 * β) * t + 2 * σ * B t.toNNReal ω)‖ ∂P) =
        rexp (-2 * (β - μ - σ ^ 2 / 2) * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 0 ≤ t)
    have hrew : (fun ω : Ω ↦ ‖rexp ((2 * μ - σ ^ 2 - 2 * β) * t + 2 * σ * B t.toNNReal ω)‖) =
        fun ω : Ω ↦ rexp ((2 * μ - σ ^ 2 - 2 * β) * t) * rexp (2 * σ * B t.toNNReal ω) := by
      ext ω
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_add]
    rw [integral_congr_ae (.of_forall (congrFun hrew)), integral_const_mul,
      integral_exp_mul_brownian_eval hB.toIsPreBrownianReal (2 * σ) t.toNNReal,
      Real.coe_toNNReal t ht, ← Real.exp_add]
    congr 1
    ring
  rw [integrable_congr hnorm_eq]
  change IntegrableOn (fun t : ℝ ↦ rexp (-2 * (β - μ - σ ^ 2 / 2) * t)) (Ici (0 : ℝ))
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_Ioi (by linarith : -2 * (β - μ - σ ^ 2 / 2) < 0) 0

/-- Expected integral of the squared stochastic factor over $[0, \infty)$:
$$\mathbb{E}\left[\int_0^\infty e^{(2\mu - \sigma^2 - 2\beta)t + 2\sigma B_t}\, dt\right] =
\frac{1}{2(\beta - \mu - \frac{\sigma^2}{2})}.$$ -/
private lemma integral_integral_sq_stochastic_factor (hB : IsBrownianReal B P) (μ σ : ℝ)
    {β : ℝ} (hβ : μ + σ ^ 2 / 2 < β) :
    (∫ ω : Ω,
      (∫ t in Ici (0 : ℝ), rexp ((2 * μ - σ ^ 2 - 2 * β) * t + 2 * σ * B t.toNNReal ω)) ∂P) =
      1 / (2 * (β - μ - σ ^ 2 / 2)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hint := integrable_uncurry_sq_stochastic_factor hB μ σ hβ
  have hfub :
      (∫ ω : Ω,
        (∫ t in Ici (0 : ℝ), rexp ((2 * μ - σ ^ 2 - 2 * β) * t + 2 * σ * B t.toNNReal ω)) ∂P) =
      ∫ t in Ici (0 : ℝ),
        ∫ ω : Ω, rexp ((2 * μ - σ ^ 2 - 2 * β) * t + 2 * σ * B t.toNNReal ω) ∂P := by
    rw [← integral_prod_symm _ hint, integral_prod _ hint]
  rw [hfub, ← integral_Ici_exp_neg_two_mul (by linarith : 0 < β - μ - σ ^ 2 / 2)]
  refine setIntegral_congr_fun measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_
  have hrew : (fun ω : Ω ↦ rexp ((2 * μ - σ ^ 2 - 2 * β) * t + 2 * σ * B t.toNNReal ω)) =
      fun ω : Ω ↦ rexp ((2 * μ - σ ^ 2 - 2 * β) * t) * rexp (2 * σ * B t.toNNReal ω) := by
    ext ω
    exact Real.exp_add _ _
  rw [integral_congr_ae (.of_forall (congrFun hrew)), integral_const_mul,
    integral_exp_mul_brownian_eval hB.toIsPreBrownianReal (2 * σ) t.toNNReal,
    Real.coe_toNNReal t ht, ← Real.exp_add]
  congr 1
  ring

/-- Almost-sure Cauchy–Schwarz pointwise bound on $\|F(s)(\omega)\|^2$:
for any $\alpha > 0$ and $\beta = \mathrm{Re}(s) - \alpha$ with $\beta > \mu + \frac{\sigma^2}{2}$,
$$\|F(s)(\omega)\|^2 \le \frac{X_0^2}{2\alpha}
\int_0^\infty e^{(2\mu - \sigma^2 - 2\beta)t + 2\sigma B_t(\omega)}\, dt.$$ -/
private lemma ae_norm_sq_gbmLaplaceTransform_le_cauchy_schwarz (hB : IsBrownianReal B P)
    (X₀ μ σ : ℝ) {s : ℂ} {α : ℝ} (hα : 0 < α) (hβ : μ + σ ^ 2 / 2 < s.re - α) :
    ∀ᵐ ω ∂P,
      ‖gbmLaplaceTransform X₀ μ σ B s ω‖ ^ 2 ≤
        (X₀ ^ 2 / (2 * α)) *
          ∫ t in Ici (0 : ℝ),
            rexp ((2 * μ - σ ^ 2 - 2 * (s.re - α)) * t + 2 * σ * B t.toNNReal ω) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let ν : Measure ℝ := volume.restrict (Ici (0 : ℝ))
  let β : ℝ := s.re - α
  have hsq_ae : ∀ᵐ ω ∂P, Integrable
      (fun t : ℝ ↦ rexp ((2 * μ - σ ^ 2 - 2 * β) * t + 2 * σ * B t.toNNReal ω)) ν :=
    (integrable_uncurry_sq_stochastic_factor hB μ σ hβ).prod_left_ae
  filter_upwards [hsq_ae, hB.cont] with ω hω_int hω_cont
  let f : ℝ → ℝ := fun t ↦ |X₀| * rexp (-α * t)
  let g : ℝ → ℝ := fun t ↦ rexp ((μ - σ ^ 2 / 2 - β) * t + σ * B t.toNNReal ω)
  have hf_lp : MemLp f 2 ν := memLp_two_exp_neg_mul_Ici hα |X₀|
  have hg_meas : AEStronglyMeasurable g ν := by
    have hcont : Continuous g := by fun_prop
    exact hcont.aestronglyMeasurable
  have hg_sq : (fun t : ℝ ↦ g t ^ 2) =
      fun t : ℝ ↦ rexp ((2 * μ - σ ^ 2 - 2 * β) * t + 2 * σ * B t.toNNReal ω) := by
    ext t
    dsimp [g]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hg_lp : MemLp g 2 ν := by
    rw [memLp_two_iff_integrable_sq hg_meas, hg_sq]
    exact hω_int
  have hnorm_le : ‖gbmLaplaceTransform X₀ μ σ B s ω‖ ≤ ∫ t, f t * g t ∂ν := by
    rw [gbmLaplaceTransform_def, ← integral_Ici_eq_integral_Ioi]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_
    rw [norm_gbmLaplaceIntegrand_eq X₀ μ σ B s t ω, geometricBrownianMotion_def,
      Real.coe_toNNReal t ht]
    dsimp [f, g, β]
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hf_lp hg_lp
  have hf_int : ∫ t, f t ^ 2 ∂ν = X₀ ^ 2 / (2 * α) := by
    have hfsq : (fun t : ℝ ↦ f t ^ 2) = fun t : ℝ ↦ X₀ ^ 2 * rexp (-2 * α * t) := by
      ext t
      dsimp [f]
      rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
      congr 2
      ring
    simp_rw [hfsq]
    change ∫ t in Ici (0 : ℝ), X₀ ^ 2 * rexp (-2 * α * t) = X₀ ^ 2 / (2 * α)
    rw [integral_const_mul, integral_Ici_exp_neg_two_mul hα]
    ring
  calc ‖gbmLaplaceTransform X₀ μ σ B s ω‖ ^ 2
      ≤ (∫ t, f t * g t ∂ν) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ ≤ (∫ t, f t ^ 2 ∂ν) * (∫ t, g t ^ 2 ∂ν) := hcs
    _ = (X₀ ^ 2 / (2 * α)) *
          ∫ t in Ici (0 : ℝ),
            rexp ((2 * μ - σ ^ 2 - 2 * (s.re - α)) * t + 2 * σ * B t.toNNReal ω) := by
        rw [hf_int, hg_sq]

/-- **Square-integrability (`MemLp _ 2 P`) of $\|F(s)\|$ for
$\mathrm{Re}(s) > \mu + \sigma^2 / 2$**:
for any Geometric Brownian Motion $X$ driven by `hB : IsBrownianReal B P` and any $s \in \mathbb{C}$
with $\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2}$, the random variable
$\omega \mapsto \|F(s)(\omega)\|$ belongs to $L^2(P)$. -/
theorem memLp_two_norm_gbmLaplaceTransform (hB : IsBrownianReal B P) (X₀ μ σ : ℝ)
    {s : ℂ} (hs : μ + σ ^ 2 / 2 < s.re) :
    MemLp (fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖) 2 P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hs_mu : μ < s.re := by nlinarith [sq_nonneg σ]
  have hm : AEStronglyMeasurable (fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖) P :=
    (integrable_gbmLaplaceTransform hB X₀ μ σ hs_mu).aestronglyMeasurable.norm
  rw [memLp_two_iff_integrable_sq hm]
  let α : ℝ := (s.re - (μ + σ ^ 2 / 2)) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hβ : μ + σ ^ 2 / 2 < s.re - α := by dsimp [α]; linarith
  have hdom : Integrable
      (fun ω : Ω ↦ (X₀ ^ 2 / (2 * α)) *
        ∫ t in Ici (0 : ℝ),
          rexp ((2 * μ - σ ^ 2 - 2 * (s.re - α)) * t + 2 * σ * B t.toNNReal ω)) P :=
    ((integrable_uncurry_sq_stochastic_factor hB μ σ hβ).integral_prod_right).const_mul _
  refine Integrable.mono' hdom (hm.pow 2) ?_
  filter_upwards [ae_norm_sq_gbmLaplaceTransform_le_cauchy_schwarz hB X₀ μ σ hα hβ] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hω

/-- **Master Cauchy–Schwarz Second-Moment Bound for the GBM Laplace Transform
(Theorem 2.3 `\label{theorem:gbm}`, proof lines 263–271)**:
for any splitting rate $\alpha > 0$ with $\mathrm{Re}(s) - \alpha > \mu + \frac{\sigma^2}{2}$,
$$\mathbb{E}\left[\|F(s)\|^2\right] \le
  \frac{X_0^2}{4\alpha\left(\mathrm{Re}(s) - \alpha - \mu - \frac{\sigma^2}{2}\right)}.$$ -/
theorem integral_norm_sq_gbmLaplaceTransform_le_cauchy_schwarz (hB : IsBrownianReal B P)
    (X₀ μ σ : ℝ) {s : ℂ} {α : ℝ} (hα : 0 < α) (hβ : μ + σ ^ 2 / 2 < s.re - α) :
    ∫ ω, ‖gbmLaplaceTransform X₀ μ σ B s ω‖ ^ 2 ∂P ≤
      X₀ ^ 2 / (4 * α * (s.re - α - μ - σ ^ 2 / 2)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hs : μ + σ ^ 2 / 2 < s.re := by linarith
  have hint_lhs : Integrable (fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖ ^ 2) P :=
    (memLp_two_norm_gbmLaplaceTransform hB X₀ μ σ hs).integrable_sq
  have hint_rhs : Integrable
      (fun ω : Ω ↦ (X₀ ^ 2 / (2 * α)) *
        ∫ t in Ici (0 : ℝ),
          rexp ((2 * μ - σ ^ 2 - 2 * (s.re - α)) * t + 2 * σ * B t.toNNReal ω)) P :=
    ((integrable_uncurry_sq_stochastic_factor hB μ σ hβ).integral_prod_right).const_mul _
  calc ∫ ω, ‖gbmLaplaceTransform X₀ μ σ B s ω‖ ^ 2 ∂P
      ≤ ∫ ω, (X₀ ^ 2 / (2 * α)) *
          (∫ t in Ici (0 : ℝ),
            rexp ((2 * μ - σ ^ 2 - 2 * (s.re - α)) * t + 2 * σ * B t.toNNReal ω)) ∂P :=
        integral_mono_ae hint_lhs hint_rhs
          (ae_norm_sq_gbmLaplaceTransform_le_cauchy_schwarz hB X₀ μ σ hα hβ)
    _ = (X₀ ^ 2 / (2 * α)) * (1 / (2 * (s.re - α - μ - σ ^ 2 / 2))) := by
        rw [integral_const_mul, integral_integral_sq_stochastic_factor hB μ σ hβ]
    _ = X₀ ^ 2 / (4 * α * (s.re - α - μ - σ ^ 2 / 2)) := by
        rw [div_mul_div_comm, mul_one]
        congr 1
        ring

/-- **Master Cauchy–Schwarz Variance Bound for the GBM Laplace Transform
(Theorem 2.3 `\label{theorem:gbm}`, Part 2)**:
for any splitting rate $\alpha > 0$ with $\mathrm{Re}(s) - \alpha > \mu + \frac{\sigma^2}{2}$,
$$\mathbb{V}\left[\|F(s)\|\right] \le
  \frac{X_0^2}{4\alpha\left(\mathrm{Re}(s) - \alpha - \mu - \frac{\sigma^2}{2}\right)}.$$ -/
theorem variance_norm_gbmLaplaceTransform_le_cauchy_schwarz (hB : IsBrownianReal B P)
    (X₀ μ σ : ℝ) {s : ℂ} {α : ℝ} (hα : 0 < α) (hβ : μ + σ ^ 2 / 2 < s.re - α) :
    Var[fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖; P] ≤
      X₀ ^ 2 / (4 * α * (s.re - α - μ - σ ^ 2 / 2)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hs : μ + σ ^ 2 / 2 < s.re := by linarith
  have hmem := memLp_two_norm_gbmLaplaceTransform hB X₀ μ σ hs
  have hvar_le : Var[fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖; P] ≤
      ∫ ω, ‖gbmLaplaceTransform X₀ μ σ B s ω‖ ^ 2 ∂P := by
    rw [variance_eq_sub hmem, Pi.pow_def]
    linarith [sq_nonneg (∫ ω, ‖gbmLaplaceTransform X₀ μ σ B s ω‖ ∂P)]
  exact hvar_le.trans (integral_norm_sq_gbmLaplaceTransform_le_cauchy_schwarz hB X₀ μ σ hα hβ)

/-- **Theorem 2.3, Part 2 — Direct Unshifted Cauchy–Schwarz Second-Moment Bound
(`\label{theorem:gbm}`, lines 264–271 with corrected sign $-\mu - \sigma^2 / 2 > 0$)**:
if $\mathrm{Re}(s) > 0$ and $-\mu - \frac{\sigma^2}{2} > 0$ (i.e. $\mu + \frac{\sigma^2}{2} < 0$),
then the paper's unshifted factorization $\alpha = \mathrm{Re}(s)$ yields
$$\mathbb{E}\left[\|F(s)\|^2\right] \le
  \frac{X_0^2}{4\mathrm{Re}(s)\left(-\mu - \frac{\sigma^2}{2}\right)}.$$ -/
theorem integral_norm_sq_gbmLaplaceTransform_le_of_neg_drift (hB : IsBrownianReal B P)
    (X₀ μ σ : ℝ) {s : ℂ} (hs : 0 < s.re) (hμ : 0 < -μ - σ ^ 2 / 2) :
    ∫ ω, ‖gbmLaplaceTransform X₀ μ σ B s ω‖ ^ 2 ∂P ≤
      X₀ ^ 2 / (4 * s.re * (-μ - σ ^ 2 / 2)) := by
  have hβ : μ + σ ^ 2 / 2 < s.re - s.re := by linarith
  simpa [sub_self] using
    integral_norm_sq_gbmLaplaceTransform_le_cauchy_schwarz hB X₀ μ σ hs hβ

/-- **Theorem 2.3, Part 2 — Direct Unshifted Cauchy–Schwarz Variance Bound
(`\label{theorem:gbm}`, lines 244–247 with corrected sign $-\mu - \sigma^2 / 2 > 0$)**:
if $\mathrm{Re}(s) > 0$ and $-\mu - \frac{\sigma^2}{2} > 0$, then
$$\mathbb{V}\left[\|F(s)\|\right] \le
  \frac{X_0^2}{4\mathrm{Re}(s)\left(-\mu - \frac{\sigma^2}{2}\right)}.$$ -/
theorem variance_norm_gbmLaplaceTransform_le_of_neg_drift (hB : IsBrownianReal B P)
    (X₀ μ σ : ℝ) {s : ℂ} (hs : 0 < s.re) (hμ : 0 < -μ - σ ^ 2 / 2) :
    Var[fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖; P] ≤
      X₀ ^ 2 / (4 * s.re * (-μ - σ ^ 2 / 2)) := by
  have hβ : μ + σ ^ 2 / 2 < s.re - s.re := by linarith
  simpa [sub_self] using
    variance_norm_gbmLaplaceTransform_le_cauchy_schwarz hB X₀ μ σ hs hβ

/-- **Theorem 2.3, Part 2 — Midpoint Shifted Cauchy–Schwarz Variance Bound**:
for arbitrary $\mu, \sigma \in \mathbb{R}$ (including $\mu - \frac{\sigma^2}{2} > 0$) and any
$s \in \mathbb{C}$ with $\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2}$, choosing the optimal
Cauchy–Schwarz midpoint $\alpha = \frac{\mathrm{Re}(s) - \mu - \sigma^2 / 2}{2}$ gives
$$\mathbb{V}\left[\|F(s)\|\right] \le \mathbb{E}\left[\|F(s)\|^2\right] \le
  \frac{X_0^2}{\left(\mathrm{Re}(s) - \mu - \frac{\sigma^2}{2}\right)^2}.$$ -/
theorem variance_norm_gbmLaplaceTransform_le_midpoint_cauchy_schwarz (hB : IsBrownianReal B P)
    (X₀ μ σ : ℝ) {s : ℂ} (hs : μ + σ ^ 2 / 2 < s.re) :
    Var[fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖; P] ≤
      X₀ ^ 2 / (s.re - μ - σ ^ 2 / 2) ^ 2 := by
  let α : ℝ := (s.re - μ - σ ^ 2 / 2) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hβ : μ + σ ^ 2 / 2 < s.re - α := by dsimp [α]; linarith
  have h := variance_norm_gbmLaplaceTransform_le_cauchy_schwarz hB X₀ μ σ hα hβ
  refine h.trans (le_of_eq ?_)
  dsimp [α]
  ring

end TheoremGBMCauchySchwarz

end

end Papers.arxiv_2406_04964
