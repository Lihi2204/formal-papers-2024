module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Barril, Àngel Calsina, József Z.
   Farkas, "A stochastic population model with hierarchic size-structure", arXiv:2404.14035,
   https://arxiv.org/abs/2404.14035, DOI: https://doi.org/10.1007/s12190-024-02187-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Papers.arxiv_2404_14035.DeterministicModel
public import Papers.arxiv_2404_14035.PureDeathSojourn

/-!
# Beverton–Holt Rational Growth Calculus and Transcendental Birth-Rate Kernel

Analytical, special-function, and Euler–Mascheroni calculus for the Beverton–Holt (rational)
hierarchical growth law $g(z) = g_0 / (1 + z / z_0)$ from Section 4 and Appendix S2 of Carles
Barril, Àngel Calsina, and József Z. Farkas, *A stochastic population model with hierarchic
size-structure* (`arXiv:2404.14035`), proved under standard Lean axioms.

## Main declarations

- Beverton–Holt growth law: `rationalGrowth`, `rationalGrowth_def`, `rationalGrowth_apply`,
  `rationalGrowth_one`, `rationalGrowth_zero_right`, `rationalGrowth_pos`,
  `continuousOn_rationalGrowth`, `strictAntiOn_rationalGrowth`, `tendsto_rationalGrowth_atTop_zero`,
  `basicReproductionNumber_rationalGrowth`, `detStationarySize_rationalGrowth`,
  `detReproductionNumber_rationalGrowth`.
- Primitive $F(t) = (1 - e^{-t}) / t + \Gamma(0, t)$ and inverse $F^{-1}$: `rationalSizePrimitive`,
  `rationalSizePrimitive_def`, `rationalSizePrimitive_apply`,
  `upperIncompleteGamma_zero_eq_expIntegralE1`, `rationalSizePrimitive_pos`,
  `hasDerivAt_rationalSizePrimitive`, `deriv_rationalSizePrimitive`,
  `continuousOn_rationalSizePrimitive`, `strictAntiOn_rationalSizePrimitive`,
  `tendsto_rationalSizePrimitive_atTop_zero`, `tendsto_rationalSizePrimitive_nhdsGT_zero_atTop`,
  `bijOn_rationalSizePrimitive_Ioi`, `rationalSizePrimitiveInv`, `rationalSizePrimitiveInv_def`,
  `rationalSizePrimitiveInv_apply`, `rationalSizePrimitiveInv_pos`, `rationalSizePrimitive_inv`,
  `rationalSizePrimitiveInv_self`, `strictAntiOn_rationalSizePrimitiveInv`.
- Stochastic expected size $\bar{s}(\tau)$, derivative, and inverse:
  `tsum_pow_div_mul_factorial_mul_exp_neg`, `stochExpectedSize_rational_eq`,
  `stochExpectedSize_rational_zero`, `hasDerivWithinAt_stochExpectedSize_rational`,
  `hasDerivAt_stochExpectedSize_rational`, `deriv_stochExpectedSize_rational`,
  `strictMonoOn_stochExpectedSize_rational`, `bijOn_stochExpectedSize_rational`,
  `invFunOn_stochExpectedSize_rational_nonneg`, `stochExpectedSize_rational_invFunOn`,
  `exp_neg_mul_invFunOn_stochExpectedSize_rational`, `stochSizeDensity_rational_ratio_eq`.
- Euler–Mascheroni integral and reproduction kernel: `integral_one_sub_exp_neg_div`,
  `integral_stochExpectedSize_rational_mul_exp`, `rationalReproductionKernel`,
  `rationalReproductionKernel_def`, `rationalReproductionKernel_apply`,
  `rationalReproductionKernel_eq_avg`, `rationalReproductionKernel_pos`,
  `hasDerivAt_rationalReproductionKernel`, `continuousOn_rationalReproductionKernel`,
  `strictAntiOn_rationalReproductionKernel`, `tendsto_rationalReproductionKernel_nhdsGT_zero`,
  `tendsto_rationalReproductionKernel_atTop_zero`, `bijOn_rationalReproductionKernel_Ioi`.

## Source correspondence

`new-arxive-BCF-stochastic.tex` (`arXiv:2404.14035`):
`\label{numericalSection}`, `\label{rational_size1}`, `\label{bbarDet}`, `\label{R0eq}`,
`\label{eqSizeAtAge1}`, `\label{BEqSth1}`, `\label{tildeBeq}`, `\label{sizederivative}`,
`\label{inverse}`, and `\label{sizedensitystoch}`.

-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2404_14035

/-! ### 1. Beverton–Holt Rational Hierarchical Growth Law -/

/-- Beverton–Holt (rational) hierarchical individual growth rate $g(z) = g_0 / (1 + z / z_0)$. -/
noncomputable def rationalGrowth (g₀ z₀ z : ℝ) : ℝ := g₀ / (1 + z / z₀)

/-- Definitional unfolding equation for `rationalGrowth`. -/
theorem rationalGrowth_def (g₀ z₀ z : ℝ) : rationalGrowth g₀ z₀ z = g₀ / (1 + z / z₀) := by rfl
@[simp, grind =] theorem rationalGrowth_apply (g₀ z₀ z : ℝ) :
    rationalGrowth g₀ z₀ z = g₀ / (1 + z / z₀) := by rfl

/-- Specialization $g(z) = g_0 / (1 + z)$ of `rationalGrowth` at $z_0 = 1$. -/
theorem rationalGrowth_one (g₀ z : ℝ) : rationalGrowth g₀ 1 z = g₀ / (1 + z) := by
  rw [rationalGrowth_apply, div_one]

/-- Uncompeted growth rate $g(0) = g_0$ at zero competitor mass $z = 0$. -/
theorem rationalGrowth_zero_right (g₀ z₀ : ℝ) : rationalGrowth g₀ z₀ 0 = g₀ := by
  rw [rationalGrowth_apply, zero_div, add_zero, div_one]

/-- Strict positivity of `rationalGrowth` on $[0, \infty)$ for $g_0, z_0 > 0$. -/
theorem rationalGrowth_pos {g₀ z₀ : ℝ} (hg₀ : 0 < g₀) (hz₀ : 0 < z₀) {z : ℝ} (hz : 0 ≤ z) :
    0 < rationalGrowth g₀ z₀ z := by rw [rationalGrowth_def]; positivity

/-- Continuity of `rationalGrowth` on $[0, \infty)$ for $z_0 > 0$. -/
theorem continuousOn_rationalGrowth {g₀ z₀ : ℝ} (hz₀ : 0 < z₀) :
    ContinuousOn (rationalGrowth g₀ z₀) (Ici 0) :=
  (continuousOn_const.div (continuousOn_const.add (continuousOn_id.div_const z₀))
    fun z (hz : 0 ≤ z) ↦ (by positivity : 0 < 1 + z / z₀).ne').congr
    fun z _ ↦ rationalGrowth_def g₀ z₀ z

/-- Strict antitonicity of `rationalGrowth` on $[0, \infty)$ for $g_0, z_0 > 0$. -/
theorem strictAntiOn_rationalGrowth {g₀ z₀ : ℝ} (hg₀ : 0 < g₀) (hz₀ : 0 < z₀) :
    StrictAntiOn (rationalGrowth g₀ z₀) (Ici 0) := fun z₁ (hz₁ : 0 ≤ z₁) _ _ hlt ↦ by
  rw [rationalGrowth_def, rationalGrowth_def]
  exact div_lt_div_of_pos_left hg₀ (by positivity : 0 < 1 + z₁ / z₀)
    (by linarith [div_lt_div_of_pos_right hlt hz₀])

/-- Decay $\lim_{z \to \infty} g_0 / (1 + z / z_0) = 0$ for $z_0 > 0$. -/
theorem tendsto_rationalGrowth_atTop_zero {g₀ z₀ : ℝ} (hz₀ : 0 < z₀) :
    Tendsto (rationalGrowth g₀ z₀) atTop (𝓝 0) :=
  (tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left atTop 1 (Tendsto.atTop_div_const hz₀ tendsto_id))).congr
    fun z ↦ (rationalGrowth_def g₀ z₀ z).symm

/-- Basic reproduction number $R_0 = \beta_0 g_0 / \mu^2$ for linear fertility
$\beta(x) = \beta_0 x$, $x_m = 0$, and rational growth $g_0 / (1 + z / z_0)$ when $\mu > 0$. -/
theorem basicReproductionNumber_rationalGrowth {β₀ g₀ z₀ mu : ℝ} (hmu : 0 < mu) :
    basicReproductionNumber (fun x ↦ β₀ * x) (rationalGrowth g₀ z₀) mu 0 = β₀ * g₀ / mu ^ 2 := by
  rw [basicReproductionNumber_linear (rationalGrowth g₀ z₀) hmu, rationalGrowth_zero_right]

/-- Closed-form deterministic stationary size-at-age for `rationalGrowth`:
for $z_0, \mu, b > 0$, $\bar{s}_{\mathrm{det}}(a; b) = g_0 a - \frac{g_0}{\mu}
\ln\!\left(\frac{z_0 + b / \mu}{z_0 + (b / \mu) e^{-\mu a}}\right)$. -/
theorem detStationarySize_rationalGrowth {g₀ z₀ mu b a : ℝ} (hz₀ : 0 < z₀) (hmu : 0 < mu)
    (hb : 0 < b) : detStationarySize (rationalGrowth g₀ z₀) mu b a =
      g₀ * a - (g₀ / mu) * Real.log ((z₀ + b / mu) / (z₀ + (b / mu) * Real.exp (-(mu * a)))) := by
  rw [detStationarySize_def]
  have hmu_ne := hmu.ne'; have hz₀_ne := hz₀.ne'
  let Φ : ℝ → ℝ := fun tau ↦
    g₀ * tau + (g₀ / mu) * Real.log (z₀ + (b / mu) * Real.exp (-(mu * tau)))
  have hden_pos : ∀ tau : ℝ, 0 < z₀ + (b / mu) * Real.exp (-(mu * tau)) := fun tau ↦
    add_pos hz₀ (mul_pos (div_pos hb hmu) (Real.exp_pos _))
  have hderiv : ∀ tau ∈ uIcc 0 a,
      HasDerivAt Φ (rationalGrowth g₀ z₀ ((b / mu) * Real.exp (-(mu * tau)))) tau := fun tau _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(mu * s)) (-mu) tau := by
      simpa using ((hasDerivAt_id' tau).const_mul mu).fun_neg
    have hinner : HasDerivAt (fun s : ℝ ↦ z₀ + (b / mu) * Real.exp (-(mu * s)))
        ((b / mu) * (Real.exp (-(mu * tau)) * (-mu))) tau := by
      simpa using (hlin.exp.const_mul (b / mu)).const_add z₀
    refine (((hasDerivAt_id' tau).const_mul g₀).fun_add
      ((hinner.log (hden_pos tau).ne').const_mul (g₀ / mu))).congr_deriv ?_
    rw [rationalGrowth_def]
    have hden_ne := (hden_pos tau).ne'
    have hden2_ne : 1 + (b / mu) * Real.exp (-(mu * tau)) / z₀ ≠ 0 :=
      (by positivity : 0 < 1 + (b / mu) * Real.exp (-(mu * tau)) / z₀).ne'
    field_simp [hmu_ne, hz₀_ne, hden_ne, hden2_ne]; ring
  have hcont : Continuous (fun tau : ℝ ↦
      rationalGrowth g₀ z₀ ((b / mu) * Real.exp (-(mu * tau)))) :=
    (continuousOn_rationalGrowth hz₀).comp_continuous (by fun_prop)
      fun tau ↦ (mul_pos (div_pos hb hmu) (Real.exp_pos _)).le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 a)]
  dsimp only [Φ]; simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, zero_add]
  rw [Real.log_div (add_pos hz₀ (div_pos hb hmu)).ne' (hden_pos a).ne']; ring

/-- Closed-form deterministic reproduction functional for `rationalGrowth`:
for $g_0, z_0, \mu, b > 0$, $\beta_0 \int_0^\infty \bar{s}_{\mathrm{det}}(a; b) e^{-\mu a}\,
\mathrm{d}a = \frac{\beta_0 g_0 z_0}{\mu b} \ln\!\left(1 + \frac{b}{\mu z_0}\right)$. -/
theorem detReproductionNumber_rationalGrowth {β₀ g₀ z₀ mu b : ℝ} (hg₀ : 0 < g₀) (hz₀ : 0 < z₀)
    (hmu : 0 < mu) (hb : 0 < b) : detReproductionNumber β₀ (rationalGrowth g₀ z₀) mu b =
      (β₀ * g₀ * z₀ / (mu * b)) * Real.log (1 + b / (mu * z₀)) := by
  rw [detReproductionNumber_eq_integral β₀ hmu hb (strictAntiOn_rationalGrowth hg₀ hz₀).antitoneOn
    fun _ hz ↦ (rationalGrowth_pos hg₀ hz₀ hz).le]
  have hbm : 0 ≤ b / mu := (div_pos hb hmu).le; have hz₀_ne := hz₀.ne'
  have hderiv : ∀ x ∈ uIcc 0 (b / mu),
      HasDerivAt (fun u : ℝ ↦ g₀ * z₀ * Real.log (1 + u / z₀)) (rationalGrowth g₀ z₀ x) x := by
    intro x hx; rw [uIcc_of_le hbm] at hx
    have hpos : 0 < 1 + x / z₀ := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hx.1 hz₀.le)
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u / z₀) (1 / z₀) x := by
      simpa using ((hasDerivAt_id' x).div_const z₀).const_add 1
    refine ((h1.log hpos.ne').const_mul (g₀ * z₀)).congr_deriv ?_
    rw [rationalGrowth_def]; field_simp [hz₀_ne, hpos.ne']
  have hcont : ContinuousOn (rationalGrowth g₀ z₀) (uIcc 0 (b / mu)) :=
    (continuousOn_rationalGrowth hz₀).mono (by rw [uIcc_of_le hbm]; exact Icc_subset_Ici_self)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [zero_div, add_zero, Real.log_one, mul_zero, sub_zero, div_div]; ring

/-! ### 2. Rational Size Primitive $F(t) = (1 - e^{-t}) / t + \Gamma(0, t)$ and Inverse $F^{-1}$ -/

/-- Special-function primitive $F(t) := \frac{1 - e^{-t}}{t} + \Gamma(0, t)$ of
$-(1 - e^{-t}) / t^2$ on $(0, \infty)$. -/
noncomputable def rationalSizePrimitive (t : ℝ) : ℝ :=
  (1 - Real.exp (-t)) / t + Real.upperIncompleteGamma 0 t

/-- Definitional unfolding equation for `rationalSizePrimitive`. -/
theorem rationalSizePrimitive_def (t : ℝ) :
    rationalSizePrimitive t = (1 - Real.exp (-t)) / t + Real.upperIncompleteGamma 0 t := by rfl
@[grind =] theorem rationalSizePrimitive_apply (t : ℝ) :
    rationalSizePrimitive t = (1 - Real.exp (-t)) / t + Real.upperIncompleteGamma 0 t := by rfl

/-- Identification $\Gamma(0, t) = E_1(t)$ for $t > 0$. -/
theorem upperIncompleteGamma_zero_eq_expIntegralE1 {t : ℝ} (ht : 0 < t) :
    Real.upperIncompleteGamma 0 t = Real.expIntegralE1 t := by
  rw [Real.upperIncompleteGamma_eq_integral ht.le, Real.expIntegralE1_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [zero_sub, Real.rpow_neg_one, inv_mul_eq_div]

/-- Strict positivity $F(t) > 0$ of `rationalSizePrimitive` for $t > 0$. -/
theorem rationalSizePrimitive_pos {t : ℝ} (ht : 0 < t) : 0 < rationalSizePrimitive t := by
  rw [rationalSizePrimitive_def]
  have h1 : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  exact add_pos (div_pos h1 ht) (Real.upperIncompleteGamma_pos_of_pos_right ht)

/-- Derivative $F'(t) = -(1 - e^{-t}) / t^2$ of `rationalSizePrimitive` at every $t > 0$. -/
theorem hasDerivAt_rationalSizePrimitive {t : ℝ} (ht : 0 < t) :
    HasDerivAt rationalSizePrimitive (-(1 - Real.exp (-t)) / t ^ 2) t := by
  have hnum : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t := by
    simpa using ((hasDerivAt_neg t).exp).const_sub (1 : ℝ)
  refine (((hnum.div (hasDerivAt_id' t) ht.ne').fun_add
    (Real.hasDerivAt_upperIncompleteGamma 0 ht)).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (rationalSizePrimitive_def u).symm)).congr_deriv ?_
  rw [zero_sub, Real.rpow_neg_one]; have ht_ne := ht.ne'; field_simp [ht_ne]; ring

/-- Pointwise `deriv` formula for `rationalSizePrimitive` on $(0, \infty)$. -/
theorem deriv_rationalSizePrimitive {t : ℝ} (ht : 0 < t) :
    deriv rationalSizePrimitive t = -(1 - Real.exp (-t)) / t ^ 2 :=
  (hasDerivAt_rationalSizePrimitive ht).deriv

/-- Continuity of `rationalSizePrimitive` on $(0, \infty)$. -/
theorem continuousOn_rationalSizePrimitive : ContinuousOn rationalSizePrimitive (Ioi 0) :=
  fun _ ht ↦ (hasDerivAt_rationalSizePrimitive ht).continuousAt.continuousWithinAt

/-- Strict antitonicity of `rationalSizePrimitive` on $(0, \infty)$. -/
theorem strictAntiOn_rationalSizePrimitive : StrictAntiOn rationalSizePrimitive (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) continuousOn_rationalSizePrimitive fun t ht ↦ ?_
  rw [interior_Ioi] at ht; rw [deriv_rationalSizePrimitive ht]
  have h1 : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr h1) (sq_pos_of_pos ht)

/-- Decay $\lim_{t \to +\infty} F(t) = 0$ of `rationalSizePrimitive`. -/
theorem tendsto_rationalSizePrimitive_atTop_zero : Tendsto rationalSizePrimitive atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero).div_atTop
      tendsto_id
  simpa only [add_zero] using (h1.add (Real.tendsto_upperIncompleteGamma_atTop 0)).congr
    fun t ↦ (rationalSizePrimitive_def t).symm

/-- Logarithmic divergence $\lim_{t \to 0^+} F(t) = +\infty$ of `rationalSizePrimitive`. -/
theorem tendsto_rationalSizePrimitive_nhdsGT_zero_atTop :
    Tendsto rationalSizePrimitive (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hS : Tendsto (fun t : ℝ ↦ -Real.eulerMascheroniConstant - Real.expIntegralSeries (-t))
      (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant - Real.expIntegralSeries (-0))) :=
    (tendsto_const_nhds.sub
      (((Real.differentiable_expIntegralSeries.continuous.comp continuous_neg).tendsto
        0).congr fun _ ↦ rfl)).mono_left nhdsWithin_le_nhds
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (hlog.atTop_add hS)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [rationalSizePrimitive_def, upperIncompleteGamma_zero_eq_expIntegralE1 ht,
    Real.expIntegralE1_eq_series ht]
  linarith [div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))) ht.le]

/-- `rationalSizePrimitive` maps $(0, \infty)$ bijectively onto $(0, \infty)$. -/
theorem bijOn_rationalSizePrimitive_Ioi : BijOn rationalSizePrimitive (Ioi 0) (Ioi 0) := by
  refine ⟨fun _ ht ↦ rationalSizePrimitive_pos ht, strictAntiOn_rationalSizePrimitive.injOn,
    fun y (hy : 0 < y) ↦ ?_⟩
  obtain ⟨a, ha_pos, hay⟩ := (eventually_mem_nhdsWithin.and
    (tendsto_rationalSizePrimitive_nhdsGT_zero_atTop.eventually (eventually_gt_atTop y))).exists
  obtain ⟨b, hab, hby⟩ := ((eventually_ge_atTop a).and
    (tendsto_rationalSizePrimitive_atTop_zero.eventually (Iio_mem_nhds hy))).exists
  obtain ⟨t, htIcc, hteq⟩ := intermediate_value_Icc' hab
    (continuousOn_rationalSizePrimitive.mono fun u hu ↦ ha_pos.trans_le hu.1) ⟨hby.le, hay.le⟩
  exact ⟨t, ha_pos.trans_le htIcc.1, hteq⟩

/-- Inverse function $F^{-1}$ of `rationalSizePrimitive` on $(0, \infty)$. -/
noncomputable def rationalSizePrimitiveInv (y : ℝ) : ℝ :=
  Function.invFunOn rationalSizePrimitive (Ioi 0) y

/-- Definitional unfolding equation for `rationalSizePrimitiveInv`. -/
theorem rationalSizePrimitiveInv_def (y : ℝ) :
    rationalSizePrimitiveInv y = Function.invFunOn rationalSizePrimitive (Ioi 0) y := by rfl
@[grind =] theorem rationalSizePrimitiveInv_apply (y : ℝ) :
    rationalSizePrimitiveInv y = Function.invFunOn rationalSizePrimitive (Ioi 0) y := by rfl

/-- Strict positivity $F^{-1}(y) > 0$ for every $y > 0$. -/
theorem rationalSizePrimitiveInv_pos {y : ℝ} (hy : 0 < y) : 0 < rationalSizePrimitiveInv y := by
  rw [rationalSizePrimitiveInv_def]; exact bijOn_rationalSizePrimitive_Ioi.surjOn.mapsTo_invFunOn hy

/-- Right-inverse identity $F(F^{-1}(y)) = y$ for $y > 0$. -/
@[simp, grind =] theorem rationalSizePrimitive_inv {y : ℝ} (hy : 0 < y) :
    rationalSizePrimitive (rationalSizePrimitiveInv y) = y := by
  rw [rationalSizePrimitiveInv_def]; exact bijOn_rationalSizePrimitive_Ioi.invOn_invFunOn.2 hy

/-- Left-inverse identity $F^{-1}(F(t)) = t$ for $t > 0$. -/
@[simp, grind =] theorem rationalSizePrimitiveInv_self {t : ℝ} (ht : 0 < t) :
    rationalSizePrimitiveInv (rationalSizePrimitive t) = t := by
  rw [rationalSizePrimitiveInv_def]; exact bijOn_rationalSizePrimitive_Ioi.invOn_invFunOn.1 ht

/-- Strict antitonicity of `rationalSizePrimitiveInv` on $(0, \infty)$. -/
theorem strictAntiOn_rationalSizePrimitiveInv : StrictAntiOn rationalSizePrimitiveInv (Ioi 0) := by
  intro y₁ (hy₁ : 0 < y₁) y₂ (hy₂ : 0 < y₂) hlt; by_contra hnot
  have hanti := strictAntiOn_rationalSizePrimitive.antitoneOn
    (rationalSizePrimitiveInv_pos hy₁) (rationalSizePrimitiveInv_pos hy₂) (not_lt.mp hnot)
  rw [rationalSizePrimitive_inv hy₁, rationalSizePrimitive_inv hy₂] at hanti; linarith

/-! ### 3. Closed-Form Stochastic Expected Size at Age, Derivative, and Inverse -/

/-- Exact evaluation of the exponential power series for $t > 0$:
$\sum_{m=0}^\infty \frac{t^m}{t (m + 1)!} e^{-t} = \frac{1 - e^{-t}}{t^2}$. -/
theorem tsum_pow_div_mul_factorial_mul_exp_neg {t : ℝ} (ht : 0 < t) :
    (∑' m : ℕ, t ^ m / (t * ((m + 1).factorial : ℝ)) * Real.exp (-t)) =
      (1 - Real.exp (-t)) / t ^ 2 := by
  have ht_ne := ht.ne'
  have hexp : HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t
  have hshift : HasSum (fun m : ℕ ↦ t ^ (m + 1) / ((m + 1).factorial : ℝ)) (Real.exp t - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hexp
  have hmul := hshift.mul_right (Real.exp (-t) / t ^ 2)
  have hprod : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [show (Real.exp t - 1) * (Real.exp (-t) / t ^ 2) =
    (Real.exp t * Real.exp (-t) - Real.exp (-t)) / t ^ 2 by ring, hprod] at hmul
  refine (hmul.congr_fun fun m ↦ ?_).tsum_eq
  have hfac : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [pow_succ]; field_simp [ht_ne, hfac]

private lemma tsum_rational_upperIncompleteGamma_diff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∑' m : ℕ, (1 / (1 + (m : ℝ))) * (1 / (m.factorial : ℝ)) *
        (Real.upperIncompleteGamma (m : ℝ) a - Real.upperIncompleteGamma (m : ℝ) b)) =
      rationalSizePrimitive a - rationalSizePrimitive b := by
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  let h : ℕ → ℝ → ℝ := fun m t ↦ t ^ m / (t * ((m + 1).factorial : ℝ)) * Real.exp (-t)
  have hgam_eq : ∀ m : ℕ, (1 / (1 + (m : ℝ))) * (1 / (m.factorial : ℝ)) *
      (Real.upperIncompleteGamma (m : ℝ) a - Real.upperIncompleteGamma (m : ℝ) b) =
        ∫ t, h m t ∂ν := fun m ↦ by
    have hint := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := (m : ℝ)) ha
    have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hab))
    rw [Ioc_union_Ioi_eq_Ioi hab] at hu
    have hdiff : Real.upperIncompleteGamma (m : ℝ) a - Real.upperIncompleteGamma (m : ℝ) b =
        ∫ t in Ioc a b, t ^ ((m : ℝ) - 1) * Real.exp (-t) := by
      rw [Real.upperIncompleteGamma_eq_integral ha.le,
        Real.upperIncompleteGamma_eq_integral (ha.le.trans hab)]; linarith
    rw [hdiff, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht_pos : 0 < t := ha.trans ht.1; have ht_ne := ht_pos.ne'
    have ht_rpow : t ^ ((m : ℝ) - 1) = t ^ m / t := by
      rw [sub_eq_add_neg, Real.rpow_add ht_pos, Real.rpow_natCast, Real.rpow_neg_one,
        div_eq_mul_inv]
    have hfac_succ : ((m + 1).factorial : ℝ) = (1 + (m : ℝ)) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    dsimp only [h]; rw [ht_rpow, hfac_succ]
    have hm1_ne : (1 + (m : ℝ)) ≠ 0 := by positivity
    have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hm1_ne, hmf_ne, ht_ne]
  simp_rw [hgam_eq]
  have hh_int : ∀ m : ℕ, Integrable (h m) ν := fun m ↦
    (((continuousOn_pow m).div (continuousOn_id.mul continuousOn_const)
      fun t (ht : t ∈ Icc a b) ↦ mul_ne_zero (ha.trans_le ht.1).ne'
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mul
      (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnorm_sum : Summable fun m : ℕ ↦ ∫ t, ‖h m t‖ ∂ν := by
    refine (((Real.summable_pow_div_factorial b).div_const a).mul_left (b - a)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hbd : ∀ t ∈ Ioc a b, ‖h m t‖ ≤ (b ^ m / (m.factorial : ℝ)) / a := fun t ht ↦ by
      have ht_pos : 0 < t := ha.trans ht.1
      rw [Real.norm_of_nonneg (by dsimp only [h]; positivity)]; dsimp only [h]
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht_pos.le)
      have hden_le : a * (m.factorial : ℝ) ≤ t * ((m + 1).factorial : ℝ) :=
        mul_le_mul ht.1.le (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ m)))
          (Nat.cast_nonneg _) ht_pos.le
      exact ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (mul_one _)).trans
        ((div_le_div₀ (pow_nonneg (ha.le.trans hab) m) (pow_le_pow_left₀ ht_pos.le ht.2 m)
          (mul_pos ha (Nat.cast_pos.mpr (Nat.factorial_pos m))) hden_le).trans_eq
          (by rw [div_div, mul_comm a]))
    refine (setIntegral_mono_on (hh_int m).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc hbd).trans_eq ?_
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
  rw [integral_tsum_of_summable_integral_norm hh_int hnorm_sum]
  have hcongr_sum : ∫ t in Ioc a b, (∑' m : ℕ, h m t) =
      ∫ t in a..b, (1 - Real.exp (-t)) / t ^ 2 := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      tsum_pow_div_mul_factorial_mul_exp_neg (ha.trans ht.1)
  rw [hcongr_sum]
  have hderiv_F : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x ↦ -rationalSizePrimitive x) ((1 - Real.exp (-t)) / t ^ 2) t := fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    exact (hasDerivAt_rationalSizePrimitive (ha.trans_le ht.1)).neg.congr_deriv (by ring)
  have hcont_F : ContinuousOn (fun t : ℝ ↦ (1 - Real.exp (-t)) / t ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn).div
      (continuousOn_pow 2) fun t ht ↦ (sq_pos_of_pos (ha.trans_le ht.1)).ne'
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F hcont_F.intervalIntegrable]

/-- Closed-form expected size at age $\bar{s}(\tau) = \frac{g_0}{\mu}\bigl(F(\frac{\lambda}{\mu}
e^{-\mu\tau}) - F(\frac{\lambda}{\mu})\bigr)$ for $g_m = g_0 / (1 + m)$ when $\lambda, \mu > 0$
and $\tau \ge 0$. -/
theorem stochExpectedSize_rational_eq {g₀ lam mu tau : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (htau : 0 ≤ tau) : stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu tau =
      (g₀ / mu) * (rationalSizePrimitive ((lam / mu) * Real.exp (-(mu * tau))) -
        rationalSizePrimitive (lam / mu)) := by
  have hg_bdd : ∃ C : ℝ, ∀ m : ℕ, |g₀ / (1 + (m : ℝ))| ≤ C := ⟨|g₀|, fun m ↦ by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + (m : ℝ))]
    exact div_le_self (abs_nonneg g₀) (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
  rw [stochExpectedSize_eq_tsum_upperIncompleteGamma _ hg_bdd hlam hmu htau]
  set a := (lam / mu) * Real.exp (-(mu * tau)); set b := lam / mu
  have ha : 0 < a := mul_pos (div_pos hlam hmu) (Real.exp_pos _)
  have hab : a ≤ b := mul_le_of_le_one_right (div_pos hlam hmu).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu.le htau)))
  have hfactor : (∑' m : ℕ, (g₀ / (1 + (m : ℝ))) * (1 / (m.factorial : ℝ)) *
      (Real.upperIncompleteGamma (m : ℝ) a - Real.upperIncompleteGamma (m : ℝ) b)) =
      g₀ * ∑' m : ℕ, (1 / (1 + (m : ℝ))) * (1 / (m.factorial : ℝ)) *
        (Real.upperIncompleteGamma (m : ℝ) a - Real.upperIncompleteGamma (m : ℝ) b) := by
    rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by ring
  rw [hfactor, tsum_rational_upperIncompleteGamma_diff ha hab]; ring

/-- At birth ($\tau = 0$), `stochExpectedSize` for $g_m = g_0 / (1 + m)$ vanishes when
$\lambda, \mu > 0$. -/
theorem stochExpectedSize_rational_zero (g₀ : ℝ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu 0 = 0 := by
  rw [stochExpectedSize_rational_eq hlam hmu le_rfl]; simp

private lemma hasDerivAt_rationalSize_closedForm (g₀ : ℝ) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (tau : ℝ) : HasDerivAt
      (fun s : ℝ ↦ (g₀ / mu) * (rationalSizePrimitive ((lam / mu) * Real.exp (-(mu * s))) -
        rationalSizePrimitive (lam / mu)))
      (g₀ * (1 - Real.exp (-((lam / mu) * Real.exp (-(mu * tau))))) /
        ((lam / mu) * Real.exp (-(mu * tau)))) tau := by
  let u : ℝ → ℝ := fun s ↦ (lam / mu) * Real.exp (-(mu * s))
  have hu_pos : 0 < u tau := mul_pos (div_pos hlam hmu) (Real.exp_pos _)
  have hlin : HasDerivAt (fun s : ℝ ↦ -(mu * s)) (-mu) tau := by
    simpa using ((hasDerivAt_id' tau).const_mul mu).fun_neg
  have hu_deriv : HasDerivAt u (-mu * u tau) tau :=
    (hlin.exp.const_mul (lam / mu)).congr_deriv (by dsimp only [u]; ring)
  have htot := (((hasDerivAt_rationalSizePrimitive hu_pos).comp tau hu_deriv).sub_const
    (rationalSizePrimitive (lam / mu))).const_mul (g₀ / mu)
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hmu_ne := hmu.ne'; have hu_ne := hu_pos.ne'
  dsimp only [u] at hu_ne ⊢; field_simp [hmu_ne, hu_ne]

/-- Right-hand derivative on $[0, \infty)$ of `stochExpectedSize` for $g_m = g_0 / (1 + m)$ at
every $\tau \ge 0$ when $\lambda, \mu > 0$. -/
theorem hasDerivWithinAt_stochExpectedSize_rational {g₀ lam mu tau : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (htau : 0 ≤ tau) :
    HasDerivWithinAt (stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu)
      (g₀ * (1 - Real.exp (-((lam / mu) * Real.exp (-(mu * tau))))) /
        ((lam / mu) * Real.exp (-(mu * tau)))) (Ici 0) tau :=
  (hasDerivAt_rationalSize_closedForm g₀ hlam hmu tau).hasDerivWithinAt.congr
    (fun _ hs ↦ stochExpectedSize_rational_eq hlam hmu hs)
    (stochExpectedSize_rational_eq hlam hmu htau)

/-- Derivative $\bar{s}'(\tau) = g_0 \frac{1 - \exp(-(\lambda / \mu) e^{-\mu\tau})}{(\lambda / \mu)
e^{-\mu\tau}}$ of `stochExpectedSize` for $g_m = g_0 / (1 + m)$ at $\tau > 0$ when
$\lambda, \mu > 0$. -/
theorem hasDerivAt_stochExpectedSize_rational {g₀ lam mu tau : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (htau : 0 < tau) :
    HasDerivAt (stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu)
      (g₀ * (1 - Real.exp (-((lam / mu) * Real.exp (-(mu * tau))))) /
        ((lam / mu) * Real.exp (-(mu * tau)))) tau := by
  refine (hasDerivAt_rationalSize_closedForm g₀ hlam hmu tau).congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds htau] with s (hs : 0 ≤ s)
  exact stochExpectedSize_rational_eq hlam hmu hs

/-- Pointwise `deriv` formula for `stochExpectedSize` with $g_m = g_0 / (1 + m)$ at $\tau > 0$. -/
theorem deriv_stochExpectedSize_rational {g₀ lam mu tau : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (htau : 0 < tau) : deriv (stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu) tau =
      g₀ * (1 - Real.exp (-((lam / mu) * Real.exp (-(mu * tau))))) /
        ((lam / mu) * Real.exp (-(mu * tau))) :=
  (hasDerivAt_stochExpectedSize_rational hlam hmu htau).deriv

/-- Strict monotonicity on $[0, \infty)$ of `stochExpectedSize` for $g_m = g_0 / (1 + m)$ when
$g_0, \lambda, \mu > 0$. -/
theorem strictMonoOn_stochExpectedSize_rational {g₀ lam mu : ℝ} (hg₀ : 0 < g₀) (hlam : 0 < lam)
    (hmu : 0 < mu) :
    StrictMonoOn (stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu) (Ici 0) := by
  intro t₁ (ht₁ : 0 ≤ t₁) t₂ (ht₂ : 0 ≤ t₂) hlt
  rw [stochExpectedSize_rational_eq hlam hmu ht₁, stochExpectedSize_rational_eq hlam hmu ht₂]
  have hc : 0 < lam / mu := div_pos hlam hmu
  have hu₂_lt : (lam / mu) * Real.exp (-(mu * t₂)) < (lam / mu) * Real.exp (-(mu * t₁)) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hc
  have hF_lt := strictAntiOn_rationalSizePrimitive
    (mul_pos hc (Real.exp_pos _)) (mul_pos hc (Real.exp_pos _)) hu₂_lt
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hF_lt _) (div_pos hg₀ hmu)

/-- Bijection of `stochExpectedSize` for $g_m = g_0 / (1 + m)$ from $[0, \infty)$ onto
$[0, \infty)$ when $g_0, \lambda, \mu > 0$. -/
theorem bijOn_stochExpectedSize_rational {g₀ lam mu : ℝ} (hg₀ : 0 < g₀) (hlam : 0 < lam)
    (hmu : 0 < mu) :
    BijOn (stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu) (Ici 0) (Ici 0) := by
  have hsm := strictMonoOn_stochExpectedSize_rational hg₀ hlam hmu
  refine ⟨fun tau htau ↦ (stochExpectedSize_rational_zero g₀ hlam hmu) ▸
    hsm.monotoneOn le_rfl htau htau, hsm.injOn, fun x (hx : 0 ≤ x) ↦ ?_⟩
  have hc : 0 < lam / mu := div_pos hlam hmu
  have hFc_pos : 0 < rationalSizePrimitive (lam / mu) := rationalSizePrimitive_pos hc
  let y : ℝ := (mu / g₀) * x + rationalSizePrimitive (lam / mu)
  have hy_ge : rationalSizePrimitive (lam / mu) ≤ y :=
    le_add_of_nonneg_left (mul_nonneg (div_pos hmu hg₀).le hx)
  have hy_pos : 0 < y := hFc_pos.trans_le hy_ge
  let w : ℝ := rationalSizePrimitiveInv y
  have hw_pos : 0 < w := rationalSizePrimitiveInv_pos hy_pos
  have hw_le : w ≤ lam / mu := by
    have hanti := strictAntiOn_rationalSizePrimitiveInv.antitoneOn hFc_pos hy_pos hy_ge
    rwa [rationalSizePrimitiveInv_self hc] at hanti
  have hratio_pos : 0 < (mu / lam) * w := mul_pos (div_pos hmu hlam) hw_pos
  have hlam_ne := hlam.ne'; have hmu_ne := hmu.ne'; have hg₀_ne := hg₀.ne'
  have hratio_le : (mu / lam) * w ≤ 1 := (mul_le_mul_of_nonneg_left hw_le
    (div_pos hmu hlam).le).trans_eq (by field_simp [hlam_ne, hmu_ne])
  let tau : ℝ := -Real.log ((mu / lam) * w) / mu
  have htau_nn : 0 ≤ tau :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hratio_pos.le hratio_le)) hmu.le
  refine ⟨tau, htau_nn, ?_⟩
  rw [stochExpectedSize_rational_eq hlam hmu htau_nn]
  have hu_eq : (lam / mu) * Real.exp (-(mu * tau)) = w := by
    dsimp only [tau]
    rw [show -(mu * (-Real.log ((mu / lam) * w) / mu)) = Real.log ((mu / lam) * w) by
      field_simp [hmu_ne], Real.exp_log hratio_pos]
    field_simp [hlam_ne, hmu_ne]
  rw [hu_eq, rationalSizePrimitive_inv hy_pos]; dsimp only [y]; field_simp [hg₀_ne, hmu_ne]; ring

/-- Nonnegativity $\bar{s}^{-1}(x) \ge 0$ on $[0, \infty)$ for $g_m = g_0 / (1 + m)$ when
$g_0, \lambda, \mu > 0$. -/
theorem invFunOn_stochExpectedSize_rational_nonneg {g₀ lam mu x : ℝ} (hg₀ : 0 < g₀)
    (hlam : 0 < lam) (hmu : 0 < mu) (hx : 0 ≤ x) :
    0 ≤ Function.invFunOn (stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu) (Ici 0) x :=
  (bijOn_stochExpectedSize_rational hg₀ hlam hmu).surjOn.mapsTo_invFunOn hx

/-- Right-inverse evaluation $\bar{s}(\bar{s}^{-1}(x)) = x$ on $[0, \infty)$ for
$g_m = g_0 / (1 + m)$ when $g_0, \lambda, \mu > 0$. -/
theorem stochExpectedSize_rational_invFunOn {g₀ lam mu x : ℝ} (hg₀ : 0 < g₀) (hlam : 0 < lam)
    (hmu : 0 < mu) (hx : 0 ≤ x) :
    stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu
      (Function.invFunOn (stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu) (Ici 0) x) =
      x := (bijOn_stochExpectedSize_rational hg₀ hlam hmu).invOn_invFunOn.2 hx

/-- Exponential-age inverse identity $e^{-\mu \bar{s}^{-1}(x)} = \frac{\mu}{\lambda}
F^{-1}\!\left(\frac{\mu}{g_0} x + F\!\left(\frac{\lambda}{\mu}\right)\right)$ for
$g_0, \lambda, \mu > 0$ and $x \ge 0$. -/
theorem exp_neg_mul_invFunOn_stochExpectedSize_rational {g₀ lam mu x : ℝ} (hg₀ : 0 < g₀)
    (hlam : 0 < lam) (hmu : 0 < mu) (hx : 0 ≤ x) :
    Real.exp (-(mu *
        Function.invFunOn (stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu) (Ici 0) x)) =
      (mu / lam) * rationalSizePrimitiveInv ((mu / g₀) * x + rationalSizePrimitive (lam / mu)) := by
  let invTau :=
    Function.invFunOn (stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu) (Ici 0) x
  have hs_inv := stochExpectedSize_rational_invFunOn hg₀ hlam hmu hx
  rw [stochExpectedSize_rational_eq hlam hmu
    (invFunOn_stochExpectedSize_rational_nonneg hg₀ hlam hmu hx)] at hs_inv
  have hg₀_ne := hg₀.ne'; have hlam_ne := hlam.ne'; have hmu_ne := hmu.ne'
  have hF_eq : rationalSizePrimitive ((lam / mu) * Real.exp (-(mu * invTau))) =
      (mu / g₀) * x + rationalSizePrimitive (lam / mu) := by
    have hlin := congrArg ((mu / g₀) * ·) hs_inv
    have hsimp : (mu / g₀) * ((g₀ / mu) *
        (rationalSizePrimitive ((lam / mu) * Real.exp (-(mu * invTau))) -
          rationalSizePrimitive (lam / mu))) =
        rationalSizePrimitive ((lam / mu) * Real.exp (-(mu * invTau))) -
          rationalSizePrimitive (lam / mu) := by field_simp [hg₀_ne, hmu_ne]
    linarith
  have hu_eq : (lam / mu) * Real.exp (-(mu * invTau)) =
      rationalSizePrimitiveInv ((mu / g₀) * x + rationalSizePrimitive (lam / mu)) := by
    rw [← hF_eq, rationalSizePrimitiveInv_self (mul_pos (div_pos hlam hmu) (Real.exp_pos _))]
  rw [show Real.exp (-(mu * invTau)) = (mu / lam) * ((lam / mu) * Real.exp (-(mu * invTau))) by
    field_simp [hlam_ne, hmu_ne], hu_eq]

/-- Closed-form ratio $\lambda \frac{e^{-\mu \bar{s}^{-1}(x)}}{\bar{s}'(\bar{s}^{-1}(x))} =
\frac{\mu}{g_0} \frac{(F^{-1}((\mu / g_0) x + F(\lambda / \mu)))^2}{1 -
\exp(-F^{-1}((\mu / g_0) x + F(\lambda / \mu)))}$ for $g_0, \lambda, \mu > 0$ and $x > 0$. -/
theorem stochSizeDensity_rational_ratio_eq {g₀ lam mu x : ℝ} (hg₀ : 0 < g₀) (hlam : 0 < lam)
    (hmu : 0 < mu) (hx : 0 < x) :
    let invTau :=
      Function.invFunOn (stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu) (Ici 0) x
    lam * Real.exp (-(mu * invTau)) /
        deriv (stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu) invTau =
      (mu / g₀) *
        (rationalSizePrimitiveInv ((mu / g₀) * x + rationalSizePrimitive (lam / mu))) ^ 2 /
        (1 - Real.exp
          (-rationalSizePrimitiveInv ((mu / g₀) * x + rationalSizePrimitive (lam / mu)))) := by
  intro invTau
  have hinv_nn : 0 ≤ invTau := invFunOn_stochExpectedSize_rational_nonneg hg₀ hlam hmu hx.le
  have hs_inv : stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu invTau = x :=
    stochExpectedSize_rational_invFunOn hg₀ hlam hmu hx.le
  have hinv_pos : 0 < invTau := hinv_nn.eq_or_lt.resolve_left fun h0 ↦ by
    rw [← h0, stochExpectedSize_rational_zero g₀ hlam hmu] at hs_inv; linarith
  set w : ℝ := rationalSizePrimitiveInv ((mu / g₀) * x + rationalSizePrimitive (lam / mu))
  have hw_pos : 0 < w := rationalSizePrimitiveInv_pos
    (add_pos (mul_pos (div_pos hmu hg₀) hx) (rationalSizePrimitive_pos (div_pos hlam hmu)))
  have hexp_inv : Real.exp (-(mu * invTau)) = (mu / lam) * w :=
    exp_neg_mul_invFunOn_stochExpectedSize_rational hg₀ hlam hmu hx.le
  have hlam_ne := hlam.ne'; have hmu_ne := hmu.ne'; have hg₀_ne := hg₀.ne'; have hw_ne := hw_pos.ne'
  have hu_eq : (lam / mu) * Real.exp (-(mu * invTau)) = w := by
    rw [hexp_inv]; field_simp [hlam_ne, hmu_ne]
  rw [deriv_stochExpectedSize_rational hlam hmu hinv_pos, hu_eq, hexp_inv]
  have h1mw_ne := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw_pos))).ne'
  field_simp [hg₀_ne, hlam_ne, hw_ne, h1mw_ne]

/-! ### 4. Euler–Mascheroni Integral and Transcendental Reproduction Kernel -/

private lemma neg_expIntegralSeries_neg_eq {x : ℝ} (hx : 0 < x) :
    -Real.expIntegralSeries (-x) =
      Real.eulerMascheroniConstant + Real.log x + Real.upperIncompleteGamma 0 x := by
  rw [upperIncompleteGamma_zero_eq_expIntegralE1 hx, Real.expIntegralE1_eq_series hx]; ring

private lemma hasDerivAt_neg_expIntegralSeries_neg (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -Real.expIntegralSeries (-u))
      (if t = 0 then 1 else (1 - Real.exp (-t)) / t) t := by
  have hd_tsum := ((Real.hasDerivAt_expIntegralSeries_tsum (-t)).comp t (hasDerivAt_neg t)).neg
  refine (hd_tsum.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  by_cases ht : t = 0
  · subst ht; rw [ite_eq_left rfl, neg_zero]
    have h0 : (∑' n : ℕ, (0 : ℝ) ^ n / ((n + 1).factorial : ℝ)) = 1 := by
      rw [tsum_eq_single 0]; · simp
      · intro n hn; simp [zero_pow hn]
    rw [h0]; ring
  · rw [ite_eq_right ht]
    have hmul := Real.mul_deriv_expIntegralSeries (-t)
    rw [(Real.hasDerivAt_expIntegralSeries_tsum (-t)).deriv, mul_comm (-t)] at hmul
    rw [eq_div_of_mul_eq (neg_ne_zero.mpr ht) hmul]; field_simp [ht]; ring

private lemma continuous_removable_one_sub_exp_neg_div :
    Continuous (fun t : ℝ ↦ if t = 0 then (1 : ℝ) else (1 - Real.exp (-t)) / t) := by
  rw [continuous_iff_continuousAt]; intro t
  by_cases ht : t = 0
  · subst ht
    have hd0 : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
      simpa using ((hasDerivAt_neg (0 : ℝ)).exp).const_sub (1 : ℝ)
    have hsl : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) :=
      hd0.tendsto_slope_zero.congr fun u ↦ by
        simp only [zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul,
          inv_mul_eq_div]
    have hev : (fun u : ℝ ↦ if u = 0 then (1 : ℝ) else (1 - Real.exp (-u)) / u) =ᶠ[𝓝[≠] 0]
        fun u : ℝ ↦ (1 - Real.exp (-u)) / u := by
      filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0); rw [ite_eq_right hu]
    exact continuousAt_iff_punctured_nhds.mpr (by simpa using hsl.congr' hev.symm)
  · have hev : (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) =ᶠ[𝓝 t]
        fun u : ℝ ↦ if u = 0 then (1 : ℝ) else (1 - Real.exp (-u)) / u := by
      filter_upwards [isOpen_ne.mem_nhds ht] with u (hu : u ≠ 0); rw [ite_eq_right hu]
    exact (by fun_prop (disch := assumption) :
      ContinuousAt (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) t).congr hev

/-- Euler–Mascheroni exponential-integral identity for every $c > 0$:
$\int_0^c \frac{1 - e^{-t}}{t}\,\mathrm{d}t = \gamma + \ln c + \Gamma(0, c)$. -/
theorem integral_one_sub_exp_neg_div {c : ℝ} (hc : 0 < c) :
    (∫ t in (0 : ℝ)..c, (1 - Real.exp (-t)) / t) =
      Real.eulerMascheroniConstant + Real.log c + Real.upperIncompleteGamma 0 c := by
  let g : ℝ → ℝ := fun t ↦ if t = 0 then 1 else (1 - Real.exp (-t)) / t
  have hcongr : (∫ t in (0 : ℝ)..c, (1 - Real.exp (-t)) / t) = ∫ t in (0 : ℝ)..c, g t := by
    rw [intervalIntegral.integral_of_le hc.le, intervalIntegral.integral_of_le hc.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ (ite_eq_right ht.1.ne').symm
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_neg_expIntegralSeries_neg t)
    (continuous_removable_one_sub_exp_neg_div.intervalIntegrable 0 c),
    neg_zero, Real.expIntegralSeries_zero, neg_zero, sub_zero]
  exact neg_expIntegralSeries_neg_eq hc

/-- Exact evaluation of the lifetime expected-offspring integral for $g_m = g_0 / (1 + m)$
($A = 1$) when $\lambda, \mu > 0$: $\beta_0 \int_0^\infty \bar{s}(\tau; \lambda) e^{-\mu\tau}\,
\mathrm{d}\tau = \frac{\beta_0 g_0}{\mu \lambda}\bigl(\gamma + \ln(\lambda / \mu) +
\Gamma(0, \lambda / \mu)\bigr)$. -/
theorem integral_stochExpectedSize_rational_mul_exp {β₀ g₀ lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) : β₀ * (∫ tau in Ioi (0 : ℝ),
      stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu tau * Real.exp (-(mu * tau))) =
      (β₀ * g₀ / (mu * lam)) * (Real.eulerMascheroniConstant + Real.log (lam / mu) +
        Real.upperIncompleteGamma 0 (lam / mu)) := by
  let c : ℝ := lam / mu; have hc : 0 < c := div_pos hlam hmu
  have hmu_ne := hmu.ne'; have hlam_ne := hlam.ne'
  let Ψ : ℝ → ℝ := fun u ↦
    u * (rationalSizePrimitive u - rationalSizePrimitive c) - Real.expIntegralSeries (-u)
  have hΨ_deriv : ∀ {u : ℝ}, 0 < u →
      HasDerivAt Ψ (rationalSizePrimitive u - rationalSizePrimitive c) u := fun {u} hu ↦ by
    have h1 := (hasDerivAt_id' u).fun_mul
      ((hasDerivAt_rationalSizePrimitive hu).sub_const (rationalSizePrimitive c))
    have h2 := hasDerivAt_neg_expIntegralSeries_neg u; rw [ite_eq_right hu.ne'] at h2
    refine ((h1.fun_add h2).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by dsimp only [Ψ]; ring)).congr_deriv ?_
    have hu_ne := hu.ne'; field_simp [hu_ne]; ring
  have hΨ_lim : Tendsto Ψ (𝓝[>] 0) (𝓝 0) := by
    have hlog_u : Tendsto (fun u : ℝ ↦ u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_comm, Real.rpow_one] using _root_.tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hS0 : Tendsto (fun u : ℝ ↦ Real.expIntegralSeries (-u)) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun u : ℝ ↦ Real.expIntegralSeries (-u)) (𝓝[>] 0)
          (𝓝 (Real.expIntegralSeries (-0))) :=
        (((Real.differentiable_expIntegralSeries.continuous.comp continuous_neg).tendsto
          (0 : ℝ)).congr fun _ ↦ rfl).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [neg_zero, Real.expIntegralSeries_zero] at h
    have hexp0 : Tendsto (fun u : ℝ ↦ 1 - Real.exp (-u)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun u : ℝ ↦ 1 - Real.exp (-u)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hid0 : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hcomb : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) -
        u * (Real.eulerMascheroniConstant + rationalSizePrimitive c) -
        (u * Real.log u) - u * Real.expIntegralSeries (-u) - Real.expIntegralSeries (-u))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (((hexp0.sub (hid0.mul_const _)).sub hlog_u).sub (hid0.mul hS0)).sub hS0
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    dsimp only [Ψ]; rw [rationalSizePrimitive_def u, upperIncompleteGamma_zero_eq_expIntegralE1 hu,
      Real.expIntegralE1_eq_series hu]
    have hu_ne := hu.ne'; field_simp [hu_ne]; ring
  let H : ℝ → ℝ := fun s ↦ -(1 / lam) * Ψ (c * Real.exp (-(mu * s)))
  have hH_deriv : ∀ tau ∈ Ici (0 : ℝ), HasDerivAt H ((rationalSizePrimitive
      (c * Real.exp (-(mu * tau))) - rationalSizePrimitive c) * Real.exp (-(mu * tau))) tau :=
    fun tau _ ↦ by
      have hu_pos : 0 < c * Real.exp (-(mu * tau)) := mul_pos hc (Real.exp_pos _)
      have hlin : HasDerivAt (fun s : ℝ ↦ -(mu * s)) (-mu) tau := by
        simpa using ((hasDerivAt_id' tau).const_mul mu).fun_neg
      refine ((((hΨ_deriv hu_pos).comp tau (hlin.exp.const_mul c)).const_mul
        (-(1 / lam))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      dsimp only [c]; field_simp [hmu_ne, hlam_ne]
  have hH_lim : Tendsto H atTop (𝓝 0) := by
    have hu_atTop : Tendsto (fun s : ℝ ↦ c * Real.exp (-(mu * s))) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hmu tendsto_id))).const_mul c,
        Eventually.of_forall fun _ ↦ mul_pos hc (Real.exp_pos _)⟩
    simpa [H] using (hΨ_lim.comp hu_atTop).const_mul (-(1 / lam))
  have hnn : ∀ tau ∈ Ioi (0 : ℝ), 0 ≤ (rationalSizePrimitive (c * Real.exp (-(mu * tau))) -
      rationalSizePrimitive c) * Real.exp (-(mu * tau)) := fun tau (htau : 0 < tau) ↦ by
    have hlt := mul_lt_of_lt_one_right hc
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu htau)))
    exact mul_nonneg (sub_nonneg.mpr (strictAntiOn_rationalSizePrimitive
      (mul_pos hc (Real.exp_pos _)) hc hlt).le) (Real.exp_nonneg _)
  have hint_core := integral_Ioi_of_hasDerivAt_of_nonneg' hH_deriv hnn hH_lim
  have hH0 : 0 - H 0 =
      (1 / lam) * (Real.eulerMascheroniConstant + Real.log c + Real.upperIncompleteGamma 0 c) := by
    dsimp only [H, Ψ]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, sub_self, zero_sub, neg_mul, neg_neg]
    rw [neg_expIntegralSeries_neg_eq hc]
  rw [hH0] at hint_core
  have hcongr : (∫ tau in Ioi (0 : ℝ),
      stochExpectedSize (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu tau * Real.exp (-(mu * tau))) =
      (g₀ / mu) * ∫ tau in Ioi (0 : ℝ), (rationalSizePrimitive (c * Real.exp (-(mu * tau))) -
        rationalSizePrimitive c) * Real.exp (-(mu * tau)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun _ htau ↦ ?_
    rw [stochExpectedSize_rational_eq hlam hmu htau.le]; dsimp only [c]; ring
  rw [hcongr, hint_core]; dsimp only [c]; field_simp [hmu_ne, hlam_ne]

/-- Transcendental reproduction kernel $K(x) := \frac{\gamma + \ln x + \Gamma(0, x)}{x}$ governing
$K(\bar{B} / \mu) = 1 / R_0$ when $g(z) = g_0 / (1 + z)$ and $A = 1$. -/
noncomputable def rationalReproductionKernel (x : ℝ) : ℝ :=
  (Real.eulerMascheroniConstant + Real.log x + Real.upperIncompleteGamma 0 x) / x

/-- Definitional unfolding equation for `rationalReproductionKernel`. -/
theorem rationalReproductionKernel_def (x : ℝ) : rationalReproductionKernel x =
    (Real.eulerMascheroniConstant + Real.log x + Real.upperIncompleteGamma 0 x) / x := by rfl
@[simp, grind =] theorem rationalReproductionKernel_apply (x : ℝ) : rationalReproductionKernel x =
    (Real.eulerMascheroniConstant + Real.log x + Real.upperIncompleteGamma 0 x) / x := by rfl

/-- Average-integral representation $K(x) = \frac{1}{x} \int_0^x \frac{1 - e^{-t}}{t}\,\mathrm{d}t$
of `rationalReproductionKernel` for $x > 0$. -/
theorem rationalReproductionKernel_eq_avg {x : ℝ} (hx : 0 < x) :
    rationalReproductionKernel x = (1 / x) * ∫ t in (0 : ℝ)..x, (1 - Real.exp (-t)) / t := by
  rw [rationalReproductionKernel_def, integral_one_sub_exp_neg_div hx]; ring

private lemma neg_expIntegralSeries_neg_bounds {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) < -Real.expIntegralSeries (-x) ∧ -Real.expIntegralSeries (-x) < x := by
  constructor
  · let D : ℝ → ℝ := fun u ↦ -Real.expIntegralSeries (-u) - (1 - Real.exp (-u))
    have hD_cont : ContinuousOn D (Ici 0) :=
      ((Real.differentiable_expIntegralSeries.continuous.comp continuous_neg).neg.sub
        (continuous_const.sub (Real.continuous_exp.comp continuous_neg))).continuousOn
    have hD_mono : StrictMonoOn D (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) hD_cont fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have h1 := hasDerivAt_neg_expIntegralSeries_neg t; rw [ite_eq_right ht.ne'] at h1
      have h2 : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t := by
        simpa using ((hasDerivAt_neg t).exp).const_sub (1 : ℝ)
      rw [(h1.fun_sub h2).deriv]
      have hgt : 1 + t < Real.exp t := by linarith [Real.add_one_lt_exp ht.ne']
      have hexp_lt : (1 + t) * Real.exp (-t) < 1 :=
        (mul_lt_mul_of_pos_right hgt (Real.exp_pos _)).trans_eq
          (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
      have ht_ne := ht.ne'
      rw [show (1 - Real.exp (-t)) / t - Real.exp (-t) = (1 - (1 + t) * Real.exp (-t)) / t by
        field_simp [ht_ne]; ring]
      exact div_pos (sub_pos.mpr hexp_lt) ht
    have h0 := hD_mono le_rfl hx.le hx; dsimp only [D] at h0
    rw [neg_zero, Real.expIntegralSeries_zero, Real.exp_zero, sub_self, sub_zero] at h0; linarith
  · let M : ℝ → ℝ := fun u ↦ u + Real.expIntegralSeries (-u)
    have hM_cont : ContinuousOn M (Ici 0) := (continuous_id.add
      (Real.differentiable_expIntegralSeries.continuous.comp continuous_neg)).continuousOn
    have hM_mono : StrictMonoOn M (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) hM_cont fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have h1 := (hasDerivAt_neg_expIntegralSeries_neg t).fun_neg; rw [ite_eq_right ht.ne'] at h1
      have hsum : HasDerivAt M (1 + -((1 - Real.exp (-t)) / t)) t :=
        ((hasDerivAt_id' t).fun_add h1).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by dsimp only [M]; ring)
      rw [hsum.deriv]; have ht_ne := ht.ne'
      rw [show 1 + -((1 - Real.exp (-t)) / t) = (Real.exp (-t) - (1 - t)) / t by
        field_simp [ht_ne]; ring]
      exact div_pos (sub_pos.mpr (by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ht_ne)])) ht
    have h0 := hM_mono le_rfl hx.le hx; dsimp only [M] at h0
    rw [neg_zero, Real.expIntegralSeries_zero, add_zero] at h0; linarith

/-- Strict positivity $K(x) > 0$ of `rationalReproductionKernel` on $(0, \infty)$. -/
theorem rationalReproductionKernel_pos {x : ℝ} (hx : 0 < x) :
    0 < rationalReproductionKernel x := by
  rw [rationalReproductionKernel_def, ← neg_expIntegralSeries_neg_eq hx]
  exact div_pos ((sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).trans
    (neg_expIntegralSeries_neg_bounds hx).1) hx

/-- Derivative $K'(x) = \frac{(1 - e^{-x}) - (\gamma + \ln x + \Gamma(0, x))}{x^2}$ of
`rationalReproductionKernel` at every $x > 0$. -/
theorem hasDerivAt_rationalReproductionKernel {x : ℝ} (hx : 0 < x) :
    HasDerivAt rationalReproductionKernel ((1 - Real.exp (-x) -
      (Real.eulerMascheroniConstant + Real.log x + Real.upperIncompleteGamma 0 x)) / x ^ 2) x := by
  have hd_num := hasDerivAt_neg_expIntegralSeries_neg x; rw [ite_eq_right hx.ne'] at hd_num
  have hev : (fun u : ℝ ↦ -Real.expIntegralSeries (-u) / u) =ᶠ[𝓝 x] rationalReproductionKernel := by
    filter_upwards [Ioi_mem_nhds hx] with u (hu : 0 < u)
    rw [rationalReproductionKernel_def, neg_expIntegralSeries_neg_eq hu]
  refine ((hd_num.div (hasDerivAt_id' x) hx.ne').congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [neg_expIntegralSeries_neg_eq hx]; have hx_ne := hx.ne'; field_simp [hx_ne]

/-- Continuity of `rationalReproductionKernel` on $(0, \infty)$. -/
theorem continuousOn_rationalReproductionKernel :
    ContinuousOn rationalReproductionKernel (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_rationalReproductionKernel hx).continuousAt.continuousWithinAt

/-- Strict antitonicity of `rationalReproductionKernel` on $(0, \infty)$. -/
theorem strictAntiOn_rationalReproductionKernel :
    StrictAntiOn rationalReproductionKernel (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) continuousOn_rationalReproductionKernel
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(hasDerivAt_rationalReproductionKernel hx).deriv]
  have hlt := (neg_expIntegralSeries_neg_bounds hx).1; rw [neg_expIntegralSeries_neg_eq hx] at hlt
  exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sq_pos_of_pos hx)

/-- Right-hand boundary limit $\lim_{x \to 0^+} K(x) = 1$ of `rationalReproductionKernel`. -/
theorem tendsto_rationalReproductionKernel_nhdsGT_zero :
    Tendsto rationalReproductionKernel (𝓝[>] 0) (𝓝 1) := by
  have hd0 := hasDerivAt_neg_expIntegralSeries_neg 0; rw [ite_eq_left rfl] at hd0
  refine hd0.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [rationalReproductionKernel_def, ← neg_expIntegralSeries_neg_eq hx]
  simp only [zero_add, neg_zero, Real.expIntegralSeries_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]

/-- Tail limit $\lim_{x \to +\infty} K(x) = 0$ of `rationalReproductionKernel`. -/
theorem tendsto_rationalReproductionKernel_atTop_zero :
    Tendsto rationalReproductionKernel atTop (𝓝 0) := by
  have h1 := (tendsto_const_nhds (x := Real.eulerMascheroniConstant)).div_atTop tendsto_id
  have h2 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3 := (Real.tendsto_upperIncompleteGamma_atTop 0).div_atTop tendsto_id
  refine (by simpa using (h1.add h2).add h3 : Tendsto
    (fun x : ℝ ↦ Real.eulerMascheroniConstant / x + Real.log x / x +
      Real.upperIncompleteGamma 0 x / x) atTop (𝓝 0)).congr fun x ↦ by
    rw [rationalReproductionKernel_def]; ring

/-- `rationalReproductionKernel` maps $(0, \infty)$ bijectively onto $(0, 1)$. -/
theorem bijOn_rationalReproductionKernel_Ioi :
    BijOn rationalReproductionKernel (Ioi 0) (Ioo 0 1) := by
  refine ⟨fun x (hx : 0 < x) ↦ ⟨rationalReproductionKernel_pos hx, ?_⟩,
    strictAntiOn_rationalReproductionKernel.injOn, fun y ⟨hy0, hy1⟩ ↦ ?_⟩
  · rw [rationalReproductionKernel_def, ← neg_expIntegralSeries_neg_eq hx, div_lt_one hx]
    exact (neg_expIntegralSeries_neg_bounds hx).2
  · obtain ⟨a, ha_pos, hay⟩ := (eventually_mem_nhdsWithin.and
      (tendsto_rationalReproductionKernel_nhdsGT_zero.eventually (Ioi_mem_nhds hy1))).exists
    obtain ⟨b, hab, hby⟩ := ((eventually_ge_atTop a).and
      (tendsto_rationalReproductionKernel_atTop_zero.eventually (Iio_mem_nhds hy0))).exists
    obtain ⟨x, hxIcc, hxeq⟩ := intermediate_value_Icc' hab
      (continuousOn_rationalReproductionKernel.mono fun u hu ↦ ha_pos.trans_le hu.1)
      ⟨hby.le, hay.le⟩
    exact ⟨x, ha_pos.trans_le hxIcc.1, hxeq⟩

end Papers.arxiv_2404_14035
