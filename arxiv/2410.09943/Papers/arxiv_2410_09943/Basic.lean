module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Okhrati, "Dynamic Estimation of
   Learning Rates Using a Non-Linear Autoregressive Model", arXiv:2410.09943 (v2),
   https://arxiv.org/abs/2410.09943. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Basic Definitions, Clipping Operators, Estimators, and Assumptions for Nlar

Core definitions, measurability lemmas, bounds, and algebraic estimator decompositions for
Ramin Okhrati's *Dynamic Estimation of Learning Rates Using a Non-Linear Autoregressive Model*
(`arXiv:2410.09943v2`), matching Sections 2 and 3 (`sections/notation.tex`,
`sections/nlar_aglorithms.tex`).

## Main declarations

* `Papers.arxiv_2410_09943.partialDeriv`: partial derivative of a loss function `L : (𝒟 → ℝ) → ℝ`
  along coordinate `d : 𝒟`, together with `stronglyMeasurable_partialDeriv_comp`.
* `Papers.arxiv_2410_09943.globalClip`, `Papers.arxiv_2410_09943.lowerClip`,
  `Papers.arxiv_2410_09943.rawLowerClip`: global norm clipping (`f^⋆`) and elementwise lower
  clipping (`cl^{(B')}`), both literal and boundary-repaired.
* `Papers.arxiv_2410_09943.noiseMag`: adaptive noise scale `σ_t(d)` (`\eqref{eq:sigmajs}`).
* `Papers.arxiv_2410_09943.nlarBasicEstimator`,
  `Papers.arxiv_2410_09943.nlarMomentumEstimator`,
  `Papers.arxiv_2410_09943.nlarSimpleMomentumEstimator`: learning-rate estimators
  `\eqref{eq:ktheta}`, `\eqref{eq:ktheta3}`, and `\eqref{eq:zetastar}` together with their
  rearrangement decompositions (`nlarBasicEstimator_eq_decomp`,
  `nlarMomentumEstimator_eq_decomp`, `nlarSimpleMomentumEstimator_eq_decomp`).
* `Papers.arxiv_2410_09943.nlarMomentumAux`, `Papers.arxiv_2410_09943.nlarSimpleMomentumAux`,
  `Papers.arxiv_2410_09943.nlarMomentumWeight`: dynamic momentum schedule `\eqref{eq:rho_t}` and
  simplified momentum schedule.
* `Papers.arxiv_2410_09943.IsNlarNoise`, `Papers.arxiv_2410_09943.IsEventuallyNonzeroGrad`,
  `Papers.arxiv_2410_09943.HasNlarBasicUpdate`,
  `Papers.arxiv_2410_09943.HasNlarMomentumUpdate`,
  `Papers.arxiv_2410_09943.HasNlarSimpleMomentumUpdate`,
  `Papers.arxiv_2410_09943.HasNlarVelocityRecurrence`,
  `Papers.arxiv_2410_09943.HasNoiseScaleSummable`,
  `Papers.arxiv_2410_09943.HasEstimatorRegularity`,
  `Papers.arxiv_2410_09943.HasMomentumDecay`,
  `Papers.arxiv_2410_09943.HasSimpleMomentumDecay`: paper assumptions and update rules.

## Source correspondence

* `sections/notation.tex`: `partialDeriv`, `nlarNaturalFiltration`.
* `sections/nlar_aglorithms.tex`:
  - `\eqref{eq:Nlar_main}`: `HasNlarBasicUpdate`.
  - `\label{assump:epsilon}`: `HasNlarBasicUpdate` (a), `IsNlarNoise` (b),
    `IsEventuallyNonzeroGrad` (c).
  - `\label{assump:grad}`, `\eqref{eq:sigmajs}`, `\eqref{eq:m}`: `noiseMag`,
    `HasNoiseScaleSummable`.
  - `\eqref{eq:ktheta}`, `\eqref{eq:kprime}`: `nlarBasicEstimator`,
    `HasEstimatorRegularity`.
  - `\eqref{eq:mu_update_rule}`, `\eqref{eq:vels}`, `\eqref{eq:cbd}`, `\eqref{eq:ktheta3}`:
    `HasNlarMomentumUpdate`, `HasNlarVelocityRecurrence`, `HasMomentumDecay`,
    `nlarMomentumEstimator`.
  - `\eqref{eq:rho_t}`, `\eqref{eq:global_clipping}`: `nlarMomentumAux`, `nlarMomentumWeight`,
    `globalClip`.
  - `\eqref{eq:cbd2}`, `\eqref{eq:zetastar}`, `\eqref{eq:clbprime}`: `HasSimpleMomentumDecay`,
    `nlarSimpleMomentumEstimator`, `nlarSimpleMomentumAux`, `lowerClip`, `rawLowerClip`.

## Formalization Notes

See `README.md#formalization-notes` for boundary behavior of `rawLowerClip` at `|x| = B'`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_09943

/-! ### Partial Derivatives and Natural Filtration -/

section DerivativesAndFiltration

/-- First-order partial derivative of `L : (𝒟 → ℝ) → ℝ` along dimension `d : 𝒟` at parameter
vector `x : 𝒟 → ℝ`. -/
noncomputable def partialDeriv {𝒟 : Type*} (L : (𝒟 → ℝ) → ℝ) (d : 𝒟) (x : 𝒟 → ℝ) : ℝ :=
  let _ := Classical.decEq 𝒟
  deriv (fun u : ℝ ↦ L (Function.update x d u)) (x d)

theorem partialDeriv_def {𝒟 : Type*} (L : (𝒟 → ℝ) → ℝ) (d : 𝒟) (x : 𝒟 → ℝ) :
    partialDeriv L d x =
      let _ := Classical.decEq 𝒟
      deriv (fun u : ℝ ↦ L (Function.update x d u)) (x d) := by rfl

/-- If `L : (𝒟 → ℝ) → ℝ` is measurable with respect to the product `σ`-algebra and admits a
derivative along coordinate `d` at every `x`, then `partialDeriv L d` is measurable. -/
theorem measurable_partialDeriv {𝒟 : Type*} (L : (𝒟 → ℝ) → ℝ) (d : 𝒟)
    (hL_meas : Measurable L)
    (hL_diff : ∀ x : 𝒟 → ℝ, DifferentiableAt ℝ
      (fun u : ℝ ↦ let _ := Classical.decEq 𝒟; L (Function.update x d u)) (x d)) :
    Measurable (partialDeriv L d) := by
  classical
  let h : ℕ → (𝒟 → ℝ) → ℝ := fun n x ↦
    ((n : ℝ) + 1) * (L (Function.update x d (x d + ((n : ℝ) + 1)⁻¹)) - L x)
  have hh_meas : ∀ n : ℕ, Measurable (h n) := fun n ↦ by
    have hupd : Measurable fun x : 𝒟 → ℝ ↦ Function.update x d (x d + ((n : ℝ) + 1)⁻¹) := by
      rw [measurable_pi_iff]
      intro j
      by_cases hj : j = d
      · subst hj
        have hsum : Measurable (fun x : 𝒟 → ℝ ↦ x j + ((n : ℝ) + 1)⁻¹) :=
          (measurable_pi_apply (X := fun _ : 𝒟 ↦ ℝ) j).add_const (((n : ℝ) + 1)⁻¹)
        simpa [Function.update_self] using hsum
      · simpa [Function.update_of_ne hj] using measurable_pi_apply (X := fun _ : 𝒟 ↦ ℝ) j
    exact measurable_const.mul ((hL_meas.comp hupd).sub hL_meas)
  have hlim : ∀ x : 𝒟 → ℝ, Tendsto (fun n : ℕ ↦ h n x) atTop (𝓝 (partialDeriv L d x)) := by
    intro x
    have hslp := (hL_diff x).hasDerivAt.tendsto_slope_zero_right
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      · exact Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity)
    refine (hslp.comp hinv).congr fun n ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, inv_inv, h]
    have hupd0 : Function.update x d (x d) = x := Function.update_eq_self d x
    rw [hupd0]
  exact measurable_of_tendsto_metrizable hh_meas (tendsto_pi_nhds.mpr hlim)

/-- If `θ t` is `ℱ t`-measurable componentwise, `L` is measurable, and `L` is partially
differentiable along `d`, then `ω ↦ partialDeriv L d (θ t ω)` is strongly `ℱ t`-measurable. -/
theorem stronglyMeasurable_partialDeriv_comp {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {L : (𝒟 → ℝ) → ℝ} {θ : ℕ → Ω → 𝒟 → ℝ} {d : 𝒟}
    (hθ_meas : ∀ t d', StronglyMeasurable[ℱ t] (fun ω ↦ θ t ω d'))
    (hL_meas : Measurable L)
    (hL_diff : ∀ x : 𝒟 → ℝ, DifferentiableAt ℝ
      (fun u : ℝ ↦ let _ := Classical.decEq 𝒟; L (Function.update x d u)) (x d))
    (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω ↦ partialDeriv L d (θ t ω)) := by
  have hθt : Measurable[ℱ t] (θ t) :=
    (@measurable_pi_iff Ω 𝒟 (fun _ ↦ ℝ) (ℱ t) _ (θ t)).mpr fun d' ↦ (hθ_meas t d').measurable
  exact ((measurable_partialDeriv L d hL_meas hL_diff).comp hθt).stronglyMeasurable
    (mα := ℱ t)

/-- Natural filtration `ℱ_t` generated by `(θ s ·)_{0 ≤ s ≤ t}` on countable parameter index
sets `𝒟`. -/
noncomputable def nlarNaturalFiltration {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    [Countable 𝒟] (θ : ℕ → Ω → 𝒟 → ℝ)
    (hθ : ∀ t d, StronglyMeasurable (fun ω ↦ θ t ω d)) : Filtration ℕ mΩ :=
  Filtration.natural θ fun t ↦
    (measurable_pi_iff.mpr fun d ↦ (hθ t d).measurable).stronglyMeasurable

theorem nlarNaturalFiltration_def {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    [Countable 𝒟] (θ : ℕ → Ω → 𝒟 → ℝ)
    (hθ : ∀ t d, StronglyMeasurable (fun ω ↦ θ t ω d)) :
    nlarNaturalFiltration θ hθ =
      Filtration.natural θ fun t ↦
        (measurable_pi_iff.mpr fun d ↦ (hθ t d).measurable).stronglyMeasurable := by rfl

/-- Coordinate projections `ω ↦ θ t ω d` are strongly adapted to `nlarNaturalFiltration θ hθ`. -/
theorem stronglyAdapted_coord_nlarNaturalFiltration {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    [Countable 𝒟] (θ : ℕ → Ω → 𝒟 → ℝ)
    (hθ : ∀ t d, StronglyMeasurable (fun ω ↦ θ t ω d)) (d : 𝒟) :
    StronglyAdapted (nlarNaturalFiltration θ hθ) (fun t ω ↦ θ t ω d) := by
  intro t
  have hmeas_vec : Measurable[nlarNaturalFiltration θ hθ t] (θ t) := by
    rw [nlarNaturalFiltration_def, Filtration.natural]
    exact Measurable.le
      (le_biSup (fun j ↦ MeasurableSpace.comap (θ j) inferInstance) (by simp : t ∈ {j | j ≤ t}))
      (comap_measurable (θ t))
  exact ((measurable_pi_apply (X := fun _ : 𝒟 ↦ ℝ) d).comp hmeas_vec).stronglyMeasurable
    (mα := nlarNaturalFiltration θ hθ t)

end DerivativesAndFiltration

/-! ### Clipping Operators and Noise Scale -/

section ClippingAndNoise

/-- Global Euclidean gradient norm clipping `b * g d / √(∑ d', (g d')^2)`. When `g = 0`, division
by `0` evaluates to `0`. -/
noncomputable def globalClip {𝒟 : Type*} [Fintype 𝒟] (b : ℝ) (g : 𝒟 → ℝ) (d : 𝒟) : ℝ :=
  b * (g d / Real.sqrt (∑ d' : 𝒟, (g d') ^ 2))

theorem globalClip_def {𝒟 : Type*} [Fintype 𝒟] (b : ℝ) (g : 𝒟 → ℝ) (d : 𝒟) :
    globalClip b g d = b * (g d / Real.sqrt (∑ d' : 𝒟, (g d') ^ 2)) := by rfl

/-- Global clipping satisfies `|globalClip b g d| ≤ |b|` unconditionally. -/
theorem abs_globalClip_le {𝒟 : Type*} [Fintype 𝒟] (b : ℝ) (g : 𝒟 → ℝ) (d : 𝒟) :
    |globalClip b g d| ≤ |b| := by
  rw [globalClip_def, abs_mul, abs_div]
  set r : ℝ := Real.sqrt (∑ d' : 𝒟, (g d') ^ 2)
  have hsq : (g d) ^ 2 ≤ ∑ d' : 𝒟, (g d') ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ d)
  have hle_r : |g d| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  rw [abs_of_nonneg hr_nonneg]
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · rw [← hr0, div_zero, mul_zero]
    exact abs_nonneg b
  · have hdiv : |g d| / r ≤ 1 := (div_le_one hr_pos).mpr hle_r
    simpa [mul_one] using mul_le_mul_of_nonneg_left hdiv (abs_nonneg b)

/-- Global clipping preserves non-vanishing coordinates whenever `b ≠ 0`. -/
theorem globalClip_ne_zero {𝒟 : Type*} [Fintype 𝒟] {b : ℝ} (hb : b ≠ 0)
    {g : 𝒟 → ℝ} {d : 𝒟} (hg : g d ≠ 0) : globalClip b g d ≠ 0 := by
  rw [globalClip_def]
  have hsum_pos : 0 < ∑ d' : 𝒟, (g d') ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hg)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ d))
  have hr_pos : 0 < Real.sqrt (∑ d' : 𝒟, (g d') ^ 2) := Real.sqrt_pos.mpr hsum_pos
  exact mul_ne_zero hb (div_ne_zero hg hr_pos.ne')

/-- Whenever `g` has at least one nonzero coordinate, the squared Euclidean norm of
`globalClip b g` equals `b ^ 2`. -/
theorem sum_sq_globalClip {𝒟 : Type*} [Fintype 𝒟] (b : ℝ) {g : 𝒟 → ℝ}
    (hg : ∃ d : 𝒟, g d ≠ 0) :
    ∑ d : 𝒟, (globalClip b g d) ^ 2 = b ^ 2 := by
  obtain ⟨d₀, hd₀⟩ := hg
  have hsum_pos : 0 < ∑ d' : 𝒟, (g d') ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hd₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ d₀))
  have hterm : ∀ d : 𝒟, (globalClip b g d) ^ 2 =
      b ^ 2 * (g d) ^ 2 / (∑ d' : 𝒟, (g d') ^ 2) := fun d ↦ by
    rw [globalClip_def, mul_pow, div_pow, Real.sq_sqrt hsum_pos.le, mul_div_assoc]
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ (b ^ 2) hsum_pos.ne'

/-- If coordinate gradients are `m`-strongly measurable on a finite `𝒟`, then `globalClip b`
applied to the gradient vector is `m`-strongly measurable. -/
theorem stronglyMeasurable_globalClip {Ω 𝒟 : Type*} [Fintype 𝒟]
    {m : MeasurableSpace Ω} {b : ℝ} {g : Ω → 𝒟 → ℝ}
    (hg : ∀ d', StronglyMeasurable[m] (fun ω ↦ g ω d')) (d : 𝒟) :
    StronglyMeasurable[m] (fun ω ↦ globalClip b (g ω) d) := by
  have hsum : Measurable[m] (fun ω ↦ ∑ d' : 𝒟, (g ω d') ^ 2) :=
    Finset.measurable_sum Finset.univ fun d' _ ↦ (hg d').measurable.pow_const 2
  have hsqrt : Measurable[m] (fun ω ↦ Real.sqrt (∑ d' : 𝒟, (g ω d') ^ 2)) :=
    Real.continuous_sqrt.measurable.comp hsum
  have hdiv : Measurable[m] (fun ω ↦ g ω d / Real.sqrt (∑ d' : 𝒟, (g ω d') ^ 2)) :=
    (hg d).measurable.div hsqrt
  exact (measurable_const.mul hdiv).stronglyMeasurable

/-- Strict-indicator lower clipping expression
`x * 1_{|x| > B'} + sign(x) * B' * 1_{|x| < B'}`, which evaluates to `0` at `|x| = B'`. -/
noncomputable def rawLowerClip (B' x : ℝ) : ℝ :=
  (if B' < |x| then x else 0) +
    (if |x| < B' then (if 0 ≤ x then 1 else -1) * B' else 0)

theorem rawLowerClip_def (B' x : ℝ) :
    rawLowerClip B' x =
      (if B' < |x| then x else 0) +
        (if |x| < B' then (if 0 ≤ x then 1 else -1) * B' else 0) := by rfl

/-- Boundary-continuous elementwise lower clipping returning `± B'` when `|x| < B'` and `x` when
`B' ≤ |x|`. -/
noncomputable def lowerClip (B' x : ℝ) : ℝ :=
  if |x| < B' then (if 0 ≤ x then B' else -B') else x

theorem lowerClip_def (B' x : ℝ) :
    lowerClip B' x = if |x| < B' then (if 0 ≤ x then B' else -B') else x := by rfl

/-- Away from `|x| = B'`, `lowerClip B' x` agrees with `rawLowerClip B' x`. -/
theorem lowerClip_eq_rawLowerClip_of_abs_ne {B' x : ℝ} (hne : |x| ≠ B') :
    lowerClip B' x = rawLowerClip B' x := by
  rw [lowerClip_def, rawLowerClip_def]
  rcases lt_trichotomy |x| B' with hlt | heq | hgt
  · have hnot : ¬ B' < |x| := not_lt.mpr hlt.le
    simp only [hlt, hnot, ↓reduceIte, zero_add]
    split_ifs <;> ring
  · exact absurd heq hne
  · have hnot : ¬ |x| < B' := not_lt.mpr hgt.le
    simp [hgt, hnot]

/-- For `0 ≤ B'`, `B' ≤ |lowerClip B' x|` holds for all `x : ℝ`. -/
theorem le_abs_lowerClip {B' : ℝ} (hB' : 0 ≤ B') (x : ℝ) : B' ≤ |lowerClip B' x| := by
  rw [lowerClip_def]
  split_ifs with h1 h2
  · simp [abs_of_nonneg hB']
  · simp [abs_neg, abs_of_nonneg hB']
  · exact le_of_not_gt h1

/-- `|lowerClip B' x| ≤ max |x| B'` for `0 ≤ B'`. -/
theorem abs_lowerClip_le {B' : ℝ} (hB' : 0 ≤ B') (x : ℝ) :
    |lowerClip B' x| ≤ max |x| B' := by
  rw [lowerClip_def]
  split_ifs with h1 h2
  · simp [abs_of_nonneg hB']
  · simp [abs_neg, abs_of_nonneg hB']
  · exact le_max_left _ _

/-- `lowerClip B'` preserves strong measurability. -/
theorem stronglyMeasurable_lowerClip_comp {Ω : Type*} {m : MeasurableSpace Ω}
    {B' : ℝ} {h : Ω → ℝ} (hh : StronglyMeasurable[m] h) :
    StronglyMeasurable[m] (fun ω ↦ lowerClip B' (h ω)) := by
  have hm : Measurable[m] (fun ω ↦ lowerClip B' (h ω)) := by
    have h1 : MeasurableSet[m] {ω | |h ω| < B'} :=
      (continuous_abs.measurable.comp hh.measurable) (measurableSet_Iio)
    have h2 : MeasurableSet[m] {ω | (0 : ℝ) ≤ h ω} :=
      hh.measurable measurableSet_Ici
    exact Measurable.ite h1
      (Measurable.ite h2 measurable_const measurable_const) hh.measurable
  exact hm.stronglyMeasurable

/-- Adaptive noise magnitude equal to `min (c, |f|)` when the partial derivative `g` is nonzero
and `c` otherwise. -/
noncomputable def noiseMag (c g f : ℝ) : ℝ :=
  if g ≠ 0 then min c |f| else c

theorem noiseMag_def (c g f : ℝ) :
    noiseMag c g f = if g ≠ 0 then min c |f| else c := by rfl

@[simp, grind =] theorem noiseMag_of_ne_zero {c g f : ℝ} (hg : g ≠ 0) :
    noiseMag c g f = min c |f| := by simp [noiseMag_def, hg]

@[simp, grind =] theorem noiseMag_of_zero {c f : ℝ} :
    noiseMag c 0 f = c := by simp [noiseMag_def]

/-- `noiseMag c g f` is strictly positive whenever `0 < c` and `g ≠ 0 → f ≠ 0`. -/
theorem noiseMag_pos {c g f : ℝ} (hc : 0 < c) (hf : g ≠ 0 → f ≠ 0) :
    0 < noiseMag c g f := by
  rw [noiseMag_def]
  split_ifs with hg
  · exact lt_min hc (abs_pos.mpr (hf hg))
  · exact hc

/-- `noiseMag c g f ≤ c` unconditionally. -/
theorem noiseMag_le (c g f : ℝ) : noiseMag c g f ≤ c := by
  rw [noiseMag_def]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- When `g ≠ 0`, `f ≠ 0`, and `0 < c`, `(noiseMag c g f)⁻¹ * f` has square `≥ 1`. -/
theorem one_le_sq_inv_noiseMag_mul {c g f : ℝ} (hc : 0 < c) (hg : g ≠ 0) (hf : f ≠ 0) :
    1 ≤ ((noiseMag c g f)⁻¹ * f) ^ 2 := by
  rw [noiseMag_of_ne_zero hg]
  have hσ_pos : 0 < min c |f| := lt_min hc (abs_pos.mpr hf)
  have hle : min c |f| ≤ |f| := min_le_right _ _
  have habs_ge : 1 ≤ |(min c |f|)⁻¹ * f| := by
    rw [abs_mul, abs_inv, abs_of_pos hσ_pos, inv_mul_eq_div, one_le_div hσ_pos]
    exact hle
  calc (1 : ℝ) = 1 ^ 2 := by norm_num
    _ ≤ |(min c |f|)⁻¹ * f| ^ 2 := pow_le_pow_left₀ zero_le_one habs_ge 2
    _ = ((min c |f|)⁻¹ * f) ^ 2 := sq_abs _

/-- If `0 < c`, `|f| ≤ |b|`, and `g ≠ 0 → f ≠ 0`, then
`((noiseMag c g f)⁻¹ * f)^2 ≤ 1 + (c⁻¹ * b)^2`. -/
theorem sq_inv_noiseMag_mul_le {c b g f : ℝ} (hc : 0 < c) (hfb : |f| ≤ |b|)
    (hf : g ≠ 0 → f ≠ 0) :
    ((noiseMag c g f)⁻¹ * f) ^ 2 ≤ 1 + (c⁻¹ * b) ^ 2 := by
  rw [noiseMag_def]
  split_ifs with hg
  · by_cases hfc : |f| ≤ c
    · rw [min_eq_right hfc]
      have h1 : |(|f|)⁻¹ * f| = 1 := by
        rw [abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ (abs_ne_zero.mpr (hf hg))]
      have hsq1 : ((|f|)⁻¹ * f) ^ 2 = 1 := by
        rw [← sq_abs, h1, one_pow]
      rw [hsq1]
      linarith [sq_nonneg (c⁻¹ * b)]
    · have hcf : c ≤ |f| := le_of_not_ge hfc
      rw [min_eq_left hcf]
      have habs : |c⁻¹ * f| ≤ |c⁻¹ * b| := by
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos hc]
        exact mul_le_mul_of_nonneg_left hfb (inv_nonneg.mpr hc.le)
      have hsq : (c⁻¹ * f) ^ 2 ≤ (c⁻¹ * b) ^ 2 := by
        rw [← sq_abs (c⁻¹ * f), ← sq_abs (c⁻¹ * b)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith
  · have habs : |c⁻¹ * f| ≤ |c⁻¹ * b| := by
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left hfb (inv_nonneg.mpr hc.le)
    have hsq : (c⁻¹ * f) ^ 2 ≤ (c⁻¹ * b) ^ 2 := by
      rw [← sq_abs (c⁻¹ * f), ← sq_abs (c⁻¹ * b)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith

/-- `noiseMag` preserves strong measurability of its three arguments. -/
theorem stronglyMeasurable_noiseMag {Ω : Type*} {m : MeasurableSpace Ω}
    {c g f : Ω → ℝ} (hc : StronglyMeasurable[m] c) (hg : StronglyMeasurable[m] g)
    (hf : StronglyMeasurable[m] f) :
    StronglyMeasurable[m] (fun ω ↦ noiseMag (c ω) (g ω) (f ω)) := by
  have hset : MeasurableSet[m] {ω | g ω ≠ 0} :=
    (hg.measurable (measurableSet_singleton (0 : ℝ))).compl
  have hm : Measurable[m] (fun ω ↦ noiseMag (c ω) (g ω) (f ω)) :=
    Measurable.ite hset (hc.measurable.min (continuous_abs.measurable.comp hf.measurable))
      hc.measurable
  exact hm.stronglyMeasurable

end ClippingAndNoise

/-! ### Learning Rate Estimators and Algebraic Decompositions -/

section Estimators

/-- Coordinate step difference `θ (s + 1) ω d - θ s ω d`. -/
def stepDiff {Ω 𝒟 : Type*} (θ : ℕ → Ω → 𝒟 → ℝ) (s : ℕ) (d : 𝒟) (ω : Ω) : ℝ :=
  θ (s + 1) ω d - θ s ω d

@[simp, grind =] theorem stepDiff_apply {Ω 𝒟 : Type*} (θ : ℕ → Ω → 𝒟 → ℝ)
    (s : ℕ) (d : 𝒟) (ω : Ω) :
    stepDiff θ s d ω = θ (s + 1) ω d - θ s ω d := by rfl

/-- General non-linear autoregressive learning-rate estimator weighting mapped partial derivatives
`F s ω d` by `(σ s ω d)⁻¹` with adaptive regularization processes `k'` and `k`. -/
noncomputable def nlarBasicEstimator {Ω 𝒟 : Type*}
    (k' k : ℕ → Ω → 𝒟 → ℝ) (σ F : ℕ → Ω → 𝒟 → ℝ) (θ : ℕ → Ω → 𝒟 → ℝ)
    (t : ℕ) (d : 𝒟) (ω : Ω) : ℝ :=
  (k' t ω d - ∑ s ∈ Finset.range (t + 1), (σ s ω d)⁻¹ ^ 2 * F s ω d * stepDiff θ s d ω) /
    (k t ω d + ∑ s ∈ Finset.range (t + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2)

theorem nlarBasicEstimator_def {Ω 𝒟 : Type*}
    (k' k : ℕ → Ω → 𝒟 → ℝ) (σ F : ℕ → Ω → 𝒟 → ℝ) (θ : ℕ → Ω → 𝒟 → ℝ)
    (t : ℕ) (d : 𝒟) (ω : Ω) :
    nlarBasicEstimator k' k σ F θ t d ω =
      (k' t ω d - ∑ s ∈ Finset.range (t + 1), (σ s ω d)⁻¹ ^ 2 * F s ω d * stepDiff θ s d ω) /
        (k t ω d + ∑ s ∈ Finset.range (t + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2) := by rfl

/-- Momentum learning-rate estimator specializing `nlarBasicEstimator` to `k' t ω d = k * ζ₀ ω d`
and constant `k`. -/
noncomputable def nlarMomentumEstimator {Ω 𝒟 : Type*}
    (k : ℝ) (ζ₀ : Ω → 𝒟 → ℝ) (σ F : ℕ → Ω → 𝒟 → ℝ) (θ : ℕ → Ω → 𝒟 → ℝ)
    (t : ℕ) (d : 𝒟) (ω : Ω) : ℝ :=
  nlarBasicEstimator (fun _ ω' d' ↦ k * ζ₀ ω' d') (fun _ _ _ ↦ k) σ F θ t d ω

theorem nlarMomentumEstimator_def {Ω 𝒟 : Type*}
    (k : ℝ) (ζ₀ : Ω → 𝒟 → ℝ) (σ F : ℕ → Ω → 𝒟 → ℝ) (θ : ℕ → Ω → 𝒟 → ℝ)
    (t : ℕ) (d : 𝒟) (ω : Ω) :
    nlarMomentumEstimator k ζ₀ σ F θ t d ω =
      (k * ζ₀ ω d - ∑ s ∈ Finset.range (t + 1), (σ s ω d)⁻¹ ^ 2 * F s ω d * stepDiff θ s d ω) /
        (k + ∑ s ∈ Finset.range (t + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2) := by rfl

/-- Simplified momentum learning-rate estimator omitting inverse noise-scale weights inside the
numerator and denominator sums. -/
noncomputable def nlarSimpleMomentumEstimator {Ω 𝒟 : Type*}
    (k : ℝ) (ζ₀ : Ω → 𝒟 → ℝ) (F : ℕ → Ω → 𝒟 → ℝ) (θ : ℕ → Ω → 𝒟 → ℝ)
    (t : ℕ) (d : 𝒟) (ω : Ω) : ℝ :=
  (k * ζ₀ ω d - ∑ s ∈ Finset.range (t + 1), F s ω d * stepDiff θ s d ω) /
    (k + ∑ s ∈ Finset.range (t + 1), (F s ω d) ^ 2)

theorem nlarSimpleMomentumEstimator_def {Ω 𝒟 : Type*}
    (k : ℝ) (ζ₀ : Ω → 𝒟 → ℝ) (F : ℕ → Ω → 𝒟 → ℝ) (θ : ℕ → Ω → 𝒟 → ℝ)
    (t : ℕ) (d : 𝒟) (ω : Ω) :
    nlarSimpleMomentumEstimator k ζ₀ F θ t d ω =
      (k * ζ₀ ω d - ∑ s ∈ Finset.range (t + 1), F s ω d * stepDiff θ s d ω) /
        (k + ∑ s ∈ Finset.range (t + 1), (F s ω d) ^ 2) := by rfl

/-- Algebraic rearrangement of `nlarBasicEstimator` under a momentum step increment
`stepDiff θ s d ω = ρ s ω d * v s ω d - γ d * F s ω d + σ s ω d * ε (s + 1) ω d` when
`σ s ω d ≠ 0` for `s ≤ t`. -/
theorem nlarBasicEstimator_eq_decomp {Ω 𝒟 : Type*}
    (k' k : ℕ → Ω → 𝒟 → ℝ) (σ F ρ v ε : ℕ → Ω → 𝒟 → ℝ) (θ : ℕ → Ω → 𝒟 → ℝ)
    (γ : 𝒟 → ℝ) (t : ℕ) (d : 𝒟) (ω : Ω)
    (hσ : ∀ s ≤ t, σ s ω d ≠ 0)
    (hupd : ∀ s ≤ t,
      stepDiff θ s d ω = ρ s ω d * v s ω d - γ d * F s ω d + σ s ω d * ε (s + 1) ω d) :
    nlarBasicEstimator k' k σ F θ t d ω =
      (k' t ω d + γ d * ∑ s ∈ Finset.range (t + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2 -
        (∑ s ∈ Finset.range (t + 1), (σ s ω d)⁻¹ * F s ω d * ε (s + 1) ω d) -
        (∑ s ∈ Finset.range (t + 1), (σ s ω d)⁻¹ ^ 2 * ρ s ω d * v s ω d * F s ω d)) /
      (k t ω d + ∑ s ∈ Finset.range (t + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2) := by
  rw [nlarBasicEstimator_def]
  have hsum : ∑ s ∈ Finset.range (t + 1), (σ s ω d)⁻¹ ^ 2 * F s ω d * stepDiff θ s d ω =
      - (γ d * ∑ s ∈ Finset.range (t + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2) +
      (∑ s ∈ Finset.range (t + 1), (σ s ω d)⁻¹ * F s ω d * ε (s + 1) ω d) +
      (∑ s ∈ Finset.range (t + 1), (σ s ω d)⁻¹ ^ 2 * ρ s ω d * v s ω d * F s ω d) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hσs : σ s ω d ≠ 0 := hσ s hst
    rw [hupd s hst]
    field_simp [hσs]
    ring
  rw [hsum]
  ring_nf

/-- Algebraic rearrangement of `nlarMomentumEstimator` under a momentum step increment when
`σ s ω d ≠ 0` for `s ≤ t`. -/
theorem nlarMomentumEstimator_eq_decomp {Ω 𝒟 : Type*}
    (k : ℝ) (ζ₀ : Ω → 𝒟 → ℝ) (σ F ρ v ε : ℕ → Ω → 𝒟 → ℝ) (θ : ℕ → Ω → 𝒟 → ℝ)
    (γ : 𝒟 → ℝ) (t : ℕ) (d : 𝒟) (ω : Ω)
    (hσ : ∀ s ≤ t, σ s ω d ≠ 0)
    (hupd : ∀ s ≤ t,
      stepDiff θ s d ω = ρ s ω d * v s ω d - γ d * F s ω d + σ s ω d * ε (s + 1) ω d) :
    nlarMomentumEstimator k ζ₀ σ F θ t d ω =
      (k * ζ₀ ω d + γ d * ∑ s ∈ Finset.range (t + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2 -
        (∑ s ∈ Finset.range (t + 1), (σ s ω d)⁻¹ * F s ω d * ε (s + 1) ω d) -
        (∑ s ∈ Finset.range (t + 1), (σ s ω d)⁻¹ ^ 2 * ρ s ω d * v s ω d * F s ω d)) /
      (k + ∑ s ∈ Finset.range (t + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2) :=
  nlarBasicEstimator_eq_decomp (fun _ ω' d' ↦ k * ζ₀ ω' d') (fun _ _ _ ↦ k) σ F ρ v ε θ γ t d ω
    hσ hupd

/-- Algebraic rearrangement of `nlarSimpleMomentumEstimator` under a momentum step increment. -/
theorem nlarSimpleMomentumEstimator_eq_decomp {Ω 𝒟 : Type*}
    (k : ℝ) (ζ₀ : Ω → 𝒟 → ℝ) (F ρ v σ' ε : ℕ → Ω → 𝒟 → ℝ) (θ : ℕ → Ω → 𝒟 → ℝ)
    (γ : 𝒟 → ℝ) (t : ℕ) (d : 𝒟) (ω : Ω)
    (hupd : ∀ s ≤ t,
      stepDiff θ s d ω = ρ s ω d * v s ω d - γ d * F s ω d + σ' s ω d * ε (s + 1) ω d) :
    nlarSimpleMomentumEstimator k ζ₀ F θ t d ω =
      (k * ζ₀ ω d + γ d * ∑ s ∈ Finset.range (t + 1), (F s ω d) ^ 2 -
        (∑ s ∈ Finset.range (t + 1), σ' s ω d * F s ω d * ε (s + 1) ω d) -
        (∑ s ∈ Finset.range (t + 1), ρ s ω d * v s ω d * F s ω d)) /
      (k + ∑ s ∈ Finset.range (t + 1), (F s ω d) ^ 2) := by
  rw [nlarSimpleMomentumEstimator_def]
  have hsum : ∑ s ∈ Finset.range (t + 1), F s ω d * stepDiff θ s d ω =
      - (γ d * ∑ s ∈ Finset.range (t + 1), (F s ω d) ^ 2) +
      (∑ s ∈ Finset.range (t + 1), σ' s ω d * F s ω d * ε (s + 1) ω d) +
      (∑ s ∈ Finset.range (t + 1), ρ s ω d * v s ω d * F s ω d) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [hupd s hst]
    ring
  rw [hsum]
  ring_nf

end Estimators

/-! ### Dynamic Momentum Schedules -/

section MomentumSchedules

/-- Auxiliary momentum scale `c⁻¹ ^ 2 * σ ^ 2 / (t + 1)`. -/
noncomputable def nlarMomentumAux (c σ : ℝ) (t : ℕ) : ℝ :=
  c⁻¹ ^ 2 * σ ^ 2 / ((t : ℝ) + 1)

theorem nlarMomentumAux_def (c σ : ℝ) (t : ℕ) :
    nlarMomentumAux c σ t = c⁻¹ ^ 2 * σ ^ 2 / ((t : ℝ) + 1) := by rfl

/-- `nlarMomentumAux c σ t` is nonnegative for all `c, σ : ℝ` and `t : ℕ`. -/
theorem nlarMomentumAux_nonneg (c σ : ℝ) (t : ℕ) : 0 ≤ nlarMomentumAux c σ t := by
  rw [nlarMomentumAux_def]
  positivity

/-- Simplified auxiliary momentum scale `1 / (t + 1)`. -/
noncomputable def nlarSimpleMomentumAux (t : ℕ) : ℝ :=
  1 / ((t : ℝ) + 1)

theorem nlarSimpleMomentumAux_def (t : ℕ) :
    nlarSimpleMomentumAux t = 1 / ((t : ℝ) + 1) := by rfl

/-- `nlarSimpleMomentumAux t` is strictly positive for every `t : ℕ`. -/
theorem nlarSimpleMomentumAux_pos (t : ℕ) : 0 < nlarSimpleMomentumAux t := by
  rw [nlarSimpleMomentumAux_def]
  positivity

/-- Dynamic momentum weight `(ρ / (1 + |ζ|)) * (m / (m + |v|))`. -/
noncomputable def nlarMomentumWeight (ρ ζ m v : ℝ) : ℝ :=
  (ρ / (1 + |ζ|)) * (m / (m + |v|))

theorem nlarMomentumWeight_def (ρ ζ m v : ℝ) :
    nlarMomentumWeight ρ ζ m v = (ρ / (1 + |ζ|)) * (m / (m + |v|)) := by rfl

/-- `nlarMomentumWeight ρ ζ m v` is nonnegative whenever `0 ≤ ρ` and `0 ≤ m`. -/
theorem nlarMomentumWeight_nonneg {ρ ζ m v : ℝ} (hρ : 0 ≤ ρ) (hm : 0 ≤ m) :
    0 ≤ nlarMomentumWeight ρ ζ m v := by
  rw [nlarMomentumWeight_def]
  positivity

/-- `nlarMomentumWeight ρ ζ m v ≤ ρ` whenever `0 ≤ ρ` and `0 ≤ m`. -/
theorem nlarMomentumWeight_le {ρ ζ m v : ℝ} (hρ : 0 ≤ ρ) (hm : 0 ≤ m) :
    nlarMomentumWeight ρ ζ m v ≤ ρ := by
  rw [nlarMomentumWeight_def]
  have h1 : ρ / (1 + |ζ|) ≤ ρ := div_le_self hρ (by linarith [abs_nonneg ζ])
  have h2 : m / (m + |v|) ≤ 1 := by
    rcases eq_or_lt_of_le hm with rfl | hm_pos
    · simp
    · exact (div_le_one (by linarith [abs_nonneg v])).mpr (by linarith [abs_nonneg v])
  have h2_nn : 0 ≤ m / (m + |v|) := div_nonneg hm (by linarith [abs_nonneg v])
  exact (mul_le_mul h1 h2 h2_nn hρ).trans_eq (mul_one ρ)

/-- When `0 ≤ ρ ≤ 1` and `0 ≤ m`, `|nlarMomentumWeight ρ ζ m v| * |v| ≤ m`. -/
theorem abs_nlarMomentumWeight_mul_le {ρ ζ m v : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m) :
    |nlarMomentumWeight ρ ζ m v| * |v| ≤ m := by
  have hw_nn : 0 ≤ nlarMomentumWeight ρ ζ m v := nlarMomentumWeight_nonneg hρ0 hm
  rw [abs_of_nonneg hw_nn, nlarMomentumWeight_def]
  have h1 : ρ / (1 + |ζ|) ≤ 1 :=
    (div_le_one (by linarith [abs_nonneg ζ])).mpr (by linarith [abs_nonneg ζ])
  have hmv : (m / (m + |v|)) * |v| ≤ m := by
    rw [div_mul_eq_mul_div]
    rcases eq_or_lt_of_le (add_nonneg hm (abs_nonneg v)) with h0 | hpos
    · have hm0 : m = 0 := by linarith [abs_nonneg v]
      simp [hm0]
    · exact (div_le_iff₀ hpos).mpr (by nlinarith [hm, abs_nonneg v])
  have hmv_nn : 0 ≤ (m / (m + |v|)) * |v| :=
    mul_nonneg (div_nonneg hm (add_nonneg hm (abs_nonneg v))) (abs_nonneg v)
  calc (ρ / (1 + |ζ|)) * (m / (m + |v|)) * |v|
      = (ρ / (1 + |ζ|)) * ((m / (m + |v|)) * |v|) := by ring
    _ ≤ 1 * m := mul_le_mul h1 hmv hmv_nn zero_le_one
    _ = m := one_mul m

end MomentumSchedules

/-! ### Assumptions and Update Laws -/

section Assumptions

/-- Along coordinate `d`, the injected noises `ε (t + 1) · d` are ambient-measurable,
square-integrable with `t`-independent second moment `e`, centered, and independent of `ℱ t`. -/
def IsNlarNoise {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (ε : ℕ → Ω → 𝒟 → ℝ) (d : 𝒟) : Prop :=
  (∀ t, Measurable (fun ω ↦ ε (t + 1) ω d)) ∧
    (∀ t, MemLp (fun ω ↦ ε (t + 1) ω d) 2 μ) ∧
    (∀ t, ∫ ω, ε (t + 1) ω d ∂μ = 0) ∧
    (∃ e : ℝ, ∀ t, ∫ ω, (ε (t + 1) ω d) ^ 2 ∂μ = e) ∧
    (∀ t, Indep (MeasurableSpace.comap (fun ω ↦ ε (t + 1) ω d) inferInstance) (ℱ t) μ)

@[simp, grind =] theorem isNlarNoise_iff {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (ε : ℕ → Ω → 𝒟 → ℝ) (d : 𝒟) :
    IsNlarNoise μ ℱ ε d ↔
      (∀ t, Measurable (fun ω ↦ ε (t + 1) ω d)) ∧
        (∀ t, MemLp (fun ω ↦ ε (t + 1) ω d) 2 μ) ∧
        (∀ t, ∫ ω, ε (t + 1) ω d ∂μ = 0) ∧
        (∃ e : ℝ, ∀ t, ∫ ω, (ε (t + 1) ω d) ^ 2 ∂μ = e) ∧
        (∀ t, Indep (MeasurableSpace.comap (fun ω ↦ ε (t + 1) ω d) inferInstance) (ℱ t) μ) :=
  Iff.rfl

/-- Almost surely, the partial derivative of `L` along coordinate `d` vanishes at most finitely
many times along the trajectory `θ`. -/
def IsEventuallyNonzeroGrad {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (L : (𝒟 → ℝ) → ℝ) (θ : ℕ → Ω → 𝒟 → ℝ) (d : 𝒟) : Prop :=
  ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, partialDeriv L d (θ t ω) ≠ 0

@[simp, grind =] theorem isEventuallyNonzeroGrad_iff {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (L : (𝒟 → ℝ) → ℝ) (θ : ℕ → Ω → 𝒟 → ℝ) (d : 𝒟) :
    IsEventuallyNonzeroGrad μ L θ d ↔
      ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, partialDeriv L d (θ t ω) ≠ 0 := Iff.rfl

/-- Momentum-free stochastic gradient recursion along coordinate `d`:
`stepDiff θ t d ω = -γ d * F t ω d + σ t ω d * ε (t + 1) ω d` almost surely. -/
def HasNlarBasicUpdate {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (θ : ℕ → Ω → 𝒟 → ℝ) (F σ ε : ℕ → Ω → 𝒟 → ℝ) (γ : 𝒟 → ℝ) (d : 𝒟) : Prop :=
  ∀ t, ∀ᵐ ω ∂μ, stepDiff θ t d ω = -γ d * F t ω d + σ t ω d * ε (t + 1) ω d

@[simp, grind =] theorem hasNlarBasicUpdate_iff {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (θ : ℕ → Ω → 𝒟 → ℝ) (F σ ε : ℕ → Ω → 𝒟 → ℝ) (γ : 𝒟 → ℝ) (d : 𝒟) :
    HasNlarBasicUpdate μ θ F σ ε γ d ↔
      ∀ t, ∀ᵐ ω ∂μ, stepDiff θ t d ω = -γ d * F t ω d + σ t ω d * ε (t + 1) ω d := Iff.rfl

/-- Dynamic momentum parameter update rule along coordinate `d`:
`stepDiff θ t d ω = ρ t ω d * v t ω d - γ d * F t ω d + σ t ω d * ε (t + 1) ω d` almost surely. -/
def HasNlarMomentumUpdate {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (θ : ℕ → Ω → 𝒟 → ℝ) (ρ v F σ ε : ℕ → Ω → 𝒟 → ℝ)
    (γ : 𝒟 → ℝ) (d : 𝒟) : Prop :=
  ∀ t, ∀ᵐ ω ∂μ,
    stepDiff θ t d ω = ρ t ω d * v t ω d - γ d * F t ω d + σ t ω d * ε (t + 1) ω d

@[simp, grind =] theorem hasNlarMomentumUpdate_iff {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (θ : ℕ → Ω → 𝒟 → ℝ) (ρ v F σ ε : ℕ → Ω → 𝒟 → ℝ)
    (γ : 𝒟 → ℝ) (d : 𝒟) :
    HasNlarMomentumUpdate μ θ ρ v F σ ε γ d ↔
      ∀ t, ∀ᵐ ω ∂μ,
        stepDiff θ t d ω = ρ t ω d * v t ω d - γ d * F t ω d + σ t ω d * ε (t + 1) ω d :=
  Iff.rfl

/-- Simplified momentum parameter update rule along coordinate `d` with noise scale `σ'`. -/
def HasNlarSimpleMomentumUpdate {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (θ : ℕ → Ω → 𝒟 → ℝ) (ρ v F σ' ε : ℕ → Ω → 𝒟 → ℝ)
    (γ : 𝒟 → ℝ) (d : 𝒟) : Prop :=
  ∀ t, ∀ᵐ ω ∂μ,
    stepDiff θ t d ω = ρ t ω d * v t ω d - γ d * F t ω d + σ' t ω d * ε (t + 1) ω d

@[simp, grind =] theorem hasNlarSimpleMomentumUpdate_iff {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (θ : ℕ → Ω → 𝒟 → ℝ) (ρ v F σ' ε : ℕ → Ω → 𝒟 → ℝ)
    (γ : 𝒟 → ℝ) (d : 𝒟) :
    HasNlarSimpleMomentumUpdate μ θ ρ v F σ' ε γ d ↔
      ∀ t, ∀ᵐ ω ∂μ,
        stepDiff θ t d ω = ρ t ω d * v t ω d - γ d * F t ω d + σ' t ω d * ε (t + 1) ω d :=
  Iff.rfl

/-- Velocity evolution recurrence `v (t + 1) ω d = ρ t ω d * v t ω d - γ d * F t ω d` almost
surely along coordinate `d`. -/
def HasNlarVelocityRecurrence {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (v ρ F : ℕ → Ω → 𝒟 → ℝ) (γ : 𝒟 → ℝ) (d : 𝒟) : Prop :=
  ∀ t, ∀ᵐ ω ∂μ, v (t + 1) ω d = ρ t ω d * v t ω d - γ d * F t ω d

@[simp, grind =] theorem hasNlarVelocityRecurrence_iff {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (v ρ F : ℕ → Ω → 𝒟 → ℝ) (γ : 𝒟 → ℝ) (d : 𝒟) :
    HasNlarVelocityRecurrence μ v ρ F γ d ↔
      ∀ t, ∀ᵐ ω ∂μ, v (t + 1) ω d = ρ t ω d * v t ω d - γ d * F t ω d := Iff.rfl

/-- Noise-scale summability condition along coordinate `d`: `c` and `b` are `ℱ`-strongly adapted,
`0 < c t ω d` and `|F t ω d| ≤ |b t ω d|` hold almost surely, and
`∑ s, ((c (s + 1) ω d)⁻¹ * b (s + 1) ω d / (s + 1))^2 < ∞` almost surely. -/
def HasNoiseScaleSummable {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (c b F : ℕ → Ω → 𝒟 → ℝ) (d : 𝒟) : Prop :=
  StronglyAdapted ℱ (fun t ω ↦ c t ω d) ∧
    StronglyAdapted ℱ (fun t ω ↦ b t ω d) ∧
    (∀ t, ∀ᵐ ω ∂μ, 0 < c t ω d) ∧
    (∀ t, ∀ᵐ ω ∂μ, |F t ω d| ≤ |b t ω d|) ∧
    (∀ᵐ ω ∂μ, Summable (fun s : ℕ ↦ ((c (s + 1) ω d)⁻¹ * b (s + 1) ω d / ((s : ℝ) + 1)) ^ 2))

@[simp, grind =] theorem hasNoiseScaleSummable_iff {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (c b F : ℕ → Ω → 𝒟 → ℝ) (d : 𝒟) :
    HasNoiseScaleSummable μ ℱ c b F d ↔
      StronglyAdapted ℱ (fun t ω ↦ c t ω d) ∧
        StronglyAdapted ℱ (fun t ω ↦ b t ω d) ∧
        (∀ t, ∀ᵐ ω ∂μ, 0 < c t ω d) ∧
        (∀ t, ∀ᵐ ω ∂μ, |F t ω d| ≤ |b t ω d|) ∧
        (∀ᵐ ω ∂μ, Summable (fun s : ℕ ↦
          ((c (s + 1) ω d)⁻¹ * b (s + 1) ω d / ((s : ℝ) + 1)) ^ 2)) := Iff.rfl

/-- Regularity condition on the estimator control processes `k'` and `k`: both are `ℱ`-strongly
adapted, the denominator of `nlarBasicEstimator` is almost surely nonzero at every step, and
`k' t ω d / t → 0` and `k t ω d / t → 0` almost surely. -/
def HasEstimatorRegularity {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (k' k σ F : ℕ → Ω → 𝒟 → ℝ) (d : 𝒟) : Prop :=
  StronglyAdapted ℱ (fun t ω ↦ k' t ω d) ∧
    StronglyAdapted ℱ (fun t ω ↦ k t ω d) ∧
    (∀ t, ∀ᵐ ω ∂μ, k t ω d + ∑ s ∈ Finset.range (t + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2 ≠ 0) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ k' t ω d / (t : ℝ)) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ k t ω d / (t : ℝ)) atTop (𝓝 0))

@[simp, grind =] theorem hasEstimatorRegularity_iff {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (k' k σ F : ℕ → Ω → 𝒟 → ℝ) (d : 𝒟) :
    HasEstimatorRegularity μ ℱ k' k σ F d ↔
      StronglyAdapted ℱ (fun t ω ↦ k' t ω d) ∧
        StronglyAdapted ℱ (fun t ω ↦ k t ω d) ∧
        (∀ t, ∀ᵐ ω ∂μ, k t ω d +
          ∑ s ∈ Finset.range (t + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2 ≠ 0) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ k' t ω d / (t : ℝ)) atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ k t ω d / (t : ℝ)) atTop (𝓝 0)) := Iff.rfl

/-- Constant regularization `k_t(d) = k > 0` and `k'_t(d) = k * ζ₀(d)` (with `ζ₀(d)` strongly
`ℱ 0`-measurable) satisfies `HasEstimatorRegularity`. -/
theorem hasEstimatorRegularity_of_const {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) {k : ℝ} (hk : 0 < k)
    {ζ₀ : Ω → 𝒟 → ℝ} (σ F : ℕ → Ω → 𝒟 → ℝ) {d : 𝒟}
    (hζ₀ : StronglyMeasurable[ℱ 0] (fun ω ↦ ζ₀ ω d)) :
    HasEstimatorRegularity μ ℱ (fun _ ω d' ↦ k * ζ₀ ω d') (fun _ _ _ ↦ k) σ F d := by
  rw [hasEstimatorRegularity_iff]
  refine ⟨fun t ↦ (hζ₀.mono (ℱ.mono (Nat.zero_le t))).const_mul k,
    fun _ ↦ stronglyMeasurable_const,
    fun t ↦ Eventually.of_forall fun ω ↦
      (add_pos_of_pos_of_nonneg hk (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).ne',
    Eventually.of_forall fun ω ↦
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)),
    Eventually.of_forall fun _ ↦
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))⟩

/-- Almost-sure momentum decay condition
`∑ s, (σ (s + 1) ω d)⁻¹ ^ 2 * |ρ (s + 1) ω d| * |v (s + 1) ω d| * |b (s + 1) ω d| / (s + 1) < ∞`.
-/
def HasMomentumDecay {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (σ ρ v b : ℕ → Ω → 𝒟 → ℝ) (d : 𝒟) : Prop :=
  ∀ᵐ ω ∂μ, Summable (fun s : ℕ ↦
    (σ (s + 1) ω d)⁻¹ ^ 2 * |ρ (s + 1) ω d| * |v (s + 1) ω d| * |b (s + 1) ω d| /
      ((s : ℝ) + 1))

@[simp, grind =] theorem hasMomentumDecay_iff {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (σ ρ v b : ℕ → Ω → 𝒟 → ℝ) (d : 𝒟) :
    HasMomentumDecay μ σ ρ v b d ↔
      ∀ᵐ ω ∂μ, Summable (fun s : ℕ ↦
        (σ (s + 1) ω d)⁻¹ ^ 2 * |ρ (s + 1) ω d| * |v (s + 1) ω d| * |b (s + 1) ω d| /
          ((s : ℝ) + 1)) := Iff.rfl

/-- Simplified noise and momentum decay condition along coordinate `d`: each `σ' (s + 1) · d` is
square-integrable with `∑ s, 𝔼[(σ' (s + 1) · d)^2] / (s + 1)^2 < ∞`, and
`∑ s, |ρ (s + 1) ω d * v (s + 1) ω d| / (s + 1) < ∞` almost surely. -/
def HasSimpleMomentumDecay {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (σ' ρ v : ℕ → Ω → 𝒟 → ℝ) (d : 𝒟) : Prop :=
  (∀ s, MemLp (fun ω ↦ σ' (s + 1) ω d) 2 μ) ∧
    Summable (fun s : ℕ ↦ (∫ ω, (σ' (s + 1) ω d) ^ 2 ∂μ) / ((s : ℝ) + 1) ^ 2) ∧
    (∀ᵐ ω ∂μ, Summable (fun s : ℕ ↦ |ρ (s + 1) ω d * v (s + 1) ω d| / ((s : ℝ) + 1)))

@[simp, grind =] theorem hasSimpleMomentumDecay_iff {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (σ' ρ v : ℕ → Ω → 𝒟 → ℝ) (d : 𝒟) :
    HasSimpleMomentumDecay μ σ' ρ v d ↔
      (∀ s, MemLp (fun ω ↦ σ' (s + 1) ω d) 2 μ) ∧
        Summable (fun s : ℕ ↦ (∫ ω, (σ' (s + 1) ω d) ^ 2 ∂μ) / ((s : ℝ) + 1) ^ 2) ∧
        (∀ᵐ ω ∂μ, Summable (fun s : ℕ ↦
          |ρ (s + 1) ω d * v (s + 1) ω d| / ((s : ℝ) + 1))) :=
  Iff.rfl

end Assumptions

end Papers.arxiv_2410_09943
