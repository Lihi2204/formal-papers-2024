module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "Spectral
   Representation and Simulation of Fractional Brownian Motion", arXiv:2412.12207 (v1),
   https://arxiv.org/abs/2412.12207, DOI: https://doi.org/10.3390/computation13010019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for the Spectral Representation of Fractional Brownian Motion

Defines the core mathematical objects of Rybakov's spectral representation of fractional Brownian
motion on a finite horizon $\mathbb{T} = [0, T]$ ($T > 0$) on top of canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`ProbabilityTheory.IsFractionalBrownianMotion`,
`ProbabilityTheory.fbmCov`, `ProbabilityTheory.IsPreBrownianReal.wienerIntegralL2`,
`TauCeti.Probability.timeMeasure`, `MeasureTheory.riemannLiouvilleIntegral`,
`Polynomial.legendre`, `HilbertBasis`).

## Main declarations

* Time-measure bridges: `map_coe_timeMeasure`, `integral_timeMeasure_eq_setIntegral`,
  `integral_timeMeasure_eq_intervalIntegral`, `integral_timeMeasure_eq_Ioo`,
  `inner_toLp_timeMeasure`.
* Fractional Brownian motion kernel & constants: `fbmConstA`, `fbmConstB`, `fbmConstC`,
  `fbmKernel`, `fbmKernelOp`, `liouvilleKernel`.
* Operators & general-basis spectral characteristics: `powerFun`, `mulPowerOp`,
  `timeInversionOp`, `riemannLiouvilleRightIntegral`, `spectralChar`, `spectralChar2D`,
  `operSpectralChar`, `clmSpectralChar`, `basisPowerChar`, `basisFracIntLeftChar`,
  `basisFracIntRightChar`, `fbmCovSpectralChar`, `fbmKernelSpectralChar`,
  `liouvilleKernelSpectralChar`, `whiteNoiseSpectralChar`, `processSpectralChar`.
* Legendre basis on $[0, T]$ and Legendre-basis spectral characteristics: `legendreCoeffL`,
  `scaledLegendre`, `powerSpectralChar`, `mulPowerSpectralChar`, `inversionSpectralChar`,
  `fracIntLeftSpectralChar`, `fracIntRightSpectralChar`, `fracIntSymmSpectralChar`,
  `fracIntSkewSpectralChar`.
* Truncation & Euclidean (Frobenius) matrix norm: `truncMatrix`, `frobeniusNormSq`,
  `frobeniusNorm`.

## Source correspondence

`Rybakov_arXiv_v2.tex` (`arXiv:2412.12207v1`, published in
*Computation* 2025, 13(1), 19):
* Section 2 (`\label{secFBM}`): constants $a_H, b_H, c_H$, kernel $k_H$, operator $\mathcal{K}_H$
  (`\label{eqLinearIO}`, `\label{eqDefFBMFiniteOper}`).
* Section 3 (`\label{secSpBasic}`): Definitions `\label{defSpFuncT}`, `\label{defSpFuncTT}`,
  `\label{defSpOperT}`, `\label{defSpGWN}`, operators
  `\label{eqDefOperA}`–`\label{eqDefOperIFracR}`, and Liouville kernel `\label{eqDefLFBMFinite}`.
* Section 4 (`\label{secLegPoly}`): shifted/scaled Legendre polynomials `\label{eqDefLeg}` and
  coefficients `\label{eqDefLegCoef}`.
* Sections 5–8 (`\label{secSpFunc}`, `\label{secSpOper}`, `\label{secSpComp}`, `\label{secSpFBM}`):
  spectral characteristics $F^\alpha, A^\alpha, M, P^{-\beta}, D^{-\beta}, P_s^{-\beta},
  P_a^{-\beta}, S^H, K^H$ and matrix truncations.

## Formalization notes

No discrepancies in definitions; statement discrepancies in formulas of Sections 2, 4, 5, 6, and
7 are proved
with counterexamples in the corresponding theorem modules and documented in
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2412_12207

/-! ### Bridges between `timeMeasure T` on `ℝ≥0` and Lebesgue measure on `ℝ` -/

section TimeMeasureBridge

/-- The pushforward of `timeMeasure T` under coercion `ℝ≥0 → ℝ` is Lebesgue measure restricted
to `(0, T]`. -/
theorem map_coe_timeMeasure (T : ℝ≥0) :
    Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T) = volume.restrict (Ioc (0 : ℝ) (T : ℝ)) := by
  ext s hs
  have hme : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [Measure.map_apply hme.measurable hs, timeMeasure_apply T (hme.measurable hs),
    Measure.restrict_apply hs]
  congr 1
  ext x
  simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioc]
  constructor
  · rintro ⟨t, ⟨ht_s, ht0, htT⟩, rfl⟩
    exact ⟨ht_s, NNReal.coe_pos.mpr ht0, NNReal.coe_le_coe.mpr htT⟩
  · rintro ⟨hx_s, hx0, hxT⟩
    refine ⟨⟨x, hx0.le⟩, ⟨?_, ?_, ?_⟩, rfl⟩
    · exact hx_s
    · exact NNReal.coe_pos.mp hx0
    · exact NNReal.coe_le_coe.mp hxT

/-- Integration against `timeMeasure T` equals set integration over `Ioc 0 T` in `ℝ`. -/
theorem integral_timeMeasure_eq_setIntegral (T : ℝ≥0) (f : ℝ → ℝ) :
    ∫ t, f (t : ℝ) ∂(timeMeasure T) = ∫ t in Ioc (0 : ℝ) (T : ℝ), f t := by
  have hme : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [← map_coe_timeMeasure T, hme.integral_map]

/-- Integration against `timeMeasure T` equals the interval integral `∫ t in 0..T, f t`. -/
theorem integral_timeMeasure_eq_intervalIntegral (T : ℝ≥0) (f : ℝ → ℝ) :
    ∫ t, f (t : ℝ) ∂(timeMeasure T) = ∫ t in (0 : ℝ)..(T : ℝ), f t := by
  rw [integral_timeMeasure_eq_setIntegral,
    intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]

/-- Integration against `timeMeasure T` equals set integration over `Ioo 0 T` in `ℝ`. -/
theorem integral_timeMeasure_eq_Ioo (T : ℝ≥0) (f : ℝ → ℝ) :
    ∫ t, f (t : ℝ) ∂(timeMeasure T) = ∫ t in Ioo (0 : ℝ) (T : ℝ), f t := by
  rw [integral_timeMeasure_eq_setIntegral, integral_Ioc_eq_integral_Ioo]

/-- Lifting `f : ℝ → ℝ` to `ℝ≥0 → ℝ` preserves `MemLp` between `timeMeasure T` and
`volume.restrict (Ioc 0 T)`. -/
theorem memLp_comp_coe_timeMeasure_iff (T : ℝ≥0) {p : ℝ≥0∞} {f : ℝ → ℝ} :
    MemLp (fun t : ℝ≥0 ↦ f (t : ℝ)) p (timeMeasure T) ↔
      MemLp f p (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := by
  have hme : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [← map_coe_timeMeasure T]
  exact hme.memLp_map_measure_iff.symm

/-- `MemLp` of `f ∘ (↑)` with respect to `timeMeasure T` from `MemLp` on `Ioo 0 T`. -/
theorem memLp_comp_coe_timeMeasure_of_Ioo (T : ℝ≥0) {p : ℝ≥0∞} {f : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Ioo (0 : ℝ) (T : ℝ)))) :
    MemLp (fun t : ℝ≥0 ↦ f (t : ℝ)) p (timeMeasure T) := by
  have hrest : volume.restrict (Ioo (0 : ℝ) (T : ℝ)) = volume.restrict (Ioc (0 : ℝ) (T : ℝ)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [hrest] at hf
  exact (memLp_comp_coe_timeMeasure_iff T).mpr hf

/-- Inner product in `Lp ℝ 2 (timeMeasure T)` of two `MemLp.toLp` functions written as an
integral over `Ioo 0 T`. -/
theorem inner_toLp_timeMeasure (T : ℝ≥0) {f g : ℝ → ℝ}
    (hf : MemLp (fun t : ℝ≥0 ↦ f (t : ℝ)) 2 (timeMeasure T))
    (hg : MemLp (fun t : ℝ≥0 ↦ g (t : ℝ)) 2 (timeMeasure T)) :
    ⟪hf.toLp (fun t : ℝ≥0 ↦ f (t : ℝ)), hg.toLp (fun t : ℝ≥0 ↦ g (t : ℝ))⟫_ℝ =
      ∫ t in Ioo (0 : ℝ) (T : ℝ), f t * g t := by
  rw [L2.inner_def, ← integral_timeMeasure_eq_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t hft hgt
  rw [hft, hgt, RCLike.inner_apply, conj_trivial, mul_comm]

/-- A measurable `f : ℝ≥0 → ℝ` agrees `timeMeasure T`-a.e. with `(fun x ↦ f x.toNNReal) ∘ (↑)`. -/
theorem integral_timeMeasure_toNNReal (T : ℝ≥0) (f : ℝ≥0 → ℝ) :
    ∫ t, f t ∂(timeMeasure T) = ∫ t in Ioo (0 : ℝ) (T : ℝ), f t.toNNReal := by
  rw [← integral_timeMeasure_eq_Ioo]
  congr 1
  ext t
  simp

end TimeMeasureBridge

/-! ### Section 2: Fractional Brownian motion constants, Volterra kernel, and operators -/

section FbmKernelDefs

/-- Normalization constant
$a_H = \sqrt{\frac{2H\,\Gamma(H + 1/2)\,\Gamma(3/2 - H)}{\Gamma(2 - 2H)}}$ for the finite-horizon
Volterra operator $\mathcal{K}_H$ of fractional Brownian motion. -/
def fbmConstA (H : ℝ) : ℝ :=
  Real.sqrt
    (2 * H * Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H) / Real.Gamma (2 - 2 * H))

/-- Definitional unfolding of `fbmConstA`. -/
lemma fbmConstA_def (H : ℝ) :
    fbmConstA H =
      Real.sqrt
        (2 * H * Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H) / Real.Gamma (2 - 2 * H)) := by
  rfl

/-- Constant $b_H = \sqrt{\frac{2H}{(1 - 2H)\,\beta(1 - 2H, H + 1/2)}}$ appearing in the
Biagini–Hu–Øksendal–Zhang form of the Volterra kernel constant. -/
def fbmConstB (H : ℝ) : ℝ :=
  Real.sqrt (2 * H / ((1 - 2 * H) * beta (1 - 2 * H) (H + 1 / 2)))

/-- Definitional unfolding of `fbmConstB`. -/
lemma fbmConstB_def (H : ℝ) :
    fbmConstB H = Real.sqrt (2 * H / ((1 - 2 * H) * beta (1 - 2 * H) (H + 1 / 2))) := by
  rfl

/-- Constant $c_H = \sqrt{\frac{H(2H - 1)}{\beta(2 - 2H, H - 1/2)}}$ appearing in the
$H > 1/2$ integral representation of the Volterra kernel. -/
def fbmConstC (H : ℝ) : ℝ :=
  Real.sqrt (H * (2 * H - 1) / beta (2 - 2 * H) (H - 1 / 2))

/-- Definitional unfolding of `fbmConstC`. -/
lemma fbmConstC_def (H : ℝ) :
    fbmConstC H = Real.sqrt (H * (2 * H - 1) / beta (2 - 2 * H) (H - 1 / 2)) := by
  rfl

/-- The finite-horizon Decreusefond–Üstünel Volterra kernel $k_H(t, \tau)$ of fractional Brownian
motion with Hurst index $H \in (0, 1)$, supported on $0 < \tau < t$.
For $H < 1/2$, $k_H(t, \tau)$ is the kernel of
$a_H \mathcal{J}_{0+}^{2H} \circ \mathcal{A}_{f_{1/2 - H}} \circ \mathcal{J}_{0+}^{1/2 - H}
\circ \mathcal{A}_{f_{H - 1/2}}$; for $H = 1/2$, $k_{1/2}(t, \tau) = \mathbf{1}_{(0, t)}(\tau)$;
for $H > 1/2$, $k_H(t, \tau)$ is the kernel of
$a_H \mathcal{J}_{0+}^1 \circ \mathcal{A}_{f_{H - 1/2}} \circ \mathcal{J}_{0+}^{H - 1/2}
\circ \mathcal{A}_{f_{1/2 - H}}$. -/
def fbmKernel (H t τ : ℝ) : ℝ :=
  if 0 < τ ∧ τ < t then
    if H < 1 / 2 then
      fbmConstA H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H)) * τ ^ (H - 1 / 2) *
        ∫ u in Ioo τ t,
          (t - u) ^ (2 * H - 1) * u ^ (1 / 2 - H) * (u - τ) ^ (-1 / 2 - H)
    else if H = 1 / 2 then
      1
    else
      fbmConstA H / Real.Gamma (H - 1 / 2) * τ ^ (1 / 2 - H) *
        ∫ u in Ioo τ t, u ^ (H - 1 / 2) * (u - τ) ^ (H - 3 / 2)
  else
    0

/-- Definitional unfolding of `fbmKernel`. -/
lemma fbmKernel_def (H t τ : ℝ) :
    fbmKernel H t τ =
      if 0 < τ ∧ τ < t then
        if H < 1 / 2 then
          fbmConstA H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H)) * τ ^ (H - 1 / 2) *
            ∫ u in Ioo τ t,
              (t - u) ^ (2 * H - 1) * u ^ (1 / 2 - H) * (u - τ) ^ (-1 / 2 - H)
        else if H = 1 / 2 then
          1
        else
          fbmConstA H / Real.Gamma (H - 1 / 2) * τ ^ (1 / 2 - H) *
            ∫ u in Ioo τ t, u ^ (H - 1 / 2) * (u - τ) ^ (H - 3 / 2)
      else
        0 := by
  rfl

/-- `fbmKernel H t τ` vanishes whenever `¬ (0 < τ ∧ τ < t)`. -/
@[simp]
theorem fbmKernel_of_not_mem {H t τ : ℝ} (h : ¬ (0 < τ ∧ τ < t)) : fbmKernel H t τ = 0 := by
  rw [fbmKernel_def]
  simp only [h, ↓reduceIte]

/-- `fbmKernel H t τ` vanishes for `t ≤ τ`. -/
theorem fbmKernel_of_le {H t τ : ℝ} (h : t ≤ τ) : fbmKernel H t τ = 0 :=
  fbmKernel_of_not_mem (fun h' ↦ not_lt_of_ge h h'.2)

/-- `fbmKernel H t τ` vanishes for `τ ≤ 0`. -/
theorem fbmKernel_of_nonpos {H t τ : ℝ} (h : τ ≤ 0) : fbmKernel H t τ = 0 :=
  fbmKernel_of_not_mem (fun h' ↦ not_lt_of_ge h h'.1)

/-- Explicit formula for `fbmKernel` when `H < 1 / 2` and `0 < τ < t`. -/
theorem fbmKernel_of_lt_half {H t τ : ℝ} (hH : H < 1 / 2) (hτ : 0 < τ) (hτt : τ < t) :
    fbmKernel H t τ =
      fbmConstA H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H)) * τ ^ (H - 1 / 2) *
        ∫ u in Ioo τ t,
          (t - u) ^ (2 * H - 1) * u ^ (1 / 2 - H) * (u - τ) ^ (-1 / 2 - H) := by
  rw [fbmKernel_def]
  simp only [hτ, hτt, and_self, hH, ↓reduceIte]

/-- Explicit formula for `fbmKernel` when `H = 1 / 2` and `0 < τ < t`. -/
theorem fbmKernel_half {t τ : ℝ} (hτ : 0 < τ) (hτt : τ < t) :
    fbmKernel (1 / 2) t τ = 1 := by
  rw [fbmKernel_def]
  simp only [hτ, hτt, and_self, lt_irrefl, ↓reduceIte]

/-- Explicit formula for `fbmKernel` when `1 / 2 < H` and `0 < τ < t`. -/
theorem fbmKernel_of_gt_half {H t τ : ℝ} (hH : 1 / 2 < H) (hτ : 0 < τ) (hτt : τ < t) :
    fbmKernel H t τ =
      fbmConstA H / Real.Gamma (H - 1 / 2) * τ ^ (1 / 2 - H) *
        ∫ u in Ioo τ t, u ^ (H - 1 / 2) * (u - τ) ^ (H - 3 / 2) := by
  rw [fbmKernel_def]
  simp only [hτ, hτt, and_self, not_lt_of_gt hH, ne_of_gt hH, ↓reduceIte]

/-- The linear integral operator
$(\mathcal{K}_H \varphi)(t) = \int_0^t k_H(t, \tau)\,\varphi(\tau)\,d\tau$ associated with the
fractional Brownian motion Volterra kernel. -/
def fbmKernelOp (H : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioo 0 t, fbmKernel H t τ * φ τ

/-- Definitional unfolding of `fbmKernelOp`. -/
lemma fbmKernelOp_def (H : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    fbmKernelOp H φ t = ∫ τ in Ioo 0 t, fbmKernel H t τ * φ τ := by
  rfl

/-- The kernel
$\check k_H(t, \tau) = \frac{(t - \tau)^{H - 1/2}}{\Gamma(H + 1/2)} \mathbf{1}_{(0, t)}(\tau)$
of the Liouville (Riemann–Liouville) fractional Brownian motion. -/
def liouvilleKernel (H t τ : ℝ) : ℝ :=
  if 0 < τ ∧ τ < t then (t - τ) ^ (H - 1 / 2) / Real.Gamma (H + 1 / 2) else 0

/-- Definitional unfolding of `liouvilleKernel`. -/
lemma liouvilleKernel_def (H t τ : ℝ) :
    liouvilleKernel H t τ =
      if 0 < τ ∧ τ < t then (t - τ) ^ (H - 1 / 2) / Real.Gamma (H + 1 / 2) else 0 := by
  rfl

/-- `liouvilleKernel H t τ` on `0 < τ < t`. -/
@[simp]
theorem liouvilleKernel_of_mem {H t τ : ℝ} (hτ : 0 < τ) (hτt : τ < t) :
    liouvilleKernel H t τ = (t - τ) ^ (H - 1 / 2) / Real.Gamma (H + 1 / 2) := by
  rw [liouvilleKernel_def]
  simp only [hτ, hτt, and_self, ↓reduceIte]

/-- `liouvilleKernel H t τ` vanishes outside `0 < τ < t`. -/
@[simp]
theorem liouvilleKernel_of_not_mem {H t τ : ℝ} (h : ¬ (0 < τ ∧ τ < t)) :
    liouvilleKernel H t τ = 0 := by
  rw [liouvilleKernel_def]
  simp only [h, ↓reduceIte]

end FbmKernelDefs

/-! ### Section 3: Basic operators and general-basis spectral characteristics -/

section SpectralDefs

/-- The power function $f_\alpha(t) = t^\alpha$. -/
def powerFun (α t : ℝ) : ℝ :=
  t ^ α

/-- Definitional unfolding of `powerFun`. -/
lemma powerFun_def (α : ℝ) : powerFun α = fun t ↦ t ^ α := by
  rfl

/-- Evaluation of `powerFun`. -/
@[simp]
lemma powerFun_apply (α t : ℝ) : powerFun α t = t ^ α := by
  rfl

/-- Multiplication operator $(\mathcal{A}_{f_\alpha} \varphi)(t) = t^\alpha \varphi(t)$. -/
def mulPowerOp (α : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ α * φ t

/-- Definitional unfolding of `mulPowerOp`. -/
lemma mulPowerOp_def (α : ℝ) (φ : ℝ → ℝ) : mulPowerOp α φ = fun t ↦ t ^ α * φ t := by
  rfl

/-- Evaluation of `mulPowerOp`. -/
@[simp]
lemma mulPowerOp_apply (α : ℝ) (φ : ℝ → ℝ) (t : ℝ) : mulPowerOp α φ t = t ^ α * φ t := by
  rfl

/-- Time-inversion operator $(\mathcal{M} \varphi)(t) = \varphi(T - t)$ on $[0, T]$. -/
def timeInversionOp (T : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  φ (T - t)

/-- Definitional unfolding of `timeInversionOp`. -/
lemma timeInversionOp_def (T : ℝ) (φ : ℝ → ℝ) : timeInversionOp T φ = fun t ↦ φ (T - t) := by
  rfl

/-- Evaluation of `timeInversionOp`. -/
@[simp]
lemma timeInversionOp_apply (T : ℝ) (φ : ℝ → ℝ) (t : ℝ) : timeInversionOp T φ t = φ (T - t) := by
  rfl

/-- The right-sided Riemann–Liouville fractional integration operator of order $\beta > 0$ on
$[0, T]$:
$$(\mathcal{J}_{T-}^\beta \varphi)(t) = \frac{1}{\Gamma(\beta)} \int_t^T
\frac{\varphi(\tau)\,d\tau}{(\tau - t)^{1 - \beta}}.$$ -/
def riemannLiouvilleRightIntegral (β T : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioo t T, ((τ - t) ^ (β - 1) / Real.Gamma β) * φ τ

/-- Definitional unfolding of `riemannLiouvilleRightIntegral`. -/
lemma riemannLiouvilleRightIntegral_def (β T : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    riemannLiouvilleRightIntegral β T φ t =
      ∫ τ in Ioo t T, ((τ - t) ^ (β - 1) / Real.Gamma β) * φ τ := by
  rfl

/-- One-dimensional spectral characteristic $\Phi_i = (q(i, \cdot), \varphi)_{L_2(\mathbb{T})}$
of $\varphi \in L_2(\mathbb{T})$ relative to an orthonormal basis `q` of `Lp ℝ 2 (timeMeasure T)`
(Definition 2). -/
def spectralChar {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (φ : Lp ℝ 2 (timeMeasure T)) (i : ℕ) : ℝ :=
  ⟪q i, φ⟫_ℝ

/-- Definitional unfolding of `spectralChar`. -/
lemma spectralChar_def {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (φ : Lp ℝ 2 (timeMeasure T)) :
    spectralChar q φ = fun i ↦ ⟪q i, φ⟫_ℝ := by
  rfl

/-- Evaluation of `spectralChar`. -/
@[simp]
lemma spectralChar_apply {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (φ : Lp ℝ 2 (timeMeasure T)) (i : ℕ) :
    spectralChar q φ i = ⟪q i, φ⟫_ℝ := by
  rfl

/-- Two-dimensional spectral characteristic
$K_{ij} = (q(i, \cdot) \otimes q(j, \cdot), k)_{L_2(\mathbb{T}^2)}$ of a function
$k : \mathbb{T} \times \mathbb{T} \to \mathbb{R}$ relative to an orthonormal basis `q`
(Definition 3). -/
def spectralChar2D {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (k : ℝ≥0 → ℝ≥0 → ℝ) (i j : ℕ) : ℝ :=
  ∫ p : ℝ≥0 × ℝ≥0, q i p.1 * q j p.2 * k p.1 p.2 ∂((timeMeasure T).prod (timeMeasure T))

/-- Definitional unfolding of `spectralChar2D`. -/
lemma spectralChar2D_def {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (k : ℝ≥0 → ℝ≥0 → ℝ) (i j : ℕ) :
    spectralChar2D q k i j =
      ∫ p : ℝ≥0 × ℝ≥0, q i p.1 * q j p.2 * k p.1 p.2
        ∂((timeMeasure T).prod (timeMeasure T)) := by
  rfl

/-- Spectral characteristic $K_{ij} = (q(i, \cdot), \mathcal{K} q(j, \cdot))_{L_2(\mathbb{T})}$
of a linear operator $\mathcal{K} : D_\mathcal{K} \to L_2(\mathbb{T})$ whose domain contains the
orthonormal basis `q` (Definition 4). -/
def operSpectralChar {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    {D : Submodule ℝ (Lp ℝ 2 (timeMeasure T))} (K : D →ₗ[ℝ] Lp ℝ 2 (timeMeasure T))
    (hq : ∀ j, q j ∈ D) (i j : ℕ) : ℝ :=
  ⟪q i, K ⟨q j, hq j⟩⟫_ℝ

/-- Definitional unfolding of `operSpectralChar`. -/
lemma operSpectralChar_def {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    {D : Submodule ℝ (Lp ℝ 2 (timeMeasure T))} (K : D →ₗ[ℝ] Lp ℝ 2 (timeMeasure T))
    (hq : ∀ j, q j ∈ D) (i j : ℕ) :
    operSpectralChar q K hq i j = ⟪q i, K ⟨q j, hq j⟩⟫_ℝ := by
  rfl

/-- Spectral characteristic $K_{ij} = (q(i, \cdot), \mathcal{K} q(j, \cdot))_{L_2(\mathbb{T})}$
of a bounded linear operator $\mathcal{K} : L_2(\mathbb{T}) \to L_2(\mathbb{T})$. -/
def clmSpectralChar {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (K : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T)) (i j : ℕ) : ℝ :=
  ⟪q i, K (q j)⟫_ℝ

/-- Definitional unfolding of `clmSpectralChar`. -/
lemma clmSpectralChar_def {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (K : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T)) (i j : ℕ) :
    clmSpectralChar q K i j = ⟪q i, K (q j)⟫_ℝ := by
  rfl

/-- Spectral characteristic of the power function $f_\alpha(t) = t^\alpha$ relative to an
arbitrary orthonormal basis `q` of `Lp ℝ 2 (timeMeasure T)`. -/
def basisPowerChar {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (α : ℝ) (i : ℕ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) (T : ℝ), q i t.toNNReal * t ^ α

/-- Definitional unfolding of `basisPowerChar`. -/
lemma basisPowerChar_def {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (α : ℝ) (i : ℕ) :
    basisPowerChar q α i = ∫ t in Ioo (0 : ℝ) (T : ℝ), q i t.toNNReal * t ^ α := by
  rfl

/-- Spectral characteristic $P^{-\beta}$ of the left-sided Riemann–Liouville fractional
integration operator $\mathcal{J}_{0+}^\beta$ relative to an arbitrary orthonormal basis `q`. -/
def basisFracIntLeftChar {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (β : ℝ) (i j : ℕ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) (T : ℝ),
    q i t.toNNReal * riemannLiouvilleIntegral β 0 (fun τ ↦ q j τ.toNNReal) t

/-- Definitional unfolding of `basisFracIntLeftChar`. -/
lemma basisFracIntLeftChar_def {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (β : ℝ) (i j : ℕ) :
    basisFracIntLeftChar q β i j =
      ∫ t in Ioo (0 : ℝ) (T : ℝ),
        q i t.toNNReal * riemannLiouvilleIntegral β 0 (fun τ ↦ q j τ.toNNReal) t := by
  rfl

/-- Spectral characteristic $D^{-\beta}$ of the right-sided Riemann–Liouville fractional
integration operator $\mathcal{J}_{T-}^\beta$ relative to an arbitrary orthonormal basis `q`. -/
def basisFracIntRightChar {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (β : ℝ) (i j : ℕ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) (T : ℝ),
    q i t.toNNReal * riemannLiouvilleRightIntegral β (T : ℝ) (fun τ ↦ q j τ.toNNReal) t

/-- Definitional unfolding of `basisFracIntRightChar`. -/
lemma basisFracIntRightChar_def {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (β : ℝ) (i j : ℕ) :
    basisFracIntRightChar q β i j =
      ∫ t in Ioo (0 : ℝ) (T : ℝ),
        q i t.toNNReal * riemannLiouvilleRightIntegral β (T : ℝ) (fun τ ↦ q j τ.toNNReal) t := by
  rfl

/-- Two-dimensional spectral characteristic $S^H$ of the fractional Brownian motion covariance
function $R_H$ relative to an orthonormal basis `q`. -/
def fbmCovSpectralChar {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (i j : ℕ) : ℝ :=
  spectralChar2D q (fbmCov H) i j

/-- Definitional unfolding of `fbmCovSpectralChar`. -/
lemma fbmCovSpectralChar_def {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (i j : ℕ) :
    fbmCovSpectralChar q H i j = spectralChar2D q (fbmCov H) i j := by
  rfl

/-- Two-dimensional spectral characteristic $K^H$ of the fractional Brownian motion Volterra
kernel $k_H$ relative to an orthonormal basis `q`. -/
def fbmKernelSpectralChar {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (i j : ℕ) : ℝ :=
  spectralChar2D q (fun t τ ↦ fbmKernel H (t : ℝ) (τ : ℝ)) i j

/-- Definitional unfolding of `fbmKernelSpectralChar`. -/
lemma fbmKernelSpectralChar_def {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (i j : ℕ) :
    fbmKernelSpectralChar q H i j =
      spectralChar2D q (fun t τ ↦ fbmKernel H (t : ℝ) (τ : ℝ)) i j := by
  rfl

/-- Two-dimensional spectral characteristic $\check K^H$ of the Liouville fractional Brownian
motion kernel $\check k_H$ relative to an orthonormal basis `q`. -/
def liouvilleKernelSpectralChar {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (i j : ℕ) : ℝ :=
  spectralChar2D q (fun t τ ↦ liouvilleKernel H (t : ℝ) (τ : ℝ)) i j

/-- Definitional unfolding of `liouvilleKernelSpectralChar`. -/
lemma liouvilleKernelSpectralChar_def {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (i j : ℕ) :
    liouvilleKernelSpectralChar q H i j =
      spectralChar2D q (fun t τ ↦ liouvilleKernel H (t : ℝ) (τ : ℝ)) i j := by
  rfl

/-- Spectral characteristic $\mathcal{V}_i = \int_{\mathbb{T}} q(i, t)\,dB(t)$ of the Gaussian
white noise associated with a Brownian motion `B` (Definition 5). -/
def whiteNoiseSpectralChar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) (i : ℕ) : Lp ℝ 2 P :=
  hB.wienerIntegralL2 T (q i)

/-- Definitional unfolding of `whiteNoiseSpectralChar`. -/
lemma whiteNoiseSpectralChar_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) (i : ℕ) :
    whiteNoiseSpectralChar hB T q i = hB.wienerIntegralL2 T (q i) := by
  rfl

/-- Pathwise spectral characteristic
$\mathcal{B}_i(\omega) = \int_{\mathbb{T}} q(i, t)\,X(t, \omega)\,dt$ of a stochastic process
`X : ℝ≥0 → Ω → ℝ` relative to an orthonormal basis `q`. -/
def processSpectralChar {Ω : Type*} (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) (X : ℝ≥0 → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  ∫ t, q i t * X t ω ∂(timeMeasure T)

/-- Definitional unfolding of `processSpectralChar`. -/
lemma processSpectralChar_def {Ω : Type*} (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) (X : ℝ≥0 → Ω → ℝ) (i : ℕ) (ω : Ω) :
    processSpectralChar T q X i ω = ∫ t, q i t * X t ω ∂(timeMeasure T) := by
  rfl

end SpectralDefs

/-! ### Sections 4–6: Legendre basis on `[0, T]` and Legendre spectral characteristics -/

section LegendreSpectralDefs

/-- Shifted Legendre polynomial coefficient
$l_{ik} = (-1)^{i - k} \binom{i + k}{i} \binom{i}{i - k}$. -/
def legendreCoeffL (i k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (i - k) * ((i + k).choose i : ℝ) * (i.choose (i - k) : ℝ)

/-- Definitional unfolding of `legendreCoeffL`. -/
lemma legendreCoeffL_def (i k : ℕ) :
    legendreCoeffL i k =
      (-1 : ℝ) ^ (i - k) * ((i + k).choose i : ℝ) * (i.choose (i - k) : ℝ) := by
  rfl

/-- Orthonormal Legendre polynomial on $[0, T]$:
$\hat P(i, t) = \sqrt{\frac{2i + 1}{T}}\,P_i\!\left(\frac{2t}{T} - 1\right)$. -/
def scaledLegendre (T : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt ((2 * (i : ℝ) + 1) / T) * (Polynomial.legendre i).eval (2 * t / T - 1)

/-- Definitional unfolding of `scaledLegendre`. -/
lemma scaledLegendre_def (T : ℝ) (i : ℕ) :
    scaledLegendre T i =
      fun t ↦ Real.sqrt ((2 * (i : ℝ) + 1) / T) * (Polynomial.legendre i).eval (2 * t / T - 1) :=
  by rfl

/-- Evaluation of `scaledLegendre`. -/
@[simp]
lemma scaledLegendre_apply (T : ℝ) (i : ℕ) (t : ℝ) :
    scaledLegendre T i t =
      Real.sqrt ((2 * (i : ℝ) + 1) / T) * (Polynomial.legendre i).eval (2 * t / T - 1) := by
  rfl

/-- Spectral characteristic $F_i^\alpha = \int_0^T t^\alpha \hat P(i, t)\,dt$ of the power
function $f_\alpha(t) = t^\alpha$ relative to the Legendre polynomials on $[0, T]$. -/
def powerSpectralChar (T α : ℝ) (i : ℕ) : ℝ :=
  ∫ t in Ioo 0 T, t ^ α * scaledLegendre T i t

/-- Definitional unfolding of `powerSpectralChar`. -/
lemma powerSpectralChar_def (T α : ℝ) (i : ℕ) :
    powerSpectralChar T α i = ∫ t in Ioo 0 T, t ^ α * scaledLegendre T i t := by
  rfl

/-- Spectral characteristic $A_{ij}^\alpha = \int_0^T \hat P(i, t)\,t^\alpha\,\hat P(j, t)\,dt$
of the multiplication operator $\mathcal{A}_{f_\alpha}$ relative to the Legendre polynomials
on $[0, T]$. -/
def mulPowerSpectralChar (T α : ℝ) (i j : ℕ) : ℝ :=
  ∫ t in Ioo 0 T, scaledLegendre T i t * (t ^ α * scaledLegendre T j t)

/-- Definitional unfolding of `mulPowerSpectralChar`. -/
lemma mulPowerSpectralChar_def (T α : ℝ) (i j : ℕ) :
    mulPowerSpectralChar T α i j =
      ∫ t in Ioo 0 T, scaledLegendre T i t * (t ^ α * scaledLegendre T j t) := by
  rfl

/-- Spectral characteristic $M_{ij} = \int_0^T \hat P(i, t)\,\hat P(j, T - t)\,dt$ of the
time-inversion operator $\mathcal{M}$ relative to the Legendre polynomials on $[0, T]$. -/
def inversionSpectralChar (T : ℝ) (i j : ℕ) : ℝ :=
  ∫ t in Ioo 0 T, scaledLegendre T i t * scaledLegendre T j (T - t)

/-- Definitional unfolding of `inversionSpectralChar`. -/
lemma inversionSpectralChar_def (T : ℝ) (i j : ℕ) :
    inversionSpectralChar T i j =
      ∫ t in Ioo 0 T, scaledLegendre T i t * scaledLegendre T j (T - t) := by
  rfl

/-- Spectral characteristic
$P_{ij}^{-\beta} = \int_0^T \hat P(i, t)\,(\mathcal{J}_{0+}^\beta \hat P(j, \cdot))(t)\,dt$ of
the left-sided Riemann–Liouville integration operator $\mathcal{J}_{0+}^\beta$ relative to the
Legendre polynomials on $[0, T]$. -/
def fracIntLeftSpectralChar (T β : ℝ) (i j : ℕ) : ℝ :=
  ∫ t in Ioo 0 T, scaledLegendre T i t * riemannLiouvilleIntegral β 0 (scaledLegendre T j) t

/-- Definitional unfolding of `fracIntLeftSpectralChar`. -/
lemma fracIntLeftSpectralChar_def (T β : ℝ) (i j : ℕ) :
    fracIntLeftSpectralChar T β i j =
      ∫ t in Ioo 0 T,
        scaledLegendre T i t * riemannLiouvilleIntegral β 0 (scaledLegendre T j) t := by
  rfl

/-- Spectral characteristic
$D_{ij}^{-\beta} = \int_0^T \hat P(i, t)\,(\mathcal{J}_{T-}^\beta \hat P(j, \cdot))(t)\,dt$ of
the right-sided Riemann–Liouville integration operator $\mathcal{J}_{T-}^\beta$ relative to the
Legendre polynomials on $[0, T]$. -/
def fracIntRightSpectralChar (T β : ℝ) (i j : ℕ) : ℝ :=
  ∫ t in Ioo 0 T,
    scaledLegendre T i t * riemannLiouvilleRightIntegral β T (scaledLegendre T j) t

/-- Definitional unfolding of `fracIntRightSpectralChar`. -/
lemma fracIntRightSpectralChar_def (T β : ℝ) (i j : ℕ) :
    fracIntRightSpectralChar T β i j =
      ∫ t in Ioo 0 T,
        scaledLegendre T i t * riemannLiouvilleRightIntegral β T (scaledLegendre T j) t := by
  rfl

/-- Symmetric part $(P_s^{-\beta})_{ij} = (P_{ij}^{-\beta} + P_{ji}^{-\beta}) / 2$ of
$P^{-\beta}$. -/
def fracIntSymmSpectralChar (T β : ℝ) (i j : ℕ) : ℝ :=
  (fracIntLeftSpectralChar T β i j + fracIntLeftSpectralChar T β j i) / 2

/-- Definitional unfolding of `fracIntSymmSpectralChar`. -/
lemma fracIntSymmSpectralChar_def (T β : ℝ) (i j : ℕ) :
    fracIntSymmSpectralChar T β i j =
      (fracIntLeftSpectralChar T β i j + fracIntLeftSpectralChar T β j i) / 2 := by
  rfl

/-- Skew-symmetric part $(P_a^{-\beta})_{ij} = (P_{ij}^{-\beta} - P_{ji}^{-\beta}) / 2$ of
$P^{-\beta}$. -/
def fracIntSkewSpectralChar (T β : ℝ) (i j : ℕ) : ℝ :=
  (fracIntLeftSpectralChar T β i j - fracIntLeftSpectralChar T β j i) / 2

/-- Definitional unfolding of `fracIntSkewSpectralChar`. -/
lemma fracIntSkewSpectralChar_def (T β : ℝ) (i j : ℕ) :
    fracIntSkewSpectralChar T β i j =
      (fracIntLeftSpectralChar T β i j - fracIntLeftSpectralChar T β j i) / 2 := by
  rfl

end LegendreSpectralDefs

/-! ### Section 8: Truncated matrices and Euclidean (Frobenius) matrix norm -/

section TruncationDefs

/-- Truncation of an infinite matrix `M : ℕ → ℕ → ℝ` to an `L × L` finite matrix. -/
def truncMatrix (L : ℕ) (M : ℕ → ℕ → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j ↦ M i.1 j.1

/-- Entry evaluation of `truncMatrix`. -/
@[simp]
lemma truncMatrix_apply (L : ℕ) (M : ℕ → ℕ → ℝ) (i j : Fin L) :
    truncMatrix L M i j = M i.1 j.1 := by
  rfl

/-- Squared Euclidean (Frobenius) norm $\|M\|^2 = \sum_{i, j} M_{ij}^2$ of a real `L × L`
matrix. -/
def frobeniusNormSq {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L, (M i j) ^ 2

/-- Definitional unfolding of `frobeniusNormSq`. -/
lemma frobeniusNormSq_def {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) :
    frobeniusNormSq M = ∑ i : Fin L, ∑ j : Fin L, (M i j) ^ 2 := by
  rfl

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) :
    0 ≤ frobeniusNormSq M := by
  rw [frobeniusNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Euclidean (Frobenius) norm $\|M\| = \sqrt{\sum_{i, j} M_{ij}^2}$ of a real `L × L` matrix. -/
def frobeniusNorm {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) : ℝ :=
  Real.sqrt (frobeniusNormSq M)

/-- Definitional unfolding of `frobeniusNorm`. -/
lemma frobeniusNorm_def {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) :
    frobeniusNorm M = Real.sqrt (frobeniusNormSq M) := by
  rfl

/-- Square of `frobeniusNorm` equals `frobeniusNormSq`. -/
@[simp]
theorem frobeniusNorm_sq {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) :
    (frobeniusNorm M) ^ 2 = frobeniusNormSq M := by
  rw [frobeniusNorm_def, Real.sq_sqrt (frobeniusNormSq_nonneg M)]

end TruncationDefs

end Papers.arxiv_2412_12207
