module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Stefan Kindermann, Elena
   Resmerita, Luminita Vese, "Applications of multiscale hierarchical decomposition to blind
   deconvolution", arXiv:2409.08734, https://arxiv.org/abs/2409.08734. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Papers.arxiv_2409_08734.FourierPositivity
public import Papers.arxiv_2409_08734.PointwiseAnalysis
public import Papers.arxiv_2409_08734.VariationalMHDM

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Convolution

/-!
# Sobolev Norms, Plancherel–Convolution, and Initial Burger–Scherzer Minimizers

This module formalizes the first half of Section 3 (`lines 211–370`) of Wolf, Kindermann,
Resmerita, and Vese, *Applications of multiscale hierarchical decomposition to blind deconvolution*
(`arXiv:2409.08734`), under standard Lean axioms.

## Main declarations

* `besselWeight`, `complexifyL2`, `realPartL2`, `besselSobolevNormSq`: Bessel potential weight
  $\Delta(x) = 1 + \|x\|^2$, isometric embedding
  $L^2(\mathbb{R}^2) \to L^2(\mathbb{R}^2, \mathbb{C})$, and squared fractional Sobolev norm
  $\|u\|_{H^r}^2$, including minimality at $0$, difference quasi-subadditivity with constant
  $C = 2$, $L^2$ identity at $r = 0$, monotonicity in $r$, and equivalence with Mathlib's
  `BesselPotentialSpace` $H^r(\mathbb{R}^2, \mathbb{C})$.
* `fourier_convL2_ae`, `l2ResidualSq_eq_fourier_lintegral`, `mhdmStepObj_eq_fourier_lintegral`:
  Plancherel–convolution identity $\widehat{k * u} = \hat k \hat u$ on $L^2(\mathbb{R}^2)$ and
  Fourier-space representation of the $L^2$ residual and incremental MHDM step objective.
* `sobolevBurgerScherzerUHat`, `sobolevBurgerScherzerKHat`, `sobolevBurgerScherzerU`,
  `sobolevBurgerScherzerK`, `isMHDMInitialMin_sobolevBurgerScherzer`,
  `isPosSemidefFun_sobolevBurgerScherzerKCont`: initial Burger–Scherzer Fourier minimizers for
  band-limited images, global optimality in $L^2(\mathbb{R}^2) \times L^2(\mathbb{R}^2)$, and
  positive semi-definiteness, realness, evenness, and origin-peak property of $K_0$ for $\psi = 1$.

## Source correspondence

* Section 3, eq. `(3.1)`: `besselWeight`, `besselSobolevNormSq`, `besselSobolevNormSq_zero`,
  `isMinimalAtZero_besselSobolevNormSq`, `hasDiffQuasiSubadd_besselSobolevNormSq`,
  `besselSobolevNormSq_zero_order`, `besselSobolevNormSq_mono`,
  `besselSobolevNormSq_eq_besselPotentialSpace`.
* Section 3, eqs. `(3.2)`–`(3.4)`: `sobolevBurgerScherzerUHat`, `sobolevBurgerScherzerKHat`,
  `sobolevBurgerScherzerU`, `sobolevBurgerScherzerK`, `isMHDMInitialMin_sobolevBurgerScherzer`,
  `isPosSemidefFun_sobolevBurgerScherzerKCont`.
* Section 3, eqs. `(3.6)`–`(3.7)`: `fourier_convL2_ae`, `l2ResidualSq_eq_fourier_lintegral`,
  `mhdmStepObj_eq_fourier_lintegral`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` and
`Papers.arxiv_2409_08734.SobolevIteration`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_08734

open Complex ComplexConjugate Filter MeasureTheory Metric Set
open scoped BesselPotentialSpace ContDiff Convolution ENNReal FourierTransform
  InnerProductSpace SchwartzMap Topology

/-! ### 1. Bessel potential weight, complexification, and fractional Sobolev norm -/

private theorem fourier_lp_zero : (𝓕 (0 : ComplexImageL2) : ComplexImageL2) = 0 := by simp
private theorem fourier_lp_add (u v : ComplexImageL2) :
    (𝓕 (u + v) : ComplexImageL2) = (𝓕 u : ComplexImageL2) + (𝓕 v : ComplexImageL2) :=
  map_add (Lp.fourierTransformₗᵢ Plane ℂ) u v
private theorem fourier_lp_sub (u v : ComplexImageL2) :
    (𝓕 (u - v) : ComplexImageL2) = (𝓕 u : ComplexImageL2) - (𝓕 v : ComplexImageL2) :=
  map_sub (Lp.fourierTransformₗᵢ Plane ℂ) u v
private theorem fourier_fourierInv_lp (u : ComplexImageL2) :
    (𝓕 (𝓕⁻ u : ComplexImageL2) : ComplexImageL2) = u := by simp
private theorem fourierInv_fourier_lp (u : ComplexImageL2) :
    (𝓕⁻ (𝓕 u : ComplexImageL2) : ComplexImageL2) = u := by simp

/-- Bessel potential frequency weight $\Delta(x) = 1 + \|x\|^2$ on $\mathbb{R}^2$. -/
def besselWeight (x : Plane) : ℝ := 1 + ‖x‖ ^ 2
theorem besselWeight_def (x : Plane) : besselWeight x = 1 + ‖x‖ ^ 2 := by rfl
@[simp, grind =] theorem besselWeight_apply (x : Plane) : besselWeight x = 1 + ‖x‖ ^ 2 := by rfl
theorem besselWeight_pos (x : Plane) : 0 < besselWeight x := by rw [besselWeight_apply]; positivity
theorem one_le_besselWeight (x : Plane) : 1 ≤ besselWeight x := by
  rw [besselWeight_apply]; linarith [sq_nonneg ‖x‖]
@[grind =] theorem besselWeight_neg (x : Plane) : besselWeight (-x) = besselWeight x := by
  simp [besselWeight_apply]
theorem measurable_besselWeight : Measurable besselWeight := by unfold besselWeight; fun_prop

/-- Canonical $\mathbb{R}$-linear isometric embedding $L^2(\mathbb{R}^2) \to
L^2(\mathbb{R}^2, \mathbb{C})$. -/
def complexifyL2 : ImageL2 →ₗᵢ[ℝ] ComplexImageL2 where
  toFun u := Complex.ofRealCLM.compLp u
  map_add' u v := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (u + v), Lp.coeFn_add u v,
      Complex.ofRealCLM.coeFn_compLp u, Complex.ofRealCLM.coeFn_compLp v,
      Lp.coeFn_add (Complex.ofRealCLM.compLp u) (Complex.ofRealCLM.compLp v)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h5, Pi.add_apply, h3, h4, map_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (c • u), Lp.coeFn_smul c u,
      Complex.ofRealCLM.coeFn_compLp u,
      Lp.coeFn_smul c (Complex.ofRealCLM.compLp u)] with x h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Pi.smul_apply, RingHom.id_apply, Complex.ofRealCLM_apply,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  norm_map' u := by
    dsimp; rw [Lp.norm_def, Lp.norm_def]; congr 1
    exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
      ((Complex.ofRealCLM.coeFn_compLp u).mono fun x hx ↦ by rw [hx]; simp)

theorem complexifyL2_def (u : ImageL2) : complexifyL2 u = Complex.ofRealCLM.compLp u := by rfl
theorem coeFn_complexifyL2 (u : ImageL2) :
    ⇑(complexifyL2 u) =ᵐ[volume] fun x ↦ ((u : Plane → ℝ) x : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp u] with x hx; simpa [complexifyL2_def] using hx
@[simp] theorem complexifyL2_zero : complexifyL2 0 = 0 := map_zero complexifyL2
@[simp] theorem complexifyL2_add (u v : ImageL2) :
    complexifyL2 (u + v) = complexifyL2 u + complexifyL2 v := map_add complexifyL2 u v
@[simp] theorem complexifyL2_sub (u v : ImageL2) :
    complexifyL2 (u - v) = complexifyL2 u - complexifyL2 v := map_sub complexifyL2 u v
@[simp] theorem complexifyL2_neg (u : ImageL2) : complexifyL2 (-u) = -complexifyL2 u :=
  map_neg complexifyL2 u
theorem complexifyL2_smul (c : ℝ) (u : ImageL2) :
    complexifyL2 (c • u) = c • complexifyL2 u := map_smul complexifyL2 c u
theorem complexifyL2_sum {ι : Type*} (s : Finset ι) (u : ι → ImageL2) :
    complexifyL2 (∑ i ∈ s, u i) = ∑ i ∈ s, complexifyL2 (u i) := map_sum complexifyL2 u s

/-- Pointwise real-part projection $L^2(\mathbb{R}^2, \mathbb{C}) \to L^2(\mathbb{R}^2)$. -/
def realPartL2 (w : ComplexImageL2) : ImageL2 := Complex.reCLM.compLp w
theorem realPartL2_def (w : ComplexImageL2) : realPartL2 w = Complex.reCLM.compLp w := by rfl
theorem coeFn_realPartL2 (w : ComplexImageL2) :
    ⇑(realPartL2 w) =ᵐ[volume] fun x ↦ (w x).re := Complex.reCLM.coeFn_compLp w
@[simp] theorem realPartL2_complexifyL2 (u : ImageL2) : realPartL2 (complexifyL2 u) = u := by
  apply Lp.ext
  filter_upwards [coeFn_realPartL2 (complexifyL2 u), coeFn_complexifyL2 u] with x h1 h2
  rw [h1, h2, Complex.ofReal_re]
theorem complexifyL2_realPartL2_of_ae_im_eq_zero {w : ComplexImageL2}
    (hw : ∀ᵐ x ∂volume, (w x).im = 0) : complexifyL2 (realPartL2 w) = w := by
  apply Lp.ext
  filter_upwards [coeFn_complexifyL2 (realPartL2 w), coeFn_realPartL2 w, hw] with x h1 h2 h3
  rw [h1, h2]; exact Complex.ext rfl h3.symm
theorem complexifyL2_realPartL2_of_fourier_ae_hermitianSymm {w : ComplexImageL2}
    (hw : ∀ᵐ ξ ∂volume, (𝓕 w : ComplexImageL2) ξ = star ((𝓕 w : ComplexImageL2) (-ξ))) :
    complexifyL2 (realPartL2 w) = w := complexifyL2_realPartL2_of_ae_im_eq_zero
    ((ae_im_eq_zero_iff_fourier_hermitianSymm_euclidean w).mpr hw)

/-- Squared fractional Bessel potential Sobolev norm
$\|u\|_{H^r}^2 = \int_{\mathbb{R}^2} \Delta(x)^r |\hat u(x)|^2\,dx
\in \mathbb{R}_{\ge 0}^\infty$. -/
def besselSobolevNormSq (r : ℝ) (u : ImageL2) : ℝ≥0∞ :=
  ∫⁻ ξ : Plane, ENNReal.ofReal (besselWeight ξ ^ r) *
    ‖(𝓕 (complexifyL2 u) : ComplexImageL2) ξ‖ₑ ^ 2 ∂volume
theorem besselSobolevNormSq_def (r : ℝ) (u : ImageL2) :
    besselSobolevNormSq r u = ∫⁻ ξ : Plane, ENNReal.ofReal (besselWeight ξ ^ r) *
      ‖(𝓕 (complexifyL2 u) : ComplexImageL2) ξ‖ₑ ^ 2 ∂volume := by rfl
@[simp, grind =] theorem besselSobolevNormSq_apply (r : ℝ) (u : ImageL2) :
    besselSobolevNormSq r u = ∫⁻ ξ : Plane, ENNReal.ofReal (besselWeight ξ ^ r) *
      ‖(𝓕 (complexifyL2 u) : ComplexImageL2) ξ‖ₑ ^ 2 ∂volume := by rfl
theorem besselSobolevNormSq_zero (r : ℝ) : besselSobolevNormSq r 0 = 0 := by
  rw [besselSobolevNormSq_apply, complexifyL2_zero, fourier_lp_zero]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with ξ hξ; rw [hξ]; simp
theorem isMinimalAtZero_besselSobolevNormSq (r : ℝ) : IsMinimalAtZero (besselSobolevNormSq r) := by
  rw [isMinimalAtZero_iff]; intro v; rw [besselSobolevNormSq_zero]; exact zero_le

private theorem enorm_sub_sq_le_two_mul (a b : ℂ) :
    ‖a - b‖ₑ ^ 2 ≤ ENNReal.ofReal 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h1 : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal h1

/-- Difference quasi-subadditivity $\|v_1 - v_2\|_{H^r}^2 \le 2 (\|v_1\|_{H^r}^2 +
\|v_2\|_{H^r}^2)$ for all $r \in \mathbb{R}$. -/
theorem hasDiffQuasiSubadd_besselSobolevNormSq (r : ℝ) :
    HasDiffQuasiSubadd (besselSobolevNormSq r) 2 := by
  rw [hasDiffQuasiSubadd_iff]; intro v₁ v₂
  rw [besselSobolevNormSq_apply, besselSobolevNormSq_apply, besselSobolevNormSq_apply]
  have hae : (fun ξ : Plane ↦ ENNReal.ofReal (besselWeight ξ ^ r) *
      ‖(𝓕 (complexifyL2 (v₁ - v₂)) : ComplexImageL2) ξ‖ₑ ^ 2) =ᵐ[volume]
      fun ξ : Plane ↦ ENNReal.ofReal (besselWeight ξ ^ r) *
        ‖(𝓕 (complexifyL2 v₁) : ComplexImageL2) ξ -
          (𝓕 (complexifyL2 v₂) : ComplexImageL2) ξ‖ₑ ^ 2 := by
    rw [complexifyL2_sub, fourier_lp_sub]
    filter_upwards [Lp.coeFn_sub (𝓕 (complexifyL2 v₁) : ComplexImageL2)
      (𝓕 (complexifyL2 v₂) : ComplexImageL2)] with ξ hξ; rw [hξ]; rfl
  rw [lintegral_congr_ae hae]
  have hmono : (∫⁻ ξ : Plane, ENNReal.ofReal (besselWeight ξ ^ r) *
        ‖(𝓕 (complexifyL2 v₁) : ComplexImageL2) ξ -
          (𝓕 (complexifyL2 v₂) : ComplexImageL2) ξ‖ₑ ^ 2 ∂volume) ≤
      ∫⁻ ξ : Plane, ENNReal.ofReal 2 *
        (ENNReal.ofReal (besselWeight ξ ^ r) * ‖(𝓕 (complexifyL2 v₁) : ComplexImageL2) ξ‖ₑ ^ 2 +
         ENNReal.ofReal (besselWeight ξ ^ r) * ‖(𝓕 (complexifyL2 v₂) : ComplexImageL2) ξ‖ₑ ^ 2)
        ∂volume := by
    refine lintegral_mono fun ξ ↦ ?_
    calc ENNReal.ofReal (besselWeight ξ ^ r) * ‖(𝓕 (complexifyL2 v₁) : ComplexImageL2) ξ -
            (𝓕 (complexifyL2 v₂) : ComplexImageL2) ξ‖ₑ ^ 2
        ≤ ENNReal.ofReal (besselWeight ξ ^ r) *
            (ENNReal.ofReal 2 * (‖(𝓕 (complexifyL2 v₁) : ComplexImageL2) ξ‖ₑ ^ 2 +
              ‖(𝓕 (complexifyL2 v₂) : ComplexImageL2) ξ‖ₑ ^ 2)) :=
          mul_le_mul_of_nonneg_left (enorm_sub_sq_le_two_mul _ _) zero_le
      _ = ENNReal.ofReal 2 * (ENNReal.ofReal (besselWeight ξ ^ r) *
            ‖(𝓕 (complexifyL2 v₁) : ComplexImageL2) ξ‖ₑ ^ 2 +
          ENNReal.ofReal (besselWeight ξ ^ r) *
            ‖(𝓕 (complexifyL2 v₂) : ComplexImageL2) ξ‖ₑ ^ 2) := by ring
  refine hmono.trans_eq ?_; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
  have hm₁ : AEMeasurable (fun ξ : Plane ↦ ENNReal.ofReal (besselWeight ξ ^ r) *
      ‖(𝓕 (complexifyL2 v₁) : ComplexImageL2) ξ‖ₑ ^ 2) volume :=
    ((measurable_besselWeight.pow_const r).ennreal_ofReal.aemeasurable).mul
      ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)
  exact lintegral_add_left' hm₁ _

private theorem eLpNorm_two_sq_eq_ofReal_norm_sq {F : Type*} [NormedAddCommGroup F]
    (w : Lp F 2 (volume : Measure Plane)) :
    (∫⁻ ξ : Plane, ‖w ξ‖ₑ ^ 2 ∂volume) = ENNReal.ofReal (‖w‖ ^ 2) := by
  have h1 : eLpNorm (w : Plane → F) 2 volume ^ 2 = ∫⁻ ξ : Plane, ‖w ξ‖ₑ ^ 2 ∂volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable w)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul]; norm_num
  rw [← h1, Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top w)]

/-- At order $r = 0$, `besselSobolevNormSq 0 u` equals `ENNReal.ofReal (‖u‖ ^ 2)` by Plancherel. -/
theorem besselSobolevNormSq_zero_order (u : ImageL2) :
    besselSobolevNormSq 0 u = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [besselSobolevNormSq_apply]
  have h1 : (∫⁻ ξ : Plane, ENNReal.ofReal (besselWeight ξ ^ (0 : ℝ)) *
      ‖(𝓕 (complexifyL2 u) : ComplexImageL2) ξ‖ₑ ^ 2 ∂volume) =
      ∫⁻ ξ : Plane, ‖(𝓕 (complexifyL2 u) : ComplexImageL2) ξ‖ₑ ^ 2 ∂volume :=
    lintegral_congr fun ξ ↦ by simp
  rw [h1, eLpNorm_two_sq_eq_ofReal_norm_sq, Lp.norm_fourier_eq, complexifyL2.norm_map]

/-- Monotonicity of `besselSobolevNormSq r u` in the Sobolev order $r$. -/
theorem besselSobolevNormSq_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (u : ImageL2) :
    besselSobolevNormSq r₁ u ≤ besselSobolevNormSq r₂ u := by
  rw [besselSobolevNormSq_apply, besselSobolevNormSq_apply]
  exact lintegral_mono fun ξ ↦ mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (one_le_besselWeight ξ) hr)) zero_le

/-- Bridge between `besselSobolevNormSq r u` and Mathlib's `BesselPotentialSpace`
$H^r(\mathbb{R}^2, \mathbb{C})$. -/
theorem besselSobolevNormSq_eq_besselPotentialSpace {r : ℝ} {u : ImageL2}
    (f : H^{r}(Plane, ℂ)) (hf : (f : 𝓢'(Plane, ℂ)) = (complexifyL2 u : 𝓢'(Plane, ℂ))) :
    besselSobolevNormSq r u = ENNReal.ofReal (‖f‖ ^ 2) := by
  set g : Plane → ℂ := fun ξ ↦ ((besselWeight ξ ^ (r / 2) : ℝ) : ℂ)
  have hg_tg : g.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow Plane (r / 2))
  have hdist : TemperedDistribution.smulLeftCLM ℂ g
      ((𝓕 (complexifyL2 u) : ComplexImageL2) : 𝓢'(Plane, ℂ)) =
      ((𝓕 f.toLp : ComplexImageL2) : 𝓢'(Plane, ℂ)) := by
    have hb := congrArg (𝓕 : 𝓢'(Plane, ℂ) → 𝓢'(Plane, ℂ)) f.bessel_toDistr_eq_toLp
    rw [TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      Lp.fourier_toTemperedDistribution_eq f.toLp] at hb
    change TemperedDistribution.smulLeftCLM ℂ g (𝓕 (f : 𝓢'(Plane, ℂ))) =
      ((𝓕 f.toLp : ComplexImageL2) : 𝓢'(Plane, ℂ)) at hb
    rwa [hf, Lp.fourier_toTemperedDistribution_eq (complexifyL2 u)] at hb
  have hae : (𝓕 f.toLp : ComplexImageL2) =ᵐ[volume]
      fun ξ : Plane ↦ g ξ * (𝓕 (complexifyL2 u) : ComplexImageL2) ξ := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 f.toLp) ?_ fun φ ↦ ?_
    · rw [locallyIntegrable_iff]; intro K hK
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg_tg.1.continuous.continuousOn
      exact (((Lp.memLp (𝓕 (complexifyL2 u) : ComplexImageL2)).locallyIntegrable
        (by norm_num)).integrableOn_isCompact hK).bdd_mul hg_tg.1.continuous.aestronglyMeasurable
        ((ae_restrict_mem hK.measurableSet).mono fun ξ hξ ↦ hC ξ hξ)
    · rw [← hdist, Lp.smulLeftCLM_toTemperedDistribution_apply hg_tg]; rfl
  rw [← BesselPotentialSpace.norm_fourier_toLp_eq f, ← eLpNorm_two_sq_eq_ofReal_norm_sq,
    besselSobolevNormSq_apply]
  refine lintegral_congr_ae (hae.mono fun ξ hξ ↦ ?_)
  dsimp only; rw [hξ, eNorm_mul, mul_pow]; congr 1
  have hgnorm : ‖g ξ‖ₑ ^ 2 = ENNReal.ofReal (‖g ξ‖ ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hgnorm]; congr 1
  have hpos : 0 ≤ besselWeight ξ ^ (r / 2) := Real.rpow_nonneg (besselWeight_pos ξ).le _
  simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (besselWeight_pos ξ).le, Nat.cast_ofNat,
    div_mul_cancel₀ r two_ne_zero]

/-! ### 2. Plancherel–convolution identity and Fourier-domain step objective -/

/-- When $k \in L^1(\mathbb{R}^2) \cap L^2(\mathbb{R}^2)$, $k * u \in L^2(\mathbb{R}^2)$ for
every $u \in L^2(\mathbb{R}^2)$. -/
theorem memLp_convL2_of_integrable_left {k : ImageL2}
    (hk : Integrable (k : Plane → ℝ) volume) (u : ImageL2) : MemLp (convL2 k u) 2 volume := by
  have hae := TauCeti.convolutionLp_ae_eq_convolution ENNReal.ofNat_ne_top hk (Lp.memLp u)
  rw [Lp.toLp_coeFn] at hae
  have hconv_eq : ((k : Plane → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (u : Plane → ℝ)) =
      convL2 k u := by ext x; simp [convL2_apply, MeasureTheory.convolution_def]
  rw [hconv_eq] at hae
  exact (Lp.memLp (TauCeti.convolutionLp ENNReal.ofNat_ne_top (k : Plane → ℝ) volume u)).ae_eq hae

/-- When $u \in L^1(\mathbb{R}^2) \cap L^2(\mathbb{R}^2)$, $k * u \in L^2(\mathbb{R}^2)$ for
every $k \in L^2(\mathbb{R}^2)$. -/
theorem memLp_convL2_of_integrable_right (k : ImageL2) {u : ImageL2}
    (hu : Integrable (u : Plane → ℝ) volume) : MemLp (convL2 k u) 2 volume := by
  rw [convL2_comm]; exact memLp_convL2_of_integrable_left hu k

private theorem integrable_fourier_mul_fourier (v w : ComplexImageL2) :
    Integrable (fun ξ : Plane ↦ (𝓕 v : ComplexImageL2) ξ * (𝓕 w : ComplexImageL2) ξ) volume := by
  have h := L2.integrable_inner (𝕜 := ℂ)
    (𝓕 (hermitianReflectL2 v) : ComplexImageL2) (𝓕 w : ComplexImageL2)
  refine h.congr ?_
  have hhr := fourier_hermitianReflectL2 v
  filter_upwards [coeFn_conjL2 (𝓕 v : ComplexImageL2)] with ξ hξ
  rw [hhr]; simp [RCLike.inner_apply, hξ, mul_comm]

private theorem fourier_translateLp_neg_ae (w : ComplexImageL2) (x : Plane) :
    ⇑(𝓕 (volume.translateLp 2 (-x) w) : ComplexImageL2) =ᵐ[volume]
      fun ξ : Plane ↦ (𝐞 (-inner ℝ x ξ) : ℂ) * (𝓕 w : ComplexImageL2) ξ := by
  have hcont : Continuous fun u : ComplexImageL2 ↦
      (𝓕 (volume.translateLp 2 (-x) u) : ComplexImageL2) :=
    (Lp.fourierTransformₗᵢ Plane ℂ).continuous.comp (volume.translateLp 2 (-x)).continuous
  have hm_mem : MemLp (fun ξ : Plane ↦ (𝐞 (-inner ℝ x ξ) : ℂ)) ∞ volume :=
    memLp_top_of_bound (by fun_prop) 1 (.of_forall fun ξ ↦ by simp)
  let mTop : Lp ℂ ∞ (volume : Measure Plane) := hm_mem.toLp _
  let M : ComplexImageL2 →L[ℂ] ComplexImageL2 :=
    (Lp.fourierTransformₗᵢ Plane ℂ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (Lp.fourierMultiplierCLM ℂ mTop)
  have hM_ae : ∀ u : ComplexImageL2,
      ⇑(M u) =ᵐ[volume] fun ξ : Plane ↦ (𝐞 (-inner ℝ x ξ) : ℂ) * (𝓕 u : ComplexImageL2) ξ := by
    intro u
    have hMu : M u = mTop • (𝓕 u : ComplexImageL2) := by
      change (𝓕 (Lp.fourierMultiplierCLM ℂ mTop u) : ComplexImageL2) = _
      rw [Lp.fourierMultiplierCLM_apply, fourier_fourierInv_lp]
    rw [hMu]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) mTop (𝓕 u : ComplexImageL2), hm_mem.coeFn_toLp]
      with ξ h1 h2
    have h1' : (mTop • (𝓕 u : ComplexImageL2)) ξ = mTop ξ • (𝓕 u : ComplexImageL2) ξ := h1
    rw [h1', h2, smul_eq_mul]
  have hdense := SchwartzMap.denseRange_toLpCLM (E := Plane) (F := ℂ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top
  have heq : (𝓕 (volume.translateLp 2 (-x) w) : ComplexImageL2) = M w := by
    refine congrFun (hdense.equalizer hcont M.continuous (funext fun ψ ↦ ?_)) w
    simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
    have hmp : MeasurePreserving (MeasurableEquiv.addRight (-x)) volume volume :=
      measurePreserving_add_right (volume : Measure Plane) (-x)
    have hmem1 : MemLp (fun t : Plane ↦ ψ (t + -x)) 2 volume :=
      (ψ.memLp 2 volume).comp_measurePreserving hmp
    have htr : volume.translateLp 2 (-x) (ψ.toLp 2) = hmem1.toLp (fun t ↦ ψ (t + -x)) := by
      apply Lp.ext
      filter_upwards [volume.coeFn_translateLp (-x) (ψ.toLp 2),
        hmp.quasiMeasurePreserving.ae_eq_comp (ψ.coeFn_toLp 2 volume),
        hmem1.coeFn_toLp] with t h1 h2 h3
      exact (h1.trans h2).trans h3.symm
    have hint1 : Integrable (fun t : Plane ↦ ψ (t + -x)) volume := memLp_one_iff_integrable.mp
        ((memLp_one_iff_integrable.mpr (ψ.integrable (μ := volume))).comp_measurePreserving hmp)
    rw [htr]; apply Lp.ext
    filter_upwards [hint1.coeFn_fourier_toLp hmem1, hM_ae (ψ.toLp 2 volume),
      (ψ.integrable (μ := volume)).coeFn_fourier_toLp (ψ.memLp 2 volume)] with ξ h1 h2 h3
    have h3' : (𝓕 (ψ.toLp 2 volume) : ComplexImageL2) ξ = 𝓕 (⇑ψ) ξ := h3
    rw [h1, h2, h3', Real.fourier_eq, Real.fourier_eq]
    have hsub := hmp.integral_comp' (fun t : Plane ↦ 𝐞 (-inner ℝ t ξ) • ψ t)
    dsimp only [Function.comp_def, MeasurableEquiv.coe_addRight] at hsub
    rw [← hsub, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hexp : (𝐞 (-inner ℝ t ξ) : ℂ) =
        (𝐞 (-inner ℝ x ξ) : ℂ) * (𝐞 (-inner ℝ (t + -x) ξ) : ℂ) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]; congr 2
      rw [inner_add_left, inner_neg_left]; ring
    simp only [Circle.smul_def, smul_eq_mul, hexp, mul_assoc]
  rw [heq]; exact hM_ae w

private theorem fourierInv_fourier_mul_fourier_eq_convL2 (k u : ImageL2) (x : Plane) :
    𝓕⁻ (fun ξ : Plane ↦
        (𝓕 (complexifyL2 k) : ComplexImageL2) ξ * (𝓕 (complexifyL2 u) : ComplexImageL2) ξ) x =
      ((convL2 k u x : ℝ) : ℂ) := by
  set kx : ComplexImageL2 := volume.translateLp 2 (-x) (hermitianReflectL2 (complexifyL2 k))
  have hFkx : ⇑(𝓕 kx : ComplexImageL2) =ᵐ[volume] fun ξ : Plane ↦
      (𝐞 (-inner ℝ x ξ) : ℂ) * star ((𝓕 (complexifyL2 k) : ComplexImageL2) ξ) := by
    have hhr := fourier_hermitianReflectL2 (complexifyL2 k)
    filter_upwards [fourier_translateLp_neg_ae (hermitianReflectL2 (complexifyL2 k)) x,
      coeFn_conjL2 (𝓕 (complexifyL2 k) : ComplexImageL2)] with ξ h1 h2; rw [h1, hhr, h2]
  have hinner_f : ⟪(𝓕 kx : ComplexImageL2), (𝓕 (complexifyL2 u) : ComplexImageL2)⟫_ℂ =
      𝓕⁻ (fun ξ : Plane ↦
        (𝓕 (complexifyL2 k) : ComplexImageL2) ξ * (𝓕 (complexifyL2 u) : ComplexImageL2) ξ) x := by
    rw [L2.inner_def, Real.fourierInv_eq]
    refine integral_congr_ae (hFkx.mono fun ξ hξ ↦ ?_)
    dsimp only; rw [hξ]
    simp only [Circle.smul_def, RCLike.inner_apply, map_mul, ← Circle.coe_inv_eq_conj,
      ← AddChar.map_neg_eq_inv, neg_neg, real_inner_comm, ← RCLike.star_def, star_star]; ring
  have hinner_s : ⟪kx, complexifyL2 u⟫_ℂ = ((convL2 k u x : ℝ) : ℂ) := by
    have hint_ku :
        Integrable (fun t : Plane ↦ (k : Plane → ℝ) (x - t) * (u : Plane → ℝ) t) volume :=
      ((Lp.memLp k).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).integrable_mul (Lp.memLp u)
    rw [L2.inner_def, convL2_apply_swap]
    change ∫ a, _ = Complex.ofRealCLM (∫ t, _)
    rw [← Complex.ofRealCLM.integral_comp_comm hint_ku]
    have hmp := measurePreserving_add_right (volume : Measure Plane) (-x)
    have hneg := (Measure.measurePreserving_neg (volume : Measure Plane)).quasiMeasurePreserving
    refine integral_congr_ae ?_
    filter_upwards [volume.coeFn_translateLp (-x) (hermitianReflectL2 (complexifyL2 k)),
      hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_hermitianReflectL2 (complexifyL2 k)),
      hmp.quasiMeasurePreserving.ae_eq_comp (hneg.ae_eq_comp (coeFn_complexifyL2 k)),
      coeFn_complexifyL2 u] with t h1 h2 h3 h4
    have hkx_t : kx t = star ((k : Plane → ℝ) (x - t) : ℂ) := by
      have h1' : kx t = (hermitianReflectL2 (complexifyL2 k)) (t + -x) := h1
      have h2' : (hermitianReflectL2 (complexifyL2 k)) (t + -x) =
          star ((complexifyL2 k) (-(t + -x))) := h2
      have h3' : (complexifyL2 k) (-(t + -x)) = ((k : Plane → ℝ) (-(t + -x)) : ℂ) := h3
      rw [h1', h2', h3', show -(t + -x) = x - t by abel]
    rw [hkx_t, h4, RCLike.inner_apply, ← RCLike.star_def, star_star, Complex.ofRealCLM_apply,
      Complex.ofReal_mul]; ring
  rw [← hinner_f, Lp.inner_fourier_eq, hinner_s]

/-- **Plancherel–convolution identity**: for $k, u \in L^2(\mathbb{R}^2)$ with
$k * u \in L^2(\mathbb{R}^2)$, $\widehat{k * u}(\xi) = \hat k(\xi) \hat u(\xi)$ almost
everywhere on $\mathbb{R}^2$. -/
theorem fourier_convL2_ae {k u : ImageL2} (hconv : MemLp (convL2 k u) 2 volume) :
    ⇑(𝓕 (complexifyL2 (hconv.toLp (convL2 k u))) : ComplexImageL2) =ᵐ[volume] fun ξ : Plane ↦
        (𝓕 (complexifyL2 k) : ComplexImageL2) ξ * (𝓕 (complexifyL2 u) : ComplexImageL2) ξ := by
  set G : Plane → ℂ := fun ξ ↦
    (𝓕 (complexifyL2 k) : ComplexImageL2) ξ * (𝓕 (complexifyL2 u) : ComplexImageL2) ξ
  have hG_int : Integrable G volume := integrable_fourier_mul_fourier _ _
  have hinv_eq : 𝓕⁻ (hG_int.toL1 G : 𝓢'(Plane, ℂ)) =
      (complexifyL2 (hconv.toLp (convL2 k u)) : 𝓢'(Plane, ℂ)) := by
    ext φ
    rw [Lp.fourierInv_toTemperedDistribution_apply (hG_int.toL1 G) hG_int (hG_int.coeFn_toL1),
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_complexifyL2 (hconv.toLp (convL2 k u)), hconv.coeFn_toLp] with x h1 h2
    rw [fourierInv_fourier_mul_fourier_eq_convL2 k u x, h1, h2, smul_eq_mul]
  have hf_eq : (hG_int.toL1 G : 𝓢'(Plane, ℂ)) =
      ((𝓕 (complexifyL2 (hconv.toLp (convL2 k u))) : ComplexImageL2) : 𝓢'(Plane, ℂ)) := by
    calc (hG_int.toL1 G : 𝓢'(Plane, ℂ))
        = 𝓕 (𝓕⁻ (hG_int.toL1 G : 𝓢'(Plane, ℂ))) := (FourierTransform.fourier_fourierInv_eq _).symm
      _ = 𝓕 (complexifyL2 (hconv.toLp (convL2 k u)) : 𝓢'(Plane, ℂ)) := by rw [hinv_eq]
      _ = ((𝓕 (complexifyL2 (hconv.toLp (convL2 k u))) : ComplexImageL2) : 𝓢'(Plane, ℂ)) :=
          Lp.fourier_toTemperedDistribution_eq _
  exact Lp.ae_eq_of_toTemperedDistribution_apply_eq
    (𝓕 (complexifyL2 (hconv.toLp (convL2 k u))) : ComplexImageL2) hG_int.locallyIntegrable
    fun φ ↦ by
      rw [← hf_eq, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ((hG_int.coeFn_toL1).mono fun ξ hξ ↦ ?_); dsimp only; rw [hξ]

/-- Fourier-space Plancherel formula for the squared $L^2$ residual $\|f - k * u\|_{L^2}^2$
for all $k, u, f \in L^2(\mathbb{R}^2)$. -/
theorem l2ResidualSq_eq_fourier_lintegral (k u f : ImageL2) :
    l2ResidualSq k u (f : Plane → ℝ) = ∫⁻ ξ : Plane,
      ‖(𝓕 (complexifyL2 k) : ComplexImageL2) ξ * (𝓕 (complexifyL2 u) : ComplexImageL2) ξ -
        (𝓕 (complexifyL2 f) : ComplexImageL2) ξ‖ₑ ^ 2 ∂volume := by
  set G : Plane → ℂ := fun ξ ↦
    (𝓕 (complexifyL2 k) : ComplexImageL2) ξ * (𝓕 (complexifyL2 u) : ComplexImageL2) ξ
  by_cases hconv : MemLp (convL2 k u) 2 volume
  · rw [l2ResidualSq_coe_imageL2 k u f hconv, ← complexifyL2.norm_map,
      ← Lp.norm_fourier_eq, complexifyL2_sub, fourier_lp_sub, ← eLpNorm_two_sq_eq_ofReal_norm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (𝓕 (complexifyL2 f) : ComplexImageL2)
        (𝓕 (complexifyL2 (hconv.toLp (convL2 k u))) : ComplexImageL2),
      fourier_convL2_ae hconv] with ξ h1 h2
    rw [h1, Pi.sub_apply, h2, ← eNorm_neg, neg_sub]
  · have hnot : ¬ MemLp (fun x ↦ (f : Plane → ℝ) x - convL2 k u x) 2 volume := by
      intro hsub
      have heq : convL2 k u = fun x ↦ (f : Plane → ℝ) x - ((f : Plane → ℝ) x - convL2 k u x) := by
        ext x; ring
      rw [heq] at hconv; exact hconv ((Lp.memLp f).sub hsub)
    rw [l2ResidualSq_eq_top_of_not_memLp k u hnot]; symm; by_contra hlt
    have hlt' : (∫⁻ ξ : Plane, ‖G ξ - (𝓕 (complexifyL2 f) : ComplexImageL2) ξ‖ₑ ^ 2 ∂volume) < ⊤ :=
      lt_top_iff_ne_top.mpr hlt
    have hG_int : Integrable G volume := integrable_fourier_mul_fourier _ _
    have hdiff_mem : MemLp (fun ξ : Plane ↦ G ξ - (𝓕 (complexifyL2 f) : ComplexImageL2) ξ) 2
        volume := by
      rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (f := fun ξ : Plane ↦ G ξ - (𝓕 (complexifyL2 f) : ComplexImageL2) ξ)
        (by norm_num) (by norm_num)
        (hG_int.aestronglyMeasurable.sub (Lp.aestronglyMeasurable _))]
      simp only [ENNReal.toReal_ofNat]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simpa [G] using hlt'.ne)
    have hG_mem : MemLp G 2 volume := by
      have heq : G = fun ξ ↦ (G ξ - (𝓕 (complexifyL2 f) : ComplexImageL2) ξ) +
          (𝓕 (complexifyL2 f) : ComplexImageL2) ξ := by ext ξ; ring
      rw [heq]; exact hdiff_mem.add (Lp.memLp _)
    have hinv_ae : ⇑(𝓕⁻ (hG_mem.toLp G) : ComplexImageL2) =ᵐ[volume]
        fun x : Plane ↦ ((convL2 k u x : ℝ) : ℂ) := by
      have hae := Lp.ae_eq_of_toTemperedDistribution_apply_eq
        (𝓕⁻ (hG_mem.toLp G) : ComplexImageL2) (hG_int.continuous_fourierInv.locallyIntegrable)
        fun φ ↦ by
          rw [← Lp.fourierInv_toTemperedDistribution_eq,
            Lp.fourierInv_toTemperedDistribution_apply (hG_mem.toLp G) hG_int (hG_mem.coeFn_toLp)]
      filter_upwards [hae] with x hx; rw [hx, fourierInv_fourier_mul_fourier_eq_convL2 k u x]
    have hconv_c : MemLp (fun x : Plane ↦ ((convL2 k u x : ℝ) : ℂ)) 2 volume :=
      (Lp.memLp (𝓕⁻ (hG_mem.toLp G) : ComplexImageL2)).ae_eq hinv_ae
    exact hconv (hconv_c.continuousLinearMap_comp Complex.reCLM)

/-- Fourier-space integral representation of `mhdmStepObj` with Bessel Sobolev regularizers
(`eq:H^r-H^s_step_Fourier`). -/
theorem mhdmStepObj_eq_fourier_lintegral {r s lamₙ muₙ : ℝ} (hlam : 0 ≤ lamₙ) (hmu : 0 ≤ muₙ)
    (f Uₙ Kₙ u k : ImageL2) :
    mhdmStepObj unconstrainedFidelity (besselSobolevNormSq r) (besselSobolevNormSq s)
        lamₙ muₙ (f : Plane → ℝ) Uₙ Kₙ u k = ∫⁻ ξ : Plane,
        ENNReal.ofReal (pointwiseObj (lamₙ * besselWeight ξ ^ r) (muₙ * besselWeight ξ ^ s)
          ((𝓕 (complexifyL2 Uₙ) : ComplexImageL2) ξ) ((𝓕 (complexifyL2 Kₙ) : ComplexImageL2) ξ)
          ((𝓕 (complexifyL2 f) : ComplexImageL2) ξ) ((𝓕 (complexifyL2 u) : ComplexImageL2) ξ)
          ((𝓕 (complexifyL2 k) : ComplexImageL2) ξ)) ∂volume := by
  rw [mhdmStepObj_apply, unconstrainedFidelity_apply, l2ResidualSq_eq_fourier_lintegral,
    besselSobolevNormSq_apply, besselSobolevNormSq_apply,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm₁ : AEMeasurable (fun ξ : Plane ↦ ‖(𝓕 (complexifyL2 (k + Kₙ)) : ComplexImageL2) ξ *
        (𝓕 (complexifyL2 (u + Uₙ)) : ComplexImageL2) ξ -
        (𝓕 (complexifyL2 f) : ComplexImageL2) ξ‖ₑ ^ 2) volume :=
    (((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)).sub
      (Lp.aestronglyMeasurable _)).eNorm.pow_const 2
  have hm₂ : AEMeasurable (fun ξ : Plane ↦ ENNReal.ofReal lamₙ *
      (ENNReal.ofReal (besselWeight ξ ^ r) *
        ‖(𝓕 (complexifyL2 u) : ComplexImageL2) ξ‖ₑ ^ 2)) volume :=
    aemeasurable_const.mul (((measurable_besselWeight.pow_const r).ennreal_ofReal.aemeasurable).mul
      ((Lp.aestronglyMeasurable _).eNorm.pow_const 2))
  rw [add_assoc, ← lintegral_add_left' hm₂, ← lintegral_add_left' hm₁]
  refine lintegral_congr_ae ?_
  have hk_add : ⇑(𝓕 (complexifyL2 (k + Kₙ)) : ComplexImageL2) =ᵐ[volume]
      fun ξ : Plane ↦ (𝓕 (complexifyL2 k) : ComplexImageL2) ξ +
        (𝓕 (complexifyL2 Kₙ) : ComplexImageL2) ξ := by
    rw [complexifyL2_add, fourier_lp_add]; exact Lp.coeFn_add _ _
  have hu_add : ⇑(𝓕 (complexifyL2 (u + Uₙ)) : ComplexImageL2) =ᵐ[volume]
      fun ξ : Plane ↦ (𝓕 (complexifyL2 u) : ComplexImageL2) ξ +
        (𝓕 (complexifyL2 Uₙ) : ComplexImageL2) ξ := by
    rw [complexifyL2_add, fourier_lp_add]; exact Lp.coeFn_add _ _
  filter_upwards [hk_add, hu_add] with ξ h1 h2
  rw [h1, h2]
  have ha_nn : 0 ≤ lamₙ * besselWeight ξ ^ r :=
    mul_nonneg hlam (Real.rpow_nonneg (besselWeight_pos ξ).le r)
  have hb_nn : 0 ≤ muₙ * besselWeight ξ ^ s :=
    mul_nonneg hmu (Real.rpow_nonneg (besselWeight_pos ξ).le s)
  simp only [pointwiseObj_def, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← mul_assoc, ← ENNReal.ofReal_mul hlam, ← ENNReal.ofReal_mul hmu,
    ← ENNReal.ofReal_mul ha_nn, ← ENNReal.ofReal_mul hb_nn]
  rw [← ENNReal.ofReal_add (mul_nonneg ha_nn (sq_nonneg _)) (mul_nonneg hb_nn (sq_nonneg _)),
    ← ENNReal.ofReal_add (sq_nonneg _)
      (add_nonneg (mul_nonneg ha_nn (sq_nonneg _)) (mul_nonneg hb_nn (sq_nonneg _))),
    mul_comm ((𝓕 (complexifyL2 k) : ComplexImageL2) ξ + (𝓕 (complexifyL2 Kₙ) : ComplexImageL2) ξ)]
  congr 1; ring

/-! ### 3. Initial Burger–Scherzer minimizers and PSD kernel for band-limited images -/

/-- Frequency-domain Burger–Scherzer initial image formula (`eq:choice_u_BurSch`). -/
def sobolevBurgerScherzerUHat (r s lam₀ mu₀ : ℝ) (ψ fHat : Plane → ℂ) (ξ : Plane) : ℂ :=
  burgerScherzerU (lam₀ * besselWeight ξ ^ r) (mu₀ * besselWeight ξ ^ s) (ψ ξ) (fHat ξ)
/-- Frequency-domain Burger–Scherzer initial kernel formula (`eq:choice_k_BurSch`). -/
def sobolevBurgerScherzerKHat (r s lam₀ mu₀ : ℝ) (ψ fHat : Plane → ℂ) (ξ : Plane) : ℂ :=
  burgerScherzerK (lam₀ * besselWeight ξ ^ r) (mu₀ * besselWeight ξ ^ s) (ψ ξ) (fHat ξ)

theorem sobolevBurgerScherzerUHat_def (r s lam₀ mu₀ : ℝ) (ψ fHat : Plane → ℂ) (ξ : Plane) :
    sobolevBurgerScherzerUHat r s lam₀ mu₀ ψ fHat ξ =
      burgerScherzerU (lam₀ * besselWeight ξ ^ r) (mu₀ * besselWeight ξ ^ s)
        (ψ ξ) (fHat ξ) := by rfl
theorem sobolevBurgerScherzerKHat_def (r s lam₀ mu₀ : ℝ) (ψ fHat : Plane → ℂ) (ξ : Plane) :
    sobolevBurgerScherzerKHat r s lam₀ mu₀ ψ fHat ξ =
      burgerScherzerK (lam₀ * besselWeight ξ ^ r) (mu₀ * besselWeight ξ ^ s)
        (ψ ξ) (fHat ξ) := by rfl
@[simp, grind =]
theorem sobolevBurgerScherzerUHat_apply (r s lam₀ mu₀ : ℝ) (ψ fHat : Plane → ℂ) (ξ : Plane) :
    sobolevBurgerScherzerUHat r s lam₀ mu₀ ψ fHat ξ =
      burgerScherzerU (lam₀ * besselWeight ξ ^ r) (mu₀ * besselWeight ξ ^ s)
        (ψ ξ) (fHat ξ) := by rfl
@[simp, grind =]
theorem sobolevBurgerScherzerKHat_apply (r s lam₀ mu₀ : ℝ) (ψ fHat : Plane → ℂ) (ξ : Plane) :
    sobolevBurgerScherzerKHat r s lam₀ mu₀ ψ fHat ξ =
      burgerScherzerK (lam₀ * besselWeight ξ ^ r) (mu₀ * besselWeight ξ ^ s)
        (ψ ξ) (fHat ξ) := by rfl

private theorem realPart_fourierInv_fourier_ae {g : Plane → ℂ} (hg_lp : MemLp g 2 volume)
    (hg_herm : ∀ x, g x = star (g (-x))) :
    ⇑(𝓕 (complexifyL2 (realPartL2 (𝓕⁻ (hg_lp.toLp g)))) : ComplexImageL2) =ᵐ[volume] g := by
  have him : ∀ᵐ x ∂volume, ((𝓕⁻ (hg_lp.toLp g) : ComplexImageL2) x).im = 0 := by
    rw [fourierInv_ae_im_eq_zero_iff]
    have hneg := (Measure.measurePreserving_neg (volume : Measure Plane)).quasiMeasurePreserving
    filter_upwards [hg_lp.coeFn_toLp, hneg.ae_eq_comp hg_lp.coeFn_toLp] with ξ h1 h2
    dsimp only [Function.comp_def] at h2; rw [h1, h2]; exact hg_herm ξ
  rw [complexifyL2_realPartL2_of_ae_im_eq_zero him, fourier_fourierInv_lp]; exact hg_lp.coeFn_toLp

private theorem fourierInv_toLp_ae_eq {g : Plane → ℂ} (hg_lp : MemLp g 2 volume)
    (hg_int : Integrable g volume) : ⇑(𝓕⁻ (hg_lp.toLp g) : ComplexImageL2) =ᵐ[volume] 𝓕⁻ g := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure Plane)).quasiMeasurePreserving
  rw [fourierInv_eq_reflectL2_fourier]
  filter_upwards [coeFn_reflectL2 (𝓕 (hg_lp.toLp g) : ComplexImageL2),
    hneg.ae_eq_comp (hg_int.coeFn_fourier_toLp hg_lp)] with x h1 h2
  dsimp only [Function.comp_def] at h2
  exact (h1.trans h2).trans (Real.fourierInv_eq_fourier_neg _ x).symm

private theorem integrable_of_memLp_two_of_support_subset_closedBall {g : Plane → ℂ} {R : ℝ}
    (hg_lp : MemLp g 2 volume) (hg_supp : ∀ x, x ∉ Metric.closedBall 0 R → g x = 0) :
    Integrable g volume := by
  have hfin : volume (Metric.closedBall (0 : Plane) R) < ⊤ :=
    (ProperSpace.isCompact_closedBall (0 : Plane) R).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Plane) R)) := ⟨by simp [hfin]⟩
  have hon : IntegrableOn g (Metric.closedBall 0 R) volume :=
    (hg_lp.restrict (Metric.closedBall 0 R)).integrable (by norm_num)
  rw [← integrable_indicator_iff Metric.isClosed_closedBall.measurableSet] at hon
  refine hon.congr (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : Plane) R <;> simp [hx, hg_supp x]

private theorem besselWeight_rpow_ge_on_closedBall (t R : ℝ) {x : Plane}
    (hx : x ∈ Metric.closedBall 0 R) : min 1 ((1 + max R 0 ^ 2) ^ t) ≤ besselWeight x ^ t := by
  have h1 : 1 ≤ besselWeight x := one_le_besselWeight x
  have h2 : besselWeight x ≤ 1 + max R 0 ^ 2 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx; rw [besselWeight_apply]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (hx.trans (le_max_left R 0)) 2]
  by_cases ht : 0 ≤ t
  · exact (min_le_left _ _).trans (Real.one_le_rpow h1 ht)
  · push Not at ht
    exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (besselWeight_pos x) h2 ht.le)

private theorem memLp_and_integrable_of_weighted_bound {g fHat : Plane → ℂ} {t w₀ R C : ℝ}
    (hw₀ : 0 < w₀) (hC : 0 ≤ C) (hg_meas : Measurable g) (hfHat_lp : MemLp fHat 2 volume)
    (hg_supp : ∀ x, x ∉ Metric.closedBall 0 R → g x = 0)
    (hbound : ∀ x ∈ Metric.closedBall (0 : Plane) R,
      (w₀ * besselWeight x ^ t) * ‖g x‖ ^ 2 ≤ C * ‖fHat x‖ ^ 2) :
    MemLp g 2 volume ∧ Integrable g volume := by
  set c := min 1 ((1 + max R 0 ^ 2) ^ t)
  have hc : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) t)
  have hden : 0 < w₀ * c := mul_pos hw₀ hc; set K := Real.sqrt (C / (w₀ * c))
  have hpt : ∀ x : Plane, ‖g x‖ ≤ K * ‖fHat x‖ := by
    intro x; by_cases hx : x ∈ Metric.closedBall (0 : Plane) R
    · have hw_ge : w₀ * c ≤ w₀ * besselWeight x ^ t :=
        mul_le_mul_of_nonneg_left (besselWeight_rpow_ge_on_closedBall t R hx) hw₀.le
      have h2 : (w₀ * c) * ‖g x‖ ^ 2 ≤ C * ‖fHat x‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right hw_ge (sq_nonneg _)).trans (hbound x hx)
      have hsq : ‖g x‖ ^ 2 ≤ (K * ‖fHat x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hC hden.le), div_mul_eq_mul_div, le_div_iff₀' hden]
        exact h2
      nlinarith [norm_nonneg (g x),
        mul_nonneg (Real.sqrt_nonneg (C / (w₀ * c))) (norm_nonneg (fHat x))]
    · rw [hg_supp x hx, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg (C / (w₀ * c))) (norm_nonneg (fHat x))
  have hg_lp : MemLp g 2 volume :=
    (hfHat_lp.norm.const_mul K).mono' hg_meas.aestronglyMeasurable
      (.of_forall fun x ↦ by simpa [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hpt x)
  exact ⟨hg_lp, integrable_of_memLp_two_of_support_subset_closedBall hg_lp hg_supp⟩

/-- Band-limitedness and $L^1 \cap L^2$ membership of `sobolevBurgerScherzerUHat` and
`sobolevBurgerScherzerKHat`. -/
theorem memLp_and_integrable_sobolevBurgerScherzerHat {r s lam₀ mu₀ R : ℝ}
    (hlam₀ : 0 < lam₀) (hmu₀ : 0 < mu₀) {ψ fHat : Plane → ℂ}
    (hψ_meas : Measurable ψ) (hfHat_meas : Measurable fHat) (hfHat_lp : MemLp fHat 2 volume)
    (hfHat_supp : ∀ x, x ∉ Metric.closedBall 0 R → fHat x = 0) :
    MemLp (sobolevBurgerScherzerUHat r s lam₀ mu₀ ψ fHat) 2 volume ∧
      Integrable (sobolevBurgerScherzerUHat r s lam₀ mu₀ ψ fHat) volume ∧
      MemLp (sobolevBurgerScherzerKHat r s lam₀ mu₀ ψ fHat) 2 volume ∧
      Integrable (sobolevBurgerScherzerKHat r s lam₀ mu₀ ψ fHat) volume := by
  have ha_m : Measurable fun ξ : Plane ↦ lam₀ * besselWeight ξ ^ r :=
    measurable_const.mul (measurable_besselWeight.pow_const r)
  have hb_m : Measurable fun ξ : Plane ↦ mu₀ * besselWeight ξ ^ s :=
    measurable_const.mul (measurable_besselWeight.pow_const s)
  have hmeas_u : Measurable (sobolevBurgerScherzerUHat r s lam₀ mu₀ ψ fHat) := by
    have heq : sobolevBurgerScherzerUHat r s lam₀ mu₀ ψ fHat = fun ξ : Plane ↦
        complexSgn (star (ψ ξ) * fHat ξ) *
          (Real.sqrt (posPart (Real.sqrt ((mu₀ * besselWeight ξ ^ s) /
            (lam₀ * besselWeight ξ ^ r)) * ‖fHat ξ‖ - mu₀ * besselWeight ξ ^ s)) : ℂ) :=
      funext fun ξ ↦ burgerScherzerU_def _ _ _ _
    rw [heq]; exact (measurable_complexSgn.comp
      ((continuous_star.measurable.comp hψ_meas).mul hfHat_meas)).mul
      (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
        (measurable_posPart.comp (((Real.continuous_sqrt.measurable.comp (hb_m.div ha_m)).mul
          (continuous_norm.measurable.comp hfHat_meas)).sub hb_m))))
  have hmeas_k : Measurable (sobolevBurgerScherzerKHat r s lam₀ mu₀ ψ fHat) := by
    have heq : sobolevBurgerScherzerKHat r s lam₀ mu₀ ψ fHat = fun ξ : Plane ↦
        complexSgn (ψ ξ) * (Real.sqrt (posPart (Real.sqrt ((lam₀ * besselWeight ξ ^ r) /
            (mu₀ * besselWeight ξ ^ s)) * ‖fHat ξ‖ - lam₀ * besselWeight ξ ^ r)) : ℂ) :=
      funext fun ξ ↦ burgerScherzerK_def _ _ _ _
    rw [heq]; exact (measurable_complexSgn.comp hψ_meas).mul
      (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
        (measurable_posPart.comp (((Real.continuous_sqrt.measurable.comp (ha_m.div hb_m)).mul
          (continuous_norm.measurable.comp hfHat_meas)).sub ha_m))))
  have hsupp_u : ∀ x, x ∉ Metric.closedBall 0 R →
      sobolevBurgerScherzerUHat r s lam₀ mu₀ ψ fHat x = 0 := fun x hx ↦ by
    simp [sobolevBurgerScherzerUHat_apply, burgerScherzerU_def, hfHat_supp x hx]
  have hsupp_k : ∀ x, x ∉ Metric.closedBall 0 R →
      sobolevBurgerScherzerKHat r s lam₀ mu₀ ψ fHat x = 0 := fun x hx ↦ by
    have ha_pos : 0 < lam₀ * besselWeight x ^ r :=
      mul_pos hlam₀ (Real.rpow_pos_of_pos (besselWeight_pos x) r)
    simp only [sobolevBurgerScherzerKHat_apply, burgerScherzerK_def, hfHat_supp x hx,
      norm_zero, mul_zero, zero_sub]
    rw [posPart_of_nonpos (Left.neg_nonpos_iff.mpr ha_pos.le),
      Real.sqrt_zero, Complex.ofReal_zero, mul_zero]
  have hopt_bound : ∀ ξ : Plane,
      (lam₀ * besselWeight ξ ^ r) * ‖sobolevBurgerScherzerUHat r s lam₀ mu₀ ψ fHat ξ‖ ^ 2 ≤
        1 * ‖fHat ξ‖ ^ 2 ∧
      (mu₀ * besselWeight ξ ^ s) * ‖sobolevBurgerScherzerKHat r s lam₀ mu₀ ψ fHat ξ‖ ^ 2 ≤
        1 * ‖fHat ξ‖ ^ 2 := by
    intro ξ
    set a₀ := lam₀ * besselWeight ξ ^ r; set b₀ := mu₀ * besselWeight ξ ^ s
    have ha₀ : 0 < a₀ := mul_pos hlam₀ (Real.rpow_pos_of_pos (besselWeight_pos ξ) r)
    have hb₀ : 0 < b₀ := mul_pos hmu₀ (Real.rpow_pos_of_pos (besselWeight_pos ξ) s)
    have hmin := (isPointwiseMin_def _ _ _ _ _ _ _).mp
      (isPointwiseMin_burgerScherzer ha₀ hb₀ one_ne_zero (fHat ξ)) 0 0
    simp only [pointwiseObj_def, add_zero, zero_sub, norm_neg, norm_zero, mul_zero] at hmin
    have hu_norm : ‖sobolevBurgerScherzerUHat r s lam₀ mu₀ ψ fHat ξ‖ ≤
        ‖burgerScherzerU a₀ b₀ 1 (fHat ξ)‖ := by
      by_cases hz : fHat ξ = 0
      · simp [sobolevBurgerScherzerUHat_apply, burgerScherzerU_def, hz]
      · simp only [sobolevBurgerScherzerUHat_apply, burgerScherzerU_def, norm_mul,
          Complex.norm_real]
        exact mul_le_mul_of_nonneg_right
          ((norm_complexSgn_le_one _).trans_eq (by simp [hz])) (abs_nonneg _)
    have hk_norm : ‖sobolevBurgerScherzerKHat r s lam₀ mu₀ ψ fHat ξ‖ ≤
        ‖burgerScherzerK a₀ b₀ 1 (fHat ξ)‖ := by
      simp only [sobolevBurgerScherzerKHat_apply, burgerScherzerK_def, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right
        ((norm_complexSgn_le_one _).trans_eq (by simp)) (abs_nonneg _)
    have hu2 := pow_le_pow_left₀ (norm_nonneg _) hu_norm 2
    have hk2 := pow_le_pow_left₀ (norm_nonneg _) hk_norm 2
    refine ⟨(mul_le_mul_of_nonneg_left hu2 ha₀.le).trans ?_,
      (mul_le_mul_of_nonneg_left hk2 hb₀.le).trans ?_⟩
    · nlinarith [sq_nonneg ‖burgerScherzerU a₀ b₀ 1 (fHat ξ) *
        burgerScherzerK a₀ b₀ 1 (fHat ξ) - fHat ξ‖,
        mul_nonneg hb₀.le (sq_nonneg ‖burgerScherzerK a₀ b₀ 1 (fHat ξ)‖)]
    · nlinarith [sq_nonneg ‖burgerScherzerU a₀ b₀ 1 (fHat ξ) *
        burgerScherzerK a₀ b₀ 1 (fHat ξ) - fHat ξ‖,
        mul_nonneg ha₀.le (sq_nonneg ‖burgerScherzerU a₀ b₀ 1 (fHat ξ)‖)]
  obtain ⟨hu_lp, hu_int⟩ := memLp_and_integrable_of_weighted_bound hlam₀ zero_le_one
    hmeas_u hfHat_lp hsupp_u fun ξ _ ↦ (hopt_bound ξ).1
  obtain ⟨hk_lp, hk_int⟩ := memLp_and_integrable_of_weighted_bound hmu₀ zero_le_one
    hmeas_k hfHat_lp hsupp_k fun ξ _ ↦ (hopt_bound ξ).2
  exact ⟨hu_lp, hu_int, hk_lp, hk_int⟩

/-- Hermitian symmetry of `sobolevBurgerScherzerUHat` and `sobolevBurgerScherzerKHat` when
$\psi(\xi) = \overline{\psi(-\xi)}$ and $\hat f(\xi) = \overline{\hat f(-\xi)}$. -/
theorem sobolevBurgerScherzerHat_hermitianSymm (r s lam₀ mu₀ : ℝ) {ψ fHat : Plane → ℂ}
    (hψ : ∀ ξ, ψ ξ = star (ψ (-ξ))) (hfHat : ∀ ξ, fHat ξ = star (fHat (-ξ))) (ξ : Plane) :
    sobolevBurgerScherzerUHat r s lam₀ mu₀ ψ fHat ξ =
      star (sobolevBurgerScherzerUHat r s lam₀ mu₀ ψ fHat (-ξ)) ∧
    sobolevBurgerScherzerKHat r s lam₀ mu₀ ψ fHat ξ =
      star (sobolevBurgerScherzerKHat r s lam₀ mu₀ ψ fHat (-ξ)) := by
  have hnorm_f : ‖fHat (-ξ)‖ = ‖fHat ξ‖ := by conv_rhs => rw [hfHat ξ]; simp
  refine ⟨?_, ?_⟩
  · simp only [sobolevBurgerScherzerUHat_apply, burgerScherzerU_def, besselWeight_neg,
      hnorm_f, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [mul_comm, ← RCLike.star_def, ← complexSgn_conj]
    congr 2; rw [star_mul, star_star, hψ ξ, hfHat ξ, star_star, mul_comm]
  · simp only [sobolevBurgerScherzerKHat_apply, burgerScherzerK_def, besselWeight_neg,
      hnorm_f, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [mul_comm, ← RCLike.star_def, ← complexSgn_conj, hψ ξ]

/-- Spatial-domain initial Burger–Scherzer image $U_0 \in L^2(\mathbb{R}^2)$ for $\psi = 1$. -/
def sobolevBurgerScherzerU (r s : ℝ) {lam₀ mu₀ R : ℝ} (hlam₀ : 0 < lam₀) (hmu₀ : 0 < mu₀)
    {fHat : Plane → ℂ} (hfHat_meas : Measurable fHat) (hfHat_lp : MemLp fHat 2 volume)
    (hfHat_supp : ∀ x, x ∉ Metric.closedBall 0 R → fHat x = 0) : ImageL2 :=
  realPartL2 (𝓕⁻ ((memLp_and_integrable_sobolevBurgerScherzerHat (r := r) (s := s)
    hlam₀ hmu₀ measurable_const hfHat_meas hfHat_lp hfHat_supp).1.toLp
    (sobolevBurgerScherzerUHat r s lam₀ mu₀ 1 fHat)))

/-- Spatial-domain initial Burger–Scherzer kernel $K_0 \in L^2(\mathbb{R}^2)$ for $\psi = 1$. -/
def sobolevBurgerScherzerK (r s : ℝ) {lam₀ mu₀ R : ℝ} (hlam₀ : 0 < lam₀) (hmu₀ : 0 < mu₀)
    {fHat : Plane → ℂ} (hfHat_meas : Measurable fHat) (hfHat_lp : MemLp fHat 2 volume)
    (hfHat_supp : ∀ x, x ∉ Metric.closedBall 0 R → fHat x = 0) : ImageL2 :=
  realPartL2 (𝓕⁻ ((memLp_and_integrable_sobolevBurgerScherzerHat (r := r) (s := s)
    hlam₀ hmu₀ measurable_const hfHat_meas hfHat_lp hfHat_supp).2.2.1.toLp
    (sobolevBurgerScherzerKHat r s lam₀ mu₀ 1 fHat)))

/-- Continuous complex-valued inverse-Fourier representative of $K_0$ for $\psi = 1$. -/
def sobolevBurgerScherzerKCont (r s lam₀ mu₀ : ℝ) (fHat : Plane → ℂ) : Plane → ℂ :=
  𝓕⁻ (sobolevBurgerScherzerKHat r s lam₀ mu₀ 1 fHat)

theorem fourier_sobolevBurgerScherzer_ae (r s : ℝ) {lam₀ mu₀ R : ℝ}
    (hlam₀ : 0 < lam₀) (hmu₀ : 0 < mu₀) {fHat : Plane → ℂ}
    (hfHat_meas : Measurable fHat) (hfHat_lp : MemLp fHat 2 volume)
    (hfHat_herm : ∀ x, fHat x = star (fHat (-x)))
    (hfHat_supp : ∀ x, x ∉ Metric.closedBall 0 R → fHat x = 0) :
    ⇑(𝓕 (complexifyL2 (sobolevBurgerScherzerU r s hlam₀ hmu₀ hfHat_meas hfHat_lp hfHat_supp)) :
        ComplexImageL2) =ᵐ[volume] sobolevBurgerScherzerUHat r s lam₀ mu₀ 1 fHat ∧
    ⇑(𝓕 (complexifyL2 (sobolevBurgerScherzerK r s hlam₀ hmu₀ hfHat_meas hfHat_lp hfHat_supp)) :
        ComplexImageL2) =ᵐ[volume] sobolevBurgerScherzerKHat r s lam₀ mu₀ 1 fHat := by
  have hmem := memLp_and_integrable_sobolevBurgerScherzerHat (r := r) (s := s)
    (ψ := 1) hlam₀ hmu₀ measurable_const hfHat_meas hfHat_lp hfHat_supp
  have hsymm := sobolevBurgerScherzerHat_hermitianSymm r s lam₀ mu₀
    (ψ := (1 : Plane → ℂ)) (fun _ ↦ by simp) hfHat_herm
  exact ⟨realPart_fourierInv_fourier_ae hmem.1 fun ξ ↦ (hsymm ξ).1,
    realPart_fourierInv_fourier_ae hmem.2.2.1 fun ξ ↦ (hsymm ξ).2⟩

/-- Global optimality of `(sobolevBurgerScherzerU, sobolevBurgerScherzerK)` for the initial
Sobolev MHDM problem (`eq:H^r-H^k_initial`) over all $(u, k) \in L^2(\mathbb{R}^2)^2$. -/
theorem isMHDMInitialMin_sobolevBurgerScherzer (r s : ℝ) {lam₀ mu₀ R : ℝ}
    (hlam₀ : 0 < lam₀) (hmu₀ : 0 < mu₀) {f : ImageL2} {fHat : Plane → ℂ}
    (hfHat_meas : Measurable fHat)
    (hfHat_eq : ⇑(𝓕 (complexifyL2 f) : ComplexImageL2) =ᵐ[volume] fHat)
    (hfHat_herm : ∀ x, fHat x = star (fHat (-x)))
    (hfHat_supp : ∀ x, x ∉ Metric.closedBall 0 R → fHat x = 0) :
    IsMHDMInitialMin unconstrainedFidelity (besselSobolevNormSq r) (besselSobolevNormSq s)
      lam₀ mu₀ (f : Plane → ℝ) (sobolevBurgerScherzerU r s hlam₀ hmu₀ hfHat_meas
        ((Lp.memLp (𝓕 (complexifyL2 f) : ComplexImageL2)).ae_eq hfHat_eq) hfHat_supp)
      (sobolevBurgerScherzerK r s hlam₀ hmu₀ hfHat_meas
        ((Lp.memLp (𝓕 (complexifyL2 f) : ComplexImageL2)).ae_eq hfHat_eq) hfHat_supp) := by
  have hfHat_lp := (Lp.memLp (𝓕 (complexifyL2 f) : ComplexImageL2)).ae_eq hfHat_eq
  have hF0 := fourier_sobolevBurgerScherzer_ae r s hlam₀ hmu₀ hfHat_meas hfHat_lp
    hfHat_herm hfHat_supp
  rw [isMHDMInitialMin_iff]; intro u' k'; rw [← mhdmStepObj_zero, ← mhdmStepObj_zero,
    mhdmStepObj_eq_fourier_lintegral hlam₀.le hmu₀.le,
    mhdmStepObj_eq_fourier_lintegral hlam₀.le hmu₀.le]
  refine lintegral_mono_ae ?_
  filter_upwards [hfHat_eq, hF0.1, hF0.2,
    Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with ξ hfz hFu0 hFk0 h0
  rw [hfz, hFu0, hFk0, complexifyL2_zero, fourier_lp_zero, h0, Pi.zero_apply]
  apply ENNReal.ofReal_le_ofReal; exact (isPointwiseMin_def _ _ _ _ _ _ _).mp
    (isPointwiseMin_burgerScherzer (mul_pos hlam₀ (Real.rpow_pos_of_pos (besselWeight_pos ξ) r))
      (mul_pos hmu₀ (Real.rpow_pos_of_pos (besselWeight_pos ξ) s)) one_ne_zero (fHat ξ)) _ _

/-- Positive semi-definiteness, continuity, realness, evenness, and origin-peak property of
`sobolevBurgerScherzerKCont` (Lemma 3.3 and Corollary 3.4 applied to $K_0$). -/
theorem isPosSemidefFun_sobolevBurgerScherzerKCont (r s : ℝ) {lam₀ mu₀ R : ℝ}
    (hlam₀ : 0 < lam₀) (hmu₀ : 0 < mu₀) {fHat : Plane → ℂ}
    (hfHat_meas : Measurable fHat) (hfHat_lp : MemLp fHat 2 volume)
    (hfHat_herm : ∀ x, fHat x = star (fHat (-x)))
    (hfHat_supp : ∀ x, x ∉ Metric.closedBall 0 R → fHat x = 0) :
    Continuous (sobolevBurgerScherzerKCont r s lam₀ mu₀ fHat) ∧
      IsPosSemidefFun (sobolevBurgerScherzerKCont r s lam₀ mu₀ fHat) ∧
      (∀ x, (sobolevBurgerScherzerKCont r s lam₀ mu₀ fHat x).im = 0) ∧
      Function.Even (sobolevBurgerScherzerKCont r s lam₀ mu₀ fHat) ∧
      IsMaxOn (fun x ↦ (sobolevBurgerScherzerKCont r s lam₀ mu₀ fHat x).re) Set.univ 0 ∧
      ((sobolevBurgerScherzerK r s hlam₀ hmu₀ hfHat_meas hfHat_lp hfHat_supp : Plane → ℝ)
        =ᵐ[volume] fun x ↦ (sobolevBurgerScherzerKCont r s lam₀ mu₀ fHat x).re) := by
  have hmem := memLp_and_integrable_sobolevBurgerScherzerHat (r := r) (s := s)
    (ψ := 1) hlam₀ hmu₀ measurable_const hfHat_meas hfHat_lp hfHat_supp
  have hnonneg : ∀ᵐ ξ ∂volume, (sobolevBurgerScherzerKHat r s lam₀ mu₀ 1 fHat ξ).im = 0 ∧
        0 ≤ (sobolevBurgerScherzerKHat r s lam₀ mu₀ 1 fHat ξ).re := .of_forall fun ξ ↦ by
      simp only [sobolevBurgerScherzerKHat_apply]
      exact ⟨burgerScherzerK_one_im _ _ _, burgerScherzerK_one_re_nonneg _ _ _⟩
  have heven : ∀ᵐ ξ ∂volume, sobolevBurgerScherzerKHat r s lam₀ mu₀ 1 fHat (-ξ) =
        sobolevBurgerScherzerKHat r s lam₀ mu₀ 1 fHat ξ := .of_forall fun ξ ↦ by
      have hnorm : ‖fHat (-ξ)‖ = ‖fHat ξ‖ := by conv_rhs => rw [hfHat_herm ξ]; simp
      simp [sobolevBurgerScherzerKHat_apply, burgerScherzerK_def, hnorm]
  obtain ⟨hcont, hpsd, him, heven_k, -⟩ :=
    fourierInv_real_even_and_isPosSemidefFun_of_ae_nonneg_even hmem.2.2.2 hnonneg heven
  have hae_k :
      ((sobolevBurgerScherzerK r s hlam₀ hmu₀ hfHat_meas hfHat_lp hfHat_supp : Plane → ℝ))
        =ᵐ[volume] fun x ↦ (sobolevBurgerScherzerKCont r s lam₀ mu₀ fHat x).re := by
    rw [sobolevBurgerScherzerK, sobolevBurgerScherzerKCont]
    filter_upwards [coeFn_realPartL2 _, fourierInv_toLp_ae_eq hmem.2.2.1 hmem.2.2.2] with x h1 h2
    rw [h1, h2]
  exact ⟨hcont, hpsd, him, heven_k, hpsd.isMaxOn_re_zero_of_im_eq_zero him, hae_k⟩

end Papers.arxiv_2409_08734
end
end
