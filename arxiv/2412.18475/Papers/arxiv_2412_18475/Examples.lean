module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikhil Manoj, G. D. Veerappa Gowda, and Sudarshan Kumar K., "A positivity-preserving second-order
scheme for multi-dimensional systems of non-local conservation laws", arXiv:2412.18475v2
(2024-12-24), https://arxiv.org/abs/2412.18475v2. Original paper copyright (c) 2024 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_18475.LInftyStability

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Concrete Nonlocal Models, Radial Spline Kernels, and Joint Stability Instantiation

Concrete analytical convolution kernels, discontinuous multi-region initial density profiles,
nonlocal Keyfitz–Kranzer conservation law fluxes, CFL parameter verifications from Section 7 of
`arXiv:2412.18475v2`, and a joint intended-domain non-vacuity instantiation of Theorem 5.1,
Corollary 5.1, and Theorem 6.1 on a genuinely spatially inhomogeneous, cross-species nonlocally
coupled $2 \times 2$ two-dimensional conservation law system.

## Main declarations

- `Papers.arxiv_2412_18475.unnormRadialCubicKernel`, `radialCubicKernel`,
  `contDiff_unnormRadialCubicKernel`, `integrable_unnormRadialCubicKernel`,
  `integral_unnormRadialCubicKernel_pos`, `radialCubicKernel_nonneg`,
  `radialCubicKernel_le_origin`, `radialCubicKernel_anti_radius`,
  `radialCubicKernel_eq_zero_of_outside_disk`, `integral_radialCubicKernel_eq_one`: compactly
  supported $C^2(\mathbb{R}^2)$ radial cubic spline kernel $\mu$ with unit $L^1$ mass, radial
  monotonicity, and global maximum at the origin.
- `Papers.arxiv_2412_18475.diagKernelMatrix`, `kernelReg_diagKernelMatrix`,
  `kernelDxNorm_diagKernelMatrix_pos`, `kernelDyNorm_diagKernelMatrix_pos`: $2 \times 2$ diagonal
  convolution kernel matrix $\boldsymbol{\eta} = \boldsymbol{\nu} = \mathrm{diag}(\mu, \mu)$
  satisfying Hypothesis **(H2)** (`KernelReg`) with strictly positive spatial derivative norms.
- `Papers.arxiv_2412_18475.crowdInitialDensity`,
  `initialDensityReg_crowdInitialDensity`, `densityVecL1Norm_crowdInitialDensity_pos`,
  `kkInitialDensity`, `initialDensityReg_kkInitialDensity`, `densityVecL1Norm_kkInitialDensity_pos`,
  `densityVecLInftyNorm_kkInitialDensity_pos`: concrete piecewise-constant initial densities in
  $L^1 \cap L^\infty(\mathbb{R}^2; \mathbb{R}_+^N)$ with strictly positive $L^1$ and $L^\infty$
  norms.
- `Papers.arxiv_2412_18475.cfl2D_crowd_paper_params`, `kkFluxF`, `kkFluxG`,
  `nonlocalFluxReg_kkFlux`, `fluxDerivRhoNorm_kkFluxF_le_one`, `fluxDerivRhoNorm_kkFluxG_le_one`,
  `cfl2D_kkFlux_paper_params`: CFL parameter verification for $\Delta t = 0.026\,\Delta x$ under
  $\|\partial_\rho f^k\|, \|\partial_\rho g^k\| \le 2$, and nonlocal Keyfitz–Kranzer flux pair
  satisfying Hypothesis **(H0)**, $\|\partial_\rho f^k\|_{L^\infty},
  \|\partial_\rho g^k\|_{L^\infty} \le 1$, and $\Delta t = 0.05\,\Delta x$ under
  $\theta = 0.5$, $\alpha = \beta = 1/6$.
- `Papers.arxiv_2412_18475.coupledNonlocalFluxF`, `coupledNonlocalFluxG`,
  `nonlocalFluxReg_coupledNonlocalFlux`, `nonlocalFluxGrowth_coupledNonlocalFlux`,
  `partialX_coupledNonlocalFluxF_ne_zero`, `gradA_coupledNonlocalFluxF_ne_zero`,
  `cfl2D_coupledNonlocalFlux`, `coupledNonlocalSystem_positivity_l1_linfty_stability`: spatially
  inhomogeneous, cross-species nonlocally coupled $2 \times 2$ conservation law instantiating
  Hypotheses **(H0)**–**(H2)**, `CFL2D`, Theorem 5.1, Corollary 5.1, and Theorem 6.1 simultaneously.

## Source correspondence

- `final.tex` (`arXiv:2412.18475v2`):
  - Section 7 (`\label{section:numericalexp}`, line 812): $\theta = 0.5$, $\alpha = \beta = 1/6$.
  - Section 7, Example 1 (`\label{ex-cm1}`, `\eqref{eq:kern_crowd}`, `\eqref{eq:ic}`,
    lines 830–845): `unnormRadialCubicKernel`, `radialCubicKernel`, `radialCubicKernel_anti_radius`,
    `crowdInitialDensity`, `cfl2D_crowd_paper_params`.
  - Section 7, Example 3 (`\label{ex-kf1}`, `\eqref{eq:kksystem}`, `\eqref{eq:ic_kk}`,
    lines 1141–1186): `diagKernelMatrix`, `kkInitialDensity`, `kkFluxF`, `kkFluxG`,
    `fluxDerivRhoNorm_kkFluxF_le_one`, `fluxDerivRhoNorm_kkFluxG_le_one`,
    `cfl2D_kkFlux_paper_params`.
  - Joint instantiation of Theorem 5.1, Corollary 5.1, and Theorem 6.1:
    `coupledNonlocalSystem_positivity_l1_linfty_stability`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2412_18475

open MeasureTheory Set NumericalAnalysis.FiniteVolume

/-! ### 1. Radial Cubic Spline Convolution Kernel and Diagonal Kernel Matrix -/

section RadialCubicKernel

private lemma hasDerivAt_max_zero_pow {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ n) ((n : ℝ) * (max 0 s) ^ (n - 1)) s := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n - 1 ≠ 0 := by omega
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun t : ℝ ↦ (max 0 t) ^ n) =ᶠ[nhds s] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      rw [max_eq_left ht.le, zero_pow hn0]
    rw [max_eq_left hs.le, zero_pow hn1, mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, zero_pow hn1, mul_zero, hasDerivAt_iff_tendsto]
    have hlim : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (n - 1)) (nhds 0) (nhds 0) := by
      have hc : Continuous (fun t : ℝ ↦ |t| ^ (n - 1)) := continuous_abs.pow (n - 1)
      have htend := hc.continuousAt (x := (0 : ℝ)) |>.tendsto
      rwa [abs_zero, zero_pow hn1] at htend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ by positivity) fun t ↦ ?_
    simp only [sub_zero, max_self, zero_pow hn0, smul_zero, Real.norm_eq_abs]
    by_cases ht : t = 0
    · simp [ht, zero_pow hn0, zero_pow hn1]
    · have hpos : 0 < |t| := abs_pos.mpr ht
      have habs : |(max 0 t) ^ n| ≤ |t| ^ n := by
        rw [abs_of_nonneg (pow_nonneg (le_max_left 0 t) n)]
        exact pow_le_pow_left₀ (le_max_left 0 t) (max_le (abs_nonneg t) (le_abs_self t)) n
      have hpow_eq : |t| ^ n = |t| * |t| ^ (n - 1) := by
        conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
      calc |t|⁻¹ * |(max 0 t) ^ n|
          ≤ |t|⁻¹ * |t| ^ n := mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hpos.le)
        _ = |t| ^ (n - 1) := by rw [hpow_eq, inv_mul_cancel_left₀ hpos.ne']
  · have hev : (fun t : ℝ ↦ (max 0 t) ^ n) =ᶠ[nhds s] fun t ↦ t ^ n := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      rw [max_eq_right ht.le]
    rw [max_eq_right hs.le]
    exact (hasDerivAt_pow n s).congr_of_eventuallyEq hev

private lemma hasDerivAt_max_zero_cube (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ 3) (3 * (max 0 s) ^ 2) s :=
  (hasDerivAt_max_zero_pow (by decide : 2 ≤ 3) s).congr_deriv (by push_cast; ring)

private lemma contDiff_max_zero_cube : ContDiff ℝ 2 (fun s : ℝ ↦ (max 0 s) ^ 3) := by
  have hd2 : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ 3 * (max 0 t) ^ 2) (6 * max 0 s) s := fun s ↦
    ((hasDerivAt_max_zero_pow (by decide : 2 ≤ 2) s).const_mul 3).congr_deriv (by push_cast; ring)
  have hc1 : ContDiff ℝ 1 (fun s : ℝ ↦ 3 * (max 0 s) ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hd2 s).differentiableAt, ?_⟩
    rw [show deriv (fun s : ℝ ↦ 3 * (max 0 s) ^ 2) = fun s ↦ 6 * max 0 s from
      funext fun s ↦ (hd2 s).deriv]
    exact continuous_const.mul (continuous_const.max continuous_id)
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_max_zero_cube s).differentiableAt, by simp, ?_⟩
  rwa [show deriv (fun s : ℝ ↦ (max 0 s) ^ 3) = fun s ↦ 3 * (max 0 s) ^ 2 from
    funext fun s ↦ (hasDerivAt_max_zero_cube s).deriv]

private lemma memLp_top_of_continuous_vanishing_outside {E : Type*} [NormedAddCommGroup E]
    {u : ℝ × ℝ → E} (hc : Continuous u) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hvan : ∀ z, z ∉ K → u z = 0) : MemLp u ⊤ volume := by
  obtain ⟨z₀, _, hz₀⟩ := (hK.insert (0, 0)).exists_isMaxOn (Set.insert_nonempty (0, 0) K)
    hc.norm.continuousOn
  refine (memLp_top_const ‖u z₀‖).mono' hc.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ insert (0, 0) K
  · exact isMaxOn_iff.mp hz₀ z hz
  · rw [hvan z (fun h ↦ hz (Set.mem_insert_of_mem (0, 0) h)), norm_zero]
    exact norm_nonneg _

/-- Unnormalized radial cubic spline kernel $\tilde{\mu}(x, y) = (\max(0, r^2 - x^2 - y^2))^3$. -/
def unnormRadialCubicKernel (r : ℝ) (z : ℝ × ℝ) : ℝ :=
  (max 0 (r ^ 2 - z.1 ^ 2 - z.2 ^ 2)) ^ 3

theorem unnormRadialCubicKernel_def (r : ℝ) (z : ℝ × ℝ) :
    unnormRadialCubicKernel r z = (max 0 (r ^ 2 - z.1 ^ 2 - z.2 ^ 2)) ^ 3 := rfl

/-- Normalized radial cubic spline kernel
$\mu(x, y) = \bigl(\int_{\mathbb{R}^2} \tilde{\mu}(w)\,dw\bigr)^{-1} \tilde{\mu}(x, y)$. -/
def radialCubicKernel (r : ℝ) (z : ℝ × ℝ) : ℝ :=
  (∫ w : ℝ × ℝ, unnormRadialCubicKernel r w)⁻¹ * unnormRadialCubicKernel r z

theorem radialCubicKernel_def (r : ℝ) (z : ℝ × ℝ) :
    radialCubicKernel r z =
      (∫ w : ℝ × ℝ, unnormRadialCubicKernel r w)⁻¹ * unnormRadialCubicKernel r z := rfl

/-- Equivalence between `unnormRadialCubicKernel` and the closed-disk indicator formula
$(r^2 - x^2 - y^2)^3 \mathbf{1}_{\{x^2 + y^2 \le r^2\}}(x, y)$. -/
theorem unnormRadialCubicKernel_eq_indicator (r : ℝ) (z : ℝ × ℝ) :
    unnormRadialCubicKernel r z =
      Set.indicator {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2}
        (fun w ↦ (r ^ 2 - w.1 ^ 2 - w.2 ^ 2) ^ 3) z := by
  rw [unnormRadialCubicKernel_def, Set.indicator]
  split_ifs with hz
  · rw [max_eq_right (by linarith [Set.mem_ofPred_eq.mp hz])]
  · have hlt : r ^ 2 < z.1 ^ 2 + z.2 ^ 2 := not_le.mp (hz ∘ Set.mem_ofPred_eq.mpr)
    rw [max_eq_left (by linarith : r ^ 2 - z.1 ^ 2 - z.2 ^ 2 ≤ 0), zero_pow (by decide)]

/-- Nonnegativity of `unnormRadialCubicKernel` across $\mathbb{R}^2$. -/
theorem unnormRadialCubicKernel_nonneg (r : ℝ) (z : ℝ × ℝ) :
    0 ≤ unnormRadialCubicKernel r z :=
  pow_nonneg (le_max_left 0 _) 3

/-- Vanishing of `unnormRadialCubicKernel` outside the open disk of radius $|r|$. -/
theorem unnormRadialCubicKernel_eq_zero_of_outside_disk {r : ℝ} {z : ℝ × ℝ}
    (hz : r ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) : unnormRadialCubicKernel r z = 0 := by
  rw [unnormRadialCubicKernel_def, max_eq_left (by linarith), zero_pow (by decide)]

/-- Global $C^2(\mathbb{R}^2)$ smoothness of `unnormRadialCubicKernel`. -/
theorem contDiff_unnormRadialCubicKernel (r : ℝ) :
    ContDiff ℝ 2 (unnormRadialCubicKernel r) :=
  contDiff_max_zero_cube.comp
    ((contDiff_const.sub (contDiff_fst.pow 2)).sub (contDiff_snd.pow 2))

private lemma outside_disk_of_notMem_box {r : ℝ} (hr : 0 ≤ r) {z : ℝ × ℝ}
    (hz : z ∉ Icc (-r) r ×ˢ Icc (-r) r) : r ^ 2 < z.1 ^ 2 + z.2 ^ 2 := by
  by_contra! hle
  exact hz ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg z.2]) hr,
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg z.1]) hr⟩

/-- Integrability of `unnormRadialCubicKernel r` over $\mathbb{R}^2$ for $r > 0$. -/
theorem integrable_unnormRadialCubicKernel {r : ℝ} (hr : 0 < r) :
    Integrable (unnormRadialCubicKernel r) volume := by
  let K : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r
  have hK_vol : volume K < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hmaj : Integrable (K.indicator fun _ ↦ r ^ 6) volume :=
    (integrableOn_const (hs := hK_vol.ne)).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  refine hmaj.mono' (contDiff_unnormRadialCubicKernel r).continuous.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (unnormRadialCubicKernel_nonneg r z)]
  by_cases hz : z ∈ K
  · rw [Set.indicator_of_mem hz, unnormRadialCubicKernel_def]
    have hle : max 0 (r ^ 2 - z.1 ^ 2 - z.2 ^ 2) ≤ r ^ 2 :=
      max_le (sq_nonneg r) (by nlinarith [sq_nonneg z.1, sq_nonneg z.2])
    exact (pow_le_pow_left₀ (le_max_left 0 _) hle 3).trans_eq (by ring)
  · rw [Set.indicator_of_notMem hz]
    exact (unnormRadialCubicKernel_eq_zero_of_outside_disk
      (outside_disk_of_notMem_box hr.le hz).le).le

/-- Strict positivity of the total integral $\int_{\mathbb{R}^2} \tilde{\mu}(w)\,dw > 0$ for
$r > 0$. -/
theorem integral_unnormRadialCubicKernel_pos {r : ℝ} (hr : 0 < r) :
    0 < ∫ w : ℝ × ℝ, unnormRadialCubicKernel r w := by
  let S : Set (ℝ × ℝ) := Icc (-r / 2) (r / 2) ×ˢ Icc (-r / 2) (r / 2)
  have hS_vol : volume S = ENNReal.ofReal (r ^ 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      show r / 2 - -r / 2 = r by ring, ← ENNReal.ofReal_mul hr.le, sq]
  have hlow : ∀ z ∈ S, (r ^ 2 / 2) ^ 3 ≤ unnormRadialCubicKernel r z := fun z hz ↦ by
    have hdiff : r ^ 2 / 2 ≤ max 0 (r ^ 2 - z.1 ^ 2 - z.2 ^ 2) :=
      (by nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2] :
        r ^ 2 / 2 ≤ r ^ 2 - z.1 ^ 2 - z.2 ^ 2).trans (le_max_right 0 _)
    exact pow_le_pow_left₀ (by positivity) hdiff 3
  have hint_const : ∫ _ in S, (r ^ 2 / 2) ^ 3 = r ^ 2 * (r ^ 2 / 2) ^ 3 := by
    rw [setIntegral_const, Measure.real_def, hS_vol, ENNReal.toReal_ofReal (sq_nonneg r),
      smul_eq_mul]
  have hle1 := setIntegral_mono_on
    (integrableOn_const (hs := (hS_vol.trans_lt ENNReal.ofReal_lt_top).ne))
    (integrable_unnormRadialCubicKernel hr).integrableOn
    (measurableSet_Icc.prod measurableSet_Icc) hlow
  have hle2 : ∫ z in S, unnormRadialCubicKernel r z ≤ ∫ z, unnormRadialCubicKernel r z :=
    setIntegral_le_integral (integrable_unnormRadialCubicKernel hr)
      (.of_forall (unnormRadialCubicKernel_nonneg r))
  have hpos : 0 < r ^ 2 * (r ^ 2 / 2) ^ 3 := by positivity
  linarith

/-- Nonnegativity of the normalized radial cubic spline kernel `radialCubicKernel r` for $r > 0$. -/
theorem radialCubicKernel_nonneg {r : ℝ} (hr : 0 < r) (z : ℝ × ℝ) :
    0 ≤ radialCubicKernel r z :=
  mul_nonneg (inv_nonneg.mpr (integral_unnormRadialCubicKernel_pos hr).le)
    (unnormRadialCubicKernel_nonneg r z)

/-- Global maximum at the origin and strict positivity of `radialCubicKernel r (0, 0)` for $r > 0$.
-/
theorem radialCubicKernel_le_origin {r : ℝ} (hr : 0 < r) (z : ℝ × ℝ) :
    radialCubicKernel r z ≤ radialCubicKernel r (0, 0) ∧ 0 < radialCubicKernel r (0, 0) := by
  have hint_pos := integral_unnormRadialCubicKernel_pos hr
  have horig : unnormRadialCubicKernel r (0, 0) = r ^ 6 := by
    rw [unnormRadialCubicKernel_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      max_eq_right (sq_nonneg r)]
    ring
  refine ⟨?_, ?_⟩
  · rw [radialCubicKernel_def, radialCubicKernel_def, horig]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hint_pos.le)
    have hle : max 0 (r ^ 2 - z.1 ^ 2 - z.2 ^ 2) ≤ r ^ 2 :=
      max_le (sq_nonneg r) (by nlinarith [sq_nonneg z.1, sq_nonneg z.2])
    exact (pow_le_pow_left₀ (le_max_left 0 _) hle 3).trans_eq (by ring)
  · rw [radialCubicKernel_def, horig]
    exact mul_pos (inv_pos.mpr hint_pos) (by positivity)

/-- Radial monotonicity of `radialCubicKernel r` for $r > 0$: if $z_1^2 + z_2^2 \le w_1^2 + w_2^2$,
then $\mu(w) \le \mu(z)$. -/
theorem radialCubicKernel_anti_radius {r : ℝ} (hr : 0 < r) {z w : ℝ × ℝ}
    (hzw : z.1 ^ 2 + z.2 ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2) :
    radialCubicKernel r w ≤ radialCubicKernel r z := by
  rw [radialCubicKernel_def, radialCubicKernel_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (integral_unnormRadialCubicKernel_pos hr).le)
  exact pow_le_pow_left₀ (le_max_left 0 _)
    (max_le_max le_rfl (by linarith : r ^ 2 - w.1 ^ 2 - w.2 ^ 2 ≤ r ^ 2 - z.1 ^ 2 - z.2 ^ 2)) 3

/-- Vanishing of `radialCubicKernel r` outside the open disk $\{z : z_1^2 + z_2^2 < r^2\}$. -/
theorem radialCubicKernel_eq_zero_of_outside_disk {r : ℝ} {z : ℝ × ℝ}
    (hz : r ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) : radialCubicKernel r z = 0 := by
  rw [radialCubicKernel_def, unnormRadialCubicKernel_eq_zero_of_outside_disk hz, mul_zero]

/-- Unit $L^1(\mathbb{R}^2)$ normalization $\int_{\mathbb{R}^2} \mu(z)\,dz = 1$ for $r > 0$. -/
theorem integral_radialCubicKernel_eq_one {r : ℝ} (hr : 0 < r) :
    ∫ z : ℝ × ℝ, radialCubicKernel r z = 1 := by
  simp_rw [radialCubicKernel_def]
  rw [integral_const_mul, inv_mul_cancel₀ (integral_unnormRadialCubicKernel_pos hr).ne']

/-- Diagonal $2 \times 2$ convolution kernel matrix
$\boldsymbol{\eta} = \mathrm{diag}(\mu, \mu)$ built from `radialCubicKernel r`. -/
def diagKernelMatrix (r : ℝ) : Fin 2 → Fin 2 → ℝ × ℝ → ℝ :=
  fun q k z ↦ if q = k then radialCubicKernel r z else 0

theorem diagKernelMatrix_def (r : ℝ) (q k : Fin 2) (z : ℝ × ℝ) :
    diagKernelMatrix r q k z = if q = k then radialCubicKernel r z else 0 := rfl

private lemma contDiff_radialCubicKernel (r : ℝ) : ContDiff ℝ 2 (radialCubicKernel r) :=
  contDiff_const.mul (contDiff_unnormRadialCubicKernel r)

private lemma memLp_top_radialCubicKernel {r : ℝ} (hr : 0 < r) :
    MemLp (radialCubicKernel r) ⊤ volume ∧
      MemLp (fderiv ℝ (radialCubicKernel r)) ⊤ volume := by
  let K : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcd := contDiff_radialCubicKernel r
  refine ⟨memLp_top_of_continuous_vanishing_outside hcd.continuous hK fun z hz ↦
      radialCubicKernel_eq_zero_of_outside_disk (outside_disk_of_notMem_box hr.le hz).le,
    memLp_top_of_continuous_vanishing_outside (hcd.continuous_fderiv (by norm_num)) hK
      fun z hz ↦ ?_⟩
  have hev : radialCubicKernel r =ᶠ[nhds z] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact radialCubicKernel_eq_zero_of_outside_disk (outside_disk_of_notMem_box hr.le hw).le
  simpa using hev.fderiv_eq

/-- Regularity `KernelReg (diagKernelMatrix r) (diagKernelMatrix r)` for $r > 0$. -/
theorem kernelReg_diagKernelMatrix {r : ℝ} (hr : 0 < r) :
    KernelReg (diagKernelMatrix r) (diagKernelMatrix r) := by
  rw [kernelReg_def]
  obtain ⟨hm_u, hm_du⟩ := memLp_top_radialCubicKernel hr
  intro q k
  have hbranch : ContDiff ℝ 2 (diagKernelMatrix r q k) ∧
      MemLp (diagKernelMatrix r q k) ⊤ volume ∧
      MemLp (fderiv ℝ (diagKernelMatrix r q k)) ⊤ volume := by
    by_cases hqk : q = k
    · have heq : diagKernelMatrix r q k = radialCubicKernel r := by
        ext z; simp [diagKernelMatrix_def, hqk]
      rw [heq]
      exact ⟨contDiff_radialCubicKernel r, hm_u, hm_du⟩
    · have heq : diagKernelMatrix r q k = fun _ ↦ 0 := by
        ext z; simp [diagKernelMatrix_def, hqk]
      have hdf : fderiv ℝ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
        funext fun _ ↦ fderiv_const_apply (0 : ℝ)
      rw [heq]
      refine ⟨contDiff_const, MemLp.zero, ?_⟩
      rw [hdf]
      exact MemLp.zero
  exact ⟨hbranch.1, hbranch.2.1, hbranch.2.2, hbranch.1, hbranch.2.1, hbranch.2.2⟩

private lemma dir_deriv_norm_radialCubicKernel_pos {r : ℝ} (hr : 0 < r)
    (v z₀ : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (hγ_at : γ (r / 2) = z₀)
    (hγ_der : HasDerivAt γ v (r / 2))
    (hcomp : ∀ s : ℝ, radialCubicKernel r (γ s) =
      (∫ w : ℝ × ℝ, unnormRadialCubicKernel r w)⁻¹ * (max 0 (r ^ 2 - s ^ 2)) ^ 3) :
    0 < (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (diagKernelMatrix r 0 0) z v) ⊤ volume).toReal := by
  let c : ℝ := (∫ w : ℝ × ℝ, unnormRadialCubicKernel r w)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (integral_unnormRadialCubicKernel_pos hr)
  have h00 : diagKernelMatrix r 0 0 = radialCubicKernel r := by
    ext z; simp [diagKernelMatrix_def]
  have hcd := contDiff_radialCubicKernel r
  have hd_cont : Continuous (fun z : ℝ × ℝ ↦ fderiv ℝ (diagKernelMatrix r 0 0) z v) := by
    rw [h00]
    exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hcd.continuous_fderiv (by norm_num))
  have hd_mem : MemLp (fun z : ℝ × ℝ ↦ fderiv ℝ (diagKernelMatrix r 0 0) z v) ⊤ volume := by
    rw [h00]
    exact (ContinuousLinearMap.apply ℝ ℝ v).lipschitzWith.comp_memLp
      (by simp) (memLp_top_radialCubicKernel hr).2
  have hfd : HasDerivAt (fun s : ℝ ↦ radialCubicKernel r (γ s))
      (fderiv ℝ (radialCubicKernel r) z₀ v) (r / 2) := by
    have hz : HasFDerivAt (radialCubicKernel r) (fderiv ℝ (radialCubicKernel r) z₀)
        (γ (r / 2)) := by
      rw [hγ_at]; exact ((hcd.differentiable (by norm_num)) z₀).hasFDerivAt
    exact hz.comp_hasDerivAt (r / 2) hγ_der
  have hexp : HasDerivAt (fun s : ℝ ↦ radialCubicKernel r (γ s))
      (c * (3 * (max 0 (r ^ 2 - (r / 2) ^ 2)) ^ 2 * (-r))) (r / 2) := by
    simp_rw [hcomp]
    have hq : HasDerivAt (fun s : ℝ ↦ r ^ 2 - s ^ 2) (-r) (r / 2) :=
      ((hasDerivAt_const (r / 2) (r ^ 2)).sub (hasDerivAt_pow 2 (r / 2))).congr_deriv
        (by push_cast; ring)
    exact ((hasDerivAt_max_zero_cube _).comp (r / 2) hq).const_mul c
  have hval : fderiv ℝ (diagKernelMatrix r 0 0) z₀ v = -(c * (27 / 16 * r ^ 5)) := by
    rw [h00, hfd.unique hexp, max_eq_right (by nlinarith : 0 ≤ r ^ 2 - (r / 2) ^ 2)]
    ring
  have habs_pos : 0 < |fderiv ℝ (diagKernelMatrix r 0 0) z₀ v| := by
    rw [hval, abs_neg, abs_of_pos (by positivity)]; positivity
  have hpt : |fderiv ℝ (diagKernelMatrix r 0 0) z₀ v| ≤
      (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (diagKernelMatrix r 0 0) z v) ⊤ volume).toReal := by
    simpa [Real.norm_eq_abs] using abs_le_eLpNorm_toReal_of_continuous hd_cont hd_mem z₀
  exact habs_pos.trans_le hpt

/-- Strict positivity of the $x$-derivative norm `0 < kernelDxNorm (diagKernelMatrix r)` for
$r > 0$. -/
theorem kernelDxNorm_diagKernelMatrix_pos {r : ℝ} (hr : 0 < r) :
    0 < kernelDxNorm (diagKernelMatrix r) := by
  have hpos := dir_deriv_norm_radialCubicKernel_pos hr (1, 0) (r / 2, 0) (fun s ↦ (s, 0)) rfl
    ((hasDerivAt_id (r / 2)).prodMk (hasDerivAt_const (r / 2) (0 : ℝ))) fun s ↦ by
      simp [radialCubicKernel_def, unnormRadialCubicKernel_def]
  rw [kernelDxNorm_def]
  exact hpos.trans_le (Finset.le_sup'
    (fun p : Fin 2 × Fin 2 ↦
      (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (diagKernelMatrix r p.1 p.2) z (1, 0)) ⊤ volume).toReal)
    (Finset.mem_univ (0, 0)))

/-- Strict positivity of the $y$-derivative norm `0 < kernelDyNorm (diagKernelMatrix r)` for
$r > 0$. -/
theorem kernelDyNorm_diagKernelMatrix_pos {r : ℝ} (hr : 0 < r) :
    0 < kernelDyNorm (diagKernelMatrix r) := by
  have hpos := dir_deriv_norm_radialCubicKernel_pos hr (0, 1) (0, r / 2) (fun s ↦ (0, s)) rfl
    ((hasDerivAt_const (r / 2) (0 : ℝ)).prodMk (hasDerivAt_id (r / 2))) fun s ↦ by
      simp [radialCubicKernel_def, unnormRadialCubicKernel_def]
  rw [kernelDyNorm_def]
  exact hpos.trans_le (Finset.le_sup'
    (fun p : Fin 2 × Fin 2 ↦
      (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (diagKernelMatrix r p.1 p.2) z (0, 1)) ⊤ volume).toReal)
    (Finset.mem_univ (0, 0)))

end RadialCubicKernel

/-! ### 2. Concrete Initial Density Profiles -/

section InitialDensities

private lemma integrable_and_memLp_indicator_prod {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hvs : volume s < ⊤) (hvt : volume t < ⊤) (c : ℝ) :
    Integrable ((s ×ˢ t).indicator fun _ ↦ c) volume ∧
      MemLp ((s ×ˢ t).indicator fun _ ↦ c) ⊤ volume := by
  have hm : MeasurableSet (s ×ˢ t) := hs.prod ht
  have hv : volume (s ×ˢ t) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hvs hvt
  exact ⟨(integrableOn_const (hs := hv.ne)).integrable_indicator hm,
    (memLp_top_const c).indicator hm.nullMeasurableSet⟩

private lemma volume_Icc_lt_top (a b : ℝ) : volume (Icc a b) < ⊤ := by
  rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

private lemma volume_Ioc_lt_top (a b : ℝ) : volume (Ioc a b) < ⊤ := by
  rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top

private lemma densityVecLInftyNorm_pos_of_l1_pos {N : ℕ} [NeZero N] {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (hL1 : 0 < densityVecL1Norm ρ₀) :
    0 < densityVecLInftyNorm ρ₀ := by
  by_contra! hle
  have hzero : ∀ k : Fin N, densityLInftyNorm (ρ₀ k) ≤ 0 :=
    densityVecLInftyNorm_le_iff.mp hle
  have hint_zero : ∀ k : Fin N, ∫ z : ℝ × ℝ, |ρ₀ k z| = 0 := fun k ↦ by
    rw [← dx_dy_mul_tsum_abs_initCellAvg zero_lt_one zero_lt_one
      (hInit.integrable k) (hInit.ae_nonneg k)]
    have hcell : ∀ p : ℤ × ℤ, |initCellAvg 1 1 ρ₀ k p.1 p.2| = 0 := fun p ↦ by
      have hnn := initCellAvg_nonneg zero_lt_one zero_lt_one (hInit.ae_nonneg k) p.1 p.2
      have hhi := (initCellAvg_le_linfty zero_lt_one zero_lt_one (hInit.integrable k)
        (hInit.memLp_top k) p.1 p.2).trans (hzero k)
      rw [le_antisymm hhi hnn, abs_zero]
    simp [hcell]
  rw [densityVecL1Norm_def, Finset.sum_eq_zero fun k _ ↦ hint_zero k] at hL1
  exact lt_irrefl 0 hL1

/-- Scalar two-rectangle crowd-dynamics initial density
$\rho^0(x, y) = \mathbf{1}_{[1, 4] \times [1/10, 4/5]}(x, y) +
\mathbf{1}_{[2, 5] \times [-4/5, -1/10]}(x, y)$. -/
def crowdInitialDensity : Fin 1 → ℝ × ℝ → ℝ :=
  fun _ z ↦
    Set.indicator (Icc (1 : ℝ) 4 ×ˢ Icc (1 / 10) (4 / 5)) (fun _ ↦ 1) z +
      Set.indicator (Icc (2 : ℝ) 5 ×ˢ Icc (-4 / 5) (-1 / 10)) (fun _ ↦ 1) z

theorem crowdInitialDensity_def (k : Fin 1) (z : ℝ × ℝ) :
    crowdInitialDensity k z =
      Set.indicator (Icc (1 : ℝ) 4 ×ˢ Icc (1 / 10) (4 / 5)) (fun _ ↦ 1) z +
        Set.indicator (Icc (2 : ℝ) 5 ×ˢ Icc (-4 / 5) (-1 / 10)) (fun _ ↦ 1) z := rfl

private lemma crowdInitialDensity_nonneg (k : Fin 1) (z : ℝ × ℝ) :
    0 ≤ crowdInitialDensity k z :=
  add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)

/-- $L^1 \cap L^\infty(\mathbb{R}^2; \mathbb{R}_+)$ regularity of `crowdInitialDensity`. -/
theorem initialDensityReg_crowdInitialDensity : InitialDensityReg crowdInitialDensity := by
  rw [initialDensityReg_def]
  intro k
  have h1 := integrable_and_memLp_indicator_prod measurableSet_Icc measurableSet_Icc
    (volume_Icc_lt_top 1 4) (volume_Icc_lt_top (1 / 10) (4 / 5)) 1
  have h2 := integrable_and_memLp_indicator_prod measurableSet_Icc measurableSet_Icc
    (volume_Icc_lt_top 2 5) (volume_Icc_lt_top (-4 / 5) (-1 / 10)) 1
  exact ⟨h1.1.add h2.1, h1.2.add h2.2, .of_forall (crowdInitialDensity_nonneg k)⟩

/-- Strict positivity of the $L^1$ norm `0 < densityVecL1Norm crowdInitialDensity`. -/
theorem densityVecL1Norm_crowdInitialDensity_pos :
    0 < densityVecL1Norm crowdInitialDensity := by
  let B₁ : Set (ℝ × ℝ) := Icc (1 : ℝ) 4 ×ˢ Icc (1 / 10) (4 / 5)
  have hB₁_v : volume B₁ = ENNReal.ofReal (21 / 10) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hB₁_int := (integrable_and_memLp_indicator_prod measurableSet_Icc measurableSet_Icc
    (volume_Icc_lt_top 1 4) (volume_Icc_lt_top (1 / 10) (4 / 5)) 1).1
  have hle : ∀ z : ℝ × ℝ, B₁.indicator (fun _ ↦ (1 : ℝ)) z ≤ |crowdInitialDensity 0 z| :=
    fun z ↦ by
      rw [abs_of_nonneg (crowdInitialDensity_nonneg 0 z), crowdInitialDensity_def]
      exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
  have hint_pos : 0 < ∫ z : ℝ × ℝ, B₁.indicator (fun _ ↦ (1 : ℝ)) z := by
    rw [integral_indicator (measurableSet_Icc.prod measurableSet_Icc), setIntegral_const,
      Measure.real_def, hB₁_v, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  rw [densityVecL1Norm_def, Fin.sum_univ_one]
  exact hint_pos.trans_le (integral_mono hB₁_int
    (initialDensityReg_crowdInitialDensity.integrable 0).norm hle)

/-- Four-quadrant piecewise-constant initial density $\boldsymbol{\rho}_0 : \mathrm{Fin}\,2 \to
\mathbb{R}^2 \to \mathbb{R}$ taking $(1, \sqrt{3})$ on $(0, 2/5] \times (0, 2/5]$,
$(\sqrt{2}, 1)$ on $[-2/5, 0] \times (0, 2/5]$, $(1/2, 1/3)$ on $[-2/5, 0] \times [-2/5, 0]$,
$(\sqrt{3}, \sqrt{2})$ on $(0, 2/5] \times [-2/5, 0]$, and $(0, 0)$ elsewhere. -/
def kkInitialDensity : Fin 2 → ℝ × ℝ → ℝ :=
  fun k z ↦
    Set.indicator (Ioc (0 : ℝ) (2 / 5) ×ˢ Ioc (0 : ℝ) (2 / 5))
      (fun _ ↦ if k = 0 then 1 else Real.sqrt 3) z +
    Set.indicator (Icc (-2 / 5 : ℝ) 0 ×ˢ Ioc (0 : ℝ) (2 / 5))
      (fun _ ↦ if k = 0 then Real.sqrt 2 else 1) z +
    Set.indicator (Icc (-2 / 5 : ℝ) 0 ×ˢ Icc (-2 / 5 : ℝ) 0)
      (fun _ ↦ if k = 0 then 1 / 2 else 1 / 3) z +
    Set.indicator (Ioc (0 : ℝ) (2 / 5) ×ˢ Icc (-2 / 5 : ℝ) 0)
      (fun _ ↦ if k = 0 then Real.sqrt 3 else Real.sqrt 2) z

theorem kkInitialDensity_def (k : Fin 2) (z : ℝ × ℝ) :
    kkInitialDensity k z =
      Set.indicator (Ioc (0 : ℝ) (2 / 5) ×ˢ Ioc (0 : ℝ) (2 / 5))
        (fun _ ↦ if k = 0 then 1 else Real.sqrt 3) z +
      Set.indicator (Icc (-2 / 5 : ℝ) 0 ×ˢ Ioc (0 : ℝ) (2 / 5))
        (fun _ ↦ if k = 0 then Real.sqrt 2 else 1) z +
      Set.indicator (Icc (-2 / 5 : ℝ) 0 ×ˢ Icc (-2 / 5 : ℝ) 0)
        (fun _ ↦ if k = 0 then 1 / 2 else 1 / 3) z +
      Set.indicator (Ioc (0 : ℝ) (2 / 5) ×ˢ Icc (-2 / 5 : ℝ) 0)
        (fun _ ↦ if k = 0 then Real.sqrt 3 else Real.sqrt 2) z := rfl

private lemma kkInitialDensity_nonneg (k : Fin 2) (z : ℝ × ℝ) :
    0 ≤ kkInitialDensity k z := by
  rw [kkInitialDensity_def]
  have hc1 : 0 ≤ (if k = 0 then (1 : ℝ) else Real.sqrt 3) := by split_ifs <;> positivity
  have hc2 : 0 ≤ (if k = 0 then Real.sqrt 2 else (1 : ℝ)) := by split_ifs <;> positivity
  have hc3 : 0 ≤ (if k = 0 then (1 / 2 : ℝ) else 1 / 3) := by split_ifs <;> positivity
  have hc4 : 0 ≤ (if k = 0 then Real.sqrt 3 else Real.sqrt 2) := by split_ifs <;> positivity
  exact add_nonneg (add_nonneg
    (add_nonneg (Set.indicator_nonneg (fun _ _ ↦ hc1) z) (Set.indicator_nonneg (fun _ _ ↦ hc2) z))
    (Set.indicator_nonneg (fun _ _ ↦ hc3) z)) (Set.indicator_nonneg (fun _ _ ↦ hc4) z)

/-- $L^1 \cap L^\infty(\mathbb{R}^2; \mathbb{R}_+^2)$ regularity of `kkInitialDensity`. -/
theorem initialDensityReg_kkInitialDensity : InitialDensityReg kkInitialDensity := by
  rw [initialDensityReg_def]
  intro k
  have h1 := integrable_and_memLp_indicator_prod measurableSet_Ioc measurableSet_Ioc
    (volume_Ioc_lt_top 0 (2 / 5)) (volume_Ioc_lt_top 0 (2 / 5))
    (if k = 0 then 1 else Real.sqrt 3)
  have h2 := integrable_and_memLp_indicator_prod measurableSet_Icc measurableSet_Ioc
    (volume_Icc_lt_top (-2 / 5) 0) (volume_Ioc_lt_top 0 (2 / 5))
    (if k = 0 then Real.sqrt 2 else 1)
  have h3 := integrable_and_memLp_indicator_prod measurableSet_Icc measurableSet_Icc
    (volume_Icc_lt_top (-2 / 5) 0) (volume_Icc_lt_top (-2 / 5) 0)
    (if k = 0 then 1 / 2 else 1 / 3)
  have h4 := integrable_and_memLp_indicator_prod measurableSet_Ioc measurableSet_Icc
    (volume_Ioc_lt_top 0 (2 / 5)) (volume_Icc_lt_top (-2 / 5) 0)
    (if k = 0 then Real.sqrt 3 else Real.sqrt 2)
  exact ⟨((h1.1.add h2.1).add h3.1).add h4.1, ((h1.2.add h2.2).add h3.2).add h4.2,
    .of_forall (kkInitialDensity_nonneg k)⟩

/-- Strict positivity of the vector $L^1$ norm `0 < densityVecL1Norm kkInitialDensity`. -/
theorem densityVecL1Norm_kkInitialDensity_pos :
    0 < densityVecL1Norm kkInitialDensity := by
  let Q₁ : Set (ℝ × ℝ) := Ioc (0 : ℝ) (2 / 5) ×ˢ Ioc (0 : ℝ) (2 / 5)
  have hQ₁_v : volume Q₁ = ENNReal.ofReal (4 / 25) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hQ₁_int := (integrable_and_memLp_indicator_prod measurableSet_Ioc measurableSet_Ioc
    (volume_Ioc_lt_top 0 (2 / 5)) (volume_Ioc_lt_top 0 (2 / 5)) 1).1
  have hle : ∀ z : ℝ × ℝ, Q₁.indicator (fun _ ↦ (1 : ℝ)) z ≤ |kkInitialDensity 0 z| := fun z ↦ by
    rw [abs_of_nonneg (kkInitialDensity_nonneg 0 z), kkInitialDensity_def]
    simp only [↓reduceIte]
    have h2 : 0 ≤ Set.indicator (Icc (-2 / 5 : ℝ) 0 ×ˢ Ioc (0 : ℝ) (2 / 5))
        (fun _ ↦ Real.sqrt 2) z := Set.indicator_nonneg (fun _ _ ↦ by positivity) z
    have h3 : 0 ≤ Set.indicator (Icc (-2 / 5 : ℝ) 0 ×ˢ Icc (-2 / 5 : ℝ) 0)
        (fun _ ↦ (1 / 2 : ℝ)) z := Set.indicator_nonneg (fun _ _ ↦ by positivity) z
    have h4 : 0 ≤ Set.indicator (Ioc (0 : ℝ) (2 / 5) ×ˢ Icc (-2 / 5 : ℝ) 0)
        (fun _ ↦ Real.sqrt 3) z := Set.indicator_nonneg (fun _ _ ↦ by positivity) z
    linarith
  have hint_pos : 0 < ∫ z : ℝ × ℝ, Q₁.indicator (fun _ ↦ (1 : ℝ)) z := by
    rw [integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc), setIntegral_const,
      Measure.real_def, hQ₁_v, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have h0 : 0 < ∫ z : ℝ × ℝ, |kkInitialDensity 0 z| :=
    hint_pos.trans_le (integral_mono hQ₁_int
      (initialDensityReg_kkInitialDensity.integrable 0).norm hle)
  have h1 : 0 ≤ ∫ z : ℝ × ℝ, |kkInitialDensity 1 z| := integral_nonneg fun _ ↦ abs_nonneg _
  rw [densityVecL1Norm_def, Fin.sum_univ_two]
  linarith

/-- Strict positivity of the vector $L^\infty$ norm `0 < densityVecLInftyNorm kkInitialDensity`. -/
theorem densityVecLInftyNorm_kkInitialDensity_pos :
    0 < densityVecLInftyNorm kkInitialDensity :=
  densityVecLInftyNorm_pos_of_l1_pos initialDensityReg_kkInitialDensity
    densityVecL1Norm_kkInitialDensity_pos

end InitialDensities

/-! ### 3. Nonlocal Keyfitz–Kranzer Fluxes and Paper CFL Verification -/

section KeyfitzKranzer

private def sepFlux (c : ℝ) (α : ℝ × ℝ → ℝ) (β : (Fin 2 → ℝ) → ℝ) (p : FluxInput 2) : ℝ :=
  c * p.2.2.2.1 * (α (p.2.1, p.2.2.1) + β p.2.2.2.2)

private lemma contDiff_sepFlux (c : ℝ) {α : ℝ × ℝ → ℝ} {β : (Fin 2 → ℝ) → ℝ}
    (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) :
    ContDiff ℝ 2 (sepFlux c α β) := by
  have hρ : ContDiff ℝ 2 (fun p : FluxInput 2 ↦ p.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hxy : ContDiff ℝ 2 (fun p : FluxInput 2 ↦ (p.2.1, p.2.2.1)) :=
    (contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hA : ContDiff ℝ 2 (fun p : FluxInput 2 ↦ p.2.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact (contDiff_const.mul hρ).mul ((hα.comp hxy).add (hβ.comp hA))

private lemma partialRho_sepFlux (c : ℝ) (α : ℝ × ℝ → ℝ) (β : (Fin 2 → ℝ) → ℝ)
    (p : FluxInput 2) :
    partialRho (sepFlux c α β) p = c * (α (p.2.1, p.2.2.1) + β p.2.2.2.2) := by
  rw [partialRho_def]
  have hd : HasDerivAt (fun r : ℝ ↦ c * r * (α (p.2.1, p.2.2.1) + β p.2.2.2.2))
      (c * 1 * (α (p.2.1, p.2.2.1) + β p.2.2.2.2)) p.2.2.2.1 :=
    ((hasDerivAt_id p.2.2.2.1).const_mul c).mul_const _
  simp [sepFlux, hd.deriv]

private lemma partialX_sepFlux (c : ℝ) {α : ℝ × ℝ → ℝ} (β : (Fin 2 → ℝ) → ℝ)
    (p : FluxInput 2) {d : ℝ} (hα : HasDerivAt (fun x' ↦ α (x', p.2.2.1)) d p.2.1) :
    partialX (sepFlux c α β) p = c * p.2.2.2.1 * d := by
  rw [partialX_def]
  have hd : HasDerivAt (fun x' ↦ c * p.2.2.2.1 * (α (x', p.2.2.1) + β p.2.2.2.2))
      (c * p.2.2.2.1 * (d + 0)) p.2.1 :=
    (hα.add (hasDerivAt_const p.2.1 _)).const_mul (c * p.2.2.2.1)
  simp [sepFlux, hd.deriv]

private lemma partialY_sepFlux (c : ℝ) {α : ℝ × ℝ → ℝ} (β : (Fin 2 → ℝ) → ℝ)
    (p : FluxInput 2) {d : ℝ} (hα : HasDerivAt (fun y' ↦ α (p.2.1, y')) d p.2.2.1) :
    partialY (sepFlux c α β) p = c * p.2.2.2.1 * d := by
  rw [partialY_def]
  have hd : HasDerivAt (fun y' ↦ c * p.2.2.2.1 * (α (p.2.1, y') + β p.2.2.2.2))
      (c * p.2.2.2.1 * (d + 0)) p.2.2.1 :=
    (hα.add (hasDerivAt_const p.2.2.1 _)).const_mul (c * p.2.2.2.1)
  simp [sepFlux, hd.deriv]

private lemma gradA_sepFlux (c : ℝ) (α : ℝ × ℝ → ℝ) {β : (Fin 2 → ℝ) → ℝ}
    (p : FluxInput 2) {L : (Fin 2 → ℝ) →L[ℝ] ℝ} (hβ : HasFDerivAt β L p.2.2.2.2) (q : Fin 2) :
    gradA (sepFlux c α β) p q = c * p.2.2.2.1 * L (Pi.single q 1) := by
  rw [gradA_def]
  have hfd : HasFDerivAt (fun A' ↦ c * p.2.2.2.1 * (α (p.2.1, p.2.2.1) + β A'))
      ((c * p.2.2.2.1) • ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ) + L)) p.2.2.2.2 :=
    ((hasFDerivAt_const _ p.2.2.2.2).add hβ).const_mul (c * p.2.2.2.1)
  simpa [sepFlux, smul_eq_mul] using DFunLike.congr_fun hfd.fderiv (Pi.single q 1)

private lemma memLp_and_fluxDerivRhoNorm_le {m : ℕ} {φ : FluxInput m → ℝ}
    (hcd : ContDiff ℝ 2 φ) {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ p : FluxInput m, |partialRho φ p| ≤ B) :
    MemLp (partialRho φ) ⊤ (volume.restrict (halfTimeDomain m)) ∧ fluxDerivRhoNorm φ ≤ B := by
  have haesm : AEStronglyMeasurable (partialRho φ) (volume.restrict (halfTimeDomain m)) :=
    (continuousOn_partialRho hcd.contDiffOn).aestronglyMeasurable
      (measurableSet_Ici.prod MeasurableSet.univ)
  have hle : eLpNorm (partialRho φ) ⊤ (volume.restrict (halfTimeDomain m)) ≤
      ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top haesm]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; exact hbd p)
  refine ⟨(memLp_top_const B).mono' haesm (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; exact hbd p), ?_⟩
  rw [fluxDerivRhoNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hB)

private lemma cfl2D_of_fluxDerivRhoNorm_le_one {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    (hf : ∀ k, fluxDerivRhoNorm (f k) ≤ 1) (hg : ∀ k, fluxDerivRhoNorm (g k) ≤ 1)
    {dx : ℝ} (hdx : 0 < dx) :
    CFL2D f g ((1 / 20 : ℝ) * dx) dx dx (1 / 2) (1 / 6) (1 / 6) := by
  rw [cfl2D_def]
  intro k
  have hratio : 2 * ((1 / 20 : ℝ) * dx / dx) = 1 / 10 := by field_simp [hdx.ne']; ring
  have hnum : min (1 : ℝ) (min (4 - 6 * (2 * (1 / 6)) * (1 + 1 / 2)) (6 * (2 * (1 / 6)))) = 1 := by
    norm_num
  rw [hratio, hnum]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by nlinarith [fluxDerivRhoNorm_nonneg (f k)])]; nlinarith [hf k]
  · rw [le_div_iff₀ (by nlinarith [fluxDerivRhoNorm_nonneg (g k)])]; nlinarith [hg k]

/-- Satisfaction of `CFL2D` on a uniform grid for $\Delta t = \frac{26}{1000}\,\Delta x$
($0.026\,\Delta x$), $\theta = \frac{1}{2}$, and $\alpha = \beta = \frac{1}{6}$ whenever
$\|\partial_\rho f^k\|_{L^\infty}, \|\partial_\rho g^k\|_{L^\infty} \le 2$ and $\Delta x > 0$. -/
theorem cfl2D_crowd_paper_params {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    (hf : ∀ k, fluxDerivRhoNorm (f k) ≤ 2) (hg : ∀ k, fluxDerivRhoNorm (g k) ≤ 2)
    {dx : ℝ} (hdx : 0 < dx) :
    CFL2D f g ((26 / 1000 : ℝ) * dx) dx dx (1 / 2) (1 / 6) (1 / 6) := by
  rw [cfl2D_def]
  intro k
  have hratio : 2 * ((26 / 1000 : ℝ) * dx / dx) = 13 / 250 := by field_simp [hdx.ne']; ring
  have hnum : min (1 : ℝ) (min (4 - 6 * (2 * (1 / 6)) * (1 + 1 / 2)) (6 * (2 * (1 / 6)))) = 1 := by
    norm_num
  rw [hratio, hnum]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by nlinarith [fluxDerivRhoNorm_nonneg (f k)])]; nlinarith [hf k]
  · rw [le_div_iff₀ (by nlinarith [fluxDerivRhoNorm_nonneg (g k)])]; nlinarith [hg k]

/-- Nonlocal Keyfitz–Kranzer $x$-flux $f^k(t, x, y, \rho, A) = \rho \sin(A_0^2 + A_1^2)$. -/
def kkFluxF : Fin 2 → FluxInput 2 → ℝ :=
  fun _ p ↦ p.2.2.2.1 * Real.sin ((p.2.2.2.2 0) ^ 2 + (p.2.2.2.2 1) ^ 2)

/-- Nonlocal Keyfitz–Kranzer $y$-flux $g^k(t, x, y, \rho, B) = \rho \cos(B_0^2 + B_1^2)$. -/
def kkFluxG : Fin 2 → FluxInput 2 → ℝ :=
  fun _ p ↦ p.2.2.2.1 * Real.cos ((p.2.2.2.2 0) ^ 2 + (p.2.2.2.2 1) ^ 2)

theorem kkFluxF_def (k : Fin 2) (p : FluxInput 2) :
    kkFluxF k p = p.2.2.2.1 * Real.sin ((p.2.2.2.2 0) ^ 2 + (p.2.2.2.2 1) ^ 2) := rfl

theorem kkFluxG_def (k : Fin 2) (p : FluxInput 2) :
    kkFluxG k p = p.2.2.2.1 * Real.cos ((p.2.2.2.2 0) ^ 2 + (p.2.2.2.2 1) ^ 2) := rfl

private lemma contDiff_coord0 : ContDiff ℝ 2 (fun A : Fin 2 → ℝ ↦ A 0) :=
  contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0

private lemma contDiff_coord1 : ContDiff ℝ 2 (fun A : Fin 2 → ℝ ↦ A 1) :=
  contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1

private lemma kkFlux_reg_and_norm {φ : FluxInput 2 → ℝ} {trig : ℝ → ℝ}
    (hφ : φ = sepFlux 1 (fun _ ↦ 0) (fun A ↦ trig ((A 0) ^ 2 + (A 1) ^ 2)))
    (hcd_t : ContDiff ℝ 2 trig) (hbd_t : ∀ s, |trig s| ≤ 1) :
    ContDiff ℝ 2 φ ∧ MemLp (partialRho φ) ⊤ (volume.restrict (halfTimeDomain 2)) ∧
      fluxDerivRhoNorm φ ≤ 1 := by
  have hcd : ContDiff ℝ 2 φ := by
    rw [hφ]
    exact contDiff_sepFlux 1 contDiff_const
      (hcd_t.comp ((contDiff_coord0.pow 2).add (contDiff_coord1.pow 2)))
  refine ⟨hcd, memLp_and_fluxDerivRhoNorm_le hcd zero_le_one fun p ↦ ?_⟩
  rw [hφ, partialRho_sepFlux, one_mul, zero_add]
  exact hbd_t _

/-- $L^\infty$ bound $\|\partial_\rho f^k\|_{L^\infty} \le 1$ for the nonlocal Keyfitz–Kranzer
$x$-flux `kkFluxF`. -/
theorem fluxDerivRhoNorm_kkFluxF_le_one (k : Fin 2) : fluxDerivRhoNorm (kkFluxF k) ≤ 1 :=
  (kkFlux_reg_and_norm (by ext p; simp [kkFluxF_def, sepFlux])
    Real.contDiff_sin Real.abs_sin_le_one).2.2

/-- $L^\infty$ bound $\|\partial_\rho g^k\|_{L^\infty} \le 1$ for the nonlocal Keyfitz–Kranzer
$y$-flux `kkFluxG`. -/
theorem fluxDerivRhoNorm_kkFluxG_le_one (k : Fin 2) : fluxDerivRhoNorm (kkFluxG k) ≤ 1 :=
  (kkFlux_reg_and_norm (by ext p; simp [kkFluxG_def, sepFlux])
    Real.contDiff_cos Real.abs_cos_le_one).2.2

/-- Flux regularity `NonlocalFluxReg kkFluxF kkFluxG` for the nonlocal Keyfitz–Kranzer system. -/
theorem nonlocalFluxReg_kkFlux : NonlocalFluxReg kkFluxF kkFluxG := by
  rw [nonlocalFluxReg_def]
  intro k
  have hF := kkFlux_reg_and_norm (φ := kkFluxF k) (by ext p; simp [kkFluxF_def, sepFlux])
    Real.contDiff_sin Real.abs_sin_le_one
  have hG := kkFlux_reg_and_norm (φ := kkFluxG k) (by ext p; simp [kkFluxG_def, sepFlux])
    Real.contDiff_cos Real.abs_cos_le_one
  exact ⟨hF.1.contDiffOn, hG.1.contDiffOn, hF.2.1, hG.2.1,
    fun _ _ _ _ _ _ ↦ by simp [kkFluxF_def, kkFluxG_def]⟩

/-- Satisfaction of `CFL2D` for the nonlocal Keyfitz–Kranzer fluxes under the uniform-grid
parameter choice $\Delta t = \frac{1}{20}\,\Delta x$, $\theta = \frac{1}{2}$, and
$\alpha = \beta = \frac{1}{6}$ for any $\Delta x > 0$. -/
theorem cfl2D_kkFlux_paper_params {dx : ℝ} (hdx : 0 < dx) :
    CFL2D kkFluxF kkFluxG ((1 / 20 : ℝ) * dx) dx dx (1 / 2) (1 / 6) (1 / 6) :=
  cfl2D_of_fluxDerivRhoNorm_le_one fluxDerivRhoNorm_kkFluxF_le_one
    fluxDerivRhoNorm_kkFluxG_le_one hdx

end KeyfitzKranzer

/-! ### 4. Joint Intended-Domain Non-Vacuity and Stability Instantiation -/

section JointInstantiation

/-- Spatially inhomogeneous, cross-species nonlocally coupled $x$-flux pair
$f^k(t, x, y, \rho, A)$ on $\mathbb{R}_+ \times \mathbb{R}^2 \times \mathbb{R} \times
\mathbb{R}^2$. -/
def coupledNonlocalFluxF : Fin 2 → FluxInput 2 → ℝ :=
  fun k p ↦ (1 / 2 : ℝ) * p.2.2.2.1 *
    (if k = 0 then Real.sin p.2.1 + Real.sin (p.2.2.2.2 0 - p.2.2.2.2 1)
     else Real.cos p.2.1 + Real.sin (p.2.2.2.2 0 + p.2.2.2.2 1))

/-- Spatially inhomogeneous, cross-species nonlocally coupled $y$-flux pair
$g^k(t, x, y, \rho, B)$ on $\mathbb{R}_+ \times \mathbb{R}^2 \times \mathbb{R} \times
\mathbb{R}^2$. -/
def coupledNonlocalFluxG : Fin 2 → FluxInput 2 → ℝ :=
  fun k p ↦ (1 / 2 : ℝ) * p.2.2.2.1 *
    (if k = 0 then Real.cos p.2.2.1 + Real.cos (p.2.2.2.2 0 + p.2.2.2.2 1)
     else Real.sin p.2.2.1 + Real.cos (p.2.2.2.2 0 - p.2.2.2.2 1))

theorem coupledNonlocalFluxF_def (k : Fin 2) (p : FluxInput 2) :
    coupledNonlocalFluxF k p = (1 / 2 : ℝ) * p.2.2.2.1 *
      (if k = 0 then Real.sin p.2.1 + Real.sin (p.2.2.2.2 0 - p.2.2.2.2 1)
       else Real.cos p.2.1 + Real.sin (p.2.2.2.2 0 + p.2.2.2.2 1)) := rfl

theorem coupledNonlocalFluxG_def (k : Fin 2) (p : FluxInput 2) :
    coupledNonlocalFluxG k p = (1 / 2 : ℝ) * p.2.2.2.1 *
      (if k = 0 then Real.cos p.2.2.1 + Real.cos (p.2.2.2.2 0 + p.2.2.2.2 1)
       else Real.sin p.2.2.1 + Real.cos (p.2.2.2.2 0 - p.2.2.2.2 1)) := rfl

private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp

private lemma coupledNonlocalFluxF_zero_eq :
    coupledNonlocalFluxF 0 = sepFlux (1 / 2) (fun z ↦ Real.sin z.1)
      (fun A ↦ Real.sin (A 0 - A 1)) := by ext p; simp [coupledNonlocalFluxF_def, sepFlux]

private lemma coupledNonlocalFluxF_one_eq :
    coupledNonlocalFluxF 1 = sepFlux (1 / 2) (fun z ↦ Real.cos z.1)
      (fun A ↦ Real.sin (A 0 + A 1)) := by ext p; simp [coupledNonlocalFluxF_def, sepFlux]

private lemma coupledNonlocalFluxG_zero_eq :
    coupledNonlocalFluxG 0 = sepFlux (1 / 2) (fun z ↦ Real.cos z.2)
      (fun B ↦ Real.cos (B 0 + B 1)) := by ext p; simp [coupledNonlocalFluxG_def, sepFlux]

private lemma coupledNonlocalFluxG_one_eq :
    coupledNonlocalFluxG 1 = sepFlux (1 / 2) (fun z ↦ Real.sin z.2)
      (fun B ↦ Real.cos (B 0 - B 1)) := by ext p; simp [coupledNonlocalFluxG_def, sepFlux]

private lemma sepFlux_half_reg_and_norm {φ : FluxInput 2 → ℝ} {α : ℝ × ℝ → ℝ}
    {β : (Fin 2 → ℝ) → ℝ} (hφ : φ = sepFlux (1 / 2) α β) (hα : ContDiff ℝ 2 α)
    (hβ : ContDiff ℝ 2 β) (hbα : ∀ z, |α z| ≤ 1) (hbβ : ∀ A, |β A| ≤ 1) :
    ContDiff ℝ 2 φ ∧ MemLp (partialRho φ) ⊤ (volume.restrict (halfTimeDomain 2)) ∧
      fluxDerivRhoNorm φ ≤ 1 := by
  have hcd : ContDiff ℝ 2 φ := hφ ▸ contDiff_sepFlux (1 / 2) hα hβ
  refine ⟨hcd, memLp_and_fluxDerivRhoNorm_le hcd zero_le_one fun p ↦ ?_⟩
  rw [hφ, partialRho_sepFlux, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [abs_add_le (α (p.2.1, p.2.2.1)) (β p.2.2.2.2), hbα (p.2.1, p.2.2.1), hbβ p.2.2.2.2]

private lemma coupledNonlocalFluxF_reg_and_norm (k : Fin 2) :
    ContDiff ℝ 2 (coupledNonlocalFluxF k) ∧
      MemLp (partialRho (coupledNonlocalFluxF k)) ⊤ (volume.restrict (halfTimeDomain 2)) ∧
      fluxDerivRhoNorm (coupledNonlocalFluxF k) ≤ 1 := by
  rcases fin2_cases k with rfl | rfl
  · exact sepFlux_half_reg_and_norm coupledNonlocalFluxF_zero_eq
      (Real.contDiff_sin.comp contDiff_fst)
      (Real.contDiff_sin.comp (contDiff_coord0.sub contDiff_coord1))
      (fun _ ↦ Real.abs_sin_le_one _) (fun _ ↦ Real.abs_sin_le_one _)
  · exact sepFlux_half_reg_and_norm coupledNonlocalFluxF_one_eq
      (Real.contDiff_cos.comp contDiff_fst)
      (Real.contDiff_sin.comp (contDiff_coord0.add contDiff_coord1))
      (fun _ ↦ Real.abs_cos_le_one _) (fun _ ↦ Real.abs_sin_le_one _)

private lemma coupledNonlocalFluxG_reg_and_norm (k : Fin 2) :
    ContDiff ℝ 2 (coupledNonlocalFluxG k) ∧
      MemLp (partialRho (coupledNonlocalFluxG k)) ⊤ (volume.restrict (halfTimeDomain 2)) ∧
      fluxDerivRhoNorm (coupledNonlocalFluxG k) ≤ 1 := by
  rcases fin2_cases k with rfl | rfl
  · exact sepFlux_half_reg_and_norm coupledNonlocalFluxG_zero_eq
      (Real.contDiff_cos.comp contDiff_snd)
      (Real.contDiff_cos.comp (contDiff_coord0.add contDiff_coord1))
      (fun _ ↦ Real.abs_cos_le_one _) (fun _ ↦ Real.abs_cos_le_one _)
  · exact sepFlux_half_reg_and_norm coupledNonlocalFluxG_one_eq
      (Real.contDiff_sin.comp contDiff_snd)
      (Real.contDiff_cos.comp (contDiff_coord0.sub contDiff_coord1))
      (fun _ ↦ Real.abs_sin_le_one _) (fun _ ↦ Real.abs_cos_le_one _)

/-- Flux regularity `NonlocalFluxReg coupledNonlocalFluxF coupledNonlocalFluxG`. -/
theorem nonlocalFluxReg_coupledNonlocalFlux :
    NonlocalFluxReg coupledNonlocalFluxF coupledNonlocalFluxG := by
  rw [nonlocalFluxReg_def]
  exact fun k ↦ ⟨(coupledNonlocalFluxF_reg_and_norm k).1.contDiffOn,
    (coupledNonlocalFluxG_reg_and_norm k).1.contDiffOn,
    (coupledNonlocalFluxF_reg_and_norm k).2.1,
    (coupledNonlocalFluxG_reg_and_norm k).2.1,
    fun _ _ _ _ _ _ ↦ by simp [coupledNonlocalFluxF_def, coupledNonlocalFluxG_def]⟩

private def projDiff : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1

private def projSum : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1

private lemma abs_projDiff_single_le_one (q : Fin 2) : |projDiff (Pi.single q 1)| ≤ 1 := by
  rcases fin2_cases q with rfl | rfl <;> simp [projDiff]

private lemma abs_projSum_single_le_one (q : Fin 2) : |projSum (Pi.single q 1)| ≤ 1 := by
  rcases fin2_cases q with rfl | rfl <;> simp [projSum]

private lemma norm_gradA_sepFlux_le (α : ℝ × ℝ → ℝ) {β : (Fin 2 → ℝ) → ℝ} (p : FluxInput 2)
    {c : ℝ} {L : (Fin 2 → ℝ) →L[ℝ] ℝ} (hc : |c| ≤ 1)
    (hL : ∀ q : Fin 2, |L (Pi.single q 1)| ≤ 1)
    (hβ : HasFDerivAt β (c • L) p.2.2.2.2) :
    ‖gradA (sepFlux (1 / 2) α β) p‖ ≤ 1 * |p.2.2.2.1| := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_one (abs_nonneg p.2.2.2.1))]
  intro q
  rw [Real.norm_eq_abs, gradA_sepFlux _ _ _ hβ q]
  simp only [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : |c| * |L (Pi.single q 1)| ≤ 1 := by
    nlinarith [hc, hL q, abs_nonneg c, abs_nonneg (L (Pi.single q 1))]
  nlinarith [abs_nonneg p.2.2.2.1]

/-- Linear-in-$|\rho|$ derivative growth `NonlocalFluxGrowth coupledNonlocalFluxF
coupledNonlocalFluxG 1` with constant $M = 1$. -/
theorem nonlocalFluxGrowth_coupledNonlocalFlux :
    NonlocalFluxGrowth coupledNonlocalFluxF coupledNonlocalFluxG 1 := by
  rw [nonlocalFluxGrowth_def]
  refine ⟨zero_lt_one, fun k t x y ρ A B _ ↦ ?_⟩
  have hhalf_le : ∀ {s : ℝ}, |s| ≤ 1 → |(1 / 2 : ℝ) * ρ * s| ≤ 1 * |ρ| := fun {s} hs ↦ by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [abs_nonneg ρ]
  rcases fin2_cases k with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [coupledNonlocalFluxF_zero_eq, partialX_sepFlux _ _ _ (Real.hasDerivAt_sin x)]
      exact hhalf_le (Real.abs_cos_le_one x)
    · rw [coupledNonlocalFluxF_zero_eq]
      exact norm_gradA_sepFlux_le _ _ (Real.abs_cos_le_one _) abs_projDiff_single_le_one
        ((Real.hasDerivAt_sin _).comp_hasFDerivAt A projDiff.hasFDerivAt)
    · rw [coupledNonlocalFluxG_zero_eq, partialY_sepFlux _ _ _ (Real.hasDerivAt_cos y)]
      exact hhalf_le ((abs_neg _).trans_le (Real.abs_sin_le_one y))
    · rw [coupledNonlocalFluxG_zero_eq]
      exact norm_gradA_sepFlux_le _ _ ((abs_neg _).trans_le (Real.abs_sin_le_one _))
        abs_projSum_single_le_one
        ((Real.hasDerivAt_cos _).comp_hasFDerivAt B projSum.hasFDerivAt)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [coupledNonlocalFluxF_one_eq, partialX_sepFlux _ _ _ (Real.hasDerivAt_cos x)]
      exact hhalf_le ((abs_neg _).trans_le (Real.abs_sin_le_one x))
    · rw [coupledNonlocalFluxF_one_eq]
      exact norm_gradA_sepFlux_le _ _ (Real.abs_cos_le_one _) abs_projSum_single_le_one
        ((Real.hasDerivAt_sin _).comp_hasFDerivAt A projSum.hasFDerivAt)
    · rw [coupledNonlocalFluxG_one_eq, partialY_sepFlux _ _ _ (Real.hasDerivAt_sin y)]
      exact hhalf_le (Real.abs_cos_le_one y)
    · rw [coupledNonlocalFluxG_one_eq]
      exact norm_gradA_sepFlux_le _ _ ((abs_neg _).trans_le (Real.abs_sin_le_one _))
        abs_projDiff_single_le_one
        ((Real.hasDerivAt_cos _).comp_hasFDerivAt B projDiff.hasFDerivAt)

/-- Non-vanishing spatial $x$-derivative check witnessing active spatial inhomogeneity of
`coupledNonlocalFluxF`. -/
theorem partialX_coupledNonlocalFluxF_ne_zero :
    partialX (coupledNonlocalFluxF 0) (0, 0, 0, 1, 0) ≠ 0 := by
  rw [coupledNonlocalFluxF_zero_eq, partialX_sepFlux _ _ _ (Real.hasDerivAt_sin 0)]
  norm_num

/-- Non-vanishing convolution-gradient check witnessing active nonlocal cross-coupling of
`coupledNonlocalFluxF` (including explicit sensitivity to the second component). -/
theorem gradA_coupledNonlocalFluxF_ne_zero :
    gradA (coupledNonlocalFluxF 0) (0, 0, 0, 1, 0) ≠ 0 ∧
      gradA (coupledNonlocalFluxF 0) (0, 0, 0, 1, 0) 1 ≠ 0 := by
  have h1 : gradA (coupledNonlocalFluxF 0) (0, 0, 0, 1, 0) 1 ≠ 0 := by
    rw [coupledNonlocalFluxF_zero_eq,
      gradA_sepFlux _ _ _ ((Real.hasDerivAt_sin _).comp_hasFDerivAt 0 projDiff.hasFDerivAt)]
    simp [projDiff]
  exact ⟨fun h ↦ h1 (by simp [h]), h1⟩

/-- Concrete CFL verification for `(coupledNonlocalFluxF, coupledNonlocalFluxG)` with
$\Delta x = \Delta y = \frac{1}{10}$, $\Delta t = \frac{1}{200}$, $\theta = \frac{1}{2}$, and
$\alpha = \beta = \frac{1}{6}$. -/
theorem cfl2D_coupledNonlocalFlux :
    CFL2D coupledNonlocalFluxF coupledNonlocalFluxG
      (1 / 200) (1 / 10) (1 / 10) (1 / 2) (1 / 6) (1 / 6) := by
  have h := cfl2D_of_fluxDerivRhoNorm_le_one
    (fun k ↦ (coupledNonlocalFluxF_reg_and_norm k).2.2)
    (fun k ↦ (coupledNonlocalFluxG_reg_and_norm k).2.2) (by norm_num : (0 : ℝ) < 1 / 10)
  rwa [show (1 / 20 : ℝ) * (1 / 10) = 1 / 200 by norm_num] at h

/-- End-to-end joint instantiation of positivity preservation, exact $L^1$ mass conservation, and
uniform exponential $L^\infty$ stability on the concrete spatially inhomogeneous, cross-species
nonlocally coupled $2 \times 2$ conservation law `(coupledNonlocalFluxF, coupledNonlocalFluxG,
diagKernelMatrix (1 / 80), diagKernelMatrix (1 / 80), kkInitialDensity)` at mesh parameters
$\Delta x = \Delta y = \frac{1}{10}$, $\Delta t = \frac{1}{200}$, $\theta = \frac{1}{2}$, and
$\alpha = \beta = \frac{1}{6}$. -/
theorem coupledNonlocalSystem_positivity_l1_linfty_stability :
    let u := soApprox coupledNonlocalFluxF coupledNonlocalFluxG
      (diagKernelMatrix (1 / 80)) (diagKernelMatrix (1 / 80))
      (1 / 10) (1 / 10) (1 / 200) (1 / 2) (1 / 6) (1 / 6) kkInitialDensity
    ∃ C ≥ 0,
      0 < densityVecL1Norm kkInitialDensity ∧
      0 < densityVecLInftyNorm kkInitialDensity ∧
      0 < kernelDxNorm (diagKernelMatrix (1 / 80)) ∧
      0 < kernelDyNorm (diagKernelMatrix (1 / 80)) ∧
      ∀ t : ℝ, 0 ≤ t →
        (∀ (k : Fin 2) (z : ℝ × ℝ), 0 ≤ u k t z) ∧
        densityVecL1Norm (fun k ↦ u k t) = densityVecL1Norm (fun k ↦ u k 0) ∧
        densityVecL1Norm (fun k ↦ u k t) = densityVecL1Norm kkInitialDensity ∧
        0 < densityVecL1Norm (fun k ↦ u k t) ∧
        densityVecLInftyNorm (fun k ↦ u k t) ≤
          densityVecLInftyNorm (fun k ↦ u k 0) * Real.exp (C * t) ∧
        densityVecLInftyNorm (fun k ↦ u k t) ≤
          densityVecLInftyNorm kkInitialDensity * Real.exp (C * t) := by
  intro u
  have hr : (0 : ℝ) < 1 / 80 := by norm_num
  have hdx : (0 : ℝ) < 1 / 10 := by norm_num
  have hdt : (0 : ℝ) < 1 / 200 := by norm_num
  have hθ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hθ1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdxM : (1 / 10 : ℝ) ≤ 1 / (3 * 1) := by norm_num
  obtain ⟨C, hC, hLinf⟩ := linfty_stability_soApprox
    initialDensityReg_kkInitialDensity nonlocalFluxReg_coupledNonlocalFlux
    nonlocalFluxGrowth_coupledNonlocalFlux (kernelReg_diagKernelMatrix hr)
  refine ⟨C, hC, densityVecL1Norm_kkInitialDensity_pos, densityVecLInftyNorm_kkInitialDensity_pos,
    kernelDxNorm_diagKernelMatrix_pos hr, kernelDyNorm_diagKernelMatrix_pos hr, fun t ht ↦ ?_⟩
  have hpos : ∀ (k : Fin 2) (z : ℝ × ℝ), 0 ≤ u k t z :=
    fun k z ↦ positivity_soApprox hdx hdx hdt hθ0 hθ1
      nonlocalFluxReg_coupledNonlocalFlux nonlocalFluxGrowth_coupledNonlocalFlux
      hdxM hdxM cfl2D_coupledNonlocalFlux initialDensityReg_kkInitialDensity k ht z
  have hl1 := l1_stability_soApprox_vec (η := diagKernelMatrix (1 / 80))
    (ν := diagKernelMatrix (1 / 80)) hdx hdx hdt hθ0 hθ1
    nonlocalFluxReg_coupledNonlocalFlux nonlocalFluxGrowth_coupledNonlocalFlux
    hdxM hdxM cfl2D_coupledNonlocalFlux initialDensityReg_kkInitialDensity ht
  have hli := hLinf (1 / 10) (1 / 10) (1 / 200) (1 / 2) (1 / 6) (1 / 6)
    hdx hdx hdt hθ0 hθ1 hdxM hdxM cfl2D_coupledNonlocalFlux t ht
  exact ⟨hpos, hl1.1, hl1.2, hl1.2.symm ▸ densityVecL1Norm_kkInitialDensity_pos, hli.1, hli.2⟩

end JointInstantiation

end Papers.arxiv_2412_18475
