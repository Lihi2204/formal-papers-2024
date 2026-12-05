module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10434.BoundaryLimit
public import Papers.arxiv_2401_10434.Kernel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# Radial Kernel Shell Bounds and Almost-Everywhere Radial Boundary Limits

This module derives the almost-everywhere radial boundary convergence needed for the Heinz-type
lemma (Section 2 of Boyong Long, *"Some coefficient estimates on complex valued kernel
$\alpha$-harmonic mappings"*, `arXiv:2401.10434`):

- `norm_poissonKernelAlpha_le`: uniform shell estimate
  $|\mathcal{P}_\alpha(r e^{-it})| \le C_\alpha (1 - r)^{\alpha+1} / (1 - r + |t|)^{\alpha+2}$
  for $\alpha > -1$, $r \in [1/2, 1)$, and $|t| \le \pi$.
- `locallyIntegrable_of_periodic_integrableOn`: a $T$-periodic function integrable on $(0, T]$ is
  locally integrable on $\mathbb{R}$.
- `ae_tendsto_radial_of_poissonKernelAlpha`: at every Lebesgue point of a $2\pi$-periodic
  integrable boundary function $f$ (hence a.e. on $\mathbb{R}$), the $\mathcal{P}_\alpha$-Poisson
  integral satisfies $u(r e^{i\theta}) \to f(\theta)$ as $r \to 1^-$.
- `exists_boundaryFunc_of_injOn_image_eq`: for a univalent $\alpha$-harmonic self-map $u$ with
  $u(\mathbb{D}) = \mathbb{D}$, extracts a $2\pi$-periodic everywhere-unimodular boundary function
  $f$ satisfying the Fourier formulas (2.7)--(2.8), $L^2$ convergence, Poisson integral (2.6), and
  almost-everywhere radial convergence $u(r e^{i\theta}) \to f(\theta)$.

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2401_10434

/-! ### Uniform Kernel Estimate on $[-\pi, \pi]$ -/

private lemma norm_one_sub_mul_exp_sq (r t : ℝ) :
    ‖1 - (r : ℂ) * Complex.exp (-Complex.I * t)‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * (Real.sin (t / 2)) ^ 2 := by
  have hexp : (-Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hre : (1 - (r : ℂ) * Complex.exp (-Complex.I * t)).re = 1 - r * Real.cos t := by
    rw [hexp, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im]
  have him : (1 - (r : ℂ) * Complex.exp (-Complex.I * t)).im = r * Real.sin t := by
    rw [hexp, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hhalf : 1 - Real.cos t = 2 * (Real.sin (t / 2)) ^ 2 := by
    have hc := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hc
    linarith [Real.sin_sq_add_cos_sq (t / 2)]
  calc (1 - r * Real.cos t) * (1 - r * Real.cos t) + (r * Real.sin t) * (r * Real.sin t)
      = 1 - 2 * r * Real.cos t + r ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    _ = 1 - 2 * r * Real.cos t + r ^ 2 * 1 := by rw [hcs]
    _ = (1 - r) ^ 2 + 2 * r * (1 - Real.cos t) := by ring
    _ = (1 - r) ^ 2 + 2 * r * (2 * (Real.sin (t / 2)) ^ 2) := by rw [hhalf]
    _ = (1 - r) ^ 2 + 4 * r * (Real.sin (t / 2)) ^ 2 := by ring

private lemma abs_div_pi_le_abs_sin_half {t : ℝ} (ht : |t| ≤ Real.pi) :
    |t| / Real.pi ≤ |Real.sin (t / 2)| := by
  have hhalf : |t| / 2 ≤ Real.pi / 2 := by linarith
  have hsin := Real.mul_le_sin (by positivity : 0 ≤ |t| / 2) hhalf
  have hlhs : 2 / Real.pi * (|t| / 2) = |t| / Real.pi := by
    field_simp [Real.pi_pos.ne']
  rw [hlhs] at hsin
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at hsin ⊢
    have hnn : 0 ≤ Real.sin (t / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg ht0 ▸ ht])
    rwa [abs_of_nonneg hnn]
  · rw [abs_of_nonpos ht0] at hsin ⊢
    have hnn : 0 ≤ Real.sin (-t / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonpos ht0 ▸ ht])
    have heq : Real.sin (-t / 2) = -Real.sin (t / 2) := by
      rw [show -t / 2 = -(t / 2) by ring, Real.sin_neg]
    rw [heq] at hsin
    exact hsin.trans (neg_le_abs _)

private lemma one_sub_add_abs_div_pi_le_norm {r t : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (ht : |t| ≤ Real.pi) :
    (1 - r + |t|) / Real.pi ≤ ‖1 - (r : ℂ) * Complex.exp (-Complex.I * t)‖ := by
  have hsin_abs := abs_div_pi_le_abs_sin_half ht
  have hsin_sq : (|t| / Real.pi) ^ 2 ≤ (Real.sin (t / 2)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hsin_abs 2
    rwa [sq_abs] at h1
  have hpi2 : 2 ≤ Real.pi ^ 2 := by
    have hp := Real.pi_gt_three
    nlinarith
  have hpi2_pos : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  have h2div : 2 / Real.pi ^ 2 ≤ 1 := (div_le_one hpi2_pos).mpr hpi2
  have hsq_bound : ((1 - r + |t|) / Real.pi) ^ 2 ≤
      (1 - r) ^ 2 + 4 * r * (Real.sin (t / 2)) ^ 2 := by
    have h1 : (1 - r + |t|) ^ 2 ≤ 2 * ((1 - r) ^ 2 + |t| ^ 2) := by
      nlinarith [sq_nonneg ((1 - r) - |t|)]
    have h2 : ((1 - r + |t|) / Real.pi) ^ 2 ≤
        (2 / Real.pi ^ 2) * (1 - r) ^ 2 + 2 * (|t| / Real.pi) ^ 2 := by
      rw [div_pow]
      calc (1 - r + |t|) ^ 2 / Real.pi ^ 2
          ≤ (2 * ((1 - r) ^ 2 + |t| ^ 2)) / Real.pi ^ 2 := by gcongr
        _ = (2 / Real.pi ^ 2) * (1 - r) ^ 2 + 2 * (|t| / Real.pi) ^ 2 := by ring
    have h3 : (2 / Real.pi ^ 2) * (1 - r) ^ 2 ≤ (1 - r) ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) h2div
    have h4 : 2 * (|t| / Real.pi) ^ 2 ≤ 4 * r * (Real.sin (t / 2)) ^ 2 := by
      calc 2 * (|t| / Real.pi) ^ 2
          ≤ 2 * (Real.sin (t / 2)) ^ 2 := by gcongr
        _ ≤ (4 * r) * (Real.sin (t / 2)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  rw [← norm_one_sub_mul_exp_sq r t] at hsq_bound
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_bound

/-- Uniform shell upper bound for the Poisson-type kernel: for $\alpha > -1$,
$r \in [1/2, 1)$, and $|t| \le \pi$,
$\|\mathcal{P}_\alpha(r e^{-it})\| \le 2^{\alpha+1}\pi^{\alpha+2}
\frac{(1 - r)^{\alpha+1}}{(1 - r + |t|)^{\alpha+2}}$. -/
theorem norm_poissonKernelAlpha_le {α : ℝ} (hα : -1 < α) {r t : ℝ} (hr0 : 1 / 2 ≤ r)
    (hr1 : r < 1) (ht : |t| ≤ Real.pi) :
    ‖poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * t))‖ ≤
      (2 ^ (α + 1) * Real.pi ^ (α + 2)) * (1 - r) ^ (α + 1) / (1 - r + |t|) ^ (α + 2) := by
  let w : ℂ := (r : ℂ) * Complex.exp (-Complex.I * t)
  have hr_nn : 0 ≤ r := by linarith
  have hw_norm : ‖w‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn,
      show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hstar_norm : ‖1 - star w‖ = ‖1 - w‖ := by
    rw [show (1 - star w : ℂ) = star (1 - w) by simp, norm_star]
  have hlow := one_sub_add_abs_div_pi_le_norm hr0 hr1 ht
  have hw_pos : 0 < ‖1 - w‖ := lt_of_lt_of_le (by positivity) hlow
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hnorm_eq : ‖poissonKernelAlpha α w‖ = (1 - r ^ 2) ^ (α + 1) / ‖1 - w‖ ^ (α + 2) := by
    rw [poissonKernelAlpha_apply, hw_norm, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg h1r2_pos.le _), norm_mul, Complex.norm_cpow_real,
      hstar_norm]
    congr 1
    nth_rw 1 [← Real.rpow_one ‖1 - w‖]
    rw [← Real.rpow_add hw_pos, show 1 + (α + 1) = α + 2 by ring]
  have hnum : (1 - r ^ 2) ^ (α + 1) ≤ (1 - r) ^ (α + 1) * 2 ^ (α + 1) := by
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring,
      Real.mul_rpow h1r_pos.le (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h1r_pos.le _)
    exact Real.rpow_le_rpow (by linarith) (by linarith) hα1.le
  have hden : (1 - r + |t|) ^ (α + 2) / Real.pi ^ (α + 2) ≤ ‖1 - w‖ ^ (α + 2) := by
    rw [← Real.div_rpow (by positivity) Real.pi_pos.le]
    exact Real.rpow_le_rpow (by positivity) hlow hα2.le
  have hden_pos : 0 < (1 - r + |t|) ^ (α + 2) / Real.pi ^ (α + 2) := by positivity
  rw [hnorm_eq]
  calc (1 - r ^ 2) ^ (α + 1) / ‖1 - w‖ ^ (α + 2)
      ≤ ((1 - r) ^ (α + 1) * 2 ^ (α + 1)) /
          ((1 - r + |t|) ^ (α + 2) / Real.pi ^ (α + 2)) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = (2 ^ (α + 1) * Real.pi ^ (α + 2)) * (1 - r) ^ (α + 1) / (1 - r + |t|) ^ (α + 2) := by
        rw [div_div_eq_mul_div]; ring

/-! ### Local Integrability of Periodic Functions and Lebesgue Point Radial Convergence -/

/-- A $T$-periodic function ($T > 0$) that is integrable on $(0, T]$ is locally integrable on
$\mathbb{R}$. -/
theorem locallyIntegrable_of_periodic_integrableOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {T : ℝ} (hf_per : Function.Periodic f T) (hT : 0 < T)
    (hf_int : IntegrableOn f (Set.Ioc 0 T) volume) :
    LocallyIntegrable f volume := by
  rw [MeasureTheory.locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨N, hNR⟩ := exists_nat_ge (max R 0 / T)
  have hRT : max R 0 ≤ (N : ℝ) * T := (div_le_iff₀ hT).mp hNR
  let S : Set ℝ := ⋃ m ∈ Finset.Ico (-(N : ℤ) - 1) ((N : ℤ) + 1),
    Set.Ioc ((m : ℝ) * T) (((m + 1 : ℤ) : ℝ) * T)
  have hKS : K ⊆ S := by
    intro x hx
    have hx_norm : |x| ≤ R := by
      have := hKR hx
      rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    have hx_bd : -((N : ℝ) * T) ≤ x ∧ x ≤ (N : ℝ) * T := by
      have h1 : -R ≤ x := (abs_le.mp hx_norm).1
      have h2 : x ≤ R := (abs_le.mp hx_norm).2
      exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
    let m : ℤ := ⌈x / T⌉ - 1
    have hm_lo : (m : ℝ) * T < x := by
      have hm_eq : (m : ℝ) = (⌈x / T⌉ : ℝ) - 1 := by simp [m]
      rw [hm_eq]
      have hlt2 : (⌈x / T⌉ : ℝ) - 1 < x / T := by
        have := Int.ceil_lt_add_one (x / T)
        linarith
      have hmul := mul_lt_mul_of_pos_right hlt2 hT
      rwa [div_mul_cancel₀ _ hT.ne'] at hmul
    have hm_hi : x ≤ ((m + 1 : ℤ) : ℝ) * T := by
      have hm1 : ((m + 1 : ℤ) : ℝ) = (⌈x / T⌉ : ℝ) := by simp [m]
      rw [hm1]
      have hle : x / T ≤ (⌈x / T⌉ : ℝ) := Int.le_ceil (x / T)
      calc x = (x / T) * T := (div_mul_cancel₀ _ hT.ne').symm
        _ ≤ (⌈x / T⌉ : ℝ) * T := mul_le_mul_of_nonneg_right hle hT.le
    have hm_mem : m ∈ Finset.Ico (-(N : ℤ) - 1) ((N : ℤ) + 1) := by
      rw [Finset.mem_Ico]
      have hdiv_lo : ((-(N : ℤ) : ℤ) : ℝ) ≤ x / T := by
        rw [Int.cast_neg, Int.cast_natCast, le_div_iff₀ hT]
        linarith [hx_bd.1]
      have hdiv_hi : x / T ≤ ((N : ℤ) : ℝ) := by
        rw [Int.cast_natCast, div_le_iff₀ hT]
        exact hx_bd.2
      have hceil_lo : -(N : ℤ) ≤ ⌈x / T⌉ := Int.cast_le.mp (hdiv_lo.trans (Int.le_ceil (x / T)))
      have hceil_hi : ⌈x / T⌉ ≤ (N : ℤ) := Int.ceil_le.mpr hdiv_hi
      dsimp only [m]
      omega
    exact Set.mem_biUnion hm_mem ⟨hm_lo, hm_hi⟩
  have hS_int : IntegrableOn f S volume := by
    refine MeasureTheory.integrableOn_finset_iUnion.mpr fun m _ ↦ ?_
    let g : ℝ → ℝ := fun x ↦ x + (m : ℝ) * T
    have hmp : MeasurePreserving g volume volume := measurePreserving_add_right volume ((m : ℝ) * T)
    have hcomp : IntegrableOn (f ∘ g) (Set.Ioc 0 T) volume := by
      refine hf_int.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
      dsimp only [Function.comp_apply, g]
      rw [← zsmul_eq_mul, hf_per.zsmul]
    have himg : g '' Set.Ioc 0 T = Set.Ioc ((m : ℝ) * T) (((m + 1 : ℤ) : ℝ) * T) := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioc, g]
      constructor
      · rintro ⟨x, ⟨hx0, hxT⟩, rfl⟩
        refine ⟨by linarith, ?_⟩
        push_cast; linarith
      · intro ⟨hy1, hy2⟩
        refine ⟨y - (m : ℝ) * T, ⟨by linarith, ?_⟩, sub_add_cancel y _⟩
        push_cast at hy2; linarith
    rw [← himg]
    exact (hmp.integrableOn_image (MeasurableEquiv.addRight ((m : ℝ) * T)).measurableEmbedding).mpr
      hcomp
  exact hS_int.mono_set hKS

/-- Almost-everywhere radial boundary convergence for the $\mathcal{P}_\alpha$-Poisson integral of
any $2\pi$-periodic integrable function: $u(r e^{i\theta}) \to f(\theta)$ as $r \to 1^-$ at
every Lebesgue point of $f$, hence for a.e. $\theta \in \mathbb{R}$. -/
theorem ae_tendsto_radial_of_poissonKernelAlpha {α : ℝ} (hα : -1 < α) {u : ℂ → ℂ}
    {f : ℝ → ℂ} (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_int : IntegrableOn f (Set.Ioc 0 (2 * Real.pi)) volume)
    (hpoisson : ∀ z ∈ Complex.openUnitDisk, u z = (2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * f φ) :
    ∀ᵐ θ : ℝ, Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam θ))
      (𝓝[<] 1) (𝓝 (f θ)) := by
  have hf_loc : LocallyIntegrable f volume :=
    locallyIntegrable_of_periodic_integrableOn hf_per Real.two_pi_pos hf_int
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume hf_loc
  filter_upwards [hleb] with θ hθ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C_α : ℝ := 2 ^ (α + 1) * Real.pi ^ (α + 2)
  have hC_pos : 0 < C_α := by positivity
  let q : ℝ := (2 : ℝ) ^ (-(α + 1))
  have hq_pos : 0 < q := by positivity
  have hα1 : 0 < α + 1 := by linarith
  have hq_lt : q < 1 := by
    dsimp only [q]
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hα1)
  let K_fac : ℝ := C_α * (2 + 4 / (1 - q))
  have hK_pos : 0 < K_fac := by
    have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
    positivity
  let ε' : ℝ := ε * Real.pi / (2 * K_fac)
  have hε'_pos : 0 < ε' := by positivity
  have hev_avg : ∀ᶠ s : ℝ in 𝓝[>] 0,
      dist (⨍ y in closedBall θ s, ‖f y - f θ‖) 0 < ε' :=
    (Metric.tendsto_nhds.mp hθ) ε' hε'_pos
  obtain ⟨s₁, hs₁_pos, hs₁⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hev_avg
  let s₀ : ℝ := min (s₁ / 2) (Real.pi / 2)
  have hs₀_pos : 0 < s₀ := lt_min (half_pos hs₁_pos) (half_pos Real.pi_pos)
  have hs₀_pi : s₀ ≤ Real.pi / 2 := min_le_right _ _
  have hs₀_s₁ : s₀ < s₁ := (min_le_left _ _).trans_lt (half_lt_self hs₁_pos)
  have hball_bd : ∀ s ∈ Set.Ioc (0 : ℝ) s₀,
      ∫ t in closedBall (0 : ℝ) s, ‖f (θ + t) - f θ‖ ≤ 2 * s * ε' := by
    intro s hs
    have hs_mem : s ∈ Set.Ioo 0 s₁ := ⟨hs.1, hs.2.trans_lt hs₀_s₁⟩
    have havg : dist (⨍ y in closedBall θ s, ‖f y - f θ‖) 0 < ε' := hs₁ hs_mem
    have havg_nn : 0 ≤ ⨍ y in closedBall θ s, ‖f y - f θ‖ := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg havg_nn] at havg
    have hvol : volume.real (closedBall θ s) = 2 * s := by
      rw [Measure.real, Real.volume_closedBall, ENNReal.toReal_ofReal (by linarith [hs.1])]
    rw [setAverage_eq, hvol, smul_eq_mul] at havg
    have hinv_le : ∫ y in closedBall θ s, ‖f y - f θ‖ ≤ 2 * s * ε' := by
      have h2s_pos : 0 < 2 * s := by linarith [hs.1]
      exact ((inv_mul_lt_iff₀ h2s_pos).mp havg).le
    have hshift : ∫ t in closedBall (0 : ℝ) s, ‖f (θ + t) - f θ‖ =
        ∫ y in closedBall θ s, ‖f y - f θ‖ := by
      let g : ℝ → ℝ := fun t ↦ θ + t
      have hmp : MeasurePreserving g volume volume := measurePreserving_add_left volume θ
      have himg : g '' closedBall (0 : ℝ) s = closedBall θ s := by
        ext y
        simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, Real.dist_eq, g]
        constructor
        · rintro ⟨t, ht, rfl⟩
          simpa [add_sub_cancel_left] using ht
        · intro hy
          exact ⟨y - θ, by simpa using hy, add_sub_cancel θ y⟩
      rw [← himg, hmp.setIntegral_image_emb
        (MeasurableEquiv.addLeft θ).measurableEmbedding (fun y ↦ ‖f y - f θ‖)]
    rw [hshift]
    exact hinv_le
  have hf_sub_int : IntegrableOn (fun t : ℝ ↦ ‖f (θ + t) - f θ‖)
      (Set.Ioc (-Real.pi) Real.pi) volume := by
    have hf_cc : IntegrableOn f (Set.Icc (θ - Real.pi) (θ + Real.pi)) volume :=
      hf_loc.integrableOn_isCompact isCompact_Icc
    have hf_sub : IntegrableOn (fun y : ℝ ↦ f y - f θ)
        (Set.Icc (θ - Real.pi) (θ + Real.pi)) volume :=
      hf_cc.sub (integrableOn_const (by simp))
    let g : ℝ → ℝ := fun t ↦ θ + t
    have hmp : MeasurePreserving g volume volume := measurePreserving_add_left volume θ
    have himg : g '' Set.Icc (-Real.pi) Real.pi = Set.Icc (θ - Real.pi) (θ + Real.pi) := by
      ext y
      simp only [Set.mem_image, Set.mem_Icc, g]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨by linarith, by linarith⟩
      · intro hy
        exact ⟨y - θ, ⟨by linarith, by linarith⟩, add_sub_cancel θ y⟩
    have hcomp : IntegrableOn ((fun y : ℝ ↦ f y - f θ) ∘ g)
        (Set.Icc (-Real.pi) Real.pi) volume :=
      (hmp.integrableOn_image (MeasurableEquiv.addLeft θ).measurableEmbedding).mp
        (himg.symm ▸ hf_sub)
    exact IntegrableOn.mono_set hcomp.norm Set.Ioc_subset_Icc_self
  let I_tot : ℝ := ∫ t in Set.Ioc (-Real.pi) Real.pi, ‖f (θ + t) - f θ‖
  have hI_tot_nn : 0 ≤ I_tot := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
  have hdiff_lim : Tendsto (fun r : ℝ ↦
      (2 * Real.pi)⁻¹ * (C_α * (1 - r) ^ (α + 1) / s₀ ^ (α + 2)) * I_tot) (𝓝[<] 1) (𝓝 0) := by
    have h1r : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_sub_left (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds
    have hrpow : Tendsto (fun r : ℝ ↦ (1 - r) ^ (α + 1)) (𝓝[<] 1) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hα1.ne'] using
        ((Real.continuous_rpow_const hα1.le).tendsto 0).comp h1r
    have hmul := ((tendsto_const_nhds (x := C_α)).mul hrpow).div_const (s₀ ^ (α + 2))
      |>.const_mul (2 * Real.pi)⁻¹ |>.mul_const I_tot
    simpa [mul_assoc, mul_zero] using hmul
  have hev_out : ∀ᶠ r : ℝ in 𝓝[<] 1,
      (2 * Real.pi)⁻¹ * (C_α * (1 - r) ^ (α + 1) / s₀ ^ (α + 2)) * I_tot < ε / 2 :=
    hdiff_lim.eventually (gt_mem_nhds (half_pos hε))
  have hev_r : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      max (1 / 2) (1 - s₀ / 2) < r ∧ r < 1 := by
    have hmax_lt : max (1 / 2) (1 - s₀ / 2) < 1 := max_lt (by norm_num) (by linarith)
    exact Ioo_mem_nhdsLT hmax_lt
  filter_upwards [hev_r, hev_out] with r hr_bd hr_out
  obtain ⟨hr_lo, hr_hi⟩ := hr_bd
  have hr12 : 1 / 2 ≤ r := (le_max_left _ _).trans hr_lo.le
  have hr_s0 : 1 - s₀ / 2 < r := (le_max_right _ _).trans_lt hr_lo
  have hδ_pos : 0 < 1 - r := sub_pos.mpr hr_hi
  have hδ_lt_s0 : 1 - r < s₀ := by linarith
  let δ : ℝ := 1 - r
  let z : ℂ := (r : ℂ) * Complex.unitCircleParam θ
  have hz_disk : z ∈ Complex.openUnitDisk := by
    rw [Complex.mem_openUnitDisk_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), Complex.norm_unitCircleParam, mul_one]
    exact hr_hi
  have h_one_int := poissonKernelAlpha_integral_eq_one hα hz_disk
  have hK_cont : Continuous (fun φ : ℝ ↦
      poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ))) := by
    simp_rw [poissonKernelAlpha_apply]
    have harg_cont : Continuous (fun φ : ℝ ↦ z * Complex.exp (-Complex.I * (φ : ℂ))) := by
      fun_prop
    have hw_norm (φ : ℝ) : ‖z * Complex.exp (-Complex.I * φ)‖ = r := by
      dsimp only [z]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ r),
        Complex.norm_unitCircleParam, mul_one,
        show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    refine Continuous.div ?_ ?_ fun φ ↦ ?_
    · exact Complex.continuous_ofReal.comp
        ((Real.continuous_rpow_const hα1.le).comp (continuous_const.sub (harg_cont.norm.pow 2)))
    · refine Continuous.mul (continuous_const.sub harg_cont) ?_
      refine Continuous.cpow (continuous_const.sub (Complex.continuous_conj.comp harg_cont))
        continuous_const fun φ ↦ ?_
      have hre : 0 < (1 - star (z * Complex.exp (-Complex.I * φ))).re := by
        have hle := Complex.re_le_norm (star (z * Complex.exp (-Complex.I * φ)))
        rw [norm_star, hw_norm φ] at hle
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
    · have h1w : (1 - z * Complex.exp (-Complex.I * φ)) ≠ 0 := by
        intro h0
        have hnorm1 : ‖z * Complex.exp (-Complex.I * φ)‖ = 1 := by
          rw [sub_eq_zero.mp h0 |>.symm, norm_one]
        linarith [hw_norm φ]
      have h2w : (1 - star (z * Complex.exp (-Complex.I * φ))) ≠ 0 := by
        intro h0
        have hnorm1 : ‖star (z * Complex.exp (-Complex.I * φ))‖ = 1 := by
          rw [sub_eq_zero.mp h0 |>.symm, norm_one]
        rw [norm_star] at hnorm1; linarith [hw_norm φ]
      exact mul_ne_zero h1w (Complex.cpow_ne_zero_iff.mpr (Or.inl h2w))
  have hf_ii : IntervalIntegrable f volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr hf_int
  have h_prod_ii : IntervalIntegrable (fun φ : ℝ ↦
      poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * f φ) volume 0 (2 * Real.pi) :=
    hf_ii.continuousOn_mul hK_cont.continuousOn
  have h_const_ii : IntervalIntegrable (fun φ : ℝ ↦
      poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * f θ) volume 0 (2 * Real.pi) :=
    (hK_cont.mul continuous_const).intervalIntegrable 0 (2 * Real.pi)
  have hsub_eq : u z - f θ = (2 * Real.pi : ℂ)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * (f φ - f θ) := by
    have hu := hpoisson z hz_disk
    have hfc : f θ = (2 * Real.pi : ℂ)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * f θ := by
      rw [intervalIntegral.integral_mul_const]
      calc f θ = 1 * f θ := (one_mul _).symm
        _ = ((2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
              poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ))) * f θ := by
            rw [h_one_int]
        _ = _ := by ring
    conv_lhs => rw [hu, hfc]
    have hsub_fn : (fun φ : ℝ ↦
        poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * (f φ - f θ)) =
        fun φ : ℝ ↦ poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * f φ -
          poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * f θ := by
      ext φ; ring
    rw [hsub_fn, intervalIntegral.integral_sub h_prod_ii h_const_ii]
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hper_g : Function.Periodic (fun φ : ℝ ↦
      poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * (f φ - f θ)) (2 * Real.pi) := by
    intro φ
    dsimp only
    have hexp : Complex.exp (-Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (φ : ℂ)) := by
      rw [show -Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (φ : ℂ) + (-(1 : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, hf_per φ]
  have hshift_int : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * (f φ - f θ)) =
      ∫ t in (-Real.pi)..Real.pi,
        poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * t)) * (f (θ + t) - f θ) := by
    have hp := hper_g.intervalIntegral_add_eq 0 (θ - Real.pi)
    rw [zero_add, show θ - Real.pi + 2 * Real.pi = θ + Real.pi by ring] at hp
    rw [hp]
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun φ ↦ poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * (f φ - f θ)) θ
      (a := -Real.pi) (b := Real.pi)
    rw [show θ + -Real.pi = θ - Real.pi by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 2
    dsimp only [z]
    rw [Complex.unitCircleParam_def, mul_assoc, ← Complex.exp_add]
    congr 1; congr 1; push_cast; ring
  have hnorm_le : ‖u z - f θ‖ ≤ (2 * Real.pi)⁻¹ *
      ∫ t in Set.Ioc (-Real.pi) Real.pi,
        ‖poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * t))‖ * ‖f (θ + t) - f θ‖ := by
    rw [hsub_eq, hshift_int, norm_mul, norm_inv,
      show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t : ℝ ↦ poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * t)) *
        (f (θ + t) - f θ)) (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_pos])
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at hle
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    refine hle.trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ norm_mul _ _
  let H : ℝ → ℝ := fun t ↦
    ‖poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * t))‖ * ‖f (θ + t) - f θ‖
  have hH_nn : ∀ t, 0 ≤ H t := fun t ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hK_r_cont : Continuous (fun t : ℝ ↦
      ‖poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * t))‖) := by
    simp_rw [poissonKernelAlpha_apply]
    have harg_cont : Continuous (fun t : ℝ ↦ (r : ℂ) * Complex.exp (-Complex.I * (t : ℂ))) := by
      fun_prop
    refine Continuous.norm (Continuous.div ?_ ?_ fun t ↦ ?_)
    · exact Complex.continuous_ofReal.comp
        ((Real.continuous_rpow_const hα1.le).comp (continuous_const.sub (harg_cont.norm.pow 2)))
    · refine Continuous.mul (continuous_const.sub harg_cont) ?_
      refine Continuous.cpow (continuous_const.sub (Complex.continuous_conj.comp harg_cont))
        continuous_const fun t ↦ ?_
      have hw_norm : ‖(r : ℂ) * Complex.exp (-Complex.I * t)‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hre : 0 < (1 - star ((r : ℂ) * Complex.exp (-Complex.I * t))).re := by
        have hle := Complex.re_le_norm (star ((r : ℂ) * Complex.exp (-Complex.I * t)))
        rw [norm_star] at hle
        simp only [Complex.sub_re, Complex.one_re]
        linarith [hw_norm]
      exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
    · have hw_norm : ‖(r : ℂ) * Complex.exp (-Complex.I * t)‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1w : (1 - (r : ℂ) * Complex.exp (-Complex.I * t)) ≠ 0 := by
        intro h0
        have hnorm1 : ‖(r : ℂ) * Complex.exp (-Complex.I * t)‖ = 1 := by
          rw [sub_eq_zero.mp h0 |>.symm, norm_one]
        linarith
      have h2w : (1 - star ((r : ℂ) * Complex.exp (-Complex.I * t))) ≠ 0 := by
        intro h0
        have hnorm1 : ‖star ((r : ℂ) * Complex.exp (-Complex.I * t))‖ = 1 := by
          rw [sub_eq_zero.mp h0 |>.symm, norm_one]
        rw [norm_star] at hnorm1; linarith
      exact mul_ne_zero h1w (Complex.cpow_ne_zero_iff.mpr (Or.inl h2w))
  have hH_int_Ioc : IntegrableOn H (Set.Ioc (-Real.pi) Real.pi) volume := by
    obtain ⟨M_K, hMK⟩ :=
      (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
        hK_r_cont.continuousOn
    refine hf_sub_int.bdd_mul (c := M_K) hK_r_cont.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun t ht ↦ hMK t (Set.Ioc_subset_Icc_self ht)
  let S_in : Set ℝ := closedBall (0 : ℝ) s₀
  let S_out : Set ℝ := Set.Ioc (-Real.pi) Real.pi \ S_in
  have hS_in_sub : S_in ⊆ Set.Ioc (-Real.pi) Real.pi := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at ht
    exact ⟨by linarith, by linarith⟩
  have hsplit_S : Set.Ioc (-Real.pi) Real.pi = S_in ∪ S_out := by
    ext t
    simp only [S_in, S_out, Set.mem_union, Set.mem_sdiff]
    exact ⟨fun ht ↦ by_cases (fun h ↦ Or.inl h) (fun h ↦ Or.inr ⟨ht, h⟩),
      fun h ↦ h.elim (fun hs ↦ hS_in_sub hs) (fun hs ↦ hs.1)⟩
  have hS_split_int : ∫ t in Set.Ioc (-Real.pi) Real.pi, H t =
      (∫ t in S_in, H t) + ∫ t in S_out, H t := by
    rw [hsplit_S, MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      (measurableSet_Ioc.diff measurableSet_closedBall)
      (hH_int_Ioc.mono_set hS_in_sub) (hH_int_Ioc.mono_set Set.sdiff_subset)]
  have h_out_bd : (2 * Real.pi)⁻¹ * ∫ t in S_out, H t < ε / 2 := by
    have h_pt : ∀ t ∈ S_out,
        H t ≤ (C_α * (1 - r) ^ (α + 1) / s₀ ^ (α + 2)) * ‖f (θ + t) - f θ‖ := by
      intro t ht
      have ht_ioc := ht.1
      have ht_abs : |t| ≤ Real.pi := abs_le.mpr ⟨by linarith [ht_ioc.1], ht_ioc.2⟩
      have ht_gt : s₀ < |t| := by
        by_contra hle
        have hle' := not_lt.mp hle
        exact ht.2 (by simpa [S_in, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
          using hle')
      have hK_le := norm_poissonKernelAlpha_le hα hr12 hr_hi ht_abs
      have hden_le : s₀ ^ (α + 2) ≤ (1 - r + |t|) ^ (α + 2) :=
        Real.rpow_le_rpow hs₀_pos.le (by linarith) (by linarith)
      have hK_s0 : ‖poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * t))‖ ≤
          C_α * (1 - r) ^ (α + 1) / s₀ ^ (α + 2) :=
        hK_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
      exact mul_le_mul_of_nonneg_right hK_s0 (norm_nonneg _)
    have hint_out : ∫ t in S_out, H t ≤
        (C_α * (1 - r) ^ (α + 1) / s₀ ^ (α + 2)) * I_tot := by
      have h1 : ∫ t in S_out, H t ≤
          ∫ t in S_out, (C_α * (1 - r) ^ (α + 1) / s₀ ^ (α + 2)) * ‖f (θ + t) - f θ‖ :=
        setIntegral_mono_on (hH_int_Ioc.mono_set Set.sdiff_subset)
          ((hf_sub_int.mono_set Set.sdiff_subset).const_mul _)
          (measurableSet_Ioc.diff measurableSet_closedBall) h_pt
      have h2 : ∫ t in S_out, ‖f (θ + t) - f θ‖ ≤ I_tot :=
        setIntegral_mono_set hf_sub_int (ae_of_all _ fun _ ↦ norm_nonneg _)
          Set.sdiff_subset.eventuallySubset
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc (2 * Real.pi)⁻¹ * ∫ t in S_out, H t
        ≤ (2 * Real.pi)⁻¹ * ((C_α * (1 - r) ^ (α + 1) / s₀ ^ (α + 2)) * I_tot) :=
          mul_le_mul_of_nonneg_left hint_out (by positivity)
      _ = (2 * Real.pi)⁻¹ * (C_α * (1 - r) ^ (α + 1) / s₀ ^ (α + 2)) * I_tot := by ring
      _ < ε / 2 := hr_out
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
    (eventually_ge_atTop (s₀ / δ))).exists
  have hN_mul : s₀ ≤ 2 ^ N * δ := (div_le_iff₀ hδ_pos).mp hN
  let A₀ : Set ℝ := closedBall (0 : ℝ) δ
  let A : ℕ → Set ℝ := fun k ↦
    (closedBall (0 : ℝ) (2 ^ (k + 1) * δ) \ closedBall (0 : ℝ) (2 ^ k * δ)) ∩ closedBall (0 : ℝ) s₀
  have hA_meas : ∀ k, MeasurableSet (A k) := fun _ ↦
    (measurableSet_closedBall.diff measurableSet_closedBall).inter measurableSet_closedBall
  have hA₀_sub : A₀ ⊆ S_in := closedBall_subset_closedBall hδ_lt_s0.le
  have hA_sub : ∀ k, A k ⊆ S_in := fun _ ↦ Set.inter_subset_right
  have hcover : S_in ⊆ A₀ ∪ ⋃ k ∈ Finset.range N, A k := by
    intro t ht
    by_cases htδ : |t| ≤ δ
    · exact Or.inl
        (by simpa [A₀, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using htδ)
    · right
      have ht_s0 : |t| ≤ s₀ := by
        simpa [S_in, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht
      have hex : ∃ m : ℕ, |t| ≤ 2 ^ m * δ := ⟨N, ht_s0.trans hN_mul⟩
      classical
      let m := Nat.find hex
      have hm_le : |t| ≤ 2 ^ m * δ := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        rw [hm_eq, pow_zero, one_mul] at hm_le
        exact htδ hm_le
      let k := m - 1
      have hmk : m = k + 1 := (Nat.sub_add_cancel hm_pos).symm
      have hkN : k < N := by
        have hmN : m ≤ N := Nat.find_min' hex (ht_s0.trans hN_mul)
        omega
      have hk_gt : 2 ^ k * δ < |t| := by
        by_contra hle
        have := Nat.find_min hex (by omega : k < m)
        exact this (not_lt.mp hle)
      refine Set.mem_biUnion (Finset.mem_range.mpr hkN) ⟨⟨?_, ?_⟩, ht⟩
      · simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, ← hmk] using hm_le
      · simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hk_gt
  have hdisj_A : (Finset.range N : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro t hti htj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hi1 : |t| ≤ 2 ^ (i + 1) * δ := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hti.1.1
      have hj1 : 2 ^ j * δ < |t| := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using htj.1.2
      have hpow : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j :=
        pow_le_pow_right₀ one_le_two (by omega)
      nlinarith [mul_le_mul_of_nonneg_right hpow hδ_pos.le]
    · have hj1 : |t| ≤ 2 ^ (j + 1) * δ := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using htj.1.1
      have hi1 : 2 ^ i * δ < |t| := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hti.1.2
      have hpow : (2 : ℝ) ^ (j + 1) ≤ 2 ^ i :=
        pow_le_pow_right₀ one_le_two (by omega)
      nlinarith [mul_le_mul_of_nonneg_right hpow hδ_pos.le]
  have hdisj_0 : Disjoint A₀ (⋃ k ∈ Finset.range N, A k) := by
    rw [Set.disjoint_left]
    intro t ht0 htu
    have ht_le : |t| ≤ δ := by
      simpa [A₀, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht0
    rcases Set.mem_iUnion₂.mp htu with ⟨k, _, htk⟩
    have ht_gt : 2 ^ k * δ < |t| := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using htk.1.2
    have h12 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    nlinarith [mul_le_mul_of_nonneg_right h12 hδ_pos.le]
  have hU_int : IntegrableOn H (⋃ k ∈ Finset.range N, A k) volume :=
    MeasureTheory.integrableOn_finset_iUnion.mpr fun k _ ↦
      (hH_int_Ioc.mono_set hS_in_sub).mono_set (hA_sub k)
  have hS_in_sum : ∫ t in S_in, H t ≤
      (∫ t in A₀, H t) + ∑ k ∈ Finset.range N, ∫ t in A k, H t := by
    have hmono := setIntegral_mono_set
      ((hH_int_Ioc.mono_set hS_in_sub |>.mono_set hA₀_sub).union hU_int)
      (ae_of_all _ hH_nn) hcover.eventuallySubset
    have hunion := setIntegral_union hdisj_0 (Finset.measurableSet_biUnion _ fun k _ ↦ hA_meas k)
      ((hH_int_Ioc.mono_set hS_in_sub).mono_set hA₀_sub) hU_int
    have hbi := MeasureTheory.integral_biUnion_finset (Finset.range N) (fun k _ ↦ hA_meas k)
      hdisj_A (fun k _ ↦ (hH_int_Ioc.mono_set hS_in_sub).mono_set (hA_sub k))
    linarith
  have hA₀_bd : ∫ t in A₀, H t ≤ 2 * C_α * ε' := by
    have h_pt : ∀ t ∈ A₀, H t ≤ (C_α / δ) * ‖f (θ + t) - f θ‖ := by
      intro t ht
      have ht_abs : |t| ≤ Real.pi := by
        have ht_le : |t| ≤ δ := by
          simpa [A₀, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht
        linarith
      have hK_le := norm_poissonKernelAlpha_le hα hr12 hr_hi ht_abs
      have hden : δ ^ (α + 2) ≤ (1 - r + |t|) ^ (α + 2) :=
        Real.rpow_le_rpow hδ_pos.le (by linarith [abs_nonneg t]) (by linarith)
      have hK_bd : ‖poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * t))‖ ≤
          C_α / δ := by
        have h1 : C_α * δ ^ (α + 1) / (1 - r + |t|) ^ (α + 2) ≤
            C_α * δ ^ (α + 1) / δ ^ (α + 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        have h2 : C_α * δ ^ (α + 1) / δ ^ (α + 2) = C_α / δ := by
          have hden_pow : δ ^ (α + 2) = δ ^ (α + 1) * δ := by
            rw [show α + 2 = (α + 1) + 1 by ring, Real.rpow_add hδ_pos, Real.rpow_one]
          have hpow_ne : δ ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hδ_pos _).ne'
          rw [hden_pow]
          dsimp only [δ]
          field_simp [hδ_pos.ne', hpow_ne]
        exact hK_le.trans (h1.trans_eq h2)
      exact mul_le_mul_of_nonneg_right hK_bd (norm_nonneg _)
    have h1 := setIntegral_mono_on
      ((hH_int_Ioc.mono_set hS_in_sub).mono_set hA₀_sub)
      (((hf_sub_int.mono_set hS_in_sub).mono_set hA₀_sub).const_mul _)
      measurableSet_closedBall h_pt
    rw [integral_const_mul] at h1
    have h2 := hball_bd δ ⟨hδ_pos, hδ_lt_s0.le⟩
    calc ∫ t in A₀, H t ≤ (C_α / δ) * ∫ t in A₀, ‖f (θ + t) - f θ‖ := h1
      _ ≤ (C_α / δ) * (2 * δ * ε') := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * C_α * ε' := by dsimp only [δ]; field_simp [hδ_pos.ne']
  have hA_bd : ∀ k : ℕ, ∫ t in A k, H t ≤ 4 * C_α * ε' * q ^ k := by
    intro k
    have h_pt : ∀ t ∈ A k,
        H t ≤ ((C_α / δ) * (2 : ℝ) ^ (-((k : ℝ) * (α + 2)))) * ‖f (θ + t) - f θ‖ := by
      intro t ht
      have ht_s0 : |t| ≤ s₀ := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht.2
      have ht_abs : |t| ≤ Real.pi := by linarith
      have ht_gt : 2 ^ k * δ < |t| := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht.1.2
      have hK_le := norm_poissonKernelAlpha_le hα hr12 hr_hi ht_abs
      have hden : (2 ^ k * δ) ^ (α + 2) ≤ (1 - r + |t|) ^ (α + 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      have hK_bd : ‖poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * t))‖ ≤
          (C_α / δ) * (2 : ℝ) ^ (-((k : ℝ) * (α + 2))) := by
        have h1 : C_α * δ ^ (α + 1) / (1 - r + |t|) ^ (α + 2) ≤
            C_α * δ ^ (α + 1) / (2 ^ k * δ) ^ (α + 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        have h2 : C_α * δ ^ (α + 1) / (2 ^ k * δ) ^ (α + 2) =
            (C_α / δ) * (2 : ℝ) ^ (-((k : ℝ) * (α + 2))) := by
          have hden_pow : δ ^ (α + 2) = δ ^ (α + 1) * δ := by
            rw [show α + 2 = (α + 1) + 1 by ring, Real.rpow_add hδ_pos, Real.rpow_one]
          have hpow_ne : δ ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hδ_pos _).ne'
          have h2pow_ne : (2 : ℝ) ^ ((k : ℝ) * (α + 2)) ≠ 0 :=
            (Real.rpow_pos_of_pos zero_lt_two _).ne'
          rw [Real.mul_rpow (by positivity) hδ_pos.le,
            show ((2 : ℝ) ^ k) ^ (α + 2) = (2 : ℝ) ^ ((k : ℝ) * (α + 2)) by
              rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two],
            hden_pow, Real.rpow_neg zero_le_two, div_eq_mul_inv, div_eq_mul_inv]
          dsimp only [δ]
          field_simp [hδ_pos.ne', hpow_ne, h2pow_ne]
        exact hK_le.trans (h1.trans_eq h2)
      exact mul_le_mul_of_nonneg_right hK_bd (norm_nonneg _)
    let s_k : ℝ := min s₀ (2 ^ (k + 1) * δ)
    have hsk_mem : s_k ∈ Set.Ioc 0 s₀ := ⟨lt_min hs₀_pos (by positivity), min_le_left _ _⟩
    have hA_sub_sk : A k ⊆ closedBall (0 : ℝ) s_k := by
      intro t ht
      have ht1 : |t| ≤ 2 ^ (k + 1) * δ := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht.1.1
      have ht2 : |t| ≤ s₀ := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht.2
      simpa [s_k, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using le_min ht2 ht1
    have h1 := setIntegral_mono_on
      ((hH_int_Ioc.mono_set hS_in_sub).mono_set (hA_sub k))
      (((hf_sub_int.mono_set hS_in_sub).mono_set (hA_sub k)).const_mul _)
      (hA_meas k) h_pt
    rw [integral_const_mul] at h1
    have h2 : ∫ t in A k, ‖f (θ + t) - f θ‖ ≤ ∫ t in closedBall (0 : ℝ) s_k, ‖f (θ + t) - f θ‖ :=
      setIntegral_mono_set
        ((hf_sub_int.mono_set hS_in_sub).mono_set (closedBall_subset_closedBall (min_le_left _ _)))
        (ae_of_all _ fun _ ↦ norm_nonneg _) hA_sub_sk.eventuallySubset
    have h3 : ∫ t in closedBall (0 : ℝ) s_k, ‖f (θ + t) - f θ‖ ≤ 2 * (2 ^ (k + 1) * δ) * ε' :=
      (hball_bd s_k hsk_mem).trans (by gcongr; exact min_le_right _ _)
    have hmul := h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
    refine hmul.trans_eq ?_
    have hq_pow : (2 : ℝ) ^ (-((k : ℝ) * (α + 2))) * (2 : ℝ) ^ (k + 1) = 2 * q ^ k := by
      have hk1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      rw [hk1, ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(α + 1))) k,
        ← Real.rpow_mul zero_le_two]
      rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc]
      congr 1
      rw [← Real.rpow_add zero_lt_two]
      congr 1
      ring
    calc ((C_α / δ) * (2 : ℝ) ^ (-((k : ℝ) * (α + 2)))) * (2 * (2 ^ (k + 1) * δ) * ε')
        = 2 * C_α * ε' * ((2 : ℝ) ^ (-((k : ℝ) * (α + 2))) * (2 : ℝ) ^ (k + 1)) * (δ / δ) := by
          ring
      _ = 2 * C_α * ε' * (2 * q ^ k) * 1 := by rw [hq_pow, div_self hδ_pos.ne']
      _ = 4 * C_α * ε' * q ^ k := by ring
  have h_sum_q : ∑ k ∈ Finset.range N, q ^ k ≤ (1 - q)⁻¹ := by
    have hts := (hasSum_geometric_of_lt_one hq_pos.le hq_lt)
    exact hts.summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ pow_nonneg hq_pos.le _)
      |>.trans_eq hts.tsum_eq
  have h_in_bd : (2 * Real.pi)⁻¹ * ∫ t in S_in, H t < ε / 2 := by
    have hS_bd : ∫ t in S_in, H t ≤ K_fac * ε' := by
      calc ∫ t in S_in, H t
          ≤ (∫ t in A₀, H t) + ∑ k ∈ Finset.range N, ∫ t in A k, H t := hS_in_sum
        _ ≤ 2 * C_α * ε' + ∑ k ∈ Finset.range N, 4 * C_α * ε' * q ^ k :=
            add_le_add hA₀_bd (Finset.sum_le_sum fun k _ ↦ hA_bd k)
        _ = 2 * C_α * ε' + 4 * C_α * ε' * ∑ k ∈ Finset.range N, q ^ k := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * C_α * ε' + 4 * C_α * ε' * (1 - q)⁻¹ := by
            gcongr
        _ = K_fac * ε' := by
            dsimp only [K_fac]; ring
    have hcalc : (2 * Real.pi)⁻¹ * (K_fac * ε') = ε / 4 := by
      dsimp only [ε']
      field_simp [Real.pi_pos.ne', hK_pos.ne']
      norm_num
    calc (2 * Real.pi)⁻¹ * ∫ t in S_in, H t
        ≤ (2 * Real.pi)⁻¹ * (K_fac * ε') := mul_le_mul_of_nonneg_left hS_bd (by positivity)
      _ = ε / 4 := hcalc
      _ < ε / 2 := by linarith
  have htot : ‖u z - f θ‖ < ε := by
    calc ‖u z - f θ‖
        ≤ (2 * Real.pi)⁻¹ * ∫ t in Set.Ioc (-Real.pi) Real.pi, H t := hnorm_le
      _ = (2 * Real.pi)⁻¹ * (∫ t in S_in, H t) + (2 * Real.pi)⁻¹ * (∫ t in S_out, H t) := by
          rw [hS_split_int, mul_add]
      _ < ε / 2 + ε / 2 := add_lt_add h_in_bd h_out_bd
      _ = ε := add_halves ε
  simpa [Real.dist_eq, Complex.dist_eq, z] using htot

/-! ### Unimodular Boundary Function for Univalent $\alpha$-Harmonic Self-Maps of $\mathbb{D}$ -/

/-- If `u` is $\alpha$-harmonic (`HasAlphaSeries α u c`), injective on `Complex.openUnitDisk`,
and maps `Complex.openUnitDisk` onto itself (`u '' D = D`), then there exists a $2\pi$-periodic
everywhere-unimodular boundary function `f : ℝ → ℂ` (`∀ θ, ‖f θ‖ = 1`) in $L^2((0, 2\pi])$
satisfying the Fourier coefficient formulas (2.7)--(2.8), $L^2$ convergence, the Poisson
integral representation (2.6), and almost-everywhere radial convergence
$u(r e^{i\theta}) \to f(\theta)$ as $r \to 1^-$. -/
theorem exists_boundaryFunc_of_injOn_image_eq {α : ℝ} (hα : -1 < α)
    {u : ℂ → ℂ} {c : ℤ → ℂ} (hu : HasAlphaSeries α u c)
    (hinj : Set.InjOn u Complex.openUnitDisk)
    (himg : u '' Complex.openUnitDisk = Complex.openUnitDisk) :
    ∃ f : ℝ → ℂ, Function.Periodic f (2 * Real.pi) ∧
      (∀ θ : ℝ, ‖f θ‖ = 1) ∧
      MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) ∧
      (∀ k : ℕ, c (k : ℤ) = (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * φ) * f φ) ∧
      (∀ k : ℕ, 1 ≤ k → c (-(k : ℤ)) = (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (kernelP α k 1 : ℂ)⁻¹ * Complex.exp (Complex.I * (k : ℂ) * φ) * f φ) ∧
      Tendsto (fun r : ℝ ↦
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖u ((r : ℂ) * Complex.unitCircleParam φ) - f φ‖ ^ 2)
        (𝓝[<] 1) (𝓝 0) ∧
      (∀ z ∈ Complex.openUnitDisk, u z = (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * f φ) ∧
      (∀ᵐ θ : ℝ, Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam θ))
        (𝓝[<] 1) (𝓝 (f θ))) := by
  have hub_strict : ∀ z ∈ Complex.openUnitDisk, ‖u z‖ < 1 := fun z hz ↦
    Complex.mem_openUnitDisk_iff.mp (himg ▸ Set.mem_image_of_mem u hz)
  have hub : ∀ z ∈ Complex.openUnitDisk, ‖u z‖ ≤ 1 := fun z hz ↦ (hub_strict z hz).le
  obtain ⟨f₀, hf₀_per, hf₀_memLp, hc_pos, hc_neg, hL2, hpoisson⟩ :=
    exists_boundaryFunc_of_hasAlphaSeries_norm_le_one hα hu hub
  have hu_cont : ContinuousOn u Complex.openUnitDisk :=
    (contDiffOn_of_hasAlphaSeries hu).continuousOn
  have hrad := ae_tendsto_radial_of_poissonKernelAlpha hα hf₀_per (hf₀_memLp.integrable one_le_two)
    hpoisson
  have hgt_eps := forall_gt_one_sub_eps_of_injOn_image_eq hu_cont hinj himg
  have h_ae_norm : ∀ᵐ θ : ℝ, ‖f₀ θ‖ = 1 := by
    filter_upwards [hrad] with θ hθ
    have hle1 : ‖f₀ θ‖ ≤ 1 := by
      have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖u ((r : ℂ) * Complex.unitCircleParam θ)‖ ≤ 1 := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have hz : (r : ℂ) * Complex.unitCircleParam θ ∈ Complex.openUnitDisk := by
          rw [Complex.mem_openUnitDisk_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.1.le, Complex.norm_unitCircleParam, mul_one]
          exact hr.2
        exact hub _ hz
      exact le_of_tendsto hθ.norm hev
    have hge1 : 1 ≤ ‖f₀ θ‖ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨r₀, hr₀_nn, hr₀_lt, hr₀⟩ := hgt_eps ε hε
      have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, 1 - ε ≤ ‖u ((r : ℂ) * Complex.unitCircleParam θ)‖ := by
        filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with r hr
        have hr_nn : 0 ≤ r := hr₀_nn.trans hr.1.le
        have hz : (r : ℂ) * Complex.unitCircleParam θ ∈ Complex.openUnitDisk := by
          rw [Complex.mem_openUnitDisk_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr_nn, Complex.norm_unitCircleParam, mul_one]
          exact hr.2
        have hnorm : r₀ < ‖(r : ℂ) * Complex.unitCircleParam θ‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn,
            Complex.norm_unitCircleParam, mul_one]
          exact hr.1
        exact (hr₀ _ hz hnorm).le
      linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hθ.norm hev]
    exact le_antisymm hle1 hge1
  let f : ℝ → ℂ := fun θ ↦ if ‖f₀ θ‖ = 1 then f₀ θ else 1
  have hf_per : Function.Periodic f (2 * Real.pi) := fun θ ↦ by
    dsimp only [f]
    rw [hf₀_per θ]
  have hf_norm : ∀ θ : ℝ, ‖f θ‖ = 1 := fun θ ↦ by
    dsimp only [f]
    by_cases h : ‖f₀ θ‖ = 1
    · simp [h]
    · simp [h]
  have hf_ae : f =ᵐ[volume] f₀ := by
    filter_upwards [h_ae_norm] with θ hθ
    simp [f, hθ]
  have hf_ae_ioc : f =ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] f₀ :=
    ae_restrict_of_ae hf_ae
  have hf_memLp : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    hf₀_memLp.ae_eq hf_ae_ioc.symm
  have hcongr_int (g : ℝ → ℂ) :
      ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ * f φ =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ * f₀ φ := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hf_ae] with φ hφ _
    rw [hφ]
  refine ⟨f, hf_per, hf_norm, hf_memLp, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [hc_pos k, hcongr_int]
  · intro k hk
    rw [hc_neg k hk]
    congr 1
    exact (hcongr_int (fun φ ↦ (kernelP α k 1 : ℂ)⁻¹ * Complex.exp (Complex.I * (k : ℂ) * φ))).symm
  · refine hL2.congr' (Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hf_ae] with φ hφ _
    rw [hφ]
  · intro z hz
    rw [hpoisson z hz, hcongr_int]
  · filter_upwards [hrad, h_ae_norm] with θ hθ hnorm
    simpa [f, hnorm] using hθ

end Papers.arxiv_2401_10434
