module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Myroshnychenko, K. Tatarko, V. Yaskin,
   "Answers to questions of Grünbaum and Loewner", arXiv:2404.15188,
   https://arxiv.org/abs/2404.15188, DOI: https://doi.org/10.1016/j.aim.2024.110081. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15188.HomogFourierInversion

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Pole Gaussian Schwartz Approximation Kernel for the Spherical Radon Formula

Constructs the Gaussian approximate-identity Schwartz family centered at the last standard basis
vector $e_{m+2} \in \mathbb{S}^{m+1}$ under standard Lean axioms on
`EuclideanSpace ℝ (Fin (m + 2))`, computes its angular Fourier transform, pairs it with the
homogeneous Fourier transform of a smooth even $(-(m+1))$-homogeneous function, and establishes
pointwise convergence of the pairing to $\widehat{g}(e_{m+2})$ as $t \to 0^+$.

## Main declarations

- `Papers.«arxiv-2404.15188».poleGaussianSchwartz`
- `Papers.«arxiv-2404.15188».poleGaussianSchwartz_of_nonpos`
- `Papers.«arxiv-2404.15188».poleGaussianSchwartz_apply`
- `Papers.«arxiv-2404.15188».angularFourierSchwartz_poleGaussianSchwartz`
- `Papers.«arxiv-2404.15188».pairing_poleGaussianSchwartz_eq`
- `Papers.«arxiv-2404.15188».tendsto_poleGaussianSchwartz_homogFourier`

## Source correspondence

`main.tex`, Section 2 (`Preliminaries`, lines 136–139,
`\eqref{FR}`): Gaussian approximate-identity test family and distributional pairing limit
used in the proof of Koldobsky's spherical Radon / homogeneous Fourier identity.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal FourierTransform InnerProductSpace NNReal Pointwise Real
  RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2404_15188

/-- The last standard basis vector $e_{m+2} \in \mathbb{R}^{m+2}$ as a unit-sphere element. -/
private def poleVec (m : ℕ) : EuclideanSpace ℝ (Fin (m + 2)) :=
  EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ)

private lemma norm_poleVec (m : ℕ) : ‖poleVec m‖ = 1 := by
  simp [poleVec]

private lemma poleVec_ne_zero (m : ℕ) : poleVec m ≠ 0 := by
  intro h0
  have h1 := norm_poleVec m
  simp [h0] at h1

/-! ### Section 1: Pole Gaussian Schwartz family and its angular Fourier transform -/

/-- Normalized Gaussian Schwartz test function of width $t > 0$ centered at the unit vector
$e_{m+2} \in \mathbb{R}^{m+2}$ (and $0$ for $t \le 0$). -/
def poleGaussianSchwartz (m : ℕ) (t : ℝ) : 𝓢(EuclideanSpace ℝ (Fin (m + 2)), ℂ) :=
  if ht : 0 < t then
    let c_norm : ℂ := (((2 * Real.pi * t ^ 2) ^ (-((m + 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ)
    let g_sch : 𝓢(EuclideanSpace ℝ (Fin (m + 2)), ℂ) :=
      SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin (m + 2))) (b := ((2 * t ^ 2)⁻¹ : ℂ))
        (by
          rw [show ((2 * t ^ 2)⁻¹ : ℂ) = (((2 * t ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_re]
          positivity)
    c_norm • (g_sch.compSubConstCLM ℂ (EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ)))
  else 0

/-- For $t \le 0$, `poleGaussianSchwartz m t` vanishes identically. -/
@[simp]
theorem poleGaussianSchwartz_of_nonpos {m : ℕ} {t : ℝ} (ht : t ≤ 0) :
    poleGaussianSchwartz m t = 0 := by
  unfold poleGaussianSchwartz
  exact dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

/-- Pointwise evaluation of `poleGaussianSchwartz m t` for $t > 0$. -/
theorem poleGaussianSchwartz_apply {m : ℕ} {t : ℝ} (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin (m + 2))) :
    poleGaussianSchwartz m t y =
      (((2 * Real.pi * t ^ 2) ^ (-((m + 2 : ℕ) : ℝ) / 2) *
        Real.exp (-(2 * t ^ 2)⁻¹ *
          ‖y - EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ)‖ ^ 2) : ℝ) : ℂ) := by
  unfold poleGaussianSchwartz
  rw [dite_eq_left_of_eq_true (eq_true ht)]
  simp only [smul_apply, SchwartzMap.compSubConstCLM_apply, SchwartzMap.gaussian_apply,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]

/-- Closed-form angular Fourier transform of `poleGaussianSchwartz m t` for $t > 0$:
$\widehat{\psi_t}(x) = e^{-i \langle x, e_{m+2}\rangle} e^{-(t^2 / 2)\|x\|^2}$. -/
theorem angularFourierSchwartz_poleGaussianSchwartz {m : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin (m + 2))) :
    angularFourierSchwartz (poleGaussianSchwartz m t) x =
      Complex.exp (-Complex.I *
          (⟪x, EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ)⟫_ℝ : ℂ)) *
        ((Real.exp (-(t ^ 2 / 2) * ‖x‖ ^ 2) : ℝ) : ℂ) := by
  let d : ℕ := m + 2
  let e : EuclideanSpace ℝ (Fin d) := poleVec m
  change angularFourierSchwartz (poleGaussianSchwartz m t) x =
    Complex.exp (-Complex.I * (⟪x, e⟫_ℝ : ℂ)) * ((Real.exp (-(t ^ 2 / 2) * ‖x‖ ^ 2) : ℝ) : ℂ)
  rw [angularFourierSchwartz_apply]
  have hchg_z : (∫ y : EuclideanSpace ℝ (Fin d),
      poleGaussianSchwartz m t y * Complex.exp (-Complex.I * (⟪x, y⟫_ℝ : ℂ))) =
      (((2 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (⟪x, e⟫_ℝ : ℂ)) *
        ∫ z : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (⟪x, z⟫_ℝ : ℂ)) *
            Complex.exp (-((2 * t ^ 2)⁻¹ : ℂ) * (‖z‖ : ℂ) ^ 2) := by
    have h0 := integral_add_right_eq_self
      (f := fun z : EuclideanSpace ℝ (Fin d) ↦
        poleGaussianSchwartz m t (z + e) * Complex.exp (-Complex.I * (⟪x, z + e⟫_ℝ : ℂ)))
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (-e)
    have h_eq1 : (∫ z : EuclideanSpace ℝ (Fin d),
        poleGaussianSchwartz m t (z + (-e) + e) *
          Complex.exp (-Complex.I * (⟪x, z + (-e) + e⟫_ℝ : ℂ))) =
        ∫ y : EuclideanSpace ℝ (Fin d),
          poleGaussianSchwartz m t y * Complex.exp (-Complex.I * (⟪x, y⟫_ℝ : ℂ)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [add_assoc, neg_add_cancel, add_zero]
    have h_eq2 : (∫ z : EuclideanSpace ℝ (Fin d),
        poleGaussianSchwartz m t (z + e) * Complex.exp (-Complex.I * (⟪x, z + e⟫_ℝ : ℂ))) =
        (((2 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (⟪x, e⟫_ℝ : ℂ)) *
          ∫ z : EuclideanSpace ℝ (Fin d),
            Complex.exp (-Complex.I * (⟪x, z⟫_ℝ : ℂ)) *
              Complex.exp (-((2 * t ^ 2)⁻¹ : ℂ) * (‖z‖ : ℂ) ^ 2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [poleGaussianSchwartz_apply ht (z + e),
        show (EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ)) = e from rfl,
        add_sub_cancel_right, inner_add_right, Complex.ofReal_mul, Complex.ofReal_exp]
      dsimp only [d]
      push_cast
      rw [mul_add, Complex.exp_add]
      ring
    have h0' : (∫ z : EuclideanSpace ℝ (Fin d),
        poleGaussianSchwartz m t (z + (-e) + e) *
          Complex.exp (-Complex.I * (⟪x, z + (-e) + e⟫_ℝ : ℂ))) =
        ∫ z : EuclideanSpace ℝ (Fin d),
          poleGaussianSchwartz m t (z + e) * Complex.exp (-Complex.I * (⟪x, z + e⟫_ℝ : ℂ)) := by
      simpa only [add_assoc] using h0
    exact h_eq1.symm.trans (h0'.trans h_eq2)
  have hgauss : (∫ z : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * (⟪x, z⟫_ℝ : ℂ)) *
        Complex.exp (-((2 * t ^ 2)⁻¹ : ℂ) * (‖z‖ : ℂ) ^ 2)) =
      ((Real.pi / ((2 * t ^ 2)⁻¹ : ℝ) : ℂ) ^ ((d : ℝ) / 2 : ℂ)) *
        ((Real.exp (-(t ^ 2 / 2) * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    have hb_pos : 0 < (((2 * t ^ 2)⁻¹ : ℝ) : ℂ).re := by
      simp only [Complex.ofReal_re, inv_pos]; positivity
    have hfg := fourier_gaussian_innerProductSpace hb_pos ((2 * Real.pi)⁻¹ • x)
    rw [Real.fourier_eq, finrank_euclideanSpace_fin] at hfg
    have hfg_eq : (∫ z : EuclideanSpace ℝ (Fin d),
        Real.fourierChar (-⟪z, (2 * Real.pi)⁻¹ • x⟫_ℝ) •
          Complex.exp (-(((2 * t ^ 2)⁻¹ : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2)) =
        ∫ z : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (⟪x, z⟫_ℝ : ℂ)) *
            Complex.exp (-((2 * t ^ 2)⁻¹ : ℂ) * (‖z‖ : ℂ) ^ 2) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      change Real.fourierChar (-⟪z, (2 * Real.pi)⁻¹ • x⟫_ℝ) •
          Complex.exp (-(((2 * t ^ 2)⁻¹ : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2) = _
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, real_inner_smul_right,
        real_inner_comm]
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      congr 1
      · congr 1; push_cast; field_simp [hpi]
      · congr 1; push_cast; ring
    rw [← hfg_eq, hfg]
    congr 1
    have hnorm_smul : ‖(2 * Real.pi)⁻¹ • x‖ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hexp_eq : -Real.pi ^ 2 * ‖(2 * Real.pi)⁻¹ • x‖ ^ 2 / (2 * t ^ 2)⁻¹ =
        -(t ^ 2 / 2) * ‖x‖ ^ 2 := by
      rw [hnorm_smul]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have ht0 : t ≠ 0 := ht.ne'
      field_simp [hpi, ht0]
    have hc2 : (-(Real.pi : ℂ) ^ 2 * (‖(2 * Real.pi)⁻¹ • x‖ : ℂ) ^ 2 /
          (((2 * t ^ 2)⁻¹ : ℝ) : ℂ)) =
        (((-Real.pi ^ 2 * ‖(2 * Real.pi)⁻¹ • x‖ ^ 2 / (2 * t ^ 2)⁻¹ : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hc2, ← Complex.ofReal_exp, hexp_eq]
  rw [hchg_z, hgauss]
  have hconst_prod : (((2 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.pi / ((2 * t ^ 2)⁻¹ : ℝ) : ℂ) ^ ((d : ℝ) / 2 : ℂ)) = 1 := by
    have h2pit : (0 : ℝ) < 2 * Real.pi * t ^ 2 := by positivity
    have harg : (Real.pi / ((2 * t ^ 2)⁻¹ : ℝ) : ℂ) = ((2 * Real.pi * t ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp
    have hpow_c : ((2 * Real.pi * t ^ 2 : ℝ) : ℂ) ^ (((d : ℝ) / 2 : ℝ) : ℂ) =
        (((2 * Real.pi * t ^ 2 : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) :=
      (Complex.ofReal_cpow h2pit.le _).symm
    have hcast_d : (((d : ℝ) / 2 : ℝ) : ℂ) = ((d : ℝ) / 2 : ℂ) := by push_cast; rfl
    rw [harg, ← hcast_d, hpow_c, ← Complex.ofReal_mul, ← Real.rpow_add h2pit,
      show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  calc (((2 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (⟪x, e⟫_ℝ : ℂ)) *
        ((Real.pi / ((2 * t ^ 2)⁻¹ : ℝ) : ℂ) ^ ((d : ℝ) / 2 : ℂ) *
          ((Real.exp (-(t ^ 2 / 2) * ‖x‖ ^ 2) : ℝ) : ℂ))
      = ((((2 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          ((Real.pi / ((2 * t ^ 2)⁻¹ : ℝ) : ℂ) ^ ((d : ℝ) / 2 : ℂ))) *
          (Complex.exp (-Complex.I * (⟪x, e⟫_ℝ : ℂ)) *
            ((Real.exp (-(t ^ 2 / 2) * ‖x‖ ^ 2) : ℝ) : ℂ)) := by ring
    _ = Complex.exp (-Complex.I * (⟪x, e⟫_ℝ : ℂ)) *
          ((Real.exp (-(t ^ 2 / 2) * ‖x‖ ^ 2) : ℝ) : ℂ) := by rw [hconst_prod, one_mul]

/-- Distributional duality identity pairing `poleGaussianSchwartz m t` with `homogFourier g`
for a smooth even $(-(m+1))$-homogeneous function $g$ on $\mathbb{R}^{m+2} \setminus \{0\}$. -/
theorem pairing_poleGaussianSchwartz_eq {m : ℕ}
    {g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g {(0 : EuclideanSpace ℝ (Fin (m + 2)))}ᶜ)
    (hg_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, g (t • x) = t ^ (-((m + 2 : ℕ) : ℝ) + 1) * g x)
    (hg_even : ∀ x, g (-x) = g x)
    (t : ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin (m + 2)),
        poleGaussianSchwartz m t y * (homogFourier g y : ℂ)).re =
      (∫ x : EuclideanSpace ℝ (Fin (m + 2)),
        angularFourierSchwartz (poleGaussianSchwartz m t) x * (g x : ℂ)).re := by
  let k : ℝ := (m + 1 : ℕ)
  have hk_pos : 0 < k := by positivity
  have hk_lt : k < ((m + 2 : ℕ) : ℝ) := by dsimp [k]; push_cast; linarith
  have hk_eq : -k = -((m + 2 : ℕ) : ℝ) + 1 := by dsimp [k]; push_cast; ring
  have hg_hom' : ∀ s : ℝ, 0 < s → ∀ x ≠ 0, g (s • x) = s ^ (-k) * g x := fun s hs x hx ↦ by
    simpa [hk_eq] using hg_hom s hs x hx
  have hdual := congrArg
    (fun T : 𝓢'(EuclideanSpace ℝ (Fin (m + 2)), ℂ) ↦ (T (poleGaussianSchwartz m t)).re)
    (angularFourierDist_homogTemperedDist_eq hk_pos hk_lt hg_smooth hg_hom' hg_even)
  rw [angularFourierDist_apply, homogTemperedDist_apply, homogTemperedDist_apply] at hdual
  exact hdual.symm

/-! ### Section 2: Gaussian approximate-identity kernel bounds and convergence -/

/-- Real-valued Gaussian probability density of scale $t > 0$ centered at `poleVec m`. -/
private def poleGaussianKernel (m : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin (m + 2))) : ℝ :=
  (2 * Real.pi * t ^ 2) ^ (-((m + 2 : ℕ) : ℝ) / 2) *
    Real.exp (-(2 * t ^ 2)⁻¹ * ‖y - poleVec m‖ ^ 2)

private lemma poleGaussianKernel_nonneg {m : ℕ} {t : ℝ} (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin (m + 2))) :
    0 ≤ poleGaussianKernel m t y :=
  mul_nonneg (by positivity) (Real.exp_pos _).le

private lemma integral_poleGaussianKernel_eq_one {m : ℕ} {t : ℝ} (ht : 0 < t) :
    (∫ y : EuclideanSpace ℝ (Fin (m + 2)), poleGaussianKernel m t y) = 1 := by
  let d : ℕ := m + 2
  have h0 := integral_add_right_eq_self
    (f := fun z : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(2 * t ^ 2)⁻¹ * ‖z‖ ^ 2))
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (-poleVec m)
  have heq1 : (∫ z : EuclideanSpace ℝ (Fin d),
      (2 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-(2 * t ^ 2)⁻¹ * ‖z + -poleVec m‖ ^ 2)) =
      ∫ y : EuclideanSpace ℝ (Fin d), poleGaussianKernel m t y := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp [poleGaussianKernel, d]; rw [sub_eq_add_neg]
  rw [← heq1, h0, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : 0 < (2 * t ^ 2)⁻¹),
    finrank_euclideanSpace_fin]
  have h2pit : 0 < 2 * Real.pi * t ^ 2 := by positivity
  have harg_eq : Real.pi / (2 * t ^ 2)⁻¹ = 2 * Real.pi * t ^ 2 := by
    rw [div_inv_eq_mul]; ring
  rw [harg_eq, ← Real.rpow_add h2pit, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]

private lemma integrable_poleGaussianKernel {m : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (poleGaussianKernel m t) (volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))) := by
  let d : ℕ := m + 2
  have hce : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(((2 * t ^ 2)⁻¹ : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2)) := by
    have hg := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin d)) (b := (((2 * t ^ 2)⁻¹ : ℝ) : ℂ))
      (by simp only [Complex.ofReal_re, inv_pos]; positivity) 0 0
    refine hg.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero]
  have hre_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(2 * t ^ 2)⁻¹ * ‖z‖ ^ 2)) := by
    refine (Complex.reCLM.integrable_comp hce).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    change Complex.reCLM (Complex.exp (-(((2 * t ^ 2)⁻¹ : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2)) = _
    rw [Complex.reCLM_apply,
      show -(((2 * t ^ 2)⁻¹ : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 =
        (((-(2 * t ^ 2)⁻¹ * ‖z‖ ^ 2 : ℝ)) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  exact (hre_int.comp_sub_right (poleVec m)).const_mul ((2 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2))

private lemma poleGaussianKernel_le_on_ball_half {m : ℕ} {t : ℝ} (ht : 0 < t)
    {y : EuclideanSpace ℝ (Fin (m + 2))} (hy : y ∈ Metric.ball 0 (1 / 2)) :
    poleGaussianKernel m t y ≤
      (2 * Real.pi) ^ (-((m + 2 : ℕ) : ℝ) / 2) *
        ((((m + 2) + 1).factorial : ℝ) / ((1 / 8 : ℝ) ^ ((m + 2) + 1))) * t ^ ((m + 2) + 2) := by
  let d : ℕ := m + 2
  have hy_lt : ‖y‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
  have he : ‖poleVec m‖ = 1 := norm_poleVec m
  have hdist_ge : 1 / 2 ≤ ‖y - poleVec m‖ := by
    have htri : ‖poleVec m‖ ≤ ‖y‖ + ‖y - poleVec m‖ := by
      calc ‖poleVec m‖ = ‖y - (y - poleVec m)‖ := by congr 1; abel
        _ ≤ ‖y‖ + ‖y - poleVec m‖ := norm_sub_le _ _
    linarith
  have hsq_ge : (1 / 4 : ℝ) ≤ ‖y - poleVec m‖ ^ 2 := by nlinarith
  have hexp_arg : (1 / 8 : ℝ) * t ^ (-2 : ℝ) ≤ (2 * t ^ 2)⁻¹ * ‖y - poleVec m‖ ^ 2 := by
    rw [show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by rw [Real.rpow_neg ht.le, Real.rpow_ofNat]]
    calc (1 / 8 : ℝ) * (t ^ 2)⁻¹ = (2 * t ^ 2)⁻¹ * (1 / 4 : ℝ) := by ring
      _ ≤ (2 * t ^ 2)⁻¹ * ‖y - poleVec m‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (by positivity)
  have hexp_le1 : Real.exp (-(2 * t ^ 2)⁻¹ * ‖y - poleVec m‖ ^ 2) ≤
      Real.exp (-((1 / 8 : ℝ) * t ^ (-2 : ℝ))) := by
    rw [neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg hexp_arg)
  have hexp_le2 : Real.exp (-((1 / 8 : ℝ) * t ^ (-2 : ℝ))) ≤
      ((d + 1).factorial : ℝ) / (((1 / 8 : ℝ) * t ^ (-2 : ℝ)) ^ (d + 1)) := by
    have hu_pos : 0 < (1 / 8 : ℝ) * t ^ (-2 : ℝ) := by positivity
    have hpow_fac :=
      Real.pow_div_factorial_le_exp ((1 / 8 : ℝ) * t ^ (-2 : ℝ)) hu_pos.le (d + 1)
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    calc (((1 / 8 : ℝ) * t ^ (-2 : ℝ)) ^ (d + 1)) =
          ((d + 1).factorial : ℝ) * ((((1 / 8 : ℝ) * t ^ (-2 : ℝ)) ^ (d + 1)) /
            ((d + 1).factorial : ℝ)) := by
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))]
      _ ≤ ((d + 1).factorial : ℝ) * Real.exp ((1 / 8 : ℝ) * t ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_fac (Nat.cast_nonneg _)
  have ht_pow_eq : (2 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) *
      (((d + 1).factorial : ℝ) / (((1 / 8 : ℝ) * t ^ (-2 : ℝ)) ^ (d + 1))) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (((d + 1).factorial : ℝ) / ((1 / 8 : ℝ) ^ (d + 1))) *
        t ^ (d + 2) := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have htr : t ^ (-(d : ℝ)) / t ^ (-((2 * d + 2 : ℕ) : ℝ)) = t ^ (d + 2) := by
      rw [← Real.rpow_sub ht, ← Real.rpow_natCast t (d + 2)]
      congr 1; push_cast; ring
    have hpow_t2 : (t ^ (2 : ℕ)) ^ (-(d : ℝ) / 2) = t ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
      congr 1; ring
    have hpow_td1 : ((t ^ (-2 : ℝ)) ^ (d + 1)) = t ^ (-((2 * d + 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (t ^ (-2 : ℝ)) (d + 1), ← Real.rpow_mul ht.le]
      congr 1; push_cast; ring
    rw [Real.mul_rpow h2pi_pos.le (sq_nonneg t), hpow_t2, mul_pow, hpow_td1]
    calc ((2 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ))) *
          (((d + 1).factorial : ℝ) /
            ((1 / 8 : ℝ) ^ (d + 1) * t ^ (-((2 * d + 2 : ℕ) : ℝ))))
        = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (((d + 1).factorial : ℝ) / ((1 / 8 : ℝ) ^ (d + 1))) *
            (t ^ (-(d : ℝ)) / t ^ (-((2 * d + 2 : ℕ) : ℝ))) := by ring
      _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (((d + 1).factorial : ℝ) / ((1 / 8 : ℝ) ^ (d + 1))) *
            t ^ (d + 2) := by rw [htr]
  dsimp only [poleGaussianKernel]
  exact (mul_le_mul_of_nonneg_left (hexp_le1.trans hexp_le2) (by positivity)).trans_eq ht_pow_eq

private lemma poleGaussianKernel_le_tail {m : ℕ} {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    {y : EuclideanSpace ℝ (Fin (m + 2))} (hy : y ∉ Metric.ball (poleVec m) δ) :
    poleGaussianKernel m t y ≤
      (4 * t ^ 2 / δ ^ 2) * (2 : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2) *
        poleGaussianKernel m (Real.sqrt 2 * t) y := by
  let d : ℕ := m + 2
  have hy_ge : δ ≤ ‖y - poleVec m‖ := by
    by_contra hlt; push Not at hlt
    exact hy (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
  have hsq : δ ^ 2 ≤ ‖y - poleVec m‖ ^ 2 := by nlinarith
  have hexp1 : Real.exp (-(2 * t ^ 2)⁻¹ * ‖y - poleVec m‖ ^ 2) =
      Real.exp (-(4 * t ^ 2)⁻¹ * ‖y - poleVec m‖ ^ 2) *
        Real.exp (-(4 * t ^ 2)⁻¹ * ‖y - poleVec m‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(4 * t ^ 2)⁻¹ * ‖y - poleVec m‖ ^ 2) ≤
      Real.exp (-(δ ^ 2 / (4 * t ^ 2))) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul_pos : (4 * t ^ 2)⁻¹ * δ ^ 2 ≤ (4 * t ^ 2)⁻¹ * ‖y - poleVec m‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h1 : -(4 * t ^ 2)⁻¹ * ‖y - poleVec m‖ ^ 2 = -((4 * t ^ 2)⁻¹ * ‖y - poleVec m‖ ^ 2) := by
      ring
    have h2 : -(δ ^ 2 / (4 * t ^ 2)) = -((4 * t ^ 2)⁻¹ * δ ^ 2) := by ring
    linarith
  have hpref : (2 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) =
      (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * Real.pi * (Real.sqrt 2 * t) ^ 2) ^ (-(d : ℝ) / 2) := by
    rw [mul_pow, Real.sq_sqrt zero_le_two,
      show 2 * Real.pi * (2 * t ^ 2) = 2 * (2 * Real.pi * t ^ 2) by ring,
      Real.mul_rpow zero_le_two (by positivity : 0 ≤ 2 * Real.pi * t ^ 2),
      ← mul_assoc, ← Real.rpow_add two_pos,
      show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hsq2 : (2 * (Real.sqrt 2 * t) ^ 2)⁻¹ = (4 * t ^ 2)⁻¹ := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hexp_tail2 : Real.exp (-(δ ^ 2 / (4 * t ^ 2))) ≤ 4 * t ^ 2 / δ ^ 2 := by
    have h1 := Real.add_one_le_exp (δ ^ 2 / (4 * t ^ 2))
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    have heq1 : δ ^ 2 + 4 * t ^ 2 = (δ ^ 2 / (4 * t ^ 2) + 1) * (4 * t ^ 2) := by
      field_simp [ht.ne']
    calc δ ^ 2 ≤ δ ^ 2 + 4 * t ^ 2 := le_add_of_nonneg_right (by positivity)
      _ = (δ ^ 2 / (4 * t ^ 2) + 1) * (4 * t ^ 2) := heq1
      _ ≤ Real.exp (δ ^ 2 / (4 * t ^ 2)) * (4 * t ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 4 * t ^ 2 * Real.exp (δ ^ 2 / (4 * t ^ 2)) := by ring
  have hstep1 : poleGaussianKernel m t y ≤
      Real.exp (-(δ ^ 2 / (4 * t ^ 2))) * (2 : ℝ) ^ ((d : ℝ) / 2) *
        poleGaussianKernel m (Real.sqrt 2 * t) y := by
    dsimp only [poleGaussianKernel]
    rw [hexp1, hpref, hsq2]
    calc ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 * Real.pi * (Real.sqrt 2 * t) ^ 2) ^ (-(d : ℝ) / 2)) *
          (Real.exp (-(4 * t ^ 2)⁻¹ * ‖y - poleVec m‖ ^ 2) *
            Real.exp (-(4 * t ^ 2)⁻¹ * ‖y - poleVec m‖ ^ 2))
        ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 * Real.pi * (Real.sqrt 2 * t) ^ 2) ^ (-(d : ℝ) / 2)) *
          (Real.exp (-(δ ^ 2 / (4 * t ^ 2))) *
            Real.exp (-(4 * t ^ 2)⁻¹ * ‖y - poleVec m‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp2 (Real.exp_pos _).le) (by positivity)
      _ = Real.exp (-(δ ^ 2 / (4 * t ^ 2))) * (2 : ℝ) ^ ((d : ℝ) / 2) *
            ((2 * Real.pi * (Real.sqrt 2 * t) ^ 2) ^ (-(d : ℝ) / 2) *
              Real.exp (-(4 * t ^ 2)⁻¹ * ‖y - poleVec m‖ ^ 2)) := by ring
  have ht2_pos : 0 < Real.sqrt 2 * t := mul_pos (Real.sqrt_pos.mpr two_pos) ht
  exact hstep1.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp_tail2 (by positivity))
      (poleGaussianKernel_nonneg ht2_pos y))

private lemma integrableOn_abs_homog_neg_one_ball_half {m : ℕ}
    {G : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hG_cont : ContinuousOn G {(0 : EuclideanSpace ℝ (Fin (m + 2)))}ᶜ)
    {MG : ℝ} (hMG : ∀ y ≠ 0, |G y| ≤ MG * ‖y‖ ^ (-1 : ℝ)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin (m + 2)) ↦ |G y|) (Metric.ball 0 (1 / 2)) := by
  let d : ℕ := m + 2
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [d])
  have h0_ae : ({(0 : EuclideanSpace ℝ (Fin d))} : Set _)ᶜ ∈
      ae (volume.restrict (Metric.ball 0 (1 / 2))) := by
    rw [mem_ae_iff, compl_compl,
      Measure.restrict_apply (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))),
      measure_mono_null Set.inter_subset_left (measure_singleton 0)]
  have hdom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ MG * ‖y‖ ^ (-1 : ℝ))
      (Metric.ball 0 (1 / 2)) :=
    (TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin d)) (R := 1 / 2)
      (by rw [finrank_euclideanSpace_fin]; dsimp [d]; push_cast; linarith)).const_mul MG
  refine hdom.mono' ?_ ?_
  · have hsm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ |G y|)
        (volume.restrict ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ ∩ Metric.ball 0 (1 / 2))) := by
      have hco : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) ↦ |G y|)
          ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ ∩ Metric.ball 0 (1 / 2)) :=
        hG_cont.norm.mono Set.inter_subset_left
      exact hco.aestronglyMeasurable
        (isOpen_compl_singleton.measurableSet.inter measurableSet_ball)
    have h0_ae' : ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume.restrict (Metric.ball 0 (1 / 2)),
        y ∈ ({(0 : EuclideanSpace ℝ (Fin d))} : Set _)ᶜ := h0_ae
    rwa [← Measure.restrict_restrict isOpen_compl_singleton.measurableSet,
      Measure.restrict_eq_self_of_ae_mem h0_ae'] at hsm
  · filter_upwards [h0_ae] with y hy0
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hMG y hy0

/-- Approximate-identity convergence at the pole $e_{m+2}$: for a smooth
$(-(m+1))$-homogeneous function $g$ on $\mathbb{R}^{m+2} \setminus \{0\}$,
$\mathrm{Re} \int \psi_t(y) \widehat{g}(y)\,dy \to \widehat{g}(e_{m+2})$ as $t \to 0^+$. -/
theorem tendsto_poleGaussianSchwartz_homogFourier {m : ℕ}
    {g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g {(0 : EuclideanSpace ℝ (Fin (m + 2)))}ᶜ)
    (hg_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, g (t • x) = t ^ (-((m + 2 : ℕ) : ℝ) + 1) * g x) :
    Tendsto (fun t : ℝ ↦
        (∫ y : EuclideanSpace ℝ (Fin (m + 2)),
          poleGaussianSchwartz m t y * (homogFourier g y : ℂ)).re)
      (𝓝[>] (0 : ℝ))
      (𝓝 (homogFourier g (EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ)))) := by
  let d : ℕ := m + 2
  let k : ℝ := (m + 1 : ℕ)
  have hk_lt : k < (d : ℝ) := by dsimp [k, d]; push_cast; linarith
  have hk_eq : -k = -(d : ℝ) + 1 := by dsimp [k, d]; push_cast; ring
  have hg_hom' : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, g (t • x) = t ^ (-k) * g x := fun t ht x hx ↦ by
    rw [hg_hom t ht x hx, hk_eq]
  have hG_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (homogFourier g)
      {(0 : EuclideanSpace ℝ (Fin d))}ᶜ :=
    contDiffOn_homogFourier (by linarith : -(d : ℝ) < -k) hg_smooth hg_hom'
  have hG_hom : ∀ t : ℝ, 0 < t → ∀ y ≠ (0 : EuclideanSpace ℝ (Fin d)),
      homogFourier g (t • y) = t ^ (-1 : ℝ) * homogFourier g y := fun t ht y hy ↦ by
    have hsp := homogFourier_smul_pos hk_lt hg_smooth hg_hom' ht hy
    have hexp : -(d : ℝ) + k = -1 := by dsimp [k, d]; push_cast; ring
    rwa [hexp] at hsp
  have hkernG_int : ∀ {t : ℝ}, 0 < t →
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        poleGaussianKernel m t y * homogFourier g y) := fun {t} ht ↦ by
    have hint_base := integrable_schwartz_mul_homog (by linarith : 0 < (1 : ℝ))
      (by dsimp [d]; push_cast; linarith : (1 : ℝ) < (d : ℝ)) hG_smooth.continuousOn hG_hom
      (poleGaussianSchwartz m t)
    refine (Complex.reCLM.integrable_comp hint_base).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    change Complex.reCLM (poleGaussianSchwartz m t y * (homogFourier g y : ℂ)) = _
    rw [Complex.reCLM_apply, poleGaussianSchwartz_apply ht y, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    rfl
  have hre_LHS : ∀ {t : ℝ}, 0 < t →
      (∫ y : EuclideanSpace ℝ (Fin d),
        poleGaussianSchwartz m t y * (homogFourier g y : ℂ)).re =
      ∫ y : EuclideanSpace ℝ (Fin d),
        poleGaussianKernel m t y * homogFourier g y := fun {t} ht ↦ by
    have hint_base := integrable_schwartz_mul_homog (by linarith : 0 < (1 : ℝ))
      (by dsimp [d]; push_cast; linarith : (1 : ℝ) < (d : ℝ)) hG_smooth.continuousOn hG_hom
      (poleGaussianSchwartz m t)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_base]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change Complex.reCLM (poleGaussianSchwartz m t y * (homogFourier g y : ℂ)) = _
    rw [Complex.reCLM_apply, poleGaussianSchwartz_apply ht y, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    rfl
  obtain ⟨MG, hMG_nn, hMG⟩ := exists_norm_bound_of_homog hG_smooth.continuousOn hG_hom
  have hint_ball_G : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ |homogFourier g y|)
      (Metric.ball 0 (1 / 2)) :=
    integrableOn_abs_homog_neg_one_ball_half hG_smooth.continuousOn hMG
  let IG0 : ℝ := ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), |homogFourier g y|
  have hIG0_nn : 0 ≤ IG0 := integral_nonneg fun _ ↦ abs_nonneg _
  change Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (homogFourier g (poleVec m)))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont_at : ContinuousAt (homogFourier g) (poleVec m) :=
    (hG_smooth.continuousOn.continuousWithinAt
      (Set.mem_compl_singleton_iff.mpr (poleVec_ne_zero m))).continuousAt
      (isOpen_compl_singleton.mem_nhds (poleVec_ne_zero m))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 2) (half_pos hε)
  let δ : ℝ := min δ₁ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by norm_num)
  have hδ_le1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_δ1 : δ ≤ δ₁ := min_le_left _ _
  let S_in : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (poleVec m) δ
  let S_0 : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (1 / 2)
  let M1 : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) *
    (((d + 1).factorial : ℝ) / ((1 / 8 : ℝ) ^ (d + 1))) *
    (IG0 + volume.real S_0 * |homogFourier g (poleVec m)|)
  let M2 : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * (4 / δ ^ 2) * (2 * MG + |homogFourier g (poleVec m)|)
  have hM1_nn : 0 ≤ M1 := by positivity
  have hM2_nn : 0 ≤ M2 := by positivity
  let M_tot : ℝ := M1 + M2 + 1
  have hM_tot_pos : 0 < M_tot := by positivity
  refine ⟨min 1 (Real.sqrt (ε / (4 * M_tot))),
    lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity)),
    fun {t} ht_mem ht_dist ↦ ?_⟩
  have ht : 0 < t := ht_mem
  have ht_lt_min : t < min 1 (Real.sqrt (ε / (4 * M_tot))) := by
    simpa [Real.dist_eq, abs_of_pos ht] using ht_dist
  have ht_lt1 : t < 1 := ht_lt_min.trans_le (min_le_left _ _)
  have ht_sq_bd : t ^ 2 < ε / (4 * M_tot) := by
    have hrt := ht_lt_min.trans_le (min_le_right _ _)
    have hsq : t ^ 2 < (Real.sqrt (ε / (4 * M_tot))) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have ht_d2_le : t ^ (d + 2) ≤ t ^ 2 := by
    have hp : t ^ d ≤ 1 := pow_le_one₀ ht.le ht_lt1.le
    calc t ^ (d + 2) = t ^ d * t ^ 2 := pow_add t d 2
      _ ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right hp (sq_nonneg t)
      _ = t ^ 2 := one_mul _
  have hdiff_int : (∫ y : EuclideanSpace ℝ (Fin d),
        poleGaussianSchwartz m t y * (homogFourier g y : ℂ)).re -
      homogFourier g (poleVec m) =
      ∫ y : EuclideanSpace ℝ (Fin d),
        poleGaussianKernel m t y * (homogFourier g y - homogFourier g (poleVec m)) := by
    rw [hre_LHS ht]
    have h1 : homogFourier g (poleVec m) =
        ∫ y : EuclideanSpace ℝ (Fin d),
          poleGaussianKernel m t y * homogFourier g (poleVec m) := by
      rw [integral_mul_const, integral_poleGaussianKernel_eq_one ht, one_mul]
    conv_lhs => rhs; rw [h1]
    rw [← integral_sub (hkernG_int ht) ((integrable_poleGaussianKernel ht).mul_const _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change poleGaussianKernel m t y * homogFourier g y -
        poleGaussianKernel m t y * homogFourier g (poleVec m) = _
    ring
  have hint_abs : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      poleGaussianKernel m t y * |homogFourier g y - homogFourier g (poleVec m)|) := by
    have h := (hkernG_int ht).sub
      ((integrable_poleGaussianKernel ht).mul_const (homogFourier g (poleVec m)))
    refine h.norm.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    change ‖poleGaussianKernel m t y * homogFourier g y -
        poleGaussianKernel m t y * homogFourier g (poleVec m)‖ = _
    rw [show poleGaussianKernel m t y * homogFourier g y -
        poleGaussianKernel m t y * homogFourier g (poleVec m) =
        poleGaussianKernel m t y * (homogFourier g y - homogFourier g (poleVec m)) by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (poleGaussianKernel_nonneg ht y)]
  have hS_disj : Disjoint S_in S_0 := by
    rw [Set.disjoint_iff]
    intro y ⟨hy1, hy2⟩
    have h1 : ‖y - poleVec m‖ < δ := by simpa [S_in, Metric.mem_ball, dist_eq_norm] using hy1
    have h2 : ‖y‖ < 1 / 2 := by simpa [S_0, Metric.mem_ball, dist_eq_norm] using hy2
    have he : ‖poleVec m‖ = 1 := norm_poleVec m
    have htri : ‖poleVec m‖ ≤ ‖y‖ + ‖y - poleVec m‖ := by
      calc ‖poleVec m‖ = ‖y - (y - poleVec m)‖ := by congr 1; abel
        _ ≤ ‖y‖ + ‖y - poleVec m‖ := norm_sub_le _ _
    linarith [hδ_le1]
  have hpt_split : ∀ y : EuclideanSpace ℝ (Fin d),
      poleGaussianKernel m t y * |homogFourier g y - homogFourier g (poleVec m)| ≤
        poleGaussianKernel m t y * (ε / 2) +
        S_0.indicator (fun y ↦
          poleGaussianKernel m t y * (|homogFourier g y| + |homogFourier g (poleVec m)|)) y +
        (S_in ∪ S_0)ᶜ.indicator (fun y ↦
          poleGaussianKernel m t y * (2 * MG + |homogFourier g (poleVec m)|)) y := by
    intro y
    have hkern_pos : 0 ≤ poleGaussianKernel m t y := poleGaussianKernel_nonneg ht y
    by_cases hy_in : y ∈ S_in
    · have hnot0 : y ∉ S_0 := Set.disjoint_left.mp hS_disj hy_in
      have hnotU : y ∉ (S_in ∪ S_0)ᶜ := fun hc ↦ hc (Or.inl hy_in)
      rw [Set.indicator_of_notMem hnot0, Set.indicator_of_notMem hnotU, add_zero, add_zero]
      have hy_d1 : dist y (poleVec m) < δ₁ := (by simpa [S_in, Metric.mem_ball] using hy_in :
        dist y (poleVec m) < δ).trans_le hδ_le_δ1
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hδ₁ hy_d1).le) hkern_pos
    · by_cases hy_0 : y ∈ S_0
      · have hnotU : y ∉ (S_in ∪ S_0)ᶜ := fun hc ↦ hc (Or.inr hy_0)
        rw [Set.indicator_of_mem hy_0, Set.indicator_of_notMem hnotU, add_zero]
        have h1 : 0 ≤ poleGaussianKernel m t y * (ε / 2) := mul_nonneg hkern_pos (half_pos hε).le
        have h2 : |homogFourier g y - homogFourier g (poleVec m)| ≤
            |homogFourier g y| + |homogFourier g (poleVec m)| := abs_sub _ _
        linarith [mul_le_mul_of_nonneg_left h2 hkern_pos]
      · have hyU : y ∈ (S_in ∪ S_0)ᶜ := fun h ↦ h.elim hy_in hy_0
        rw [Set.indicator_of_notMem hy_0, Set.indicator_of_mem hyU, add_zero]
        have hy_ge : 1 / 2 ≤ ‖y‖ := by
          by_contra hlt; push Not at hlt
          exact hy_0 (by simpa [S_0, Metric.mem_ball, dist_zero_right] using hlt)
        have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy_ge; linarith
        have hGy_bd : |homogFourier g y| ≤ 2 * MG := by
          have h1 := hMG y hy_ne
          have hinv : ‖y‖ ^ (-1 : ℝ) ≤ 2 := by
            rw [Real.rpow_neg_one, inv_le_comm₀ (by positivity) (by positivity)]
            linarith
          calc |homogFourier g y| ≤ MG * ‖y‖ ^ (-1 : ℝ) := h1
            _ ≤ MG * 2 := mul_le_mul_of_nonneg_left hinv hMG_nn
            _ = 2 * MG := by ring
        have hsub_bd : |homogFourier g y - homogFourier g (poleVec m)| ≤
            2 * MG + |homogFourier g (poleVec m)| :=
          (abs_sub _ _).trans (add_le_add hGy_bd le_rfl)
        have h1 : 0 ≤ poleGaussianKernel m t y * (ε / 2) := mul_nonneg hkern_pos (half_pos hε).le
        linarith [mul_le_mul_of_nonneg_left hsub_bd hkern_pos]
  have hint_S0_fn : Integrable (S_0.indicator (fun y ↦
      poleGaussianKernel m t y * (|homogFourier g y| + |homogFourier g (poleVec m)|))) := by
    rw [integrable_indicator_iff measurableSet_ball]
    have hint_a : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
        poleGaussianKernel m t y * |homogFourier g y|) S_0 := by
      have h := (hkernG_int ht).integrableOn (s := S_0)
      refine h.norm.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      change ‖poleGaussianKernel m t y * homogFourier g y‖ = _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poleGaussianKernel_nonneg ht y)]
    have hint_b : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
        poleGaussianKernel m t y * |homogFourier g (poleVec m)|) S_0 :=
      ((integrable_poleGaussianKernel ht).mul_const _).integrableOn
    have hfun_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦
        poleGaussianKernel m t y * (|homogFourier g y| + |homogFourier g (poleVec m)|)) =
        fun y ↦ (poleGaussianKernel m t y * |homogFourier g y|) +
          (poleGaussianKernel m t y * |homogFourier g (poleVec m)|) := by
      ext y; ring
    rw [hfun_eq]
    exact hint_a.add hint_b
  have hkern_S0_int :
      (∫ y, S_0.indicator (fun y ↦
        poleGaussianKernel m t y * (|homogFourier g y| + |homogFourier g (poleVec m)|)) y) ≤
        M1 * t ^ 2 := by
    rw [integral_indicator measurableSet_ball]
    let C_k : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) *
      (((d + 1).factorial : ℝ) / ((1 / 8 : ℝ) ^ (d + 1))) * t ^ (d + 2)
    have hint_lhs_S0 := (integrable_indicator_iff measurableSet_ball).mp hint_S0_fn
    have hint_rhs_S0 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
        C_k * (|homogFourier g y| + |homogFourier g (poleVec m)|)) S_0 :=
      (hint_ball_G.add (integrableOn_const measure_ball_lt_top.ne)).const_mul C_k
    have hle1 : (∫ y in S_0,
        poleGaussianKernel m t y * (|homogFourier g y| + |homogFourier g (poleVec m)|)) ≤
        C_k * (IG0 + volume.real S_0 * |homogFourier g (poleVec m)|) := by
      calc (∫ y in S_0,
            poleGaussianKernel m t y * (|homogFourier g y| + |homogFourier g (poleVec m)|))
          ≤ ∫ y in S_0, C_k * (|homogFourier g y| + |homogFourier g (poleVec m)|) := by
            refine setIntegral_mono_on hint_lhs_S0 hint_rhs_S0 measurableSet_ball fun y hy ↦ ?_
            exact mul_le_mul_of_nonneg_right (poleGaussianKernel_le_on_ball_half ht hy)
              (by positivity)
        _ = C_k * (IG0 + volume.real S_0 * |homogFourier g (poleVec m)|) := by
            rw [integral_const_mul, integral_add hint_ball_G
              (integrableOn_const measure_ball_lt_top.ne), setIntegral_const, smul_eq_mul]
    calc (∫ y in S_0,
          poleGaussianKernel m t y * (|homogFourier g y| + |homogFourier g (poleVec m)|))
        ≤ C_k * (IG0 + volume.real S_0 * |homogFourier g (poleVec m)|) := hle1
      _ = ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
            (((d + 1).factorial : ℝ) / ((1 / 8 : ℝ) ^ (d + 1))) *
            (IG0 + volume.real S_0 * |homogFourier g (poleVec m)|)) * t ^ (d + 2) := by
          dsimp [C_k]; ring
      _ ≤ M1 * t ^ 2 := mul_le_mul_of_nonneg_left ht_d2_le hM1_nn
  have hU_meas : MeasurableSet (S_in ∪ S_0)ᶜ :=
    (isOpen_ball.union isOpen_ball).measurableSet.compl
  have hint_tail_fn : Integrable ((S_in ∪ S_0)ᶜ.indicator
      (fun y ↦ poleGaussianKernel m t y * (2 * MG + |homogFourier g (poleVec m)|))) :=
    ((integrable_poleGaussianKernel ht).mul_const _).indicator hU_meas
  have hkern_tail_int :
      (∫ y, (S_in ∪ S_0)ᶜ.indicator
          (fun y ↦ poleGaussianKernel m t y * (2 * MG + |homogFourier g (poleVec m)|)) y) ≤
        M2 * t ^ 2 := by
    let C_tail : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * t ^ 2 / δ ^ 2) *
      (2 * MG + |homogFourier g (poleVec m)|)
    have ht2_pos : 0 < Real.sqrt 2 * t := mul_pos (Real.sqrt_pos.mpr two_pos) ht
    have hint_dom : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        C_tail * poleGaussianKernel m (Real.sqrt 2 * t) y) :=
      (integrable_poleGaussianKernel ht2_pos).const_mul C_tail
    calc (∫ y, (S_in ∪ S_0)ᶜ.indicator
            (fun y ↦ poleGaussianKernel m t y * (2 * MG + |homogFourier g (poleVec m)|)) y)
        ≤ ∫ y, C_tail * poleGaussianKernel m (Real.sqrt 2 * t) y := by
          refine integral_mono hint_tail_fn hint_dom fun y ↦ ?_
          by_cases hy : y ∈ (S_in ∪ S_0)ᶜ
          · rw [Set.indicator_of_mem hy]
            have hy_not : y ∉ S_in := fun h ↦ hy (Or.inl h)
            calc poleGaussianKernel m t y * (2 * MG + |homogFourier g (poleVec m)|)
                ≤ ((4 * t ^ 2 / δ ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2) *
                    poleGaussianKernel m (Real.sqrt 2 * t) y) *
                    (2 * MG + |homogFourier g (poleVec m)|) :=
                  mul_le_mul_of_nonneg_right (poleGaussianKernel_le_tail ht hδ_pos hy_not)
                    (by positivity)
              _ = C_tail * poleGaussianKernel m (Real.sqrt 2 * t) y := by dsimp [C_tail]; ring
          · rw [Set.indicator_of_notMem hy]
            exact mul_nonneg (by positivity) (poleGaussianKernel_nonneg ht2_pos y)
      _ = C_tail * 1 := by rw [integral_const_mul, integral_poleGaussianKernel_eq_one ht2_pos]
      _ = M2 * t ^ 2 := by dsimp [C_tail, M2]; ring
  let f_A1 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ poleGaussianKernel m t y * (ε / 2)
  let f_A2 : EuclideanSpace ℝ (Fin d) → ℝ := S_0.indicator
    (fun y ↦ poleGaussianKernel m t y * (|homogFourier g y| + |homogFourier g (poleVec m)|))
  let f_A3 : EuclideanSpace ℝ (Fin d) → ℝ := (S_in ∪ S_0)ᶜ.indicator
    (fun y ↦ poleGaussianKernel m t y * (2 * MG + |homogFourier g (poleVec m)|))
  have hint_A1 : Integrable f_A1 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (integrable_poleGaussianKernel ht).mul_const _
  have hint_rhs_sum : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ f_A1 y + f_A2 y + f_A3 y)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (hint_A1.add hint_S0_fn).add hint_tail_fn
  have hsplit_int : (∫ y : EuclideanSpace ℝ (Fin d), f_A1 y + f_A2 y + f_A3 y) =
      (∫ y, f_A1 y) + (∫ y, f_A2 y) + (∫ y, f_A3 y) :=
    (integral_add (hint_A1.add hint_S0_fn) hint_tail_fn).trans
      (congrArg (· + _) (integral_add hint_A1 hint_S0_fn))
  rw [Real.dist_eq, hdiff_int]
  let f_diff : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    poleGaussianKernel m t y * (homogFourier g y - homogFourier g (poleVec m))
  have hnorm_eq : (∫ y : EuclideanSpace ℝ (Fin d), ‖f_diff y‖) =
      ∫ y : EuclideanSpace ℝ (Fin d),
        poleGaussianKernel m t y * |homogFourier g y - homogFourier g (poleVec m)| := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change |poleGaussianKernel m t y * (homogFourier g y - homogFourier g (poleVec m))| = _
    rw [abs_mul, abs_of_nonneg (poleGaussianKernel_nonneg ht y)]
  have hmono_int : (∫ y : EuclideanSpace ℝ (Fin d),
        poleGaussianKernel m t y * |homogFourier g y - homogFourier g (poleVec m)|) ≤
      ∫ y : EuclideanSpace ℝ (Fin d), f_A1 y + f_A2 y + f_A3 y :=
    integral_mono hint_abs hint_rhs_sum hpt_split
  have h1_mass : (∫ y, f_A1 y) = ε / 2 := by
    change (∫ y, poleGaussianKernel m t y * (ε / 2)) = ε / 2
    rw [integral_mul_const, integral_poleGaussianKernel_eq_one ht, one_mul]
  have hM_le : (M1 + M2) * t ^ 2 < M_tot * t ^ 2 :=
    mul_lt_mul_of_pos_right (by change M1 + M2 < M1 + M2 + 1; linarith) (sq_pos_of_pos ht)
  have hm1 : M_tot * t ^ 2 < M_tot * (ε / (4 * M_tot)) :=
    mul_lt_mul_of_pos_left ht_sq_bd hM_tot_pos
  have heq : M_tot * (ε / (4 * M_tot)) = ε / 4 := by
    field_simp [hM_tot_pos.ne']
  have hnorm_le : |∫ y : EuclideanSpace ℝ (Fin d), f_diff y| ≤
      ∫ y : EuclideanSpace ℝ (Fin d), ‖f_diff y‖ := by
    have h := norm_integral_le_integral_norm (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      f_diff
    rwa [Real.norm_eq_abs] at h
  have hbd1 : |∫ y : EuclideanSpace ℝ (Fin d), f_diff y| ≤
      (∫ y, f_A1 y) + (∫ y, f_A2 y) + (∫ y, f_A3 y) :=
    hnorm_le.trans (hnorm_eq.trans_le (hmono_int.trans_eq hsplit_int))
  have hbd3 : (M1 + M2) * t ^ 2 < ε / 4 := hM_le.trans (hm1.trans_eq heq)
  calc |∫ y : EuclideanSpace ℝ (Fin d), f_diff y|
      ≤ (∫ y, f_A1 y) + (∫ y, f_A2 y) + (∫ y, f_A3 y) := hbd1
    _ ≤ ε / 2 + M1 * t ^ 2 + M2 * t ^ 2 :=
        add_le_add (add_le_add h1_mass.le hkern_S0_int) hkern_tail_int
    _ = ε / 2 + (M1 + M2) * t ^ 2 := by ring
    _ < ε / 2 + ε / 4 := by linarith [hbd3]
    _ < ε := by linarith

end Papers.arxiv_2404_15188

end
