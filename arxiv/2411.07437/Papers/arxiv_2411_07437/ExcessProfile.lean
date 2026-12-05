module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David John Needham, John Christopher Meyer,
   "A note on time-asymptotic bounds with a sharp algebraic rate and a transitional exponent for
   the sublinear Fujita problem", arXiv:2411.07437 (v1), https://arxiv.org/abs/2411.07437, DOI:
   https://doi.org/10.1017/prm.2025.10111. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07437.HeatDiffusion

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Unit-Time Heat Profile $\Delta(s, u_0)$ and Excess Profile $\mathcal{E}(s; p, u_0)$

This module formalizes the unit-time Gaussian heat profile $\Delta(s, u_0)$, the unit-time excess
profile $\mathcal{E}(s; p, u_0)$ above the homogeneous state $u_h(1)$, and the total excess mass
$I(p, u_0) = \int_{-\infty}^\infty \mathcal{E}(s; p, u_0)\,ds$ from Sections 1 and 2 of Needham and
Meyer (`arXiv:2411.07437v1`), establishing positivity, uniform $L^\infty$ bounds, $C^2$ smoothness,
global $(1 - p)$-Hölder and Lipschitz continuity, whole-line Lebesgue integrability, and strict
positivity of $I(p, u_0)$.

## Main declarations

* `Papers.«arxiv-2411.07437».unitTimeHeatProfile`,
  `Papers.«arxiv-2411.07437».unitTimeHeatProfile_eq_heatDiffusionSol_one`,
  `Papers.«arxiv-2411.07437».unitTimeHeatProfile_pos`,
  `Papers.«arxiv-2411.07437».contDiff_unitTimeHeatProfile`.
* `Papers.«arxiv-2411.07437».excessInitialProfile`,
  `Papers.«arxiv-2411.07437».excessInitialProfile_pos`,
  `Papers.«arxiv-2411.07437».excessInitialProfile_le`,
  `Papers.«arxiv-2411.07437».supNorm_excessInitialProfile_le`,
  `Papers.«arxiv-2411.07437».supNorm_excessInitialProfile_pos`,
  `Papers.«arxiv-2411.07437».contDiff_excessInitialProfile`,
  `Papers.«arxiv-2411.07437».exists_holderWith_excessInitialProfile`,
  `Papers.«arxiv-2411.07437».exists_holderWith_one_excessInitialProfile`,
  `Papers.«arxiv-2411.07437».integrable_excessInitialProfile`,
  `Papers.«arxiv-2411.07437».excessIntegral`,
  `Papers.«arxiv-2411.07437».excessIntegral_pos`.

## Source correspondence

* `\label{ee}`, `\label{eqn1.e3}`: `unitTimeHeatProfile`, `excessInitialProfile`.
* `\label{eqnw}`, `\label{eqn2.6}`: `excessInitialProfile_pos`, `excessInitialProfile_le`,
  `integrable_excessInitialProfile`, `excessIntegral`, `excessIntegral_pos`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07437

open MeasureTheory Set Filter TauCeti.PDE
open scoped ContDiff Convolution NNReal Topology

/-- Unit-time Gaussian heat profile
$$\Delta(s, u_0) = \frac{1}{2\sqrt{\pi}} \int_{-1}^1 u_0(w)
  \exp\left(-\frac{1}{4}(w - s)^2\right)\,dw.$$ -/
def unitTimeHeatProfile (u₀ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / (2 * √Real.pi)) * ∫ w in (-1 : ℝ)..1, u₀ w * Real.exp (-(1 / 4) * (w - s) ^ 2)

theorem unitTimeHeatProfile_def (u₀ : ℝ → ℝ) (s : ℝ) :
    unitTimeHeatProfile u₀ s =
      (1 / (2 * √Real.pi)) * ∫ w in (-1 : ℝ)..1, u₀ w * Real.exp (-(1 / 4) * (w - s) ^ 2) := by rfl

/-- Identification $\Delta(s, u_0) = \mathcal{D}(s, 1; u_0)$ at unit time $t = 1$. -/
theorem unitTimeHeatProfile_eq_heatDiffusionSol_one (u₀ : ℝ → ℝ) (s : ℝ) :
    unitTimeHeatProfile u₀ s = heatDiffusionSol u₀ s 1 := by
  rw [unitTimeHeatProfile_def, heatDiffusionSol_of_pos one_pos, mul_one]
  congr 1
  refine intervalIntegral.integral_congr fun w _ ↦ ?_
  congr 1; congr 1; ring

/-- For $u_0 \in K^+(\mathbb{R})$, `unitTimeHeatProfile u₀` agrees with the unit-time heat kernel
convolution `TauCeti.heatKernel 1 ⋆ u₀`. -/
theorem unitTimeHeatProfile_eq_convolution {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    unitTimeHeatProfile u₀ = TauCeti.heatKernel 1 ⋆ u₀ := by
  ext s
  rw [unitTimeHeatProfile_eq_heatDiffusionSol_one, ← congrFun
    (heatDiffusionSol_eq_convolution hu₀ one_pos) s]

/-- Strict positivity $\Delta(s, u_0) > 0$ for all $s \in \mathbb{R}$ when
$u_0 \in K^+(\mathbb{R})$. -/
theorem unitTimeHeatProfile_pos {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (s : ℝ) :
    0 < unitTimeHeatProfile u₀ s := by
  rw [unitTimeHeatProfile_eq_heatDiffusionSol_one]
  exact heatDiffusionSol_pos hu₀ s one_pos

/-- Nonnegativity $\Delta(s, u_0) \ge 0$ for all $s \in \mathbb{R}$ when
$u_0 \in K^+(\mathbb{R})$. -/
theorem unitTimeHeatProfile_nonneg {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (s : ℝ) :
    0 ≤ unitTimeHeatProfile u₀ s :=
  (unitTimeHeatProfile_pos hu₀ s).le

/-- Uniform upper bound $\Delta(s, u_0) \le \|u_0\|_\infty$ for $u_0 \in K^+(\mathbb{R})$. -/
theorem unitTimeHeatProfile_le_supNorm {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (s : ℝ) :
    unitTimeHeatProfile u₀ s ≤ supNorm u₀ := by
  rw [unitTimeHeatProfile_eq_heatDiffusionSol_one]
  exact heatDiffusionSol_le_supNorm hu₀ s zero_le_one

/-- Strict mass upper bound $\Delta(s, u_0) < \frac{1}{2\sqrt{\pi}} \int_{-1}^1 u_0(w)\,dw$ for
$u_0 \in K^+(\mathbb{R})$. -/
theorem unitTimeHeatProfile_lt_integral {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (s : ℝ) :
    unitTimeHeatProfile u₀ s < (1 / (2 * √Real.pi)) * ∫ w in (-1 : ℝ)..1, u₀ w := by
  rw [unitTimeHeatProfile_eq_heatDiffusionSol_one]
  simpa using heatDiffusionSol_lt_integral hu₀ s one_pos

/-- Strict Gaussian decay bound
$$\Delta(s, u_0) < \frac{1}{2\sqrt{\pi}} \left(\int_{-1}^1 u_0(w)\,dw\right)
  \exp\left(-\frac{(|s| - 1)^2}{4}\right)$$
for $|s| \ge 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem unitTimeHeatProfile_lt_gaussian_of_one_le_abs {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) {s : ℝ} (hs : 1 ≤ |s|) :
    unitTimeHeatProfile u₀ s <
      (1 / (2 * √Real.pi)) * (∫ w in (-1 : ℝ)..1, u₀ w) * Real.exp (-(|s| - 1) ^ 2 / 4) := by
  rw [unitTimeHeatProfile_eq_heatDiffusionSol_one]
  simpa using heatDiffusionSol_lt_gaussian_of_one_le_abs hu₀ one_pos hs

/-- Smoothness ($C^\infty$) of `unitTimeHeatProfile u₀` on $\mathbb{R}$ for
$u_0 \in K^+(\mathbb{R})$. -/
theorem contDiff_unitTimeHeatProfile {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    ContDiff ℝ ∞ (unitTimeHeatProfile u₀) := by
  rw [unitTimeHeatProfile_eq_convolution hu₀]
  exact TauCeti.contDiff_heatKernel_convolution one_pos
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hu₀.abs_le_supNorm y)

/-- Uniform bound on the first derivative of `unitTimeHeatProfile u₀` over $\mathbb{R}$. -/
theorem exists_abs_deriv_unitTimeHeatProfile_le {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    ∃ M : ℝ, ∀ s : ℝ, |deriv (unitTimeHeatProfile u₀) s| ≤ M := by
  refine ⟨(∫ z, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel 1 : ℝ → ℝ) z‖) * supNorm u₀, fun s ↦ ?_⟩
  have hnorm : ∀ y, ‖u₀ y‖ ≤ supNorm u₀ := fun y ↦ by
    simpa [Real.norm_eq_abs] using hu₀.abs_le_supNorm y
  have h := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le one_pos (ae_of_all _ hnorm) 1 s
  rwa [← unitTimeHeatProfile_eq_convolution hu₀, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_one, Real.norm_eq_abs] at h

/-- Uniform bound on the second derivative of `unitTimeHeatProfile u₀` over $\mathbb{R}$. -/
theorem exists_abs_deriv_deriv_unitTimeHeatProfile_le {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) :
    ∃ M : ℝ, ∀ s : ℝ, |deriv (deriv (unitTimeHeatProfile u₀)) s| ≤ M := by
  refine ⟨(∫ z, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel 1 : ℝ → ℝ) z‖) * supNorm u₀, fun s ↦ ?_⟩
  have hnorm : ∀ y, ‖u₀ y‖ ≤ supNorm u₀ := fun y ↦ by
    simpa [Real.norm_eq_abs] using hu₀.abs_le_supNorm y
  have h := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le one_pos (ae_of_all _ hnorm) 2 s
  rwa [← unitTimeHeatProfile_eq_convolution hu₀, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_succ, iteratedDeriv_one, Real.norm_eq_abs] at h

/-- Excess initial profile at $t = 1$ above the homogeneous state:
$$\mathcal{E}(s; p, u_0) = \left((1 - p) + \Delta(s, u_0)^{1 - p}\right)^{\frac{1}{1 - p}}
  - (1 - p)^{\frac{1}{1 - p}}.$$ -/
def excessInitialProfile (p : ℝ) (u₀ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ((1 - p) + unitTimeHeatProfile u₀ s ^ (1 - p)) ^ (1 / (1 - p)) - (1 - p) ^ (1 / (1 - p))

theorem excessInitialProfile_def (p : ℝ) (u₀ : ℝ → ℝ) (s : ℝ) :
    excessInitialProfile p u₀ s =
      ((1 - p) + unitTimeHeatProfile u₀ s ^ (1 - p)) ^ (1 / (1 - p)) -
        (1 - p) ^ (1 / (1 - p)) := by rfl

/-- Algebraic reconstruction of the unit-time upper barrier profile from `homogeneousSublinearState`
and `excessInitialProfile`:
$$u_h(1) + \mathcal{E}(s; p, u_0) =
  \left((1 - p) + \Delta(s, u_0)^{1 - p}\right)^{\frac{1}{1 - p}}.$$ -/
theorem homogeneousSublinearState_one_add_excessInitialProfile (p : ℝ) (u₀ : ℝ → ℝ) (s : ℝ) :
    homogeneousSublinearState p 1 + excessInitialProfile p u₀ s =
      ((1 - p) + unitTimeHeatProfile u₀ s ^ (1 - p)) ^ (1 / (1 - p)) := by
  rw [homogeneousSublinearState_def, mul_one, excessInitialProfile_def]
  ring

/-- Strict positivity $\mathcal{E}(x; p, u_0) > 0$ for all $x \in \mathbb{R}$ when $p < 1$ and
$u_0 \in K^+(\mathbb{R})$. -/
theorem excessInitialProfile_pos {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x : ℝ) :
    0 < excessInitialProfile p u₀ x := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hΔ : 0 < unitTimeHeatProfile u₀ x ^ (1 - p) :=
    Real.rpow_pos_of_pos (unitTimeHeatProfile_pos hu₀ x) (1 - p)
  rw [excessInitialProfile_def, sub_pos]
  exact Real.rpow_lt_rpow h1p.le (lt_add_of_pos_right (1 - p) hΔ) (one_div_pos.mpr h1p)

/-- Pointwise upper bound
$$\mathcal{E}(x; p, u_0) \le \left((1 - p) + \|u_0\|_\infty^{1 - p}\right)^{\frac{1}{1 - p}}
  - (1 - p)^{\frac{1}{1 - p}}$$
for all $x \in \mathbb{R}$ when $p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem excessInitialProfile_le {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x : ℝ) :
    excessInitialProfile p u₀ x ≤
      ((1 - p) + supNorm u₀ ^ (1 - p)) ^ (1 / (1 - p)) - (1 - p) ^ (1 / (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hΔ_le : unitTimeHeatProfile u₀ x ^ (1 - p) ≤ supNorm u₀ ^ (1 - p) :=
    Real.rpow_le_rpow (unitTimeHeatProfile_nonneg hu₀ x) (unitTimeHeatProfile_le_supNorm hu₀ x)
      h1p.le
  rw [excessInitialProfile_def]
  refine sub_le_sub_right (Real.rpow_le_rpow ?_ (by linarith) (one_div_nonneg.mpr h1p.le)) _
  positivity [Real.rpow_nonneg (unitTimeHeatProfile_nonneg hu₀ x) (1 - p)]

private lemma bddAbove_range_abs_excessInitialProfile {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) :
    BddAbove (Set.range fun x ↦ |excessInitialProfile p u₀ x|) := by
  refine ⟨((1 - p) + supNorm u₀ ^ (1 - p)) ^ (1 / (1 - p)) - (1 - p) ^ (1 / (1 - p)), ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [abs_of_pos (excessInitialProfile_pos hp₁ hu₀ x)]
  exact excessInitialProfile_le hp₁ hu₀ x

/-- Pointwise bound $|\mathcal{E}(x; p, u_0)| \le \|\mathcal{E}(\cdot; p, u_0)\|_\infty$ for
$p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem abs_excessInitialProfile_le_supNorm {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x : ℝ) :
    |excessInitialProfile p u₀ x| ≤ supNorm (excessInitialProfile p u₀) := by
  rw [supNorm_def]
  exact le_csSup (bddAbove_range_abs_excessInitialProfile hp₁ hu₀) (Set.mem_range_self x)

/-- Pointwise bound $\mathcal{E}(x; p, u_0) \le \|\mathcal{E}(\cdot; p, u_0)\|_\infty$ for
$p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem le_supNorm_excessInitialProfile {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x : ℝ) :
    excessInitialProfile p u₀ x ≤ supNorm (excessInitialProfile p u₀) :=
  (le_abs_self _).trans (abs_excessInitialProfile_le_supNorm hp₁ hu₀ x)

/-- Uniform supremum norm bound
$$\|\mathcal{E}(\cdot; p, u_0)\|_\infty \le
  \left((1 - p) + \|u_0\|_\infty^{1 - p}\right)^{\frac{1}{1 - p}} - (1 - p)^{\frac{1}{1 - p}}$$
for $p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem supNorm_excessInitialProfile_le {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) :
    supNorm (excessInitialProfile p u₀) ≤
      ((1 - p) + supNorm u₀ ^ (1 - p)) ^ (1 / (1 - p)) - (1 - p) ^ (1 / (1 - p)) := by
  rw [supNorm_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [abs_of_pos (excessInitialProfile_pos hp₁ hu₀ x)]
  exact excessInitialProfile_le hp₁ hu₀ x

/-- Strict positivity $\|\mathcal{E}(\cdot; p, u_0)\|_\infty > 0$ for $p < 1$ and
$u_0 \in K^+(\mathbb{R})$. -/
theorem supNorm_excessInitialProfile_pos {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) :
    0 < supNorm (excessInitialProfile p u₀) :=
  (excessInitialProfile_pos hp₁ hu₀ 0).trans_le (le_supNorm_excessInitialProfile hp₁ hu₀ 0)

/-- Global $C^2$ smoothness of `excessInitialProfile p u₀` on $\mathbb{R}$ for $p < 1$ and
$u_0 \in K^+(\mathbb{R})$. -/
theorem contDiff_excessInitialProfile {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) :
    ContDiff ℝ 2 (excessInitialProfile p u₀) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hΔ_cd : ContDiff ℝ 2 (unitTimeHeatProfile u₀) :=
    (contDiff_unitTimeHeatProfile hu₀).of_le (by norm_cast)
  have hpow1 : ContDiff ℝ 2 (fun s ↦ unitTimeHeatProfile u₀ s ^ (1 - p)) :=
    hΔ_cd.rpow_const_of_ne fun s ↦ (unitTimeHeatProfile_pos hu₀ s).ne'
  have hsum_pos : ∀ s, (1 - p) + unitTimeHeatProfile u₀ s ^ (1 - p) ≠ 0 := fun s ↦
    (add_pos h1p (Real.rpow_pos_of_pos (unitTimeHeatProfile_pos hu₀ s) (1 - p))).ne'
  have hcd : ContDiff ℝ 2 (fun s ↦
      ((1 - p) + unitTimeHeatProfile u₀ s ^ (1 - p)) ^ (1 / (1 - p)) -
        (1 - p) ^ (1 / (1 - p))) :=
    ((contDiff_const.add hpow1).rpow_const_of_ne hsum_pos).sub contDiff_const
  rwa [← funext (excessInitialProfile_def p u₀)] at hcd

private lemma abs_rpow_one_add_sub_le {p r₁ r₂ M : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hr₁ : r₁ ∈ Set.Icc 0 M) (hr₂ : r₂ ∈ Set.Icc 0 M) :
    |((1 - p) + r₁) ^ (1 / (1 - p)) - ((1 - p) + r₂) ^ (1 / (1 - p))| ≤
      ((1 / (1 - p)) * ((1 - p) + M) ^ (p / (1 - p))) * |r₁ - r₂| := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  set K : ℝ := (1 / (1 - p)) * ((1 - p) + M) ^ (p / (1 - p))
  have hdiff : ∀ z ∈ Set.Icc 0 M,
      HasDerivAt (fun r : ℝ ↦ ((1 - p) + r) ^ (1 / (1 - p)))
        ((1 / (1 - p)) * ((1 - p) + z) ^ (p / (1 - p))) z := fun z hz ↦ by
    have hz_pos : 0 < (1 - p) + z := by linarith [hz.1]
    have hexp : 1 / (1 - p) - 1 = p / (1 - p) := by field_simp [h1p.ne']; ring
    refine (((hasDerivAt_id z).const_add (1 - p)).rpow_const (p := 1 / (1 - p))
      (Or.inl hz_pos.ne')).congr_deriv ?_
    simp only [id_eq, hexp]
    ring
  have hconv := (convex_Icc 0 M).norm_image_sub_le_of_norm_deriv_le
    (f := fun r : ℝ ↦ ((1 - p) + r) ^ (1 / (1 - p))) (C := K)
    (fun z hz ↦ (hdiff z hz).differentiableAt)
    (fun z hz ↦ by
      rw [(hdiff z hz).deriv, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr h1p.le)
          (Real.rpow_nonneg (by linarith [hz.1]) _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith [hz.1]) (by linarith [hz.2]) (div_nonneg hp₀.le h1p.le))
        (one_div_nonneg.mpr h1p.le))
    hr₂ hr₁
  simpa [Real.norm_eq_abs] using hconv

/-- Global $(1 - p)$-Hölder continuity of `excessInitialProfile p u₀` on $\mathbb{R}$ for
$0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem exists_holderWith_excessInitialProfile {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) :
    ∃ L : NNReal, HolderWith L ⟨1 - p, (sub_pos.mpr hp₁).le⟩ (excessInitialProfile p u₀) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have h1p_le : 1 - p ≤ 1 := by linarith
  obtain ⟨M₁, hM₁⟩ := exists_abs_deriv_unitTimeHeatProfile_le hu₀
  set K₁ : ℝ := max M₁ 0
  have hK₁ : 0 ≤ K₁ := le_max_right _ _
  have hΔ_lip : ∀ x y : ℝ,
      |unitTimeHeatProfile u₀ x - unitTimeHeatProfile u₀ y| ≤ K₁ * |x - y| := by
    intro x y
    have hcd := ((contDiff_unitTimeHeatProfile hu₀).of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ ∞))
    have hmvt := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le (C := K₁)
      (fun z _ ↦ hcd.differentiable one_ne_zero z)
      (fun z _ ↦ by rw [Real.norm_eq_abs]; exact (hM₁ z).trans (le_max_left M₁ 0))
      (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs] using hmvt
  set M₀ : ℝ := supNorm u₀ ^ (1 - p)
  set C : ℝ := (1 / (1 - p)) * ((1 - p) + M₀) ^ (p / (1 - p))
  have hC : 0 ≤ C := mul_nonneg (one_div_nonneg.mpr h1p.le)
    (Real.rpow_nonneg (by positivity [Real.rpow_nonneg (supNorm_nonneg u₀) (1 - p)]) _)
  set Lnn : ℝ≥0 := ⟨C * K₁ ^ (1 - p), mul_nonneg hC (Real.rpow_nonneg hK₁ _)⟩
  set αnn : ℝ≥0 := ⟨1 - p, h1p.le⟩
  refine ⟨Lnn, ?_⟩
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hr_mem : ∀ z : ℝ, unitTimeHeatProfile u₀ z ^ (1 - p) ∈ Set.Icc 0 M₀ := fun z ↦
    ⟨Real.rpow_nonneg (unitTimeHeatProfile_nonneg hu₀ z) _,
      Real.rpow_le_rpow (unitTimeHeatProfile_nonneg hu₀ z)
        (unitTimeHeatProfile_le_supNorm hu₀ z) h1p.le⟩
  have hstep1 : |excessInitialProfile p u₀ x - excessInitialProfile p u₀ y| ≤
      C * |unitTimeHeatProfile u₀ x ^ (1 - p) - unitTimeHeatProfile u₀ y ^ (1 - p)| := by
    rw [excessInitialProfile_def, excessInitialProfile_def, sub_sub_sub_cancel_right]
    exact abs_rpow_one_add_sub_le hp₀ hp₁ (hr_mem x) (hr_mem y)
  have hstep2 : |unitTimeHeatProfile u₀ x ^ (1 - p) - unitTimeHeatProfile u₀ y ^ (1 - p)| ≤
      |unitTimeHeatProfile u₀ x - unitTimeHeatProfile u₀ y| ^ (1 - p) := by
    have h := abs_sublinearReaction_sub_le h1p h1p_le
      (unitTimeHeatProfile u₀ x) (unitTimeHeatProfile u₀ y)
    rwa [sublinearReaction_of_nonneg (unitTimeHeatProfile_nonneg hu₀ x),
      sublinearReaction_of_nonneg (unitTimeHeatProfile_nonneg hu₀ y)] at h
  calc
    |excessInitialProfile p u₀ x - excessInitialProfile p u₀ y| ≤
        C * |unitTimeHeatProfile u₀ x - unitTimeHeatProfile u₀ y| ^ (1 - p) :=
      hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hC)
    _ ≤ C * (K₁ * |x - y|) ^ (1 - p) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hΔ_lip x y) h1p.le) hC
    _ = (Lnn : ℝ) * |x - y| ^ (αnn : ℝ) := by
      rw [Real.mul_rpow hK₁ (abs_nonneg _), ← mul_assoc]; rfl

private lemma unitTimeHeatProfile_ge_gaussian {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    (s : ℝ) :
    (1 / (2 * √Real.pi)) * (∫ w in (-1 : ℝ)..1, u₀ w) * Real.exp (-(|s| + 1) ^ 2 / 4) ≤
      unitTimeHeatProfile u₀ s := by
  rw [unitTimeHeatProfile_def, mul_assoc, ← intervalIntegral.integral_mul_const]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    ((hu₀.continuous.mul continuous_const).intervalIntegrable _ _)
    ((hu₀.continuous.mul (by fun_prop)).intervalIntegrable _ _) fun w hw ↦ ?_
  have hw_abs : |w| ≤ 1 := abs_le.mpr hw
  have htri : |w - s| ≤ |s| + 1 := by linarith [abs_sub w s]
  have hsq : (w - s) ^ 2 ≤ (|s| + 1) ^ 2 := by
    rw [← sq_abs (w - s)]; exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hu₀.nonneg w)

private lemma abs_deriv_unitTimeHeatProfile_le_gaussian {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) {s : ℝ} (hs : 1 ≤ |s|) :
    |deriv (unitTimeHeatProfile u₀) s| ≤
      (1 / (2 * √Real.pi)) * (∫ w in (-1 : ℝ)..1, u₀ w) *
        ((|s| + 1) / 2) * Real.exp (-(|s| - 1) ^ 2 / 4) := by
  set F : ℝ → ℝ → ℝ := fun x w ↦ u₀ w * Real.exp (-(1 / 4) * (w - x) ^ 2)
  set F' : ℝ → ℝ → ℝ := fun x w ↦ u₀ w * (((w - x) / 2) * Real.exp (-(1 / 4) * (w - x) ^ 2))
  have hdiff_F : ∀ w x : ℝ, HasDerivAt (fun r ↦ F r w) (F' x w) x := fun w x ↦ by
    have inner : HasDerivAt (fun r : ℝ ↦ -(1 / 4) * (w - r) ^ 2) ((w - x) / 2) x :=
      (((hasDerivAt_id x).const_sub w).pow 2).const_mul (-(1 / 4 : ℝ)) |>.congr_deriv
        (by simp only [id_eq]; ring)
    exact (inner.exp.const_mul (u₀ w)).congr_deriv (by dsimp only [F']; ring)
  have hd_int : HasDerivAt (fun x ↦ ∫ w in (-1 : ℝ)..1, F x w)
      (∫ w in (-1 : ℝ)..1, F' s w) s := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball s 1) (bound := fun _ ↦ supNorm u₀ * (|s| + 2))
      (Metric.ball_mem_nhds s one_pos)
      (Eventually.of_forall fun x ↦ (hu₀.continuous.mul (by fun_prop)).aestronglyMeasurable)
      ((hu₀.continuous.mul (by fun_prop)).intervalIntegrable _ _)
      ((hu₀.continuous.mul (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun w hw x hx ↦ ?_) intervalIntegrable_const
      (ae_of_all _ fun w _ x _ ↦ hdiff_F w x)).2
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hw
    have hw_abs : |w| ≤ 1 := abs_le.mpr ⟨hw.1.le, hw.2⟩
    have hx_lt : |x - s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have hwx : |w - x| ≤ |s| + 2 := by
      have h1 : |w - x| ≤ |w + (s - x)| + |s| := by
        simpa [show w + (s - x) - s = w - x by ring] using abs_sub (w + (s - x)) s
      have h2 := abs_add_le w (s - x)
      rw [abs_sub_comm s x] at h2
      linarith
    have hexp1 : Real.exp (-(1 / 4) * (w - x) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (w - x)])
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
      show |(2 : ℝ)| = 2 by norm_num]
    calc
      |u₀ w| * (|w - x| / 2 * Real.exp (-(1 / 4) * (w - x) ^ 2)) ≤
          supNorm u₀ * ((|s| + 2) * 1) :=
        mul_le_mul (hu₀.abs_le_supNorm w)
          (mul_le_mul (by linarith) hexp1 (Real.exp_pos _).le (by positivity))
          (by positivity) (supNorm_nonneg u₀)
      _ = supNorm u₀ * (|s| + 2) := by ring
  have hd_Δ : deriv (unitTimeHeatProfile u₀) s =
      (1 / (2 * √Real.pi)) * ∫ w in (-1 : ℝ)..1, F' s w := by
    have hfun : unitTimeHeatProfile u₀ = fun x ↦ (1 / (2 * √Real.pi)) * ∫ w in (-1 : ℝ)..1, F x w :=
      funext fun x ↦ unitTimeHeatProfile_def u₀ x
    rw [hfun]
    exact (hd_int.const_mul (1 / (2 * √Real.pi))).deriv
  rw [hd_Δ, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * √Real.pi)), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← intervalIntegral.integral_mul_const]
  refine Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_of_norm_le
    (by norm_num : (-1 : ℝ) ≤ 1) ?_
    ((hu₀.continuous.mul continuous_const).intervalIntegrable _ _)
  refine ae_of_all _ fun w hw ↦ ?_
  have hw_abs : |w| ≤ 1 := abs_le.mpr ⟨hw.1.le, hw.2⟩
  have hwx_upper : |w - s| ≤ |s| + 1 := by linarith [abs_sub w s]
  have hwx_lower : |s| - 1 ≤ |w - s| := by
    have htri : |s| - |w| ≤ |s - w| := abs_sub_abs_le_abs_sub s w
    rw [abs_sub_comm] at htri; linarith
  have hsq : (|s| - 1) ^ 2 ≤ (w - s) ^ 2 := by
    rw [← sq_abs (w - s)]; exact pow_le_pow_left₀ (sub_nonneg.mpr hs) hwx_lower 2
  have hexp_le : Real.exp (-(1 / 4) * (w - s) ^ 2) ≤ Real.exp (-(|s| - 1) ^ 2 / 4) :=
    Real.exp_le_exp.mpr (by linarith)
  dsimp only [F']
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hu₀.nonneg w), abs_div,
    show |(2 : ℝ)| = 2 by norm_num, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (div_le_div_of_nonneg_right hwx_upper zero_le_two) hexp_le
      (Real.exp_pos _).le (by positivity))
    (hu₀.nonneg w)

/-- Global Lipschitz (`1`-Hölder) continuity of `excessInitialProfile p u₀` on $\mathbb{R}$ for
$0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem exists_holderWith_one_excessInitialProfile {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    ∃ L : NNReal, HolderWith L 1 (excessInitialProfile p u₀) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hcd1 : ContDiff ℝ 1 (excessInitialProfile p u₀) :=
    (contDiff_excessInitialProfile hp₁ hu₀).of_le one_le_two
  set c₀ : ℝ := (1 / (2 * √Real.pi)) * ∫ w in (-1 : ℝ)..1, u₀ w
  have hc₀ : 0 < c₀ := mul_pos (by positivity) hu₀.intervalIntegral_pos
  set C₁ : ℝ := ((1 - p) + supNorm u₀ ^ (1 - p)) ^ (p / (1 - p))
  have hC₁ : 0 < C₁ := Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg h1p (Real.rpow_nonneg (supNorm_nonneg u₀) _)) _
  set R : ℝ := 1 + (2 * (1 + p) + 8) / (1 - p)
  have hR_ge : 1 ≤ R := by
    dsimp only [R]; linarith [div_pos (by positivity : 0 < 2 * (1 + p) + 8) h1p]
  obtain ⟨M_in, hM_in⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (hcd1.continuous_deriv le_rfl).continuousOn
  set M : ℝ := max (max M_in 0) (C₁ * c₀ ^ (1 - p))
  have hM_nonneg : 0 ≤ M := (le_max_right M_in 0).trans (le_max_left _ _)
  have hderiv_le : ∀ s : ℝ, |deriv (excessInitialProfile p u₀) s| ≤ M := by
    intro s
    by_cases hsR : |s| ≤ R
    · have hin : |deriv (excessInitialProfile p u₀) s| ≤ M_in := by
        simpa [Real.norm_eq_abs] using hM_in s (abs_le.mp hsR)
      exact hin.trans ((le_max_left M_in 0).trans (le_max_left _ _))
    · push Not at hsR
      have hs1 : 1 ≤ |s| := hR_ge.trans hsR.le
      have hΔ_pos : 0 < unitTimeHeatProfile u₀ s := unitTimeHeatProfile_pos hu₀ s
      have hΔ_cd1 : ContDiff ℝ 1 (unitTimeHeatProfile u₀) :=
        (contDiff_unitTimeHeatProfile hu₀).of_le (by norm_cast)
      have hd_Δ : HasDerivAt (unitTimeHeatProfile u₀) (deriv (unitTimeHeatProfile u₀) s) s :=
        (hΔ_cd1.differentiable one_ne_zero s).hasDerivAt
      have hd_in : HasDerivAt (fun x ↦ (1 - p) + unitTimeHeatProfile u₀ x ^ (1 - p))
          ((1 - p) * unitTimeHeatProfile u₀ s ^ (-p) * deriv (unitTimeHeatProfile u₀) s) s := by
        refine ((hd_Δ.rpow_const (p := 1 - p) (Or.inl hΔ_pos.ne')).const_add (1 - p)).congr_deriv ?_
        rw [show 1 - p - 1 = -p by ring]; ring
      have hbase_pos : 0 < (1 - p) + unitTimeHeatProfile u₀ s ^ (1 - p) :=
        add_pos h1p (Real.rpow_pos_of_pos hΔ_pos _)
      have hexp : 1 / (1 - p) - 1 = p / (1 - p) := by field_simp [h1p.ne']; ring
      have hd_E : HasDerivAt (excessInitialProfile p u₀)
          (((1 - p) + unitTimeHeatProfile u₀ s ^ (1 - p)) ^ (p / (1 - p)) *
            (unitTimeHeatProfile u₀ s ^ (-p) * deriv (unitTimeHeatProfile u₀) s)) s := by
        have hfun : excessInitialProfile p u₀ = fun x ↦
            ((1 - p) + unitTimeHeatProfile u₀ x ^ (1 - p)) ^ (1 / (1 - p)) -
              (1 - p) ^ (1 / (1 - p)) :=
          funext fun x ↦ excessInitialProfile_def p u₀ x
        rw [hfun]
        refine ((hd_in.rpow_const (p := 1 / (1 - p)) (Or.inl hbase_pos.ne')).sub_const _
          ).congr_deriv ?_
        rw [hexp]; field_simp [h1p.ne']
      rw [hd_E.deriv, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hbase_pos _),
        abs_of_pos (Real.rpow_pos_of_pos hΔ_pos _)]
      have hΔ_le_M : unitTimeHeatProfile u₀ s ^ (1 - p) ≤ supNorm u₀ ^ (1 - p) :=
        Real.rpow_le_rpow hΔ_pos.le (unitTimeHeatProfile_le_supNorm hu₀ s) h1p.le
      have hfac1 : ((1 - p) + unitTimeHeatProfile u₀ s ^ (1 - p)) ^ (p / (1 - p)) ≤ C₁ :=
        Real.rpow_le_rpow hbase_pos.le (by linarith) (div_nonneg hp₀.le h1p.le)
      have hΔ_inv : unitTimeHeatProfile u₀ s ^ (-p) ≤
          c₀ ^ (-p) * Real.exp (p * (|s| + 1) ^ 2 / 4) := by
        rw [Real.rpow_neg hΔ_pos.le, Real.rpow_neg hc₀.le]
        have hlow := unitTimeHeatProfile_ge_gaussian hu₀ s
        have hlow_pos : 0 < c₀ * Real.exp (-(|s| + 1) ^ 2 / 4) := by positivity
        refine (inv_anti₀ (Real.rpow_pos_of_pos hlow_pos p)
          (Real.rpow_le_rpow hlow_pos.le hlow hp₀.le)).trans_eq ?_
        rw [Real.mul_rpow hc₀.le (Real.exp_pos _).le, mul_inv, ← Real.exp_mul, ← Real.exp_neg]
        congr 2; ring
      have hd_up := abs_deriv_unitTimeHeatProfile_le_gaussian hu₀ hs1
      have hprod_tail : c₀ ^ (-p) * Real.exp (p * (|s| + 1) ^ 2 / 4) *
          (c₀ * ((|s| + 1) / 2) * Real.exp (-(|s| - 1) ^ 2 / 4)) ≤ c₀ ^ (1 - p) := by
        have hc₀_pow : c₀ ^ (-p) * c₀ = c₀ ^ (1 - p) := by
          rw [← Real.rpow_add_one hc₀.ne']; congr 1; ring
        have hquad : p * (|s| + 1) ^ 2 / 4 + -(|s| - 1) ^ 2 / 4 ≤ -(|s| + 1) := by
          have hs_gt : (2 * (1 + p) + 8) / (1 - p) < |s| := by dsimp only [R] at hsR; linarith
          have hmul : 2 * (1 + p) + 8 < |s| * (1 - p) := (div_lt_iff₀ h1p).mp hs_gt
          have h1 : 0 ≤ |s| * (|s| * (1 - p) - (2 * (1 + p) + 8)) :=
            mul_nonneg (abs_nonneg s) (by linarith)
          have hid : -(|s| + 1) - (p * (|s| + 1) ^ 2 / 4 + -(|s| - 1) ^ 2 / 4) =
              (|s| * (|s| * (1 - p) - (2 * (1 + p) + 8)) + 4 * (|s| - 1) + (1 - p)) / 4 := by
            ring
          linarith
        have hlin_exp : ((|s| + 1) / 2) * Real.exp (-(|s| + 1)) ≤ 1 := by
          rw [Real.exp_neg]
          have hpos_s : 0 < |s| + 1 := by positivity
          calc
            ((|s| + 1) / 2) * (Real.exp (|s| + 1))⁻¹ ≤ ((|s| + 1) / 2) * (|s| + 1)⁻¹ :=
              mul_le_mul_of_nonneg_left
                (inv_anti₀ hpos_s (by linarith [Real.add_one_le_exp (|s| + 1)])) (by positivity)
            _ = 1 / 2 := by field_simp [hpos_s.ne']
            _ ≤ 1 := by norm_num
        calc
          c₀ ^ (-p) * Real.exp (p * (|s| + 1) ^ 2 / 4) *
              (c₀ * ((|s| + 1) / 2) * Real.exp (-(|s| - 1) ^ 2 / 4)) =
              c₀ ^ (1 - p) * (((|s| + 1) / 2) *
                Real.exp (p * (|s| + 1) ^ 2 / 4 + -(|s| - 1) ^ 2 / 4)) := by
            rw [Real.exp_add, ← hc₀_pow]; ring
          _ ≤ c₀ ^ (1 - p) * (((|s| + 1) / 2) * Real.exp (-(|s| + 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by positivity))
              (Real.rpow_pos_of_pos hc₀ _).le
          _ ≤ c₀ ^ (1 - p) := by
            simpa using mul_le_mul_of_nonneg_left hlin_exp (Real.rpow_pos_of_pos hc₀ _).le
      calc
        ((1 - p) + unitTimeHeatProfile u₀ s ^ (1 - p)) ^ (p / (1 - p)) *
            (unitTimeHeatProfile u₀ s ^ (-p) * |deriv (unitTimeHeatProfile u₀) s|) ≤
            C₁ * (c₀ ^ (-p) * Real.exp (p * (|s| + 1) ^ 2 / 4) *
              (c₀ * ((|s| + 1) / 2) * Real.exp (-(|s| - 1) ^ 2 / 4))) :=
          mul_le_mul hfac1 (mul_le_mul hΔ_inv hd_up (abs_nonneg _) (by positivity))
            (by positivity) hC₁.le
        _ ≤ C₁ * c₀ ^ (1 - p) := mul_le_mul_of_nonneg_left hprod_tail hC₁.le
        _ ≤ M := le_max_right _ _
  set Mnn : ℝ≥0 := ⟨M, hM_nonneg⟩
  refine ⟨Mnn, (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).holderWith⟩
  have hmvt := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le (C := M)
    (fun z _ ↦ hcd1.differentiable one_ne_zero z)
    (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hderiv_le z)
    (mem_univ y) (mem_univ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  rw [Real.dist_eq, Real.dist_eq]
  exact hmvt

/-- Whole-line Lebesgue integrability of `excessInitialProfile p u₀` for $0 < p < 1$ and
$u_0 \in K^+(\mathbb{R})$. -/
theorem integrable_excessInitialProfile {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) :
    Integrable (excessInitialProfile p u₀) MeasureTheory.volume := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  set M₀ : ℝ := supNorm u₀ ^ (1 - p)
  have hM₀ : 0 ≤ M₀ := Real.rpow_nonneg (supNorm_nonneg u₀) _
  set K : ℝ := (1 / (1 - p)) * ((1 - p) + M₀) ^ (p / (1 - p))
  have hK : 0 ≤ K := mul_nonneg (one_div_nonneg.mpr h1p.le) (Real.rpow_nonneg (by positivity) _)
  set c₀ : ℝ := (1 / (2 * √Real.pi)) * ∫ w in (-1 : ℝ)..1, u₀ w
  have hc₀ : 0 < c₀ := mul_pos (by positivity) hu₀.intervalIntegral_pos
  set B₁ : ℝ := supNorm (excessInitialProfile p u₀) * Real.exp ((1 - p) / 8)
  set B₂ : ℝ := K * c₀ ^ (1 - p) * Real.exp ((1 - p) / 4)
  set B : ℝ := max B₁ B₂
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < (1 - p) / 8)).const_mul B).mono'
    (contDiff_excessInitialProfile hp₁ hu₀).continuous.aestronglyMeasurable
    (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (excessInitialProfile_pos hp₁ hu₀ s)]
  by_cases hs : 1 ≤ |s|
  · have hmvt : excessInitialProfile p u₀ s ≤ K * unitTimeHeatProfile u₀ s ^ (1 - p) := by
      have h := abs_rpow_one_add_sub_le hp₀ hp₁
        ⟨Real.rpow_nonneg (unitTimeHeatProfile_nonneg hu₀ s) _,
          Real.rpow_le_rpow (unitTimeHeatProfile_nonneg hu₀ s)
            (unitTimeHeatProfile_le_supNorm hu₀ s) h1p.le⟩
        ⟨le_rfl, hM₀⟩
      rw [add_zero, sub_zero, ← excessInitialProfile_def p u₀ s,
        abs_of_pos (excessInitialProfile_pos hp₁ hu₀ s),
        abs_of_pos (Real.rpow_pos_of_pos (unitTimeHeatProfile_pos hu₀ s) _)] at h
      exact h
    have hΔ_up : unitTimeHeatProfile u₀ s ^ (1 - p) ≤
        c₀ ^ (1 - p) * Real.exp (-(1 - p) * (|s| - 1) ^ 2 / 4) := by
      have hlt := (unitTimeHeatProfile_lt_gaussian_of_one_le_abs hu₀ hs).le
      refine (Real.rpow_le_rpow (unitTimeHeatProfile_nonneg hu₀ s) hlt h1p.le).trans_eq ?_
      rw [Real.mul_rpow hc₀.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
    have hquad : s ^ 2 / 2 - 1 ≤ (|s| - 1) ^ 2 := by nlinarith [sq_abs s, sq_nonneg (|s| - 2)]
    have hexp_dom : Real.exp (-(1 - p) * (|s| - 1) ^ 2 / 4) ≤
        Real.exp ((1 - p) / 4) * Real.exp (-((1 - p) / 8) * s ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hquad h1p.le])
    calc
      excessInitialProfile p u₀ s ≤
          K * (c₀ ^ (1 - p) * Real.exp (-(1 - p) * (|s| - 1) ^ 2 / 4)) :=
        hmvt.trans (mul_le_mul_of_nonneg_left hΔ_up hK)
      _ ≤ K * (c₀ ^ (1 - p) * (Real.exp ((1 - p) / 4) * Real.exp (-((1 - p) / 8) * s ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_dom (Real.rpow_pos_of_pos hc₀ _).le) hK
      _ = B₂ * Real.exp (-((1 - p) / 8) * s ^ 2) := by dsimp only [B₂]; ring
      _ ≤ B * Real.exp (-((1 - p) / 8) * s ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · push Not at hs
    have hs2 : s ^ 2 ≤ 1 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
    have hexp_ge : 1 ≤ Real.exp ((1 - p) / 8) * Real.exp (-((1 - p) / 8) * s ^ 2) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc
      excessInitialProfile p u₀ s ≤ supNorm (excessInitialProfile p u₀) * 1 :=
        (le_supNorm_excessInitialProfile hp₁ hu₀ s).trans_eq (mul_one _).symm
      _ ≤ supNorm (excessInitialProfile p u₀) *
          (Real.exp ((1 - p) / 8) * Real.exp (-((1 - p) / 8) * s ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_ge (supNorm_nonneg _)
      _ = B₁ * Real.exp (-((1 - p) / 8) * s ^ 2) := by dsimp only [B₁]; ring
      _ ≤ B * Real.exp (-((1 - p) / 8) * s ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- Total excess mass
$$I(p, u_0) = \int_{-\infty}^\infty \mathcal{E}(s; p, u_0)\,ds.$$ -/
def excessIntegral (p : ℝ) (u₀ : ℝ → ℝ) : ℝ :=
  ∫ s, excessInitialProfile p u₀ s

theorem excessIntegral_def (p : ℝ) (u₀ : ℝ → ℝ) :
    excessIntegral p u₀ = ∫ s, excessInitialProfile p u₀ s := by rfl

/-- Strict positivity $I(p, u_0) > 0$ for $0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem excessIntegral_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) :
    0 < excessIntegral p u₀ := by
  rw [excessIntegral_def, integral_pos_iff_support_of_nonneg
    (fun s ↦ (excessInitialProfile_pos hp₁ hu₀ s).le)
    (integrable_excessInitialProfile hp₀ hp₁ hu₀)]
  exact (contDiff_excessInitialProfile hp₁ hu₀).continuous.isOpen_support.measure_pos volume
    ⟨0, (excessInitialProfile_pos hp₁ hu₀ 0).ne'⟩

end Papers.arxiv_2411_07437

end
