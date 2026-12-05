module

/-
Source paper attribution (adapted work):
Title: Bohr type inequality for certain integral operators and Fourier transform on shifted disks
Authors: Vasudevarao Allu, Raju Biswas, and Rajib Mandal
Source: arXiv:2411.01674v1, https://arxiv.org/abs/2411.01674v1;
  Anal. Math. Phys. 16 (2026), article no. 15, https://doi.org/10.1007/s13324-026-01163-0
Copyright © 2024 Vasudevarao Allu, Raju Biswas, and Rajib Mandal.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties (see Section 5 disclaimer of warranties in CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
  no endorsement by the authors is implied. See Papers/arxiv_2411_01674/README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Shifted Disks, Bounded Analytic Functions, and Coefficient Bounds

This module develops the complex-analytic preliminaries for Bohr-type inequalities on the
shifted disks
$$\Omega_\gamma = \left\{z \in \mathbb{C} :
  \left|z + \frac{\gamma}{1 - \gamma}\right| < \frac{1}{1 - \gamma}\right\}, \qquad
  \gamma \in [0, 1).$$

It defines the bounded analytic class $\mathcal{B}(\Omega)$ on subsets $\Omega \subseteq
\mathbb{C}$, canonical Taylor coefficients via normalized iterated derivatives, the shifted disks
$\Omega_\gamma$ and their affine bijections with the open unit disk $\mathbb{D}$, Wiener's
coefficient inequality on $\mathbb{D}$, Ruscheweyh's higher-order Schwarz--Pick derivative bound on
$\mathbb{D}$, the shifted-disk coefficient bound on $\Omega_\gamma$, the Allu--Ghosh origin
coefficient bound for functions in $\mathcal{B}(\Omega_\gamma)$, the extremal Möbius families used
in sharpness proofs, and common real power-series identities on $(0, 1)$.

## Main declarations

* `Papers.arxiv_2411_01674.boundedAnalyticOn`: the class $\mathcal{B}(\Omega)$ of functions
  analytic on neighborhoods of $\Omega$ mapping $\Omega$ into the closed unit disk
  $\overline{\mathbb{D}}$.
* `Papers.arxiv_2411_01674.taylorCoeff`: normalized Taylor coefficient $f^{(n)}(c) / n!$, with
  ball expansion `Papers.arxiv_2411_01674.hasSum_taylorCoeff_of_differentiableOn_ball` and
  uniqueness `Papers.arxiv_2411_01674.eq_taylorCoeff_of_hasSum_ball`.
* `Papers.arxiv_2411_01674.shiftedDisk`, `Papers.arxiv_2411_01674.shiftedToUnit`,
  `Papers.arxiv_2411_01674.unitToShifted`: the shifted disk $\Omega_\gamma$ and mutual affine
  bijections between $\Omega_\gamma$ and $\mathbb{D}$.
* `Papers.arxiv_2411_01674.norm_taylorCoeff_zero_le_one_sub_norm_sq`,
  `Papers.arxiv_2411_01674.norm_coeff_ball_zero_le`,
  `Papers.arxiv_2411_01674.zero_order_factorization`: Wiener's coefficient bound
  $|a_n| \le 1 - |a_0|^2$ on $\mathbb{D}$ and its shifted-index zero-order factorization form.
* `Papers.arxiv_2411_01674.norm_iteratedDeriv_div_factorial_le`: Ruscheweyh's higher-order
  Schwarz--Pick bound
  $|f^{(n)}(\alpha)| / n! \le (1 - |f(\alpha)|^2) / ((1 - |\alpha|)^{n-1}(1 - |\alpha|^2))$ on
  $\mathbb{D}$.
* `Papers.arxiv_2411_01674.norm_coeff_shiftedDisk_le`: shifted-disk coefficient bound
  $|a_n| \le (1 - \gamma)^n (1 - |a_0|^2)$ for $f \in \mathcal{B}(\Omega_\gamma)$.
* `Papers.arxiv_2411_01674.norm_coeff_origin_of_mem_shiftedDisk_le`: origin-centered Allu--Ghosh
  coefficient bound $|a_n| \le (1 - |a_0|^2) / (1 + \gamma)$ for $f \in \mathcal{B}(\Omega_\gamma)$.
* `Papers.arxiv_2411_01674.diskAutomorphismReal`, `Papers.arxiv_2411_01674.shiftedExtremal`,
  `Papers.arxiv_2411_01674.originShiftedExtremal`: extremal Möbius families on $\mathbb{D}$ and
  $\Omega_\gamma$ with explicit power-series expansions and coefficient norms.
* `Papers.arxiv_2411_01674.quadratic_majorant_le`, `Papers.arxiv_2411_01674.hasSum_pow_div_succ`,
  `Papers.arxiv_2411_01674.hasSum_nat_div_succ_mul_pow`,
  `Papers.arxiv_2411_01674.hasSum_nat_mul_pow`: universal quadratic majorant bound and real
  power-series evaluations on $(0, 1)$.

## Source correspondence

Corresponds to Section 1 (`Allu-Biswas-Mandal.tex`, lines 86--119), Section 2 (`lines 175--194`),
and the extremal family in Section 3 (`lines 245--250`) of `arXiv:2411.01674v1`:
* Line 88 ($\mathcal{B}(\Omega)$): `Papers.arxiv_2411_01674.boundedAnalyticOn`,
  `Papers.arxiv_2411_01674.mem_boundedAnalyticOn_iff_differentiableOn`.
* Eq. (1.1) (lines 102--105, 187, 245): `Papers.arxiv_2411_01674.shiftedDisk`,
  `Papers.arxiv_2411_01674.shiftedToUnit`, `Papers.arxiv_2411_01674.unitToShifted`,
  `Papers.arxiv_2411_01674.unitDisk_subset_shiftedDisk`.
* Lemma 2.1 (lines 184--185): `Papers.arxiv_2411_01674.norm_iteratedDeriv_div_factorial_le`.
* Lemma 2.2 (lines 186--193): `Papers.arxiv_2411_01674.norm_coeff_shiftedDisk_le`.
* Eq. (3.1) (lines 245--250): `Papers.arxiv_2411_01674.diskAutomorphismReal`,
  `Papers.arxiv_2411_01674.shiftedExtremal`, `Papers.arxiv_2411_01674.hasSum_shiftedExtremal`.
-/

public section

open scoped Topology ComplexConjugate ENNReal NNReal

namespace Papers.arxiv_2411_01674

open Complex

/-! ### Bounded analytic class $\mathcal{B}(\Omega)$ -/

/-- The class $\mathcal{B}(\Omega)$ of functions analytic on neighborhoods of $\Omega \subseteq
\mathbb{C}$ whose image of $\Omega$ lies in the closed unit disk $\overline{\mathbb{D}}$. -/
def boundedAnalyticOn (Ω : Set ℂ) : Set (ℂ → ℂ) :=
  {f | AnalyticOnNhd ℂ f Ω ∧ Set.MapsTo f Ω (Metric.closedBall (0 : ℂ) 1)}

theorem boundedAnalyticOn_def (Ω : Set ℂ) :
    boundedAnalyticOn Ω =
      {f | AnalyticOnNhd ℂ f Ω ∧ Set.MapsTo f Ω (Metric.closedBall (0 : ℂ) 1)} := by
  rfl

@[simp, grind =]
theorem mem_boundedAnalyticOn_iff {Ω : Set ℂ} {f : ℂ → ℂ} :
    f ∈ boundedAnalyticOn Ω ↔
      AnalyticOnNhd ℂ f Ω ∧ Set.MapsTo f Ω (Metric.closedBall (0 : ℂ) 1) := by
  rfl

/-- On an open set $\Omega \subseteq \mathbb{C}$, membership in `boundedAnalyticOn Ω` is equivalent
to complex differentiability on $\Omega$ together with the uniform norm bound $\|f(z)\| \le 1$. -/
theorem mem_boundedAnalyticOn_iff_differentiableOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ} :
    f ∈ boundedAnalyticOn Ω ↔ DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, ‖f z‖ ≤ 1 := by
  rw [mem_boundedAnalyticOn_iff, analyticOnNhd_iff_differentiableOn hΩ]
  exact and_congr_right' ⟨fun h z hz ↦ mem_closedBall_zero_iff.mp (h hz),
    fun h z hz ↦ mem_closedBall_zero_iff.mpr (h z hz)⟩

/-- Every function in `boundedAnalyticOn Ω` is analytic on neighborhoods of $\Omega$. -/
theorem analyticOnNhd_of_mem_boundedAnalyticOn {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn Ω) : AnalyticOnNhd ℂ f Ω :=
  hf.1

/-- Every function in `boundedAnalyticOn Ω` is complex differentiable on $\Omega$. -/
theorem differentiableOn_of_mem_boundedAnalyticOn {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn Ω) : DifferentiableOn ℂ f Ω :=
  hf.1.differentiableOn

/-- Every function in `boundedAnalyticOn Ω` maps $\Omega$ into the closed unit disk. -/
theorem mapsTo_closedBall_of_mem_boundedAnalyticOn {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn Ω) : Set.MapsTo f Ω (Metric.closedBall (0 : ℂ) 1) :=
  hf.2

/-- Pointwise unit-disk bound $\|f(z)\| \le 1$ for $f \in \mathcal{B}(\Omega)$ and
$z \in \Omega$. -/
theorem norm_le_one_of_mem_boundedAnalyticOn {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn Ω) {z : ℂ} (hz : z ∈ Ω) : ‖f z‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp (hf.2 hz)

/-- Restriction monotonicity of `boundedAnalyticOn` with respect to domain inclusion. -/
theorem boundedAnalyticOn_mono {Ω₁ Ω₂ : Set ℂ} (h : Ω₁ ⊆ Ω₂) :
    boundedAnalyticOn Ω₂ ⊆ boundedAnalyticOn Ω₁ :=
  fun _ hf ↦ ⟨hf.1.mono h, hf.2.mono_left h⟩

/-- Any constant function of norm at most $1$ belongs to `boundedAnalyticOn Ω`. -/
theorem const_mem_boundedAnalyticOn {Ω : Set ℂ} {c : ℂ} (hc : ‖c‖ ≤ 1) :
    (fun _ ↦ c) ∈ boundedAnalyticOn Ω :=
  ⟨analyticOnNhd_const, fun _ _ ↦ mem_closedBall_zero_iff.mpr hc⟩

/-- Precomposition closure of `boundedAnalyticOn` along neighborhood-analytic maps. -/
theorem comp_mem_boundedAnalyticOn {Ω₁ Ω₂ : Set ℂ} {f g : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn Ω₂) (hg : AnalyticOnNhd ℂ g Ω₁)
    (hmaps : Set.MapsTo g Ω₁ Ω₂) :
    f ∘ g ∈ boundedAnalyticOn Ω₁ :=
  ⟨hf.1.comp hg hmaps, hf.2.comp hmaps⟩

/-- Precomposition closure of `boundedAnalyticOn` along holomorphic maps on an open domain. -/
theorem comp_mem_boundedAnalyticOn_of_differentiableOn {Ω₁ Ω₂ : Set ℂ} (hΩ₁ : IsOpen Ω₁)
    {f g : ℂ → ℂ} (hf : f ∈ boundedAnalyticOn Ω₂) (hg : DifferentiableOn ℂ g Ω₁)
    (hmaps : Set.MapsTo g Ω₁ Ω₂) :
    f ∘ g ∈ boundedAnalyticOn Ω₁ :=
  comp_mem_boundedAnalyticOn hf (hg.analyticOnNhd hΩ₁) hmaps

/-! ### Canonical Taylor coefficients on open balls -/

/-- The $n$-th Taylor coefficient $f^{(n)}(c) / n!$ of $f : \mathbb{C} \to \mathbb{C}$ at $c$. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (c : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f c / (n.factorial : ℂ)

theorem taylorCoeff_def (f : ℂ → ℂ) (c : ℂ) (n : ℕ) :
    taylorCoeff f c n = iteratedDeriv n f c / (n.factorial : ℂ) := by
  rfl

@[simp, grind =]
theorem taylorCoeff_zero (f : ℂ → ℂ) (c : ℂ) : taylorCoeff f c 0 = f c := by
  simp [taylorCoeff_def]

@[simp, grind =]
theorem taylorCoeff_one (f : ℂ → ℂ) (c : ℂ) : taylorCoeff f c 1 = deriv f c := by
  simp [taylorCoeff_def]

/-- Norm of the $n$-th Taylor coefficient in terms of the iterated derivative. -/
theorem norm_taylorCoeff (f : ℂ → ℂ) (c : ℂ) (n : ℕ) :
    ‖taylorCoeff f c n‖ = ‖iteratedDeriv n f c‖ / (n.factorial : ℝ) := by
  rw [taylorCoeff_def, norm_div, Complex.norm_natCast]

/-- On any open ball where $f$ is complex differentiable, the Taylor series of $f$ centered at $c$
converges pointwise to $f$. -/
theorem hasSum_taylorCoeff_of_differentiableOn_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c R)) {z : ℂ} (hz : z ∈ Metric.ball c R) :
    HasSum (fun n ↦ taylorCoeff f c n * (z - c) ^ n) (f z) := by
  refine (hasSum_taylorSeries_on_ball hf hz).congr_fun fun n ↦ ?_
  rw [taylorCoeff_def, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Every function in `boundedAnalyticOn (Metric.ball c R)` equals the sum of its Taylor series
centered at $c$ throughout `Metric.ball c R`. -/
theorem hasSum_taylorCoeff_of_mem_boundedAnalyticOn_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball c R)) {z : ℂ} (hz : z ∈ Metric.ball c R) :
    HasSum (fun n ↦ taylorCoeff f c n * (z - c) ^ n) (f z) :=
  hasSum_taylorCoeff_of_differentiableOn_ball (differentiableOn_of_mem_boundedAnalyticOn hf) hz

private lemma hasFPowerSeriesOnBall_ofScalars_of_hasSum_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) {a : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball c R, HasSum (fun n ↦ a n * (z - c) ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) c (ENNReal.ofReal R) where
  r_le := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hrR ↦ ?_
    have hr_lt : (r : ℝ) < R := by
      rw [← ENNReal.ofReal_coe_nnreal] at hrR
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hrR
    have hmem : c + ((r : ℝ) : ℂ) ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
      exact hr_lt
    have hsum : Summable (fun n ↦ ‖FormalMultilinearSeries.ofScalars ℂ a n‖ * (r : ℝ) ^ n) := by
      refine (ha _ hmem).summable.norm.congr fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, add_sub_cancel_left, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
    exact (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_summable_norm hsum
  r_pos := ENNReal.ofReal_pos.mpr hR
  hasSum := by
    intro y hy
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal] at hy
    have hy_lt : ‖y‖ < R := (ENNReal.ofReal_lt_ofReal_iff hR).mp hy
    have hmem : c + y ∈ Metric.ball c R := by
      simpa [Metric.mem_ball, dist_self_add_left] using hy_lt
    refine (ha (c + y) hmem).congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, add_sub_cancel_left]

private lemma summable_norm_mul_pow_of_hasSum_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) {a : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball c R, HasSum (fun n ↦ a n * (z - c) ^ n) (f z))
    {r : ℝ} (hr₀ : 0 ≤ r) (hrR : r < R) :
    Summable (fun n ↦ ‖a n‖ * r ^ n) := by
  have hp := hasFPowerSeriesOnBall_ofScalars_of_hasSum_ball hR ha
  let r' : ℝ≥0 := ⟨r, hr₀⟩
  have hr'_lt : (r' : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine lt_of_lt_of_le ?_ hp.r_le
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hrR
  exact ((FormalMultilinearSeries.ofScalars ℂ a).summable_norm_mul_pow hr'_lt).congr fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm]; rfl

/-- Uniqueness and holomorphicity of power series on an open disk of positive radius: if
$\sum_{n=0}^\infty a_n (z - c)^n = f(z)$ for every $z \in B(c, R)$ with $R > 0$, then $f$ is
complex differentiable on $B(c, R)$ and $a_n = f^{(n)}(c) / n!$ for every $n \in \mathbb{N}$. -/
theorem eq_taylorCoeff_of_hasSum_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) {a : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball c R, HasSum (fun n ↦ a n * (z - c) ^ n) (f z)) :
    DifferentiableOn ℂ f (Metric.ball c R) ∧ ∀ n, a n = taylorCoeff f c n := by
  have hp₁ := hasFPowerSeriesOnBall_ofScalars_of_hasSum_ball hR ha
  have heball : Metric.eball c (ENNReal.ofReal R) = Metric.ball c R := by
    ext z; simp only [Metric.mem_eball, Metric.mem_ball, edist_lt_ofReal]
  have hf_diff : DifferentiableOn ℂ f (Metric.ball c R) :=
    heball ▸ hp₁.analyticOnNhd.differentiableOn
  have hp₂ := hasFPowerSeriesOnBall_ofScalars_of_hasSum_ball hR
    (fun z hz ↦ hasSum_taylorCoeff_of_differentiableOn_ball hf_diff hz)
  have heq := hp₁.hasFPowerSeriesAt.eq_formalMultilinearSeries hp₂.hasFPowerSeriesAt
  rw [FormalMultilinearSeries.ofScalars_series_eq_iff] at heq
  exact ⟨hf_diff, congr_fun heq⟩

/-! ### Shifted disks $\Omega_\gamma$ and affine disk bijections -/

/-- The shifted open disk $\Omega_\gamma = \{z \in \mathbb{C} : |z + \gamma / (1 - \gamma)| <
1 / (1 - \gamma)\}$. -/
def shiftedDisk (γ : ℝ) : Set ℂ :=
  {z : ℂ | ‖z + (γ : ℂ) / (1 - (γ : ℂ))‖ < 1 / (1 - γ)}

theorem shiftedDisk_def (γ : ℝ) :
    shiftedDisk γ = {z : ℂ | ‖z + (γ : ℂ) / (1 - (γ : ℂ))‖ < 1 / (1 - γ)} := by
  rfl

@[simp, grind =]
theorem mem_shiftedDisk_iff {γ : ℝ} {z : ℂ} :
    z ∈ shiftedDisk γ ↔ ‖z + (γ : ℂ) / (1 - (γ : ℂ))‖ < 1 / (1 - γ) := by
  rfl

/-- Representation of `shiftedDisk γ` as the open metric ball centered at
$-\gamma / (1 - \gamma)$ of radius $1 / (1 - \gamma)$. -/
theorem shiftedDisk_eq_ball (γ : ℝ) :
    shiftedDisk γ = Metric.ball (-(γ : ℂ) / (1 - (γ : ℂ))) (1 / (1 - γ)) := by
  ext z; simp only [mem_shiftedDisk_iff, Metric.mem_ball, dist_eq_norm, neg_div, sub_neg_eq_add]

@[simp]
theorem shiftedDisk_zero : shiftedDisk 0 = Metric.ball (0 : ℂ) 1 := by
  rw [shiftedDisk_eq_ball]; simp

/-- Every shifted disk `shiftedDisk γ` is open in $\mathbb{C}$. -/
theorem isOpen_shiftedDisk (γ : ℝ) : IsOpen (shiftedDisk γ) := by
  rw [shiftedDisk_eq_ball]; exact Metric.isOpen_ball

/-- Every shifted disk `shiftedDisk γ` is convex over $\mathbb{R}$. -/
theorem convex_shiftedDisk (γ : ℝ) : Convex ℝ (shiftedDisk γ) := by
  rw [shiftedDisk_eq_ball]; exact convex_ball _ _

/-- For $\gamma \in [0, 1)$, the open unit disk $\mathbb{D}$ is contained in $\Omega_\gamma$. -/
theorem unitDisk_subset_shiftedDisk {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Metric.ball (0 : ℂ) 1 ⊆ shiftedDisk γ := by
  intro z hz
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [mem_shiftedDisk_iff]
  have hshift_norm : ‖(γ : ℂ) / (1 - (γ : ℂ))‖ = γ / (1 - γ) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hγ₀,
      show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg h1γ.le]
  calc
    ‖z + (γ : ℂ) / (1 - (γ : ℂ))‖ ≤ ‖z‖ + ‖(γ : ℂ) / (1 - (γ : ℂ))‖ := norm_add_le _ _
    _ < 1 + γ / (1 - γ) := by linarith [hshift_norm]
    _ = 1 / (1 - γ) := by field_simp [h1γ.ne']; ring

/-- The affine map $\Phi_1(z) = \gamma + (1 - \gamma) z$ sending the shifted disk $\Omega_\gamma$
onto the open unit disk $\mathbb{D}$. -/
noncomputable def shiftedToUnit (γ : ℝ) (z : ℂ) : ℂ :=
  (γ : ℂ) + (1 - (γ : ℂ)) * z

/-- The inverse affine map $\Phi(w) = (w - \gamma) / (1 - \gamma)$ sending the open unit disk
$\mathbb{D}$ onto the shifted disk $\Omega_\gamma$. -/
noncomputable def unitToShifted (γ : ℝ) (w : ℂ) : ℂ :=
  (w - (γ : ℂ)) / (1 - (γ : ℂ))

theorem shiftedToUnit_def (γ : ℝ) (z : ℂ) :
    shiftedToUnit γ z = (γ : ℂ) + (1 - (γ : ℂ)) * z := by
  rfl

theorem unitToShifted_def (γ : ℝ) (w : ℂ) :
    unitToShifted γ w = (w - (γ : ℂ)) / (1 - (γ : ℂ)) := by
  rfl

@[simp, grind =]
theorem shiftedToUnit_zero (z : ℂ) : shiftedToUnit 0 z = z := by
  simp [shiftedToUnit_def]

@[simp, grind =]
theorem unitToShifted_zero (w : ℂ) : unitToShifted 0 w = w := by
  simp [unitToShifted_def]

@[simp]
theorem unitToShifted_apply_zero (γ : ℝ) :
    unitToShifted γ 0 = -(γ : ℂ) / (1 - (γ : ℂ)) := by
  simp [unitToShifted_def]

@[simp]
theorem unitToShifted_self (γ : ℝ) : unitToShifted γ (γ : ℂ) = 0 := by
  simp [unitToShifted_def]

@[simp]
theorem shiftedToUnit_apply_zero (γ : ℝ) : shiftedToUnit γ 0 = (γ : ℂ) := by
  simp [shiftedToUnit_def]

private lemma one_sub_ofReal_ne_zero {γ : ℝ} (hγ : γ ≠ 1) : (1 : ℂ) - (γ : ℂ) ≠ 0 := by
  rw [show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; ring]
  exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hγ.symm)

@[simp]
theorem shiftedToUnit_unitToShifted {γ : ℝ} (hγ : γ ≠ 1) (w : ℂ) :
    shiftedToUnit γ (unitToShifted γ w) = w := by
  have hne := one_sub_ofReal_ne_zero hγ
  rw [shiftedToUnit_def, unitToShifted_def]; field_simp [hne]; ring

@[simp]
theorem unitToShifted_shiftedToUnit {γ : ℝ} (hγ : γ ≠ 1) (z : ℂ) :
    unitToShifted γ (shiftedToUnit γ z) = z := by
  have hne := one_sub_ofReal_ne_zero hγ
  rw [shiftedToUnit_def, unitToShifted_def]; field_simp [hne]; ring

/-- Factored form $\Phi_1(z) = (1 - \gamma)(z + \gamma / (1 - \gamma))$ for $\gamma \ne 1$. -/
theorem shiftedToUnit_eq_mul_add_div {γ : ℝ} (hγ : γ ≠ 1) (z : ℂ) :
    shiftedToUnit γ z = (1 - (γ : ℂ)) * (z + (γ : ℂ) / (1 - (γ : ℂ))) := by
  have hne := one_sub_ofReal_ne_zero hγ
  rw [shiftedToUnit_def]; field_simp [hne]; ring

/-- Shifted-center coordinate of `unitToShifted γ w` for $\gamma \ne 1$. -/
theorem unitToShifted_add_div {γ : ℝ} (hγ : γ ≠ 1) (w : ℂ) :
    unitToShifted γ w + (γ : ℂ) / (1 - (γ : ℂ)) = w / (1 - (γ : ℂ)) := by
  have hne := one_sub_ofReal_ne_zero hγ
  rw [unitToShifted_def]; field_simp [hne]; ring

/-- For $\gamma < 1$, $\|\Phi_1(z)\| = (1 - \gamma) \|z + \gamma / (1 - \gamma)\|$. -/
theorem norm_shiftedToUnit_eq {γ : ℝ} (hγ : γ < 1) (z : ℂ) :
    ‖shiftedToUnit γ z‖ = (1 - γ) * ‖z + (γ : ℂ) / (1 - (γ : ℂ))‖ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  rw [shiftedToUnit_eq_mul_add_div hγ.ne, norm_mul,
    show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg h1γ.le]

/-- Characterization of `shiftedDisk γ` via $\|\gamma + (1 - \gamma) z\| < 1$ when $\gamma < 1$. -/
theorem mem_shiftedDisk_iff_norm_shiftedToUnit_lt_one {γ : ℝ} (hγ : γ < 1) {z : ℂ} :
    z ∈ shiftedDisk γ ↔ ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖ < 1 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  rw [mem_shiftedDisk_iff, ← shiftedToUnit_def, norm_shiftedToUnit_eq hγ, lt_div_iff₀ h1γ,
    mul_comm]

/-- For $\gamma < 1$, `shiftedToUnit γ` maps `shiftedDisk γ` into the open unit disk. -/
theorem mapsTo_shiftedToUnit {γ : ℝ} (hγ : γ < 1) :
    Set.MapsTo (shiftedToUnit γ) (shiftedDisk γ) (Metric.ball (0 : ℂ) 1) := fun _ hz ↦ by
  rw [mem_ball_zero_iff, shiftedToUnit_def]
  exact (mem_shiftedDisk_iff_norm_shiftedToUnit_lt_one hγ).mp hz

/-- For $\gamma < 1$, `unitToShifted γ` maps the open unit disk into `shiftedDisk γ`. -/
theorem mapsTo_unitToShifted {γ : ℝ} (hγ : γ < 1) :
    Set.MapsTo (unitToShifted γ) (Metric.ball (0 : ℂ) 1) (shiftedDisk γ) := fun _ hw ↦ by
  rw [mem_shiftedDisk_iff_norm_shiftedToUnit_lt_one hγ, ← shiftedToUnit_def,
    shiftedToUnit_unitToShifted hγ.ne]
  exact mem_ball_zero_iff.mp hw

/-- The affine map `shiftedToUnit γ` is entire on $\mathbb{C}$. -/
theorem differentiable_shiftedToUnit (γ : ℝ) : Differentiable ℂ (shiftedToUnit γ) :=
  (differentiable_const _).add ((differentiable_const _).mul differentiable_id)

/-- The inverse affine map `unitToShifted γ` is entire on $\mathbb{C}$. -/
theorem differentiable_unitToShifted (γ : ℝ) : Differentiable ℂ (unitToShifted γ) :=
  (differentiable_id.sub (differentiable_const _)).div_const _

/-- For $\gamma < 1$, `shiftedToUnit γ` restricts to a bijection from $\Omega_\gamma$ onto
$\mathbb{D}$. -/
theorem bijOn_shiftedToUnit {γ : ℝ} (hγ : γ < 1) :
    Set.BijOn (shiftedToUnit γ) (shiftedDisk γ) (Metric.ball (0 : ℂ) 1) :=
  ⟨mapsTo_shiftedToUnit hγ,
    fun _ _ _ _ h ↦ by simpa [unitToShifted_shiftedToUnit hγ.ne] using congrArg (unitToShifted γ) h,
    fun w hw ↦ ⟨unitToShifted γ w, mapsTo_unitToShifted hγ hw, shiftedToUnit_unitToShifted hγ.ne w⟩⟩

/-- For $\gamma < 1$, `unitToShifted γ` restricts to a bijection from $\mathbb{D}$ onto
$\Omega_\gamma$. -/
theorem bijOn_unitToShifted {γ : ℝ} (hγ : γ < 1) :
    Set.BijOn (unitToShifted γ) (Metric.ball (0 : ℂ) 1) (shiftedDisk γ) :=
  ⟨mapsTo_unitToShifted hγ,
    fun _ _ _ _ h ↦ by simpa [shiftedToUnit_unitToShifted hγ.ne] using congrArg (shiftedToUnit γ) h,
    fun z hz ↦ ⟨shiftedToUnit γ z, mapsTo_shiftedToUnit hγ hz, unitToShifted_shiftedToUnit hγ.ne z⟩⟩

/-- For $\gamma < 1$ and $\rho \in [0, 1)$, the real point `unitToShifted γ ρ` belongs to
`shiftedDisk γ` and satisfies $\|\gamma + (1 - \gamma)\,\Phi(\rho)\| = \rho$. -/
theorem unitToShifted_ofReal_mem_and_norm {γ ρ : ℝ} (hγ : γ < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    unitToShifted γ (ρ : ℂ) ∈ shiftedDisk γ ∧
      ‖(γ : ℂ) + (1 - (γ : ℂ)) * unitToShifted γ (ρ : ℂ)‖ = ρ := by
  have hmem_ball : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ₀]; exact hρ₁
  refine ⟨mapsTo_unitToShifted hγ hmem_ball, ?_⟩
  rw [← shiftedToUnit_def, shiftedToUnit_unitToShifted hγ.ne, Complex.norm_real,
    Real.norm_of_nonneg hρ₀]

/-- Existence of a point $z \in \Omega_\gamma$ achieving $\|\gamma + (1 - \gamma) z\| = \rho$ for
every $\gamma < 1$ and $\rho \in [0, 1)$. -/
theorem exists_mem_shiftedDisk_norm_eq {γ ρ : ℝ} (hγ : γ < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ z ∈ shiftedDisk γ, ‖(γ : ℂ) + (1 - (γ : ℂ)) * z‖ = ρ :=
  ⟨unitToShifted γ (ρ : ℂ), unitToShifted_ofReal_mem_and_norm hγ hρ₀ hρ₁⟩

/-- Taylor series expansion of any complex-differentiable function on `shiftedDisk γ` around its
center $-\gamma / (1 - \gamma)$. -/
theorem hasSum_taylorCoeff_shiftedDisk {γ : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) {z : ℂ} (hz : z ∈ shiftedDisk γ) :
    HasSum (fun n ↦ taylorCoeff f (-(γ : ℂ) / (1 - (γ : ℂ))) n *
      (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z) := by
  rw [shiftedDisk_eq_ball] at hf hz
  refine (hasSum_taylorCoeff_of_differentiableOn_ball hf hz).congr_fun fun n ↦ ?_
  rw [neg_div, sub_neg_eq_add]

/-- Uniqueness and holomorphicity of power series on `shiftedDisk γ` for $\gamma < 1$. -/
theorem eq_taylorCoeff_of_hasSum_shiftedDisk {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z)) :
    DifferentiableOn ℂ f (shiftedDisk γ) ∧
      ∀ n, a n = taylorCoeff f (-(γ : ℂ) / (1 - (γ : ℂ))) n := by
  have hR : 0 < 1 / (1 - γ) := div_pos one_pos (sub_pos.mpr hγ)
  have ha' : ∀ z ∈ Metric.ball (-(γ : ℂ) / (1 - (γ : ℂ))) (1 / (1 - γ)),
      HasSum (fun n ↦ a n * (z - (-(γ : ℂ) / (1 - (γ : ℂ)))) ^ n) (f z) := fun z hz ↦ by
    rw [← shiftedDisk_eq_ball] at hz
    exact (ha z hz).congr_fun fun n ↦ by rw [neg_div, sub_neg_eq_add]
  obtain ⟨hf_diff, hcoeff⟩ := eq_taylorCoeff_of_hasSum_ball hR ha'
  rw [← shiftedDisk_eq_ball] at hf_diff
  exact ⟨hf_diff, hcoeff⟩

/-! ### Wiener's inequality, Ruscheweyh's lemma, and shifted-disk coefficient bounds -/

/-- Infinitesimal Schwarz--Pick bound for functions in $\mathcal{B}(\mathbb{D})$, covering both
interior self-maps and boundary-norm constant functions. -/
theorem norm_deriv_le_of_mem_boundedAnalyticOn_ball {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1))
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv f α‖ ≤ (1 - ‖f α‖ ^ 2) / (1 - ‖α‖ ^ 2) := by
  obtain ⟨hf_diff, hf_le⟩ :=
    (mem_boundedAnalyticOn_iff_differentiableOn Metric.isOpen_ball).mp hf
  by_cases hmax : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖f z₀‖ = 1
  · obtain ⟨z₀, hz₀, hfz₀⟩ := hmax
    have hisMax : IsMaxOn (norm ∘ f) (Metric.ball (0 : ℂ) 1) z₀ := fun z hz ↦ by
      simp only [Function.comp_apply, hfz₀]; exact hf_le z hz
    have hconst : Set.EqOn f (fun _ ↦ f z₀) (Metric.ball (0 : ℂ) 1) :=
      eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
        Metric.isOpen_ball hf_diff hz₀ hisMax
    have hev : f =ᶠ[𝓝 α] fun _ ↦ f z₀ :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball.mem_nhds hα, hconst⟩
    have hfα : ‖f α‖ = 1 := by rw [hconst hα, hfz₀]
    rw [hev.deriv_eq, deriv_const, norm_zero, hfα]
    norm_num
  · push Not at hmax
    have hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦
      mem_ball_zero_iff.mpr (lt_of_le_of_ne (hf_le z hz) (hmax z hz))
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hf_diff hmaps hα
    have hfz_lt : ‖f α‖ < 1 := mem_ball_zero_iff.mp (hmaps hα)
    have hden : 0 < 1 - ‖f α‖ ^ 2 := by nlinarith [norm_nonneg (f α)]
    rw [div_le_iff₀ hden, one_div_mul_eq_div] at hsp
    exact hsp

private lemma rootOfUnity_avg_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, (exp (2 * Real.pi * I / (n : ℂ)) ^ k) ^ j =
      if n ∣ k then 1 else 0 := by
  have hn0 : n ≠ 0 := by omega
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  set ω : ℂ := exp (2 * Real.pi * I / (n : ℂ))
  have hprim : IsPrimitiveRoot ω n := isPrimitiveRoot_exp n hn0
  split_ifs with hdvd
  · have hωk : ω ^ k = 1 := (hprim.pow_eq_one_iff_dvd k).mpr hdvd
    simp [hωk, inv_mul_cancel₀ hnc]
  · have hωk : ω ^ k ≠ 1 := mt (hprim.pow_eq_one_iff_dvd k).mp hdvd
    rw [geom_sum_eq hωk, ← pow_mul, mul_comm k n, pow_mul, hprim.pow_eq_one, one_pow,
      sub_self, zero_div, mul_zero]

/-- Wiener's coefficient inequality for bounded analytic functions on the open unit disk:
for $f \in \mathcal{B}(\mathbb{D})$ and $n \ge 1$, $|f^{(n)}(0)| / n! \le 1 - |f(0)|^2$. -/
theorem norm_taylorCoeff_zero_le_one_sub_norm_sq {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeff f 0 n‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨hf_diff, hf_le⟩ :=
    (mem_boundedAnalyticOn_iff_differentiableOn Metric.isOpen_ball).mp hf
  set a : ℕ → ℂ := taylorCoeff f 0
  have ha_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a k * (z - 0) ^ k) (f z) :=
    fun z hz ↦ hasSum_taylorCoeff_of_differentiableOn_ball hf_diff hz
  have hsum_sub : ∀ w ∈ Metric.ball (0 : ℂ) 1, Summable (fun m ↦ a (m * n) * w ^ m) := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    by_cases hw0 : w = 0
    · subst hw0
      refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      simp [zero_pow (Finset.notMem_singleton.mp hm)]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      set r : ℝ := ‖w‖ ^ ((n : ℝ)⁻¹)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hw_pos _
      have hr_lt : r < 1 := Real.rpow_lt_one hw_pos.le hw_lt (inv_pos.mpr (Nat.cast_pos.mpr hn))
      have hr_pow : r ^ n = ‖w‖ := by
        rw [← Real.rpow_natCast r n, ← Real.rpow_mul hw_pos.le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0), Real.rpow_one]
      have hs := summable_norm_mul_pow_of_hasSum_ball zero_lt_one ha_ball hr_pos.le hr_lt
      have hinj : Function.Injective (fun m : ℕ ↦ m * n) := mul_left_injective₀ hn0
      refine Summable.of_norm ((hs.comp_injective hinj).congr fun m ↦ ?_)
      simp only [Function.comp_apply, norm_mul, norm_pow, ← hr_pow, ← pow_mul, mul_comm n m]
  let F : ℂ → ℂ := fun w ↦ ∑' m, a (m * n) * w ^ m
  have hF_hasSum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m ↦ a (m * n) * (w - 0) ^ m) (F w) := fun w hw ↦
    (hsum_sub w hw).hasSum.congr_fun fun m ↦ by rw [sub_zero]
  obtain ⟨hF_diff, hF_coeff⟩ := eq_taylorCoeff_of_hasSum_ball zero_lt_one hF_hasSum
  set ω : ℂ := exp (2 * Real.pi * I / (n : ℂ))
  have hprim : IsPrimitiveRoot ω n := isPrimitiveRoot_exp n hn0
  have hω_norm : ‖ω‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hn0).mp
      (by rw [← norm_pow, hprim.pow_eq_one, norm_one])
  have hF_pow : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      F (z ^ n) = (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, f (ω ^ j * z) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hωz_mem : ∀ j : ℕ, ω ^ j * z ∈ Metric.ball (0 : ℂ) 1 := fun j ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_pow, hω_norm, one_pow, one_mul]; exact hz_lt
    have hsum_j : ∀ j ∈ Finset.range n,
        HasSum (fun k ↦ a k * (ω ^ j * z) ^ k) (f (ω ^ j * z)) := fun j _ ↦
      (ha_ball (ω ^ j * z) (hωz_mem j)).congr_fun fun k ↦ by rw [sub_zero]
    have havg := (hasSum_sum hsum_j).mul_left (n : ℂ)⁻¹
    have havg' : HasSum (fun k : ℕ ↦ if n ∣ k then a k * z ^ k else 0)
        ((n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, f (ω ^ j * z)) := by
      refine havg.congr_fun fun k ↦ ?_
      have hfactor : ∑ j ∈ Finset.range n, a k * (ω ^ j * z) ^ k =
          (a k * z ^ k) * ∑ j ∈ Finset.range n, (ω ^ k) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, ← pow_mul, mul_comm j k, pow_mul]; ring
      rw [hfactor, ← mul_assoc, mul_comm (n : ℂ)⁻¹, mul_assoc, rootOfUnity_avg_pow hn k]
      split_ifs <;> ring
    have hinj : Function.Injective (fun m : ℕ ↦ m * n) := mul_left_injective₀ hn0
    have hcomp : HasSum ((fun k : ℕ ↦ if n ∣ k then a k * z ^ k else 0) ∘ fun m ↦ m * n)
        ((n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, f (ω ^ j * z)) := by
      refine (hinj.hasSum_iff ?_).mpr havg'
      intro k hk
      have hndvd : ¬ (n ∣ k) := fun ⟨m, hm⟩ ↦ hk ⟨m, by linarith⟩
      simp only [hndvd, ↓reduceIte]
    have hsub : HasSum (fun m : ℕ ↦ a (m * n) * (z ^ n) ^ m)
        ((n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, f (ω ^ j * z)) := by
      refine hcomp.congr_fun fun m ↦ ?_
      simp only [Function.comp_apply, dvd_mul_left, ↓reduceIte]
      rw [← pow_mul, mul_comm n m]
    have hzn_mem : z ^ n ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz_lt hn0)
    exact (hsum_sub (z ^ n) hzn_mem).hasSum.unique hsub
  have hF_le : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ 1 := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    let z : ℂ := w ^ ((n : ℂ)⁻¹)
    have hzn : z ^ n = w := cpow_nat_inv_pow w hn0
    have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      by_contra! hge
      have h1 : 1 ≤ ‖z‖ ^ n := one_le_pow₀ hge
      rw [← norm_pow, hzn] at h1; linarith
    rw [← hzn, hF_pow z hz_mem, norm_mul, norm_inv, Complex.norm_natCast]
    have hnr_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    calc
      (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n, f (ω ^ j * z)‖
        ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖f (ω ^ j * z)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (n : ℝ)⁻¹ * ∑ _j ∈ Finset.range n, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hf_le _ ?_) (by positivity)
          rw [mem_ball_zero_iff, norm_mul, norm_pow, hω_norm, one_pow, one_mul]
          exact mem_ball_zero_iff.mp hz_mem
      _ = 1 := by simp [inv_mul_cancel₀ hnr_ne]
  have hF_mem : F ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) :=
    (mem_boundedAnalyticOn_iff_differentiableOn Metric.isOpen_ball).mpr ⟨hF_diff, hF_le⟩
  have hF0 : F 0 = f 0 := by
    have h0 := hF_coeff 0; simp only [zero_mul, taylorCoeff_zero, a] at h0; exact h0.symm
  have hF1 : deriv F 0 = taylorCoeff f 0 n := by
    have h1 := hF_coeff 1; simp only [one_mul, taylorCoeff_one, a] at h1; exact h1.symm
  have hderiv :=
    norm_deriv_le_of_mem_boundedAnalyticOn_ball hF_mem (Metric.mem_ball_self zero_lt_one)
  simpa [hF1, hF0] using hderiv

/-- Wiener's coefficient bounds for any power series $\sum_{n=0}^\infty a_n z^n = f(z)$ on the open
unit disk with $f \in \mathcal{B}(\mathbb{D})$: $|a_0| \le 1$ and $|a_n| \le 1 - |a_0|^2$ for all
$n \ge 1$. -/
theorem norm_coeff_ball_zero_le {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {a : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z)) :
    ‖a 0‖ ≤ 1 ∧ ∀ n, 1 ≤ n → ‖a n‖ ≤ 1 - ‖a 0‖ ^ 2 := by
  have ha' : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * (z - 0) ^ n) (f z) :=
    fun z hz ↦ (ha z hz).congr_fun fun n ↦ by rw [sub_zero]
  obtain ⟨_, hcoeff⟩ := eq_taylorCoeff_of_hasSum_ball zero_lt_one ha'
  have ha0 : a 0 = f 0 := by simpa using hcoeff 0
  refine ⟨ha0 ▸ norm_le_one_of_mem_boundedAnalyticOn hf (Metric.mem_ball_self zero_lt_one), ?_⟩
  intro n hn
  rw [hcoeff n, ha0]
  exact norm_taylorCoeff_zero_le_one_sub_norm_sq hf hn

/-- Zero-order factorization and Wiener coefficient bounds on $\mathbb{D}$: if
$f \in \mathcal{B}(\mathbb{D})$ has power series $\sum_{k=0}^\infty a_{m+k} z^{m+k}$ on
$\mathbb{D}$, then $g(z) = \sum_{k=0}^\infty a_{m+k} z^k$ belongs to $\mathcal{B}(\mathbb{D})$ with
that power series on $\mathbb{D}$, so $|a_m| \le 1$ and $|a_{m+k}| \le 1 - |a_m|^2$ for
$k \ge 1$. -/
theorem zero_order_factorization {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {a : ℕ → ℂ} {m : ℕ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a (m + k) * z ^ (m + k)) (f z)) :
    (fun z ↦ ∑' k, a (m + k) * z ^ k) ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun k ↦ a (m + k) * z ^ k) (∑' k, a (m + k) * z ^ k)) ∧
      ‖a m‖ ≤ 1 ∧
      ∀ k, 1 ≤ k → ‖a (m + k)‖ ≤ 1 - ‖a m‖ ^ 2 := by
  let g : ℂ → ℂ := fun z ↦ ∑' k, a (m + k) * z ^ k
  have hg_hasSum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a (m + k) * z ^ k) (g z) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have h0 : HasSum (fun k : ℕ ↦ a (m + k) * (0 : ℂ) ^ k) (a m) := by
        simpa using hasSum_single (0 : ℕ) (f := fun k : ℕ ↦ a (m + k) * (0 : ℂ) ^ k)
          (fun k hk ↦ by simp [zero_pow hk])
      simpa [g, h0.tsum_eq] using h0
    · have hzm : z ^ m ≠ 0 := pow_ne_zero m hz0
      have hcongr : HasSum (fun k ↦ a (m + k) * z ^ k) ((z ^ m)⁻¹ * f z) := by
        refine ((ha z hz).mul_left (z ^ m)⁻¹).congr_fun fun k ↦ ?_
        rw [pow_add]; field_simp [hzm]
      simpa [g, hcongr.tsum_eq] using hcongr
  have hfg : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z = z ^ m * g z := fun z hz _ ↦
    (ha z hz).unique (((hg_hasSum z hz).mul_left (z ^ m)).congr_fun fun k ↦ by rw [pow_add]; ring)
  obtain ⟨hg_diff, _⟩ := eq_taylorCoeff_of_hasSum_ball zero_lt_one
    (fun z hz ↦ (hg_hasSum z hz).congr_fun fun k ↦ by rw [sub_zero])
  have hg_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    set r₀ : ℝ := max ‖z‖ (1 / 2)
    have hr₀_lt : r₀ < 1 := max_lt hz_lt (by norm_num)
    have hbound : ∀ r ∈ Set.Ioo r₀ 1, ‖g z‖ ≤ (r ^ m)⁻¹ := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans hr.1.le)
      have hsub : closure (Metric.ball (0 : ℂ) r) ⊆ Metric.ball (0 : ℂ) 1 :=
        Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hr.2)
      have hd : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) r) := (hg_diff.mono hsub).diffContOnCl
      have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) r), ‖g w‖ ≤ (r ^ m)⁻¹ := by
        intro w hw
        have hw_norm : ‖w‖ = r :=
          mem_sphere_zero_iff_norm.mp (Metric.frontier_ball_subset_sphere hw)
        have hw_mem : w ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw_norm]; exact hr.2
        have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm; linarith
        have hfw : ‖f w‖ ≤ 1 := norm_le_one_of_mem_boundedAnalyticOn hf hw_mem
        rw [hfg w hw_mem hw0, norm_mul, norm_pow, hw_norm] at hfw
        have hle := (le_inv_mul_iff₀ (pow_pos hr_pos m)).mpr hfw
        rwa [mul_one] at hle
      have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) r) :=
        subset_closure (mem_ball_zero_iff.mpr ((le_max_left _ _).trans_lt hr.1))
      exact norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd hfront hz_cl
    let seq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 1)
    have hseq_tend : Filter.Tendsto seq Filter.atTop (𝓝 1) := by
      simpa [seq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have htend : Filter.Tendsto (fun k : ℕ ↦ (seq k ^ m)⁻¹) Filter.atTop (𝓝 ((1 ^ m)⁻¹)) :=
      (((continuous_pow m).continuousAt.tendsto.comp hseq_tend).inv₀ (by positivity))
    have hev : ∀ᶠ k : ℕ in Filter.atTop, ‖g z‖ ≤ (seq k ^ m)⁻¹ := by
      filter_upwards [hseq_tend.eventually (Ioi_mem_nhds hr₀_lt)] with k hk
      exact hbound (seq k) ⟨hk, sub_lt_self _ (by positivity)⟩
    simpa using ge_of_tendsto htend hev
  have hg_mem : g ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) :=
    (mem_boundedAnalyticOn_iff_differentiableOn Metric.isOpen_ball).mpr ⟨hg_diff, hg_le⟩
  obtain ⟨ham, hamk⟩ := norm_coeff_ball_zero_le hg_mem hg_hasSum
  simpa only [g, Nat.add_zero] using ⟨hg_mem, hg_hasSum, ham, hamk⟩

private lemma exists_taylor_poly_add_pow_mul {h : ℂ → ℂ}
    (hh : h ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) ∧
      ∀ u ∈ Metric.ball (0 : ℂ) 1,
        h u = (∑ k ∈ Finset.range (n + 1), taylorCoeff h 0 k * u ^ k) + u ^ (n + 1) * G u := by
  let c : ℕ → ℂ := taylorCoeff h 0
  let P : ℂ → ℂ := fun u ↦ ∑ k ∈ Finset.range (n + 1), c k * u ^ k
  let G : ℂ → ℂ := fun u ↦ if u = 0 then c (n + 1) else (u ^ (n + 1))⁻¹ * (h u - P u)
  have hh_hasSum : ∀ u ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ c k * u ^ k) (h u) := fun u hu ↦
    (hasSum_taylorCoeff_of_mem_boundedAnalyticOn_ball hh hu).congr_fun fun k ↦ by rw [sub_zero]
  have hG_hasSum : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m ↦ c (m + (n + 1)) * (u - 0) ^ m) (G u) := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      simp only [G, ↓reduceIte, sub_zero]
      simpa using hasSum_single (0 : ℕ) (f := fun m : ℕ ↦ c (m + (n + 1)) * (0 : ℂ) ^ m)
        (fun m hm ↦ by simp [zero_pow hm])
    · simp only [G, hu0, ↓reduceIte, sub_zero]
      have htail : HasSum (fun m ↦ c (m + (n + 1)) * u ^ (m + (n + 1))) (h u - P u) :=
        (hasSum_nat_add_iff' (f := fun k ↦ c k * u ^ k) (n + 1)).mpr (hh_hasSum u hu)
      have hun0 : u ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hu0
      refine (htail.mul_left (u ^ (n + 1))⁻¹).congr_fun fun m ↦ ?_
      rw [pow_add u m (n + 1)]; field_simp [hun0]
  obtain ⟨hG_diff, _⟩ := eq_taylorCoeff_of_hasSum_ball zero_lt_one hG_hasSum
  refine ⟨G, hG_diff, fun u _ ↦ ?_⟩
  by_cases hu0 : u = 0
  · subst hu0
    have hP0 : ∑ k ∈ Finset.range (n + 1), taylorCoeff h 0 k * (0 : ℂ) ^ k = h 0 := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
      have hrest : ∑ k ∈ Finset.Ico 1 (n + 1), taylorCoeff h 0 k * (0 : ℂ) ^ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk0 : k ≠ 0 := by linarith [(Finset.mem_Ico.mp hk).1]
          simp [zero_pow hk0]
      simp [hrest]
    simp [hP0]
  · simp only [G, hu0, ↓reduceIte, mul_inv_cancel_left₀ (pow_ne_zero (n + 1) hu0)]
    ring

private lemma taylorCoeff_comp_moebius {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {n : ℕ} (hn : 1 ≤ n)
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    let src : ℂ → ℂ := fun u ↦ (u - (-α)) / (1 - conj (-α) * u)
    let q : ℂ := ((1 - ‖α‖ ^ 2 : ℝ) : ℂ)
    taylorCoeff f α n =
      ∑ k ∈ Finset.Icc 1 n,
        taylorCoeff (f ∘ src) 0 k * q⁻¹ ^ n *
          (Nat.choose (n - 1) (k - 1) : ℂ) * (conj α) ^ (n - k) := by
  intro src q
  have hα_lt : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
  have h1α : 0 < 1 - ‖α‖ := sub_pos.mpr hα_lt
  have h1α2 : 0 < 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  let ψ : ℂ → ℂ := fun z ↦ (z - α) / (1 - conj α * z)
  have hnegα : ‖-α‖ < 1 := by simpa using hα_lt
  have hh : f ∘ src ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) :=
    comp_mem_boundedAnalyticOn_of_differentiableOn Metric.isOpen_ball hf
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnegα)
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnegα)
  have hψ_maps : Set.MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hα_lt
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hα_lt
  set h : ℂ → ℂ := f ∘ src
  set c : ℕ → ℂ := taylorCoeff h 0
  obtain ⟨G, hG_diff, hh_split⟩ := exists_taylor_poly_add_pow_mul hh n
  set δ : ℝ := 1 - ‖α‖
  have hball_sub : Metric.ball α δ ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    calc
      ‖z‖ = ‖(z - α) + α‖ := by ring_nf
      _ ≤ ‖z - α‖ + ‖α‖ := norm_add_le _ _
      _ < δ + ‖α‖ := by linarith
      _ = 1 := sub_add_cancel 1 ‖α‖
  have hq_ne : q ≠ 0 := Complex.ofReal_ne_zero.mpr h1α2.ne'
  have hq_eq : (1 : ℂ) - conj α * α = q := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq]; push_cast [q]; ring
  set β : ℂ := conj α / q
  have hψ_eq : ∀ z ∈ Metric.ball α δ,
      1 - conj α * z ≠ 0 ∧ ‖β * (z - α)‖ < 1 ∧ ψ z = ((z - α) / q) * (1 - β * (z - α))⁻¹ := by
    intro z hz
    have hz_lt : ‖z - α‖ < 1 - ‖α‖ := by simpa [Metric.mem_ball, dist_eq_norm, δ] using hz
    have hβ_lt : ‖β * (z - α)‖ < 1 := by
      rw [norm_mul, norm_div, norm_conj, Complex.norm_real, Real.norm_of_nonneg h1α2.le,
        div_mul_eq_mul_div, div_lt_one h1α2]
      nlinarith [norm_nonneg α, mul_le_mul_of_nonneg_left hz_lt.le (norm_nonneg α)]
    have h1β_ne : 1 - β * (z - α) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg norm (sub_eq_zero.mp h0); rw [norm_one] at h1; linarith
    have hden_eq : 1 - conj α * z = q * (1 - β * (z - α)) := by
      rw [show 1 - conj α * z = (1 - conj α * α) - conj α * (z - α) by ring, hq_eq]
      simp only [β]; field_simp [hq_ne]
    refine ⟨hden_eq ▸ mul_ne_zero hq_ne h1β_ne, hβ_lt, ?_⟩
    simp only [ψ, hden_eq]; field_simp [hq_ne, h1β_ne]
  let H : ℂ → ℂ := fun z ↦ (1 - conj α * z)⁻¹ ^ (n + 1) * G (ψ z)
  have hH_diff : DifferentiableOn ℂ H (Metric.ball α δ) :=
    (DifferentiableOn.pow (DifferentiableOn.inv
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
      fun z hz ↦ (hψ_eq z hz).1) (n + 1)).mul
      (hG_diff.comp (hψ_diff.mono hball_sub) (hψ_maps.mono_left hball_sub))
  let termCoeff : ℕ → ℕ → ℂ := fun k j ↦
    if k = 0 then (if j = 0 then c 0 else 0)
    else if k ≤ j then c k * q⁻¹ ^ k * (Nat.choose (j - 1) (k - 1) : ℂ) * β ^ (j - k) else 0
  have hterm_hasSum : ∀ k ∈ Finset.range (n + 1), ∀ z ∈ Metric.ball α δ,
      HasSum (fun j ↦ termCoeff k j * (z - α) ^ j) (c k * (ψ z) ^ k) := by
    intro k _ z hz
    rcases eq_or_ne k 0 with rfl | hk0
    · refine hasSum_single (0 : ℕ) fun j hj ↦ ?_
      simp [termCoeff, hj]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      obtain ⟨_, hβ_lt, hψz⟩ := hψ_eq z hz
      have hgeom := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℂ) (k - 1) hβ_lt
      rw [one_div, ← inv_pow, Nat.sub_add_cancel hk1] at hgeom
      have hmul := hgeom.mul_left (c k * q⁻¹ ^ k * (z - α) ^ k)
      have hshift : HasSum (fun j ↦ termCoeff k (j + k) * (z - α) ^ (j + k))
          (c k * (ψ z) ^ k) := by
        rw [hψz, mul_pow, div_pow, div_eq_mul_inv, ← mul_assoc,
          show c k * ((z - α) ^ k * (q ^ k)⁻¹) * (1 - β * (z - α))⁻¹ ^ k =
            (c k * q⁻¹ ^ k * (z - α) ^ k) * ((1 - β * (z - α))⁻¹ ^ k) by rw [inv_pow]; ring]
        refine hmul.congr_fun fun m ↦ ?_
        have hk_le : k ≤ m + k := Nat.le_add_left k m
        have hsub1 : m + k - 1 = m + (k - 1) := by omega
        simp only [termCoeff, hk0, ↓reduceIte, hk_le, hsub1, Nat.add_sub_cancel, mul_pow, pow_add]
        ring
      rw [← hasSum_nat_add_iff' k]
      have hinit : ∑ j ∈ Finset.range k, termCoeff k j * (z - α) ^ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj_not : ¬ (k ≤ j) := not_le.mpr (Finset.mem_range.mp hj)
          simp only [termCoeff, hk0, hj_not, ↓reduceIte, zero_mul]
      simpa [hinit] using hshift
  let remCoeff : ℕ → ℂ := fun j ↦ if n + 1 ≤ j then taylorCoeff H α (j - (n + 1)) else 0
  have hrem_hasSum : ∀ z ∈ Metric.ball α δ,
      HasSum (fun j ↦ remCoeff j * (z - α) ^ j) ((z - α) ^ (n + 1) * H z) := fun z hz ↦ by
    have hH_sum := (hasSum_taylorCoeff_of_differentiableOn_ball hH_diff hz).mul_left
      ((z - α) ^ (n + 1))
    rw [← hasSum_nat_add_iff' (n + 1)]
    have hinit : ∑ j ∈ Finset.range (n + 1), remCoeff j * (z - α) ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj_not : ¬ (n + 1 ≤ j) := not_le.mpr (Finset.mem_range.mp hj)
        simp only [remCoeff, hj_not, ↓reduceIte, zero_mul]
    rw [hinit, sub_zero]
    refine hH_sum.congr_fun fun m ↦ ?_
    simp only [remCoeff, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]; ring
  let totalCoeff : ℕ → ℂ := fun j ↦ (∑ k ∈ Finset.range (n + 1), termCoeff k j) + remCoeff j
  have hf_ball_hasSum : ∀ z ∈ Metric.ball α δ,
      HasSum (fun j ↦ totalCoeff j * (z - α) ^ j) (f z) := fun z hz ↦ by
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := hball_sub hz
    have hφψ : src (ψ z) = z := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hα_lt hz1
    have hfz : f z = (∑ k ∈ Finset.range (n + 1), c k * (ψ z) ^ k) + (z - α) ^ (n + 1) * H z := by
      calc
        f z = h (ψ z) := by simp [h, hφψ]
        _ = (∑ k ∈ Finset.range (n + 1), c k * (ψ z) ^ k) + (ψ z) ^ (n + 1) * G (ψ z) :=
          hh_split (ψ z) (hψ_maps hz1)
        _ = (∑ k ∈ Finset.range (n + 1), c k * (ψ z) ^ k) + (z - α) ^ (n + 1) * H z := by
          simp only [ψ, H, div_eq_mul_inv, mul_pow, mul_assoc]
    rw [hfz]
    exact ((hasSum_sum fun k hk ↦ hterm_hasSum k hk z hz).add (hrem_hasSum z hz)).congr_fun
      fun j ↦ by simp only [totalCoeff, add_mul, Finset.sum_mul]
  obtain ⟨_, hcoeff_α⟩ := eq_taylorCoeff_of_hasSum_ball h1α hf_ball_hasSum
  rw [← hcoeff_α n]
  have hrem0 : remCoeff n = 0 := by simp [remCoeff]
  have hn0 : n ≠ 0 := by omega
  have ht0 : termCoeff 0 n = 0 := by simp only [termCoeff, ↓reduceIte, hn0]
  simp only [totalCoeff, hrem0, add_zero]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n), ht0, zero_add,
    show Finset.Ico (0 + 1) (n + 1) = Finset.Icc 1 n by ext k; simp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨_, hkn⟩ := Finset.mem_Icc.mp hk
  have hk0 : k ≠ 0 := by omega
  simp only [termCoeff, hk0, ↓reduceIte, hkn, β, div_eq_mul_inv, mul_pow, inv_pow]
  have hqpow : (q ^ k)⁻¹ * (q ^ (n - k))⁻¹ = (q ^ n)⁻¹ := by
    rw [← mul_inv, ← pow_add, Nat.add_sub_of_le hkn]
  calc
    c k * (q ^ k)⁻¹ * (Nat.choose (n - 1) (k - 1) : ℂ) * (conj α ^ (n - k) * (q ^ (n - k))⁻¹)
      = c k * ((q ^ k)⁻¹ * (q ^ (n - k))⁻¹) *
          (Nat.choose (n - 1) (k - 1) : ℂ) * conj α ^ (n - k) := by ring
    _ = c k * (q ^ n)⁻¹ * (Nat.choose (n - 1) (k - 1) : ℂ) * conj α ^ (n - k) := by rw [hqpow]

/-- Ruscheweyh's higher-order Schwarz--Pick derivative inequality on the open unit disk:
for $f \in \mathcal{B}(\mathbb{D})$, $n \ge 1$, and $\alpha \in \mathbb{D}$,
$$
  \frac{\|f^{(n)}(\alpha)\|}{n!}
    \le \frac{1 - \|f(\alpha)\|^2}{(1 - \|\alpha\|)^{n - 1} (1 - \|\alpha\|^2)}.
$$ -/
theorem norm_iteratedDeriv_div_factorial_le {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1)) {n : ℕ} (hn : 1 ≤ n)
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDeriv n f α‖ / (n.factorial : ℝ) ≤
      (1 - ‖f α‖ ^ 2) / ((1 - ‖α‖) ^ (n - 1) * (1 - ‖α‖ ^ 2)) := by
  have hα_lt : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
  have h1α : 0 < 1 - ‖α‖ := sub_pos.mpr hα_lt
  have h1α2 : 0 < 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  let src : ℂ → ℂ := fun u ↦ (u - (-α)) / (1 - conj (-α) * u)
  have hnegα : ‖-α‖ < 1 := by simpa using hα_lt
  have hh : f ∘ src ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) :=
    comp_mem_boundedAnalyticOn_of_differentiableOn Metric.isOpen_ball hf
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnegα)
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnegα)
  have hh0 : (f ∘ src) 0 = f α := by simp [src]
  set c : ℕ → ℂ := taylorCoeff (f ∘ src) 0
  have hc_le : ∀ k, 1 ≤ k → ‖c k‖ ≤ 1 - ‖f α‖ ^ 2 := fun k hk ↦ by
    simpa only [c, hh0] using norm_taylorCoeff_zero_le_one_sub_norm_sq hh hk
  set q : ℂ := ((1 - ‖α‖ ^ 2 : ℝ) : ℂ)
  rw [← norm_taylorCoeff, taylorCoeff_comp_moebius hf hn hα]
  have hq_inv_norm : ‖q⁻¹ ^ n‖ = (1 - ‖α‖ ^ 2)⁻¹ ^ n := by
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg h1α2.le]
  calc
    ‖∑ k ∈ Finset.Icc 1 n,
        c k * q⁻¹ ^ n * (Nat.choose (n - 1) (k - 1) : ℂ) * (conj α) ^ (n - k)‖
      ≤ ∑ k ∈ Finset.Icc 1 n,
          ‖c k * q⁻¹ ^ n * (Nat.choose (n - 1) (k - 1) : ℂ) * (conj α) ^ (n - k)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 n,
          (1 - ‖f α‖ ^ 2) * (1 - ‖α‖ ^ 2)⁻¹ ^ n *
            (Nat.choose (n - 1) (k - 1) : ℝ) * ‖α‖ ^ (n - k) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
        rw [norm_mul, norm_mul, norm_mul, hq_inv_norm, Complex.norm_natCast, norm_pow, norm_conj]
        have hck := hc_le k hk1
        gcongr
    _ = (1 - ‖f α‖ ^ 2) * (1 - ‖α‖ ^ 2)⁻¹ ^ n *
          ∑ k ∈ Finset.Icc 1 n, (Nat.choose (n - 1) (k - 1) : ℝ) * ‖α‖ ^ (n - k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (1 - ‖f α‖ ^ 2) * (1 - ‖α‖ ^ 2)⁻¹ ^ n * (1 + ‖α‖) ^ (n - 1) := by
        congr 1
        have hbij : ∑ k ∈ Finset.Icc 1 n, (Nat.choose (n - 1) (k - 1) : ℝ) * ‖α‖ ^ (n - k) =
            ∑ j ∈ Finset.range (n - 1 + 1),
              (1 : ℝ) ^ j * ‖α‖ ^ (n - 1 - j) * (Nat.choose (n - 1) j : ℝ) := by
          rw [Nat.sub_add_cancel hn]
          refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
          · intro k hk
            obtain ⟨_, hkn⟩ := Finset.mem_Icc.mp hk
            exact Finset.mem_range.mpr (by omega)
          · intro k₁ hk₁ k₂ hk₂ heq
            obtain ⟨hk₁1, _⟩ := Finset.mem_Icc.mp hk₁
            obtain ⟨hk₂1, _⟩ := Finset.mem_Icc.mp hk₂
            omega
          · intro j hj
            exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by linarith [Finset.mem_range.mp hj]⟩,
              by omega⟩
          · intro k hk
            obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
            rw [one_pow, one_mul, show n - 1 - (k - 1) = n - k by omega, mul_comm]
        rw [hbij, ← add_pow]
    _ = (1 - ‖f α‖ ^ 2) / ((1 - ‖α‖) ^ (n - 1) * (1 - ‖α‖ ^ 2)) := by
        have h1add : 0 < 1 + ‖α‖ := by linarith [norm_nonneg α]
        have hfact : 1 - ‖α‖ ^ 2 = (1 - ‖α‖) * (1 + ‖α‖) := by ring
        have hpow_split : (1 - ‖α‖ ^ 2) ^ n =
            (1 - ‖α‖) ^ (n - 1) * (1 + ‖α‖) ^ (n - 1) * (1 - ‖α‖ ^ 2) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, hfact, mul_pow, ← hfact]
        rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div, hpow_split]
        field_simp [h1α.ne', h1add.ne', h1α2.ne']

/-- Constant-term norm bound $|a_0| \le 1$ for any function in $\mathcal{B}(\Omega_\gamma)$ with
shifted power series on $\Omega_\gamma$ ($\gamma < 1$). -/
theorem norm_coeff_zero_shiftedDisk_le {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z)) :
    ‖a 0‖ ≤ 1 := by
  have hc_mem : -(γ : ℂ) / (1 - (γ : ℂ)) ∈ shiftedDisk γ := by
    rw [shiftedDisk_eq_ball]
    exact Metric.mem_ball_self (div_pos one_pos (sub_pos.mpr hγ))
  obtain ⟨_, hcoeff⟩ := eq_taylorCoeff_of_hasSum_shiftedDisk hγ ha
  rw [hcoeff 0, taylorCoeff_zero]
  exact norm_le_one_of_mem_boundedAnalyticOn hf hc_mem

/-- Coefficient inequality on shifted disks: for $\gamma < 1$, if $f \in \mathcal{B}(\Omega_\gamma)$
has power-series expansion $f(z) = \sum_{n=0}^\infty a_n (z + \gamma / (1 - \gamma))^n$ on
$\Omega_\gamma$, then $\|a_n\| \le (1 - \gamma)^n (1 - \|a_0\|^2)$ for every $n \ge 1$. -/
theorem norm_coeff_shiftedDisk_le {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ ≤ (1 - γ) ^ n * (1 - ‖a 0‖ ^ 2) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  let g : ℂ → ℂ := f ∘ unitToShifted γ
  have hg : g ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) :=
    comp_mem_boundedAnalyticOn_of_differentiableOn Metric.isOpen_ball hf
      (differentiable_unitToShifted γ).differentiableOn (mapsTo_unitToShifted hγ)
  have hg_hasSum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k ↦ (a k / (1 - (γ : ℂ)) ^ k) * w ^ k) (g w) := fun w hw ↦
    (ha (unitToShifted γ w) (mapsTo_unitToShifted hγ hw)).congr_fun fun k ↦ by
      rw [unitToShifted_add_div hγ.ne, div_pow]; ring
  obtain ⟨_, hbound⟩ := norm_coeff_ball_zero_le hg hg_hasSum
  have hn_bound := hbound n hn
  simp only [pow_zero, div_one] at hn_bound
  rw [norm_div, norm_pow,
    show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg h1γ.le,
    div_le_iff₀ (pow_pos h1γ n), mul_comm] at hn_bound
  exact hn_bound

/-- Divided form $\|a_n\| / (1 - \gamma)^n \le 1 - \|a_0\|^2$ of the shifted-disk coefficient
bound for $\gamma < 1$ and $n \ge 1$. -/
theorem norm_div_one_sub_pow_coeff_shiftedDisk_le {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ / (1 - γ) ^ n ≤ 1 - ‖a 0‖ ^ 2 := by
  rw [div_le_iff₀ (pow_pos (sub_pos.mpr hγ) n), mul_comm]
  exact norm_coeff_shiftedDisk_le hγ hf ha hn

/-- Origin-centered Allu--Ghosh coefficient bound for functions in $\mathcal{B}(\Omega_\gamma)$:
for $\gamma \in [0, 1)$, if $f \in \mathcal{B}(\Omega_\gamma)$ has origin Maclaurin expansion
$f(z) = \sum_{n=0}^\infty a_n z^n$ on $\mathbb{D}$, then
$\|a_n\| \le (1 - \|a_0\|^2) / (1 + \gamma)$ for every $n \ge 1$. -/
theorem norm_coeff_origin_of_mem_shiftedDisk_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {f : ℂ → ℂ} (hf : f ∈ boundedAnalyticOn (shiftedDisk γ)) {a : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ ≤ (1 - ‖a 0‖ ^ 2) / (1 + γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1addγ : 0 < 1 + γ := by linarith
  let g : ℂ → ℂ := f ∘ unitToShifted γ
  have hg : g ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) :=
    comp_mem_boundedAnalyticOn_of_differentiableOn Metric.isOpen_ball hf
      (differentiable_unitToShifted γ).differentiableOn (mapsTo_unitToShifted hγ₁)
  have hγ_mem : (γ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hγ₀]; exact hγ₁
  have hg_diff_sub : DifferentiableOn ℂ g (Metric.ball (γ : ℂ) (1 - γ)) := by
    refine (differentiableOn_of_mem_boundedAnalyticOn hg).mono fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    calc
      ‖w‖ = ‖(w - (γ : ℂ)) + (γ : ℂ)‖ := by ring_nf
      _ ≤ ‖w - (γ : ℂ)‖ + ‖(γ : ℂ)‖ := norm_add_le _ _
      _ < (1 - γ) + γ := by rw [Complex.norm_real, Real.norm_of_nonneg hγ₀]; linarith
      _ = 1 := sub_add_cancel 1 γ
  have hf_taylor_rel : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k ↦ (taylorCoeff g (γ : ℂ) k * (1 - (γ : ℂ)) ^ k) * (z - 0) ^ k) (f z) := by
    intro z hz
    have hw_mem : shiftedToUnit γ z ∈ Metric.ball (γ : ℂ) (1 - γ) := by
      rw [Metric.mem_ball, dist_eq_norm, shiftedToUnit_def, add_sub_cancel_left, norm_mul,
        show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg h1γ.le]
      exact mul_lt_of_lt_one_right h1γ (mem_ball_zero_iff.mp hz)
    have hsum := hasSum_taylorCoeff_of_differentiableOn_ball hg_diff_sub hw_mem
    have hg_eq : g (shiftedToUnit γ z) = f z := by simp [g, unitToShifted_shiftedToUnit hγ₁.ne]
    rw [hg_eq] at hsum
    exact hsum.congr_fun fun k ↦ by
      rw [shiftedToUnit_def, add_sub_cancel_left, mul_pow, sub_zero]; ring
  have ha' : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k ↦ a k * (z - 0) ^ k) (f z) :=
    fun z hz ↦ (ha z hz).congr_fun fun k ↦ by rw [sub_zero]
  obtain ⟨_, ha_eq⟩ := eq_taylorCoeff_of_hasSum_ball zero_lt_one ha'
  obtain ⟨_, hg_eq⟩ := eq_taylorCoeff_of_hasSum_ball zero_lt_one hf_taylor_rel
  have ha0 : a 0 = g (γ : ℂ) := by
    rw [ha_eq 0, ← hg_eq 0, pow_zero, mul_one, taylorCoeff_zero]
  have han : a n = taylorCoeff g (γ : ℂ) n * (1 - (γ : ℂ)) ^ n := by rw [ha_eq n, ← hg_eq n]
  have hlem1 := norm_iteratedDeriv_div_factorial_le hg hn hγ_mem
  have hγ_norm : ‖(γ : ℂ)‖ = γ := by rw [Complex.norm_real, Real.norm_of_nonneg hγ₀]
  rw [hγ_norm, ← ha0] at hlem1
  rw [han, norm_mul, norm_taylorCoeff, norm_pow,
    show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg h1γ.le]
  calc
    (‖iteratedDeriv n g (γ : ℂ)‖ / (n.factorial : ℝ)) * (1 - γ) ^ n
      ≤ ((1 - ‖a 0‖ ^ 2) / ((1 - γ) ^ (n - 1) * (1 - γ ^ 2))) * (1 - γ) ^ n := by gcongr
    _ = (1 - ‖a 0‖ ^ 2) / (1 + γ) := by
          have hpow : (1 - γ) ^ n = (1 - γ) ^ (n - 1) * (1 - γ) := by
            conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
          rw [hpow, show 1 - γ ^ 2 = (1 - γ) * (1 + γ) by ring]
          field_simp [h1γ.ne', h1addγ.ne']

/-! ### Extremal Möbius families and power-series helpers -/

/-- The real-parameter unit-disk Möbius automorphism $\psi_a(w) = (a - w) / (1 - a w)$. -/
noncomputable def diskAutomorphismReal (a : ℝ) (w : ℂ) : ℂ :=
  ((a : ℂ) - w) / (1 - (a : ℂ) * w)

theorem diskAutomorphismReal_def (a : ℝ) (w : ℂ) :
    diskAutomorphismReal a w = ((a : ℂ) - w) / (1 - (a : ℂ) * w) := by
  rfl

@[simp, grind =]
theorem diskAutomorphismReal_apply_zero (a : ℝ) :
    diskAutomorphismReal a 0 = (a : ℂ) := by
  simp [diskAutomorphismReal_def]

/-- Maclaurin coefficients of `diskAutomorphismReal a`: $a$ at index $0$ and
$-a^{n-1}(1 - a^2)$ for $n \ge 1$. -/
noncomputable def diskAutomorphismCoeff (a : ℝ) : ℕ → ℂ
  | 0 => (a : ℂ)
  | n + 1 => -((a ^ n * (1 - a ^ 2) : ℝ) : ℂ)

theorem diskAutomorphismCoeff_def (a : ℝ) (n : ℕ) :
    diskAutomorphismCoeff a n =
      match n with
      | 0 => (a : ℂ)
      | k + 1 => -((a ^ k * (1 - a ^ 2) : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem diskAutomorphismCoeff_zero (a : ℝ) :
    diskAutomorphismCoeff a 0 = (a : ℂ) := by
  rfl

@[simp, grind =]
theorem diskAutomorphismCoeff_succ (a : ℝ) (n : ℕ) :
    diskAutomorphismCoeff a (n + 1) = -((a ^ n * (1 - a ^ 2) : ℝ) : ℂ) := by
  rfl

/-- For $a \ge 0$, the zeroth coefficient of `diskAutomorphismReal a` has modulus $a$. -/
theorem norm_diskAutomorphismCoeff_zero {a : ℝ} (ha : 0 ≤ a) :
    ‖diskAutomorphismCoeff a 0‖ = a := by
  rw [diskAutomorphismCoeff_zero, Complex.norm_real, Real.norm_of_nonneg ha]

/-- For $a \in [0, 1]$, the $(n + 1)$-th coefficient of `diskAutomorphismReal a` has modulus
$a^n (1 - a^2)$. -/
theorem norm_diskAutomorphismCoeff_succ {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (n : ℕ) :
    ‖diskAutomorphismCoeff a (n + 1)‖ = a ^ n * (1 - a ^ 2) := by
  have hnonneg : 0 ≤ a ^ n * (1 - a ^ 2) := mul_nonneg (pow_nonneg ha₀ n) (by nlinarith)
  rw [diskAutomorphismCoeff_succ, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnonneg]

/-- For $|a| < 1$, `diskAutomorphismReal a` belongs to $\mathcal{B}(\mathbb{D})$. -/
theorem diskAutomorphismReal_mem_boundedAnalyticOn {a : ℝ} (ha : |a| < 1) :
    diskAutomorphismReal a ∈ boundedAnalyticOn (Metric.ball (0 : ℂ) 1) := by
  have ha_norm : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ha
  have heq : diskAutomorphismReal a = fun w ↦ -((w - (a : ℂ)) / (1 - conj (a : ℂ) * w)) := by
    ext w; rw [diskAutomorphismReal_def, conj_ofReal]; ring
  rw [heq, mem_boundedAnalyticOn_iff_differentiableOn Metric.isOpen_ball]
  refine ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_norm).neg,
    fun w hw ↦ ?_⟩
  rw [norm_neg]
  exact le_of_lt (mem_ball_zero_iff.mp
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_norm hw))

/-- Power-series expansion of `diskAutomorphismReal a` on the open unit disk for $|a| \le 1$. -/
theorem hasSum_diskAutomorphismReal {a : ℝ} (ha : |a| ≤ 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n ↦ diskAutomorphismCoeff a n * w ^ n) (diskAutomorphismReal a w) := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have haw_lt : ‖(a : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg w, abs_nonneg a]
  have hne : 1 - (a : ℂ) * w ≠ 0 := fun h0 ↦ by
    have h1 := congrArg norm (sub_eq_zero.mp h0); rw [norm_one] at h1; linarith
  have hgeom := (hasSum_geometric_of_norm_lt_one haw_lt).mul_left (-((1 - (a : ℂ) ^ 2) * w))
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, diskAutomorphismCoeff_zero, pow_zero, mul_one,
    diskAutomorphismCoeff_succ]
  have hval : diskAutomorphismReal a w - (a : ℂ) =
      -((1 - (a : ℂ) ^ 2) * w) * (1 - (a : ℂ) * w)⁻¹ := by
    rw [diskAutomorphismReal_def]; field_simp [hne]; ring
  rw [hval]
  refine hgeom.congr_fun fun n ↦ ?_
  push_cast; rw [mul_pow, pow_succ]; ring

/-- The shifted-disk extremal Möbius function
$f_1(z) = \psi_a(\gamma + (1 - \gamma) z)$ on $\Omega_\gamma$. -/
noncomputable def shiftedExtremal (γ a : ℝ) (z : ℂ) : ℂ :=
  diskAutomorphismReal a (shiftedToUnit γ z)

theorem shiftedExtremal_def (γ a : ℝ) (z : ℂ) :
    shiftedExtremal γ a z = diskAutomorphismReal a (shiftedToUnit γ z) := by
  rfl

/-- Shifted Taylor coefficients of `shiftedExtremal γ a` around $-\gamma / (1 - \gamma)$. -/
noncomputable def shiftedExtremalCoeff (γ a : ℝ) (n : ℕ) : ℂ :=
  diskAutomorphismCoeff a n * (1 - (γ : ℂ)) ^ n

theorem shiftedExtremalCoeff_def (γ a : ℝ) (n : ℕ) :
    shiftedExtremalCoeff γ a n = diskAutomorphismCoeff a n * (1 - (γ : ℂ)) ^ n := by
  rfl

@[simp, grind =]
theorem shiftedExtremalCoeff_zero (γ a : ℝ) :
    shiftedExtremalCoeff γ a 0 = (a : ℂ) := by
  simp [shiftedExtremalCoeff_def]

@[simp, grind =]
theorem shiftedExtremalCoeff_succ (γ a : ℝ) (n : ℕ) :
    shiftedExtremalCoeff γ a (n + 1) =
      -((a ^ n * (1 - a ^ 2) * (1 - γ) ^ (n + 1) : ℝ) : ℂ) := by
  rw [shiftedExtremalCoeff_def, diskAutomorphismCoeff_succ]; push_cast; ring

/-- For $a \ge 0$, the zeroth shifted coefficient of `shiftedExtremal γ a` has modulus $a$. -/
theorem norm_shiftedExtremalCoeff_zero {a : ℝ} (γ : ℝ) (ha : 0 ≤ a) :
    ‖shiftedExtremalCoeff γ a 0‖ = a := by
  rw [shiftedExtremalCoeff_zero, Complex.norm_real, Real.norm_of_nonneg ha]

/-- For $\gamma \le 1$ and $a \in [0, 1]$, the $(n + 1)$-th shifted coefficient of
`shiftedExtremal γ a` has modulus $a^n (1 - a^2) (1 - \gamma)^{n + 1}$. -/
theorem norm_shiftedExtremalCoeff_succ {γ a : ℝ} (hγ : γ ≤ 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (n : ℕ) :
    ‖shiftedExtremalCoeff γ a (n + 1)‖ = a ^ n * (1 - a ^ 2) * (1 - γ) ^ (n + 1) := by
  have hnonneg : 0 ≤ a ^ n * (1 - a ^ 2) * (1 - γ) ^ (n + 1) :=
    mul_nonneg (mul_nonneg (pow_nonneg ha₀ n) (by nlinarith))
      (pow_nonneg (sub_nonneg.mpr hγ) (n + 1))
  rw [shiftedExtremalCoeff_succ, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnonneg]

/-- Normalized shifted coefficient norm $\|A_{n+1}\| / (1 - \gamma)^{n+1} = a^n (1 - a^2)$. -/
theorem norm_shiftedExtremalCoeff_succ_div {γ a : ℝ} (hγ : γ < 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (n : ℕ) :
    ‖shiftedExtremalCoeff γ a (n + 1)‖ / (1 - γ) ^ (n + 1) = a ^ n * (1 - a ^ 2) := by
  rw [norm_shiftedExtremalCoeff_succ hγ.le ha₀ ha₁,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_pos.mpr hγ).ne')]

/-- For $\gamma < 1$ and $|a| < 1$, `shiftedExtremal γ a` belongs to
$\mathcal{B}(\Omega_\gamma)$. -/
theorem shiftedExtremal_mem_boundedAnalyticOn {γ a : ℝ} (hγ : γ < 1) (ha : |a| < 1) :
    shiftedExtremal γ a ∈ boundedAnalyticOn (shiftedDisk γ) :=
  comp_mem_boundedAnalyticOn_of_differentiableOn (isOpen_shiftedDisk γ)
    (diskAutomorphismReal_mem_boundedAnalyticOn ha)
    (differentiable_shiftedToUnit γ).differentiableOn
    (mapsTo_shiftedToUnit hγ)

/-- Shifted power-series expansion of `shiftedExtremal γ a` on $\Omega_\gamma$ for $\gamma < 1$
and $|a| \le 1$. -/
theorem hasSum_shiftedExtremal {γ a : ℝ} (hγ : γ < 1) (ha : |a| ≤ 1) {z : ℂ}
    (hz : z ∈ shiftedDisk γ) :
    HasSum (fun n ↦ shiftedExtremalCoeff γ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n)
      (shiftedExtremal γ a z) := by
  rw [shiftedExtremal_def]
  refine (hasSum_diskAutomorphismReal ha (mapsTo_shiftedToUnit hγ hz)).congr_fun fun n ↦ ?_
  rw [shiftedExtremalCoeff_def, shiftedToUnit_eq_mul_add_div hγ.ne, mul_pow, mul_assoc]

/-- The origin-centered extremal Möbius function
$z \mapsto \psi_a(z / ((1 + \gamma) - \gamma z))$ mapping $\Omega_\gamma$ into $\mathbb{D}$. -/
noncomputable def originShiftedExtremal (γ a : ℝ) (z : ℂ) : ℂ :=
  diskAutomorphismReal a (z / ((1 + (γ : ℂ)) - (γ : ℂ) * z))

theorem originShiftedExtremal_def (γ a : ℝ) (z : ℂ) :
    originShiftedExtremal γ a z = diskAutomorphismReal a (z / ((1 + (γ : ℂ)) - (γ : ℂ) * z)) := by
  rfl

/-- Origin Maclaurin coefficients of `originShiftedExtremal γ a`: $a$ at index $0$ and
$-((1 - a^2) / (1 + \gamma)) ((\gamma + a) / (1 + \gamma))^n$ at index $n + 1$. -/
noncomputable def originShiftedExtremalCoeff (γ a : ℝ) : ℕ → ℂ
  | 0 => (a : ℂ)
  | n + 1 => -((((1 - a ^ 2) / (1 + γ)) * ((γ + a) / (1 + γ)) ^ n : ℝ) : ℂ)

theorem originShiftedExtremalCoeff_def (γ a : ℝ) (n : ℕ) :
    originShiftedExtremalCoeff γ a n =
      match n with
      | 0 => (a : ℂ)
      | k + 1 => -((((1 - a ^ 2) / (1 + γ)) * ((γ + a) / (1 + γ)) ^ k : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem originShiftedExtremalCoeff_zero (γ a : ℝ) :
    originShiftedExtremalCoeff γ a 0 = (a : ℂ) := by
  rfl

@[simp, grind =]
theorem originShiftedExtremalCoeff_succ (γ a : ℝ) (n : ℕ) :
    originShiftedExtremalCoeff γ a (n + 1) =
      -((((1 - a ^ 2) / (1 + γ)) * ((γ + a) / (1 + γ)) ^ n : ℝ) : ℂ) := by
  rfl

/-- For $a \ge 0$, the zeroth Maclaurin coefficient of `originShiftedExtremal γ a` has modulus
$a$. -/
theorem norm_originShiftedExtremalCoeff_zero {a : ℝ} (γ : ℝ) (ha : 0 ≤ a) :
    ‖originShiftedExtremalCoeff γ a 0‖ = a := by
  rw [originShiftedExtremalCoeff_zero, Complex.norm_real, Real.norm_of_nonneg ha]

/-- For $\gamma \ge 0$ and $a \in [0, 1]$, the $(n + 1)$-th Maclaurin coefficient of
`originShiftedExtremal γ a` has modulus
$((1 - a^2) / (1 + \gamma)) ((\gamma + a) / (1 + \gamma))^n$. -/
theorem norm_originShiftedExtremalCoeff_succ {γ a : ℝ} (hγ : 0 ≤ γ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (n : ℕ) :
    ‖originShiftedExtremalCoeff γ a (n + 1)‖ =
      ((1 - a ^ 2) / (1 + γ)) * ((γ + a) / (1 + γ)) ^ n := by
  have h1γ : 0 < 1 + γ := by linarith
  have hnonneg : 0 ≤ ((1 - a ^ 2) / (1 + γ)) * ((γ + a) / (1 + γ)) ^ n :=
    mul_nonneg (div_nonneg (by nlinarith) h1γ.le)
      (pow_nonneg (div_nonneg (by linarith) h1γ.le) n)
  rw [originShiftedExtremalCoeff_succ, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnonneg]

/-- For $\gamma \in [0, 1)$ and $a \in [0, 1)$, `originShiftedExtremal γ a` belongs to
$\mathcal{B}(\Omega_\gamma)$. -/
theorem originShiftedExtremal_mem_boundedAnalyticOn {γ a : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    originShiftedExtremal γ a ∈ boundedAnalyticOn (shiftedDisk γ) := by
  have hγ_norm : ‖(γ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hγ₀]; exact hγ₁
  have hne1γ : (1 : ℂ) - (γ : ℂ) ≠ 0 := one_sub_ofReal_ne_zero hγ₁.ne
  let θ : ℂ → ℂ := fun z ↦ z / ((1 + (γ : ℂ)) - (γ : ℂ) * z)
  have hθ_eq : ∀ z ∈ shiftedDisk γ,
      (1 + (γ : ℂ)) - (γ : ℂ) * z ≠ 0 ∧
        θ z = (shiftedToUnit γ z - (γ : ℂ)) / (1 - conj (γ : ℂ) * shiftedToUnit γ z) := by
    intro z hz
    set u : ℂ := shiftedToUnit γ z with hu_def
    have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp (mapsTo_shiftedToUnit hγ₁ hz)
    have h1γu_ne : 1 - conj (γ : ℂ) * u ≠ 0 := fun h0 ↦ by
      have hmul_lt : ‖conj (γ : ℂ) * u‖ < 1 := by
        rw [norm_mul, norm_conj]; nlinarith [norm_nonneg u, norm_nonneg (γ : ℂ)]
      have h1 := congrArg norm (sub_eq_zero.mp h0); rw [norm_one] at h1; linarith
    have hz_eq : z = (u - (γ : ℂ)) / (1 - (γ : ℂ)) := by
      simpa [unitToShifted_def, ← hu_def] using (unitToShifted_shiftedToUnit hγ₁.ne z).symm
    have hden : (1 + (γ : ℂ)) - (γ : ℂ) * z = (1 - conj (γ : ℂ) * u) / (1 - (γ : ℂ)) := by
      rw [hz_eq, conj_ofReal]; field_simp [hne1γ]; ring
    have hden_ne : (1 + (γ : ℂ)) - (γ : ℂ) * z ≠ 0 := hden ▸ div_ne_zero h1γu_ne hne1γ
    refine ⟨hden_ne, ?_⟩
    change z / ((1 + (γ : ℂ)) - (γ : ℂ) * z) = (u - (γ : ℂ)) / (1 - conj (γ : ℂ) * u)
    rw [hden, hz_eq]
    field_simp [hne1γ, h1γu_ne]
  have hθ_maps : Set.MapsTo θ (shiftedDisk γ) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [(hθ_eq z hz).2]
    exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hγ_norm
      (mapsTo_shiftedToUnit hγ₁ hz)
  have hθ_diff : DifferentiableOn ℂ θ (shiftedDisk γ) :=
    DifferentiableOn.div differentiableOn_id
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
      fun z hz ↦ (hθ_eq z hz).1
  have ha_abs : |a| < 1 := by rwa [abs_of_nonneg ha₀]
  exact comp_mem_boundedAnalyticOn_of_differentiableOn (isOpen_shiftedDisk γ)
    (diskAutomorphismReal_mem_boundedAnalyticOn ha_abs) hθ_diff hθ_maps

/-- Origin Maclaurin expansion of `originShiftedExtremal γ a` on the open unit disk $\mathbb{D}$
for $\gamma \in [0, 1)$ and $a \in [0, 1]$. -/
theorem hasSum_originShiftedExtremal {γ a : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n ↦ originShiftedExtremalCoeff γ a n * z ^ n)
      (originShiftedExtremal γ a z) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1γ : 0 < 1 + γ := by linarith
  have h1γc_ne : (1 : ℂ) + (γ : ℂ) ≠ 0 := by
    rw [show (1 : ℂ) + (γ : ℂ) = ((1 + γ : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr h1γ.ne'
  set q : ℝ := (γ + a) / (1 + γ)
  have hq_nonneg : 0 ≤ q := div_nonneg (by linarith) h1γ.le
  have hq_le : q ≤ 1 := (div_le_one h1γ).mpr (by linarith)
  have hqz_lt : ‖(q : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq_nonneg]
    nlinarith [norm_nonneg z]
  have h1qz_ne : 1 - (q : ℂ) * z ≠ 0 := fun h0 ↦ by
    have h1 := congrArg norm (sub_eq_zero.mp h0); rw [norm_one] at h1; linarith
  have hden_ne : (1 + (γ : ℂ)) - (γ : ℂ) * z ≠ 0 := fun h0 ↦ by
    have hγz_lt : ‖(γ : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ₀]
      nlinarith [norm_nonneg z]
    have hnorm : 1 + γ = ‖(γ : ℂ) * z‖ := by
      rw [← sub_eq_zero.mp h0, show (1 : ℂ) + (γ : ℂ) = ((1 + γ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg h1γ.le]
    linarith
  have hqc_eq : (q : ℂ) = ((γ : ℂ) + (a : ℂ)) / (1 + (γ : ℂ)) := by simp [q]
  have hgeom := (hasSum_geometric_of_norm_lt_one hqz_lt).mul_left
    (-((((1 - a ^ 2) / (1 + γ) : ℝ) : ℂ) * z))
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, originShiftedExtremalCoeff_zero, pow_zero, mul_one,
    originShiftedExtremalCoeff_succ]
  have hval : originShiftedExtremal γ a z - (a : ℂ) =
      -((((1 - a ^ 2) / (1 + γ) : ℝ) : ℂ) * z) * (1 - (q : ℂ) * z)⁻¹ := by
    rw [originShiftedExtremal_def, diskAutomorphismReal_def]
    let d : ℂ := (1 + (γ : ℂ)) - (γ : ℂ) * z
    have hd_ne : d ≠ 0 := hden_ne
    have hdq : (1 + (γ : ℂ)) * (1 - (q : ℂ) * z) = d - (a : ℂ) * z := by
      rw [mul_sub, mul_one, ← mul_assoc, hqc_eq, mul_div_cancel₀ _ h1γc_ne]
      dsimp only [d]; ring
    have hnum_eq : (a : ℂ) - z / d = ((a : ℂ) * d - z) / d := sub_div' hd_ne
    have hden_eq : 1 - (a : ℂ) * (z / d) = ((1 + (γ : ℂ)) * (1 - (q : ℂ) * z)) / d := by
      rw [← mul_div_assoc, one_sub_div hd_ne, hdq]
    have hprod_ne : (1 + (γ : ℂ)) * (1 - (q : ℂ) * z) ≠ 0 := mul_ne_zero h1γc_ne h1qz_ne
    rw [show ((a : ℂ) - z / ((1 + (γ : ℂ)) - (γ : ℂ) * z)) /
        (1 - (a : ℂ) * (z / ((1 + (γ : ℂ)) - (γ : ℂ) * z))) =
        ((a : ℂ) - z / d) / (1 - (a : ℂ) * (z / d)) from rfl,
      hnum_eq, hden_eq, div_div_div_cancel_right₀ hd_ne, div_sub' hprod_ne,
      show ((a : ℂ) * d - z - ((1 + (γ : ℂ)) * (1 - (q : ℂ) * z)) * (a : ℂ)) =
        -((1 - (a : ℂ) ^ 2) * z) by rw [hdq]; ring,
      show (((1 - a ^ 2) / (1 + γ) : ℝ) : ℂ) = (1 - (a : ℂ) ^ 2) / (1 + (γ : ℂ)) by simp,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [hval]
  refine hgeom.congr_fun fun n ↦ ?_
  simp only [q]; push_cast; rw [mul_pow, pow_succ]; ring

/-- Universal concave quadratic majorant inequality: if $a \le 1$, $c_2 \ge 0$, and
$2 c_2 \le c_1$, then $c_1 a + c_2 (1 - a^2) \le c_1$. -/
theorem quadratic_majorant_le {a c₁ c₂ : ℝ} (ha : a ≤ 1) (hc₂ : 0 ≤ c₂) (hc : 2 * c₂ ≤ c₁) :
    c₁ * a + c₂ * (1 - a ^ 2) ≤ c₁ := by
  have hfac : 0 ≤ (1 - a) * (c₁ - c₂ * (1 + a)) := mul_nonneg (by linarith) (by nlinarith)
  nlinarith

/-- Logarithmic power series $\sum_{n=0}^\infty \rho^n / (n + 1) = -\log(1 - \rho) / \rho$ for
$\rho \in (0, 1)$. -/
theorem hasSum_pow_div_succ {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    HasSum (fun n : ℕ ↦ ρ ^ n / ((n : ℝ) + 1)) (-Real.log (1 - ρ) / ρ) := by
  have habs : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ₁⟩
  refine ((Real.hasSum_pow_div_log_of_abs_lt_one habs).div_const ρ).congr_fun fun n ↦ ?_
  rw [pow_succ]; field_simp [hρ₀.ne']

/-- Logarithmic power series in reciprocal-argument form
$\sum_{n=0}^\infty \rho^n / (n + 1) = \rho^{-1} \log(1 / (1 - \rho))$ for $\rho \in (0, 1)$. -/
theorem hasSum_pow_div_succ' {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    HasSum (fun n : ℕ ↦ ρ ^ n / ((n : ℝ) + 1)) ((1 / ρ) * Real.log (1 / (1 - ρ))) := by
  have h := hasSum_pow_div_succ hρ₀ hρ₁
  rwa [show -Real.log (1 - ρ) / ρ = (1 / ρ) * Real.log (1 / (1 - ρ)) by
    rw [one_div (1 - ρ), Real.log_inv]; ring] at h

/-- Cesàro tail power series $\sum_{n=0}^\infty \frac{n}{n + 1} \rho^n =
\frac{1}{1 - \rho} + \frac{\log(1 - \rho)}{\rho}$ for $\rho \in (0, 1)$. -/
theorem hasSum_nat_div_succ_mul_pow {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) * ρ ^ n)
      (1 / (1 - ρ) + Real.log (1 - ρ) / ρ) := by
  have hgeom : HasSum (fun n : ℕ ↦ ρ ^ n) (1 / (1 - ρ)) := by
    simpa [one_div] using hasSum_geometric_of_lt_one hρ₀.le hρ₁
  have hsub := hgeom.sub (hasSum_pow_div_succ hρ₀ hρ₁)
  rw [neg_div, sub_neg_eq_add] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]; ring

/-- Arithmetico-geometric power series $\sum_{n=0}^\infty n \rho^n = \rho / (1 - \rho)^2$ for
$\rho \in [0, 1)$. -/
theorem hasSum_nat_mul_pow {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ρ ^ n) (ρ / (1 - ρ) ^ 2) := by
  have hnorm : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ₀]
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm).mul_left ρ
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  rw [mul_one_div] at h
  refine h.congr_fun fun n ↦ ?_
  rw [Nat.choose_one_right, pow_succ]; push_cast; ring

end Papers.arxiv_2411_01674
