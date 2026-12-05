module

/- Source paper attribution (adapted work):
Title: Time-fractional Allen-Cahn equations versus powers of the mean curvature
Authors: Serena Dipierro, Matteo Novaga, Enrico Valdinoci
Source: arXiv:2402.05250v2 (2024-03-28), https://arxiv.org/abs/2402.05250
Copyright: Copyright (c) 2024 Serena Dipierro, Matteo Novaga, Enrico Valdinoci
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2402_05250.SphereEvolution

import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Time-Fractional Allen-Cahn Operator, Radial Ansatz, and Residual Identity

Formalization of the unnormalized Caputo time-fractional derivative $\partial_t^\alpha u(t)$,
the time-fractional Allen-Cahn residual operator
$\mathcal{E} = \varepsilon^\alpha \partial_t^\alpha u - \varepsilon \Delta u -
f(u)/\varepsilon$,
the radial standing-wave ansatz
$v_\varepsilon(x, t) = \gamma((\|x\| - \varphi_0(t)) / \varepsilon)$,
its time and radial derivatives, its Euclidean Laplacian away from the origin, and the exact
residual identities corresponding to the two standard expansions of $\mathcal{E}$.

## Main declarations

- `Papers.arxiv_2402_05250.timeFracDeriv`: unnormalized Caputo time-fractional derivative
  $\partial_t^\alpha u(t) = \int_0^t u'(\tau) (t - \tau)^{-\alpha}\,d\tau$, with
  `timeFracDeriv_def`, `timeFracDeriv_of_nonpos`, `timeFracDeriv_zero`,
  `timeFracDeriv_eq_intervalIntegral`, and `timeFracDeriv_eq_gamma_mul_caputoDeriv`.
- `Papers.arxiv_2402_05250.allenCahnResidual`: time-fractional Allen-Cahn PDE residual, with
  `allenCahnResidual_def`.
- `Papers.arxiv_2402_05250.radialLayer` and
  `Papers.arxiv_2402_05250.radialLayerAnsatz`: radial layer profile $v_\varepsilon(r, t)$ and
  Euclidean radial ansatz $x \mapsto v_\varepsilon(\|x\|, t)$, with `radialLayer_def` and
  `radialLayerAnsatz_def`.
- Time-derivative calculus: `Papers.arxiv_2402_05250.hasDerivAt_radialLayer_time`,
  `Papers.arxiv_2402_05250.deriv_radialLayer_time`,
  `Papers.arxiv_2402_05250.deriv_radialLayerAnsatz_time`,
  `Papers.arxiv_2402_05250.integrableOn_radialLayer_time_kernel`, and
  `Papers.arxiv_2402_05250.timeFracDeriv_radialLayerAnsatz`.
- Spatial radial calculus and Laplacian:
  `Papers.arxiv_2402_05250.iteratedDeriv_radialLayer_radius`,
  `Papers.arxiv_2402_05250.contDiffAt_radialLayer_radius`, and
  `Papers.arxiv_2402_05250.laplacian_radialLayerAnsatz`.
- Exact residual identities:
  `Papers.arxiv_2402_05250.allenCahnResidual_radialLayerAnsatz_eq_gium`,
  `Papers.arxiv_2402_05250.allenCahnResidual_radialLayerAnsatz_eq_del00a`, and
  `Papers.arxiv_2402_05250.allenCahnResidual_radialLayerAnsatz_at_zero`.

## Source correspondence

* `main.tex` (`arXiv:2402.05250v2`, 2024-03-28):
  - Caputo time-fractional derivative (lines 98-101): `timeFracDeriv`,
    `timeFracDeriv_eq_gamma_mul_caputoDeriv`.
  - Time-fractional Allen-Cahn equation Eq. (1.1) (lines 124-127) and residual
    (lines 188-191): `allenCahnResidual`.
  - Radial layer ansatz $v_\varepsilon$ (lines 158-161): `radialLayer`, `radialLayerAnsatz`.
  - Time derivative and fractional time derivative of $v_\varepsilon$ (lines 174-178):
    `hasDerivAt_radialLayer_time`, `deriv_radialLayer_time`, `deriv_radialLayerAnsatz_time`,
    `integrableOn_radialLayer_time_kernel`, `timeFracDeriv_radialLayerAnsatz`.
  - Radial derivatives and Laplacian of $v_\varepsilon$ (lines 180-185):
    `iteratedDeriv_radialLayer_radius`, `contDiffAt_radialLayer_radius`,
    `laplacian_radialLayerAnsatz`.
  - Residual expansions Eqs. (2.1)–(2.2) (lines 187-202):
    `allenCahnResidual_radialLayerAnsatz_eq_gium`,
    `allenCahnResidual_radialLayerAnsatz_eq_del00a`,
    `allenCahnResidual_radialLayerAnsatz_at_zero`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2402_05250

section TimeFractionalDerivative

/-- The unnormalized left-sided Caputo time-fractional derivative
$\partial_t^\alpha u(t) = \int_{(0, t)} \frac{u'(\tau)}{(t - \tau)^\alpha}\,d\tau$. -/
noncomputable def timeFracDeriv (α : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Set.Ioo 0 t, deriv u τ / (t - τ) ^ α

/-- Unfolding identity for `Papers.arxiv_2402_05250.timeFracDeriv`. -/
lemma timeFracDeriv_def (α : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    timeFracDeriv α u t = ∫ τ in Set.Ioo 0 t, deriv u τ / (t - τ) ^ α :=
  rfl

/-- For nonpositive time $t \le 0$, the domain $(0, t)$ is empty and `timeFracDeriv` vanishes. -/
@[grind =]
lemma timeFracDeriv_of_nonpos (α : ℝ) (u : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    timeFracDeriv α u t = 0 := by
  rw [timeFracDeriv_def, Set.Ioo_eq_empty_of_le ht, MeasureTheory.setIntegral_empty]

/-- At $t = 0$, the unnormalized time-fractional derivative vanishes:
$\partial_t^\alpha u(0) = 0$. -/
@[simp, grind =]
lemma timeFracDeriv_zero (α : ℝ) (u : ℝ → ℝ) : timeFracDeriv α u 0 = 0 :=
  timeFracDeriv_of_nonpos α u le_rfl

/-- Equivalence between `timeFracDeriv` and the interval integral on $0..t$ for $t \ge 0$. -/
lemma timeFracDeriv_eq_intervalIntegral (α : ℝ) (u : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    timeFracDeriv α u t = ∫ τ in (0 : ℝ)..t, deriv u τ / (t - τ) ^ α := by
  rw [timeFracDeriv_def, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht]

/-- Relation between the unnormalized time-fractional derivative and the normalized Caputo
fractional derivative: $\partial_t^\alpha u(t) = \Gamma(1 - \alpha) ({}^C D_{0^+}^\alpha u)(t)$
for $\alpha < 1$. -/
lemma timeFracDeriv_eq_gamma_mul_caputoDeriv {α : ℝ} (hα : α < 1) (u : ℝ → ℝ) (t : ℝ) :
    timeFracDeriv α u t = Real.Gamma (1 - α) * MeasureTheory.caputoDeriv α 0 u t := by
  rw [timeFracDeriv_def, MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def]
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα)).ne'
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  have htτ : 0 < t - τ := sub_pos.mpr hτ.2
  rw [smul_eq_mul, show (1 - α) - 1 = -α by ring, Real.rpow_neg htτ.le]
  field_simp [hG]

end TimeFractionalDerivative

section ResidualAndAnsatz

/-- The time-fractional Allen-Cahn PDE residual
$\mathcal{E}(u)(x, t) = \varepsilon^\alpha \partial_t^\alpha u(x, t) -
\varepsilon \Delta u(\cdot, t)(x) - f(u(x, t)) / \varepsilon$. -/
noncomputable def allenCahnResidual {n : ℕ} (α ε : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ε ^ α * timeFracDeriv α (u x) t -
    ε * Laplacian.laplacian (fun y ↦ u y t) x -
    allenCahnNonlin (u x t) / ε

/-- Unfolding identity for `Papers.arxiv_2402_05250.allenCahnResidual`. -/
lemma allenCahnResidual_def {n : ℕ} (α ε : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    allenCahnResidual α ε u x t =
      ε ^ α * timeFracDeriv α (u x) t -
        ε * Laplacian.laplacian (fun y ↦ u y t) x -
        allenCahnNonlin (u x t) / ε :=
  rfl

/-- The radial standing-wave layer profile
$v_\varepsilon(r, t) = \gamma((r - \varphi_0(t)) / \varepsilon)$. -/
noncomputable def radialLayer (n : ℕ) (α ε r t : ℝ) : ℝ :=
  standingWave ((r - sphereRadius n α t) / ε)

/-- Unfolding identity for `Papers.arxiv_2402_05250.radialLayer`. -/
lemma radialLayer_def (n : ℕ) (α ε r t : ℝ) :
    radialLayer n α ε r t = standingWave ((r - sphereRadius n α t) / ε) :=
  rfl

/-- The Euclidean radial standing-wave ansatz
$v_\varepsilon(\|x\|, t) = \gamma((\|x\| - \varphi_0(t)) / \varepsilon)$ on
$\mathbb{R}^n$. -/
noncomputable def radialLayerAnsatz {n : ℕ} (α ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  radialLayer n α ε ‖x‖ t

/-- Unfolding identity for `Papers.arxiv_2402_05250.radialLayerAnsatz`. -/
lemma radialLayerAnsatz_def {n : ℕ} (α ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    radialLayerAnsatz α ε x t = radialLayer n α ε ‖x‖ t :=
  rfl

end ResidualAndAnsatz

section TimeCalculus

/-- Time derivative of the radial layer profile prior to extinction:
$\partial_t v_\varepsilon(r, t) =
-\frac{\dot\varphi_0(t)}{\varepsilon} \gamma'((r - \varphi_0(t)) / \varepsilon)$
for $n \ge 2$, $\alpha \in (0, 1)$, and $t < T_*$. -/
lemma hasDerivAt_radialLayer_time {n : ℕ} (hn : 2 ≤ n) {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (r : ℝ) {t : ℝ} (ht : t < extinctionTime n α) :
    HasDerivAt (fun s ↦ radialLayer n α ε r s)
      (-(deriv (sphereRadius n α) t / ε) *
        deriv standingWave ((r - sphereRadius n α t) / ε)) t := by
  have hφ : HasDerivAt (sphereRadius n α) (deriv (sphereRadius n α) t) t :=
    (hasDerivAt_sphereRadius hn hα0 hα1 ht).differentiableAt.hasDerivAt
  have harg : HasDerivAt (fun s ↦ (r - sphereRadius n α s) / ε)
      (-(deriv (sphereRadius n α) t / ε)) t := by
    refine (((hasDerivAt_const t r).sub hφ).div_const ε).congr_deriv ?_
    ring
  have hsw : HasDerivAt standingWave
      (deriv standingWave ((r - sphereRadius n α t) / ε))
      ((r - sphereRadius n α t) / ε) :=
    (hasDerivAt_standingWave _).differentiableAt.hasDerivAt
  have hfun : (fun s ↦ radialLayer n α ε r s) =
      standingWave ∘ fun s ↦ (r - sphereRadius n α s) / ε :=
    funext fun s ↦ radialLayer_def n α ε r s
  rw [hfun]
  refine (hsw.comp t harg).congr_deriv ?_
  ring

/-- Explicit time derivative formula for `radialLayer` prior to extinction. -/
lemma deriv_radialLayer_time {n : ℕ} (hn : 2 ≤ n) {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (r : ℝ) {t : ℝ} (ht : t < extinctionTime n α) :
    deriv (fun s ↦ radialLayer n α ε r s) t =
      -(deriv (sphereRadius n α) t / ε) *
        deriv standingWave ((r - sphereRadius n α t) / ε) :=
  (hasDerivAt_radialLayer_time hn hα0 hα1 r ht).deriv

/-- Explicit time derivative formula for `radialLayerAnsatz` prior to extinction. -/
lemma deriv_radialLayerAnsatz_time {n : ℕ} (hn : 2 ≤ n) {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t < extinctionTime n α) :
    deriv (radialLayerAnsatz α ε x) t =
      -(deriv (sphereRadius n α) t / ε) *
        deriv standingWave ((‖x‖ - sphereRadius n α t) / ε) := by
  have hfun : radialLayerAnsatz α ε x = fun s ↦ radialLayer n α ε ‖x‖ s :=
    funext (radialLayerAnsatz_def α ε x)
  rw [hfun]
  exact deriv_radialLayer_time hn hα0 hα1 ‖x‖ ht

/-- Integrability on $(0, t)$ of the singular time-fractional kernel
$\tau \mapsto \frac{\dot\varphi_0(\tau)}{(t - \tau)^\alpha}
\gamma'((r - \varphi_0(\tau)) / \varepsilon)$ for $n \ge 2$, $\alpha \in (0, 1)$,
$0 \le t < T_*$, and $r \in \mathbb{R}$. -/
lemma integrableOn_radialLayer_time_kernel {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (ε r : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) :
    MeasureTheory.IntegrableOn
      (fun τ ↦ (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
        deriv standingWave ((r - sphereRadius n α τ) / ε))
      (Set.Ioo 0 t) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · let g : ℝ → ℝ := fun τ ↦
      (-structuralSpeedConstant n α / sphereRadius n α τ ^ (1 / α)) *
        deriv standingWave ((r - sphereRadius n α τ) / ε)
    have hrad_cont : ContinuousOn (sphereRadius n α) (Set.Icc 0 t) :=
      (continuousOn_sphereRadius hn hα0 hα1).mono
        (Set.Icc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr ht.le))
    have hpow_ne : ∀ τ ∈ Set.Icc 0 t, sphereRadius n α τ ^ (1 / α) ≠ 0 := fun τ hτ ↦
      (Real.rpow_pos_of_pos
        (sphereRadius_pos hn hα0 hα1 (hτ.2.trans_lt ht)) _).ne'
    have hderiv_cont : ContinuousOn
        (fun τ ↦ -structuralSpeedConstant n α / sphereRadius n α τ ^ (1 / α))
        (Set.Icc 0 t) := by
      refine continuousOn_const.div (hrad_cont.rpow_const fun τ hτ ↦ Or.inl ?_) hpow_ne
      exact (sphereRadius_pos hn hα0 hα1 (hτ.2.trans_lt ht)).ne'
    have hsw_cont : Continuous (deriv standingWave) :=
      (contDiff_standingWave (n := 1)).continuous_deriv le_rfl
    have harg_cont : ContinuousOn (fun τ ↦ (r - sphereRadius n α τ) / ε) (Set.Icc 0 t) :=
      (continuousOn_const.sub hrad_cont).div_const ε
    have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
      hderiv_cont.mul (hsw_cont.comp_continuousOn harg_cont)
    have hrl : MeasureTheory.IntegrableOn
        (fun τ ↦ ((t - τ) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • g τ) (Set.Ioo 0 t) :=
      MeasureTheory.riemannLiouvilleIntegrable_iff.mp
        (hg_cont.riemannLiouvilleIntegrable (sub_pos.mpr hα1))
    have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
    refine MeasureTheory.IntegrableOn.congr_fun
      (hrl.const_mul (Real.Gamma (1 - α))) (fun τ hτ ↦ ?_) measurableSet_Ioo
    have htτ : 0 < t - τ := sub_pos.mpr hτ.2
    have hτt : τ < extinctionTime n α := hτ.2.trans ht
    dsimp only [g]
    rw [smul_eq_mul, show (1 - α) - 1 = -α by ring, Real.rpow_neg htτ.le,
      ← deriv_sphereRadius_eq_ode hn hα0 hα1 hτt]
    have hpow_ne_τ : (t - τ) ^ α ≠ 0 := (Real.rpow_pos_of_pos htτ α).ne'
    field_simp [hG, hpow_ne_τ]

/-- Integrability on $(0, t)$ of the time-fractional integrand of `radialLayer` with the
$\varepsilon$ denominator:
$\tau \mapsto \frac{\dot\varphi_0(\tau)}{\varepsilon (t - \tau)^\alpha}
\gamma'((r - \varphi_0(\tau)) / \varepsilon)$. -/
lemma integrableOn_radialLayer_time_kernel_div_eps {n : ℕ} (hn : 2 ≤ n) {α ε : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hε : ε ≠ 0) (r : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) :
    MeasureTheory.IntegrableOn
      (fun τ ↦ (deriv (sphereRadius n α) τ / (ε * (t - τ) ^ α)) *
        deriv standingWave ((r - sphereRadius n α τ) / ε))
      (Set.Ioo 0 t) := by
  refine MeasureTheory.IntegrableOn.congr_fun
    ((integrableOn_radialLayer_time_kernel hn hα0 hα1 ε r ht0 ht).const_mul ε⁻¹)
    (fun τ _ ↦ ?_) measurableSet_Ioo
  field_simp [hε]

/-- Integrability on $(0, t)$ of the raw time-fractional integrand
$\tau \mapsto \partial_t v_\varepsilon(r, \tau) / (t - \tau)^\alpha$. -/
lemma integrableOn_radialLayer_timeDeriv_div {n : ℕ} (hn : 2 ≤ n) {α ε : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hε : ε ≠ 0) (r : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) :
    MeasureTheory.IntegrableOn
      (fun τ ↦ deriv (fun s ↦ radialLayer n α ε r s) τ / (t - τ) ^ α)
      (Set.Ioo 0 t) := by
  refine MeasureTheory.IntegrableOn.congr_fun
    (integrableOn_radialLayer_time_kernel_div_eps hn hα0 hα1 hε r ht0 ht).neg
    (fun τ hτ ↦ ?_) measurableSet_Ioo
  rw [Pi.neg_apply, deriv_radialLayer_time hn hα0 hα1 r (hτ.2.trans ht)]
  field_simp [hε]

/-- Unnormalized Caputo time-fractional derivative of the radial ansatz prior to extinction:
$\partial_t^\alpha v_\varepsilon(\|x\|, t) =
-\int_0^t \frac{\dot\varphi_0(\tau)}{\varepsilon (t - \tau)^\alpha}
\gamma'((\|x\| - \varphi_0(\tau)) / \varepsilon)\,d\tau$ for $0 \le t < T_*$. -/
lemma timeFracDeriv_radialLayerAnsatz {n : ℕ} (hn : 2 ≤ n) {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε : ε ≠ 0) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < extinctionTime n α) :
    timeFracDeriv α (radialLayerAnsatz α ε x) t =
      -∫ τ in Set.Ioo 0 t,
        (deriv (sphereRadius n α) τ / (ε * (t - τ) ^ α)) *
          deriv standingWave ((‖x‖ - sphereRadius n α τ) / ε) := by
  rw [timeFracDeriv_eq_intervalIntegral α (radialLayerAnsatz α ε x) ht0,
    intervalIntegral.integral_of_le ht0, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_neg]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  have hτt : τ < extinctionTime n α := hτ.2.trans ht
  rw [deriv_radialLayerAnsatz_time hn hα0 hα1 x hτt]
  have hpow_ne : (t - τ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) α).ne'
  field_simp [hε, hpow_ne]

end TimeCalculus

section SpatialCalculus

/-- Iterated radial derivative of the radial layer profile:
$\partial_r^k v_\varepsilon(r, t) =
\varepsilon^{-k} \gamma^{(k)}((r - \varphi_0(t)) / \varepsilon)$
for every $k \in \mathbb{N}$ and $\varepsilon \neq 0$. -/
lemma iteratedDeriv_radialLayer_radius (k n : ℕ) (α ε t : ℝ) (hε : ε ≠ 0) (r : ℝ) :
    iteratedDeriv k (fun s ↦ radialLayer n α ε s t) r =
      (ε ^ k)⁻¹ * iteratedDeriv k standingWave ((r - sphereRadius n α t) / ε) := by
  have hfun : (fun s ↦ radialLayer n α ε s t) =
      fun s ↦ (fun u ↦ standingWave (ε⁻¹ * u)) (s - sphereRadius n α t) := by
    ext s
    rw [radialLayer_def, div_eq_inv_mul]
  have hsub := congrFun
    (iteratedDeriv_comp_sub_const k (fun u ↦ standingWave (ε⁻¹ * u)) (sphereRadius n α t)) r
  have hmul := congrFun (iteratedDeriv_comp_const_mul (contDiff_standingWave (n := k)) ε⁻¹)
    (r - sphereRadius n α t)
  rw [hfun, hsub, hmul, inv_pow, ← div_eq_inv_mul]
  have hε_ne : ε ≠ 0 := hε
  field_simp [hε_ne]

/-- Smoothness of arbitrary order $m$ in the radial variable $r$ for `radialLayer`. -/
@[fun_prop]
lemma contDiffAt_radialLayer_radius {m : WithTop ℕ∞} (n : ℕ) (α ε t r : ℝ) :
    ContDiffAt ℝ m (fun s ↦ radialLayer n α ε s t) r := by
  have hfun : (fun s ↦ radialLayer n α ε s t) =
      fun s ↦ standingWave ((s - sphereRadius n α t) / ε) :=
    funext fun s ↦ radialLayer_def n α ε s t
  rw [hfun]
  exact (contDiff_standingWave.comp ((contDiff_id.sub contDiff_const).div_const ε)).contDiffAt

/-- Euclidean Laplacian of the radial standing-wave ansatz away from the origin:
$\Delta v_\varepsilon(\|x\|, t) =
\varepsilon^{-2} \gamma''((\|x\| - \varphi_0(t)) / \varepsilon) +
\frac{n - 1}{\varepsilon \|x\|} \gamma'((\|x\| - \varphi_0(t)) / \varepsilon)$
for $x \neq 0$ and $\varepsilon \neq 0$. -/
lemma laplacian_radialLayerAnsatz {n : ℕ} {α ε : ℝ} (hε : ε ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (t : ℝ) :
    Laplacian.laplacian (fun y ↦ radialLayerAnsatz α ε y t) x =
      (ε ^ 2)⁻¹ * deriv (deriv standingWave) ((‖x‖ - sphereRadius n α t) / ε) +
        ((n : ℝ) - 1) / (ε * ‖x‖) * deriv standingWave ((‖x‖ - sphereRadius n α t) / ε) := by
  let F : ℝ → ℝ := fun s ↦ radialLayer n α ε s t
  have hfun : (fun y ↦ radialLayerAnsatz α ε y t) = fun y ↦ F ‖y‖ :=
    funext fun y ↦ radialLayerAnsatz_def α ε y t
  have hF : ContDiffAt ℝ 2 F ‖x‖ := contDiffAt_radialLayer_radius n α ε t ‖x‖
  have hlap := hF.laplacian_comp_norm hx
  rw [hfun, hlap, finrank_euclideanSpace_fin]
  have hd1 : deriv F ‖x‖ =
      ε⁻¹ * deriv standingWave ((‖x‖ - sphereRadius n α t) / ε) := by
    simpa [iteratedDeriv_one, pow_one] using
      iteratedDeriv_radialLayer_radius 1 n α ε t hε ‖x‖
  have hd2 : deriv (deriv F) ‖x‖ =
      (ε ^ 2)⁻¹ * deriv (deriv standingWave) ((‖x‖ - sphereRadius n α t) / ε) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      iteratedDeriv_radialLayer_radius 2 n α ε t hε ‖x‖
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [hd1, hd2]
  field_simp [hε, hnorm]

end SpatialCalculus

section ResidualIdentities

/-- Exact residual expansion prior to using the standing-wave ODE:
for $n \ge 2$, $\alpha \in (0, 1)$, $\varepsilon > 0$, $x \neq 0$, and $0 \le t < T_*$,
$\mathcal{E}(v_\varepsilon)(x, t) =
-\varepsilon^{\alpha - 1} \int_0^t \frac{\dot\varphi_0(\tau)}{(t - \tau)^\alpha}
\gamma'((\|x\| - \varphi_0(\tau)) / \varepsilon)\,d\tau -
\varepsilon^{-1} \gamma''((\|x\| - \varphi_0(t)) / \varepsilon) -
\frac{n - 1}{\|x\|} \gamma'((\|x\| - \varphi_0(t)) / \varepsilon) -
\varepsilon^{-1} f(\gamma((\|x\| - \varphi_0(t)) / \varepsilon))$. -/
theorem allenCahnResidual_radialLayerAnsatz_eq_gium {n : ℕ} (hn : 2 ≤ n) {α ε t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) :
    allenCahnResidual α ε (radialLayerAnsatz α ε) x t =
      -(ε ^ (α - 1)) * (∫ τ in Set.Ioo 0 t,
        (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
          deriv standingWave ((‖x‖ - sphereRadius n α τ) / ε)) -
      ε⁻¹ * deriv (deriv standingWave) ((‖x‖ - sphereRadius n α t) / ε) -
      ((n : ℝ) - 1) / ‖x‖ * deriv standingWave ((‖x‖ - sphereRadius n α t) / ε) -
      ε⁻¹ * allenCahnNonlin (standingWave ((‖x‖ - sphereRadius n α t) / ε)) := by
  rw [allenCahnResidual_def,
    timeFracDeriv_radialLayerAnsatz hn hα0 hα1 hε.ne' x ht0 ht,
    laplacian_radialLayerAnsatz hε.ne' hx t,
    radialLayerAnsatz_def, radialLayer_def]
  have hint_pull :
      (∫ τ in Set.Ioo 0 t,
        (deriv (sphereRadius n α) τ / (ε * (t - τ) ^ α)) *
          deriv standingWave ((‖x‖ - sphereRadius n α τ) / ε)) =
        ε⁻¹ * ∫ τ in Set.Ioo 0 t,
          (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
            deriv standingWave ((‖x‖ - sphereRadius n α τ) / ε) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    field_simp [hε.ne']
  have hrpow : ε ^ α * ε⁻¹ = ε ^ (α - 1) := by
    rw [← Real.rpow_neg_one ε, ← Real.rpow_add hε, sub_eq_add_neg]
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hlap_mul :
      ε * ((ε ^ 2)⁻¹ * deriv (deriv standingWave) ((‖x‖ - sphereRadius n α t) / ε) +
        ((n : ℝ) - 1) / (ε * ‖x‖) *
          deriv standingWave ((‖x‖ - sphereRadius n α t) / ε)) =
      ε⁻¹ * deriv (deriv standingWave) ((‖x‖ - sphereRadius n α t) / ε) +
        ((n : ℝ) - 1) / ‖x‖ * deriv standingWave ((‖x‖ - sphereRadius n α t) / ε) := by
    field_simp [hε.ne', hnorm]
  rw [hint_pull, mul_neg, ← mul_assoc, hrpow, hlap_mul, div_eq_inv_mul]
  ring

/-- Simplified residual expansion after cancelling $\gamma'' + f(\gamma) = 0$:
for $n \ge 2$, $\alpha \in (0, 1)$, $\varepsilon > 0$, $x \neq 0$, and $0 \le t < T_*$,
$\mathcal{E}(v_\varepsilon)(x, t) =
-\varepsilon^{\alpha - 1} \int_0^t \frac{\dot\varphi_0(\tau)}{(t - \tau)^\alpha}
\gamma'((\|x\| - \varphi_0(\tau)) / \varepsilon)\,d\tau -
\frac{n - 1}{\|x\|} \gamma'((\|x\| - \varphi_0(t)) / \varepsilon)$. -/
theorem allenCahnResidual_radialLayerAnsatz_eq_del00a {n : ℕ} (hn : 2 ≤ n) {α ε t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) :
    allenCahnResidual α ε (radialLayerAnsatz α ε) x t =
      -(ε ^ (α - 1)) * (∫ τ in Set.Ioo 0 t,
        (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
          deriv standingWave ((‖x‖ - sphereRadius n α τ) / ε)) -
      ((n : ℝ) - 1) / ‖x‖ * deriv standingWave ((‖x‖ - sphereRadius n α t) / ε) := by
  rw [allenCahnResidual_radialLayerAnsatz_eq_gium hn hα0 hα1 hε hx ht0 ht]
  have hsub : deriv (deriv standingWave) ((‖x‖ - sphereRadius n α t) / ε) =
      -allenCahnNonlin (standingWave ((‖x‖ - sphereRadius n α t) / ε)) :=
    eq_neg_of_add_eq_zero_left (standingWave_ode _)
  rw [hsub]
  ring

/-- Initial-time residual at $t = 0$ for $x \neq 0$ and $\varepsilon > 0$:
$\mathcal{E}(v_\varepsilon)(x, 0) =
-\frac{n - 1}{\|x\|} \gamma'((\|x\| - 1) / \varepsilon)$. -/
theorem allenCahnResidual_radialLayerAnsatz_at_zero {n : ℕ} {α ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    allenCahnResidual α ε (radialLayerAnsatz α ε) x 0 =
      -((n : ℝ) - 1) / ‖x‖ * deriv standingWave ((‖x‖ - 1) / ε) := by
  rw [allenCahnResidual_def, timeFracDeriv_zero, mul_zero, zero_sub,
    laplacian_radialLayerAnsatz hε.ne' hx 0, radialLayerAnsatz_def, radialLayer_def,
    sphereRadius_zero]
  have hode := standingWave_ode ((‖x‖ - 1) / ε)
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  calc -(ε * ((ε ^ 2)⁻¹ * deriv (deriv standingWave) ((‖x‖ - 1) / ε) +
        ((n : ℝ) - 1) / (ε * ‖x‖) * deriv standingWave ((‖x‖ - 1) / ε))) -
        allenCahnNonlin (standingWave ((‖x‖ - 1) / ε)) / ε
      = -(ε⁻¹ * (deriv (deriv standingWave) ((‖x‖ - 1) / ε) +
          allenCahnNonlin (standingWave ((‖x‖ - 1) / ε)))) -
        ((n : ℝ) - 1) / ‖x‖ * deriv standingWave ((‖x‖ - 1) / ε) := by
        field_simp [hε.ne', hnorm]
        ring
    _ = -((n : ℝ) - 1) / ‖x‖ * deriv standingWave ((‖x‖ - 1) / ε) := by
        rw [hode, mul_zero, neg_zero, zero_sub]
        ring

end ResidualIdentities

end Papers.arxiv_2402_05250
