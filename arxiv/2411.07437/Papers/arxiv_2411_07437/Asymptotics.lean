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

public import Papers.arxiv_2411_07437.Comparison
public import Papers.arxiv_2411_07437.ExcessProfile
public import Papers.arxiv_2411_07437.Existence

import Papers.arxiv_2411_07437.Barriers

/-!
# Sharp Time-Asymptotic Bounds and Transitional Stability Exponent for $[F(p)]$

This module formalizes Section 1 (`Introduction`) of Needham and Meyer (`arXiv:2411.07437v1`) for
the one-dimensional sublinear Fujita problem $[F(p)]$ ($0 < p < 1$, $u_0 \in K^+(\mathbb{R})$)
under standard Lean axioms:

1. `Papers.«arxiv-2411.07437».sublinearFujita_wellPosedness_and_properties`: global classical
   well-posedness on $\overline{D}_\infty$, strict ODE sandwich on $D_\infty$, uniform convergence
   $u(x, t) \to u_h(t)$ as $|x| \to \infty$ on $[0, T]$, and weak/strong parabolic comparison.
2. `Papers.«arxiv-2411.07437».lowerAsymptoticCoeff` ($c_-$) and
   `Papers.«arxiv-2411.07437».upperAsymptoticCoeff` ($c_+$): sharp two-sided Gaussian convolution
   bounds on $u(x, t) - ((1 - p)t)^{1 / (1 - p)}$ at rate $((1 - p)t)^{(3p - 1) / (2(1 - p))}$
   uniformly in $x \in \mathbb{R}$, proved for all $t > 0$ from below and all $t \ge 2$ from above.
3. Coarse uniform asymptotics $u(x, t) / u_h(t) \to 1$ as $t \to \infty$ and the uniform
   $o(t^{p / (1 - p)})$ sandwich.
4. Transitional exponent $p = 1/3$ trichotomy for `Papers.«arxiv-2411.07437».spatialSupExcess`,
   higher-dimensional rate exponent `Papers.«arxiv-2411.07437».higherDimRateExponent`, and
   intended-domain witnesses for `tentInitialData`.

## Main declarations

* `Papers.«arxiv-2411.07437».sublinearFujita_wellPosedness_and_properties`: bundled four-part
  summary theorem for $[F(p)]$.
* `Papers.«arxiv-2411.07437».lowerAsymptoticCoeff`,
  `Papers.«arxiv-2411.07437».upperAsymptoticCoeff`,
  `Papers.«arxiv-2411.07437».lowerAsymptoticCoeff_pos`,
  `Papers.«arxiv-2411.07437».lowerAsymptoticCoeff_le`,
  `Papers.«arxiv-2411.07437».upperAsymptoticCoeff_pos`,
  `Papers.«arxiv-2411.07437».upperAsymptoticCoeff_le`,
  `Papers.«arxiv-2411.07437».lowerAsymptoticCoeff_mul_le_sub_of_isSublinearFujitaGlobalSol`,
  `Papers.«arxiv-2411.07437».sub_le_upperAsymptoticCoeff_mul_of_isSublinearFujitaGlobalSol`,
  `Papers.«arxiv-2411.07437».sublinearFujita_sharp_asymptotic_bounds`,
  `Papers.«arxiv-2411.07437».sublinearFujitaSol_sharp_asymptotic_bounds`.
* `Papers.«arxiv-2411.07437».tendsto_div_homogeneousSublinearState_uniform`,
  `Papers.«arxiv-2411.07437».tendstoUniformly_div_homogeneousSublinearState`,
  `Papers.«arxiv-2411.07437».exists_sub_homogeneousSublinearState_sandwich`,
  `Papers.«arxiv-2411.07437».eventually_sub_homogeneousSublinearState_sandwich`.
* `Papers.«arxiv-2411.07437».spatialSupExcess`,
  `Papers.«arxiv-2411.07437».bddAbove_range_sub_homogeneousSublinearState`,
  `Papers.«arxiv-2411.07437».spatialSupExcess_pos`,
  `Papers.«arxiv-2411.07437».criticalLowerConst`, `Papers.«arxiv-2411.07437».criticalUpperConst`,
  `Papers.«arxiv-2411.07437».criticalLowerConst_pos`,
  `Papers.«arxiv-2411.07437».criticalUpperConst_pos`,
  `Papers.«arxiv-2411.07437».exists_pos_mul_rpow_le_spatialSupExcess_and_le`,
  `Papers.«arxiv-2411.07437».isTheta_spatialSupExcess`,
  `Papers.«arxiv-2411.07437».tendsto_spatialSupExcess_nhdsWithin_zero_and_isTheta`,
  `Papers.«arxiv-2411.07437».tendsto_spatialSupExcess_atTop_and_isTheta`,
  `Papers.«arxiv-2411.07437».eventually_criticalLowerConst_le_spatialSupExcess_and_le`,
  `Papers.«arxiv-2411.07437».criticalLowerConst_le_criticalUpperConst`,
  `Papers.«arxiv-2411.07437».sublinearFujita_transitional_trichotomy`,
  `Papers.«arxiv-2411.07437».sublinearFujitaSol_transitional_trichotomy`.
* `Papers.«arxiv-2411.07437».higherDimRateExponent`,
  `Papers.«arxiv-2411.07437».higherDimRateExponent_one`,
  `Papers.«arxiv-2411.07437».higherDimRateExponent_neg_iff`,
  `Papers.«arxiv-2411.07437».higherDimRateExponent_eq_zero_iff`,
  `Papers.«arxiv-2411.07437».higherDimRateExponent_pos_iff`.
* `Papers.«arxiv-2411.07437».tentInitialData_sharp_asymptotic_bounds`,
  `Papers.«arxiv-2411.07437».tentInitialData_subcritical_asymptotics`,
  `Papers.«arxiv-2411.07437».tentInitialData_critical_asymptotics`,
  `Papers.«arxiv-2411.07437».tentInitialData_supercritical_asymptotics`.

## Source correspondence

* `\label{thm1.1}`: `sublinearFujita_wellPosedness_and_properties`.
* `\label{eqn1.3}`: `tendsto_div_homogeneousSublinearState_uniform`,
  `tendstoUniformly_div_homogeneousSublinearState`.
* `\label{eqn1.5}`: `exists_sub_homogeneousSublinearState_sandwich`,
  `eventually_sub_homogeneousSublinearState_sandwich`.
* `\label{thm1.2}`, `\label{eqn1.6}`, `\label{eqn1.7}`: `lowerAsymptoticCoeff`,
  `upperAsymptoticCoeff`, `lowerAsymptoticCoeff_pos`, `lowerAsymptoticCoeff_le`,
  `upperAsymptoticCoeff_pos`, `upperAsymptoticCoeff_le`,
  `lowerAsymptoticCoeff_mul_le_sub_of_isSublinearFujitaGlobalSol`,
  `sub_le_upperAsymptoticCoeff_mul_of_isSublinearFujitaGlobalSol`,
  `sublinearFujita_sharp_asymptotic_bounds`, `sublinearFujitaSol_sharp_asymptotic_bounds`.
* `\label{cor1.1}`: `spatialSupExcess`, `criticalLowerConst`, `criticalUpperConst`,
  `exists_pos_mul_rpow_le_spatialSupExcess_and_le`, `isTheta_spatialSupExcess`,
  `tendsto_spatialSupExcess_nhdsWithin_zero_and_isTheta`,
  `tendsto_spatialSupExcess_atTop_and_isTheta`,
  `eventually_criticalLowerConst_le_spatialSupExcess_and_le`,
  `criticalLowerConst_le_criticalUpperConst`, `sublinearFujita_transitional_trichotomy`,
  `sublinearFujitaSol_transitional_trichotomy`.
* `\label{4}`: `higherDimRateExponent`, `higherDimRateExponent_one`,
  `higherDimRateExponent_neg_iff`, `higherDimRateExponent_eq_zero_iff`,
  `higherDimRateExponent_pos_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07437

open Filter MeasureTheory Set TauCeti.PDE
open scoped Topology

/-! ### Algebraic and Gaussian Integral Helpers -/

section Helpers

private lemma rpow_p_div_eq_sqrt_mul_rate {p t : ℝ} (hp₁ : p < 1) (ht : 0 < t) :
    ((1 - p) * t) ^ (p / (1 - p)) =
      √((1 - p) * t) * ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (mul_pos h1p ht)]
  congr 1; field_simp [h1p.ne']; ring

private lemma integrable_excessInitialProfile_mul_exp {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun s : ℝ ↦ excessInitialProfile p u₀ s * Real.exp (-(s - x) ^ 2 / (4 * τ)))
      volume := by
  refine (integrable_excessInitialProfile hp₀ hp₁ hu₀).mono'
    (((contDiff_excessInitialProfile hp₁ hu₀).continuous.mul (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun s ↦ ?_)
  have hE : 0 < excessInitialProfile p u₀ s := excessInitialProfile_pos hp₁ hu₀ s
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos hE (Real.exp_pos _))]
  exact mul_le_of_le_one_right hE.le (Real.exp_le_one_iff.mpr <|
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

private lemma intervalIntegral_exp_ge_at_zero {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {t : ℝ} (ht : 0 < t) :
    Real.exp (-1 / (4 * t)) * (∫ s in (-1 : ℝ)..1, u₀ s) ≤
      ∫ s in (-1 : ℝ)..1, u₀ s * Real.exp (-(s - 0) ^ 2 / (4 * t)) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    ((hu₀.intervalIntegrable (-1) 1).const_mul _)
    ((hu₀.continuous.mul (by fun_prop)).intervalIntegrable (-1) 1) fun s hs ↦ ?_
  rw [mul_comm, sub_zero]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    (hu₀.nonneg s)

private lemma scaledHeatSubsolution_sub_ge {p lam : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hlam : 0 < lam) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ((lam / (2 * √(Real.pi * (1 - p)))) *
        ∫ s in (-1 : ℝ)..1, u₀ s * Real.exp (-(s - x) ^ 2 / (4 * t))) *
      ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))) ≤
      scaledHeatSubsolution p lam u₀ x t - homogeneousSublinearState p t := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hq : 0 < 1 / (1 - p) := one_div_pos.mpr h1p
  set A : ℝ := (1 - p) * t
  set B : ℝ := lam * heatDiffusionSol u₀ x t
  have hA : 0 < A := mul_pos h1p ht
  have hB : 0 < B := mul_pos hlam (heatDiffusionSol_pos hu₀ x ht)
  have hcont : ContinuousOn (fun w : ℝ ↦ w ^ (1 / (1 - p))) (Icc A (A + B)) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le
  have hderiv : ∀ z ∈ Ioo A (A + B),
      HasDerivAt (fun w : ℝ ↦ w ^ (1 / (1 - p))) ((1 / (1 - p)) * z ^ (p / (1 - p))) z :=
    fun z hz ↦ by
      refine ((hasDerivAt_id z).rpow_const (Or.inl (hA.trans hz.1).ne')).congr_deriv ?_
      rw [id_eq, one_mul, show 1 / (1 - p) - 1 = p / (1 - p) by field_simp [h1p.ne']; ring]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ ↦ w ^ (1 / (1 - p)))
    (fun z ↦ (1 / (1 - p)) * z ^ (p / (1 - p))) (lt_add_of_pos_right A hB) hcont hderiv
  rw [add_sub_cancel_left, eq_div_iff hB.ne'] at hslope
  have hc_ge : (1 / (1 - p)) * A ^ (p / (1 - p)) ≤ (1 / (1 - p)) * c ^ (p / (1 - p)) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hA.le hc.1.le (div_nonneg hp₀.le h1p.le)) hq.le
  have hmvt : (1 / (1 - p)) * A ^ (p / (1 - p)) * B ≤
      scaledHeatSubsolution p lam u₀ x t - homogeneousSublinearState p t := by
    rw [scaledHeatSubsolution_def, homogeneousSublinearState_def]
    change (1 / (1 - p)) * A ^ (p / (1 - p)) * B ≤ (A + B) ^ (1 / (1 - p)) - A ^ (1 / (1 - p))
    nlinarith
  refine le_trans ?_ hmvt
  dsimp only [A, B]
  rw [heatDiffusionSol_of_pos ht, rpow_p_div_eq_sqrt_mul_rate hp₁ ht,
    Real.sqrt_mul h1p.le, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
  have hs1p : 0 < √(1 - p) := Real.sqrt_pos.mpr h1p
  have hst : 0 < √t := Real.sqrt_pos.mpr ht
  have hsπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq1p : 1 - p = √(1 - p) * √(1 - p) := (Real.mul_self_sqrt h1p.le).symm
  refine le_of_eq ?_
  conv_rhs => rw [show 1 / (1 - p) = 1 / (√(1 - p) * √(1 - p)) by rw [← hsq1p]]
  field_simp [hs1p.ne', hst.ne', hsπ.ne']

end Helpers

/-! ### 1. Summary Well-Posedness, Sandwich, Spatial Limit, and Comparison -/

section WellPosednessSummary

/-- Bundled summary of global well-posedness and qualitative properties for the one-dimensional
sublinear Fujita problem $[F(p)]$ ($0 < p < 1$, $u_0 \in K^+(\mathbb{R})$):
1. Global classical existence and uniqueness on $\overline{D}_\infty$;
2. Strict spatially homogeneous lower and ODE upper bounds throughout $D_\infty$;
3. Uniform convergence $u(x, t) \to ((1 - p)t)^{1 / (1 - p)}$ as $|x| \to \infty$ on $[0, T]$ for
   every $T > 0$;
4. Weak and strong parabolic comparison principles on $\overline{D}_T$. -/
theorem sublinearFujita_wellPosedness_and_properties {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    (∃ u : ℝ → ℝ → ℝ, IsSublinearFujitaGlobalSol p u₀ u ∧
      ∀ v, IsSublinearFujitaGlobalSol p u₀ v → ∀ x, ∀ t ≥ 0, v x t = u x t) ∧
    (∀ u, IsSublinearFujitaGlobalSol p u₀ u → ∀ x, ∀ t > 0,
      homogeneousSublinearState p t < u x t ∧ u x t < upperODEBarrier p u₀ t) ∧
    (∀ u, IsSublinearFujitaGlobalSol p u₀ u → ∀ T > 0,
      TendstoUniformlyOn (fun x t ↦ u x t) (homogeneousSublinearState p)
        (Filter.cocompact ℝ) (Set.Icc 0 T)) ∧
    ((∀ (T : ℝ) (u_sub u_sup : ℝ → ℝ → ℝ),
        IsSublinearFujitaSubsol p T u₀ u_sub → IsSublinearFujitaSupersol p T u₀ u_sup →
          ∀ x, ∀ t ∈ Set.Icc 0 T, u_sub x t ≤ u_sup x t) ∧
      (∀ (T : ℝ) (u_sub u_sup : ℝ → ℝ → ℝ),
        IsSublinearFujitaSubsol p T u₀ u_sub → IsSublinearFujitaSupersol p T u₀ u_sup →
          (∃ x₁, u_sub x₁ 0 ≠ u_sup x₁ 0) →
          ∀ x, ∀ t ∈ Set.Ioc 0 T, u_sub x t < u_sup x t)) :=
  ⟨existsUnique_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀,
    fun _ hu x t ht ↦
      ⟨homogeneousSublinearState_lt_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x t ht,
        lt_upperODEBarrier_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x t ht⟩,
    fun _ hu _ hT ↦ tendstoUniformlyOn_sublinearFujitaGlobalSol_cocompact hp₀ hp₁ hT hu₀ hu,
    ⟨fun _ _ _ hsub hsup ↦ weak_comparison_sublinearFujita hp₀ hp₁ hu₀ hsub hsup,
      fun _ _ _ hsub hsup hne ↦
        strong_comparison_sublinearFujita_of_ne_initial hp₀ hp₁ hu₀ hsub hsup hne⟩⟩

end WellPosednessSummary

/-! ### 2. Sharp Gaussian Convolution Coefficients and Principal Asymptotic Bounds -/

section SharpAsymptoticBounds

/-- Explicit Gaussian convolution lower asymptotic coefficient
$$c_-(x, t, p, u_0) = \frac{(1 + \|u_0\|_\infty)^{-1}}{2\sqrt{\pi(1 - p)}}
  \int_{-1}^1 u_0(s) \exp\left(-\frac{(s - x)^2}{4t}\right)\,ds.$$ -/
def lowerAsymptoticCoeff (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ((1 + supNorm u₀)⁻¹ / (2 * √(Real.pi * (1 - p)))) *
    ∫ s in (-1 : ℝ)..1, u₀ s * Real.exp (-(s - x) ^ 2 / (4 * t))

theorem lowerAsymptoticCoeff_def (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    lowerAsymptoticCoeff p u₀ x t =
      ((1 + supNorm u₀)⁻¹ / (2 * √(Real.pi * (1 - p)))) *
        ∫ s in (-1 : ℝ)..1, u₀ s * Real.exp (-(s - x) ^ 2 / (4 * t)) := by rfl

/-- Explicit Gaussian convolution upper asymptotic coefficient
$$c_+(x, t, p, u_0) = \frac{(1 - p)^{\frac{1 - 2p}{1 - p}}}{\sqrt{2\pi(1 - p)}}
  \int_{-\infty}^\infty \mathcal{E}(s; p, u_0)
  \exp\left(-\frac{(s - x)^2}{4(t - 1)}\right)\,ds.$$ -/
def upperAsymptoticCoeff (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ((1 - p) ^ ((1 - 2 * p) / (1 - p)) / √(2 * Real.pi * (1 - p))) *
    ∫ s : ℝ, excessInitialProfile p u₀ s * Real.exp (-(s - x) ^ 2 / (4 * (t - 1)))

theorem upperAsymptoticCoeff_def (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    upperAsymptoticCoeff p u₀ x t =
      ((1 - p) ^ ((1 - 2 * p) / (1 - p)) / √(2 * Real.pi * (1 - p))) *
        ∫ s : ℝ, excessInitialProfile p u₀ s * Real.exp (-(s - x) ^ 2 / (4 * (t - 1))) := by rfl

/-- Strict positivity $c_-(x, t, p, u_0) > 0$ for $0 < p < 1$, $u_0 \in K^+(\mathbb{R})$,
$x \in \mathbb{R}$, and $t > 0$. -/
theorem lowerAsymptoticCoeff_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < lowerAsymptoticCoeff p u₀ x t := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hinv_s1p : 0 < (√(1 - p))⁻¹ :=
    zero_lt_one.trans (one_lt_inv_iff₀.mpr ⟨Real.sqrt_pos.mpr h1p,
      (Real.sqrt_lt_sqrt h1p.le (sub_lt_self 1 hp₀)).trans_eq Real.sqrt_one⟩)
  have hD : 0 < heatDiffusionSol u₀ x t := heatDiffusionSol_pos hu₀ x ht
  rw [heatDiffusionSol_of_pos ht] at hD
  have hint_pos : 0 < ∫ s in (-1 : ℝ)..1, u₀ s * Real.exp (-(s - x) ^ 2 / (4 * t)) :=
    pos_of_mul_pos_right hD (by positivity)
  rw [lowerAsymptoticCoeff_def, Real.sqrt_mul Real.pi_pos.le,
    show ((1 + supNorm u₀)⁻¹ / (2 * (√Real.pi * √(1 - p)))) =
      (1 + supNorm u₀)⁻¹ * (2 * √Real.pi)⁻¹ * (√(1 - p))⁻¹ by ring]
  have hbase : 0 < 1 + supNorm u₀ := by linarith [supNorm_nonneg u₀]
  exact mul_pos (mul_pos (mul_pos (inv_pos.mpr hbase)
    (inv_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr Real.pi_pos)))) hinv_s1p) hint_pos

/-- Uniform upper bound on $c_-(x, t, p, u_0)$ for $p < 1$, $u_0 \in K^+(\mathbb{R})$,
$x \in \mathbb{R}$, and $t > 0$:
$$c_-(x, t, p, u_0) \le \frac{(1 + \|u_0\|_\infty)^{-1}}{2\sqrt{\pi(1 - p)}}
  \int_{-1}^1 u_0(s)\,ds.$$ -/
theorem lowerAsymptoticCoeff_le {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    lowerAsymptoticCoeff p u₀ x t ≤
      ((1 + supNorm u₀)⁻¹ / (2 * √(Real.pi * (1 - p)))) * ∫ s in (-1 : ℝ)..1, u₀ s := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hbase : 0 < 1 + supNorm u₀ := by linarith [supNorm_nonneg u₀]
  rw [lowerAsymptoticCoeff_def]
  refine mul_le_mul_of_nonneg_left ?_
    (div_pos (inv_pos.mpr hbase)
      (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos Real.pi_pos h1p)))).le
  refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    ((hu₀.continuous.mul (by fun_prop)).intervalIntegrable (-1) 1)
    (hu₀.intervalIntegrable (-1) 1) fun s _ ↦
    mul_le_of_le_one_right (hu₀.nonneg s) (Real.exp_le_one_iff.mpr <|
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (mul_pos (by norm_num) ht).le)

/-- Strict positivity $c_+(x, t, p, u_0) > 0$ for $0 < p < 1$, $u_0 \in K^+(\mathbb{R})$,
$x \in \mathbb{R}$, and $t > 1$. -/
theorem upperAsymptoticCoeff_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 1 < t) :
    0 < upperAsymptoticCoeff p u₀ x t := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hτ : 0 < t - 1 := sub_pos.mpr ht
  have hint_pos : 0 < ∫ s : ℝ,
      excessInitialProfile p u₀ s * Real.exp (-(s - x) ^ 2 / (4 * (t - 1))) := by
    rw [integral_pos_iff_support_of_nonneg
      (fun s ↦ mul_nonneg (excessInitialProfile_pos hp₁ hu₀ s).le (Real.exp_pos _).le)
      (integrable_excessInitialProfile_mul_exp hp₀ hp₁ hu₀ x hτ)]
    exact (((contDiff_excessInitialProfile hp₁ hu₀).continuous.mul
      (by fun_prop)).isOpen_support).measure_pos volume
      ⟨0, mul_ne_zero (excessInitialProfile_pos hp₁ hu₀ 0).ne' (Real.exp_pos _).ne'⟩
  rw [upperAsymptoticCoeff_def]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos h1p _) (Real.sqrt_pos.mpr (by positivity))) hint_pos

/-- Uniform upper bound on $c_+(x, t, p, u_0)$ for $0 < p < 1$, $u_0 \in K^+(\mathbb{R})$,
$x \in \mathbb{R}$, and $t > 1$:
$$c_+(x, t, p, u_0) \le \frac{(1 - p)^{\frac{1 - 2p}{1 - p}}}{\sqrt{2\pi(1 - p)}}
  \int_{-\infty}^\infty \mathcal{E}(s; p, u_0)\,ds.$$ -/
theorem upperAsymptoticCoeff_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 1 < t) :
    upperAsymptoticCoeff p u₀ x t ≤
      ((1 - p) ^ ((1 - 2 * p) / (1 - p)) / √(2 * Real.pi * (1 - p))) * excessIntegral p u₀ := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hτ : 0 < t - 1 := sub_pos.mpr ht
  rw [upperAsymptoticCoeff_def, excessIntegral_def]
  refine mul_le_mul_of_nonneg_left
    (integral_mono (integrable_excessInitialProfile_mul_exp hp₀ hp₁ hu₀ x hτ)
      (integrable_excessInitialProfile hp₀ hp₁ hu₀) fun s ↦
      mul_le_of_le_one_right (excessInitialProfile_pos hp₁ hu₀ s).le (Real.exp_le_one_iff.mpr <|
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    (div_nonneg (Real.rpow_pos_of_pos h1p _).le (Real.sqrt_nonneg _))

/-- Sharp global lower time-asymptotic bound on $D_\infty$: for $0 < p < 1$,
$u_0 \in K^+(\mathbb{R})$, any global classical solution $u$ of $[F(p)]$, $x \in \mathbb{R}$, and
$t > 0$,
$$c_-(x, t, p, u_0) \, ((1 - p)t)^{\frac{3p - 1}{2(1 - p)}} \le
  u(x, t) - ((1 - p)t)^{\frac{1}{1 - p}}.$$ -/
theorem lowerAsymptoticCoeff_mul_le_sub_of_isSublinearFujitaGlobalSol {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    lowerAsymptoticCoeff p u₀ x t * ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))) ≤
      u x t - homogeneousSublinearState p t := by
  have hlam : 0 < (1 + supNorm u₀)⁻¹ := inv_pos.mpr (by linarith [supNorm_nonneg u₀])
  have hlow := scaledHeatSubsolution_sub_ge hp₀ hp₁ hlam hu₀ x ht
  rw [← lowerAsymptoticCoeff_def, ← keySubsolution_eq_scaledHeatSubsolution] at hlow
  exact hlow.trans (sub_le_sub_right
    (keySubsolution_le_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x ht.le) _)

/-- Sharp upper time-asymptotic bound for $t \ge 2$: for $0 < p < 1$, $u_0 \in K^+(\mathbb{R})$,
any global classical solution $u$ of $[F(p)]$, $x \in \mathbb{R}$, and $t \ge 2$,
$$u(x, t) - ((1 - p)t)^{\frac{1}{1 - p}} \le
  c_+(x, t, p, u_0) \, ((1 - p)t)^{\frac{3p - 1}{2(1 - p)}}.$$ -/
theorem sub_le_upperAsymptoticCoeff_mul_of_isSublinearFujitaGlobalSol {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) (x : ℝ) {t : ℝ} (ht : 2 ≤ t) :
    u x t - homogeneousSublinearState p t ≤
      upperAsymptoticCoeff p u₀ x t * ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := zero_lt_one.trans ht1
  refine (show u x t - homogeneousSublinearState p t ≤ linearizedSublinearSol p u₀ x t by
    have h := (keySubsolution_le_and_le_keySupersolution hp₀ hp₁ hu₀ hu x ht1.le).2
    rw [keySupersolution_def] at h; linarith).trans ?_
  rw [linearizedSublinearSol_of_gt_one ht1, upperAsymptoticCoeff_def, mul_right_comm]
  set J : ℝ := ∫ s : ℝ, excessInitialProfile p u₀ s * Real.exp (-(s - x) ^ 2 / (4 * (t - 1)))
  have hJ_nn : 0 ≤ J := integral_nonneg fun s ↦
    mul_nonneg (excessInitialProfile_pos hp₁ hu₀ s).le (Real.exp_pos _).le
  refine mul_le_mul_of_nonneg_right ?_ hJ_nn
  have h1p_cancel : (1 - p) ^ ((1 - 2 * p) / (1 - p)) * (1 - p) ^ ((3 * p - 1) / (2 * (1 - p))) =
      √(1 - p) := by
    rw [← Real.rpow_add h1p, Real.sqrt_eq_rpow]
    congr 1; field_simp [h1p.ne']; ring
  have ht_pow : t ^ (p / (1 - p)) = √t * t ^ ((3 * p - 1) / (2 * (1 - p))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]
    congr 1; field_simp [h1p.ne']; ring
  have hrhs_eq : ((1 - p) ^ ((1 - 2 * p) / (1 - p)) / √(2 * Real.pi * (1 - p))) *
      ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))) =
      t ^ (p / (1 - p)) / √(2 * Real.pi * t) := by
    rw [Real.mul_rpow h1p.le ht0.le, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ht_pow, ← mul_assoc,
      div_mul_eq_mul_div, h1p_cancel]
    have hs1p : √(1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
    have hst : √t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    have hs2π : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hs1p, hst, hs2π]
  rw [hrhs_eq]
  have h2_sqrt : 2 * √(Real.pi * (t - 1)) = √(4 * Real.pi * (t - 1)) := by
    rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (sq_nonneg 2)]; congr 1; ring
  rw [h2_sqrt]
  exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos ht0 _).le
    (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))

/-- Principal sharp time-asymptotic theorem for any global classical solution $u$ of $[F(p)]$: for
$0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$, $u(x, t) - ((1 - p)t)^{1 / (1 - p)}$ is eventually
sandwiched uniformly in $x \in \mathbb{R}$ between
$c_\pm(x, t, p, u_0) ((1 - p)t)^{(3p - 1) / (2(1 - p))}$, where $c_\pm$ are strictly positive and
uniformly bounded on $\mathbb{R} \times (1, \infty)$. -/
theorem sublinearFujita_sharp_asymptotic_bounds {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    (∀ᶠ t in atTop, ∀ x : ℝ,
      lowerAsymptoticCoeff p u₀ x t * ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))) ≤
        u x t - homogeneousSublinearState p t ∧
      u x t - homogeneousSublinearState p t ≤
        upperAsymptoticCoeff p u₀ x t * ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p)))) ∧
    (∃ M > 0, ∀ t > 1, ∀ x : ℝ,
      0 < lowerAsymptoticCoeff p u₀ x t ∧ lowerAsymptoticCoeff p u₀ x t ≤ M ∧
      0 < upperAsymptoticCoeff p u₀ x t ∧ upperAsymptoticCoeff p u₀ x t ≤ M) := by
  refine ⟨eventually_atTop.mpr ⟨2, fun t ht x ↦
    ⟨lowerAsymptoticCoeff_mul_le_sub_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x (by linarith),
      sub_le_upperAsymptoticCoeff_mul_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x ht⟩⟩, ?_⟩
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hbase : 0 < 1 + supNorm u₀ := by linarith [supNorm_nonneg u₀]
  set M₁ : ℝ := ((1 + supNorm u₀)⁻¹ / (2 * √(Real.pi * (1 - p)))) * ∫ s in (-1 : ℝ)..1, u₀ s
  set M₂ : ℝ := ((1 - p) ^ ((1 - 2 * p) / (1 - p)) / √(2 * Real.pi * (1 - p))) *
    excessIntegral p u₀
  have hM₁_pos : 0 < M₁ := mul_pos (by positivity) hu₀.intervalIntegral_pos
  refine ⟨max M₁ M₂, hM₁_pos.trans_le (le_max_left _ _), fun t ht x ↦
    ⟨lowerAsymptoticCoeff_pos hp₀ hp₁ hu₀ x (zero_lt_one.trans ht),
      (lowerAsymptoticCoeff_le hp₁ hu₀ x (zero_lt_one.trans ht)).trans (le_max_left _ _),
      upperAsymptoticCoeff_pos hp₀ hp₁ hu₀ x ht,
      (upperAsymptoticCoeff_le hp₀ hp₁ hu₀ x ht).trans (le_max_right _ _)⟩⟩

/-- Specialization of `sublinearFujita_sharp_asymptotic_bounds` to the canonical global solution
`sublinearFujitaSol p u₀`. -/
theorem sublinearFujitaSol_sharp_asymptotic_bounds {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    (∀ᶠ t in atTop, ∀ x : ℝ,
      lowerAsymptoticCoeff p u₀ x t * ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))) ≤
        sublinearFujitaSol p u₀ x t - homogeneousSublinearState p t ∧
      sublinearFujitaSol p u₀ x t - homogeneousSublinearState p t ≤
        upperAsymptoticCoeff p u₀ x t * ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p)))) ∧
    (∃ M > 0, ∀ t > 1, ∀ x : ℝ,
      0 < lowerAsymptoticCoeff p u₀ x t ∧ lowerAsymptoticCoeff p u₀ x t ≤ M ∧
      0 < upperAsymptoticCoeff p u₀ x t ∧ upperAsymptoticCoeff p u₀ x t ≤ M) :=
  sublinearFujita_sharp_asymptotic_bounds hp₀ hp₁ hu₀
    (isSublinearFujitaGlobalSol_sublinearFujitaSol hp₀ hp₁ hu₀)

end SharpAsymptoticBounds

/-! ### 3. Coarse Uniform Time-Asymptotic Equivalence and Sandwich -/

section CoarseAsymptotics

/-- Uniform asymptotic equivalence $u(x, t) / ((1 - p)t)^{1 / (1 - p)} \to 1$ as $t \to \infty$
($\varepsilon$-$T_0$ form): for $0 < p < 1$, $u_0 \in K^+(\mathbb{R})$, any global solution $u$ of
$[F(p)]$, and $\varepsilon > 0$, there exists $T_0 > 0$ such that
$|u(x, t) / u_h(t) - 1| < \varepsilon$ for all $t \ge T_0$ and all $x \in \mathbb{R}$. -/
theorem tendsto_div_homogeneousSublinearState_uniform {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ > 0, ∀ t ≥ T₀, ∀ x : ℝ, |u x t / homogeneousSublinearState p t - 1| < ε := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  set c : ℝ := supNorm u₀ ^ (1 - p) / (1 - p)
  set g : ℝ → ℝ := fun t ↦ (1 + c * t⁻¹) ^ (1 / (1 - p)) - 1
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + c * t⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul c)
    have h2 : Tendsto (fun t : ℝ ↦ (1 + c * t⁻¹) ^ (1 / (1 - p))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero)).tendsto.comp h1
    simpa [g] using h2.sub_const 1
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hg_tend.eventually (gt_mem_nhds hε))
  refine ⟨max T₁ 1, by positivity, fun t ht x ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
  have huh_pos : 0 < homogeneousSublinearState p t := homogeneousSublinearState_pos hp₁ ht_pos
  have hlow := homogeneousSublinearState_lt_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x t ht_pos
  have hup := lt_upperODEBarrier_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x t ht_pos
  have hdiv_gt : 1 < u x t / homogeneousSublinearState p t := (one_lt_div huh_pos).mpr hlow
  have hdiv_lt : u x t / homogeneousSublinearState p t < 1 + g t := by
    rw [add_sub_cancel]
    refine ((div_lt_div_iff_of_pos_right huh_pos).mpr hup).trans_eq ?_
    rw [upperODEBarrier_def, homogeneousSublinearState_def,
      ← Real.div_rpow (add_nonneg (Real.rpow_nonneg (supNorm_nonneg u₀) _)
        (mul_nonneg h1p.le ht_pos.le)) (mul_pos h1p ht_pos).le]
    congr 1; dsimp only [c]; field_simp [h1p.ne', ht_pos.ne']; ring
  rw [abs_of_pos (sub_pos.mpr hdiv_gt)]
  linarith [hT₁ t ((le_max_left _ _).trans ht)]

/-- Uniform convergence `TendstoUniformly` of $x \mapsto u(x, t) / u_h(t)$ to $1$ as
$t \to \infty$ for any global classical solution $u$ of $[F(p)]$. -/
theorem tendstoUniformly_div_homogeneousSublinearState {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    TendstoUniformly (fun t x ↦ u x t / homogeneousSublinearState p t) (fun _ ↦ 1) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨T₀, _, hT₀⟩ := tendsto_div_homogeneousSublinearState_uniform hp₀ hp₁ hu₀ hu hε
  refine eventually_atTop.mpr ⟨T₀, fun t ht x ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]; exact hT₀ t ht x

/-- Explicit uniform coarse asymptotic sandwich as $t \to \infty$: for $0 < p < 1$,
$u_0 \in K^+(\mathbb{R})$, and any global classical solution $u$ of $[F(p)]$, there exists
$T_0 > 0$ such that for all $t \ge T_0$ and all $x \in \mathbb{R}$,
$$0 < u(x, t) - ((1 - p)t)^{\frac{1}{1 - p}} <
  \frac{1}{2} \|u_0\|_\infty^{1 - p} (1 - p)^{-1} ((1 - p)t)^{\frac{p}{1 - p}}.$$ -/
theorem exists_sub_homogeneousSublinearState_sandwich {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    ∃ T₀ > 0, ∀ t ≥ T₀, ∀ x : ℝ,
      0 < u x t - homogeneousSublinearState p t ∧
      u x t - homogeneousSublinearState p t <
        (1 / 2) * supNorm u₀ ^ (1 - p) * (1 - p)⁻¹ * ((1 - p) * t) ^ (p / (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  set C_up : ℝ := ((1 - p) ^ ((1 - 2 * p) / (1 - p)) / √(2 * Real.pi * (1 - p))) *
    excessIntegral p u₀
  have hC_up : 0 < C_up := mul_pos
    (div_pos (Real.rpow_pos_of_pos h1p _) (Real.sqrt_pos.mpr (by positivity)))
    (excessIntegral_pos hp₀ hp₁ hu₀)
  set K₀ : ℝ := (1 / 2) * supNorm u₀ ^ (1 - p) * (1 - p)⁻¹
  have hK₀ : 0 < K₀ := by positivity [Real.rpow_pos_of_pos hu₀.supNorm_pos (1 - p)]
  set T₀ : ℝ := max 2 (((C_up / K₀) ^ 2 + 1) / (1 - p))
  refine ⟨T₀, by positivity, fun t ht x ↦ ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := by linarith
  refine ⟨sub_pos.mpr
    (homogeneousSublinearState_lt_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x t ht0), ?_⟩
  have hup := (sub_le_upperAsymptoticCoeff_mul_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x
    ht2).trans (mul_le_mul_of_nonneg_right (upperAsymptoticCoeff_le hp₀ hp₁ hu₀ x (by linarith))
      (Real.rpow_nonneg (mul_nonneg h1p.le ht0.le) _))
  have ht_gt : (C_up / K₀) ^ 2 < (1 - p) * t := by
    linarith [(div_le_iff₀ h1p).mp ((le_max_right _ _).trans ht)]
  have hsqrt_gt : C_up < K₀ * √((1 - p) * t) := by
    have hlt : C_up / K₀ < √((1 - p) * t) := (Real.lt_sqrt (div_pos hC_up hK₀).le).mpr ht_gt
    rwa [div_lt_iff₀ hK₀, mul_comm] at hlt
  have hrate_pos : 0 < ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))) :=
    Real.rpow_pos_of_pos (mul_pos h1p ht0) _
  exact (hup.trans_lt (mul_lt_mul_of_pos_right hsqrt_gt hrate_pos)).trans_eq
    (by rw [mul_assoc, ← rpow_p_div_eq_sqrt_mul_rate hp₁ ht0])

/-- Filter `atTop` formulation of the uniform coarse asymptotic sandwich for $[F(p)]$. -/
theorem eventually_sub_homogeneousSublinearState_sandwich {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    ∀ᶠ t in atTop, ∀ x : ℝ,
      0 < u x t - homogeneousSublinearState p t ∧
      u x t - homogeneousSublinearState p t <
        (1 / 2) * supNorm u₀ ^ (1 - p) * (1 - p)⁻¹ * ((1 - p) * t) ^ (p / (1 - p)) := by
  obtain ⟨T₀, _, hT₀⟩ := exists_sub_homogeneousSublinearState_sandwich hp₀ hp₁ hu₀ hu
  exact eventually_atTop.mpr ⟨T₀, hT₀⟩

end CoarseAsymptotics

/-! ### 4. Transitional Exponent $p = 1/3$, Stability Trichotomy, and Higher Dimensions -/

section TransitionalTrichotomy

/-- Spatial supremum excess above the homogeneous state:
$$E_{\sup}(t) = \sup_{x \in \mathbb{R}} \left(u(x, t) - ((1 - p)t)^{\frac{1}{1 - p}}\right).$$ -/
def spatialSupExcess (p : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ⨆ x : ℝ, (u x t - homogeneousSublinearState p t)

theorem spatialSupExcess_def (p : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    spatialSupExcess p u t = ⨆ x : ℝ, (u x t - homogeneousSublinearState p t) := by rfl

/-- For $0 < p < 1$, $u_0 \in K^+(\mathbb{R})$, any global solution $u$ of $[F(p)]$, and
$t \ge 0$, the spatial slice $x \mapsto u(x, t) - u_h(t)$ is bounded above on $\mathbb{R}$. -/
theorem bddAbove_range_sub_homogeneousSublinearState {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (Set.range fun x : ℝ ↦ u x t - homogeneousSublinearState p t) := by
  refine ⟨upperODEBarrier p u₀ t - homogeneousSublinearState p t, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine sub_le_sub_right ?_ _
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hu' := hu; rw [isSublinearFujitaGlobalSol_def] at hu'
    rw [hu'.2.2.1 x, upperODEBarrier_zero hp₁]
    exact hu₀.le_supNorm x
  · exact (lt_upperODEBarrier_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x t ht_pos).le

/-- Strict positivity of `spatialSupExcess p u t` for every $t > 0$. -/
theorem spatialSupExcess_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) {t : ℝ} (ht : 0 < t) :
    0 < spatialSupExcess p u t := by
  rw [spatialSupExcess_def]
  exact (sub_pos.mpr (homogeneousSublinearState_lt_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu
    0 t ht)).trans_le (le_ciSup (bddAbove_range_sub_homogeneousSublinearState hp₀ hp₁ hu₀ hu
      ht.le) 0)

/-- Critical lower asymptotic constant at the transitional exponent $p = 1/3$:
$$\overline{c}_-(u_0) = \frac{(1 + \|u_0\|_\infty)^{-1}}{2\sqrt{2\pi / 3}}
  \int_{-1}^1 u_0(s)\,ds.$$ -/
def criticalLowerConst (u₀ : ℝ → ℝ) : ℝ :=
  ((1 + supNorm u₀)⁻¹ / (2 * √(2 * Real.pi / 3))) * ∫ s in (-1 : ℝ)..1, u₀ s

theorem criticalLowerConst_def (u₀ : ℝ → ℝ) :
    criticalLowerConst u₀ =
      ((1 + supNorm u₀)⁻¹ / (2 * √(2 * Real.pi / 3))) * ∫ s in (-1 : ℝ)..1, u₀ s := by rfl

/-- Critical upper asymptotic constant at the transitional exponent $p = 1/3$:
$$\overline{c}_+(u_0) = \frac{1}{\sqrt{2\pi}}
  \int_{-\infty}^\infty \mathcal{E}(s; 1/3, u_0)\,ds.$$ -/
def criticalUpperConst (u₀ : ℝ → ℝ) : ℝ :=
  (1 / √(2 * Real.pi)) * ∫ s : ℝ, excessInitialProfile (1 / 3) u₀ s

theorem criticalUpperConst_def (u₀ : ℝ → ℝ) :
    criticalUpperConst u₀ =
      (1 / √(2 * Real.pi)) * ∫ s : ℝ, excessInitialProfile (1 / 3) u₀ s := by rfl

/-- Strict positivity $\overline{c}_-(u_0) > 0$ for $u_0 \in K^+(\mathbb{R})$. -/
theorem criticalLowerConst_pos {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    0 < criticalLowerConst u₀ := by
  have hbase : 0 < 1 + supNorm u₀ := by linarith [supNorm_nonneg u₀]
  rw [criticalLowerConst_def]
  exact mul_pos (by positivity) hu₀.intervalIntegral_pos

/-- Strict positivity $\overline{c}_+(u_0) > 0$ for $u_0 \in K^+(\mathbb{R})$. -/
theorem criticalUpperConst_pos {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    0 < criticalUpperConst u₀ := by
  rw [criticalUpperConst_def, ← excessIntegral_def]
  exact mul_pos (by positivity) (excessIntegral_pos (by norm_num) (by norm_num) hu₀)

/-- Explicit two-sided algebraic rate bounds on `spatialSupExcess p u t` for all $0 < p < 1$ and
$t \ge 2$. -/
theorem exists_pos_mul_rpow_le_spatialSupExcess_and_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ t ≥ 2,
      C₁ * ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))) ≤ spatialSupExcess p u t ∧
      spatialSupExcess p u t ≤ C₂ * ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hbase : 0 < 1 + supNorm u₀ := by linarith [supNorm_nonneg u₀]
  set C₁ : ℝ := ((1 + supNorm u₀)⁻¹ / (2 * √(Real.pi * (1 - p)))) *
    (Real.exp (-1 / 8) * ∫ s in (-1 : ℝ)..1, u₀ s)
  set C₂ : ℝ := ((1 - p) ^ ((1 - 2 * p) / (1 - p)) / √(2 * Real.pi * (1 - p))) *
    excessIntegral p u₀
  have hC₁ : 0 < C₁ := mul_pos (by positivity) (mul_pos (Real.exp_pos _) hu₀.intervalIntegral_pos)
  have hC₂ : 0 < C₂ := mul_pos
    (div_pos (Real.rpow_pos_of_pos h1p _) (Real.sqrt_pos.mpr (by positivity)))
    (excessIntegral_pos hp₀ hp₁ hu₀)
  refine ⟨C₁, hC₁, C₂, hC₂, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  have hrate_nn : 0 ≤ ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))) :=
    Real.rpow_nonneg (mul_nonneg h1p.le ht0.le) _
  refine ⟨?_, ?_⟩
  · have hexp_mono : Real.exp (-1 / 8) ≤ Real.exp (-1 / (4 * t)) := by
      rw [neg_div, neg_div]
      exact Real.exp_le_exp.mpr (neg_le_neg
        (one_div_le_one_div_of_le (by norm_num) (by linarith)))
    have hc_ge : C₁ ≤ lowerAsymptoticCoeff p u₀ 0 t := by
      rw [lowerAsymptoticCoeff_def]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_right hexp_mono hu₀.intervalIntegral_pos.le).trans
        (intervalIntegral_exp_ge_at_zero hu₀ ht0)
    exact (mul_le_mul_of_nonneg_right hc_ge hrate_nn).trans
      ((lowerAsymptoticCoeff_mul_le_sub_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu 0 ht0).trans
        (by rw [spatialSupExcess_def]
            exact le_ciSup (bddAbove_range_sub_homogeneousSublinearState hp₀ hp₁ hu₀ hu ht0.le) 0))
  · rw [spatialSupExcess_def]
    exact ciSup_le fun x ↦
      (sub_le_upperAsymptoticCoeff_mul_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x ht).trans
        (mul_le_mul_of_nonneg_right (upperAsymptoticCoeff_le hp₀ hp₁ hu₀ x (by linarith)) hrate_nn)

/-- Exact asymptotic order $\Theta(((1 - p)t)^{(3p - 1) / (2(1 - p))})$ as $t \to \infty$ for
`spatialSupExcess p u` across all sublinear exponents $0 < p < 1$. -/
theorem isTheta_spatialSupExcess {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    Asymptotics.IsTheta atTop (spatialSupExcess p u)
      (fun t ↦ ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p)))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  obtain ⟨C₁, hC₁, C₂, _, hbd⟩ :=
    exists_pos_mul_rpow_le_spatialSupExcess_and_le hp₀ hp₁ hu₀ hu
  refine Asymptotics.IsBigO.antisymm
    (Asymptotics.IsBigO.of_bound C₂ (eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩))
    (Asymptotics.IsBigO.of_bound C₁⁻¹ (eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩))
  · have ht0 : 0 < t := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (spatialSupExcess_pos hp₀ hp₁ hu₀ hu ht0),
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (mul_pos h1p ht0) _)]
    exact (hbd t ht).2
  · have ht0 : 0 < t := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (mul_pos h1p ht0) _),
      Real.norm_eq_abs, abs_of_pos (spatialSupExcess_pos hp₀ hp₁ hu₀ hu ht0)]
    exact (le_inv_mul_iff₀ hC₁).mpr (hbd t ht).1

/-- Subcritical asymptotic stability ($0 < p < 1/3$): `spatialSupExcess p u t` converges to $0$
through positive values as $t \to \infty$ at the exact algebraic rate
$((1 - p)t)^{(3p - 1) / (2(1 - p))}$. -/
theorem tendsto_spatialSupExcess_nhdsWithin_zero_and_isTheta {p : ℝ}
    (hp₀ : 0 < p) (hp₁₃ : p < 1 / 3) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    Tendsto (spatialSupExcess p u) atTop (𝓝[>] 0) ∧
      Asymptotics.IsTheta atTop (spatialSupExcess p u)
        (fun t ↦ ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p)))) := by
  have hp₁ : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  refine ⟨?_, isTheta_spatialSupExcess hp₀ hp₁ hu₀ hu⟩
  obtain ⟨_, _, C₂, _, hbd⟩ := exists_pos_mul_rpow_le_spatialSupExcess_and_le hp₀ hp₁ hu₀ hu
  set γ : ℝ := (3 * p - 1) / (2 * (1 - p))
  have hγ_neg : 0 < -γ := neg_pos.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity))
  have hrate0 : Tendsto (fun t : ℝ ↦ ((1 - p) * t) ^ γ) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop hγ_neg).comp
      (Tendsto.const_mul_atTop h1p tendsto_id)
    simpa [Function.comp_def, neg_neg] using hpow
  have htend0 : Tendsto (spatialSupExcess p u) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_atTop.mpr ⟨2, fun t ht ↦
      (spatialSupExcess_pos hp₀ hp₁ hu₀ hu (by linarith)).le⟩)
      (eventually_atTop.mpr ⟨2, fun t ht ↦ (hbd t ht).2⟩) ?_
    simpa using hrate0.const_mul C₂
  exact tendsto_nhdsWithin_iff.mpr ⟨htend0,
    eventually_atTop.mpr ⟨1, fun t ht ↦ spatialSupExcess_pos hp₀ hp₁ hu₀ hu (by linarith)⟩⟩

/-- Supercritical instability ($1/3 < p < 1$): `spatialSupExcess p u t` diverges to $+\infty$ as
$t \to \infty$ at the exact algebraic rate $((1 - p)t)^{(3p - 1) / (2(1 - p))}$. -/
theorem tendsto_spatialSupExcess_atTop_and_isTheta {p : ℝ}
    (hp₁₃ : 1 / 3 < p) (hp₁ : p < 1) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    Tendsto (spatialSupExcess p u) atTop atTop ∧
      Asymptotics.IsTheta atTop (spatialSupExcess p u)
        (fun t ↦ ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p)))) := by
  have hp₀ : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  refine ⟨?_, isTheta_spatialSupExcess hp₀ hp₁ hu₀ hu⟩
  obtain ⟨C₁, hC₁, _, _, hbd⟩ := exists_pos_mul_rpow_le_spatialSupExcess_and_le hp₀ hp₁ hu₀ hu
  have hγ_pos : 0 < (3 * p - 1) / (2 * (1 - p)) :=
    div_pos (by linarith) (by positivity)
  have hrate_top : Tendsto (fun t : ℝ ↦ C₁ * ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))))
      atTop atTop :=
    Tendsto.const_mul_atTop hC₁
      ((tendsto_rpow_atTop hγ_pos).comp (Tendsto.const_mul_atTop h1p tendsto_id))
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨2, fun t ht ↦ (hbd t ht).1⟩) hrate_top

/-- Critical Lyapunov-stable regime at the transitional exponent $p = 1/3$: as $t \to \infty$,
`spatialSupExcess (1 / 3) u t` is bounded below and above by the positive constants
$\overline{c}_-(u_0)$ and $\overline{c}_+(u_0)$. -/
theorem eventually_criticalLowerConst_le_spatialSupExcess_and_le {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) {u : ℝ → ℝ → ℝ}
    (hu : IsSublinearFujitaGlobalSol (1 / 3) u₀ u) :
    ∀ᶠ t in atTop,
      criticalLowerConst u₀ ≤ spatialSupExcess (1 / 3) u t ∧
      spatialSupExcess (1 / 3) u t ≤ criticalUpperConst u₀ := by
  have hp₀ : (0 : ℝ) < 1 / 3 := by norm_num
  have hp₁ : (1 / 3 : ℝ) < 1 := by norm_num
  set B : ℝ := 1 + supNorm u₀
  have hB1 : 1 < B := by dsimp only [B]; linarith [hu₀.supNorm_pos]
  have hB_pos : 0 < B := zero_lt_one.trans hB1
  have hlogB : 0 < Real.log B := Real.log_pos hB1
  set T₁ : ℝ := max 2 (3 / (8 * Real.log B))
  refine eventually_atTop.mpr ⟨T₁, fun t ht ↦ ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := by linarith
  have hexp_zero : (3 * (1 / 3 : ℝ) - 1) / (2 * (1 - 1 / 3)) = 0 := by norm_num
  refine ⟨?_, ?_⟩
  · have hlam : 0 < B ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hB_pos _
    have hsub := scaledHeatSubsolution_sub_ge hp₀ hp₁ hlam hu₀ 0 ht0
    rw [hexp_zero, Real.rpow_zero, mul_one,
      show Real.pi * (1 - (1 / 3 : ℝ)) = 2 * Real.pi / 3 by ring] at hsub
    have hsol := scaledHeatSubsolution_rpow_neg_le_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu
      0 ht0.le
    have hexp_ge : B ^ (-(2 / 3 : ℝ)) ≤ Real.exp (-1 / (4 * t)) := by
      rw [Real.rpow_def_of_pos hB_pos]
      refine Real.exp_le_exp.mpr ?_
      have hmul : 3 ≤ t * (8 * Real.log B) :=
        (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans ht)
      have hdiv : 1 / (4 * t) ≤ Real.log B * (2 / 3) :=
        (div_le_iff₀ (by positivity)).mpr (by nlinarith)
      rw [neg_div]; linarith
    have hB_split : B⁻¹ = B ^ (-(1 / 3 : ℝ)) * B ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hB_pos, show -(1 / 3 : ℝ) + -(2 / 3) = -1 by norm_num,
        Real.rpow_neg_one]
    have hlow_c : criticalLowerConst u₀ ≤
        (B ^ (-(1 / 3 : ℝ)) / (2 * √(2 * Real.pi / 3))) *
          ∫ s in (-1 : ℝ)..1, u₀ s * Real.exp (-(s - 0) ^ 2 / (4 * t)) := by
      rw [criticalLowerConst_def, show (1 + supNorm u₀)⁻¹ = B⁻¹ from rfl, hB_split,
        mul_div_right_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hexp_ge hu₀.intervalIntegral_pos.le).trans
          (intervalIntegral_exp_ge_at_zero hu₀ ht0))
        (by positivity)
    exact (hlow_c.trans (hsub.trans (sub_le_sub_right hsol _))).trans
      (by rw [spatialSupExcess_def]
          exact le_ciSup (bddAbove_range_sub_homogeneousSublinearState hp₀ hp₁ hu₀ hu ht0.le) 0)
  · rw [spatialSupExcess_def]
    refine ciSup_le fun x ↦ ?_
    have hup := sub_le_upperAsymptoticCoeff_mul_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x ht2
    rw [hexp_zero, Real.rpow_zero, mul_one] at hup
    refine hup.trans ((upperAsymptoticCoeff_le hp₀ hp₁ hu₀ x (by linarith)).trans_eq ?_)
    rw [criticalUpperConst_def, excessIntegral_def]
    congr 1
    have h23_pos : (0 : ℝ) < 2 / 3 := by norm_num
    rw [show (1 - (1 / 3 : ℝ)) ^ ((1 - 2 * (1 / 3 : ℝ)) / (1 - 1 / 3)) =
        (2 / 3 : ℝ) ^ (1 / 2 : ℝ) by norm_num,
       ← Real.sqrt_eq_rpow,
      show 2 * Real.pi * (1 - (1 / 3 : ℝ)) = (2 * Real.pi) * (2 / 3) by ring,
      Real.sqrt_mul (by positivity)]
    have hs23 : √(2 / 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr h23_pos).ne'
    have hs2π : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hs23, hs2π]

/-- Ordering $\overline{c}_-(u_0) \le \overline{c}_+(u_0)$ between the critical asymptotic constants
for every $u_0 \in K^+(\mathbb{R})$. -/
theorem criticalLowerConst_le_criticalUpperConst {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) :
    criticalLowerConst u₀ ≤ criticalUpperConst u₀ := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (eventually_criticalLowerConst_le_spatialSupExcess_and_le hu₀
      (isSublinearFujitaGlobalSol_sublinearFujitaSol (by norm_num) (by norm_num) hu₀))
  exact (hT T le_rfl).1.trans (hT T le_rfl).2

/-- Combined three-regime transitional stability trichotomy around $p = 1/3$ for any global
classical solution $u$ of $[F(p)]$. -/
theorem sublinearFujita_transitional_trichotomy {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    (p < 1 / 3 → Tendsto (spatialSupExcess p u) atTop (𝓝[>] 0) ∧
      Asymptotics.IsTheta atTop (spatialSupExcess p u)
        (fun t ↦ ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))))) ∧
    (1 / 3 < p → Tendsto (spatialSupExcess p u) atTop atTop ∧
      Asymptotics.IsTheta atTop (spatialSupExcess p u)
        (fun t ↦ ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))))) ∧
    (p = 1 / 3 → 0 < criticalLowerConst u₀ ∧ 0 < criticalUpperConst u₀ ∧
      ∀ᶠ t in atTop,
        criticalLowerConst u₀ ≤ spatialSupExcess p u t ∧
        spatialSupExcess p u t ≤ criticalUpperConst u₀) := by
  refine ⟨fun hp ↦ tendsto_spatialSupExcess_nhdsWithin_zero_and_isTheta hp₀ hp hu₀ hu,
    fun hp ↦ tendsto_spatialSupExcess_atTop_and_isTheta hp hp₁ hu₀ hu,
    fun hp ↦ ?_⟩
  subst hp
  exact ⟨criticalLowerConst_pos hu₀, criticalUpperConst_pos hu₀,
    eventually_criticalLowerConst_le_spatialSupExcess_and_le hu₀ hu⟩

/-- Specialization of `sublinearFujita_transitional_trichotomy` to the canonical global solution
`sublinearFujitaSol p u₀`. -/
theorem sublinearFujitaSol_transitional_trichotomy {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    (p < 1 / 3 → Tendsto (spatialSupExcess p (sublinearFujitaSol p u₀)) atTop (𝓝[>] 0) ∧
      Asymptotics.IsTheta atTop (spatialSupExcess p (sublinearFujitaSol p u₀))
        (fun t ↦ ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))))) ∧
    (1 / 3 < p → Tendsto (spatialSupExcess p (sublinearFujitaSol p u₀)) atTop atTop ∧
      Asymptotics.IsTheta atTop (spatialSupExcess p (sublinearFujitaSol p u₀))
        (fun t ↦ ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))))) ∧
    (p = 1 / 3 → 0 < criticalLowerConst u₀ ∧ 0 < criticalUpperConst u₀ ∧
      ∀ᶠ t in atTop,
        criticalLowerConst u₀ ≤ spatialSupExcess p (sublinearFujitaSol p u₀) t ∧
        spatialSupExcess p (sublinearFujitaSol p u₀) t ≤ criticalUpperConst u₀) :=
  sublinearFujita_transitional_trichotomy hp₀ hp₁ hu₀
    (isSublinearFujitaGlobalSol_sublinearFujitaSol hp₀ hp₁ hu₀)

/-- Higher-dimensional algebraic time-asymptotic rate exponent
$$\gamma(N, p) = \frac{(N + 2)p - N}{2(1 - p)}$$
for $[F(p)]$ on $\mathbb{R}^N$. -/
def higherDimRateExponent (N : ℕ) (p : ℝ) : ℝ :=
  (((N : ℝ) + 2) * p - (N : ℝ)) / (2 * (1 - p))

theorem higherDimRateExponent_def (N : ℕ) (p : ℝ) :
    higherDimRateExponent N p = (((N : ℝ) + 2) * p - (N : ℝ)) / (2 * (1 - p)) := by rfl

/-- In one spatial dimension ($N = 1$), `higherDimRateExponent 1 p` equals
$(3p - 1) / (2(1 - p))$. -/
@[simp]
theorem higherDimRateExponent_one (p : ℝ) :
    higherDimRateExponent 1 p = (3 * p - 1) / (2 * (1 - p)) := by
  rw [higherDimRateExponent_def]; norm_num

/-- For $N \ge 1$ and $p < 1$, the higher-dimensional rate exponent is negative if and only if
$p < p_c^-(N) = N / (N + 2)$. -/
theorem higherDimRateExponent_neg_iff {N : ℕ} (hN : 0 < N) {p : ℝ} (hp₁ : p < 1) :
    higherDimRateExponent N p < 0 ↔ p < transitionalExponent N := by
  have hden : 0 < 2 * (1 - p) := mul_pos zero_lt_two (sub_pos.mpr hp₁)
  have hN2 : (0 : ℝ) < (N : ℝ) + 2 := add_pos (Nat.cast_pos.mpr hN) zero_lt_two
  rw [higherDimRateExponent_def, transitionalExponent_def, div_lt_iff₀ hden, zero_mul,
    sub_lt_zero, mul_comm, ← lt_div_iff₀ hN2]

/-- For $N \ge 1$ and $p < 1$, the higher-dimensional rate exponent vanishes if and only if
$p = p_c^-(N) = N / (N + 2)$. -/
theorem higherDimRateExponent_eq_zero_iff {N : ℕ} (hN : 0 < N) {p : ℝ} (hp₁ : p < 1) :
    higherDimRateExponent N p = 0 ↔ p = transitionalExponent N := by
  have hden : 2 * (1 - p) ≠ 0 := (mul_pos zero_lt_two (sub_pos.mpr hp₁)).ne'
  have hN2 : (N : ℝ) + 2 ≠ 0 := (add_pos (Nat.cast_pos.mpr hN) zero_lt_two).ne'
  rw [higherDimRateExponent_def, transitionalExponent_def, div_eq_zero_iff, or_iff_left hden,
    sub_eq_zero, eq_div_iff hN2, mul_comm]

/-- For $N \ge 1$ and $p < 1$, the higher-dimensional rate exponent is positive if and only if
$p > p_c^-(N) = N / (N + 2)$. -/
theorem higherDimRateExponent_pos_iff {N : ℕ} (hN : 0 < N) {p : ℝ} (hp₁ : p < 1) :
    0 < higherDimRateExponent N p ↔ transitionalExponent N < p := by
  have hden : 0 < 2 * (1 - p) := mul_pos zero_lt_two (sub_pos.mpr hp₁)
  have hN2 : (0 : ℝ) < (N : ℝ) + 2 := add_pos (Nat.cast_pos.mpr hN) zero_lt_two
  rw [higherDimRateExponent_def, transitionalExponent_def, lt_div_iff₀ hden, zero_mul,
    sub_pos, mul_comm, ← div_lt_iff₀ hN2]

end TransitionalTrichotomy

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Unconditional sharp two-sided time-asymptotic bounds for `sublinearFujitaSol p tentInitialData`
across all sublinear exponents $0 < p < 1$. -/
theorem tentInitialData_sharp_asymptotic_bounds {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    (∀ᶠ t in atTop, ∀ x : ℝ,
      lowerAsymptoticCoeff p tentInitialData x t *
          ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p))) ≤
        sublinearFujitaSol p tentInitialData x t - homogeneousSublinearState p t ∧
      sublinearFujitaSol p tentInitialData x t - homogeneousSublinearState p t ≤
        upperAsymptoticCoeff p tentInitialData x t *
          ((1 - p) * t) ^ ((3 * p - 1) / (2 * (1 - p)))) ∧
    (∃ M > 0, ∀ t > 1, ∀ x : ℝ,
      0 < lowerAsymptoticCoeff p tentInitialData x t ∧
      lowerAsymptoticCoeff p tentInitialData x t ≤ M ∧
      0 < upperAsymptoticCoeff p tentInitialData x t ∧
      upperAsymptoticCoeff p tentInitialData x t ≤ M) :=
  sublinearFujitaSol_sharp_asymptotic_bounds hp₀ hp₁ isSublinearInitialData_tentInitialData

/-- Concrete subcritical witness at $p = 1/4 < 1/3$ for `tentInitialData`: the spatial supremum
excess decays to $0^+$ at rate $\Theta(((3/4)t)^{-1/6})$. -/
theorem tentInitialData_subcritical_asymptotics :
    Tendsto (spatialSupExcess (1 / 4) (sublinearFujitaSol (1 / 4) tentInitialData))
      atTop (𝓝[>] 0) ∧
    Asymptotics.IsTheta atTop
      (spatialSupExcess (1 / 4) (sublinearFujitaSol (1 / 4) tentInitialData))
      (fun t ↦ ((3 / 4 : ℝ) * t) ^ (-(1 / 6 : ℝ))) := by
  have h0 := isSublinearInitialData_tentInitialData
  have h := tendsto_spatialSupExcess_nhdsWithin_zero_and_isTheta (p := 1 / 4)
    (by norm_num) (by norm_num) h0
    (isSublinearFujitaGlobalSol_sublinearFujitaSol (by norm_num) (by norm_num) h0)
  rwa [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show (3 * (1 / 4 : ℝ) - 1) / (2 * (3 / 4)) = -(1 / 6 : ℝ) by norm_num] at h

/-- Concrete critical witness at the transitional exponent $p = 1/3$ for `tentInitialData`: the
spatial supremum excess is eventually sandwiched between positive constants
$\overline{c}_-(u_0) \le \overline{c}_+(u_0)$. -/
theorem tentInitialData_critical_asymptotics :
    0 < criticalLowerConst tentInitialData ∧
    criticalLowerConst tentInitialData ≤ criticalUpperConst tentInitialData ∧
    ∀ᶠ t in atTop,
      criticalLowerConst tentInitialData ≤
        spatialSupExcess (1 / 3) (sublinearFujitaSol (1 / 3) tentInitialData) t ∧
      spatialSupExcess (1 / 3) (sublinearFujitaSol (1 / 3) tentInitialData) t ≤
        criticalUpperConst tentInitialData := by
  have h0 := isSublinearInitialData_tentInitialData
  exact ⟨criticalLowerConst_pos h0, criticalLowerConst_le_criticalUpperConst h0,
    eventually_criticalLowerConst_le_spatialSupExcess_and_le h0
      (isSublinearFujitaGlobalSol_sublinearFujitaSol (by norm_num) (by norm_num) h0)⟩

/-- Concrete supercritical witness at $p = 1/2 > 1/3$ for `tentInitialData`: the spatial supremum
excess diverges to $+\infty$ at rate $\Theta(((1/2)t)^{1/2})$. -/
theorem tentInitialData_supercritical_asymptotics :
    Tendsto (spatialSupExcess (1 / 2) (sublinearFujitaSol (1 / 2) tentInitialData))
      atTop atTop ∧
    Asymptotics.IsTheta atTop
      (spatialSupExcess (1 / 2) (sublinearFujitaSol (1 / 2) tentInitialData))
      (fun t ↦ ((1 / 2 : ℝ) * t) ^ (1 / 2 : ℝ)) := by
  have h0 := isSublinearInitialData_tentInitialData
  have h := tendsto_spatialSupExcess_atTop_and_isTheta (p := 1 / 2) (by norm_num) (by norm_num) h0
    (isSublinearFujitaGlobalSol_sublinearFujitaSol (by norm_num) (by norm_num) h0)
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (3 * (1 / 2 : ℝ) - 1) / (2 * (1 / 2)) = (1 / 2 : ℝ) by norm_num] at h

end NonVacuity

end Papers.arxiv_2411_07437

end
