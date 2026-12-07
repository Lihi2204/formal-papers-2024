module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Taha Sant'Ana, Hui Liu, "Two-spinon
   effects on the thermal Tonks-Girardeau gas", arXiv:2410.20929 (v4),
   https://arxiv.org/abs/2410.20929, DOI: https://doi.org/10.1088/1402-4896/ae24c1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20929.BetheThermal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Existence and $\gamma \to \infty$ Convergence of Nonlinear Yang–Yang and TBA Solutions

Formalization of the $\gamma \to \infty$ limit of the coupled thermodynamic Bethe ansatz (TBA)
system in Section 2 (`main.tex:156, 162, 192, 196–204`, `arXiv:2410.20929v4`):

- Banach fixed-point existence of $\gamma$-dependent solutions
  $(\varepsilon_\gamma, \rho_\gamma, \rho_{h,\gamma})$ solving the nonlinear Yang–Yang integral
  equation (`yangYangEquation`) and the coupled TBA root-hole equations (`tbaDensityRel`,
  $\rho_{h,\gamma}/\rho_\gamma = e^{\beta\varepsilon_\gamma}$) for all $\beta > 0$,
  $\eta \in \mathbb{R}$, and sufficiently large $\gamma > 0$.
- Uniform $O(1/\gamma)$ convergence $\varepsilon_\gamma(\lambda) \to \lambda^2 - \eta$,
  $\rho_\gamma(\lambda) \to \frac{1}{2\pi(1 + e^{\beta(\lambda^2 - \eta)})}$, and
  $\rho_{h,\gamma}(\lambda) \to \frac{1}{2\pi(1 + e^{-\beta(\lambda^2 - \eta)})}$ as
  $\gamma \to +\infty$, together with $L^1$ convergence of the total particle density
  $\int \rho_\gamma(\lambda)\,d\lambda \to \int \rho(\lambda)\,d\lambda$.

All declarations are proved using standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20929

open Filter Topology
open scoped BigOperators NNReal BoundedContinuousFunction

private lemma lipschitz_inv_one_add_exp (a b : ℝ) :
    |(1 + Real.exp a)⁻¹ - (1 + Real.exp b)⁻¹| ≤ |a - b| := by
  wlog hab : a ≤ b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hf_cont : ContinuousOn (fun t : ℝ ↦ (1 + Real.exp t)⁻¹) (Set.Icc a b) :=
    (Continuous.inv₀ (continuous_const.add Real.continuous_exp) fun _ ↦
      by dsimp; positivity).continuousOn
  have hd : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ ↦ (1 + Real.exp t)⁻¹)
      (-Real.exp x / (1 + Real.exp x) ^ 2) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).const_add (1 : ℝ)
    convert h1.fun_inv (by positivity) using 1
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ (1 + Real.exp t)⁻¹)
    (fun t ↦ -Real.exp t / (1 + Real.exp t) ^ 2) hlt hf_cont hd
  have hder : |-Real.exp c / (1 + Real.exp c) ^ 2| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos (Real.exp_pos c), abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]; nlinarith [Real.exp_pos c]
  have h1 : |((1 + Real.exp b)⁻¹ - (1 + Real.exp a)⁻¹) / (b - a)| ≤ 1 := by
    rw [← hc]; exact hder
  rw [abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_one (sub_pos.mpr hlt),
    ← abs_of_pos (sub_pos.mpr hlt)] at h1
  rwa [abs_sub_comm, abs_sub_comm a b]

private lemma lipschitz_log_one_add_exp_neg {beta : ℝ} (hbeta : 0 < beta) (a b : ℝ) :
    |Real.log (1 + Real.exp (-beta * a)) / beta -
        Real.log (1 + Real.exp (-beta * b)) / beta| ≤
      (1 + Real.exp (beta * min a b))⁻¹ * |a - b| := by
  wlog hab : a ≤ b
  · rw [abs_sub_comm, abs_sub_comm a b, min_comm]; exact this hbeta b a (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + Real.exp (-beta * x)) / beta
  have hf_cont : Continuous f := by
    refine Continuous.div_const (Continuous.log ?_ fun _ ↦ by dsimp; positivity) beta
    exact continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (-(1 + Real.exp (beta * x))⁻¹) x := fun x _ ↦ by
    have h0 : HasDerivAt (fun t : ℝ ↦ -beta * t) (-beta) x := by
      simpa using (hasDerivAt_id x).const_mul (-beta)
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-beta * t))
        (-beta * Real.exp (-beta * x)) x := by
      convert h0.exp.const_add (1 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun t ↦ Real.log (1 + Real.exp (-beta * t)))
        ((-beta * Real.exp (-beta * x)) / (1 + Real.exp (-beta * x))) x :=
      h1.log (by positivity)
    convert h2.div_const beta using 1
    rw [show -beta * x = -(beta * x) by ring, Real.exp_neg]
    field_simp [hbeta.ne', Real.exp_ne_zero (beta * x)]
    ring
  obtain ⟨c, hcI, hc⟩ := exists_hasDerivAt_eq_slope f _ hlt hf_cont.continuousOn hd
  have hder : |-(1 + Real.exp (beta * c))⁻¹| ≤ (1 + Real.exp (beta * min a b))⁻¹ := by
    rw [abs_neg, abs_of_pos (by positivity), min_eq_left hab]
    exact inv_anti₀ (by positivity) (by gcongr; exact hcI.1.le)
  have h1 : |(f b - f a) / (b - a)| ≤ (1 + Real.exp (beta * min a b))⁻¹ := by
    rw [← hc]; exact hder
  rw [abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt),
    ← abs_of_pos (sub_pos.mpr hlt)] at h1
  rwa [abs_sub_comm, abs_sub_comm a b]

private lemma scatteringKernel_le_two_div' {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) :
    scatteringKernel γ lam ≤ 2 / γ := by
  rw [scatteringKernel_apply]
  have hden : γ ^ 2 ≤ lam ^ 2 + γ ^ 2 := le_add_of_nonneg_left (sq_nonneg lam)
  calc 2 * γ / (lam ^ 2 + γ ^ 2) ≤ 2 * γ / γ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hγ) hden
    _ = 2 / γ := by field_simp [hγ.ne']

private lemma conv_scatteringKernel_continuous_and_bound {γ : ℝ} (hγ : 0 < γ) {h g : ℝ → ℝ}
    (hh : MeasureTheory.Integrable h) (hg_cont : Continuous g) (hg_le : ∀ mu, |g mu| ≤ h mu) :
    Continuous (fun lam ↦ ∫ mu, scatteringKernel γ (lam - mu) * g mu) ∧
      (∀ lam, MeasureTheory.Integrable (fun mu ↦ scatteringKernel γ (lam - mu) * g mu)) ∧
      ∀ lam, |∫ mu, scatteringKernel γ (lam - mu) * g mu| ≤ (2 / γ) * ∫ mu, h mu := by
  have hker_cont : ∀ mu : ℝ, Continuous (fun lam ↦ scatteringKernel γ (lam - mu)) := fun mu ↦ by
    simp_rw [scatteringKernel_apply]
    refine Continuous.div continuous_const ?_ fun _ ↦ by dsimp; positivity
    exact ((continuous_id.sub continuous_const).pow 2).add continuous_const
  have hmeas : ∀ lam : ℝ, MeasureTheory.AEStronglyMeasurable
      (fun mu ↦ scatteringKernel γ (lam - mu) * g mu) MeasureTheory.volume := fun lam ↦ by
    have hk : Continuous (fun mu ↦ scatteringKernel γ (lam - mu)) := by
      simp_rw [scatteringKernel_apply]
      refine Continuous.div continuous_const ?_ fun _ ↦ by dsimp; positivity
      exact ((continuous_const.sub continuous_id).pow 2).add continuous_const
    exact (hk.mul hg_cont).aestronglyMeasurable
  have hbound : ∀ lam : ℝ, ∀ᵐ mu ∂MeasureTheory.volume,
      ‖scatteringKernel γ (lam - mu) * g mu‖ ≤ (2 / γ) * h mu := fun lam ↦
    Eventually.of_forall fun mu ↦ by
      rw [norm_mul, Real.norm_of_nonneg (scatteringKernel_nonneg hγ.le _), Real.norm_eq_abs]
      exact mul_le_mul (scatteringKernel_le_two_div' hγ _) (hg_le mu) (abs_nonneg _) (by positivity)
  have hint : ∀ lam, MeasureTheory.Integrable (fun mu ↦ scatteringKernel γ (lam - mu) * g mu) :=
    fun lam ↦ (hh.const_mul (2 / γ)).mono' (hmeas lam) (hbound lam)
  refine ⟨MeasureTheory.continuous_of_dominated hmeas hbound (hh.const_mul (2 / γ))
    (Eventually.of_forall fun mu ↦ (hker_cont mu).mul continuous_const), hint, fun lam ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  rw [← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hh.const_mul (2 / γ)) (hbound lam)

private def clamp01 (M x : ℝ) : ℝ := max 0 (min M x)

private lemma continuous_clamp01 (M : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ clamp01 M (f x)) :=
  continuous_const.max (continuous_const.min hf)

private lemma clamp01_bounds {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : 0 ≤ clamp01 M x ∧ clamp01 M x ≤ M :=
  ⟨le_max_left _ _, max_le hM (min_le_left _ _)⟩

private lemma clamp01_lipschitz (M x y : ℝ) : |clamp01 M x - clamp01 M y| ≤ |x - y| := by
  unfold clamp01
  have h1 : |min M x - min M y| ≤ |x - y| := by
    rcases le_total x M with hx | hx <;> rcases le_total y M with hy | hy
    · simp [min_eq_right hx, min_eq_right hy]
    · simp only [min_eq_right hx, min_eq_left hy]; rw [abs_of_nonpos (sub_nonpos.mpr hx),
        abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]; linarith
    · simp only [min_eq_left hx, min_eq_right hy]; rw [abs_of_nonneg (sub_nonneg.mpr hy),
        abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]; linarith
    · simp [min_eq_left hx, min_eq_left hy]
  rcases le_total 0 (min M x) with hx | hx <;> rcases le_total 0 (min M y) with hy | hy
  · simpa [max_eq_right hx, max_eq_right hy] using h1
  · simp only [max_eq_right hx, max_eq_left hy]
    have h2 : |min M x - 0| ≤ |min M x - min M y| := by
      rw [sub_zero, abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]; linarith
    exact h2.trans h1
  · simp only [max_eq_left hx, max_eq_right hy]
    have h2 : |0 - min M y| ≤ |min M x - min M y| := by
      rw [zero_sub, abs_neg, abs_of_nonneg hy, abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
      linarith
    exact h2.trans h1
  · simp [max_eq_left hx, max_eq_left hy]

/-- Existence and uniform $\gamma \to +\infty$ convergence of $\gamma$-dependent solutions
$(\varepsilon_\gamma, \rho_\gamma, \rho_{h,\gamma})$ to the nonlinear Yang–Yang integral equation
and thermodynamic Bethe ansatz (TBA) density equations (`main.tex:156, 162, 192, 196–204`). -/
theorem exists_tbaSolution_and_tendsto {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ) :
    ∃ γ₀ > (0 : ℝ), ∃ eps rho rhoh : ℝ → ℝ → ℝ,
      (∀ γ ≥ γ₀, yangYangEquation beta eta γ (eps γ) ∧
        tbaDensityRel γ (rho γ) (rhoh γ) ∧
        Continuous (eps γ) ∧ Continuous (rho γ) ∧ Continuous (rhoh γ) ∧
        ∀ lam, 0 < rho γ lam ∧ 0 < rhoh γ lam ∧
          rhoh γ lam / rho γ lam = Real.exp (beta * eps γ lam)) ∧
      (∀ δ > 0, ∀ᶠ γ in atTop, ∀ lam,
        |eps γ lam - tonksGirardeauPseudoEnergy eta lam| ≤ δ ∧
        |rho γ lam - tonksGirardeauParticleDensity beta eta lam| ≤ δ ∧
        |rhoh γ lam - tonksGirardeauHoleDensity beta eta lam| ≤ δ) ∧
      Tendsto (fun γ ↦ totalParticleDensity (rho γ)) atTop
        (𝓝 (totalParticleDensity (tonksGirardeauParticleDensity beta eta))) := by
  let w : ℝ → ℝ := fun mu ↦ (1 + Real.exp (beta * (mu ^ 2 - eta - 1)))⁻¹
  let Lbd : ℝ → ℝ := fun mu ↦ Real.log (1 + Real.exp (-beta * (mu ^ 2 - eta - 1))) / beta
  have hw_pos : ∀ mu, 0 < w mu := fun mu ↦ by dsimp [w]; positivity
  have hw_cont : Continuous w :=
    Continuous.inv₀ (continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul (((continuous_id.pow 2).sub continuous_const).sub continuous_const))))
      fun _ ↦ by dsimp; positivity
  have hw_int : MeasureTheory.Integrable w := by
    refine ((integrable_exp_neg_mul_sq hbeta).const_mul (Real.exp (beta * (eta + 1)))).mono'
      hw_cont.aestronglyMeasurable (Eventually.of_forall fun mu ↦ ?_)
    rw [Real.norm_of_nonneg (hw_pos mu).le]
    dsimp [w]
    refine (inv_anti₀ (Real.exp_pos _) (by linarith)).trans_eq ?_
    rw [← Real.exp_neg, show -(beta * (mu ^ 2 - eta - 1)) = beta * (eta + 1) + -beta * mu ^ 2
      by ring, Real.exp_add]
  have hL_nonneg : ∀ mu, 0 ≤ Lbd mu := fun mu ↦
    div_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-beta * (mu ^ 2 - eta - 1))]))
      hbeta.le
  have hL_cont : Continuous Lbd :=
    (Continuous.log (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul
      (((continuous_id.pow 2).sub continuous_const).sub continuous_const))))
      fun _ ↦ by dsimp; positivity).div_const beta
  have hL_int : MeasureTheory.Integrable Lbd := by
    refine ((integrable_exp_neg_mul_sq hbeta).const_mul (Real.exp (beta * (eta + 1)) / beta)).mono'
      hL_cont.aestronglyMeasurable (Eventually.of_forall fun mu ↦ ?_)
    rw [Real.norm_of_nonneg (hL_nonneg mu)]
    dsimp [Lbd]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hbeta]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    rw [add_sub_cancel_left, show -beta * (mu ^ 2 - eta - 1) = beta * (eta + 1) + -beta * mu ^ 2
      by ring, Real.exp_add]
  let Iw : ℝ := ∫ mu, w mu
  let IL : ℝ := ∫ mu, Lbd mu
  have hIw_nonneg : 0 ≤ Iw := MeasureTheory.integral_nonneg fun mu ↦ (hw_pos mu).le
  have hIL_nonneg : 0 ≤ IL := MeasureTheory.integral_nonneg hL_nonneg
  let γ₀ : ℝ := max 1 (max ((1 / Real.pi) * IL) ((2 / Real.pi) * Iw))
  have hγ₀_pos : 0 < γ₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  let yyOp : ∀ γ : ℝ, 0 < γ → (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ) := fun γ hγ u ↦
    let g : ℝ → ℝ := fun mu ↦
      Real.log (1 + Real.exp (-beta * (mu ^ 2 - eta - clamp01 1 (u mu)))) / beta
    have hg_cont : Continuous g :=
      (Continuous.log (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul
        (((continuous_id.pow 2).sub continuous_const).sub
          (continuous_clamp01 1 u.continuous))))) fun _ ↦ by dsimp; positivity).div_const beta
    have hg_le : ∀ mu, |g mu| ≤ Lbd mu := fun mu ↦ by
      have hexp := Real.exp_pos (-beta * (mu ^ 2 - eta - clamp01 1 (u mu)))
      have h0 : 0 ≤ g mu := div_nonneg (Real.log_nonneg (by linarith)) hbeta.le
      rw [abs_of_nonneg h0]; dsimp [g, Lbd]
      have hle_exp : -beta * (mu ^ 2 - eta - clamp01 1 (u mu)) ≤ -beta * (mu ^ 2 - eta - 1) := by
        nlinarith [(clamp01_bounds zero_le_one (u mu)).2]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
        (add_le_add_right (Real.exp_le_exp.mpr hle_exp) 1)) hbeta.le
    have hconv := conv_scatteringKernel_continuous_and_bound hγ hL_int hg_cont hg_le
    BoundedContinuousFunction.mkOfBound
      ⟨fun lam ↦ (1 / (2 * Real.pi)) * ∫ mu, scatteringKernel γ (lam - mu) * g mu,
        continuous_const.mul hconv.1⟩
      ((2 / (Real.pi * γ)) * IL)
      fun x y ↦ by
        have hx := hconv.2.2 x
        have hy := hconv.2.2 y
        have htri : |(∫ mu, scatteringKernel γ (x - mu) * g mu) -
            (∫ mu, scatteringKernel γ (y - mu) * g mu)| ≤ 2 * ((2 / γ) * IL) := by
          calc _ ≤ |∫ mu, scatteringKernel γ (x - mu) * g mu| +
                |∫ mu, scatteringKernel γ (y - mu) * g mu| := abs_sub _ _
            _ ≤ (2 / γ) * IL + (2 / γ) * IL := add_le_add hx hy
            _ = 2 * ((2 / γ) * IL) := by ring
        calc dist _ _ = (1 / (2 * Real.pi)) *
              |(∫ mu, scatteringKernel γ (x - mu) * g mu) -
                (∫ mu, scatteringKernel γ (y - mu) * g mu)| := by
                rw [Real.dist_eq]
                simp only [ContinuousMap.coe_mk]
                rw [← mul_sub, abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
          _ ≤ (1 / (2 * Real.pi)) * (2 * ((2 / γ) * IL)) :=
              mul_le_mul_of_nonneg_left htri (by positivity [Real.pi_pos])
          _ = (2 / (Real.pi * γ)) * IL := by field_simp [Real.pi_ne_zero, hγ.ne']
  have hyy_contract : ∀ γ, (hγ : γ₀ ≤ γ) →
      ContractingWith (1 / 2 : ℝ≥0) (yyOp γ (hγ₀_pos.trans_le hγ)) := by
    intro γ hγ
    have hγp : 0 < γ := hγ₀_pos.trans_le hγ
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [BoundedContinuousFunction.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
    intro lam
    let gu : ℝ → ℝ := fun mu ↦
      Real.log (1 + Real.exp (-beta * (mu ^ 2 - eta - clamp01 1 (u mu)))) / beta
    let gv : ℝ → ℝ := fun mu ↦
      Real.log (1 + Real.exp (-beta * (mu ^ 2 - eta - clamp01 1 (v mu)))) / beta
    have hgu_cont : Continuous gu :=
      (Continuous.log (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul
        (((continuous_id.pow 2).sub continuous_const).sub
          (continuous_clamp01 1 u.continuous))))) fun _ ↦ by dsimp; positivity).div_const beta
    have hgv_cont : Continuous gv :=
      (Continuous.log (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul
        (((continuous_id.pow 2).sub continuous_const).sub
          (continuous_clamp01 1 v.continuous))))) fun _ ↦ by dsimp; positivity).div_const beta
    have hgu_le : ∀ mu, |gu mu| ≤ Lbd mu := fun mu ↦ by
      have hexp := Real.exp_pos (-beta * (mu ^ 2 - eta - clamp01 1 (u mu)))
      rw [abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hbeta.le)]
      dsimp [gu, Lbd]
      have hle_exp : -beta * (mu ^ 2 - eta - clamp01 1 (u mu)) ≤ -beta * (mu ^ 2 - eta - 1) := by
        nlinarith [(clamp01_bounds zero_le_one (u mu)).2]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
        (add_le_add_right (Real.exp_le_exp.mpr hle_exp) 1)) hbeta.le
    have hgv_le : ∀ mu, |gv mu| ≤ Lbd mu := fun mu ↦ by
      have hexp := Real.exp_pos (-beta * (mu ^ 2 - eta - clamp01 1 (v mu)))
      rw [abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hbeta.le)]
      dsimp [gv, Lbd]
      have hle_exp : -beta * (mu ^ 2 - eta - clamp01 1 (v mu)) ≤ -beta * (mu ^ 2 - eta - 1) := by
        nlinarith [(clamp01_bounds zero_le_one (v mu)).2]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
        (add_le_add_right (Real.exp_le_exp.mpr hle_exp) 1)) hbeta.le
    have hIu := (conv_scatteringKernel_continuous_and_bound hγp hL_int hgu_cont hgu_le).2.1 lam
    have hIv := (conv_scatteringKernel_continuous_and_bound hγp hL_int hgv_cont hgv_le).2.1 lam
    have hdiff_le : ∀ mu, |gu mu - gv mu| ≤ dist u v * w mu := fun mu ↦ by
      have hlip := lipschitz_log_one_add_exp_neg hbeta
        (mu ^ 2 - eta - clamp01 1 (u mu)) (mu ^ 2 - eta - clamp01 1 (v mu))
      have hmin : mu ^ 2 - eta - 1 ≤
          min (mu ^ 2 - eta - clamp01 1 (u mu)) (mu ^ 2 - eta - clamp01 1 (v mu)) :=
        le_min (sub_le_sub_left (clamp01_bounds zero_le_one (u mu)).2 _)
          (sub_le_sub_left (clamp01_bounds zero_le_one (v mu)).2 _)
      have hw_le : (1 + Real.exp (beta * min (mu ^ 2 - eta - clamp01 1 (u mu))
          (mu ^ 2 - eta - clamp01 1 (v mu))))⁻¹ ≤ w mu :=
        inv_anti₀ (by positivity) (by gcongr)
      have hsub : |(mu ^ 2 - eta - clamp01 1 (u mu)) - (mu ^ 2 - eta - clamp01 1 (v mu))| ≤
          dist u v := by
        rw [show (mu ^ 2 - eta - clamp01 1 (u mu)) - (mu ^ 2 - eta - clamp01 1 (v mu)) =
          -(clamp01 1 (u mu) - clamp01 1 (v mu)) by ring, abs_neg]
        exact (clamp01_lipschitz 1 (u mu) (v mu)).trans
          ((Real.dist_eq _ _).symm.trans_le (BoundedContinuousFunction.dist_coe_le_dist mu))
      calc |gu mu - gv mu|
          ≤ (1 + Real.exp (beta * min (mu ^ 2 - eta - clamp01 1 (u mu))
              (mu ^ 2 - eta - clamp01 1 (v mu))))⁻¹ *
            |(mu ^ 2 - eta - clamp01 1 (u mu)) - (mu ^ 2 - eta - clamp01 1 (v mu))| := hlip
        _ ≤ w mu * dist u v := mul_le_mul hw_le hsub (abs_nonneg _) (hw_pos mu).le
        _ = dist u v * w mu := mul_comm _ _
    have hint_diff : |(∫ mu, scatteringKernel γ (lam - mu) * gu mu) -
        (∫ mu, scatteringKernel γ (lam - mu) * gv mu)| ≤ (2 / γ) * (dist u v * Iw) := by
      rw [← MeasureTheory.integral_sub hIu hIv, ← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      calc ∫ mu, ‖scatteringKernel γ (lam - mu) * gu mu - scatteringKernel γ (lam - mu) * gv mu‖
          ≤ ∫ mu, ((2 / γ) * dist u v) * w mu := by
            refine MeasureTheory.integral_mono_of_nonneg
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hw_int.const_mul ((2 / γ) * dist u v)) (Eventually.of_forall fun mu ↦ ?_)
            have heq : scatteringKernel γ (lam - mu) * gu mu -
                scatteringKernel γ (lam - mu) * gv mu =
                scatteringKernel γ (lam - mu) * (gu mu - gv mu) := by ring
            dsimp only
            rw [heq, norm_mul, Real.norm_of_nonneg (scatteringKernel_nonneg hγp.le _),
              Real.norm_eq_abs, mul_assoc]
            exact mul_le_mul (scatteringKernel_le_two_div' hγp _) (hdiff_le mu) (abs_nonneg _)
              (by positivity)
        _ = (2 / γ) * (dist u v * Iw) := by
            rw [MeasureTheory.integral_const_mul]; dsimp [Iw]; ring
    have hIw_γ : (1 / (Real.pi * γ)) * Iw ≤ 1 / 2 := by
      have h1 : (2 / Real.pi) * Iw ≤ γ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hγ)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity [Real.pi_pos])] at h1 ⊢
      nlinarith [Real.pi_pos]
    calc dist (yyOp γ hγp u lam) (yyOp γ hγp v lam)
        = (1 / (2 * Real.pi)) * |(∫ mu, scatteringKernel γ (lam - mu) * gu mu) -
            (∫ mu, scatteringKernel γ (lam - mu) * gv mu)| := by
            have hpi0 : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity [Real.pi_pos]
            simp only [yyOp, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
              Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hpi0]
            rfl
      _ ≤ (1 / (2 * Real.pi)) * ((2 / γ) * (dist u v * Iw)) :=
          mul_le_mul_of_nonneg_left hint_diff (by positivity [Real.pi_pos])
      _ = ((1 / (Real.pi * γ)) * Iw) * dist u v := by
          field_simp [Real.pi_ne_zero, hγp.ne']
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist u v :=
          mul_le_mul_of_nonneg_right hIw_γ dist_nonneg
  let uFix : ℝ → ℝ →ᵇ ℝ := fun γ ↦
    if hγ : γ₀ ≤ γ then (hyy_contract γ hγ).fixedPoint (yyOp γ (hγ₀_pos.trans_le hγ)) else 0
  let eps : ℝ → ℝ → ℝ := fun γ lam ↦ lam ^ 2 - eta - uFix γ lam
  have huFix_bounds : ∀ γ, γ₀ ≤ γ → ∀ lam,
      0 ≤ uFix γ lam ∧ uFix γ lam ≤ (1 / (Real.pi * γ)) * IL ∧ uFix γ lam ≤ 1 := by
    intro γ hγ lam
    have hγp : 0 < γ := hγ₀_pos.trans_le hγ
    have hfp : yyOp γ hγp (uFix γ) = uFix γ := by
      dsimp [uFix]
      simp only [hγ, ↓reduceDIte]
      exact (hyy_contract γ hγ).fixedPoint_isFixedPt.eq
    have hu_eq : uFix γ lam = yyOp γ hγp (uFix γ) lam :=
      congrFun (congrArg DFunLike.coe hfp.symm) lam
    have h0 : 0 ≤ uFix γ lam := by
      rw [hu_eq]
      refine mul_nonneg (by positivity [Real.pi_pos]) (MeasureTheory.integral_nonneg fun mu ↦ ?_)
      refine mul_nonneg (scatteringKernel_nonneg hγp.le _) ?_
      have hexp := Real.exp_pos (-beta * (mu ^ 2 - eta - clamp01 1 (uFix γ mu)))
      exact div_nonneg (Real.log_nonneg (by linarith)) hbeta.le
    have hle : uFix γ lam ≤ (1 / (Real.pi * γ)) * IL := by
      rw [hu_eq]
      let gu : ℝ → ℝ := fun mu ↦
        Real.log (1 + Real.exp (-beta * (mu ^ 2 - eta - clamp01 1 (uFix γ mu)))) / beta
      have hgu_cont : Continuous gu :=
        (Continuous.log (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul
          (((continuous_id.pow 2).sub continuous_const).sub
            (continuous_clamp01 1 (uFix γ).continuous)))))
          fun _ ↦ by dsimp; positivity).div_const beta
      have hgu_le : ∀ mu, |gu mu| ≤ Lbd mu := fun mu ↦ by
        have hexp := Real.exp_pos (-beta * (mu ^ 2 - eta - clamp01 1 (uFix γ mu)))
        rw [abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hbeta.le)]
        dsimp [gu, Lbd]
        have hle_exp :
            -beta * (mu ^ 2 - eta - clamp01 1 (uFix γ mu)) ≤ -beta * (mu ^ 2 - eta - 1) := by
          nlinarith [(clamp01_bounds zero_le_one (uFix γ mu)).2]
        exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
          (add_le_add_right (Real.exp_le_exp.mpr hle_exp) 1)) hbeta.le
      have hconv := (conv_scatteringKernel_continuous_and_bound hγp hL_int hgu_cont hgu_le).2.2 lam
      calc (1 / (2 * Real.pi)) * ∫ mu, scatteringKernel γ (lam - mu) * gu mu
          ≤ (1 / (2 * Real.pi)) * ((2 / γ) * IL) :=
            mul_le_mul_of_nonneg_left (le_of_abs_le hconv) (by positivity [Real.pi_pos])
        _ = (1 / (Real.pi * γ)) * IL := by field_simp [Real.pi_ne_zero, hγp.ne']
    have h1 : (1 / (Real.pi * γ)) * IL ≤ 1 := by
      have hIL_le : (1 / Real.pi) * IL ≤ γ :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hγ)
      rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hIL_le
      rw [div_mul_eq_mul_div, div_le_one (mul_pos Real.pi_pos hγp)]
      nlinarith
    exact ⟨h0, hle, hle.trans h1⟩
  have heps_YY : ∀ γ, γ₀ ≤ γ → yangYangEquation beta eta γ (eps γ) := by
    intro γ hγ
    rw [yangYangEquation_iff]
    intro lam
    have hγp : 0 < γ := hγ₀_pos.trans_le hγ
    have hfp : yyOp γ hγp (uFix γ) = uFix γ := by
      dsimp [uFix]
      simp only [hγ, ↓reduceDIte]
      exact (hyy_contract γ hγ).fixedPoint_isFixedPt.eq
    have hu_eq : uFix γ lam = yyOp γ hγp (uFix γ) lam :=
      congrFun (congrArg DFunLike.coe hfp.symm) lam
    have hclamp : ∀ mu, clamp01 1 (uFix γ mu) = uFix γ mu := fun mu ↦ by
      have hb := huFix_bounds γ hγ mu
      simp [clamp01, min_eq_right hb.2.2, max_eq_right hb.1]
    have hint_eq : (1 / (2 * Real.pi)) * ∫ mu, scatteringKernel γ (lam - mu) *
        (Real.log (1 + Real.exp (-beta * eps γ mu)) / beta) =
        (1 / (2 * Real.pi * beta)) * ∫ mu, scatteringKernel γ (lam - mu) *
          Real.log (1 + Real.exp (-beta * eps γ mu)) := by
      have hmul : (fun mu ↦ scatteringKernel γ (lam - mu) *
          (Real.log (1 + Real.exp (-beta * eps γ mu)) / beta)) =
          fun mu ↦ beta⁻¹ * (scatteringKernel γ (lam - mu) *
            Real.log (1 + Real.exp (-beta * eps γ mu))) := by
        ext mu; ring
      rw [hmul, MeasureTheory.integral_const_mul]
      field_simp [Real.pi_ne_zero, hbeta.ne']
    have hu_val : uFix γ lam = (1 / (2 * Real.pi * beta)) * ∫ mu,
        scatteringKernel γ (lam - mu) * Real.log (1 + Real.exp (-beta * eps γ mu)) := by
      rw [hu_eq]; simp only [yyOp, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      simp_rw [hclamp]
      exact hint_eq
    dsimp [eps]
    linarith [hu_val]
  let tbaOp : ∀ γ, γ₀ ≤ γ → (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ) := fun γ hγ v ↦
    have hγp : 0 < γ := hγ₀_pos.trans_le hγ
    let g : ℝ → ℝ := fun mu ↦ w mu * clamp01 (1 / Real.pi) (v mu)
    have hg_cont : Continuous g := hw_cont.mul (continuous_clamp01 (1 / Real.pi) v.continuous)
    have hg_le : ∀ mu, |g mu| ≤ (1 / Real.pi) * w mu := fun mu ↦ by
      have hcb := clamp01_bounds (by positivity [Real.pi_pos] : (0 : ℝ) ≤ 1 / Real.pi) (v mu)
      rw [abs_mul, abs_of_pos (hw_pos mu), abs_of_nonneg hcb.1]
      nlinarith [hw_pos mu]
    have hconv := conv_scatteringKernel_continuous_and_bound hγp (hw_int.const_mul (1 / Real.pi))
      hg_cont hg_le
    have hden_cont : Continuous
        (fun lam ↦ 2 * Real.pi * w lam * (1 + Real.exp (beta * eps γ lam))) :=
      (continuous_const.mul hw_cont).mul (continuous_const.add (Real.continuous_exp.comp
        (continuous_const.mul (((continuous_id.pow 2).sub continuous_const).sub
          (uFix γ).continuous))))
    have hden_ge : ∀ lam,
        2 * Real.pi ≤ 2 * Real.pi * w lam * (1 + Real.exp (beta * eps γ lam)) := by
      intro lam
      have h1 : 1 ≤ w lam * (1 + Real.exp (beta * eps γ lam)) := by
        have hb := (huFix_bounds γ hγ lam).2.2
        have hexp : Real.exp (beta * (lam ^ 2 - eta - 1)) ≤ Real.exp (beta * eps γ lam) :=
          Real.exp_le_exp.mpr (by dsimp [eps]; nlinarith [hbeta])
        dsimp [w]
        rw [inv_mul_eq_div, one_le_div (by positivity)]
        linarith
      nlinarith [Real.pi_pos]
    BoundedContinuousFunction.mkOfBound
      ⟨fun lam ↦ (1 + ∫ mu, scatteringKernel γ (lam - mu) * g mu) /
          (2 * Real.pi * w lam * (1 + Real.exp (beta * eps γ lam))),
        (continuous_const.add hconv.1).div hden_cont fun lam ↦ by
          linarith [Real.pi_pos, hden_ge lam]⟩
      (1 / Real.pi)
      fun x y ↦ by
        have hval_bounds : ∀ lam, 0 ≤ (1 + ∫ mu, scatteringKernel γ (lam - mu) * g mu) /
            (2 * Real.pi * w lam * (1 + Real.exp (beta * eps γ lam))) ∧
            (1 + ∫ mu, scatteringKernel γ (lam - mu) * g mu) /
              (2 * Real.pi * w lam * (1 + Real.exp (beta * eps γ lam))) ≤ 1 / Real.pi := by
          intro lam
          have hint0 : 0 ≤ ∫ mu, scatteringKernel γ (lam - mu) * g mu :=
            MeasureTheory.integral_nonneg fun mu ↦ mul_nonneg
              (scatteringKernel_nonneg hγp.le _)
              (mul_nonneg (hw_pos mu).le (clamp01_bounds (by positivity [Real.pi_pos]) (v mu)).1)
          have hint_le : ∫ mu, scatteringKernel γ (lam - mu) * g mu ≤ 1 := by
            have h1 := le_of_abs_le (hconv.2.2 lam)
            rw [MeasureTheory.integral_const_mul] at h1
            have h2 : (2 / Real.pi) * Iw ≤ γ :=
              (le_max_right _ _).trans ((le_max_right _ _).trans hγ)
            have h3 : (2 / γ) * ((1 / Real.pi) * Iw) ≤ 1 := by
              rw [show (2 / γ) * ((1 / Real.pi) * Iw) = ((2 / Real.pi) * Iw) / γ by ring,
                div_le_one hγp]
              exact h2
            exact h1.trans h3
          refine ⟨div_nonneg (by linarith) (by linarith [Real.pi_pos, hden_ge lam]), ?_⟩
          rw [div_le_iff₀ (by linarith [Real.pi_pos, hden_ge lam])]
          calc 1 + ∫ mu, scatteringKernel γ (lam - mu) * g mu ≤ 2 := by linarith
            _ = (1 / Real.pi) * (2 * Real.pi) := by field_simp [Real.pi_ne_zero]
            _ ≤ (1 / Real.pi) * (2 * Real.pi * w lam * (1 + Real.exp (beta * eps γ lam))) :=
                mul_le_mul_of_nonneg_left (hden_ge lam) (by positivity [Real.pi_pos])
        simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_sub_le_iff]
        constructor <;> linarith [hval_bounds x, hval_bounds y]
  have htba_contract : ∀ γ, (hγ : γ₀ ≤ γ) → ContractingWith (1 / 2 : ℝ≥0) (tbaOp γ hγ) := by
    intro γ hγ
    have hγp : 0 < γ := hγ₀_pos.trans_le hγ
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    rw [BoundedContinuousFunction.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
    intro lam
    let g₁ : ℝ → ℝ := fun mu ↦ w mu * clamp01 (1 / Real.pi) (v₁ mu)
    let g₂ : ℝ → ℝ := fun mu ↦ w mu * clamp01 (1 / Real.pi) (v₂ mu)
    have hg_cont : ∀ v : ℝ →ᵇ ℝ, Continuous (fun mu ↦ w mu * clamp01 (1 / Real.pi) (v mu)) :=
      fun v ↦ hw_cont.mul (continuous_clamp01 (1 / Real.pi) v.continuous)
    have hg_le : ∀ v : ℝ →ᵇ ℝ, ∀ mu, |w mu * clamp01 (1 / Real.pi) (v mu)| ≤ (1 / Real.pi) * w mu :=
      fun v mu ↦ by
        have hcb := clamp01_bounds (by positivity [Real.pi_pos] : (0 : ℝ) ≤ 1 / Real.pi) (v mu)
        rw [abs_mul, abs_of_pos (hw_pos mu), abs_of_nonneg hcb.1]
        nlinarith [hw_pos mu]
    have hI₁ : MeasureTheory.Integrable (fun mu ↦ scatteringKernel γ (lam - mu) * g₁ mu) :=
      (conv_scatteringKernel_continuous_and_bound hγp (hw_int.const_mul (1 / Real.pi))
        (hg_cont v₁) (hg_le v₁)).2.1 lam
    have hI₂ : MeasureTheory.Integrable (fun mu ↦ scatteringKernel γ (lam - mu) * g₂ mu) :=
      (conv_scatteringKernel_continuous_and_bound hγp (hw_int.const_mul (1 / Real.pi))
        (hg_cont v₂) (hg_le v₂)).2.1 lam
    have hden_ge : 2 * Real.pi ≤ 2 * Real.pi * w lam * (1 + Real.exp (beta * eps γ lam)) := by
      have h1 : 1 ≤ w lam * (1 + Real.exp (beta * eps γ lam)) := by
        have hb := (huFix_bounds γ hγ lam).2.2
        have hexp : Real.exp (beta * (lam ^ 2 - eta - 1)) ≤ Real.exp (beta * eps γ lam) :=
          Real.exp_le_exp.mpr (by dsimp [eps]; nlinarith [hbeta])
        dsimp [w]; rw [inv_mul_eq_div, one_le_div (by positivity)]; linarith
      nlinarith [Real.pi_pos]
    have hint_diff : |(∫ mu, scatteringKernel γ (lam - mu) * g₁ mu) -
        (∫ mu, scatteringKernel γ (lam - mu) * g₂ mu)| ≤ (2 / γ) * (dist v₁ v₂ * Iw) := by
      rw [← MeasureTheory.integral_sub hI₁ hI₂, ← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      calc ∫ mu, ‖scatteringKernel γ (lam - mu) * g₁ mu -
              scatteringKernel γ (lam - mu) * g₂ mu‖
          ≤ ∫ mu, ((2 / γ) * dist v₁ v₂) * w mu := by
            refine MeasureTheory.integral_mono_of_nonneg
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hw_int.const_mul ((2 / γ) * dist v₁ v₂)) (Eventually.of_forall fun mu ↦ ?_)
            have heq : scatteringKernel γ (lam - mu) * g₁ mu -
                scatteringKernel γ (lam - mu) * g₂ mu =
                scatteringKernel γ (lam - mu) * (w mu * (clamp01 (1 / Real.pi) (v₁ mu) -
                  clamp01 (1 / Real.pi) (v₂ mu))) := by dsimp [g₁, g₂]; ring
            dsimp only
            rw [heq, norm_mul, Real.norm_of_nonneg (scatteringKernel_nonneg hγp.le _),
              Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos mu)]
            have hc := (clamp01_lipschitz (1 / Real.pi) (v₁ mu) (v₂ mu)).trans
              ((Real.dist_eq _ _).symm.trans_le (BoundedContinuousFunction.dist_coe_le_dist mu))
            calc scatteringKernel γ (lam - mu) * (w mu * |clamp01 (1 / Real.pi) (v₁ mu) -
                  clamp01 (1 / Real.pi) (v₂ mu)|)
                ≤ (2 / γ) * (w mu * dist v₁ v₂) :=
                  mul_le_mul (scatteringKernel_le_two_div' hγp _)
                    (mul_le_mul_of_nonneg_left hc (hw_pos mu).le) (by positivity) (by positivity)
              _ = ((2 / γ) * dist v₁ v₂) * w mu := by ring
        _ = (2 / γ) * (dist v₁ v₂ * Iw) := by
            rw [MeasureTheory.integral_const_mul]; dsimp [Iw]; ring
    have hIw_γ : (1 / (Real.pi * γ)) * Iw ≤ 1 / 2 := by
      have h1 : (2 / Real.pi) * Iw ≤ γ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hγ)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity [Real.pi_pos])] at h1 ⊢
      nlinarith [Real.pi_pos]
    calc dist (tbaOp γ hγ v₁ lam) (tbaOp γ hγ v₂ lam)
        = |(∫ mu, scatteringKernel γ (lam - mu) * g₁ mu) -
            (∫ mu, scatteringKernel γ (lam - mu) * g₂ mu)| /
            (2 * Real.pi * w lam * (1 + Real.exp (beta * eps γ lam))) := by
            simp only [tbaOp, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
              Real.dist_eq]
            rw [← sub_div, add_sub_add_left_eq_sub, abs_div,
              abs_of_pos (show 0 < 2 * Real.pi * w lam * (1 + Real.exp (beta * eps γ lam)) by
                linarith [Real.pi_pos, hden_ge])]
      _ ≤ ((2 / γ) * (dist v₁ v₂ * Iw)) / (2 * Real.pi) :=
          div_le_div₀ (by positivity) hint_diff (by positivity [Real.pi_pos]) hden_ge
      _ = ((1 / (Real.pi * γ)) * Iw) * dist v₁ v₂ := by
          field_simp [Real.pi_ne_zero, hγp.ne']
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist v₁ v₂ :=
          mul_le_mul_of_nonneg_right hIw_γ dist_nonneg
  let vFix : ℝ → ℝ →ᵇ ℝ := fun γ ↦
    if hγ : γ₀ ≤ γ then (htba_contract γ hγ).fixedPoint (tbaOp γ hγ) else 0
  let rho : ℝ → ℝ → ℝ := fun γ lam ↦ w lam * vFix γ lam
  let rhoh : ℝ → ℝ → ℝ := fun γ lam ↦ Real.exp (beta * eps γ lam) * rho γ lam
  have hv_bounds : ∀ γ, γ₀ ≤ γ → ∀ lam,
      0 < vFix γ lam ∧ vFix γ lam ≤ 1 / Real.pi := by
    intro γ hγ lam
    have hγp : 0 < γ := hγ₀_pos.trans_le hγ
    have hfp : tbaOp γ hγ (vFix γ) = vFix γ := by
      dsimp [vFix]; simp only [hγ, ↓reduceDIte]
      exact (htba_contract γ hγ).fixedPoint_isFixedPt.eq
    have hv_eq : vFix γ lam = tbaOp γ hγ (vFix γ) lam :=
      congrFun (congrArg DFunLike.coe hfp.symm) lam
    rw [hv_eq]
    simp only [tbaOp, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    let g : ℝ → ℝ := fun mu ↦ w mu * clamp01 (1 / Real.pi) (vFix γ mu)
    have hg_cont : Continuous g :=
      hw_cont.mul (continuous_clamp01 (1 / Real.pi) (vFix γ).continuous)
    have hg_le : ∀ mu, |g mu| ≤ (1 / Real.pi) * w mu := fun mu ↦ by
      have hcb := clamp01_bounds (by positivity [Real.pi_pos] : (0 : ℝ) ≤ 1 / Real.pi) (vFix γ mu)
      rw [abs_mul, abs_of_pos (hw_pos mu), abs_of_nonneg hcb.1]
      nlinarith [hw_pos mu]
    have hconv := conv_scatteringKernel_continuous_and_bound hγp (hw_int.const_mul (1 / Real.pi))
      hg_cont hg_le
    have hint0 : 0 ≤ ∫ mu, scatteringKernel γ (lam - mu) * g mu :=
      MeasureTheory.integral_nonneg fun mu ↦ mul_nonneg (scatteringKernel_nonneg hγp.le _)
        (mul_nonneg (hw_pos mu).le (clamp01_bounds (by positivity [Real.pi_pos]) (vFix γ mu)).1)
    have hint_le : ∫ mu, scatteringKernel γ (lam - mu) * g mu ≤ 1 := by
      have h1 := le_of_abs_le (hconv.2.2 lam)
      rw [MeasureTheory.integral_const_mul] at h1
      have h2 : (2 / Real.pi) * Iw ≤ γ := (le_max_right _ _).trans ((le_max_right _ _).trans hγ)
      exact h1.trans (by
        rw [show (2 / γ) * ((1 / Real.pi) * Iw) = ((2 / Real.pi) * Iw) / γ by ring,
          div_le_one hγp]; exact h2)
    have hden_ge : 2 * Real.pi ≤ 2 * Real.pi * w lam * (1 + Real.exp (beta * eps γ lam)) := by
      have h1 : 1 ≤ w lam * (1 + Real.exp (beta * eps γ lam)) := by
        have hb := (huFix_bounds γ hγ lam).2.2
        have hexp : Real.exp (beta * (lam ^ 2 - eta - 1)) ≤ Real.exp (beta * eps γ lam) :=
          Real.exp_le_exp.mpr (by dsimp [eps]; nlinarith [hbeta])
        dsimp [w]; rw [inv_mul_eq_div, one_le_div (by positivity)]; linarith
      nlinarith [Real.pi_pos]
    refine ⟨div_pos (by linarith) (by linarith [Real.pi_pos, hden_ge]), ?_⟩
    rw [div_le_iff₀ (by linarith [Real.pi_pos, hden_ge])]
    calc 1 + ∫ mu, scatteringKernel γ (lam - mu) * g mu ≤ 2 := by linarith
      _ = (1 / Real.pi) * (2 * Real.pi) := by field_simp [Real.pi_ne_zero]
      _ ≤ (1 / Real.pi) * (2 * Real.pi * w lam * (1 + Real.exp (beta * eps γ lam))) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity [Real.pi_pos])
  have hrho_tba : ∀ γ, γ₀ ≤ γ → tbaDensityRel γ (rho γ) (rhoh γ) := by
    intro γ hγ
    rw [tbaDensityRel_iff]
    intro lam
    have hγp : 0 < γ := hγ₀_pos.trans_le hγ
    have hfp : tbaOp γ hγ (vFix γ) = vFix γ := by
      dsimp [vFix]; simp only [hγ, ↓reduceDIte]
      exact (htba_contract γ hγ).fixedPoint_isFixedPt.eq
    have hv_eq : vFix γ lam = tbaOp γ hγ (vFix γ) lam :=
      congrFun (congrArg DFunLike.coe hfp.symm) lam
    have hclamp : ∀ mu, w mu * clamp01 (1 / Real.pi) (vFix γ mu) = rho γ mu := fun mu ↦ by
      have hb := hv_bounds γ hγ mu
      dsimp [clamp01, rho]; rw [min_eq_right hb.2, max_eq_right hb.1.le]
    have hv_val : vFix γ lam = (1 + ∫ mu, scatteringKernel γ (lam - mu) * rho γ mu) /
        (2 * Real.pi * w lam * (1 + Real.exp (beta * eps γ lam))) := by
      rw [hv_eq]
      simp only [tbaOp, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      simp_rw [hclamp]
    have hrho_eq : 2 * Real.pi * rho γ lam * (1 + Real.exp (beta * eps γ lam)) =
        1 + ∫ mu, scatteringKernel γ (lam - mu) * rho γ mu := by
      dsimp [rho] at hv_val ⊢; rw [hv_val]
      have hden_ne : 2 * Real.pi * w lam * (1 + Real.exp (beta * eps γ lam)) ≠ 0 := by
        have := hw_pos lam; positivity [Real.pi_pos]
      field_simp [hden_ne, Real.pi_ne_zero, (hw_pos lam).ne']
    dsimp [rhoh]
    linarith [hrho_eq]
  refine ⟨γ₀, hγ₀_pos, eps, rho, rhoh, ?_, ?_, ?_⟩
  · intro γ hγ
    have heps_cont : Continuous (eps γ) :=
      ((continuous_id.pow 2).sub continuous_const).sub (uFix γ).continuous
    have hrho_cont : Continuous (rho γ) := hw_cont.mul (vFix γ).continuous
    have hrhoh_cont : Continuous (rhoh γ) :=
      (Real.continuous_exp.comp (continuous_const.mul heps_cont)).mul hrho_cont
    refine ⟨heps_YY γ hγ, hrho_tba γ hγ, heps_cont, hrho_cont, hrhoh_cont, fun lam ↦ ?_⟩
    have hvp := (hv_bounds γ hγ lam).1
    have hrp : 0 < rho γ lam := mul_pos (hw_pos lam) hvp
    have hrhp : 0 < rhoh γ lam := mul_pos (Real.exp_pos _) hrp
    refine ⟨hrp, hrhp, ?_⟩
    dsimp [rhoh]
    rw [mul_div_cancel_right₀ _ hrp.ne']
  · intro δ hδ
    have hlim_eps : Tendsto (fun γ : ℝ ↦ (1 / (Real.pi * γ)) * IL) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        (tendsto_const_nhds (x := IL / Real.pi)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have hlim_conv : Tendsto (fun γ : ℝ ↦ (2 / (Real.pi * γ)) * Iw) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        (tendsto_const_nhds (x := 2 * Iw / Real.pi)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have hδ_pos : 0 < δ / (2 * Real.pi * (1 + beta / (2 * Real.pi)) + 1) := by
      positivity [Real.pi_pos]
    let δ₀ : ℝ := min δ (δ / (2 * Real.pi + 2 * beta + 4))
    have hδ₀ : 0 < δ₀ := lt_min hδ (by positivity [Real.pi_pos])
    have hδ_rho : 0 < δ / (2 * Real.pi + 2) := by positivity [Real.pi_pos]
    filter_upwards [eventually_ge_atTop γ₀,
      hlim_eps.eventually (Iic_mem_nhds (lt_min hδ (by positivity : 0 < δ / (2 * beta + 2)))),
      hlim_conv.eventually (Iic_mem_nhds (lt_min (by positivity : 0 < δ / 4)
        (by positivity : 0 < δ * Real.pi / 2)))]
      with γ hγ hγ_eps hγ_conv lam
    have hγp : 0 < γ := hγ₀_pos.trans_le hγ
    have heps_bd : |eps γ lam - tonksGirardeauPseudoEnergy eta lam| ≤
        min δ (δ / (2 * beta + 2)) := by
      have h1 : |eps γ lam - tonksGirardeauPseudoEnergy eta lam| = uFix γ lam := by
        rw [tonksGirardeauPseudoEnergy_apply]
        dsimp [eps]
        rw [show lam ^ 2 - eta - uFix γ lam - (lam ^ 2 - eta) = -uFix γ lam by ring, abs_neg,
          abs_of_nonneg (huFix_bounds γ hγ lam).1]
      rw [h1]
      exact (huFix_bounds γ hγ lam).2.1.trans hγ_eps
    have heps_δ : |eps γ lam - tonksGirardeauPseudoEnergy eta lam| ≤ δ :=
      heps_bd.trans (min_le_left _ _)
    have hconv_rho_le : |∫ mu, scatteringKernel γ (lam - mu) * rho γ mu| ≤
        min (δ * Real.pi / 2) (δ / 4) := by
      have hle : |∫ mu, scatteringKernel γ (lam - mu) * rho γ mu| ≤
          (2 / γ) * ((1 / Real.pi) * Iw) := by
        rw [← Real.norm_eq_abs]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        calc ∫ mu, ‖scatteringKernel γ (lam - mu) * rho γ mu‖
            ≤ ∫ mu, ((2 / γ) * (1 / Real.pi)) * w mu := by
              refine MeasureTheory.integral_mono_of_nonneg
                (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (hw_int.const_mul ((2 / γ) * (1 / Real.pi))) (Eventually.of_forall fun mu ↦ ?_)
              have hr0 : 0 ≤ rho γ mu := mul_nonneg (hw_pos mu).le (hv_bounds γ hγ mu).1.le
              have hr_le : rho γ mu ≤ (1 / Real.pi) * w mu := by
                dsimp [rho]; rw [mul_comm]
                exact mul_le_mul_of_nonneg_right (hv_bounds γ hγ mu).2 (hw_pos mu).le
              dsimp only
              rw [norm_mul, Real.norm_of_nonneg (scatteringKernel_nonneg hγp.le _),
                Real.norm_of_nonneg hr0]
              calc scatteringKernel γ (lam - mu) * rho γ mu
                  ≤ (2 / γ) * ((1 / Real.pi) * w mu) :=
                    mul_le_mul (scatteringKernel_le_two_div' hγp _) hr_le hr0 (by positivity)
                _ = ((2 / γ) * (1 / Real.pi)) * w mu := by ring
          _ = (2 / γ) * ((1 / Real.pi) * Iw) := by
              rw [MeasureTheory.integral_const_mul]; dsimp [Iw]; ring
      have heq : (2 / γ) * ((1 / Real.pi) * Iw) = (2 / (Real.pi * γ)) * Iw := by ring
      rw [heq] at hle
      exact hle.trans (by rw [min_comm]; exact hγ_conv)
    have hrho_id : rho γ lam = (1 / (2 * Real.pi * (1 + Real.exp (beta * eps γ lam)))) *
        (1 + ∫ mu, scatteringKernel γ (lam - mu) * rho γ mu) := by
      have htba := (tbaDensityRel_iff γ (rho γ) (rhoh γ)).mp (hrho_tba γ hγ) lam
      dsimp [rhoh] at htba
      have hden_ne : 2 * Real.pi * (1 + Real.exp (beta * eps γ lam)) ≠ 0 := by
        positivity [Real.pi_pos]
      field_simp [hden_ne, Real.pi_ne_zero]
      linarith [htba]
    have hrho_δ : |rho γ lam - tonksGirardeauParticleDensity beta eta lam| ≤ δ / 2 := by
      let p₁ : ℝ := 1 / (2 * Real.pi * (1 + Real.exp (beta * eps γ lam)))
      let p₀ : ℝ := tonksGirardeauParticleDensity beta eta lam
      have hp₁_le : |p₁| ≤ 1 / (2 * Real.pi) := by
        have hpos : 0 < p₁ := by dsimp [p₁]; positivity [Real.pi_pos]
        rw [abs_of_pos hpos]; dsimp [p₁]
        exact one_div_le_one_div_of_le (by positivity [Real.pi_pos])
          (le_mul_of_one_le_right (by positivity [Real.pi_pos])
            (by linarith [Real.exp_pos (beta * eps γ lam)]))
      have hp_diff : |p₁ - p₀| ≤ (1 / (2 * Real.pi)) *
          (beta * |eps γ lam - tonksGirardeauPseudoEnergy eta lam|) := by
        dsimp [p₁, p₀]
        rw [tonksGirardeauParticleDensity_apply, tonksGirardeauPseudoEnergy_apply]
        have h1 : 1 / (2 * Real.pi * (1 + Real.exp (beta * eps γ lam))) -
            1 / (2 * Real.pi * (1 + Real.exp (beta * (lam ^ 2 - eta)))) =
            (1 / (2 * Real.pi)) * ((1 + Real.exp (beta * eps γ lam))⁻¹ -
              (1 + Real.exp (beta * (lam ^ 2 - eta)))⁻¹) := by
          have hne1 : 1 + Real.exp (beta * eps γ lam) ≠ 0 := by positivity
          have hne2 : 1 + Real.exp (beta * (lam ^ 2 - eta)) ≠ 0 := by positivity
          field_simp [Real.pi_ne_zero, hne1, hne2]
        rw [h1, abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity [Real.pi_pos])
        calc |(1 + Real.exp (beta * eps γ lam))⁻¹ - (1 + Real.exp (beta * (lam ^ 2 - eta)))⁻¹|
            ≤ |beta * eps γ lam - beta * (lam ^ 2 - eta)| := lipschitz_inv_one_add_exp _ _
          _ = beta * |eps γ lam - (lam ^ 2 - eta)| := by
              rw [← mul_sub, abs_mul, abs_of_pos hbeta]
      have hsplit : rho γ lam - p₀ =
          (p₁ - p₀) + p₁ * ∫ mu, scatteringKernel γ (lam - mu) * rho γ mu := by
        rw [hrho_id]; dsimp [p₁]; ring
      rw [hsplit]
      have hterm1 : |p₁ - p₀| ≤ δ / 4 := by
        have hb := heps_bd.trans (min_le_right _ _)
        calc |p₁ - p₀| ≤ (1 / (2 * Real.pi)) *
              (beta * |eps γ lam - tonksGirardeauPseudoEnergy eta lam|) := hp_diff
          _ ≤ (1 / (2 * Real.pi)) * (beta * (δ / (2 * beta + 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hbeta.le)
                (by positivity [Real.pi_pos])
          _ ≤ δ / 4 := by
              have hne : 2 * beta + 2 ≠ 0 := by positivity
              have heq1 : (1 / (2 * Real.pi)) * (beta * (δ / (2 * beta + 2))) =
                  δ * beta / (4 * Real.pi * (beta + 1)) := by
                field_simp [Real.pi_ne_zero, hne]; ring
              rw [heq1, div_le_div_iff₀ (by positivity [Real.pi_pos]) (by positivity)]
              have h2 : beta * 4 ≤ 4 * Real.pi * (beta + 1) := by nlinarith [Real.two_le_pi]
              calc δ * beta * 4 = δ * (beta * 4) := by ring
                _ ≤ δ * (4 * Real.pi * (beta + 1)) := mul_le_mul_of_nonneg_left h2 hδ.le
      have hterm2 : |p₁ * ∫ mu, scatteringKernel γ (lam - mu) * rho γ mu| ≤ δ / 4 := by
        rw [abs_mul]
        calc |p₁| * |∫ mu, scatteringKernel γ (lam - mu) * rho γ mu|
            ≤ (1 / (2 * Real.pi)) * (δ * Real.pi / 2) :=
              mul_le_mul hp₁_le (hconv_rho_le.trans (min_le_left _ _)) (abs_nonneg _)
                (by positivity [Real.pi_pos])
          _ = δ / 4 := by field_simp [Real.pi_ne_zero]; norm_num
      exact (abs_add_le _ _).trans (by linarith)
    have hrhoh_δ : |rhoh γ lam - tonksGirardeauHoleDensity beta eta lam| ≤ δ := by
      have ht1 := (tbaDensityRel_iff γ (rho γ) (rhoh γ)).mp (hrho_tba γ hγ) lam
      have ht0 := (tbaDensityRelWithKernel_iff _ _ _).mp
        (tonksGirardeau_tbaDensityRel beta eta) lam
      simp only [zero_mul, MeasureTheory.integral_zero, add_zero] at ht0
      have hdiff : rhoh γ lam - tonksGirardeauHoleDensity beta eta lam =
          -(rho γ lam - tonksGirardeauParticleDensity beta eta lam) +
            (1 / (2 * Real.pi)) * ∫ mu, scatteringKernel γ (lam - mu) * rho γ mu := by
        have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
        apply mul_left_cancel₀ h2pi_ne
        have h2pi : 2 * Real.pi * (rhoh γ lam - tonksGirardeauHoleDensity beta eta lam) =
            -(2 * Real.pi) * (rho γ lam - tonksGirardeauParticleDensity beta eta lam) +
              ∫ mu, scatteringKernel γ (lam - mu) * rho γ mu := by linarith [ht1, ht0]
        rw [h2pi]; field_simp [Real.pi_ne_zero]
      rw [hdiff]
      have hc2 : |(1 / (2 * Real.pi)) *
          ∫ mu, scatteringKernel γ (lam - mu) * rho γ mu| ≤ δ / 2 := by
        rw [abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
        calc (1 / (2 * Real.pi)) * |∫ mu, scatteringKernel γ (lam - mu) * rho γ mu|
            ≤ (1 / (2 * Real.pi)) * (δ * Real.pi / 2) :=
              mul_le_mul_of_nonneg_left (hconv_rho_le.trans (min_le_left _ _))
                (by positivity [Real.pi_pos])
          _ = δ / 4 := by field_simp [Real.pi_ne_zero]; ring
          _ ≤ δ / 2 := by linarith
      exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
    exact ⟨heps_δ, hrho_δ.trans (by linarith), hrhoh_δ⟩
  · simp_rw [totalParticleDensity_apply]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun lam ↦ (1 / Real.pi) * w lam) ?_ ?_ (hw_int.const_mul (1 / Real.pi)) ?_
    · filter_upwards [eventually_ge_atTop γ₀] with γ hγ
      exact (hw_cont.mul (vFix γ).continuous).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop γ₀] with γ hγ
      refine Eventually.of_forall fun lam ↦ ?_
      have h0 : 0 ≤ rho γ lam := mul_nonneg (hw_pos lam).le (hv_bounds γ hγ lam).1.le
      rw [Real.norm_of_nonneg h0]
      dsimp [rho]; rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hv_bounds γ hγ lam).2 (hw_pos lam).le
    · refine Eventually.of_forall fun lam ↦ ?_
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hlim_eps : Tendsto (fun γ : ℝ ↦ (1 / (Real.pi * γ)) * IL) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          (tendsto_const_nhds (x := IL / Real.pi)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
      have hlim_conv : Tendsto (fun γ : ℝ ↦ (2 / (Real.pi * γ)) * Iw) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          (tendsto_const_nhds (x := 2 * Iw / Real.pi)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
      have hδ' : 0 < δ / 2 := half_pos hδ
      have hev := (eventually_ge_atTop γ₀).and
        ((hlim_eps.eventually (Iic_mem_nhds (by positivity : 0 < δ / (4 * beta + 4)))).and
          (hlim_conv.eventually (Iic_mem_nhds (by positivity : 0 < δ * Real.pi / 2))))
      obtain ⟨Γ, hΓ⟩ := eventually_atTop.mp hev
      refine ⟨Γ, fun γ hγΓ ↦ ?_⟩
      rcases hΓ γ hγΓ with ⟨hγ, hγ_eps, hγ_conv⟩
      have hγp : 0 < γ := hγ₀_pos.trans_le hγ
      have heps_bd : |eps γ lam - tonksGirardeauPseudoEnergy eta lam| ≤ δ / (4 * beta + 4) := by
        have h1 : |eps γ lam - tonksGirardeauPseudoEnergy eta lam| = uFix γ lam := by
          rw [tonksGirardeauPseudoEnergy_apply]
          dsimp [eps]
          rw [show lam ^ 2 - eta - uFix γ lam - (lam ^ 2 - eta) = -uFix γ lam by ring, abs_neg,
            abs_of_nonneg (huFix_bounds γ hγ lam).1]
        rw [h1]; exact (huFix_bounds γ hγ lam).2.1.trans hγ_eps
      have hconv_le : |∫ mu, scatteringKernel γ (lam - mu) * rho γ mu| ≤ δ * Real.pi / 2 := by
        have hle : |∫ mu, scatteringKernel γ (lam - mu) * rho γ mu| ≤
            (2 / (Real.pi * γ)) * Iw := by
          rw [← Real.norm_eq_abs]
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          calc ∫ mu, ‖scatteringKernel γ (lam - mu) * rho γ mu‖
              ≤ ∫ mu, ((2 / γ) * (1 / Real.pi)) * w mu := by
                refine MeasureTheory.integral_mono_of_nonneg
                  (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (hw_int.const_mul ((2 / γ) * (1 / Real.pi))) (Eventually.of_forall fun mu ↦ ?_)
                have hr0 : 0 ≤ rho γ mu := mul_nonneg (hw_pos mu).le (hv_bounds γ hγ mu).1.le
                have hr_le : rho γ mu ≤ (1 / Real.pi) * w mu := by
                  dsimp [rho]; rw [mul_comm]
                  exact mul_le_mul_of_nonneg_right (hv_bounds γ hγ mu).2 (hw_pos mu).le
                dsimp only
                rw [norm_mul, Real.norm_of_nonneg (scatteringKernel_nonneg hγp.le _),
                  Real.norm_of_nonneg hr0]
                calc scatteringKernel γ (lam - mu) * rho γ mu
                    ≤ (2 / γ) * ((1 / Real.pi) * w mu) :=
                      mul_le_mul (scatteringKernel_le_two_div' hγp _) hr_le hr0 (by positivity)
                  _ = ((2 / γ) * (1 / Real.pi)) * w mu := by ring
            _ = (2 / (Real.pi * γ)) * Iw := by
                rw [MeasureTheory.integral_const_mul]; dsimp [Iw]; ring
        exact hle.trans hγ_conv
      have hrho_id : rho γ lam = (1 / (2 * Real.pi * (1 + Real.exp (beta * eps γ lam)))) *
          (1 + ∫ mu, scatteringKernel γ (lam - mu) * rho γ mu) := by
        have htba := (tbaDensityRel_iff γ (rho γ) (rhoh γ)).mp (hrho_tba γ hγ) lam
        dsimp [rhoh] at htba
        have hden_ne : 2 * Real.pi * (1 + Real.exp (beta * eps γ lam)) ≠ 0 := by
          positivity [Real.pi_pos]
        field_simp [hden_ne, Real.pi_ne_zero]; linarith [htba]
      let p₁ : ℝ := 1 / (2 * Real.pi * (1 + Real.exp (beta * eps γ lam)))
      let p₀ : ℝ := tonksGirardeauParticleDensity beta eta lam
      have hp₁_le : |p₁| ≤ 1 / (2 * Real.pi) := by
        rw [abs_of_pos (by dsimp [p₁]; positivity [Real.pi_pos])]; dsimp [p₁]
        exact one_div_le_one_div_of_le (by positivity [Real.pi_pos])
          (le_mul_of_one_le_right (by positivity [Real.pi_pos])
            (by linarith [Real.exp_pos (beta * eps γ lam)]))
      have hterm1 : |p₁ - p₀| ≤ δ / 4 := by
        dsimp [p₁, p₀]
        rw [tonksGirardeauParticleDensity_apply]
        rw [tonksGirardeauPseudoEnergy_apply] at heps_bd
        have h1 : 1 / (2 * Real.pi * (1 + Real.exp (beta * eps γ lam))) -
            1 / (2 * Real.pi * (1 + Real.exp (beta * (lam ^ 2 - eta)))) =
            (1 / (2 * Real.pi)) * ((1 + Real.exp (beta * eps γ lam))⁻¹ -
              (1 + Real.exp (beta * (lam ^ 2 - eta)))⁻¹) := by
          have hne1 : 1 + Real.exp (beta * eps γ lam) ≠ 0 := by positivity
          have hne2 : 1 + Real.exp (beta * (lam ^ 2 - eta)) ≠ 0 := by positivity
          field_simp [Real.pi_ne_zero, hne1, hne2]
        rw [h1, abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
        have hlip := lipschitz_inv_one_add_exp (beta * eps γ lam) (beta * (lam ^ 2 - eta))
        rw [← mul_sub, abs_mul, abs_of_pos hbeta] at hlip
        calc (1 / (2 * Real.pi)) * |(1 + Real.exp (beta * eps γ lam))⁻¹ -
              (1 + Real.exp (beta * (lam ^ 2 - eta)))⁻¹|
            ≤ (1 / (2 * Real.pi)) * (beta * (δ / (4 * beta + 4))) :=
              mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left heps_bd hbeta.le))
                (by positivity [Real.pi_pos])
          _ ≤ δ / 4 := by
              have hne : 4 * beta + 4 ≠ 0 := by positivity
              have heq1 : (1 / (2 * Real.pi)) * (beta * (δ / (4 * beta + 4))) =
                  δ * beta / (8 * Real.pi * (beta + 1)) := by
                field_simp [Real.pi_ne_zero, hne]; ring
              rw [heq1, div_le_div_iff₀ (by positivity [Real.pi_pos]) (by positivity)]
              have h2 : beta * 4 ≤ 8 * Real.pi * (beta + 1) := by nlinarith [Real.two_le_pi]
              calc δ * beta * 4 = δ * (beta * 4) := by ring
                _ ≤ δ * (8 * Real.pi * (beta + 1)) := mul_le_mul_of_nonneg_left h2 hδ.le
      have hterm2 : |p₁ * ∫ mu, scatteringKernel γ (lam - mu) * rho γ mu| ≤ δ / 4 := by
        rw [abs_mul]
        calc |p₁| * |∫ mu, scatteringKernel γ (lam - mu) * rho γ mu|
            ≤ (1 / (2 * Real.pi)) * (δ * Real.pi / 2) :=
              mul_le_mul hp₁_le hconv_le (abs_nonneg _) (by positivity [Real.pi_pos])
          _ = δ / 4 := by field_simp [Real.pi_ne_zero]; norm_num
      rw [Real.dist_eq]
      have hsplit : rho γ lam - p₀ =
          (p₁ - p₀) + p₁ * ∫ mu, scatteringKernel γ (lam - mu) * rho γ mu := by
        rw [hrho_id]; dsimp [p₁]; ring
      rw [hsplit]
      calc |(p₁ - p₀) + p₁ * ∫ mu, scatteringKernel γ (lam - mu) * rho γ mu|
          ≤ |p₁ - p₀| + |p₁ * ∫ mu, scatteringKernel γ (lam - mu) * rho γ mu| := abs_add_le _ _
        _ ≤ δ / 4 + δ / 4 := add_le_add hterm1 hterm2
        _ < δ := by linarith

end Papers.arxiv_2410_20929

end
