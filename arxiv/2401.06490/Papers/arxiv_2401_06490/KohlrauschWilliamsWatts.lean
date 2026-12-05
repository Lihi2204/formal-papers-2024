module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anis Allagui, Ahmed Elwakil, "Generalized
   Distribution Function of Relaxation Times with the Davidson-Cole Model as a Kernel",
   arXiv:2401.06490 (v1), https://arxiv.org/abs/2401.06490v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FoxWright.FoxH
public import Papers.arxiv_2401_06490.FoxHLaplace
public import Papers.arxiv_2401_06490.IteratedLaplace

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.MellinTransform.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Kohlrausch–Williams–Watts Model, Fox $H$-Function Forms & Generalized DFRT

Formalizes Section 3.4 (Eqs. (46)–(53), `man-v0.tex:498-579`) of Allagui and Elwakil
(`arXiv:2401.06490v1`) on the Kohlrausch–Williams–Watts (KWW) stretched exponential relaxation
model using standard Lean axioms:
1. **KWW time-domain relaxation, response, and Laplace identities (Eqs. (46)–(51))**:
   stretched-exponential relaxation `kwwRelaxation`, time-domain response `kwwResponse`,
   normalized Laplace impedance `kwwNormalized`, integration-by-parts identity
   $\mathcal{L}[\rho_\kappa](s) = (1 - Q_\kappa(s))/s$ with Lerch uniqueness characterizations,
   the $H^{1,0}_{0,1}$ exponential identity $e^{-x} = H^{1,0}_{0,1}[x \mid -; (0,1)]$, and the
   two $H^{1,1}_{1,1}$ representations of $Q_\kappa(s)$ (Eqs. (49) and (51)).
2. **KWW generalized DFRT, $H^{1,1}_{2,2} \to H^{1,0}_{1,1}$ reduction & verification
   (Eqs. (52)–(53))**: kernel cancellation reducing $H^{1,1}_{2,2}$ to `Real.foxH1110`
   (`kwwDfrt22_eq_kwwDfrt`), inner and iterated Laplace transform verification
   (`realLaplaceTransform_dualDistribution_kwwDfrt`, `iteratedLaplace_kwwDfrt_eq`), and direct
   Mellin–Parseval verification of the generalized DFRT integral (`genDfrtTransform_kwwDfrt`).

## Main declarations

- `Papers.arxiv_2401_06490.kwwRelaxation`, `kwwResponse`, `kwwNormalized`, `kwwDfrt`, `kwwDfrt22`
- `Papers.arxiv_2401_06490.hasDerivAt_kwwRelaxation`, `realLaplaceTransform_kwwRelaxation`,
  `eqOn_kwwRelaxation_of_realLaplaceTransform_eq`,
  `one_sub_eqOn_kwwRelaxation_of_realLaplaceTransform_eq`
- `Papers.arxiv_2401_06490.exp_neg_eq_foxHReal_zero_one`, `kwwRelaxation_eq_foxHReal`,
  `kwwNormalized_eq_one_sub_foxH11`, `kwwNormalized_eq_foxH11`
- `Papers.arxiv_2401_06490.kwwDfrt22_eq_kwwDfrt`,
  `realLaplaceTransform_dualDistribution_kwwDfrt`, `iteratedLaplace_kwwDfrt_eq`,
  `integrableOn_kwwDfrt_div`, `genDfrtTransform_kwwDfrt`, `debyeDfrtNormalized_kwwDfrt`

## Source correspondence

- `man-v0.tex`: Section 3.4, Eqs. (46)–(53)
  (`eq:stretchExp`, `eq:fott`, `eq:qofskappa`, `eq:gkappa`, `man-v0.tex:498-579`).

## Formalization Notes

- Eq. (46) (`man-v0.tex:503`) states $0 < \kappa \le 1$, whereas the $H^{1,0}_{1,1}$ DFRT formula
  Eq. (53) (`man-v0.tex:559-567`) requires $0 < \kappa < 1$ so that $A_1 = \kappa < 1 = B_1$
  (at $\kappa = 1$, $\rho_1$ is the single-time-constant Debye relaxation).
- In Fig. 5 (`man-v0.tex:576`), the caption prints $\tau_\nu = 1$ (for $\tau_\kappa = 1$,
  matching `man-v0.tex:570`) and the panel axis label prints $g_\nu(\tau)$ (for $g_\kappa(\tau)$).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2401_06490

/-! ### 1. KWW Relaxation, Response, Laplace Identities & $H^{1,0}_{0,1}, H^{1,1}_{1,1}$ Forms -/

/-- Kohlrausch–Williams–Watts (KWW) stretched exponential relaxation function
$\rho_\kappa(t) = e^{-(t/\tau_\kappa)^\kappa}$, Eq. (46) (`eq:stretchExp`). -/
def kwwRelaxation (τκ κ t : ℝ) : ℝ :=
  Real.exp (-((t / τκ) ^ κ))

lemma kwwRelaxation_def (τκ κ : ℝ) :
    kwwRelaxation τκ κ = fun t ↦ Real.exp (-((t / τκ) ^ κ)) := by rfl

@[simp]
lemma kwwRelaxation_apply (τκ κ t : ℝ) :
    kwwRelaxation τκ κ t = Real.exp (-((t / τκ) ^ κ)) := by rfl

/-- KWW time-domain step-current response function
$z_\kappa(t) = -d\rho_\kappa(t)/dt = (\kappa / \tau_\kappa)(t / \tau_\kappa)^{\kappa - 1}
e^{-(t / \tau_\kappa)^\kappa}$, Eq. (50). -/
def kwwResponse (τκ κ t : ℝ) : ℝ :=
  (κ / τκ) * (t / τκ) ^ (κ - 1) * Real.exp (-((t / τκ) ^ κ))

lemma kwwResponse_def (τκ κ : ℝ) :
    kwwResponse τκ κ =
      fun t ↦ (κ / τκ) * (t / τκ) ^ (κ - 1) * Real.exp (-((t / τκ) ^ κ)) := by rfl

@[simp]
lemma kwwResponse_apply (τκ κ t : ℝ) :
    kwwResponse τκ κ t = (κ / τκ) * (t / τκ) ^ (κ - 1) * Real.exp (-((t / τκ) ^ κ)) := by rfl

/-- Normalized frequency-domain KWW impedance function
$Q_\kappa(s) = \mathcal{L}[z_\kappa](s)$ (`man-v0.tex:506, 539`). -/
def kwwNormalized (τκ κ s : ℝ) : ℝ :=
  LaplaceTransform.realLaplaceTransform (kwwResponse τκ κ) s

lemma kwwNormalized_def (τκ κ : ℝ) :
    kwwNormalized τκ κ = LaplaceTransform.realLaplaceTransform (kwwResponse τκ κ) := by rfl

@[simp]
lemma kwwNormalized_apply (τκ κ s : ℝ) :
    kwwNormalized τκ κ s = LaplaceTransform.realLaplaceTransform (kwwResponse τκ κ) s := by rfl

/-- At $t = 0$, the stretched exponential relaxation equals $1$ whenever $\kappa > 0$. -/
theorem kwwRelaxation_zero {τκ κ : ℝ} (hκ : 0 < κ) : kwwRelaxation τκ κ 0 = 1 := by
  simp [kwwRelaxation_apply, Real.zero_rpow hκ.ne']

/-- Continuity of `kwwRelaxation τκ κ` on $\mathbb{R}$ (and in particular at $0^+$) for
$\kappa > 0$. -/
theorem continuous_kwwRelaxation (τκ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Continuous (kwwRelaxation τκ κ) :=
  Real.continuous_exp.comp
    ((Continuous.rpow_const (continuous_id.div_const τκ) fun _ ↦ Or.inr hκ.le).neg)

/-- Time-domain derivative identity Eq. (50):
$d\rho_\kappa(t)/dt = -z_\kappa(t)$ for $\tau_\kappa > 0$ and $t > 0$ (for all
$\kappa \in \mathbb{R}$, in particular $\kappa > 0$). -/
theorem hasDerivAt_kwwRelaxation {τκ κ t : ℝ} (hτ : 0 < τκ) (ht : 0 < t) :
    HasDerivAt (kwwRelaxation τκ κ) (-kwwResponse τκ κ t) t := by
  rw [kwwRelaxation_def]
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / τκ) (1 / τκ) t := (hasDerivAt_id' t).div_const τκ
  have hpow := (Real.hasDerivAt_rpow_const (p := κ) (Or.inl (div_pos ht hτ).ne')).comp t hdiv
  have hexp := (Real.hasDerivAt_exp (-((t / τκ) ^ κ))).comp t hpow.neg
  refine hexp.congr_deriv ?_
  rw [kwwResponse_apply]
  ring

/-- Exponential-weighted integrability of `kwwRelaxation τκ κ` on $(0, \infty)$ for
$\tau_\kappa > 0$, $\kappa > 0$, and $s > 0$. -/
theorem integrableOn_exp_neg_mul_kwwRelaxation {τκ κ s : ℝ} (hτ : 0 < τκ) (hκ : 0 < κ)
    (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * kwwRelaxation τκ κ t) (Ioi 0) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-s * t) * kwwRelaxation τκ κ t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_kwwRelaxation τκ hκ)
  refine (exp_neg_integrableOn_Ioi 0 hs).mono' (hcont.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := ht
  have hle : kwwRelaxation τκ κ t ≤ 1 := by
    rw [kwwRelaxation_apply, Real.exp_le_one_iff, neg_nonpos]
    exact Real.rpow_nonneg (div_nonneg ht0.le hτ.le) κ
  have hnn : 0 ≤ Real.exp (-s * t) * kwwRelaxation τκ κ t :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hle

private lemma hasDerivAt_exp_neg_mul_kwwRelaxation {τκ κ s t : ℝ} (hτ : 0 < τκ) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-s * x) * kwwRelaxation τκ κ x)
      (-s * Real.exp (-s * t) * kwwRelaxation τκ κ t -
        Real.exp (-s * t) * kwwResponse τκ κ t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-s * x)) (Real.exp (-s * t) * (-s * 1)) t :=
    (Real.hasDerivAt_exp (-s * t)).comp t ((hasDerivAt_id' t).const_mul (-s))
  have h2 := hasDerivAt_kwwRelaxation (κ := κ) hτ ht
  refine (h1.mul h2).congr_deriv ?_
  ring

private lemma tendsto_exp_neg_mul_kwwRelaxation_atTop {τκ κ s : ℝ} (hτ : 0 < τκ) (hs : 0 < s) :
    Tendsto (fun t : ℝ ↦ Real.exp (-s * t) * kwwRelaxation τκ κ t) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-s * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hle : kwwRelaxation τκ κ t ≤ 1 := by
    rw [kwwRelaxation_apply, Real.exp_le_one_iff, neg_nonpos]
    exact Real.rpow_nonneg (div_nonneg ht hτ.le) κ
  exact mul_le_of_le_one_right (Real.exp_pos _).le hle

/-- Exponential-weighted integrability of `kwwResponse τκ κ` on $(0, \infty)$ for
$\tau_\kappa > 0$, $\kappa > 0$, and $s > 0$. -/
theorem integrableOn_exp_neg_mul_kwwResponse {τκ κ s : ℝ} (hτ : 0 < τκ) (hκ : 0 < κ)
    (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * kwwResponse τκ κ t) (Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * kwwRelaxation τκ κ t
  let g' : ℝ → ℝ := fun t ↦
    -s * Real.exp (-s * t) * kwwRelaxation τκ κ t - Real.exp (-s * t) * kwwResponse τκ κ t
  have hcont : ContinuousWithinAt g (Ici 0) 0 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_kwwRelaxation τκ hκ)).continuousWithinAt
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦
    hasDerivAt_exp_neg_mul_kwwRelaxation hτ ht
  have hg'neg : ∀ t ∈ Ioi (0 : ℝ), g' t ≤ 0 := fun t ht ↦ by
    have ht0 : 0 < t := ht
    have hresp : 0 ≤ kwwResponse τκ κ t := by
      rw [kwwResponse_apply]
      exact mul_nonneg (mul_nonneg (div_pos hκ hτ).le (Real.rpow_nonneg (div_pos ht0 hτ).le _))
        (Real.exp_pos _).le
    have h1 : 0 ≤ s * Real.exp (-s * t) * kwwRelaxation τκ κ t :=
      mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le) (Real.exp_pos _).le
    have h2 : 0 ≤ Real.exp (-s * t) * kwwResponse τκ κ t :=
      mul_nonneg (Real.exp_pos _).le hresp
    dsimp only [g']
    linarith
  have hg'int : IntegrableOn g' (Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonpos hcont hderiv hg'neg
      (tendsto_exp_neg_mul_kwwRelaxation_atTop hτ hs)
  have hrelax_int : IntegrableOn (fun t : ℝ ↦ (-s) * g t) (Ioi 0) :=
    (integrableOn_exp_neg_mul_kwwRelaxation hτ hκ hs).const_mul (-s)
  refine (hrelax_int.sub hg'int).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.sub_apply, g, g']
  ring

/-- Integration-by-parts Laplace relation Eq. (47) (`eq:fott`, `man-v0.tex:508`):
$\mathcal{L}[\rho_\kappa](s) = (1 - Q_\kappa(s)) / s$ for $\tau_\kappa > 0$, $\kappa > 0$,
and $s > 0$. -/
theorem realLaplaceTransform_kwwRelaxation {τκ κ s : ℝ} (hτ : 0 < τκ) (hκ : 0 < κ) (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (kwwRelaxation τκ κ) s =
      (1 - kwwNormalized τκ κ s) / s := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * kwwRelaxation τκ κ t
  let g' : ℝ → ℝ := fun t ↦
    -s * Real.exp (-s * t) * kwwRelaxation τκ κ t - Real.exp (-s * t) * kwwResponse τκ κ t
  have hcont : ContinuousWithinAt g (Ici 0) 0 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_kwwRelaxation τκ hκ)).continuousWithinAt
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦
    hasDerivAt_exp_neg_mul_kwwRelaxation hτ ht
  have hrelax_int := integrableOn_exp_neg_mul_kwwRelaxation hτ hκ hs
  have hresp_int := integrableOn_exp_neg_mul_kwwResponse hτ hκ hs
  have hg'int : IntegrableOn g' (Ioi 0) := by
    have hcm : IntegrableOn (fun t : ℝ ↦ (-s) * g t) (Ioi 0) := hrelax_int.const_mul (-s)
    refine (hcm.sub hresp_int).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply, g, g']
    ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hg'int
    (tendsto_exp_neg_mul_kwwRelaxation_atTop hτ hs)
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    rw [mul_zero, Real.exp_zero, one_mul, kwwRelaxation_zero hκ]
  have hsplit : (∫ t in Ioi (0 : ℝ), g' t) =
      (-s) * LaplaceTransform.realLaplaceTransform (kwwRelaxation τκ κ) s -
        kwwNormalized τκ κ s := by
    have heq : (fun t : ℝ ↦ g' t) =
        fun t : ℝ ↦ (-s) * (Real.exp (-s * t) * kwwRelaxation τκ κ t) -
          Real.exp (-s * t) * kwwResponse τκ κ t := by
      ext t; dsimp only [g']; ring
    rw [heq, integral_sub (hrelax_int.const_mul (-s)) hresp_int, integral_const_mul,
      ← LaplaceTransform.realLaplaceTransform_def, ← LaplaceTransform.realLaplaceTransform_def,
      kwwNormalized_apply]
  rw [hg0, zero_sub] at hftc
  rw [hsplit] at hftc
  exact eq_div_of_mul_eq hs.ne' (by linarith)

/-- Lerch uniqueness characterization for Eq. (47) (`eq:fott`): any function continuous on
$(0, \infty)$ whose Laplace transform equals $(1 - Q_\kappa(s)) / s$ for all $s \ge s_0 > 0$
agrees with $\rho_\kappa(t)$ on $(0, \infty)$. -/
theorem eqOn_kwwRelaxation_of_realLaplaceTransform_eq {τκ κ s₀ : ℝ} {f : ℝ → ℝ}
    (hτ : 0 < τκ) (hκ : 0 < κ) (hs₀ : 0 < s₀) (hf_cont : ContinuousOn f (Ioi 0))
    (hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t)) * f t) (Ioi 0))
    (hlap : ∀ s : ℝ, s₀ ≤ s →
      LaplaceTransform.realLaplaceTransform f s = (1 - kwwNormalized τκ κ s) / s) :
    EqOn f (kwwRelaxation τκ κ) (Ioi 0) := by
  have hrelax_cont : ContinuousOn (kwwRelaxation τκ κ) (Ioi 0) :=
    (continuous_kwwRelaxation τκ hκ).continuousOn
  have hrelax_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t)) * kwwRelaxation τκ κ t)
      (Ioi 0) := by
    refine (integrableOn_exp_neg_mul_kwwRelaxation hτ hκ hs₀).congr_fun
      (fun t _ ↦ by ring_nf) measurableSet_Ioi
  refine eq_of_laplace_eq_of_continuousOn hf_cont hrelax_cont hf_int hrelax_int fun s hs ↦ ?_
  have hs_pos : 0 < s := lt_of_lt_of_le hs₀ hs
  have heq_f : (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * f t) =
      LaplaceTransform.realLaplaceTransform f s := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
  have heq_r : (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * kwwRelaxation τκ κ t) =
      LaplaceTransform.realLaplaceTransform (kwwRelaxation τκ κ) s := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
  rw [heq_f, heq_r, hlap s hs, realLaplaceTransform_kwwRelaxation hτ hκ hs_pos]

/-- Companion Lerch uniqueness form of Eq. (47) (`eq:fott`): if
$\mathcal{L}[g](s) = Q_\kappa(s) / s$ for all $s \ge s_0 > 0$, then
$\rho_\kappa(t) = 1 - g(t)$ on $(0, \infty)$. -/
theorem one_sub_eqOn_kwwRelaxation_of_realLaplaceTransform_eq {τκ κ s₀ : ℝ} {g : ℝ → ℝ}
    (hτ : 0 < τκ) (hκ : 0 < κ) (hs₀ : 0 < s₀) (hg_cont : ContinuousOn g (Ioi 0))
    (hg_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t)) * g t) (Ioi 0))
    (hlap : ∀ s : ℝ, s₀ ≤ s →
      LaplaceTransform.realLaplaceTransform g s = kwwNormalized τκ κ s / s) :
    EqOn (fun t : ℝ ↦ 1 - g t) (kwwRelaxation τκ κ) (Ioi 0) := by
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t))) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hs₀).congr_fun (fun t _ ↦ by ring_nf) measurableSet_Ioi
  refine eqOn_kwwRelaxation_of_realLaplaceTransform_eq hτ hκ hs₀ (continuousOn_const.sub hg_cont)
    ((hexp_int.sub hg_int).congr_fun (fun t _ ↦ by dsimp only [Pi.sub_apply]; ring)
      measurableSet_Ioi)
    fun s hs ↦ ?_
  have hs_pos : 0 < s := lt_of_lt_of_le hs₀ hs
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hs_pos
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * g t) (Ioi 0) := by
    have hle := integrableOn_exp_neg_mul_of_le hg_int hs
    exact hle.congr_fun (fun t _ ↦ by ring_nf) measurableSet_Ioi
  have hone : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t)) = s⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs_pos) 0, mul_zero, Real.exp_zero, div_neg,
      neg_div, neg_neg, one_div]
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hsub : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (1 - g t)) =
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t)) -
        LaplaceTransform.realLaplaceTransform g s := by
    rw [LaplaceTransform.realLaplaceTransform_def, ← integral_sub hint1 hint2]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [hsub, hone, hlap s hs, ← one_div, sub_div]

private lemma foxHStripValid_zero_one {b : ℝ} (hb : 0 < b) :
    FoxHStripValid 1 0 [] [(0, 1)] 0 b := by
  rw [foxHStripValid_iff]
  refine ⟨hb, fun _ hp ↦ (List.not_mem_nil hp).elim, ?_, ?_,
    fun _ hp ↦ (List.not_mem_nil hp).elim⟩
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq; norm_num
  · intro q hq σ hσ
    simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hq
    subst hq; simpa using hσ

/-- Exponential Fox $H$-function identity Eq. (48) (`man-v0.tex:514-520`):
$e^{-x} = H^{1,0}_{0,1}[x \mid -; (0, 1)]$ for $c > 0$ and $x > 0$. -/
theorem exp_neg_eq_foxHReal_zero_one {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Real.exp (-x) = foxHReal 1 0 c [] [(0, 1)] x := by
  have hv := foxHStripValid_zero_one (b := c + 1) (by linarith)
  have hΔ : 0 < foxHDeltaStar 1 0 [] [(0, 1)] := by rw [foxHDeltaStar_def]; simp
  have hc_mem : c ∈ Ioo (0 : ℝ) (c + 1) := ⟨hc, lt_add_one c⟩
  have ha_re : ∀ p ∈ ([] : List (ℂ × ℝ)), p.1.im = 0 := fun _ hp ↦ (List.not_mem_nil hp).elim
  have hb_re : ∀ p ∈ ([(0, 1)] : List (ℂ × ℝ)), p.1.im = 0 := fun p hp ↦ by
    simp only [List.mem_singleton] at hp; subst hp; simp
  have hexp_conv : MellinConvergent (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (c : ℂ) := by
    have hG : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (c - 1)) (Ioi 0) :=
      Real.GammaIntegral_convergent hc
    refine IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp hG)
      (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    simp only [Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_cpow ht0.le, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring
  have hfox_hm := hasMellin_foxHReal hv hΔ hc_mem ha_re hb_re (s := (c : ℂ)) hc (lt_add_one c)
  have hfox_cont : ContinuousOn (fun t : ℝ ↦ (foxHReal 1 0 c [] [(0, 1)] t : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_foxHReal (verticalIntegrable_foxHKernelGeneral hv hΔ hc_mem))
  have hexp_cont : ContinuousOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (Ioi 0) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hm_eq : ∀ y : ℝ,
      mellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) ((c : ℂ) + (y : ℂ) * I) =
        mellin (fun t : ℝ ↦ (foxHReal 1 0 c [] [(0, 1)] t : ℂ)) ((c : ℂ) + (y : ℂ) * I) := by
    intro y
    have hy_re : (((c : ℂ) + (y : ℂ) * I)).re = c := by simp
    have hy_pos : 0 < (((c : ℂ) + (y : ℂ) * I)).re := by simp [hy_re, hc]
    have h1 : mellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) ((c : ℂ) + (y : ℂ) * I) =
        Complex.Gamma ((c : ℂ) + (y : ℂ) * I) := by
      rw [Complex.Gamma_eq_integral hy_pos, Complex.GammaIntegral, mellin]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [smul_eq_mul, mul_comm]
    have h2 := (hasMellin_foxHReal hv hΔ hc_mem ha_re hb_re
      (s := (c : ℂ) + (y : ℂ) * I) (by simp [hy_re, hc])
      (by simp [hy_re])).2
    have hker : foxHKernelGeneral 1 0 [] [(0, 1)] ((c : ℂ) + (y : ℂ) * I) =
        Complex.Gamma ((c : ℂ) + (y : ℂ) * I) := by
      simp [foxHKernelGeneral_apply]
    rw [h1, h2, hker]
  have heq := MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq hexp_conv hfox_hm.1
    hexp_cont hfox_cont hm_eq hx
  exact Complex.ofReal_injective heq

/-- Fox $H^{1,0}_{0,1}$ representation of the KWW relaxation function Eq. (48)
(`man-v0.tex:514-520`):
$\rho_\kappa(t) = H^{1,0}_{0,1}[(t/\tau_\kappa)^\kappa \mid -; (0, 1)]$ for $c > 0$ and $t > 0$. -/
theorem kwwRelaxation_eq_foxHReal {τκ κ c t : ℝ} (hτ : 0 < τκ) (hc : 0 < c) (ht : 0 < t) :
    kwwRelaxation τκ κ t = foxHReal 1 0 c [] [(0, 1)] ((t / τκ) ^ κ) := by
  rw [kwwRelaxation_apply]
  exact exp_neg_eq_foxHReal_zero_one hc (Real.rpow_pos_of_pos (div_pos ht hτ) κ)

/-- First Fox $H^{1,1}_{1,1}$ representation of $Q_\kappa(s)$, Eq. (49) (`man-v0.tex:524-530`):
$Q_\kappa(s) = 1 - H^{1,1}_{1,1}[(s \tau_\kappa)^\kappa \mid (1, 1); (1, \kappa)]$ for
$\tau_\kappa > 0$, $\kappa > 0$ (in particular $0 < \kappa \le 1$), $s > 0$, and
$c \in (-\kappa^{-1}, 0)$. -/
theorem kwwNormalized_eq_one_sub_foxH11 {τκ κ s c : ℝ} (hτ : 0 < τκ) (hκ0 : 0 < κ)
    (hs : 0 < s) (hc : c ∈ Ioo (-κ⁻¹) 0) :
    kwwNormalized τκ κ s = 1 - foxHReal 1 1 c [(1, 1)] [(1, κ)] ((s * τκ) ^ κ) := by
  have hmc_pos : 0 < -c := neg_pos.mpr hc.2
  have hmc_lt : κ * (-c) < 1 := by
    have h1 : -c < κ⁻¹ := neg_lt.mp hc.1
    have h2 := mul_lt_mul_of_pos_left h1 hκ0
    rwa [mul_inv_cancel₀ hκ0.ne'] at h2
  have hv := foxHStripValid_zero_one (b := -c + 1) (by linarith)
  have hΔ : 0 < foxHDeltaStar 1 0 [] [(0, 1)] := by rw [foxHDeltaStar_def]; simp
  have hvert : Complex.VerticalIntegrable (foxHKernelGeneral 1 0 [] [(0, 1)]) (-c) :=
    verticalIntegrable_foxHKernelGeneral hv hΔ ⟨hmc_pos, lt_add_one (-c)⟩
  have ha_re : ∀ p ∈ ([] : List (ℂ × ℝ)), p.1.im = 0 := fun _ hp ↦ (List.not_mem_nil hp).elim
  have hb_re : ∀ p ∈ ([(0, 1)] : List (ℂ × ℝ)), p.1.im = 0 := fun p hp ↦ by
    simp only [List.mem_singleton] at hp; subst hp; simp
  have hlt := realLaplaceTransform_rpow_mul_foxHReal (m := 1) (n := 0) (aParams := [])
    (bParams := [(0, 1)]) (c := -c) (ρ := 1) (σ := κ) (a := τκ ^ (-κ)) (u := s)
    (Real.rpow_pos_of_pos hτ _) hs hmc_lt ha_re hb_re hvert
  have hcongr : LaplaceTransform.realLaplaceTransform (kwwRelaxation τκ κ) s =
      LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) *
          foxHReal 1 0 (-c) [] [(0, 1)] (τκ ^ (-κ) * t ^ κ)) s := by
    simp only [LaplaceTransform.realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have harg : (t / τκ) ^ κ = τκ ^ (-κ) * t ^ κ := by
      rw [div_eq_mul_inv, Real.mul_rpow ht0.le (inv_nonneg.mpr hτ.le), Real.inv_rpow hτ.le,
        ← Real.rpow_neg hτ.le, mul_comm]
    rw [kwwRelaxation_eq_foxHReal hτ hmc_pos ht0, sub_self, Real.rpow_zero, one_mul, harg]
  have hL : LaplaceTransform.realLaplaceTransform (kwwRelaxation τκ κ) s =
      s⁻¹ * foxHReal 1 1 c [(1, 1)] [(1, κ)] ((s * τκ) ^ κ) := by
    rw [hcongr, hlt, Real.rpow_neg_one]
    congr 1
    have harg_inv : τκ ^ (-κ) * s ^ (-κ) = ((s * τκ) ^ κ)⁻¹ := by
      rw [Real.rpow_neg hτ.le, Real.rpow_neg hs.le, ← mul_inv, mul_comm (τκ ^ κ),
        ← Real.mul_rpow hs.le hτ.le]
    rw [harg_inv]
    simp only [Nat.zero_add, Complex.ofReal_one]
    rw [foxHReal_inv 1 1 (-c) [(1 - (1 : ℂ), κ)] [(0, 1)]
      (Real.rpow_pos_of_pos (mul_pos hs hτ) κ)]
    simp [neg_neg, sub_self]
  have h46 := realLaplaceTransform_kwwRelaxation hτ hκ0 hs
  rw [hL] at h46
  have hmul := congrArg (s * ·) h46
  rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul,
    mul_div_cancel₀ _ hs.ne'] at hmul
  linarith

/-- Second Fox $H^{1,1}_{1,1}$ representation of $Q_\kappa(s)$, Eq. (51) (`eq:qofskappa`,
`man-v0.tex:540-549`):
$Q_\kappa(s) = \kappa H^{1,1}_{1,1}[(s \tau_\kappa)^\kappa \mid (0, 1); (0, \kappa)]$ for
$\tau_\kappa > 0$, $\kappa > 0$ (in particular $0 < \kappa \le 1$), $s > 0$, and
$c \in (0, 1)$. -/
theorem kwwNormalized_eq_foxH11 {τκ κ s c : ℝ} (hτ : 0 < τκ) (hκ0 : 0 < κ)
    (hs : 0 < s) (hc : c ∈ Ioo 0 1) :
    kwwNormalized τκ κ s = κ * foxHReal 1 1 c [(0, 1)] [(0, κ)] ((s * τκ) ^ κ) := by
  have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc.2
  have h1mc_lt : κ * (1 - c) < κ := by
    have h1 : 1 - c < 1 := sub_lt_self 1 hc.1
    simpa only [mul_one] using mul_lt_mul_of_pos_left h1 hκ0
  have hv := foxHStripValid_zero_one (b := (1 - c) + 1) (by linarith)
  have hΔ : 0 < foxHDeltaStar 1 0 [] [(0, 1)] := by rw [foxHDeltaStar_def]; simp
  have hvert : Complex.VerticalIntegrable (foxHKernelGeneral 1 0 [] [(0, 1)]) (1 - c) :=
    verticalIntegrable_foxHKernelGeneral hv hΔ ⟨h1mc_pos, lt_add_one (1 - c)⟩
  have ha_re : ∀ p ∈ ([] : List (ℂ × ℝ)), p.1.im = 0 := fun _ hp ↦ (List.not_mem_nil hp).elim
  have hb_re : ∀ p ∈ ([(0, 1)] : List (ℂ × ℝ)), p.1.im = 0 := fun p hp ↦ by
    simp only [List.mem_singleton] at hp; subst hp; simp
  have hlt := realLaplaceTransform_rpow_mul_foxHReal (m := 1) (n := 0) (aParams := [])
    (bParams := [(0, 1)]) (c := 1 - c) (ρ := κ) (σ := κ) (a := τκ ^ (-κ)) (u := s)
    (Real.rpow_pos_of_pos hτ _) hs h1mc_lt ha_re hb_re hvert
  have hcongr : kwwNormalized τκ κ s = (κ * τκ ^ (-κ)) *
      LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ t ^ (κ - 1) *
          foxHReal 1 0 (1 - c) [] [(0, 1)] (τκ ^ (-κ) * t ^ κ)) s := by
    rw [kwwNormalized_apply, LaplaceTransform.realLaplaceTransform_def,
      LaplaceTransform.realLaplaceTransform_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have hpow1 : (κ / τκ) * (t / τκ) ^ (κ - 1) = (κ * τκ ^ (-κ)) * t ^ (κ - 1) := by
      rw [div_eq_mul_inv κ τκ, div_eq_mul_inv t τκ,
        Real.mul_rpow ht0.le (inv_nonneg.mpr hτ.le), Real.inv_rpow hτ.le,
        ← Real.rpow_neg hτ.le, ← Real.rpow_neg_one]
      calc (κ * τκ ^ (-1 : ℝ)) * (t ^ (κ - 1) * τκ ^ (-(κ - 1)))
          = κ * (τκ ^ (-1 : ℝ) * τκ ^ (-(κ - 1))) * t ^ (κ - 1) := by ring
        _ = κ * τκ ^ (-1 + -(κ - 1)) * t ^ (κ - 1) := by rw [← Real.rpow_add hτ]
        _ = (κ * τκ ^ (-κ)) * t ^ (κ - 1) := by ring_nf
    have harg : (t / τκ) ^ κ = τκ ^ (-κ) * t ^ κ := by
      rw [div_eq_mul_inv, Real.mul_rpow ht0.le (inv_nonneg.mpr hτ.le), Real.inv_rpow hτ.le,
        ← Real.rpow_neg hτ.le, mul_comm]
    rw [kwwResponse_apply, ← exp_neg_eq_foxHReal_zero_one h1mc_pos
      (mul_pos (Real.rpow_pos_of_pos hτ _) (Real.rpow_pos_of_pos ht0 κ)), ← harg, hpow1]
    ring
  rw [hcongr, hlt]
  have hsτ_pos : 0 < (s * τκ) ^ κ := Real.rpow_pos_of_pos (mul_pos hs hτ) κ
  have harg_inv : τκ ^ (-κ) * s ^ (-κ) = ((s * τκ) ^ κ)⁻¹ := by
    rw [Real.rpow_neg hτ.le, Real.rpow_neg hs.le, ← mul_inv, mul_comm (τκ ^ κ),
      ← Real.mul_rpow hs.le hτ.le]
  have hshift := foxHReal_rpow_mul 1 1 (1 - c) 1 [((1 - (κ : ℂ)), κ)] [(0, 1)]
    (inv_pos.mpr hsτ_pos)
  rw [Real.rpow_one, sub_sub_cancel_left] at hshift
  have hinv := foxHReal_inv 1 1 (-c) [((1 - (κ : ℂ)) + 1 * κ, κ)] [(0 + 1 * (1 : ℝ), 1)] hsτ_pos
  simp only [List.map_cons, List.map_nil, Complex.ofReal_one, one_mul, neg_neg] at hshift hinv
  have hshift' : ((s * τκ) ^ κ)⁻¹ * foxHReal 1 1 (1 - c) [(1 - (κ : ℂ), κ)] [(0, 1)]
      ((s * τκ) ^ κ)⁻¹ = foxHReal 1 1 c [(0, 1)] [(0, κ)] ((s * τκ) ^ κ) := by
    rw [hshift]
    convert hinv using 1
    simp [sub_add_cancel]
  calc (κ * τκ ^ (-κ)) * (s ^ (-κ) *
          foxHReal 1 1 (1 - c) [(1 - (κ : ℂ), κ)] [(0, 1)] (τκ ^ (-κ) * s ^ (-κ)))
      = κ * (τκ ^ (-κ) * s ^ (-κ) *
          foxHReal 1 1 (1 - c) [(1 - (κ : ℂ), κ)] [(0, 1)] (τκ ^ (-κ) * s ^ (-κ))) := by ring
    _ = κ * (((s * τκ) ^ κ)⁻¹ *
          foxHReal 1 1 (1 - c) [(1 - (κ : ℂ), κ)] [(0, 1)] ((s * τκ) ^ κ)⁻¹) := by
        rw [harg_inv]
    _ = κ * foxHReal 1 1 c [(0, 1)] [(0, κ)] ((s * τκ) ^ κ) := by rw [hshift']

/-! ### 2. KWW Generalized DFRT, $H^{1,1}_{2,2} \to H^{1,0}_{1,1}$ Reduction & Verification -/

/-- KWW generalized DFRT function in $H^{1,0}_{1,1}$ reduced form, Eq. (53) (`eq:gkappa`,
`man-v0.tex:559-567`):
$g_\kappa(\tau) = \kappa\,\Gamma(p)\,\tau^{-1} H^{1,0}_{1,1}[(\tau/\tau_\kappa)^\kappa \mid
(p, \kappa); (1, 1)]$. -/
def kwwDfrt (τκ κ p τ : ℝ) : ℝ :=
  κ * Real.Gamma p * τ⁻¹ * Real.foxH1110 p κ 1 1 ((τ / τκ) ^ κ)

lemma kwwDfrt_def (τκ κ p : ℝ) :
    kwwDfrt τκ κ p = fun τ ↦ κ * Real.Gamma p * τ⁻¹ * Real.foxH1110 p κ 1 1 ((τ / τκ) ^ κ) := by
  rfl

@[simp]
lemma kwwDfrt_apply (τκ κ p τ : ℝ) :
    kwwDfrt τκ κ p τ = κ * Real.Gamma p * τ⁻¹ * Real.foxH1110 p κ 1 1 ((τ / τκ) ^ κ) := by rfl

/-- KWW generalized DFRT function in $H^{1,1}_{2,2}$ contour-integral form, Eq. (52)
(`man-v0.tex:553-558`):
$g_\kappa(\tau) = \kappa\,\Gamma(p)\,\tau^{-1} H^{1,1}_{2,2}[(\tau/\tau_\kappa)^\kappa \mid
(1, \kappa), (p, \kappa); (1, 1), (1, \kappa)]$. -/
def kwwDfrt22 (τκ κ p c τ : ℝ) : ℝ :=
  κ * Real.Gamma p * τ⁻¹ *
    foxHReal 1 1 c [(1, κ), ((p : ℂ), κ)] [(1, 1), (1, κ)] ((τ / τκ) ^ κ)

lemma kwwDfrt22_def (τκ κ p c : ℝ) :
    kwwDfrt22 τκ κ p c = fun τ ↦
      κ * Real.Gamma p * τ⁻¹ *
        foxHReal 1 1 c [(1, κ), ((p : ℂ), κ)] [(1, 1), (1, κ)] ((τ / τκ) ^ κ) := by rfl

@[simp]
lemma kwwDfrt22_apply (τκ κ p c τ : ℝ) :
    kwwDfrt22 τκ κ p c τ =
      κ * Real.Gamma p * τ⁻¹ *
        foxHReal 1 1 c [(1, κ), ((p : ℂ), κ)] [(1, 1), (1, κ)] ((τ / τκ) ^ κ) := by rfl

/-- Reduction from $H^{1,1}_{2,2}$ to $H^{1,0}_{1,1}$, Eqs. (52)–(53) (`eq:gkappa`,
`man-v0.tex:553-567`): cancelling $\Gamma(-\kappa s)$ along $\mathrm{Re}(s) = c \in (-1, 0)$
yields `kwwDfrt22 τκ κ p c τ = kwwDfrt τκ κ p τ` for $\tau_\kappa > 0$, $0 < \kappa < 1$,
and $\tau > 0$ (for all $p \in \mathbb{R}$, in particular $p > 0$). -/
theorem kwwDfrt22_eq_kwwDfrt {τκ κ p c τ : ℝ} (hτκ : 0 < τκ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hc : c ∈ Ioo (-1) 0) (hτ : 0 < τ) :
    kwwDfrt22 τκ κ p c τ = kwwDfrt τκ κ p τ := by
  have hker : ∀ y : ℝ,
      foxHKernelGeneral 1 1 [(1, κ), ((p : ℂ), κ)] [(1, 1), (1, κ)] ((c : ℂ) + (y : ℂ) * I) =
        foxHKernelGeneral 1 0 [((p : ℂ), κ)] [(1, 1)] ((c : ℂ) + (y : ℂ) * I) := by
    intro y
    set s : ℂ := (c : ℂ) + (y : ℂ) * I
    have hre : 0 < (-((κ : ℂ) * s)).re := by
      dsimp only [s]
      simp only [Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero,
        zero_mul, sub_zero, ← mul_neg]
      exact mul_pos hκ0 (neg_pos.mpr hc.2)
    have hGne : Complex.Gamma (-(s * (κ : ℂ))) ≠ 0 := by
      simpa only [mul_comm s (κ : ℂ)] using Complex.Gamma_ne_zero_of_re_pos hre
    simp only [foxHKernelGeneral_apply, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      one_mul]
    have hcancel : 1 - (1 : ℂ) - (κ : ℂ) * s = -(s * (κ : ℂ)) := by ring
    rw [hcancel]
    field_simp [hGne]
  have h10 := foxHReal_one_zero_one_one (a₁ := p) (b₁ := 1) hκ0 hκ1 (by simpa using hc.1)
    (Real.rpow_pos_of_pos (div_pos hτ hτκ) κ)
  simp only [Complex.ofReal_one] at h10
  rw [kwwDfrt22_apply, kwwDfrt_apply, foxHReal_congr_kernel hker ((τ / τκ) ^ κ), h10]

private lemma foxHStripValid_p_kappa_one_one (p : ℝ) {κ b : ℝ} (hκ : 0 < κ) (hb : -1 < b) :
    FoxHStripValid 1 0 [((p : ℂ), κ)] [(1, 1)] (-1) b := by
  rw [foxHStripValid_iff]
  refine ⟨hb, ?_, ?_, ?_, fun _ hp ↦ (List.not_mem_nil hp).elim⟩
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq; exact hκ
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq; norm_num
  · intro q hq σ hσ
    simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hq
    subst hq
    simp only [Complex.one_re, one_mul]
    linarith

/-- Inner Laplace transform of the dual KWW distribution $D_\kappa(\lambda) =
\lambda^{p - 2} g_\kappa(\lambda^{-1})$:
$\mathcal{L}[D_\kappa](x) = \Gamma(p)\, x^{1 - p}\, z_\kappa(x)$ for $x > 0$
(`man-v0.tex:246, 551-567`). -/
theorem realLaplaceTransform_dualDistribution_kwwDfrt {τκ κ p x : ℝ}
    (hτκ : 0 < τκ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hp : 0 < p) (hx : 0 < x) :
    LaplaceTransform.realLaplaceTransform (dualDistribution p (kwwDfrt τκ κ p)) x =
      Real.Gamma p * x ^ (1 - p) * kwwResponse τκ κ x := by
  have hv := foxHStripValid_p_kappa_one_one p hκ0 (b := 1) (by norm_num)
  have hΔ : 0 < foxHDeltaStar 1 0 [((p : ℂ), κ)] [(1, 1)] := by
    rw [foxHDeltaStar_def]; simp; linarith
  have hvert := verticalIntegrable_foxHKernelGeneral hv hΔ (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
  have ha_re : ∀ q ∈ ([] : List (ℂ × ℝ)), q.1.im = 0 := fun _ hq ↦ (List.not_mem_nil hq).elim
  have hb_re : ∀ q ∈ ([(1, 1)] : List (ℂ × ℝ)), q.1.im = 0 := fun q hq ↦ by
    simp only [List.mem_singleton] at hq; subst hq; simp
  have hlt := realLaplaceTransform_rpow_mul_foxHReal_append (m := 1) (n := 0) (aParams := [])
    (bParams := [(1, 1)]) (c := 0) (ρ := p) (σ := κ) (a := τκ ^ (-κ)) (u := x)
    (le_refl 0) (Real.rpow_pos_of_pos hτκ _) hx (by simpa using hp) ha_re hb_re
    (by simpa using hvert)
  rw [List.nil_append] at hlt
  have hcongr : LaplaceTransform.realLaplaceTransform (dualDistribution p (kwwDfrt τκ κ p)) x =
      (κ * Real.Gamma p) * LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ t ^ (p - 1) * foxHReal 1 0 0 [((p : ℂ), κ)] [(1, 1)] (τκ ^ (-κ) * t ^ (-κ)))
        x := by
    rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    simp only [dualDistribution_apply, kwwDfrt_apply, inv_inv]
    have hpow : t ^ (p - 2) * (κ * Real.Gamma p * t *
        Real.foxH1110 p κ 1 1 ((t⁻¹ / τκ) ^ κ)) =
        (κ * Real.Gamma p) * (t ^ (p - 1) * Real.foxH1110 p κ 1 1 (τκ ^ (-κ) * t ^ (-κ))) := by
      have ht_mul : t ^ (p - 2) * t = t ^ (p - 1) := by
        rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
      have harg : (t⁻¹ / τκ) ^ κ = τκ ^ (-κ) * t ^ (-κ) := by
        rw [div_eq_mul_inv, Real.mul_rpow (inv_nonneg.mpr ht0.le) (inv_nonneg.mpr hτκ.le),
          Real.inv_rpow ht0.le, Real.inv_rpow hτκ.le, ← Real.rpow_neg ht0.le,
          ← Real.rpow_neg hτκ.le, mul_comm]
      rw [harg, ← ht_mul]
      ring
    have hfox : Real.foxH1110 p κ 1 1 (τκ ^ (-κ) * t ^ (-κ)) =
        foxHReal 1 0 0 [((p : ℂ), κ)] [(1, 1)] (τκ ^ (-κ) * t ^ (-κ)) := by
      have h10 := foxHReal_one_zero_one_one (a₁ := p) (b₁ := 1) hκ0 hκ1
        (by norm_num : -(1 : ℝ) / 1 < 0)
        (mul_pos (Real.rpow_pos_of_pos hτκ (-κ)) (Real.rpow_pos_of_pos ht0 (-κ)))
      simpa only [Complex.ofReal_one] using h10.symm
    rw [hpow, hfox]
    ring
  have hy_pos : 0 < τκ ^ (-κ) * x ^ κ :=
    mul_pos (Real.rpow_pos_of_pos hτκ _) (Real.rpow_pos_of_pos hx κ)
  have hshift := foxHReal_rpow_mul 1 0 0 (-1) [] [(1, 1)] hy_pos
  rw [Real.rpow_neg_one, zero_sub, neg_neg] at hshift
  simp only [List.map_nil, List.map_cons, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul,
    add_neg_cancel] at hshift
  have hfox01 : foxHReal 1 0 0 [] [(1, 1)] (τκ ^ (-κ) * x ^ κ) =
      (τκ ^ (-κ) * x ^ κ) * Real.exp (-((x / τκ) ^ κ)) := by
    have hmul := congrArg ((τκ ^ (-κ) * x ^ κ) * ·) hshift
    rw [← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul] at hmul
    have harg : (x / τκ) ^ κ = τκ ^ (-κ) * x ^ κ := by
      rw [div_eq_mul_inv, Real.mul_rpow hx.le (inv_nonneg.mpr hτκ.le), Real.inv_rpow hτκ.le,
        ← Real.rpow_neg hτκ.le, mul_comm]
    rw [hmul, ← exp_neg_eq_foxHReal_zero_one zero_lt_one hy_pos, harg]
  rw [hcongr, hlt, hfox01, kwwResponse_apply]
  have hxp : x ^ (-p) * x ^ κ = x ^ (1 - p) * (x / τκ) ^ (κ - 1) * τκ ^ (κ - 1) := by
    rw [div_eq_mul_inv, Real.mul_rpow hx.le (inv_nonneg.mpr hτκ.le), Real.inv_rpow hτκ.le,
      ← Real.rpow_neg hτκ.le]
    calc x ^ (-p) * x ^ κ
        = x ^ (1 - p) * x ^ (κ - 1) * (τκ ^ (-(κ - 1)) * τκ ^ (κ - 1)) := by
          rw [← Real.rpow_add hτκ, neg_add_cancel, Real.rpow_zero, mul_one,
            ← Real.rpow_add hx, ← Real.rpow_add hx]
          congr 1; ring
      _ = x ^ (1 - p) * (x ^ (κ - 1) * τκ ^ (-(κ - 1))) * τκ ^ (κ - 1) := by ring
  have hτpow : τκ ^ (-κ) * τκ ^ (κ - 1) = τκ⁻¹ := by
    rw [← Real.rpow_add hτκ, show -κ + (κ - 1) = -1 by ring, Real.rpow_neg_one]
  calc (κ * Real.Gamma p) * (x ^ (-p) * ((τκ ^ (-κ) * x ^ κ) * Real.exp (-((x / τκ) ^ κ))))
      = κ * Real.Gamma p * τκ ^ (-κ) * (x ^ (-p) * x ^ κ) * Real.exp (-((x / τκ) ^ κ)) := by ring
    _ = κ * Real.Gamma p * (τκ ^ (-κ) * τκ ^ (κ - 1)) *
          (x ^ (1 - p) * (x / τκ) ^ (κ - 1)) * Real.exp (-((x / τκ) ^ κ)) := by
        rw [hxp]; ring
    _ = Real.Gamma p * x ^ (1 - p) *
          ((κ / τκ) * (x / τκ) ^ (κ - 1) * Real.exp (-((x / τκ) ^ κ))) := by
        rw [hτpow, div_eq_mul_inv]; ring

/-- Iterated Laplace transform verification of Eq. (53) (`man-v0.tex:245-247, 551-567`):
$\Gamma(p)^{-1} \mathcal{L}[x^{p-1} \mathcal{L}[D_\kappa](x)](s) = Q_\kappa(s)$ for
$\tau_\kappa > 0$, $0 < \kappa < 1$, and $p > 0$. -/
theorem iteratedLaplace_kwwDfrt_eq {τκ κ p : ℝ} (hτκ : 0 < τκ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hp : 0 < p) (s : ℝ) :
    (Real.Gamma p)⁻¹ * LaplaceTransform.realLaplaceTransform
      (fun x : ℝ ↦ x ^ (p - 1) *
        LaplaceTransform.realLaplaceTransform (dualDistribution p (kwwDfrt τκ κ p)) x) s =
      kwwNormalized τκ κ s := by
  have hGne : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  rw [kwwNormalized_apply, LaplaceTransform.realLaplaceTransform_def,
    LaplaceTransform.realLaplaceTransform_def]
  have hcongr : (∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * (x ^ (p - 1) *
      LaplaceTransform.realLaplaceTransform (dualDistribution p (kwwDfrt τκ κ p)) x)) =
      Real.Gamma p * ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * kwwResponse τκ κ x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    rw [realLaplaceTransform_dualDistribution_kwwDfrt hτκ hκ0 hκ1 hp hx0]
    have hxp : x ^ (p - 1) * x ^ (1 - p) = 1 := by
      rw [← Real.rpow_add hx0, show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero]
    calc Real.exp (-s * x) * (x ^ (p - 1) * (Real.Gamma p * x ^ (1 - p) * kwwResponse τκ κ x))
        = Real.Gamma p * Real.exp (-s * x) * (x ^ (p - 1) * x ^ (1 - p)) *
            kwwResponse τκ κ x := by ring
      _ = Real.Gamma p * (Real.exp (-s * x) * kwwResponse τκ κ x) := by rw [hxp]; ring
  rw [hcongr, ← mul_assoc, inv_mul_cancel₀ hGne, one_mul]

private lemma hasMellin_kwwDfrt_kernel {τκ κ p : ℝ} (hτκ : 0 < τκ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {z : ℂ} (hz : -κ < z.re) :
    HasMellin (fun τ : ℝ ↦ (Real.foxH1110 p κ 1 1 (τκ ^ (-κ) * τ ^ κ) : ℂ)) z
      ((τκ : ℂ) ^ z / (κ : ℂ) *
        (Complex.Gamma (1 + z / (κ : ℂ)) / Complex.Gamma ((p : ℂ) + z))) := by
  have hzκ : -(1 : ℝ) / 1 < (z / (κ : ℂ)).re := by
    rw [Complex.div_ofReal_re, neg_div, div_one]
    exact (lt_div_iff₀ hκ0).mpr (by linarith)
  have hm0 := Real.hasMellin_foxH1110 (a₁ := p) (A₁ := κ) (b₁ := 1) (B₁ := 1) hκ0 hκ1 hzκ
  have hm := hasMellin_comp_mul_rpow (a := τκ ^ (-κ)) (σ := κ)
    (Real.rpow_pos_of_pos hτκ _) hκ0 hm0
  convert hm using 1
  have hκ0c : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ0.ne'
  have hpow : ((τκ ^ (-κ) : ℝ) : ℂ) ^ (-(z / (κ : ℂ))) = (τκ : ℂ) ^ z := by
    rw [← Complex.cpow_mul_ofReal_nonneg hτκ.le]
    congr 1
    push_cast
    field_simp [hκ0c]
  rw [hpow, Complex.foxHKernel_apply]
  push_cast
  have hmul : (κ : ℂ) * (z / (κ : ℂ)) = z := mul_div_cancel₀ z hκ0c
  rw [hmul, one_mul]

private lemma memLp_two_kwwDfrt_kernel {τκ κ p σ : ℝ} (hτκ : 0 < τκ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hσ_lo : -κ < σ) (hσ_hi : σ < κ) :
    MemLp (fun τ : ℝ ↦ (Real.foxH1110 p κ 1 1 (τκ ^ (-κ) * τ ^ κ) : ℂ)) 2
      (MeasureTheory.mellinMeasure σ) := by
  have hv := foxHStripValid_p_kappa_one_one p hκ0 (b := 1) (by norm_num)
  have hΔ : 0 < foxHDeltaStar 1 0 [((p : ℂ), κ)] [(1, 1)] := by
    rw [foxHDeltaStar_def]; simp; linarith
  have ha_re : ∀ q ∈ ([((p : ℂ), κ)] : List (ℂ × ℝ)), q.1.im = 0 := fun q hq ↦ by
    simp only [List.mem_singleton] at hq; subst hq; simp
  have hb_re : ∀ q ∈ ([(1, 1)] : List (ℂ × ℝ)), q.1.im = 0 := fun q hq ↦ by
    simp only [List.mem_singleton] at hq; subst hq; simp
  have hσκ : σ / κ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(lt_div_iff₀ hκ0).mpr (by linarith), (div_lt_iff₀ hκ0).mpr (by linarith)⟩
  have hmem := memLp_two_mellinMeasure_foxHReal hv hΔ (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
    ha_re hb_re hσκ
  have heq : (fun x : ℝ ↦ (Real.foxH1110 p κ 1 1 x : ℂ)) =
      fun x : ℝ ↦ (foxHReal 1 0 0 [((p : ℂ), κ)] [(1, 1)] x : ℂ) := by
    ext x
    by_cases hx : 0 < x
    · have h10 := foxHReal_one_zero_one_one (a₁ := p) (b₁ := 1) hκ0 hκ1
        (by norm_num : -(1 : ℝ) / 1 < 0) hx
      simpa only [Complex.ofReal_one] using congrArg Complex.ofReal h10.symm
    · have hx' : x ≤ 0 := not_lt.mp hx
      rw [Real.foxH1110_of_nonpos _ _ _ _ hx', foxHReal_of_nonpos _ _ _ _ _ hx']
  rw [← heq] at hmem
  exact memLp_two_mellinMeasure_comp_mul_rpow (Real.rpow_pos_of_pos hτκ _) hκ0 hmem

/-- Integrability of the generalized DFRT integrand $\tau \mapsto g_\kappa(\tau) /
(1 + s\tau)^p$ on $(0, \infty)$ for $\tau_\kappa > 0$, $0 < \kappa < 1$, $p > 0$, and $s > 0$. -/
theorem integrableOn_kwwDfrt_div {τκ κ p s : ℝ} (hτκ : 0 < τκ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hp : 0 < p) (hs : 0 < s) :
    IntegrableOn (fun τ : ℝ ↦ kwwDfrt τκ κ p τ / (1 + s * τ) ^ p) (Ioi 0) := by
  let σ : ℝ := -(min κ p) / 2
  have hσ_lo : -κ < σ := by dsimp [σ]; linarith [min_le_left κ p]
  have hσ_hi : σ < 0 := by dsimp [σ]; linarith [lt_min hκ0 hp]
  have hσ_lt_κ : σ < κ := hσ_hi.trans hκ0
  have hms_pos : 0 < -σ := neg_pos.mpr hσ_hi
  have hms_lt : -σ < p := by dsimp [σ]; linarith [min_le_right κ p]
  let f : ℝ → ℂ := fun τ ↦ (Real.foxH1110 p κ 1 1 (τκ ^ (-κ) * τ ^ κ) : ℂ)
  let g : ℝ → ℂ := fun τ ↦ (((1 + s * τ) ^ (-p) : ℝ) : ℂ)
  have hf₂ := memLp_two_kwwDfrt_kernel (p := p) hτκ hκ0 hκ1 hσ_lo hσ_lt_κ
  have hg₂ := memLp_two_mellinMeasure_one_add_mul_rpow_neg hp hs hms_pos hms_lt
  have hint_c : IntegrableOn (fun τ : ℝ ↦ (τ : ℂ) ^ ((0 : ℂ) - 1) * f τ * g τ) (Ioi 0) :=
    MeasureTheory.integrableOn_cpow_mul_of_memLp_mellinMeasure hf₂
      (by simpa only [Complex.zero_re, zero_sub] using hg₂)
  have hint_re : IntegrableOn
      (fun τ : ℝ ↦ ((κ * Real.Gamma p : ℂ) * ((τ : ℂ) ^ ((0 : ℂ) - 1) * f τ * g τ)).re)
      (Ioi 0) :=
    Complex.reCLM.integrable_comp (hint_c.const_mul (κ * Real.Gamma p : ℂ))
  refine hint_re.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioi
  have hτ0 : 0 < τ := hτ
  have harg : (τ / τκ) ^ κ = τκ ^ (-κ) * τ ^ κ := by
    rw [div_eq_mul_inv, Real.mul_rpow hτ0.le (inv_nonneg.mpr hτκ.le), Real.inv_rpow hτκ.le,
      ← Real.rpow_neg hτκ.le, mul_comm]
  have hτc : (τ : ℂ) ^ ((0 : ℂ) - 1) = (τ⁻¹ : ℝ) := by
    rw [zero_sub, Complex.cpow_neg_one, ← Complex.ofReal_inv]
  dsimp only [f, g]
  rw [hτc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re, kwwDfrt_apply, harg, div_eq_mul_inv,
    ← Real.rpow_neg (by positivity)]
  ring

/-- Direct generalized DFRT verification of Eq. (53) via Mellin–Parseval duality and Eq. (51):
$\int_0^\infty g_\kappa(\tau) (1 + s\tau)^{-p}\,\mathrm{d}\tau = Q_\kappa(s)$ for
$\tau_\kappa > 0$, $0 < \kappa < 1$, $p > 0$, and $s > 0$. -/
theorem genDfrtTransform_kwwDfrt {τκ κ p s : ℝ} (hτκ : 0 < τκ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hp : 0 < p) (hs : 0 < s) :
    genDfrtTransform p (kwwDfrt τκ κ p) s = kwwNormalized τκ κ s := by
  let σ : ℝ := -(min κ p) / 2
  have hσ_lo : -κ < σ := by dsimp [σ]; linarith [min_le_left κ p]
  have hσ_hi : σ < 0 := by dsimp [σ]; linarith [lt_min hκ0 hp]
  have hσ_lt_κ : σ < κ := hσ_hi.trans hκ0
  have hms_pos : 0 < -σ := neg_pos.mpr hσ_hi
  have hms_lt : -σ < p := by dsimp [σ]; linarith [min_le_right κ p]
  let f : ℝ → ℂ := fun τ ↦ (Real.foxH1110 p κ 1 1 (τκ ^ (-κ) * τ ^ κ) : ℂ)
  let g : ℝ → ℂ := fun τ ↦ (((1 + s * τ) ^ (-p) : ℝ) : ℂ)
  have hf₁ : MellinConvergent f (σ : ℂ) :=
    (hasMellin_kwwDfrt_kernel hτκ hκ0 hκ1 (by simpa only [Complex.ofReal_re] using hσ_lo)).1
  have hf₂ := memLp_two_kwwDfrt_kernel (p := p) hτκ hκ0 hκ1 hσ_lo hσ_lt_κ
  have hg₁ : MellinConvergent g (((0 : ℂ).re : ℂ) - (σ : ℂ)) := by
    have hre : (((0 : ℂ).re : ℂ) - (σ : ℂ)).re = -σ := by simp
    exact (hasMellin_one_add_mul_rpow_neg hp hs (by simpa [hre] using hms_pos)
      (by simpa [hre] using hms_lt)).1
  have hg₂ : MemLp g 2 (MeasureTheory.mellinMeasure ((0 : ℂ).re - σ)) := by
    rw [Complex.zero_re, zero_sub]
    exact memLp_two_mellinMeasure_one_add_mul_rpow_neg hp hs hms_pos hms_lt
  have hparseval := MeasureTheory.integral_cpow_mul_eq_mellin_parseval hf₁ hf₂ hg₁ hg₂
  have hL_cast : ((genDfrtTransform p (kwwDfrt τκ κ p) s : ℝ) : ℂ) =
      ((κ * Real.Gamma p : ℝ) : ℂ) * ∫ τ in Ioi (0 : ℝ), (τ : ℂ) ^ ((0 : ℂ) - 1) * f τ * g τ := by
    rw [genDfrtTransform_apply, ← integral_complex_ofReal, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    have hτ0 : 0 < τ := hτ
    have harg : (τ / τκ) ^ κ = τκ ^ (-κ) * τ ^ κ := by
      rw [div_eq_mul_inv, Real.mul_rpow hτ0.le (inv_nonneg.mpr hτκ.le), Real.inv_rpow hτκ.le,
        ← Real.rpow_neg hτκ.le, mul_comm]
    have hτc : (τ : ℂ) ^ ((0 : ℂ) - 1) = (τ⁻¹ : ℝ) := by
      rw [zero_sub, Complex.cpow_neg_one, ← Complex.ofReal_inv]
    dsimp only [f, g]
    rw [hτc, kwwDfrt_apply, harg, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    push_cast
    ring
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ0.ne'
  have hint_eq : (fun y : ℝ ↦ ((κ * Real.Gamma p : ℝ) : ℂ) *
      (mellin f ((σ : ℂ) + (y : ℂ) * I) * mellin g (0 - ((σ : ℂ) + (y : ℂ) * I)))) =
      fun y : ℝ ↦ (((s * τκ : ℝ) : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) *
        Complex.Gamma (1 + ((σ : ℂ) + (y : ℂ) * I) / (κ : ℂ)) *
        Complex.Gamma (-((σ : ℂ) + (y : ℂ) * I))) := by
    ext y
    set z : ℂ := (σ : ℂ) + (y : ℂ) * I
    have hz_re : z.re = σ := by simp [z]
    have hmz_re : (-z).re = -σ := by simp [z]
    have hmf := (hasMellin_kwwDfrt_kernel hτκ hκ0 hκ1 (p := p) (z := z)
      (by rw [hz_re]; exact hσ_lo)).2
    have hmg := (hasMellin_one_add_mul_rpow_neg hp hs (s := -z)
      (by simpa [hmz_re] using hms_pos) (by simpa [hmz_re] using hms_lt)).2
    rw [zero_sub, hmf, hmg]
    have hpz_ne : Complex.Gamma ((p : ℂ) + z) ≠ 0 := by
      refine Complex.Gamma_ne_zero_of_re_pos ?_
      have hp_lo : -p < σ := by dsimp [σ]; linarith [min_le_right κ p]
      simp only [Complex.add_re, Complex.ofReal_re, hz_re]
      linarith
    have hsub_p : (p : ℂ) - (-z) = (p : ℂ) + z := by ring
    have hpow_sτ : (τκ : ℂ) ^ z * (s : ℂ) ^ z = ((s * τκ : ℝ) : ℂ) ^ z := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hs.le hτκ.le, mul_comm]
    rw [hsub_p, neg_neg, Complex.Gamma_ofReal]
    calc ((κ * Real.Gamma p : ℝ) : ℂ) *
          (((τκ : ℂ) ^ z / (κ : ℂ) *
            (Complex.Gamma (1 + z / (κ : ℂ)) / Complex.Gamma ((p : ℂ) + z))) *
           ((s : ℂ) ^ z *
            (Complex.Gamma (-z) * Complex.Gamma ((p : ℂ) + z) / ((Real.Gamma p : ℝ) : ℂ))))
        = (((κ : ℂ) / (κ : ℂ)) * (((Real.Gamma p : ℝ) : ℂ) / ((Real.Gamma p : ℝ) : ℂ)) *
            (Complex.Gamma ((p : ℂ) + z) / Complex.Gamma ((p : ℂ) + z))) *
            (((τκ : ℂ) ^ z * (s : ℂ) ^ z) *
              Complex.Gamma (1 + z / (κ : ℂ)) * Complex.Gamma (-z)) := by
          push_cast; ring
      _ = ((s * τκ : ℝ) : ℂ) ^ z * Complex.Gamma (1 + z / (κ : ℂ)) * Complex.Gamma (-z) := by
          rw [div_self hκc, div_self (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hp).ne'),
            div_self hpz_ne, one_mul, one_mul, one_mul, hpow_sτ]
  let c₁ : ℝ := -σ / κ
  have hc₁ : c₁ ∈ Ioo 0 1 :=
    ⟨div_pos hms_pos hκ0, (div_lt_one hκ0).mpr (by linarith)⟩
  have hcomp : (∫ y : ℝ, ((s * τκ : ℝ) : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) *
        Complex.Gamma (1 + ((σ : ℂ) + (y : ℂ) * I) / (κ : ℂ)) *
        Complex.Gamma (-((σ : ℂ) + (y : ℂ) * I))) =
      (κ : ℂ) * ∫ u : ℝ, (((s * τκ) ^ κ : ℝ) : ℂ) ^ (-((c₁ : ℂ) + (u : ℂ) * I)) *
        foxHKernelGeneral 1 1 [(0, 1)] [(0, κ)] ((c₁ : ℂ) + (u : ℂ) * I) := by
    have hc := Measure.integral_comp_mul_left (fun y : ℝ ↦
      ((s * τκ : ℝ) : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) *
        Complex.Gamma (1 + ((σ : ℂ) + (y : ℂ) * I) / (κ : ℂ)) *
        Complex.Gamma (-((σ : ℂ) + (y : ℂ) * I))) (-κ)
    rw [abs_inv, abs_neg, abs_of_pos hκ0, Complex.real_smul, Complex.ofReal_inv] at hc
    have hmul := congrArg ((κ : ℂ) * ·) hc
    rw [← mul_assoc, mul_inv_cancel₀ hκc, one_mul] at hmul
    rw [← hmul]
    congr 1
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    have hs_eq : (σ : ℂ) + ((-κ * u : ℝ) : ℂ) * I =
        -(κ : ℂ) * ((c₁ : ℂ) + (u : ℂ) * I) := by
      dsimp only [c₁]
      push_cast
      field_simp [hκc]
      ring
    have hpow : ((s * τκ : ℝ) : ℂ) ^ (-(κ : ℂ) * ((c₁ : ℂ) + (u : ℂ) * I)) =
        (((s * τκ) ^ κ : ℝ) : ℂ) ^ (-((c₁ : ℂ) + (u : ℂ) * I)) := by
      rw [neg_mul, ← mul_neg, Complex.cpow_mul_ofReal_nonneg (mul_pos hs hτκ).le]
    have harg1 : 1 + (-(κ : ℂ) * ((c₁ : ℂ) + (u : ℂ) * I)) / (κ : ℂ) =
        1 - ((c₁ : ℂ) + (u : ℂ) * I) := by
      field_simp [hκc]
      ring
    have harg2 : -(-(κ : ℂ) * ((c₁ : ℂ) + (u : ℂ) * I)) =
        (κ : ℂ) * ((c₁ : ℂ) + (u : ℂ) * I) := by ring
    dsimp only
    rw [hs_eq, hpow, harg1, harg2]
    simp only [foxHKernelGeneral_apply, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, zero_add,
      sub_zero, mul_one, div_one, Complex.ofReal_one, one_mul]
    ring
  have ha_re : ∀ q ∈ ([(0, 1)] : List (ℂ × ℝ)), q.1.im = 0 := fun q hq ↦ by
    simp only [List.mem_singleton] at hq; subst hq; simp
  have hb_re : ∀ q ∈ ([(0, κ)] : List (ℂ × ℝ)), q.1.im = 0 := fun q hq ↦ by
    simp only [List.mem_singleton] at hq; subst hq; simp
  have hm_fox := ofReal_foxHReal_eq_mellinInv (m := 1) (n := 1) (c := c₁) ha_re hb_re
    (Real.rpow_pos_of_pos (mul_pos hs hτκ) κ)
  have hR : ((kwwNormalized τκ κ s : ℝ) : ℂ) =
      (κ : ℂ) * ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ u : ℝ, (((s * τκ) ^ κ : ℝ) : ℂ) ^ (-((c₁ : ℂ) + (u : ℂ) * I)) *
          foxHKernelGeneral 1 1 [(0, 1)] [(0, κ)] ((c₁ : ℂ) + (u : ℂ) * I) := by
    rw [kwwNormalized_eq_foxH11 hτκ hκ0 hs hc₁, Complex.ofReal_mul, hm_fox, mellinInv,
      one_div, Complex.real_smul, Complex.ofReal_inv, mul_assoc]
    rfl
  apply Complex.ofReal_injective
  rw [hL_cast, hparseval, mul_left_comm, ← integral_const_mul, hint_eq, hcomp, hR]
  push_cast
  ring

/-- Specialization of `genDfrtTransform_kwwDfrt` at $p = 1$ (Debye kernel), Eq. (7) and Eq. (53):
`debyeDfrtNormalized (kwwDfrt τκ κ 1) s = kwwNormalized τκ κ s`. -/
theorem debyeDfrtNormalized_kwwDfrt {τκ κ s : ℝ} (hτκ : 0 < τκ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hs : 0 < s) :
    debyeDfrtNormalized (kwwDfrt τκ κ 1) s = kwwNormalized τκ κ s := by
  rw [← genDfrtTransform_one]
  exact genDfrtTransform_kwwDfrt hτκ hκ0 hκ1 zero_lt_one hs

end Papers.arxiv_2401_06490

end
