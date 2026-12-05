module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinlong Lin, Yang Liu, Jianquan Lu, Weihua
   Gui, "Predefined-time distributed non-convex optimization via a time-base generator",
   arXiv:2409.03188, https://arxiv.org/abs/2409.03188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03188.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.Gronwall

/-!
# Time-Base Generator Contraction, Generalized Grönwall, and Perturbation Stability

Formalization of Section 4.1 (`pre9.4.tex:329-504`) of `arXiv:2409.03188`: predefined-time
approximate convergence under `μ`-contraction, concrete exponential and arctangent TBG kernels,
the generalized Grönwall inequality for `μ_{α,D}`, Banach fixed-point perturbation stability of
the evolution family, Lyapunov predefined-time convergence under perturbations, and boundedness
under non-vanishing disturbances.

## Main declarations

- **Theorem 4.1**: `predefinedTimeApproxConv_of_muContraction`.
- **Example 4.1**: `expTBGKernel`, `expTBG0Deriv`, `isGenTBGBoundB_expTBGKernel`,
  `arctanTheta`, `arctanTBGKernel`, `arctanTBG0Deriv`, `isGenTBGBoundB_arctanTBGKernel`.
- **Lemma 4.2**: `generalized_gronwall_mu`.
- **Theorem 4.3**: `contraction_perturbation`,
  `contraction_perturbation_boundary`.
- **Theorem 4.4**: `lyapunov_approxConv_of_perturbed_contraction`.
- **Theorem 4.5**: `bounded_solution_of_muContraction`.
- **Theorem 4.6**: `lyapunov_neighborhood_conv_of_bounded_disturbance`,
  `lyapunov_neighborhood_conv_of_bounded_disturbance_exists_alpha`.

## Source correspondence

- Theorem 4.1 (`pre9.4.tex:331-344`): `predefinedTimeApproxConv_of_muContraction`.
- Example 4.1 (`pre9.4.tex:353-356`): `expTBGKernel`, `arctanTheta`,
  `arctanTBGKernel`, `isGenTBGBoundB_expTBGKernel`, `isGenTBGBoundB_arctanTBGKernel`.
- Lemma 4.2 (`pre9.4.tex:375-414`): `generalized_gronwall_mu`.
- Theorem 4.3 (`pre9.4.tex:361-372, 418-453`): `contraction_perturbation`,
  `contraction_perturbation_boundary`.
- Theorem 4.4 (`pre9.4.tex:456-468`): `lyapunov_approxConv_of_perturbed_contraction`.
- Theorem 4.5 (`pre9.4.tex:475-492`): `bounded_solution_of_muContraction`.
- Theorem 4.6 (`pre9.4.tex:495-503`):
  `lyapunov_neighborhood_conv_of_bounded_disturbance`,
  `lyapunov_neighborhood_conv_of_bounded_disturbance_exists_alpha`.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2409_03188

private lemma achievesPredefinedTimeApproxConv_iff_aux {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {tp eps : ℝ} :
    AchievesPredefinedTimeApproxConv x tp eps ↔
      0 < tp ∧ 0 < eps ∧ (∀ t : ℝ, tp ≤ t → ‖x t‖ ≤ eps) ∧ Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) := by
  have h1 := achievesPredefinedTimeOpt_def (x := x) (xStar := (0 : E)) (tp := tp) (eps := eps)
  have h2 := achievesPredefinedTimeOpt_iff (x := x) (xStar := (0 : E)) (tp := tp) (eps := eps)
  simp only [sub_zero] at h1 h2
  exact h1.symm.trans h2

/-! ### Theorem 4.1: Predefined-Time Approximate Convergence under `μ`-Contraction -/

section Theorem41

/-- Theorem 4.1 (`\label{pac}`, `pre9.4.tex:331-344`): If an evolution family `Phi` admits a
predefined-time `μ`-contraction at `tp > 0` (`0 < tp`, `IsTBGBoundA mu tp`, and
`‖Phi varsigma t tau‖ ≤ mu t tau varsigma` for `0 < varsigma` and `0 ≤ tau ≤ t`) and
`V varsigma t = Phi varsigma t 0 v0` for `t ≥ 0`, then for every tolerance `eps > 0` there exists
`varsigma > 0` such that `V varsigma` achieves predefined-time approximate convergence at `tp`
with tolerance `eps`. -/
theorem predefinedTimeApproxConv_of_muContraction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Phi : ℝ → ℝ → ℝ → E →L[ℝ] E} {mu : ℝ → ℝ → ℝ → ℝ} {tp eps : ℝ}
    (htp : 0 < tp) (hA : IsTBGBoundA mu tp)
    (hbound : ∀ varsigma t tau : ℝ,
      0 < varsigma → 0 ≤ tau → tau ≤ t → ‖Phi varsigma t tau‖ ≤ mu t tau varsigma)
    (heps : 0 < eps) (v0 : E) (V : ℝ → ℝ → E)
    (hV : ∀ varsigma t : ℝ, 0 < varsigma → 0 ≤ t → V varsigma t = Phi varsigma t 0 v0) :
    ∃ varsigma > 0, AchievesPredefinedTimeApproxConv (V varsigma) tp eps := by
  let delta : ℝ := eps / (‖v0‖ + 1)
  have hdelta : 0 < delta := by positivity
  have hpos_ev : ∀ᶠ varsigma in 𝓝[>] (0 : ℝ), 0 < varsigma := self_mem_nhdsWithin
  have hev := hpos_ev.and (hA.tendsto_tp_zero.eventually (gt_mem_nhds hdelta))
  obtain ⟨varsigma, hvars_pos, hmu_lt⟩ := hev.exists
  refine ⟨varsigma, hvars_pos, ?_⟩
  rw [achievesPredefinedTimeApproxConv_iff_aux]
  refine ⟨htp, heps, fun t ht ↦ ?_, ?_⟩
  · have ht0 : 0 ≤ t := htp.le.trans ht
    rw [hV varsigma t hvars_pos ht0]
    have hmu_le : mu t 0 varsigma ≤ mu tp 0 varsigma :=
      hA.antitone_t 0 varsigma le_rfl hvars_pos htp.le ht0 ht
    calc ‖Phi varsigma t 0 v0‖
        ≤ ‖Phi varsigma t 0‖ * ‖v0‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ mu t 0 varsigma * ‖v0‖ := by gcongr; exact hbound varsigma t 0 hvars_pos le_rfl ht0
      _ ≤ mu tp 0 varsigma * ‖v0‖ := by gcongr
      _ ≤ delta * (‖v0‖ + 1) := by
          gcongr
          linarith
      _ = eps := by simp [delta]; field_simp
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hA.tendsto_atTop 0 varsigma le_rfl hvars_pos).mul_const ‖v0‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
    rw [hV varsigma t hvars_pos ht0]
    calc ‖Phi varsigma t 0 v0‖
        ≤ ‖Phi varsigma t 0‖ * ‖v0‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ mu t 0 varsigma * ‖v0‖ := by gcongr; exact hbound varsigma t 0 hvars_pos le_rfl ht0

/-- Non-degenerate witness for `IsTBGBoundA`, `AdmitsPredefinedTimeMuContraction`, and
`predefinedTimeApproxConv_of_muContraction`: for every `tp > 0`, the exponential contraction
envelope `(t, tau, varsigma) ↦ exp (-(t - tau) / varsigma)` satisfies `IsTBGBoundA`, the scalar
evolution family `(varsigma, t, tau) ↦ exp (-(t - tau) / varsigma) • id` satisfies
`AdmitsPredefinedTimeMuContraction`, and for every `eps > 0` there exists `varsigma > 0` achieving
`AchievesPredefinedTimeApproxConv` on `t ↦ Phi varsigma t 0 1`. -/
theorem isTBGBoundA_exp_witness {tp : ℝ} (htp : 0 < tp) :
    let mu : ℝ → ℝ → ℝ → ℝ := fun t tau varsigma ↦ Real.exp (-(t - tau) / varsigma)
    let Phi : ℝ → ℝ → ℝ → ℝ →L[ℝ] ℝ :=
      fun varsigma t tau ↦ Real.exp (-(t - tau) / varsigma) • ContinuousLinearMap.id ℝ ℝ
    IsTBGBoundA mu tp ∧
      AdmitsPredefinedTimeMuContraction Phi mu tp ∧
      ∀ eps : ℝ, 0 < eps →
        ∃ varsigma > 0,
          AchievesPredefinedTimeApproxConv (fun t ↦ Phi varsigma t 0 1) tp eps := by
  intro mu Phi
  have hA : IsTBGBoundA mu tp :=
    { pos := fun _ _ _ _ _ _ ↦ Real.exp_pos _
      antitone_t := fun tau varsigma _ hvars t₁ _ t₂ _ h12 ↦ by
        simp only [mu, Real.exp_le_exp]
        exact div_le_div_of_nonneg_right (by linarith) hvars.le
      tendsto_atTop := fun tau varsigma _ hvars ↦ by
        have hlim : Tendsto (fun t : ℝ ↦ -(t - tau) / varsigma) atTop atBot := by
          have h1 : Tendsto (fun t : ℝ ↦ (-t + tau) / varsigma) atTop atBot :=
            (tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds).atBot_div_const hvars
          exact h1.congr fun t ↦ by ring
        exact Real.tendsto_exp_atBot.comp hlim
      tendsto_tp_zero := by
        have hlim : Tendsto (fun varsigma : ℝ ↦ -(tp - 0) / varsigma) (𝓝[>] 0) atBot := by
          have h1 : Tendsto (fun varsigma : ℝ ↦ (-tp) * varsigma⁻¹) (𝓝[>] 0) atBot :=
            Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr htp) tendsto_inv_nhdsGT_zero
          exact h1.congr fun varsigma ↦ by simp [div_eq_mul_inv]
        exact Real.tendsto_exp_atBot.comp hlim }
  have hbound : ∀ varsigma t tau : ℝ,
      0 < varsigma → 0 ≤ tau → tau ≤ t → ‖Phi varsigma t tau‖ ≤ mu t tau varsigma := by
    intro varsigma t tau _ _ _
    simp only [Phi, mu, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(t - tau) / varsigma) * ‖ContinuousLinearMap.id ℝ ℝ‖
        ≤ Real.exp (-(t - tau) / varsigma) * 1 := by
          gcongr
          exact ContinuousLinearMap.norm_id_le
      _ = Real.exp (-(t - tau) / varsigma) := mul_one _
  refine ⟨hA, ?_, fun eps heps ↦ ?_⟩
  · rw [admitsPredefinedTimeMuContraction_iff]
    exact ⟨htp, hA, hbound⟩
  · exact predefinedTimeApproxConv_of_muContraction htp hA hbound heps (1 : ℝ)
      (fun varsigma t ↦ Phi varsigma t 0 1) (fun _ _ _ _ ↦ rfl)

end Theorem41

/-! ### Example 4.1: Exponential and Arctangent Generalized TBG Kernels -/

section Example41

/-- Exponential TBG base kernel `μ(t, τ) = exp(-(t - τ))` (`Example 4.1`, `pre9.4.tex:354`). -/
noncomputable def expTBGKernel (t tau : ℝ) : ℝ :=
  Real.exp (-(t - tau))

theorem expTBGKernel_def {t tau : ℝ} :
    expTBGKernel t tau = Real.exp (-(t - tau)) := by
  unfold expTBGKernel
  rfl

/-- Derivative `∂_s μ(0, s) = exp s` for the exponential TBG kernel (`Example 4.1`). -/
noncomputable def expTBG0Deriv (s : ℝ) : ℝ :=
  Real.exp s

theorem expTBG0Deriv_def {s : ℝ} :
    expTBG0Deriv s = Real.exp s := by
  unfold expTBG0Deriv
  rfl

/-- Example 4.1 (`\label{E1}`, `pre9.4.tex:354-355`): The exponential kernel `exp(-(t - τ))`
satisfies conditions `ℬ1)–ℬ3)` (`IsGenTBGBoundB`) for every predefined time `tp > 0`. -/
theorem isGenTBGBoundB_expTBGKernel {tp : ℝ} (htp : 0 < tp) :
    IsGenTBGBoundB expTBGKernel expTBG0Deriv tp where
  mu_pos _ _ _ _ := Real.exp_pos _
  mu0_pos _ _ := Real.exp_pos _
  mu_self tau _ := by simp [expTBGKernel_def]
  cocycle s tau t _ _ _ := by
    simp only [expTBGKernel_def, ← Real.exp_add]
    ring_nf
  cocycle_zero tau t _ _ := by
    simp only [expTBGKernel_def, ← Real.exp_add]
    ring_nf
  hasDerivAt_mu0 s _ := by
    have hfun : (fun r ↦ expTBGKernel 0 r) = Real.exp := by
      ext r
      simp [expTBGKernel_def]
    rw [hfun, expTBG0Deriv_def]
    exact Real.hasDerivAt_exp s
  continuousOn_mu0Deriv := by
    have hfun : expTBG0Deriv = Real.exp := by
      ext s
      simp [expTBG0Deriv_def]
    rw [hfun]
    exact Real.continuous_exp.continuousOn
  log_deriv_ge_one s _ := by
    simp [expTBG0Deriv_def, expTBGKernel_def]
  antitone_t tau _ t₁ _ t₂ _ h12 := by
    simp only [expTBGKernel_def, Real.exp_le_exp]
    linarith
  tendsto_atTop tau _ := by
    have hlim : Tendsto (fun t : ℝ ↦ -(t - tau)) atTop atBot := by
      have h1 : Tendsto (fun t : ℝ ↦ -t + tau) atTop atBot :=
        tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds
      refine h1.congr fun t ↦ ?_
      ring
    have hcomp := Real.tendsto_exp_atBot.comp hlim
    refine hcomp.congr fun t ↦ ?_
    simp [expTBGKernel_def]
  mu_tp_zero_lt_one := by
    simp only [expTBGKernel_def, sub_zero, Real.exp_lt_one_iff]
    linarith

/-- Arctangent TBG scaling function `ϑ(t) = (2 / π) exp(t) (π / 2 + arctan t)`
(`Example 4.1`, `pre9.4.tex:354`). -/
noncomputable def arctanTheta (t : ℝ) : ℝ :=
  (2 / Real.pi) * Real.exp t * (Real.pi / 2 + Real.arctan t)

theorem arctanTheta_def {t : ℝ} :
    arctanTheta t = (2 / Real.pi) * Real.exp t * (Real.pi / 2 + Real.arctan t) := by
  unfold arctanTheta
  rfl

/-- Arctangent TBG base kernel `μ(t, τ) = ϑ(τ) / ϑ(t)` (`Example 4.1`, `pre9.4.tex:355`). -/
noncomputable def arctanTBGKernel (t tau : ℝ) : ℝ :=
  arctanTheta tau / arctanTheta t

theorem arctanTBGKernel_def {t tau : ℝ} :
    arctanTBGKernel t tau = arctanTheta tau / arctanTheta t := by
  unfold arctanTBGKernel
  rfl

/-- Derivative `ϑ'(s) = ∂_s μ(0, s)` for the arctangent TBG kernel (`Example 4.1`). -/
noncomputable def arctanTBG0Deriv (s : ℝ) : ℝ :=
  (2 / Real.pi) * Real.exp s * (Real.pi / 2 + Real.arctan s + 1 / (1 + s ^ 2))

theorem arctanTBG0Deriv_def {s : ℝ} :
    arctanTBG0Deriv s =
      (2 / Real.pi) * Real.exp s * (Real.pi / 2 + Real.arctan s + 1 / (1 + s ^ 2)) := by
  unfold arctanTBG0Deriv
  rfl

/-- Normalization `ϑ(0) = 1` (`Example 4.1`, `pre9.4.tex:354`). -/
theorem arctanTheta_zero : arctanTheta 0 = 1 := by
  simp only [arctanTheta_def, Real.exp_zero, Real.arctan_zero, add_zero, mul_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Positivity `ϑ(t) > 0` for all `t : ℝ`. -/
theorem arctanTheta_pos (t : ℝ) : 0 < arctanTheta t := by
  rw [arctanTheta_def]
  have hpi : 0 < 2 / Real.pi := by positivity [Real.pi_pos]
  have hexp : 0 < Real.exp t := Real.exp_pos t
  have harc : 0 < Real.pi / 2 + Real.arctan t := by linarith [Real.neg_pi_div_two_lt_arctan t]
  positivity

/-- Derivative identity `HasDerivAt arctanTheta (arctanTBG0Deriv s) s`. -/
theorem hasDerivAt_arctanTheta (s : ℝ) : HasDerivAt arctanTheta (arctanTBG0Deriv s) s := by
  have h1 : HasDerivAt (fun r ↦ (2 / Real.pi) * Real.exp r) ((2 / Real.pi) * Real.exp s) s :=
    (Real.hasDerivAt_exp s).const_mul (2 / Real.pi)
  have h2 : HasDerivAt (fun r ↦ Real.pi / 2 + Real.arctan r) (1 / (1 + s ^ 2)) s := by
    simpa [one_div, add_comm] using (Real.hasDerivAt_arctan s).const_add (Real.pi / 2)
  have hprod := h1.mul h2
  have heq : (2 / Real.pi) * Real.exp s * (Real.pi / 2 + Real.arctan s) +
      (2 / Real.pi) * Real.exp s * (1 / (1 + s ^ 2)) = arctanTBG0Deriv s := by
    rw [arctanTBG0Deriv_def]
    ring
  rw [heq] at hprod
  exact hprod

/-- Logarithmic derivative lower bound `ϑ'(s) / ϑ(s) ≥ 1` (`Example 4.1`, `pre9.4.tex:355`). -/
theorem one_le_arctanTBG0Deriv_div (s : ℝ) : 1 ≤ arctanTBG0Deriv s / arctanTheta s := by
  rw [arctanTBG0Deriv_def, arctanTheta_def]
  have hpi : (2 / Real.pi) * Real.exp s ≠ 0 := by positivity [Real.pi_pos]
  have harc : 0 < Real.pi / 2 + Real.arctan s := by linarith [Real.neg_pi_div_two_lt_arctan s]
  have hsq : 0 < 1 + s ^ 2 := by positivity
  rw [mul_div_mul_left _ _ hpi, add_div, div_self harc.ne']
  have hnonneg : 0 ≤ 1 / (1 + s ^ 2) / (Real.pi / 2 + Real.arctan s) := by positivity
  linarith

private theorem arctanTheta_strictMono : StrictMono arctanTheta := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_arctanTheta x).deriv, arctanTBG0Deriv_def]
  have hpi : 0 < 2 / Real.pi := by positivity [Real.pi_pos]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have harc : 0 < Real.pi / 2 + Real.arctan x := by linarith [Real.neg_pi_div_two_lt_arctan x]
  have hsq : 0 < 1 + x ^ 2 := by positivity
  positivity

/-- Example 4.1 (`\label{E1}`, `pre9.4.tex:355`): The arctangent TBG kernel
`μ(t, τ) = ϑ(τ) / ϑ(t)` satisfies conditions `ℬ1)–ℬ3)` (`IsGenTBGBoundB`) for every `tp > 0`. -/
theorem isGenTBGBoundB_arctanTBGKernel {tp : ℝ} (htp : 0 < tp) :
    IsGenTBGBoundB arctanTBGKernel arctanTBG0Deriv tp where
  mu_pos t tau _ _ := div_pos (arctanTheta_pos tau) (arctanTheta_pos t)
  mu0_pos s _ := div_pos (arctanTheta_pos s) (arctanTheta_pos 0)
  mu_self tau _ := by
    rw [arctanTBGKernel_def, div_self (arctanTheta_pos tau).ne']
  cocycle s tau t _ _ _ := by
    simp only [arctanTBGKernel_def]
    have htau : arctanTheta tau ≠ 0 := (arctanTheta_pos tau).ne'
    field_simp
  cocycle_zero tau t _ _ := by
    simp only [arctanTBGKernel_def]
    have ht : arctanTheta t ≠ 0 := (arctanTheta_pos t).ne'
    field_simp
  hasDerivAt_mu0 s _ := by
    have hfun : (fun r ↦ arctanTBGKernel 0 r) = arctanTheta := by
      ext r
      simp [arctanTBGKernel_def, arctanTheta_zero]
    rw [hfun]
    exact hasDerivAt_arctanTheta s
  continuousOn_mu0Deriv := by
    have hfun : arctanTBG0Deriv = fun s ↦
        (2 / Real.pi) * Real.exp s * (Real.pi / 2 + Real.arctan s + 1 / (1 + s ^ 2)) := by
      ext s
      exact arctanTBG0Deriv_def
    rw [hfun]
    refine ((continuous_const.mul Real.continuous_exp).mul ?_).continuousOn
    refine (continuous_const.add Real.continuous_arctan).add ?_
    exact continuous_const.div (continuous_const.add (continuous_pow 2)) fun s ↦ by positivity
  log_deriv_ge_one s _ := by
    have h0 : arctanTBGKernel 0 s = arctanTheta s := by
      simp [arctanTBGKernel_def, arctanTheta_zero]
    rw [h0]
    exact one_le_arctanTBG0Deriv_div s
  antitone_t tau _ t₁ _ t₂ _ h12 := by
    simp only [arctanTBGKernel_def]
    exact div_le_div_of_nonneg_left (arctanTheta_pos tau).le (arctanTheta_pos t₁)
      (arctanTheta_strictMono.monotone h12)
  tendsto_atTop tau _ := by
    have hge : ∀ᶠ t in atTop, Real.exp t ≤ arctanTheta t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [arctanTheta_def]
      have harc : Real.pi / 2 ≤ Real.pi / 2 + Real.arctan t := by
        linarith [Real.arctan_nonneg.2 ht]
      have hmul : (2 / Real.pi) * Real.exp t * (Real.pi / 2) ≤
          (2 / Real.pi) * Real.exp t * (Real.pi / 2 + Real.arctan t) := by
        gcongr
      have hcancel : (2 / Real.pi) * Real.exp t * (Real.pi / 2) = Real.exp t := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
      exact hcancel.symm.trans_le hmul
    have htend : Tendsto arctanTheta atTop atTop :=
      tendsto_atTop_mono' atTop hge Real.tendsto_exp_atTop
    simpa [arctanTBGKernel_def] using tendsto_const_nhds.div_atTop htend
  mu_tp_zero_lt_one := by
    rw [arctanTBGKernel_def, div_lt_one (arctanTheta_pos tp)]
    exact arctanTheta_strictMono htp

end Example41

/-! ### Lemma 4.2: Generalized Grönwall Inequality for `μ_{α, D}` -/

section Lemma42

private lemma mu_eq_div_mu0 {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp a b : ℝ}
    (hB : IsGenTBGBoundB mu mu0Deriv tp) (ha : 0 ≤ a) (hab : a ≤ b) :
    mu b a = mu 0 a / mu 0 b :=
  eq_div_of_mul_eq (hB.mu0_pos b (ha.trans hab)).ne' (hB.cocycle_zero a b ha hab)

private lemma mu0_rpow_mul_mu_rpow {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp a b gamma : ℝ}
    (hB : IsGenTBGBoundB mu mu0Deriv tp) (ha : 0 ≤ a) (hab : a ≤ b) :
    (mu 0 b) ^ gamma * (mu b a) ^ gamma = (mu 0 a) ^ gamma := by
  have hb0 : 0 < mu 0 b := hB.mu0_pos b (ha.trans hab)
  have ha0 : 0 < mu 0 a := hB.mu0_pos a ha
  rw [mu_eq_div_mu0 hB ha hab, Real.div_rpow ha0.le hb0.le,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hb0 gamma).ne']

private lemma hasDerivAt_mu0_rpow {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp p s : ℝ}
    (hB : IsGenTBGBoundB mu mu0Deriv tp) (hs : 0 ≤ s) :
    HasDerivAt (fun r ↦ (mu 0 r) ^ p) (mu0Deriv s * p * (mu 0 s) ^ (p - 1)) s :=
  (hB.hasDerivAt_mu0 s hs).rpow_const (Or.inl (hB.mu0_pos s hs).ne')

private lemma continuousOn_mu0_rpow {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp p : ℝ}
    (hB : IsGenTBGBoundB mu mu0Deriv tp) :
    ContinuousOn (fun r ↦ (mu 0 r) ^ p) (Set.Ici 0) := by
  intro s hs
  exact (hasDerivAt_mu0_rpow hB hs).continuousAt.continuousWithinAt

private lemma continuousOn_genTBGEnvelope_right
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp alpha D tau r : ℝ}
    (hB : IsGenTBGBoundB mu mu0Deriv tp) (htau : 0 ≤ tau) (htaur : tau ≤ r) :
    ContinuousOn (fun s ↦ genTBGEnvelope mu alpha D r s) (Set.Icc tau r) := by
  have hIcc_sub : Set.Icc tau r ⊆ Set.Ici 0 := fun s hs ↦ htau.trans hs.1
  have hcongr : EqOn (fun s ↦ genTBGEnvelope mu alpha D r s)
      (fun s ↦ (D / (mu 0 r) ^ alpha) * (mu 0 s) ^ alpha) (Set.Icc tau r) := by
    intro s hs
    simp only [genTBGEnvelope_apply]
    rw [mu_eq_div_mu0 hB (htau.trans hs.1) hs.2,
      Real.div_rpow (hB.mu0_pos s (htau.trans hs.1)).le (hB.mu0_pos r (htau.trans htaur)).le]
    ring
  exact (continuousOn_const.mul ((continuousOn_mu0_rpow hB).mono hIcc_sub)).congr hcongr

private lemma generalized_gronwall_mu_aux
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp alpha D delta tau T : ℝ}
    (hB : IsGenTBGBoundB mu mu0Deriv tp)
    (_halpha : 0 < alpha) (hD : 0 < D) (hdelta0 : 0 ≤ delta)
    (htau : 0 ≤ tau) (htauT : tau ≤ T)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Set.Icc tau T))
    (hv_int : ∀ t ∈ Set.Icc tau T,
      v t ≤ genTBGEnvelope mu alpha D t tau +
        delta * ∫ s in tau..t, genTBGEnvelope mu alpha D t s * (mu0Deriv s / mu 0 s) * v s) :
    ∀ t ∈ Set.Icc tau T, v t ≤ genTBGEnvelope mu (alpha - D * delta) D t tau := by
  let K : ℝ := delta * D
  let c : ℝ := D * (mu 0 tau) ^ alpha
  let kap : ℝ → ℝ := fun s ↦ mu0Deriv s / mu 0 s
  let vtilde : ℝ → ℝ := fun s ↦ (mu 0 s) ^ alpha * v s
  let g : ℝ → ℝ := fun s ↦ kap s * vtilde s
  have hK : 0 ≤ K := by positivity
  have hIcc_sub : Set.Icc tau T ⊆ Set.Ici 0 := fun s hs ↦ htau.trans hs.1
  have hmu0_cont : ContinuousOn (fun s ↦ mu 0 s) (Set.Icc tau T) :=
    fun s hs ↦ (hB.hasDerivAt_mu0 s (hIcc_sub hs)).continuousAt.continuousWithinAt
  have hkap_cont : ContinuousOn kap (Set.Icc tau T) :=
    (hB.continuousOn_mu0Deriv.mono hIcc_sub).div hmu0_cont
      fun s hs ↦ (hB.mu0_pos s (hIcc_sub hs)).ne'
  have hvtilde_cont : ContinuousOn vtilde (Set.Icc tau T) :=
    ((continuousOn_mu0_rpow hB).mono hIcc_sub).mul hv_cont
  have hg_cont : ContinuousOn g (Set.Icc tau T) := hkap_cont.mul hvtilde_cont
  have hvtilde_le : ∀ t ∈ Set.Icc tau T, vtilde t ≤ c + K * ∫ s in tau..t, g s := by
    intro t ht
    have ht0 : 0 ≤ t := htau.trans ht.1
    have hmu0t : 0 < (mu 0 t) ^ alpha := Real.rpow_pos_of_pos (hB.mu0_pos t ht0) alpha
    have hmul := mul_le_mul_of_nonneg_left (hv_int t ht) hmu0t.le
    have hfirst : (mu 0 t) ^ alpha * genTBGEnvelope mu alpha D t tau = c := by
      simp only [genTBGEnvelope_apply, c]
      calc (mu 0 t) ^ alpha * (D * (mu t tau) ^ alpha)
          = D * ((mu 0 t) ^ alpha * (mu t tau) ^ alpha) := by ring
        _ = D * (mu 0 tau) ^ alpha := by rw [mu0_rpow_mul_mu_rpow hB htau ht.1]
    have hsecond : (mu 0 t) ^ alpha *
        (delta * ∫ s in tau..t, genTBGEnvelope mu alpha D t s * kap s * v s) =
        K * ∫ s in tau..t, g s := by
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
      have hcongr : ∫ s in tau..t,
          ((mu 0 t) ^ alpha * delta) * (genTBGEnvelope mu alpha D t s * kap s * v s) =
          ∫ s in tau..t, K * g s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        simp only [genTBGEnvelope_apply, K, g, vtilde]
        calc ((mu 0 t) ^ alpha * delta) * (D * (mu t s) ^ alpha * kap s * v s)
            = (delta * D) * (kap s * (((mu 0 t) ^ alpha * (mu t s) ^ alpha) * v s)) := by ring
          _ = (delta * D) * (kap s * ((mu 0 s) ^ alpha * v s)) := by
              rw [mu0_rpow_mul_mu_rpow hB (htau.trans hs.1) hs.2]
      rw [hcongr, intervalIntegral.integral_const_mul]
    linarith
  let Psi : ℝ → ℝ := fun t ↦ ∫ s in tau..t, g s
  let H : ℝ → ℝ := fun t ↦ (c + K * Psi t) * (mu 0 t) ^ (-K)
  have hg_int_Icc : IntegrableOn g (Set.Icc tau T) volume := hg_cont.integrableOn_Icc
  have hg_int : IntervalIntegrable g volume tau T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le htauT]
    exact hg_int_Icc
  have hPsi_cont : ContinuousOn Psi (Set.Icc tau T) := by
    have h0 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rwa [uIcc_of_le htauT] : IntegrableOn g (uIcc tau T))
    rwa [uIcc_of_le htauT] at h0
  have hH_cont : ContinuousOn H (Set.Icc tau T) :=
    (continuousOn_const.add (continuousOn_const.mul hPsi_cont)).mul
      ((continuousOn_mu0_rpow hB).mono hIcc_sub)
  have hH_deriv : ∀ x ∈ Set.Ioo tau T, HasDerivAt H
      (K * kap x * (mu 0 x) ^ (-K) * (vtilde x - (c + K * Psi x))) x := by
    intro x hx
    have hx0 : 0 ≤ x := htau.trans hx.1.le
    have hg_int_x : IntervalIntegrable g volume tau x :=
      hg_int.mono_set (by
        rw [uIcc_of_le htauT, uIcc_of_le hx.1.le]
        exact Icc_subset_Icc_right hx.2.le)
    have hmeas_x : StronglyMeasurableAtFilter g (𝓝 x) volume := by
      have h1 := hg_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc x
      have hle : (𝓝 x : Filter ℝ) ≤ 𝓝[Set.Icc tau T] x :=
        le_inf le_rfl (le_principal_iff.mpr (Icc_mem_nhds hx.1 hx.2))
      exact h1.filter_mono hle
    have hPsi_x : HasDerivAt Psi (g x) x :=
      intervalIntegral.integral_hasDerivAt_right hg_int_x hmeas_x
        (hg_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
    have hpow_x := hasDerivAt_mu0_rpow (p := -K) hB hx0
    have hprod := ((hPsi_x.const_mul K).const_add c).mul hpow_x
    have hpow_split : (mu 0 x) ^ (-K - 1) = (mu 0 x) ^ (-K) * (mu 0 x)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add (hB.mu0_pos x hx0), Real.rpow_neg_one]
    have halg : K * g x * (mu 0 x) ^ (-K) +
        (c + K * Psi x) * (mu0Deriv x * (-K) * (mu 0 x) ^ (-K - 1)) =
        K * kap x * (mu 0 x) ^ (-K) * (vtilde x - (c + K * Psi x)) := by
      rw [hpow_split]
      simp only [g, kap, div_eq_mul_inv]
      ring
    rw [halg] at hprod
    exact hprod
  intro t ht
  have ht0 : 0 ≤ t := htau.trans ht.1
  have hH_le : H t ≤ H tau := by
    have hsub := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (φ := fun _ ↦ (0 : ℝ))
      ht.1 (hH_cont.mono (Icc_subset_Icc_right ht.2))
      (fun x hx ↦ (hH_deriv x ⟨hx.1, hx.2.trans_le ht.2⟩).hasDerivWithinAt)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) fun x hx ↦ by
        have hxIcc : x ∈ Set.Icc tau T := ⟨hx.1.le, hx.2.le.trans ht.2⟩
        have hx0 : 0 ≤ x := htau.trans hxIcc.1
        have hkap_pos : 0 < kap x := lt_of_lt_of_le zero_lt_one (hB.log_deriv_ge_one x hx0)
        have hpow_pos : 0 < (mu 0 x) ^ (-K) := Real.rpow_pos_of_pos (hB.mu0_pos x hx0) (-K)
        have hdiff : vtilde x - (c + K * Psi x) ≤ 0 := sub_nonpos.2 (hvtilde_le x hxIcc)
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, sub_nonpos] at hsub
    exact hsub
  have hHtau : H tau = D * (mu 0 tau) ^ (alpha - K) := by
    simp only [H, Psi, intervalIntegral.integral_same, mul_zero, add_zero, c]
    rw [mul_assoc, ← Real.rpow_add (hB.mu0_pos tau htau), ← sub_eq_add_neg]
  have hmu0t_K : 0 < (mu 0 t) ^ K := Real.rpow_pos_of_pos (hB.mu0_pos t ht0) K
  have hmulK := mul_le_mul_of_nonneg_right hH_le hmu0t_K.le
  have hH_cancel : H t * (mu 0 t) ^ K = c + K * Psi t := by
    simp only [H]
    rw [mul_assoc, ← Real.rpow_add (hB.mu0_pos t ht0), neg_add_cancel, Real.rpow_zero, mul_one]
  rw [hH_cancel, hHtau] at hmulK
  have hvtilde_bound : vtilde t ≤ D * (mu 0 tau) ^ (alpha - K) * (mu 0 t) ^ K :=
    (hvtilde_le t ht).trans hmulK
  have hmu0t_a : 0 < (mu 0 t) ^ alpha := Real.rpow_pos_of_pos (hB.mu0_pos t ht0) alpha
  have hdiv := div_le_div_of_nonneg_right hvtilde_bound hmu0t_a.le
  have hlhs : vtilde t / (mu 0 t) ^ alpha = v t := by
    simp only [vtilde]
    exact mul_div_cancel_left₀ _ hmu0t_a.ne'
  have hrhs : D * (mu 0 tau) ^ (alpha - K) * (mu 0 t) ^ K / (mu 0 t) ^ alpha =
      genTBGEnvelope mu (alpha - D * delta) D t tau := by
    have hsplit : (mu 0 t) ^ alpha = (mu 0 t) ^ K * (mu 0 t) ^ (alpha - K) := by
      rw [← Real.rpow_add (hB.mu0_pos t ht0)]
      congr 1
      ring
    rw [hsplit]
    have hk_ne : (mu 0 t) ^ K ≠ 0 := hmu0t_K.ne'
    have hak_ne : (mu 0 t) ^ (alpha - K) ≠ 0 :=
      (Real.rpow_pos_of_pos (hB.mu0_pos t ht0) (alpha - K)).ne'
    calc D * (mu 0 tau) ^ (alpha - K) * (mu 0 t) ^ K / ((mu 0 t) ^ K * (mu 0 t) ^ (alpha - K))
        = D * ((mu 0 tau) ^ (alpha - K) / (mu 0 t) ^ (alpha - K)) := by field_simp
      _ = D * (mu 0 tau / mu 0 t) ^ (alpha - K) := by
          rw [← Real.div_rpow (hB.mu0_pos tau htau).le (hB.mu0_pos t ht0).le]
      _ = genTBGEnvelope mu (alpha - D * delta) D t tau := by
          rw [← mu_eq_div_mu0 hB htau ht.1, genTBGEnvelope_apply]
          dsimp [K]
          congr 2
          ring
  rw [hlhs, hrhs] at hdiv
  exact hdiv

/-- Lemma 4.2 (`\label{LV}`, `pre9.4.tex:375-414`): Generalized Grönwall inequality for the
TBG envelope `μ_{α,D}(t, τ) = D μ(t, τ)^α`. If `v` is continuous and nonnegative on `[τ, T]`
(`0 ≤ τ ≤ T`) and satisfies
`v(t) ≤ μ_{α,D}(t, τ) + δ ∫_τ^t μ_{α,D}(t, s) (∂_s μ(0, s) / μ(0, s)) v(s) ds`
with `0 ≤ δ < α / D`, then `v(t) ≤ μ_{α - D δ, D}(t, τ)` for all `t ∈ [τ, T]`. -/
theorem generalized_gronwall_mu
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp alpha D delta tau T : ℝ}
    (hB : IsGenTBGBoundB mu mu0Deriv tp)
    (halpha : 0 < alpha) (hD : 0 < D) (hdelta0 : 0 ≤ delta) (_hdelta : delta < alpha / D)
    (htau : 0 ≤ tau) (htauT : tau ≤ T)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Set.Icc tau T))
    (_hv_nonneg : ∀ t ∈ Set.Icc tau T, 0 ≤ v t)
    (hv_int : ∀ t ∈ Set.Icc tau T,
      v t ≤ genTBGEnvelope mu alpha D t tau +
        delta * ∫ s in tau..t, genTBGEnvelope mu alpha D t s * (mu0Deriv s / mu 0 s) * v s) :
    ∀ t ∈ Set.Icc tau T, v t ≤ genTBGEnvelope mu (alpha - D * delta) D t tau :=
  generalized_gronwall_mu_aux hB halpha hD hdelta0 htau htauT hv_cont hv_int

end Lemma42

/-! ### Integral Envelope Identity and Theorem 4.3: Perturbed Contraction -/

section Theorem43

private lemma integral_genTBGEnvelope_mul_logDeriv
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp alpha D tau t : ℝ}
    (hB : IsGenTBGBoundB mu mu0Deriv tp)
    (halpha : 0 < alpha) (hD : 0 < D) (htau : 0 ≤ tau) (htaut : tau ≤ t) :
    ∫ s in tau..t, genTBGEnvelope mu alpha D t s * (mu0Deriv s / mu 0 s) =
      (D / alpha) * (1 - (mu t tau) ^ alpha) := by
  have ht0 : 0 ≤ t := htau.trans htaut
  let c0 : ℝ := D / (alpha * (mu 0 t) ^ alpha)
  let F : ℝ → ℝ := fun s ↦ c0 * (mu 0 s) ^ alpha
  have hderiv : ∀ s ∈ uIcc tau t,
      HasDerivAt F (genTBGEnvelope mu alpha D t s * (mu0Deriv s / mu 0 s)) s := by
    intro s hs
    rw [uIcc_of_le htaut] at hs
    have hs0 : 0 ≤ s := htau.trans hs.1
    have hd := (hasDerivAt_mu0_rpow (p := alpha) hB hs0).const_mul c0
    have hmu0s : mu 0 s ≠ 0 := (hB.mu0_pos s hs0).ne'
    have hmu0t : (mu 0 t) ^ alpha ≠ 0 := (Real.rpow_pos_of_pos (hB.mu0_pos t ht0) alpha).ne'
    have hpow : (mu 0 s) ^ (alpha - 1) = (mu 0 s) ^ alpha * (mu 0 s)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add (hB.mu0_pos s hs0), Real.rpow_neg_one]
    have halg : c0 * (mu0Deriv s * alpha * (mu 0 s) ^ (alpha - 1)) =
        genTBGEnvelope mu alpha D t s * (mu0Deriv s / mu 0 s) := by
      rw [hpow, genTBGEnvelope_apply, mu_eq_div_mu0 hB hs0 hs.2,
        Real.div_rpow (hB.mu0_pos s hs0).le (hB.mu0_pos t ht0).le]
      simp only [c0, div_eq_mul_inv]
      have ha_ne : alpha ≠ 0 := halpha.ne'
      field_simp
    rw [halg] at hd
    exact hd
  have hint : IntervalIntegrable
      (fun s ↦ genTBGEnvelope mu alpha D t s * (mu0Deriv s / mu 0 s)) volume tau t := by
    have hIcc_sub : Set.Icc tau t ⊆ Set.Ici 0 := fun s hs ↦ htau.trans hs.1
    have hmu0_cont : ContinuousOn (fun s ↦ mu 0 s) (Set.Icc tau t) :=
      fun s hs ↦ (hB.hasDerivAt_mu0 s (hIcc_sub hs)).continuousAt.continuousWithinAt
    have hkap_cont : ContinuousOn (fun s ↦ mu0Deriv s / mu 0 s) (Set.Icc tau t) :=
      (hB.continuousOn_mu0Deriv.mono hIcc_sub).div hmu0_cont
        fun s hs ↦ (hB.mu0_pos s (hIcc_sub hs)).ne'
    have hprod := (continuousOn_genTBGEnvelope_right (alpha := alpha) (D := D) hB htau htaut).mul
      hkap_cont
    rw [← uIcc_of_le htaut] at hprod
    exact hprod.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, c0]
  have hmu0t : (mu 0 t) ^ alpha ≠ 0 := (Real.rpow_pos_of_pos (hB.mu0_pos t ht0) alpha).ne'
  rw [mu_eq_div_mu0 hB htau htaut,
    Real.div_rpow (hB.mu0_pos tau htau).le (hB.mu0_pos t ht0).le]
  field_simp

private lemma integral_genTBGEnvelope_le_div
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp alpha D tau t : ℝ}
    (hB : IsGenTBGBoundB mu mu0Deriv tp)
    (halpha : 0 < alpha) (hD : 0 < D) (htau : 0 ≤ tau) (htaut : tau ≤ t) :
    ∫ s in tau..t, genTBGEnvelope mu alpha D t s ≤ D / alpha := by
  have hIcc_sub : Set.Icc tau t ⊆ Set.Ici 0 := fun s hs ↦ htau.trans hs.1
  have hmu0_cont : ContinuousOn (fun s ↦ mu 0 s) (Set.Icc tau t) :=
    fun s hs ↦ (hB.hasDerivAt_mu0 s (hIcc_sub hs)).continuousAt.continuousWithinAt
  have hkap_cont : ContinuousOn (fun s ↦ mu0Deriv s / mu 0 s) (Set.Icc tau t) :=
    (hB.continuousOn_mu0Deriv.mono hIcc_sub).div hmu0_cont
      fun s hs ↦ (hB.mu0_pos s (hIcc_sub hs)).ne'
  have henv_cont := continuousOn_genTBGEnvelope_right (alpha := alpha) (D := D) hB htau htaut
  have hmono := intervalIntegral.integral_mono_on htaut
    (ContinuousOn.intervalIntegrable (μ := volume) (by rw [uIcc_of_le htaut]; exact henv_cont))
    (ContinuousOn.intervalIntegrable (μ := volume)
      (by rw [uIcc_of_le htaut]; exact henv_cont.mul hkap_cont))
    fun s hs ↦ by
      have henv_nonneg : 0 ≤ genTBGEnvelope mu alpha D t s := by
        rw [genTBGEnvelope_apply]
        have hpos := hB.mu_pos t s (htau.trans hs.1) hs.2
        positivity
      calc genTBGEnvelope mu alpha D t s
          = genTBGEnvelope mu alpha D t s * 1 := (mul_one _).symm
        _ ≤ genTBGEnvelope mu alpha D t s * (mu0Deriv s / mu 0 s) := by
            gcongr
            exact hB.log_deriv_ge_one s (htau.trans hs.1)
  simp only [Pi.mul_apply] at hmono
  rw [integral_genTBGEnvelope_mul_logDeriv hB halpha hD htau htaut] at hmono
  have hpow_nonneg : 0 ≤ (mu t tau) ^ alpha :=
    (Real.rpow_pos_of_pos (hB.mu_pos t tau htau htaut) alpha).le
  have hsub_le : 1 - (mu t tau) ^ alpha ≤ 1 := by linarith
  calc ∫ s in tau..t, genTBGEnvelope mu alpha D t s
      ≤ (D / alpha) * (1 - (mu t tau) ^ alpha) := hmono
    _ ≤ (D / alpha) * 1 := by gcongr
    _ = D / alpha := mul_one _

private lemma norm_volterra_integral_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Phi : ℝ → ℝ → E →L[ℝ] E} {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ}
    {tp alpha D delta tau r : ℝ}
    (hB : IsGenTBGBoundB mu mu0Deriv tp) (hD : 0 < D) (hdelta0 : 0 ≤ delta)
    (hPhi_bound : ∀ t s : ℝ, 0 ≤ s → s ≤ t → ‖Phi t s‖ ≤ genTBGEnvelope mu alpha D t s)
    (htau : 0 ≤ tau) (htaur : tau ≤ r)
    {Atilde : ℝ → E →L[ℝ] E} (hAtilde_bound : ∀ s ∈ Set.Icc tau r, ‖Atilde s‖ ≤ delta)
    {Gamma : ℝ → ℝ → E →L[ℝ] E}
    (hGamma_cont : ContinuousOn (fun s ↦ Gamma s tau) (Set.Icc tau r)) :
    ‖∫ s in tau..r, Phi r s * Atilde s * Gamma s tau‖ ≤
      delta * ∫ s in tau..r,
        genTBGEnvelope mu alpha D r s * (mu0Deriv s / mu 0 s) * ‖Gamma s tau‖ := by
  have hIcc_sub : Set.Icc tau r ⊆ Set.Ici 0 := fun s hs ↦ htau.trans hs.1
  have hmu0_cont : ContinuousOn (fun s ↦ mu 0 s) (Set.Icc tau r) :=
    fun s hs ↦ (hB.hasDerivAt_mu0 s (hIcc_sub hs)).continuousAt.continuousWithinAt
  have hkap_cont : ContinuousOn (fun s ↦ mu0Deriv s / mu 0 s) (Set.Icc tau r) :=
    (hB.continuousOn_mu0Deriv.mono hIcc_sub).div hmu0_cont
      fun s hs ↦ (hB.mu0_pos s (hIcc_sub hs)).ne'
  have henv_cont := continuousOn_genTBGEnvelope_right (alpha := alpha) (D := D) hB htau htaur
  have hmono := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun s ↦ Phi r s * Atilde s * Gamma s tau) htaur
    (g := fun s ↦ delta * (genTBGEnvelope mu alpha D r s * (mu0Deriv s / mu 0 s) * ‖Gamma s tau‖))
    (Eventually.of_forall fun s hs ↦ ?_)
    (ContinuousOn.intervalIntegrable (μ := volume) (by
      rw [uIcc_of_le htaur]
      exact continuousOn_const.mul
        ((henv_cont.mul hkap_cont).mul hGamma_cont.norm)))
  · rwa [intervalIntegral.integral_const_mul] at hmono
  · have hsIcc : s ∈ Set.Icc tau r := ⟨hs.1.le, hs.2⟩
    have henv_nonneg : 0 ≤ genTBGEnvelope mu alpha D r s := by
      rw [genTBGEnvelope_apply]
      have hpos := hB.mu_pos r s (htau.trans hs.1.le) hs.2
      positivity
    have hstep1 : genTBGEnvelope mu alpha D r s * delta ≤
        genTBGEnvelope mu alpha D r s * (mu0Deriv s / mu 0 s) * delta := by
      calc genTBGEnvelope mu alpha D r s * delta
          = (genTBGEnvelope mu alpha D r s * 1) * delta := by ring
        _ ≤ (genTBGEnvelope mu alpha D r s * (mu0Deriv s / mu 0 s)) * delta := by
            gcongr
            exact hB.log_deriv_ge_one s (htau.trans hs.1.le)
    calc ‖Phi r s * Atilde s * Gamma s tau‖
        ≤ ‖Phi r s * Atilde s‖ * ‖Gamma s tau‖ :=
          ContinuousLinearMap.opNorm_comp_le (Phi r s * Atilde s) (Gamma s tau)
      _ ≤ (‖Phi r s‖ * ‖Atilde s‖) * ‖Gamma s tau‖ :=
          mul_le_mul_of_nonneg_right
            (ContinuousLinearMap.opNorm_comp_le (Phi r s) (Atilde s)) (norm_nonneg _)
      _ ≤ genTBGEnvelope mu alpha D r s * delta * ‖Gamma s tau‖ := by
          gcongr
          · exact hPhi_bound r s (htau.trans hs.1.le) hs.2
          · exact hAtilde_bound s hsIcc
      _ ≤ genTBGEnvelope mu alpha D r s * (mu0Deriv s / mu 0 s) * delta * ‖Gamma s tau‖ :=
          mul_le_mul_of_nonneg_right hstep1 (norm_nonneg _)
      _ = delta * (genTBGEnvelope mu alpha D r s * (mu0Deriv s / mu 0 s) * ‖Gamma s tau‖) := by
          ring

private def triSet (T : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}

private lemma isCompact_triSet (T : ℝ) : IsCompact (triSet T) := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := T))).of_isClosed_subset ?_ ?_
  · have hc1 : IsClosed {p : ℝ × ℝ | (0 : ℝ) ≤ p.1} := isClosed_le continuous_const continuous_fst
    have hc2 : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2} := isClosed_le continuous_fst continuous_snd
    have hc3 : IsClosed {p : ℝ × ℝ | p.2 ≤ T} := isClosed_le continuous_snd continuous_const
    exact hc1.inter (hc2.inter hc3)
  · intro p hp
    exact ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩

private instance instCompactSpaceTriSet (T : ℝ) : CompactSpace (triSet T) :=
  isCompact_iff_compactSpace.mp (isCompact_triSet T)

private noncomputable def projTri (T : ℝ) (hT : 0 ≤ T) (p : ℝ × ℝ) : triSet T :=
  let a := max 0 (min T p.1)
  let b := max 0 (min T p.2)
  ⟨(min a ((a + b) / 2), max b ((a + b) / 2)), by
    have ha0 : 0 ≤ a := le_max_left _ _
    have haT : a ≤ T := max_le hT (min_le_left _ _)
    have hb0 : 0 ≤ b := le_max_left _ _
    have hbT : b ≤ T := max_le hT (min_le_left _ _)
    refine ⟨le_min ha0 (by linarith), ?_, max_le hbT (by linarith)⟩
    exact (min_le_right _ _).trans (le_max_right _ _)⟩

private lemma continuous_projTri (T : ℝ) (hT : 0 ≤ T) : Continuous (projTri T hT) := by
  refine Continuous.subtype_mk ?_ _
  have ha : Continuous fun p : ℝ × ℝ ↦ max 0 (min T p.1) :=
    continuous_const.max (continuous_const.min continuous_fst)
  have hb : Continuous fun p : ℝ × ℝ ↦ max 0 (min T p.2) :=
    continuous_const.max (continuous_const.min continuous_snd)
  have hm : Continuous fun p : ℝ × ℝ ↦
      (max 0 (min T p.1) + max 0 (min T p.2)) / 2 :=
    (ha.add hb).div_const 2
  exact (ha.min hm).prodMk (hb.max hm)

private lemma projTri_of_mem {T : ℝ} (hT : 0 ≤ T) {p : ℝ × ℝ} (hp : p ∈ triSet T) :
    (projTri T hT p : ℝ × ℝ) = p := by
  have ha : max 0 (min T p.1) = p.1 := by
    rw [min_eq_right (hp.2.1.trans hp.2.2), max_eq_right hp.1]
  have hb : max 0 (min T p.2) = p.2 := by
    rw [min_eq_right hp.2.2, max_eq_right (hp.1.trans hp.2.1)]
  ext <;> simp [projTri, ha, hb] <;> linarith [hp.2.1]

private lemma continuous_parametric_intervalIntegral_tri
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) {F : triSet T → ℝ → E}
    (hF : Continuous (Function.uncurry F)) :
    Continuous fun q : triSet T ↦ ∫ s in q.1.1..q.1.2, F q s := by
  rw [Metric.continuous_iff]
  intro q₀ eps heps
  have hcomp : IsCompact ((Set.univ : Set (triSet T)) ×ˢ Set.Icc (0 : ℝ) T) :=
    isCompact_univ.prod isCompact_Icc
  have hcontOn : ContinuousOn (Function.uncurry F)
      ((Set.univ : Set (triSet T)) ×ˢ Set.Icc (0 : ℝ) T) := hF.continuousOn
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcontOn
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let eta : ℝ := eps / (2 * (T + 1))
  have heta : 0 < eta := by positivity
  have hunif : UniformContinuousOn (Function.uncurry F)
      ((Set.univ : Set (triSet T)) ×ˢ Set.Icc (0 : ℝ) T) :=
    hcomp.uniformContinuousOn_of_continuous hcontOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨d1, hd1_pos, hd1⟩ := hunif eta heta
  let d : ℝ := min (d1 / 2) (eps / (4 * M'))
  refine ⟨d, lt_min (half_pos hd1_pos) (by positivity), fun q hq ↦ ?_⟩
  rcases lt_min_iff.mp hq with ⟨hq_half, hq_eps⟩
  have hq_d1 : dist q q₀ < d1 := lt_trans hq_half (half_lt_self hd1_pos)
  have hcoord1 : |q.1.1 - q₀.1.1| ≤ dist q q₀ := by
    rw [← Real.dist_eq, Subtype.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have hcoord2 : |q.1.2 - q₀.1.2| ≤ dist q q₀ := by
    rw [← Real.dist_eq, Subtype.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  have hint_q : IntervalIntegrable (fun s ↦ F q s) volume q.1.1 q.1.2 :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hint_q0 : IntervalIntegrable (fun s ↦ F q₀ s) volume q.1.1 q.1.2 :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hsplit : (∫ s in q.1.1..q.1.2, F q s) - (∫ s in q₀.1.1..q₀.1.2, F q₀ s) =
      (∫ s in q.1.1..q.1.2, (F q s - F q₀ s)) +
      ((∫ s in q₀.1.2..q.1.2, F q₀ s) - (∫ s in q₀.1.1..q.1.1, F q₀ s)) := by
    have hcont_q0 : Continuous fun s ↦ F q₀ s := hF.comp (continuous_const.prodMk continuous_id)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_q0.intervalIntegrable (μ := volume) q₀.1.1 q.1.1)
      (hcont_q0.intervalIntegrable (μ := volume) q.1.1 q.1.2)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_q0.intervalIntegrable (μ := volume) q₀.1.1 q₀.1.2)
      (hcont_q0.intervalIntegrable (μ := volume) q₀.1.2 q.1.2)
    have h12 : (∫ s in q₀.1.1..q.1.1, F q₀ s) + ∫ s in q.1.1..q.1.2, F q₀ s =
        (∫ s in q₀.1.1..q₀.1.2, F q₀ s) + ∫ s in q₀.1.2..q.1.2, F q₀ s := h1.trans h2.symm
    rw [intervalIntegral.integral_sub hint_q hint_q0, sub_eq_iff_eq_add]
    calc ∫ s in q.1.1..q.1.2, F q s
        = (∫ s in q.1.1..q.1.2, F q s) - (∫ s in q.1.1..q.1.2, F q₀ s) +
            ((∫ s in q₀.1.1..q.1.1, F q₀ s) + ∫ s in q.1.1..q.1.2, F q₀ s) -
            ∫ s in q₀.1.1..q.1.1, F q₀ s := by abel
      _ = (∫ s in q.1.1..q.1.2, F q s) - (∫ s in q.1.1..q.1.2, F q₀ s) +
            ((∫ s in q₀.1.1..q₀.1.2, F q₀ s) + ∫ s in q₀.1.2..q.1.2, F q₀ s) -
            ∫ s in q₀.1.1..q.1.1, F q₀ s := by rw [h12]
      _ = ((∫ s in q.1.1..q.1.2, F q s) - ∫ s in q.1.1..q.1.2, F q₀ s) +
            ((∫ s in q₀.1.2..q.1.2, F q₀ s) - ∫ s in q₀.1.1..q.1.1, F q₀ s) +
            ∫ s in q₀.1.1..q₀.1.2, F q₀ s := by abel
  have hterm1 : ‖∫ s in q.1.1..q.1.2, (F q s - F q₀ s)‖ ≤ eta * |q.1.2 - q.1.1| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le q.2.2.1] at hs
    have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨q.2.1.trans hs.1.le, hs.2.trans q.2.2.2⟩
    have hdist_prod : dist (q, s) (q₀, s) < d1 := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hq_d1
    have hlt := hd1 (q, s) ⟨trivial, hsIcc⟩ (q₀, s) ⟨trivial, hsIcc⟩ hdist_prod
    exact (dist_eq_norm _ _).symm.trans_le hlt.le
  have hterm1' : ‖∫ s in q.1.1..q.1.2, (F q s - F q₀ s)‖ < eps / 2 := by
    have habs_le : |q.1.2 - q.1.1| ≤ T := by
      rw [abs_of_nonneg (sub_nonneg.2 q.2.2.1)]
      linarith [q.2.1, q.2.2.2]
    calc ‖∫ s in q.1.1..q.1.2, (F q s - F q₀ s)‖
        ≤ eta * |q.1.2 - q.1.1| := hterm1
      _ ≤ eta * T := by gcongr
      _ < eta * (T + 1) := by gcongr; linarith
      _ = eps / 2 := by simp [eta]; field_simp
  have hterm2 : ‖∫ s in q₀.1.2..q.1.2, F q₀ s‖ ≤ M' * |q.1.2 - q₀.1.2| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_uIcc : s ∈ uIcc q₀.1.2 q.1.2 := Ioc_subset_Icc_self hs
    have hsIcc : s ∈ Set.Icc (0 : ℝ) T := by
      rcases le_total q₀.1.2 q.1.2 with hle | hle
      · rw [uIcc_of_le hle] at hs_uIcc
        exact ⟨(q₀.2.1.trans q₀.2.2.1).trans hs_uIcc.1, hs_uIcc.2.trans q.2.2.2⟩
      · rw [uIcc_of_ge hle] at hs_uIcc
        exact ⟨(q.2.1.trans q.2.2.1).trans hs_uIcc.1, hs_uIcc.2.trans q₀.2.2.2⟩
    exact (hM (q₀, s) ⟨trivial, hsIcc⟩).trans (le_max_left _ _)
  have hterm3 : ‖∫ s in q₀.1.1..q.1.1, F q₀ s‖ ≤ M' * |q.1.1 - q₀.1.1| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_uIcc : s ∈ uIcc q₀.1.1 q.1.1 := Ioc_subset_Icc_self hs
    have hsIcc : s ∈ Set.Icc (0 : ℝ) T := by
      rcases le_total q₀.1.1 q.1.1 with hle | hle
      · rw [uIcc_of_le hle] at hs_uIcc
        exact ⟨q₀.2.1.trans hs_uIcc.1, hs_uIcc.2.trans (q.2.2.1.trans q.2.2.2)⟩
      · rw [uIcc_of_ge hle] at hs_uIcc
        exact ⟨q.2.1.trans hs_uIcc.1, hs_uIcc.2.trans (q₀.2.2.1.trans q₀.2.2.2)⟩
    exact (hM (q₀, s) ⟨trivial, hsIcc⟩).trans (le_max_left _ _)
  rw [dist_eq_norm, hsplit]
  have hM'_ne : M' ≠ 0 := hM'.ne'
  have hb2 : M' * |q.1.2 - q₀.1.2| ≤ M' * (eps / (4 * M')) :=
    mul_le_mul_of_nonneg_left (hcoord2.trans hq_eps.le) hM'.le
  have hb3 : M' * |q.1.1 - q₀.1.1| ≤ M' * (eps / (4 * M')) :=
    mul_le_mul_of_nonneg_left (hcoord1.trans hq_eps.le) hM'.le
  calc ‖(∫ s in q.1.1..q.1.2, (F q s - F q₀ s)) +
        ((∫ s in q₀.1.2..q.1.2, F q₀ s) - (∫ s in q₀.1.1..q.1.1, F q₀ s))‖
      ≤ ‖∫ s in q.1.1..q.1.2, (F q s - F q₀ s)‖ +
        ‖(∫ s in q₀.1.2..q.1.2, F q₀ s) - (∫ s in q₀.1.1..q.1.1, F q₀ s)‖ := norm_add_le _ _
    _ ≤ ‖∫ s in q.1.1..q.1.2, (F q s - F q₀ s)‖ +
        (‖∫ s in q₀.1.2..q.1.2, F q₀ s‖ + ‖∫ s in q₀.1.1..q.1.1, F q₀ s‖) :=
        add_le_add_right (norm_sub_le _ _) _
    _ < eps / 2 + (M' * (eps / (4 * M')) + M' * (eps / (4 * M'))) := by linarith
    _ = eps := by field_simp; ring

/-- Theorem 4.3 (`\label{thr}`, `pre9.4.tex:361-372, 418-453`): Robustness of generalized
TBG contraction under bounded time-varying perturbations `Atilde` with `‖Atilde t‖ ≤ δ < α / D`.
Via Banach's fixed-point theorem (`ContractingWith`) on `C(triSet T, E →L[ℝ] E)`, there exists
a unique continuous Volterra propagator `Gamma` on `0 ≤ τ ≤ t ≤ T` solving
`Gamma(t, τ) = Phi(t, τ) + ∫_τ^t Phi(t, s) Atilde(s) Gamma(s, τ) ds`, and by Lemma 4.2 it
satisfies `‖Gamma(t, τ)‖ ≤ μ_{α - D δ, D}(t, τ)`. -/
theorem contraction_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Phi : ℝ → ℝ → E →L[ℝ] E} {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ}
    {tp alpha D delta T : ℝ}
    (halpha : 0 < alpha) (hD : 0 < D) (hB : IsGenTBGBoundB mu mu0Deriv tp)
    (hPhi_bound : ∀ t tau : ℝ, 0 ≤ tau → tau ≤ t → ‖Phi t tau‖ ≤ genTBGEnvelope mu alpha D t tau)
    (hPhi_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Phi p.2 p.1)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T})
    {Atilde : ℝ → E →L[ℝ] E}
    (hAtilde_cont : ContinuousOn Atilde (Set.Icc 0 T))
    (hdelta0 : 0 ≤ delta) (hdelta : delta < alpha / D)
    (hAtilde_bound : ∀ t ∈ Set.Icc 0 T, ‖Atilde t‖ ≤ delta)
    (hT : 0 ≤ T) :
    ∃ Gamma : ℝ → ℝ → E →L[ℝ] E,
      ContinuousOn (fun p : ℝ × ℝ ↦ Gamma p.2 p.1)
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T} ∧
      (∀ tau t : ℝ, 0 ≤ tau → tau ≤ t → t ≤ T →
        Gamma t tau = Phi t tau + ∫ s in tau..t, Phi t s * Atilde s * Gamma s tau) ∧
      (∀ Gamma' : ℝ → ℝ → E →L[ℝ] E,
        ContinuousOn (fun p : ℝ × ℝ ↦ Gamma' p.2 p.1)
          {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T} →
        (∀ tau t : ℝ, 0 ≤ tau → tau ≤ t → t ≤ T →
          Gamma' t tau = Phi t tau + ∫ s in tau..t, Phi t s * Atilde s * Gamma' s tau) →
        ∀ tau t : ℝ, 0 ≤ tau → tau ≤ t → t ≤ T → Gamma' t tau = Gamma t tau) ∧
      (∀ tau t : ℝ, 0 ≤ tau → tau ≤ t → t ≤ T →
        ‖Gamma t tau‖ ≤ genTBGEnvelope mu (alpha - D * delta) D t tau) := by
  let clampT : ℝ → ℝ := fun s ↦ max 0 (min T s)
  have hclampT_cont : Continuous clampT := continuous_const.max (continuous_const.min continuous_id)
  have hclampT_mem : ∀ s : ℝ, clampT s ∈ Set.Icc 0 T :=
    fun s ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hclampT_eq : ∀ s ∈ Set.Icc 0 T, clampT s = s :=
    fun s hs ↦ by simp [clampT, min_eq_right hs.2, max_eq_right hs.1]
  let Phi_ext : ℝ × ℝ → E →L[ℝ] E := fun p ↦ Phi (projTri T hT p).1.2 (projTri T hT p).1.1
  have hPhi_ext_cont : Continuous Phi_ext :=
    hPhi_cont.comp_continuous (continuous_subtype_val.comp (continuous_projTri T hT))
      fun p ↦ (projTri T hT p).2
  let Atilde_ext : ℝ → E →L[ℝ] E := fun s ↦ Atilde (clampT s)
  have hAtilde_ext_cont : Continuous Atilde_ext :=
    hAtilde_cont.comp_continuous hclampT_cont hclampT_mem
  let opL : C(triSet T, E →L[ℝ] E) → C(triSet T, E →L[ℝ] E) := fun U ↦
    ⟨fun q ↦ Phi q.1.2 q.1.1 +
        ∫ s in q.1.1..q.1.2, Phi_ext (s, q.1.2) * Atilde_ext s * U (projTri T hT (q.1.1, s)), by
      have h1 : Continuous fun q : triSet T ↦ Phi q.1.2 q.1.1 :=
        hPhi_cont.comp_continuous continuous_subtype_val fun q ↦ q.2
      have hq_val_cont : Continuous fun p : triSet T × ℝ ↦ (p.1 : ℝ × ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have h2 : Continuous (Function.uncurry fun (q : triSet T) (s : ℝ) ↦
          Phi_ext (s, q.1.2) * Atilde_ext s * U (projTri T hT (q.1.1, s))) := by
        have hp1 : Continuous fun p : triSet T × ℝ ↦ Phi_ext (p.2, p.1.1.2) :=
          hPhi_ext_cont.comp (continuous_snd.prodMk (continuous_snd.comp hq_val_cont))
        have hp2 : Continuous fun p : triSet T × ℝ ↦ Atilde_ext p.2 :=
          hAtilde_ext_cont.comp continuous_snd
        have hp3 : Continuous fun p : triSet T × ℝ ↦ U (projTri T hT (p.1.1.1, p.2)) :=
          U.continuous.comp ((continuous_projTri T hT).comp
            ((continuous_fst.comp hq_val_cont).prodMk continuous_snd))
        exact (hp1.mul hp2).mul hp3
      exact h1.add (continuous_parametric_intervalIntegral_tri hT h2)⟩
  let K : ℝ≥0 := ⟨delta * D / alpha, by positivity⟩
  have hK_lt : K < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    change delta * D / alpha < 1
    rw [div_lt_one halpha, mul_comm]
    exact (lt_div_iff₀' hD).mp hdelta
  have hopL_contr : ContractingWith K opL := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun U₁ U₂ ↦ ?_⟩
    rw [dist_eq_norm (opL U₁) (opL U₂), ContinuousMap.norm_le _ (by positivity)]
    intro q
    rw [ContinuousMap.sub_apply]
    have hdiff : opL U₁ q - opL U₂ q =
        ∫ s in q.1.1..q.1.2,
          Phi_ext (s, q.1.2) * Atilde_ext s * (U₁ (projTri T hT (q.1.1, s)) -
            U₂ (projTri T hT (q.1.1, s))) := by
      simp only [opL, ContinuousMap.coe_mk, add_sub_add_left_eq_sub]
      have hint1 : IntervalIntegrable (fun s ↦
          Phi_ext (s, q.1.2) * Atilde_ext s * U₁ (projTri T hT (q.1.1, s))) volume q.1.1 q.1.2 :=
        (((hPhi_ext_cont.comp (continuous_id.prodMk continuous_const)).mul hAtilde_ext_cont).mul
          (U₁.continuous.comp ((continuous_projTri T hT).comp
            (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun s ↦
          Phi_ext (s, q.1.2) * Atilde_ext s * U₂ (projTri T hT (q.1.1, s))) volume q.1.1 q.1.2 :=
        (((hPhi_ext_cont.comp (continuous_id.prodMk continuous_const)).mul hAtilde_ext_cont).mul
          (U₂.continuous.comp ((continuous_projTri T hT).comp
            (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← mul_sub]
    rw [hdiff]
    have henv_cont := continuousOn_genTBGEnvelope_right (alpha := alpha) (D := D) hB q.2.1 q.2.2.1
    have hmono := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun s ↦ Phi_ext (s, q.1.2) * Atilde_ext s *
        (U₁ (projTri T hT (q.1.1, s)) - U₂ (projTri T hT (q.1.1, s))))
      q.2.2.1
      (g := fun s ↦ genTBGEnvelope mu alpha D q.1.2 s * (delta * ‖U₁ - U₂‖))
      (Eventually.of_forall fun s hs ↦ ?_)
      (ContinuousOn.intervalIntegrable (μ := volume) (by
        rw [uIcc_of_le q.2.2.1]
        exact henv_cont.mul continuousOn_const))
    · calc ‖∫ s in q.1.1..q.1.2,
              Phi_ext (s, q.1.2) * Atilde_ext s *
                (U₁ (projTri T hT (q.1.1, s)) - U₂ (projTri T hT (q.1.1, s)))‖
          ≤ ∫ s in q.1.1..q.1.2, genTBGEnvelope mu alpha D q.1.2 s * (delta * ‖U₁ - U₂‖) := hmono
        _ = (∫ s in q.1.1..q.1.2, genTBGEnvelope mu alpha D q.1.2 s) * (delta * ‖U₁ - U₂‖) :=
            intervalIntegral.integral_mul_const _ _
        _ ≤ (D / alpha) * (delta * ‖U₁ - U₂‖) := by
            gcongr
            exact integral_genTBGEnvelope_le_div hB halpha hD q.2.1 q.2.2.1
        _ = (K : ℝ) * dist U₁ U₂ := by
            rw [dist_eq_norm U₁ U₂]
            change (D / alpha) * (delta * ‖U₁ - U₂‖) = (delta * D / alpha) * ‖U₁ - U₂‖
            ring
    · have hs_mem : (s, q.1.2) ∈ triSet T := ⟨q.2.1.trans hs.1.le, hs.2, q.2.2.2⟩
      have hsIcc : s ∈ Set.Icc 0 T := ⟨q.2.1.trans hs.1.le, hs.2.trans q.2.2.2⟩
      have hPhi_eq : Phi_ext (s, q.1.2) = Phi q.1.2 s := by
        simp [Phi_ext, projTri_of_mem hT hs_mem]
      have hAtilde_eq : Atilde_ext s = Atilde s := by
        simp [Atilde_ext, hclampT_eq s hsIcc]
      rw [hPhi_eq, hAtilde_eq]
      calc ‖Phi q.1.2 s * Atilde s *
              (U₁ (projTri T hT (q.1.1, s)) - U₂ (projTri T hT (q.1.1, s)))‖
          ≤ ‖Phi q.1.2 s * Atilde s‖ *
              ‖(U₁ - U₂) (projTri T hT (q.1.1, s))‖ :=
            ContinuousLinearMap.opNorm_comp_le (Phi q.1.2 s * Atilde s) _
        _ ≤ (‖Phi q.1.2 s‖ * ‖Atilde s‖) *
              ‖(U₁ - U₂) (projTri T hT (q.1.1, s))‖ :=
            mul_le_mul_of_nonneg_right
              (ContinuousLinearMap.opNorm_comp_le (Phi q.1.2 s) (Atilde s)) (norm_nonneg _)
        _ ≤ genTBGEnvelope mu alpha D q.1.2 s * (delta * ‖U₁ - U₂‖) := by
            rw [mul_assoc]
            refine mul_le_mul (hPhi_bound q.1.2 s hs_mem.1 hs_mem.2.1)
              (mul_le_mul (hAtilde_bound s hsIcc) (ContinuousMap.norm_coe_le_norm (U₁ - U₂) _)
                (norm_nonneg _) hdelta0)
              (by positivity) ?_
            rw [genTBGEnvelope_apply]
            have hpos := hB.mu_pos q.1.2 s hs_mem.1 hs_mem.2.1
            positivity
  let U_fp : C(triSet T, E →L[ℝ] E) := hopL_contr.fixedPoint opL
  have hU_fp : opL U_fp = U_fp := hopL_contr.fixedPoint_isFixedPt
  let Gamma : ℝ → ℝ → E →L[ℝ] E := fun t tau ↦ U_fp (projTri T hT (tau, t))
  have hGamma_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Gamma p.2 p.1) (triSet T) :=
    (U_fp.continuous.comp (continuous_projTri T hT)).continuousOn
  have hGamma_volterra : ∀ tau t : ℝ, 0 ≤ tau → tau ≤ t → t ≤ T →
      Gamma t tau = Phi t tau + ∫ s in tau..t, Phi t s * Atilde s * Gamma s tau := by
    intro tau t htau htaut htT
    let q : triSet T := ⟨(tau, t), ⟨htau, htaut, htT⟩⟩
    have hq_proj : projTri T hT (tau, t) = q := Subtype.ext (projTri_of_mem hT q.2)
    have hq_eq : Gamma t tau = U_fp q := by
      dsimp [Gamma]
      rw [hq_proj]
    rw [hq_eq, ← hU_fp]
    simp only [opL, ContinuousMap.coe_mk]
    refine congrArg (Phi t tau + ·) ?_
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le htaut] at hs
    have hs_mem : (s, t) ∈ triSet T := ⟨htau.trans hs.1, hs.2, htT⟩
    have hsIcc : s ∈ Set.Icc 0 T := ⟨htau.trans hs.1, hs.2.trans htT⟩
    have hPhi_eq : Phi_ext (s, t) = Phi t s := by simp [Phi_ext, projTri_of_mem hT hs_mem]
    have hAtilde_eq : Atilde_ext s = Atilde s := by simp [Atilde_ext, hclampT_eq s hsIcc]
    have hGamma_eq : U_fp (projTri T hT (tau, s)) = Gamma s tau := rfl
    rw [hPhi_eq, hAtilde_eq, hGamma_eq]
  refine ⟨Gamma, hGamma_cont, hGamma_volterra, ?_, ?_⟩
  · intro Gamma' hGamma'_cont hGamma'_volt tau t htau htaut htT
    let U' : C(triSet T, E →L[ℝ] E) :=
      ⟨fun q ↦ Gamma' q.1.2 q.1.1, hGamma'_cont.comp_continuous continuous_subtype_val fun q ↦ q.2⟩
    have hU'_fp : Function.IsFixedPt opL U' := by
      refine ContinuousMap.ext fun q ↦ ?_
      simp only [opL, ContinuousMap.coe_mk, U']
      rw [hGamma'_volt q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2]
      refine congrArg (Phi q.1.2 q.1.1 + ·) ?_
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le q.2.2.1] at hs
      have hs_mem : (s, q.1.2) ∈ triSet T := ⟨q.2.1.trans hs.1, hs.2, q.2.2.2⟩
      have hs_mem2 : (q.1.1, s) ∈ triSet T := ⟨q.2.1, hs.1, hs.2.trans q.2.2.2⟩
      have hsIcc : s ∈ Set.Icc 0 T := ⟨q.2.1.trans hs.1, hs.2.trans q.2.2.2⟩
      have hPhi_eq : Phi_ext (s, q.1.2) = Phi q.1.2 s := by simp [Phi_ext, projTri_of_mem hT hs_mem]
      have hAtilde_eq : Atilde_ext s = Atilde s := by simp [Atilde_ext, hclampT_eq s hsIcc]
      have hU'_eq : Gamma' (projTri T hT (q.1.1, s)).1.2 (projTri T hT (q.1.1, s)).1.1 =
          Gamma' s q.1.1 := by
        simp [projTri_of_mem hT hs_mem2]
      rw [hPhi_eq, hAtilde_eq, hU'_eq]
    have hU'_eq_fp : U' = U_fp := hopL_contr.fixedPoint_unique hU'_fp
    let q : triSet T := ⟨(tau, t), ⟨htau, htaut, htT⟩⟩
    have hq_proj : projTri T hT (tau, t) = q := Subtype.ext (projTri_of_mem hT q.2)
    have hq_val := congrArg (fun W : C(triSet T, E →L[ℝ] E) ↦ W q) hU'_eq_fp
    dsimp [Gamma]
    rw [hq_proj]
    exact hq_val
  · intro tau t htau htaut htT
    have hGamma_line : ContinuousOn (fun r ↦ Gamma r tau) (Set.Icc tau T) :=
      hGamma_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun r hr ↦ ⟨htau, hr.1, hr.2⟩
    refine generalized_gronwall_mu hB halpha hD hdelta0 hdelta htau (htaut.trans htT)
      hGamma_line.norm (fun _ _ ↦ norm_nonneg _) (fun r hr ↦ ?_) t ⟨htaut, htT⟩
    rw [hGamma_volterra tau r htau hr.1 hr.2]
    refine (norm_add_le _ _).trans (add_le_add (hPhi_bound r tau htau hr.1) ?_)
    exact norm_volterra_integral_le hB hD hdelta0 hPhi_bound htau hr.1
      (fun s hs ↦ hAtilde_bound s ⟨htau.trans hs.1, hs.2.trans hr.2⟩)
      (hGamma_line.mono (Icc_subset_Icc_right hr.2))

/-- Boundary case `δ = α / D` of Theorem 4.3 (`\label{thr}`, `pre9.4.tex:363-370`):
any continuous Volterra solution `Gamma` with `‖Atilde t‖ ≤ α / D` satisfies `‖Gamma t tau‖ ≤ D`
for all `0 ≤ tau ≤ t ≤ T`. -/
theorem contraction_perturbation_boundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Phi : ℝ → ℝ → E →L[ℝ] E} {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ}
    {tp alpha D T : ℝ}
    (halpha : 0 < alpha) (hD : 0 < D) (hB : IsGenTBGBoundB mu mu0Deriv tp)
    (hPhi_bound : ∀ t tau : ℝ, 0 ≤ tau → tau ≤ t → ‖Phi t tau‖ ≤ genTBGEnvelope mu alpha D t tau)
    {Atilde : ℝ → E →L[ℝ] E}
    (hAtilde_bound : ∀ t ∈ Set.Icc 0 T, ‖Atilde t‖ ≤ alpha / D)
    {Gamma : ℝ → ℝ → E →L[ℝ] E}
    (hGamma_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Gamma p.2 p.1)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T})
    (hGamma_volterra : ∀ tau t : ℝ, 0 ≤ tau → tau ≤ t → t ≤ T →
      Gamma t tau = Phi t tau + ∫ s in tau..t, Phi t s * Atilde s * Gamma s tau) :
    ∀ tau t : ℝ, 0 ≤ tau → tau ≤ t → t ≤ T → ‖Gamma t tau‖ ≤ D := by
  intro tau t htau htaut htT
  let delta : ℝ := alpha / D
  have hdelta0 : 0 ≤ delta := by positivity
  have hGamma_line : ContinuousOn (fun r ↦ Gamma r tau) (Set.Icc tau T) :=
    hGamma_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun r hr ↦ ⟨htau, hr.1, hr.2⟩
  have hbound := generalized_gronwall_mu_aux hB halpha hD hdelta0 htau (htaut.trans htT)
    hGamma_line.norm (fun r hr ↦ ?_) t ⟨htaut, htT⟩
  · have hzero : alpha - D * delta = 0 := by
      simp only [delta]
      field_simp
      ring
    rw [hzero, genTBGEnvelope_apply, Real.rpow_zero, mul_one] at hbound
    exact hbound
  · rw [hGamma_volterra tau r htau hr.1 hr.2]
    refine (norm_add_le _ _).trans (add_le_add (hPhi_bound r tau htau hr.1) ?_)
    exact norm_volterra_integral_le hB hD hdelta0 hPhi_bound htau hr.1
      (fun s hs ↦ hAtilde_bound s ⟨htau.trans hs.1, hs.2.trans hr.2⟩)
      (hGamma_line.mono (Icc_subset_Icc_right hr.2))

end Theorem43

/-! ### Theorems 4.4, 4.5, and 4.6: Lyapunov Stability and Bounded Disturbances -/

section Theorems44To46

private lemma achievesPredefinedTimeApproxConv_of_lyapunov_envelope
    {X : Type*} [NormedAddCommGroup X]
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp beta D c eps : ℝ}
    (htp : 0 < tp) (hB : IsGenTBGBoundB mu mu0Deriv tp)
    (hbeta : 0 < beta) (hD : 0 < D) (hc : 0 < c) (heps : 0 < eps)
    {V : X → ℝ} (hV_coercive : ∀ y : X, c * ‖y‖ ^ 2 ≤ V y)
    {x : ℝ → X}
    (hV_decay : ∀ t : ℝ, 0 ≤ t → V (x t) ≤ genTBGEnvelope mu beta D t 0 * V (x 0))
    (hV_tp : genTBGEnvelope mu beta D tp 0 * V (x 0) ≤ c * eps ^ 2) :
    AchievesPredefinedTimeApproxConv x tp eps := by
  have hV0_nonneg : 0 ≤ V (x 0) := le_trans (by positivity) (hV_coercive (x 0))
  rw [achievesPredefinedTimeApproxConv_iff_aux]
  refine ⟨htp, heps, fun t ht ↦ ?_, ?_⟩
  · have ht0 : 0 ≤ t := htp.le.trans ht
    have hmu_le : mu t 0 ≤ mu tp 0 := hB.antitone_t 0 le_rfl htp.le ht0 ht
    have hmu_pos : 0 < mu t 0 := hB.mu_pos t 0 le_rfl ht0
    have henv_le : genTBGEnvelope mu beta D t 0 ≤ genTBGEnvelope mu beta D tp 0 := by
      simp only [genTBGEnvelope_apply]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hmu_pos.le hmu_le hbeta.le) hD.le
    have hsq : c * ‖x t‖ ^ 2 ≤ c * eps ^ 2 := by
      calc c * ‖x t‖ ^ 2 ≤ V (x t) := hV_coercive (x t)
        _ ≤ genTBGEnvelope mu beta D t 0 * V (x 0) := hV_decay t ht0
        _ ≤ genTBGEnvelope mu beta D tp 0 * V (x 0) := by gcongr
        _ ≤ c * eps ^ 2 := hV_tp
    have hsq' : ‖x t‖ ^ 2 ≤ eps ^ 2 := le_of_mul_le_mul_left hsq hc
    nlinarith [norm_nonneg (x t)]
  · have hlim_rpow : Tendsto (fun t : ℝ ↦ (mu t 0) ^ beta) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hbeta.ne'] using
        (Real.continuousAt_rpow_const 0 beta (Or.inr hbeta.le)).tendsto.comp
          (hB.tendsto_atTop 0 le_rfl)
    have hlim_sq : Tendsto (fun t : ℝ ↦ ‖x t‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hlim_rpow.const_mul (D * V (x 0) / c))
        (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
      have hle : c * ‖x t‖ ^ 2 ≤ D * (mu t 0) ^ beta * V (x 0) := by
        simpa [genTBGEnvelope_apply] using (hV_coercive (x t)).trans (hV_decay t ht0)
      rw [div_mul_eq_mul_div, le_div_iff₀' hc]
      linarith
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
    simp only [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun t ↦ ?_
    exact Real.sqrt_sq (norm_nonneg (x t))

/-- Theorem 4.4 (`\label{vcx}`, `pre9.4.tex:456-468`): Given a coercive Lyapunov function
`V(y) ≥ c ‖y‖²` (`c > 0`) and perturbed TBG decay
`V(x_α(t)) ≤ μ_{α - D δ, D}(t, 0) V(x_α(0))` (`0 ≤ δ < α / D`), for every tolerance `eps > 0`
there exists a sufficiently large gain `α > D δ` such that `x_α` achieves predefined-time
approximate convergence at `tp` with tolerance `eps`. -/
theorem lyapunov_approxConv_of_perturbed_contraction
    {X : Type*} [NormedAddCommGroup X]
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp D delta c eps : ℝ}
    (htp : 0 < tp) (hB : IsGenTBGBoundB mu mu0Deriv tp)
    (hD : 0 < D) (hdelta0 : 0 ≤ delta) (hc : 0 < c) (heps : 0 < eps)
    {V : X → ℝ} (hV_coercive : ∀ y : X, c * ‖y‖ ^ 2 ≤ V y)
    (x0 : X) (x : ℝ → ℝ → X)
    (hx0 : ∀ alpha : ℝ, x alpha 0 = x0)
    (hx_decay : ∀ alpha : ℝ, 0 < alpha → delta < alpha / D →
      ∀ t : ℝ, 0 ≤ t →
        V (x alpha t) ≤ genTBGEnvelope mu (alpha - D * delta) D t 0 * V (x alpha 0)) :
    ∃ alpha > 0, delta < alpha / D ∧ AchievesPredefinedTimeApproxConv (x alpha) tp eps := by
  have hV0_nonneg : 0 ≤ V x0 := le_trans (by positivity) (hV_coercive x0)
  have hmu_pos : 0 < mu tp 0 := hB.mu_pos tp 0 le_rfl htp.le
  have hmu_lt1 : mu tp 0 < 1 := hB.mu_tp_zero_lt_one
  have htend_beta : Tendsto (fun beta : ℝ ↦ (mu tp 0) ^ beta) atTop (𝓝 0) :=
    tendsto_rpow_atTop_of_base_lt_one (mu tp 0) (by linarith) hmu_lt1
  have htend_env : Tendsto (fun beta : ℝ ↦ genTBGEnvelope mu beta D tp 0 * V x0) atTop (𝓝 0) := by
    have h1 := (htend_beta.const_mul D).mul_const (V x0)
    simpa [genTBGEnvelope_apply, mul_assoc] using h1
  have htol : 0 < c * eps ^ 2 := by positivity
  have hev : ∀ᶠ beta in atTop, genTBGEnvelope mu beta D tp 0 * V x0 < c * eps ^ 2 :=
    htend_env.eventually (gt_mem_nhds htol)
  obtain ⟨beta, hbeta_pos, hbeta_lt⟩ := (eventually_gt_atTop (0 : ℝ) |>.and hev).exists
  let alpha : ℝ := D * delta + beta
  have halpha_pos : 0 < alpha := by positivity
  have hdelta_lt : delta < alpha / D := by
    rw [lt_div_iff₀' hD]
    dsimp [alpha]
    linarith
  have hbeta_eq : alpha - D * delta = beta := by
    dsimp [alpha]
    ring
  refine ⟨alpha, halpha_pos, hdelta_lt, ?_⟩
  refine achievesPredefinedTimeApproxConv_of_lyapunov_envelope htp hB hbeta_pos hD hc heps
    hV_coercive (fun t ht0 ↦ ?_) ?_
  · have hdec := hx_decay alpha halpha_pos hdelta_lt t ht0
    rw [hbeta_eq] at hdec
    simpa [hx0 alpha] using hdec
  · rw [hx0 alpha]
    exact hbeta_lt.le

/-- Theorem 4.5 (`\label{thbound}`, `pre9.4.tex:475-492`): If `Phi` admits a generalized TBG
contraction with parameters `(α, D)` and `V(t) = Phi(t, τ) v₀ + ∫_τ^t Phi(t, s) F(s) ds` with
`‖F(s)‖ ≤ Mhat` (`Mhat ≥ 0`), then for all `t ≥ τ ≥ 0`:
1. `‖V(t)‖ ≤ μ_{α,D}(t, τ) ‖v₀‖ + D Mhat / α`,
2. `‖V(t)‖ ≤ D ‖v₀‖ + D Mhat / α` (uniform boundedness), and
3. for every `r > 0`, eventually `‖V(t)‖ ≤ D Mhat / α + r` as `t → ∞`. -/
theorem bounded_solution_of_muContraction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Phi : ℝ → ℝ → E →L[ℝ] E} {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ}
    {tp alpha D Mhat tau : ℝ}
    (halpha : 0 < alpha) (hD : 0 < D) (hB : IsGenTBGBoundB mu mu0Deriv tp)
    (hPhi_bound : ∀ t s : ℝ, 0 ≤ s → s ≤ t → ‖Phi t s‖ ≤ genTBGEnvelope mu alpha D t s)
    (hMhat : 0 ≤ Mhat) (htau : 0 ≤ tau)
    {F : ℝ → E} (hF_bound : ∀ s ∈ Set.Ici tau, ‖F s‖ ≤ Mhat)
    (v0 : E) (V : ℝ → E)
    (hV : ∀ t : ℝ, tau ≤ t → V t = Phi t tau v0 + ∫ s in tau..t, Phi t s (F s)) :
    (∀ t : ℝ, tau ≤ t → ‖V t‖ ≤ genTBGEnvelope mu alpha D t tau * ‖v0‖ + D * Mhat / alpha) ∧
    (∀ t : ℝ, tau ≤ t → ‖V t‖ ≤ D * ‖v0‖ + D * Mhat / alpha) ∧
    (∀ r : ℝ, 0 < r → ∀ᶠ t in Filter.atTop, ‖V t‖ ≤ D * Mhat / alpha + r) := by
  have hmain : ∀ t : ℝ, tau ≤ t →
      ‖V t‖ ≤ genTBGEnvelope mu alpha D t tau * ‖v0‖ + D * Mhat / alpha := by
    intro t htaut
    rw [hV t htaut]
    have h1 : ‖Phi t tau v0‖ ≤ genTBGEnvelope mu alpha D t tau * ‖v0‖ := by
      calc ‖Phi t tau v0‖ ≤ ‖Phi t tau‖ * ‖v0‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ genTBGEnvelope mu alpha D t tau * ‖v0‖ := by
            gcongr
            exact hPhi_bound t tau htau htaut
    have h2 : ‖∫ s in tau..t, Phi t s (F s)‖ ≤ D * Mhat / alpha := by
      have henv_cont := continuousOn_genTBGEnvelope_right (alpha := alpha) (D := D) hB htau htaut
      have hmono := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun s ↦ Phi t s (F s)) htaut
        (g := fun s ↦ genTBGEnvelope mu alpha D t s * Mhat)
        (Eventually.of_forall fun s hs ↦ ?_)
        (ContinuousOn.intervalIntegrable (μ := volume) (by
          rw [uIcc_of_le htaut]
          exact henv_cont.mul continuousOn_const))
      · rw [intervalIntegral.integral_mul_const] at hmono
        have hint_le := integral_genTBGEnvelope_le_div hB halpha hD htau htaut
        calc ‖∫ s in tau..t, Phi t s (F s)‖
            ≤ (∫ s in tau..t, genTBGEnvelope mu alpha D t s) * Mhat := hmono
          _ ≤ (D / alpha) * Mhat := by gcongr
          _ = D * Mhat / alpha := by ring
      · have hs_tau : tau ≤ s := hs.1.le
        calc ‖Phi t s (F s)‖ ≤ ‖Phi t s‖ * ‖F s‖ := ContinuousLinearMap.le_opNorm (Phi t s) (F s)
          _ ≤ genTBGEnvelope mu alpha D t s * Mhat := by
              gcongr
              · rw [genTBGEnvelope_apply]
                have hpos := hB.mu_pos t s (htau.trans hs_tau) hs.2
                positivity
              · exact hPhi_bound t s (htau.trans hs_tau) hs.2
              · exact hF_bound s hs_tau
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  refine ⟨hmain, fun t htaut ↦ ?_, fun r hr ↦ ?_⟩
  · have hmu_le : mu t tau ≤ 1 := by
      calc mu t tau ≤ mu tau tau := hB.antitone_t tau htau le_rfl htaut htaut
        _ = 1 := hB.mu_self tau htau
    have hmu_pos : 0 < mu t tau := hB.mu_pos t tau htau htaut
    have henv_le : genTBGEnvelope mu alpha D t tau ≤ D := by
      simp only [genTBGEnvelope_apply]
      calc D * (mu t tau) ^ alpha ≤ D * (1 : ℝ) ^ alpha := by gcongr
        _ = D := by simp
    calc ‖V t‖ ≤ genTBGEnvelope mu alpha D t tau * ‖v0‖ + D * Mhat / alpha := hmain t htaut
      _ ≤ D * ‖v0‖ + D * Mhat / alpha := by gcongr
  · have hlim_rpow : Tendsto (fun t : ℝ ↦ (mu t tau) ^ alpha) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow halpha.ne'] using
        (Real.continuousAt_rpow_const 0 alpha (Or.inr halpha.le)).tendsto.comp
          (hB.tendsto_atTop tau htau)
    have hlim_env : Tendsto (fun t : ℝ ↦ genTBGEnvelope mu alpha D t tau * ‖v0‖) atTop (𝓝 0) := by
      have h1 := (hlim_rpow.const_mul D).mul_const ‖v0‖
      simpa [genTBGEnvelope_apply, mul_assoc] using h1
    filter_upwards [eventually_ge_atTop tau, hlim_env.eventually (gt_mem_nhds hr)] with t htaut hlt
    linarith [hmain t htaut]

/-- Theorem 4.6 (`\label{vax}`, `pre9.4.tex:495-503`): Given a coercive Lyapunov function
`V(y) ≥ c ‖y‖²` (`c > 0`) satisfying
`V(x(t)) ≤ μ_{α,D}(t, 0) V(x(0)) + D Mhat / α` for all `t ≥ 0`, the trajectory `x` achieves
predefined-time neighborhood convergence to `0` at `tp` with exact radius
`R = √((D Mhat / α + μ_{α,D}(tp, 0) V(x(0))) / c)`. -/
theorem lyapunov_neighborhood_conv_of_bounded_disturbance
    {X : Type*} [NormedAddCommGroup X]
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp alpha D Mhat c : ℝ}
    (htp : 0 < tp) (hB : IsGenTBGBoundB mu mu0Deriv tp)
    (halpha : 0 < alpha) (hD : 0 < D) (hMhat : 0 ≤ Mhat) (hc : 0 < c)
    {V : X → ℝ} (hV_coercive : ∀ y : X, c * ‖y‖ ^ 2 ≤ V y)
    {x : ℝ → X}
    (hV_bound : ∀ t : ℝ, 0 ≤ t →
      V (x t) ≤ genTBGEnvelope mu alpha D t 0 * V (x 0) + D * Mhat / alpha) :
    AchievesPredefinedTimeNeighborhoodConv x 0 tp
      (Real.sqrt ((D * Mhat / alpha + genTBGEnvelope mu alpha D tp 0 * V (x 0)) / c)) := by
  have hV0_nonneg : 0 ≤ V (x 0) := le_trans (by positivity) (hV_coercive (x 0))
  have hmu_tp_pos : 0 < mu tp 0 := hB.mu_pos tp 0 le_rfl htp.le
  have henv_tp_nonneg : 0 ≤ genTBGEnvelope mu alpha D tp 0 := by
    rw [genTBGEnvelope_apply]
    positivity
  have hrad_nonneg :
      0 ≤ (D * Mhat / alpha + genTBGEnvelope mu alpha D tp 0 * V (x 0)) / c := by
    positivity
  rw [achievesPredefinedTimeNeighborhoodConv_iff]
  refine ⟨htp, Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := htp.le.trans ht
  have hmu_le : mu t 0 ≤ mu tp 0 := hB.antitone_t 0 le_rfl htp.le ht0 ht
  have hmu_pos : 0 < mu t 0 := hB.mu_pos t 0 le_rfl ht0
  have henv_le : genTBGEnvelope mu alpha D t 0 ≤ genTBGEnvelope mu alpha D tp 0 := by
    simp only [genTBGEnvelope_apply]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hmu_pos.le hmu_le halpha.le) hD.le
  have hsq : c * ‖x t - 0‖ ^ 2 ≤
      D * Mhat / alpha + genTBGEnvelope mu alpha D tp 0 * V (x 0) := by
    rw [sub_zero]
    calc c * ‖x t‖ ^ 2 ≤ V (x t) := hV_coercive (x t)
      _ ≤ genTBGEnvelope mu alpha D t 0 * V (x 0) + D * Mhat / alpha := hV_bound t ht0
      _ ≤ genTBGEnvelope mu alpha D tp 0 * V (x 0) + D * Mhat / alpha := by gcongr
      _ = D * Mhat / alpha + genTBGEnvelope mu alpha D tp 0 * V (x 0) := add_comm _ _
  have hsq' : ‖x t - 0‖ ^ 2 ≤
      (D * Mhat / alpha + genTBGEnvelope mu alpha D tp 0 * V (x 0)) / c :=
    (le_div_iff₀' hc).mpr hsq
  exact (Real.le_sqrt (norm_nonneg _) hrad_nonneg).mpr hsq'

/-- Quantified companion to Theorem 4.6 (`\label{vax}`, `pre9.4.tex:495-503`): Given a coercive
Lyapunov function `V(y) ≥ c ‖y‖²` (`c > 0`) and a family of trajectories `x α` with shared initial
state `x α 0 = x0` satisfying `V(x_α(t)) ≤ μ_{α,D}(t, 0) V(x_α(0)) + D Mhat / α` for all
`α > 0` and `t ≥ 0`, for every `eps > 0` there exists a sufficiently large gain `α > 0` such that
`x α` achieves predefined-time neighborhood convergence to `0` at `tp` with radius
`R = √((D Mhat / α + eps) / c)`. -/
theorem lyapunov_neighborhood_conv_of_bounded_disturbance_exists_alpha
    {X : Type*} [NormedAddCommGroup X]
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp D Mhat c : ℝ}
    (htp : 0 < tp) (hB : IsGenTBGBoundB mu mu0Deriv tp)
    (hD : 0 < D) (hMhat : 0 ≤ Mhat) (hc : 0 < c)
    {V : X → ℝ} (hV_coercive : ∀ y : X, c * ‖y‖ ^ 2 ≤ V y)
    (x0 : X) (x : ℝ → ℝ → X)
    (hx0 : ∀ alpha : ℝ, x alpha 0 = x0)
    (hx_bound : ∀ alpha : ℝ, 0 < alpha → ∀ t : ℝ, 0 ≤ t →
      V (x alpha t) ≤ genTBGEnvelope mu alpha D t 0 * V (x alpha 0) + D * Mhat / alpha) :
    ∀ eps : ℝ, 0 < eps →
      ∃ alpha > 0, AchievesPredefinedTimeNeighborhoodConv (x alpha) 0 tp
        (Real.sqrt ((D * Mhat / alpha + eps) / c)) := by
  intro eps heps
  have hmu_pos : 0 < mu tp 0 := hB.mu_pos tp 0 le_rfl htp.le
  have hmu_lt1 : mu tp 0 < 1 := hB.mu_tp_zero_lt_one
  have htend_alpha : Tendsto (fun alpha : ℝ ↦ (mu tp 0) ^ alpha) atTop (𝓝 0) :=
    tendsto_rpow_atTop_of_base_lt_one (mu tp 0) (by linarith) hmu_lt1
  have htend_env : Tendsto (fun alpha : ℝ ↦ genTBGEnvelope mu alpha D tp 0 * V x0)
      atTop (𝓝 0) := by
    have h1 := (htend_alpha.const_mul D).mul_const (V x0)
    simpa [genTBGEnvelope_apply, mul_assoc] using h1
  have hev : ∀ᶠ alpha in atTop, genTBGEnvelope mu alpha D tp 0 * V x0 < eps :=
    htend_env.eventually (gt_mem_nhds heps)
  obtain ⟨alpha, halpha_pos, halpha_lt⟩ := (eventually_gt_atTop (0 : ℝ) |>.and hev).exists
  refine ⟨alpha, halpha_pos, ?_⟩
  have hbase := lyapunov_neighborhood_conv_of_bounded_disturbance htp hB halpha_pos hD hMhat hc
    hV_coercive (hx_bound alpha halpha_pos)
  rw [achievesPredefinedTimeNeighborhoodConv_iff] at hbase ⊢
  refine ⟨htp, Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  refine (hbase.2.2 t ht).trans (Real.sqrt_le_sqrt ?_)
  rw [hx0 alpha]
  gcongr

/-- Non-degenerate joint-hypothesis witness for `contraction_perturbation`,
`lyapunov_approxConv_of_perturbed_contraction`, `bounded_solution_of_muContraction`, and
`lyapunov_neighborhood_conv_of_bounded_disturbance` (`tp = 1`, `alpha = 2`, `D = delta = 1`). -/
theorem tbg_perturbation_and_boundedness_witness :
    let Phi : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
      fun t tau ↦ Real.exp (-2 * (t - tau)) • ContinuousLinearMap.id ℝ ℝ
    let Atilde : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let u : ℝ → ℝ := fun t ↦ Real.exp (-2 * t) + (1 / 2 : ℝ) * (1 - Real.exp (-2 * t))
    IsGenTBGBoundB expTBGKernel expTBG0Deriv 1 ∧
      (∃ Gamma : ℝ → ℝ → ℝ →L[ℝ] ℝ,
        ContinuousOn (fun p : ℝ × ℝ ↦ Gamma p.2 p.1) {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} ∧
        (∀ tau t : ℝ, 0 ≤ tau → tau ≤ t → t ≤ 1 →
          Gamma t tau = Phi t tau + ∫ s in tau..t, Phi t s * Atilde s * Gamma s tau) ∧
        (∀ tau t : ℝ, 0 ≤ tau → tau ≤ t → t ≤ 1 →
          ‖Gamma t tau‖ ≤ genTBGEnvelope expTBGKernel (2 - 1 * 1) 1 t tau) ∧
        Gamma 0 0 1 ≠ 0) ∧
      (∃ alpha > 0, (1 : ℝ) < alpha / 1 ∧
        AchievesPredefinedTimeApproxConv (fun t ↦ Real.exp (-(alpha - 1) * t)) 1 (1 / 2)) ∧
      u 0 = 1 ∧
      (∀ t : ℝ, 0 ≤ t → u t = Phi t 0 1 + ∫ s in 0..t, Phi t s 1) ∧
      (∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ genTBGEnvelope expTBGKernel 2 1 t 0 * 1 + 1 / 2) ∧
      (∀ᶠ t in Filter.atTop, ‖u t‖ ≤ 1 / 2 + 1 / 4) ∧
      AchievesPredefinedTimeNeighborhoodConv u 0 1
        (Real.sqrt (1 / 2 + genTBGEnvelope expTBGKernel 2 1 1 0 * (u 0) ^ 2)) := by
  intro Phi Atilde u
  have hB : IsGenTBGBoundB expTBGKernel expTBG0Deriv 1 := isGenTBGBoundB_expTBGKernel zero_lt_one
  have hcoercive : ∀ y : ℝ, 1 * ‖y‖ ^ 2 ≤ y ^ 2 := fun y ↦ by simp [Real.norm_eq_abs]
  have hPhi_bound :
      ∀ t tau : ℝ, 0 ≤ tau → tau ≤ t → ‖Phi t tau‖ ≤ genTBGEnvelope expTBGKernel 2 1 t tau :=
    fun t tau _ _ ↦ by
      simp only [Phi, genTBGEnvelope_apply, expTBGKernel_def, one_mul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
        (Real.exp_pos _).le).trans_eq (by rw [mul_one]; congr 1; ring)
  have hPhi_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Phi p.2 p.1)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_snd.sub continuous_fst))).smul
      continuous_const).continuousOn
  obtain ⟨Gamma, hG_cont, hG_volt, _, hG_bound⟩ :=
    contraction_perturbation (tp := 1) (alpha := 2) (D := 1) (delta := 1) (T := 1)
      zero_lt_two zero_lt_one hB hPhi_bound hPhi_cont continuousOn_const zero_le_one
      (by norm_num) (fun _ _ ↦ ContinuousLinearMap.norm_id_le) zero_le_one
  have hG_ne : Gamma 0 0 1 ≠ 0 := by
    have h0 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hG_volt 0 0 le_rfl le_rfl zero_le_one)
    rw [intervalIntegral.integral_same, add_zero] at h0
    simp only [Phi, sub_self, mul_zero, Real.exp_zero, one_smul, ContinuousLinearMap.id_apply] at h0
    rw [h0]; exact one_ne_zero
  have hApprox : ∃ alpha > 0, (1 : ℝ) < alpha / 1 ∧
      AchievesPredefinedTimeApproxConv (fun t ↦ Real.exp (-(alpha - 1) * t)) 1 (1 / 2) := by
    refine lyapunov_approxConv_of_perturbed_contraction (X := ℝ) (mu := expTBGKernel)
      (mu0Deriv := expTBG0Deriv) (tp := 1) (D := 1) (delta := 1) (c := 1) (eps := 1 / 2)
      zero_lt_one hB zero_lt_one zero_le_one zero_lt_one (by norm_num) hcoercive (1 : ℝ)
      (fun alpha t ↦ Real.exp (-(alpha - 1) * t)) (fun _ ↦ by simp) fun a _ ha t ht0 ↦ ?_
    have ha1 : 0 < a - 1 := by linarith
    simp only [genTBGEnvelope_apply, expTBGKernel_def, sub_zero, mul_zero, Real.exp_zero,
      one_pow, one_mul, mul_one, ← Real.exp_mul]
    rw [← Real.exp_nat_mul, Real.exp_le_exp]; norm_num; nlinarith
  have hu0 : u 0 = 1 := by simp [u]
  have hu_eq : ∀ t : ℝ, 0 ≤ t → u t = Phi t 0 1 + ∫ s in 0..t, Phi t s 1 := fun t _ ↦ by
    have hPhi_eval : (fun s ↦ Phi t s 1) = fun s ↦ Real.exp (-2 * (t - s)) := by ext s; simp [Phi]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r ↦ (1 / 2 : ℝ) * Real.exp (-2 * (t - r))) (Real.exp (-2 * (t - s))) s :=
      fun s _ ↦ by
        have hd : HasDerivAt (fun r : ℝ ↦ -2 * (t - r)) 2 s := by
          simpa using ((hasDerivAt_id s).const_sub t).const_mul (-2 : ℝ)
        exact (((Real.hasDerivAt_exp _).comp s hd).const_mul (1 / 2)).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun s ↦ Real.exp (-2 * (t - s))) volume 0 t :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t
    rw [hPhi_eval, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [u, Phi, sub_self, mul_zero, Real.exp_zero, sub_zero, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]; ring
  obtain ⟨hu_bound, _, hu_ev⟩ := bounded_solution_of_muContraction (E := ℝ) (Phi := Phi)
    (mu := expTBGKernel) (mu0Deriv := expTBG0Deriv) (tp := 1) (alpha := 2) (D := 1)
    (Mhat := 1) (tau := 0) zero_lt_two zero_lt_one hB hPhi_bound zero_le_one le_rfl
    (fun _ _ ↦ by simp) 1 u hu_eq
  have hu_V : ∀ t : ℝ, 0 ≤ t →
      u t ^ 2 ≤ genTBGEnvelope expTBGKernel 2 1 t 0 * u 0 ^ 2 + 1 * 1 / 2 := fun t ht0 ↦ by
    have he : 0 < Real.exp (-2 * t) ∧ Real.exp (-2 * t) ≤ 1 :=
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
    simp only [u, hu0, genTBGEnvelope_apply, expTBGKernel_def, sub_zero, one_mul, one_pow,
      mul_one, ← Real.exp_mul]
    rw [show (-t * 2 : ℝ) = -2 * t by ring]; nlinarith [he.1, he.2]
  have hu_neigh := lyapunov_neighborhood_conv_of_bounded_disturbance (X := ℝ) (mu := expTBGKernel)
    (mu0Deriv := expTBG0Deriv) (tp := 1) (alpha := 2) (D := 1) (Mhat := 1) (c := 1)
    zero_lt_one hB zero_lt_two zero_lt_one zero_le_one zero_lt_one hcoercive hu_V
  exact ⟨hB, ⟨Gamma, hG_cont, hG_volt, hG_bound, hG_ne⟩, hApprox, hu0, hu_eq,
    fun t ht0 ↦ by simpa using hu_bound t ht0, by simpa using hu_ev (1 / 4) (by norm_num),
    by simpa using hu_neigh⟩

end Theorems44To46

end Papers.arxiv_2409_03188
