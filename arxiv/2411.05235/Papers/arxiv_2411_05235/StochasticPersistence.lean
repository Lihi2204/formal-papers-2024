module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Builes, Jhoana P Romero-Leiton,
   Leon A. Valencia, "A comparative study of three mathematical approaches applied to the
   reversal of AMR", arXiv:2411.05235, https://arxiv.org/abs/2411.05235v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.BoundedIntervalDiffusion
public import Papers.arxiv_2411_05235.Model
public import Papers.arxiv_2411_05235.StochasticExtinction

import PaperLib.Probability.StochasticCalculus.ItoIntegral.MartingaleStrongLaw
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Stochastic AMR Reversal Dynamics: Superthreshold Persistence and Stationary Distribution

Formalizes superthreshold persistence, recurrent exact level visits, and stationary total-variation
ergodicity for the stochastic antimicrobial resistance (AMR) plasmid-reversal model of Builes,
Romero-Leiton, and Valencia (`arXiv:2411.05235v1`, Section 3.3, `main.tex:365-431`):

1. **Superthreshold stochastic persistence and infinite level visits**: algebraic root
   characterization `stochPhi_stochPersistenceLevel` and `stochLogQuadratic_unique_root_Ioo`,
   sign and monotonicity regimes `stochLyapunovOp_log_stochPersistenceLevel`,
   `stochLyapunovOp_log_pos_of_lt`, `stochLyapunovOp_log_neg_of_gt`,
   `stochLyapunovOp_log_case_lt` ($\beta / \sigma^2 < N$), and
   `stochLyapunovOp_log_case_ge` ($N \le \beta / \sigma^2$), uniform strict sign bounds
   `stochLogQuadratic_uniform_pos_Ioc` and `stochLogQuadratic_uniform_neg_Ico`, oscillation bounds
   `stoch_persistence_limsup_ge` ($\limsup_{t \to \infty} R_t \ge \xi_s$) and
   `stoch_persistence_liminf_le` ($\liminf_{t \to \infty} R_t \le \xi_s$), and recurrent exact
   visits `stoch_persistence_visits_level` ($\forall T \ge 0,\ \exists t \ge T,\ R_t = \xi_s$ a.s.)
   via scale-potential test functions (`stoch_persistence_of_itoProcess`, `stoch_persistence`,
   under standard Lean axioms).
2. **Stationary distribution and total-variation ergodicity**: `stoch_stationary_distribution`,
   establishing existence, $(0, N)$-supported uniqueness, and continuous-time total-variation
   convergence $\mathrm{tvDist}(\mathbb{P} \circ R_t^{-1}, \mu_\infty) \to 0$ when
   $\mathcal{K}_0^s > 1$ via `ProbabilityTheory.exists_boundedInterval_ergodic_diffusion`.

## Main declarations

* `Papers.arxiv_2411_05235.stochLogQuadratic_unique_root_Ioo`,
  `Papers.arxiv_2411_05235.stochPhi_stochPersistenceLevel`,
  `Papers.arxiv_2411_05235.stochLyapunovOp_log_stochPersistenceLevel`,
  `Papers.arxiv_2411_05235.stochLyapunovOp_log_pos_of_lt`,
  `Papers.arxiv_2411_05235.stochLyapunovOp_log_neg_of_gt`
* `Papers.arxiv_2411_05235.stochLyapunovOp_log_case_lt`,
  `Papers.arxiv_2411_05235.stochLyapunovOp_log_case_ge`,
  `Papers.arxiv_2411_05235.stochLogQuadratic_uniform_pos_Ioc`,
  `Papers.arxiv_2411_05235.stochLogQuadratic_uniform_neg_Ico`
* `Papers.arxiv_2411_05235.stoch_persistence_limsup_ge`,
  `Papers.arxiv_2411_05235.stoch_persistence_liminf_le`,
  `Papers.arxiv_2411_05235.stoch_persistence_visits_level`,
  `Papers.arxiv_2411_05235.stoch_persistence_of_itoProcess`,
  `Papers.arxiv_2411_05235.stoch_persistence`
* `Papers.arxiv_2411_05235.stoch_stationary_distribution`

## Source correspondence

`main.tex` (`arXiv:2411.05235v1`, Section 3.3):
* Persistence theorem (Theorem 3.8, Eq. (7), Eq. (8)) and Case 1 / Case 2
  analysis (`main.tex:365-408`): `stochPhi_stochPersistenceLevel`,
  `stochLogQuadratic_unique_root_Ioo`, `stochLyapunovOp_log_case_lt`,
  `stochLyapunovOp_log_case_ge`, `stoch_persistence_limsup_ge`, `stoch_persistence_liminf_le`,
  `stoch_persistence_visits_level`, `stoch_persistence_of_itoProcess`, `stoch_persistence`.
* Stationary distribution theorem (`main.tex:421-430`): `stoch_stationary_distribution`.

## Formalization Notes

* In `main.tex:377`, $\xi_s$ is printed with $-\sqrt{\beta^2 -
  2\sigma^2(\gamma + \mu)}$ in the numerator and $+\epsilon\sqrt{\cdots}$ in the denominator;
  `stoch_persistence` uses the repaired positive root `stochPersistenceLevel` from
  `Papers.arxiv_2411_05235.Model`.
* For Theorem 3.9 (`main.tex:421-430`, `stoch_stationary_distribution`), all AMR-specific
  hypotheses (`stochLamperti_tendsto_zero`, `stochLamperti_tendsto_N`,
  `stochReducedDrift_contDiff`, `integrable_speedDensity_of_gt_one`) are proved under standard
  Lean axioms, and the ergodic diffusion realization invokes `PaperLib`'s
  `ProbabilityTheory.exists_boundedInterval_ergodic_diffusion`, which transitively depends on the
  two peer-reviewed `PaperLib` `megatheorem`s
  `ProbabilityTheory.ikeda_watanabe_divForm_diffusion_realization` and
  `ProbabilityTheory.kent_divForm_transition_density`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2411_05235

private lemma prob_eq_one_of_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    P {ω | p ω} = 1 := by
  have hcompl : P {ω | p ω}ᶜ = 0 := ae_iff.mp h
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
    _ = P ({ω | p ω} ∪ {ω | p ω}ᶜ) := by rw [union_compl_self]
    _ ≤ P {ω | p ω} + P {ω | p ω}ᶜ := measure_union_le _ _
    _ = P {ω | p ω} := by rw [hcompl, add_zero]

private lemma speedDensity_bounds_of_gt_one {N μ γ β ε σ x₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ) (hx₀ : x₀ ∈ Ioo 0 N) :
    ∃ c_neg c_pos A B : ℝ, 0 < c_neg ∧ 0 < c_pos ∧ A ≤ 0 ∧ 0 ≤ B ∧
      (∀ y ≤ A, c_neg ≤ stochReducedDrift N μ γ β ε σ x₀ y) ∧
      (∀ y ≥ B, stochReducedDrift N μ γ β ε σ x₀ y ≤ -c_pos) := by
  have hgm : 0 < γ + μ := by linarith
  let L₀ : ℝ := (γ + μ) * (stochThreshold N μ γ β σ - 1) / (σ * N)
  have hL₀ : 0 < L₀ := div_pos (mul_pos hgm (sub_pos.mpr hK)) (mul_pos hσ hN)
  obtain ⟨A₀, hA₀⟩ := eventually_atBot.mp <|
    (stochReducedDrift_tendsto_atBot hN hμ hγ hε hσ hx₀).eventually
      (Ioi_mem_nhds (half_lt_self hL₀))
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp <|
    (stochReducedDrift_tendsto_atTop hN hμ hγ hε hσ hx₀).eventually_le_atBot (-1)
  refine ⟨L₀ / 2, 1, min A₀ 0, max B₀ 0, half_pos hL₀, zero_lt_one,
    min_le_right A₀ 0, le_max_right B₀ 0, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · exact (hA₀ y (hy.trans (min_le_left A₀ 0))).le
  · simpa using hB₀ y ((le_max_left B₀ 0).trans hy)

private lemma integrable_speedDensity_of_gt_one {N μ γ β ε σ x₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ) (hx₀ : x₀ ∈ Ioo 0 N) :
    Integrable (fun y : ℝ ↦
      Real.exp (2 * ∫ u in (0 : ℝ)..y, stochReducedDrift N μ γ β ε σ x₀ u)) volume := by
  obtain ⟨c_neg, c_pos, A, B, hc_neg, hc_pos, -, -, h_neg, h_pos⟩ :=
    speedDensity_bounds_of_gt_one hN hμ hγ hε hσ hK hx₀
  exact integrable_exp_two_integral_of_eventually_ge_pos_le_neg
    (stochReducedDrift_contDiff hN hε hσ hx₀).continuous hc_neg hc_pos h_neg h_pos

/-! ### 1. Superthreshold Stochastic Persistence and Recurrent Level Visits -/

section Persistence

private lemma superthreshold_disc {N μ γ β σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ) :
    let D := β ^ 2 - 2 * σ ^ 2 * (γ + μ)
    0 < γ + μ ∧ 0 < stochLogQuadratic μ γ β σ N ∧ 0 < β ∧
      (β - σ ^ 2 * N) ^ 2 < D ∧ 0 < D ∧
      |β - σ ^ 2 * N| < Real.sqrt D ∧ Real.sqrt D < β := by
  intro D
  have hgm : 0 < γ + μ := by linarith
  have hfN : 0 < stochLogQuadratic μ γ β σ N := by
    rw [stochLogQuadratic_at_N hgm.ne']
    exact mul_pos hgm (sub_pos.mpr hK)
  have hK' : γ + μ + (1 / 2 : ℝ) * σ ^ 2 * N ^ 2 < β * N := by
    rw [stochLogQuadratic_apply] at hfN; linarith
  have hβ : 0 < β := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * σ ^ 2 * N ^ 2 := by positivity
    exact pos_of_mul_pos_left (by linarith : 0 < β * N) hN.le
  have hD_gt : (β - σ ^ 2 * N) ^ 2 < D := by
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    dsimp only [D]
    nlinarith
  have hD_pos : 0 < D := lt_of_le_of_lt (sq_nonneg _) hD_gt
  have hsqrt_gt : |β - σ ^ 2 * N| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hD_gt
  have hsqrt_lt : Real.sqrt D < β := by
    rw [← Real.sqrt_sq hβ.le]
    refine Real.sqrt_lt_sqrt hD_pos.le ?_
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    dsimp only [D]
    nlinarith
  exact ⟨hgm, hfN, hβ, hD_gt, hD_pos, hsqrt_gt, hsqrt_lt⟩

private lemma stochLogQuadratic_factored {μ γ β σ u : ℝ} (hσ : 0 < σ)
    (hD : 0 ≤ β ^ 2 - 2 * σ ^ 2 * (γ + μ)) :
    let s := Real.sqrt (β ^ 2 - 2 * σ ^ 2 * (γ + μ))
    stochLogQuadratic μ γ β σ u =
      -(1 / 2 : ℝ) * σ ^ 2 * (u - (β - s) / σ ^ 2) * (u - (β + s) / σ ^ 2) := by
  intro s
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hs2 : s ^ 2 = β ^ 2 - 2 * σ ^ 2 * (γ + μ) := Real.sq_sqrt hD
  rw [stochLogQuadratic_apply]
  field_simp [hσ2]
  have hid : -((u * σ ^ 2 - (β - s)) * (u * σ ^ 2 - (β + s))) =
      2 * σ ^ 2 * β * u - u ^ 2 * σ ^ 4 - (β ^ 2 - s ^ 2) := by ring
  rw [hid, hs2]
  ring

/-- Unique root characterization of `stochLogQuadratic` on $(0, N)$ when $\mathcal{K}_0^s > 1$:
$\eta := (\beta - \sqrt{\beta^2 - 2\sigma^2(\gamma + \mu)}) / \sigma^2$ lies in $(0, N)$ and is the
unique root of $f(u) = 0$ in $(0, N)$, with $f(u) < 0$ on $(0, \eta)$ and $f(u) > 0$ on
$(\eta, N]$. -/
theorem stochLogQuadratic_unique_root_Ioo {N μ γ β σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ) :
    let η := (β - Real.sqrt (β ^ 2 - 2 * σ ^ 2 * (γ + μ))) / σ ^ 2
    η ∈ Ioo 0 N ∧
      stochLogQuadratic μ γ β σ η = 0 ∧
      (∀ u ∈ Ioo 0 N, stochLogQuadratic μ γ β σ u = 0 ↔ u = η) ∧
      (∀ u ∈ Ioo 0 η, stochLogQuadratic μ γ β σ u < 0) ∧
      (∀ u ∈ Ioc η N, 0 < stochLogQuadratic μ γ β σ u) := by
  intro η
  obtain ⟨_, _, _, _, hD_pos, hsqrt_gt, hsqrt_lt⟩ := superthreshold_disc hN hμ hγ hσ hK
  let s := Real.sqrt (β ^ 2 - 2 * σ ^ 2 * (γ + μ))
  let η₂ := (β + s) / σ ^ 2
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hη_mem : η ∈ Ioo 0 N := by
    have h1 : β - σ ^ 2 * N ≤ |β - σ ^ 2 * N| := le_abs_self _
    exact ⟨div_pos (by linarith) hσ2, (div_lt_iff₀' hσ2).mpr (by linarith)⟩
  have hN_lt_η₂ : N < η₂ := by
    have h1 : -(β - σ ^ 2 * N) ≤ |β - σ ^ 2 * N| := neg_le_abs _
    exact (lt_div_iff₀' hσ2).mpr (by linarith)
  have hfac : ∀ u, stochLogQuadratic μ γ β σ u = -(1 / 2 : ℝ) * σ ^ 2 * (u - η) * (u - η₂) :=
    fun u ↦ stochLogQuadratic_factored hσ hD_pos.le
  refine ⟨hη_mem, by rw [hfac η]; ring, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [hfac u, mul_eq_zero, mul_eq_zero]
    have h1 : -(1 / 2 : ℝ) * σ ^ 2 ≠ 0 := by nlinarith
    have h2 : u - η₂ ≠ 0 := by linarith [hu.2]
    simp only [h1, false_or, h2, or_false, sub_eq_zero]
  · rw [hfac u]
    have hneg1 : u - η < 0 := sub_neg.mpr hu.2
    have hneg2 : u - η₂ < 0 := by linarith [hη_mem.2, hu.2]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by nlinarith) hneg1) hneg2
  · rw [hfac u]
    have hpos1 : 0 < u - η := sub_pos.mpr hu.1
    have hneg2 : u - η₂ < 0 := by linarith [hu.2]
    have hm1 : -(1 / 2 : ℝ) * σ ^ 2 * (u - η) < 0 := mul_neg_of_neg_of_pos (by nlinarith) hpos1
    exact mul_pos_of_neg_of_neg hm1 hneg2

/-- Image of `stochPersistenceLevel` under `stochPhi`:
$\varphi(\xi_s) = (\beta - \sqrt{\beta^2 - 2\sigma^2(\gamma + \mu)}) / \sigma^2$. -/
theorem stochPhi_stochPersistenceLevel {N μ γ β ε σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ) :
    stochPhi N ε (stochPersistenceLevel N μ γ β ε σ) =
      (β - Real.sqrt (β ^ 2 - 2 * σ ^ 2 * (γ + μ))) / σ ^ 2 := by
  obtain ⟨_, _, _, _, _, _, hsqrt_lt⟩ := superthreshold_disc hN hμ hγ hσ hK
  let s := Real.sqrt (β ^ 2 - 2 * σ ^ 2 * (γ + μ))
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hden : σ ^ 2 + ε * β - ε * s ≠ 0 := by
    have h1 : 0 ≤ ε * (β - s) := mul_nonneg hε (by linarith)
    linarith [sq_pos_of_pos hσ]
  have hnum : N * (σ ^ 2 + ε * β - ε * s) - (σ ^ 2 * N - β + s) =
      (β - s) * (1 + ε * N) := by ring
  have hbot : (σ ^ 2 + ε * β - ε * s) + ε * (σ ^ 2 * N - β + s) =
      σ ^ 2 * (1 + ε * N) := by ring
  have h1eN : 1 + ε * N ≠ 0 := by positivity
  rw [stochPhi_apply, stochPersistenceLevel_def]
  change (N - (σ ^ 2 * N - β + s) / (σ ^ 2 + ε * β - ε * s)) /
      (1 + ε * ((σ ^ 2 * N - β + s) / (σ ^ 2 + ε * β - ε * s))) = (β - s) / σ ^ 2
  have htop_eq : N - (σ ^ 2 * N - β + s) / (σ ^ 2 + ε * β - ε * s) =
      ((β - s) * (1 + ε * N)) / (σ ^ 2 + ε * β - ε * s) := by
    rw [sub_div' hden, hnum]
  have hbot_eq : 1 + ε * ((σ ^ 2 * N - β + s) / (σ ^ 2 + ε * β - ε * s)) =
      (σ ^ 2 * (1 + ε * N)) / (σ ^ 2 + ε * β - ε * s) := by
    rw [mul_div_assoc', one_add_div hden, hbot]
  rw [htop_eq, hbot_eq, div_div_div_cancel_right₀ hden]
  field_simp [h1eN, hσ2]

/-- The logarithmic Lyapunov generator vanishes at `stochPersistenceLevel` when
$\mathcal{K}_0^s > 1$. -/
theorem stochLyapunovOp_log_stochPersistenceLevel {N μ γ β ε σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ) :
    stochLyapunovOp N μ γ β ε σ Real.log (stochPersistenceLevel N μ γ β ε σ) = 0 := by
  have hξ_mem := stochPersistenceLevel_mem_Ioo hN hμ hγ hε hσ hK
  rw [stochLyapunovOp_log hξ_mem.1.ne', stochPhi_stochPersistenceLevel hN hμ hγ hε hσ hK]
  exact (stochLogQuadratic_unique_root_Ioo hN hμ hγ hσ hK).2.1

/-- Strict positivity $(L_s \ln)(R) > 0$ on $(0, \xi_s)$ when $\mathcal{K}_0^s > 1$. -/
theorem stochLyapunovOp_log_pos_of_lt {N μ γ β ε σ R : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ)
    (hR : R ∈ Ioo 0 (stochPersistenceLevel N μ γ β ε σ)) :
    0 < stochLyapunovOp N μ γ β ε σ Real.log R := by
  have hξ_mem := stochPersistenceLevel_mem_Ioo hN hμ hγ hε hσ hK
  have hR_Ioo : R ∈ Ioo 0 N := ⟨hR.1, hR.2.trans hξ_mem.2⟩
  have hphi_lt : stochPhi N ε (stochPersistenceLevel N μ γ β ε σ) < stochPhi N ε R :=
    stochPhi_strictAntiOn hN hε hR_Ioo hξ_mem hR.2
  rw [stochPhi_stochPersistenceLevel hN hμ hγ hε hσ hK] at hphi_lt
  rw [stochLyapunovOp_log hR.1.ne']
  exact (stochLogQuadratic_unique_root_Ioo hN hμ hγ hσ hK).2.2.2.2 (stochPhi N ε R)
    ⟨hphi_lt, (stochPhi_mem_Ioo hε hR_Ioo).2.le⟩

/-- Strict negativity $(L_s \ln)(R) < 0$ on $(\xi_s, N)$ when $\mathcal{K}_0^s > 1$. -/
theorem stochLyapunovOp_log_neg_of_gt {N μ γ β ε σ R : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ)
    (hR : R ∈ Ioo (stochPersistenceLevel N μ γ β ε σ) N) :
    stochLyapunovOp N μ γ β ε σ Real.log R < 0 := by
  have hξ_mem := stochPersistenceLevel_mem_Ioo hN hμ hγ hε hσ hK
  have hR_Ioo : R ∈ Ioo 0 N := ⟨hξ_mem.1.trans hR.1, hR.2⟩
  have hphi_gt : stochPhi N ε R < stochPhi N ε (stochPersistenceLevel N μ γ β ε σ) :=
    stochPhi_strictAntiOn hN hε hξ_mem hR_Ioo hR.1
  rw [stochPhi_stochPersistenceLevel hN hμ hγ hε hσ hK] at hphi_gt
  rw [stochLyapunovOp_log hR_Ioo.1.ne']
  exact (stochLogQuadratic_unique_root_Ioo hN hμ hγ hσ hK).2.2.2.1 (stochPhi N ε R)
    ⟨(stochPhi_mem_Ioo hε hR_Ioo).1, hphi_gt⟩

/-- Interior-vertex monotonicity and sign structure of $L_s \ln$ when $\mathcal{K}_0^s > 1$ and
$\beta / \sigma^2 < N$: the maximizer $m = \frac{N - \beta / \sigma^2}{1 + \epsilon(\beta /
\sigma^2)}$ lies in $(0, \xi_s)$, $L_s \ln$ is strictly increasing on $(0, m)$ and strictly
decreasing on $(m, \xi_s)$ and $(\xi_s, N)$, strictly positive on $(0, \xi_s)$, strictly negative
on $(\xi_s, N)$, and attains its global maximum over $(0, N)$ at $m$. -/
theorem stochLyapunovOp_log_case_lt {N μ γ β ε σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ) (hcase : β / σ ^ 2 < N) :
    let ξ_s := stochPersistenceLevel N μ γ β ε σ
    let m := (N - β / σ ^ 2) / (1 + ε * (β / σ ^ 2))
    m ∈ Ioo 0 ξ_s ∧
      StrictMonoOn (stochLyapunovOp N μ γ β ε σ Real.log) (Ioo 0 m) ∧
      StrictAntiOn (stochLyapunovOp N μ γ β ε σ Real.log) (Ioo m ξ_s) ∧
      StrictAntiOn (stochLyapunovOp N μ γ β ε σ Real.log) (Ioo ξ_s N) ∧
      (∀ R ∈ Ioo 0 ξ_s, 0 < stochLyapunovOp N μ γ β ε σ Real.log R) ∧
      (∀ R ∈ Ioo ξ_s N, stochLyapunovOp N μ γ β ε σ Real.log R < 0) ∧
      (∀ R ∈ Ioo 0 N,
        stochLyapunovOp N μ γ β ε σ Real.log R ≤ stochLyapunovOp N μ γ β ε σ Real.log m) := by
  intro ξ_s m
  obtain ⟨_, _, hβ, _, hD_pos, _, _⟩ := superthreshold_disc hN hμ hγ hσ hK
  have hξ_mem := stochPersistenceLevel_mem_Ioo hN hμ hγ hε hσ hK
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hv_pos : 0 < β / σ ^ 2 := div_pos hβ hσ2
  have hden_v : 0 < 1 + ε * (β / σ ^ 2) := by positivity
  have hm_Ioo_N : m ∈ Ioo 0 N := by
    refine ⟨div_pos (sub_pos.mpr hcase) hden_v, (div_lt_iff₀ hden_v).mpr ?_⟩
    have hεN : 0 ≤ N * (ε * (β / σ ^ 2)) := by positivity
    linarith
  have hphi_m : stochPhi N ε m = β / σ ^ 2 := by
    rw [stochPhi_apply]
    dsimp only [m]
    have hnum : N * (1 + ε * (β / σ ^ 2)) - (N - β / σ ^ 2) = (β / σ ^ 2) * (1 + ε * N) := by
      ring
    have hbot : (1 + ε * (β / σ ^ 2)) + ε * (N - β / σ ^ 2) = 1 + ε * N := by ring
    have h1eN : 1 + ε * N ≠ 0 := by positivity
    have htop_eq : N - (N - β / σ ^ 2) / (1 + ε * (β / σ ^ 2)) =
        ((β / σ ^ 2) * (1 + ε * N)) / (1 + ε * (β / σ ^ 2)) := by
      rw [sub_div' hden_v.ne', hnum]
    have hbot_eq : 1 + ε * ((N - β / σ ^ 2) / (1 + ε * (β / σ ^ 2))) =
        (1 + ε * N) / (1 + ε * (β / σ ^ 2)) := by
      rw [mul_div_assoc', one_add_div hden_v.ne', hbot]
    rw [htop_eq, hbot_eq, div_div_div_cancel_right₀ hden_v.ne']
    exact mul_div_cancel_right₀ _ h1eN
  have hm_lt_ξ : m < ξ_s := by
    by_contra! hge
    have hphi_le : stochPhi N ε m ≤ stochPhi N ε ξ_s :=
      (stochPhi_strictAntiOn hN hε).antitoneOn hξ_mem hm_Ioo_N hge
    rw [hphi_m, stochPhi_stochPersistenceLevel hN hμ hγ hε hσ hK,
      div_le_div_iff_of_pos_right hσ2] at hphi_le
    linarith [Real.sqrt_pos.mpr hD_pos]
  have hanti_m_N : StrictAntiOn (stochLyapunovOp N μ γ β ε σ Real.log) (Ioo m N) := by
    intro R₁ hR₁ R₂ hR₂ hlt
    have hR₁_Ioo : R₁ ∈ Ioo 0 N := ⟨hm_Ioo_N.1.trans hR₁.1, hR₁.2⟩
    have hR₂_Ioo : R₂ ∈ Ioo 0 N := ⟨hm_Ioo_N.1.trans hR₂.1, hR₂.2⟩
    rw [stochLyapunovOp_log hR₁_Ioo.1.ne', stochLyapunovOp_log hR₂_Ioo.1.ne']
    have hphi_lt := stochPhi_strictAntiOn hN hε hR₁_Ioo hR₂_Ioo hlt
    have hphi₁_lt : stochPhi N ε R₁ < β / σ ^ 2 :=
      hphi_m ▸ stochPhi_strictAntiOn hN hε hm_Ioo_N hR₁_Ioo hR₁.1
    exact stochLogQuadratic_strictMonoOn hσ (hphi_lt.trans hphi₁_lt).le hphi₁_lt.le hphi_lt
  refine ⟨⟨hm_Ioo_N.1, hm_lt_ξ⟩, ?_,
    hanti_m_N.mono (Ioo_subset_Ioo_right hξ_mem.2.le),
    hanti_m_N.mono (Ioo_subset_Ioo_left hm_lt_ξ.le),
    fun _ hR ↦ stochLyapunovOp_log_pos_of_lt hN hμ hγ hε hσ hK hR,
    fun _ hR ↦ stochLyapunovOp_log_neg_of_gt hN hμ hγ hε hσ hK hR,
    fun R hR ↦ ?_⟩
  · intro R₁ hR₁ R₂ hR₂ hlt
    have hR₁_Ioo : R₁ ∈ Ioo 0 N := ⟨hR₁.1, hR₁.2.trans hm_Ioo_N.2⟩
    have hR₂_Ioo : R₂ ∈ Ioo 0 N := ⟨hR₂.1, hR₂.2.trans hm_Ioo_N.2⟩
    rw [stochLyapunovOp_log hR₁_Ioo.1.ne', stochLyapunovOp_log hR₂_Ioo.1.ne']
    have hphi_lt := stochPhi_strictAntiOn hN hε hR₁_Ioo hR₂_Ioo hlt
    have hphi₂_gt : β / σ ^ 2 < stochPhi N ε R₂ :=
      hphi_m ▸ stochPhi_strictAntiOn hN hε hR₂_Ioo hm_Ioo_N hR₂.2
    exact stochLogQuadratic_strictAntiOn hσ hphi₂_gt.le (hphi₂_gt.trans hphi_lt).le hphi_lt
  · rw [stochLyapunovOp_log hR.1.ne', stochLyapunovOp_log hm_Ioo_N.1.ne', hphi_m,
      stochLogQuadratic_apply, stochLogQuadratic_apply]
    have hdiff :
        (β * (β / σ ^ 2) - (γ + μ) - (1 / 2 : ℝ) * σ ^ 2 * (β / σ ^ 2) ^ 2) -
          (β * stochPhi N ε R - (γ + μ) - (1 / 2 : ℝ) * σ ^ 2 * (stochPhi N ε R) ^ 2) =
        (1 / 2 : ℝ) * σ ^ 2 * (stochPhi N ε R - β / σ ^ 2) ^ 2 := by
      field_simp [hσ2.ne']; ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * σ ^ 2 * (stochPhi N ε R - β / σ ^ 2) ^ 2 := by positivity
    linarith

/-- Monotone-decreasing regime of $L_s \ln$ when $\mathcal{K}_0^s > 1$ and $N \le \beta / \sigma^2$:
$L_s \ln$ converges to $f(N) > 0$ at $0^+$ and to $-(\gamma + \mu) < 0$ at $N^-$, is strictly
decreasing on all of $(0, N)$ (hence on $(0, \xi_s)$ and $(\xi_s, N)$), strictly positive on
$(0, \xi_s)$, and strictly negative on $(\xi_s, N)$. -/
theorem stochLyapunovOp_log_case_ge {N μ γ β ε σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ) (hcase : N ≤ β / σ ^ 2) :
    let ξ_s := stochPersistenceLevel N μ γ β ε σ
    Tendsto (stochLyapunovOp N μ γ β ε σ Real.log) (𝓝[>] 0)
        (𝓝 (stochLogQuadratic μ γ β σ N)) ∧
      Tendsto (stochLyapunovOp N μ γ β ε σ Real.log) (𝓝[<] N) (𝓝 (-(γ + μ))) ∧
      StrictAntiOn (stochLyapunovOp N μ γ β ε σ Real.log) (Ioo 0 N) ∧
      StrictAntiOn (stochLyapunovOp N μ γ β ε σ Real.log) (Ioo 0 ξ_s) ∧
      StrictAntiOn (stochLyapunovOp N μ γ β ε σ Real.log) (Ioo ξ_s N) ∧
      (∀ R ∈ Ioo 0 ξ_s, 0 < stochLyapunovOp N μ γ β ε σ Real.log R) ∧
      (∀ R ∈ Ioo ξ_s N, stochLyapunovOp N μ γ β ε σ Real.log R < 0) := by
  intro ξ_s
  have hξ_mem := stochPersistenceLevel_mem_Ioo hN hμ hγ hε hσ hK
  have hf_cont : Continuous (stochLogQuadratic μ γ β σ) := by
    rw [stochLogQuadratic_def]
    exact ((continuous_const.mul continuous_id).sub continuous_const).sub
      (continuous_const.mul (continuous_id.pow 2))
  have hlim0 : Tendsto (stochLyapunovOp N μ γ β ε σ Real.log) (𝓝[>] 0)
      (𝓝 (stochLogQuadratic μ γ β σ N)) := by
    have hphi0 : ContinuousAt (stochPhi N ε) 0 := by
      rw [stochPhi_def]
      exact (continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by norm_num)
    have hcomp : Tendsto (fun R ↦ stochLogQuadratic μ γ β σ (stochPhi N ε R)) (𝓝[>] 0)
        (𝓝 (stochLogQuadratic μ γ β σ N)) := by
      simpa only [Function.comp_def, stochPhi_zero] using
        ((hf_cont.tendsto (stochPhi N ε 0)).comp hphi0.tendsto).mono_left nhdsWithin_le_nhds
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R (hR : 0 < R)
    exact (stochLyapunovOp_log hR.ne').symm
  have hlimN : Tendsto (stochLyapunovOp N μ γ β ε σ Real.log) (𝓝[<] N) (𝓝 (-(γ + μ))) := by
    have hphiN : ContinuousAt (stochPhi N ε) N := by
      rw [stochPhi_def]
      exact (continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by positivity)
    have hcomp : Tendsto (fun R ↦ stochLogQuadratic μ γ β σ (stochPhi N ε R)) (𝓝[<] N)
        (𝓝 (-(γ + μ))) := by
      simpa only [Function.comp_def, stochPhi_at_N, stochLogQuadratic_zero] using
        ((hf_cont.tendsto (stochPhi N ε N)).comp hphiN.tendsto).mono_left nhdsWithin_le_nhds
    refine hcomp.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hN)] with R (hR : 0 < R)
    exact (stochLyapunovOp_log hR.ne').symm
  have hanti : StrictAntiOn (stochLyapunovOp N μ γ β ε σ Real.log) (Ioo 0 N) := by
    intro R₁ hR₁ R₂ hR₂ hlt
    rw [stochLyapunovOp_log hR₁.1.ne', stochLyapunovOp_log hR₂.1.ne']
    have hphi_lt := stochPhi_strictAntiOn hN hε hR₁ hR₂ hlt
    have hphi₁_le : stochPhi N ε R₁ ≤ β / σ ^ 2 :=
      (stochPhi_mem_Ioo hε hR₁).2.le.trans hcase
    exact stochLogQuadratic_strictMonoOn hσ (hphi_lt.le.trans hphi₁_le) hphi₁_le hphi_lt
  exact ⟨hlim0, hlimN, hanti, hanti.mono (Ioo_subset_Ioo_right hξ_mem.2.le),
    hanti.mono (Ioo_subset_Ioo_left hξ_mem.1.le),
    fun _ hR ↦ stochLyapunovOp_log_pos_of_lt hN hμ hγ hε hσ hK hR,
    fun _ hR ↦ stochLyapunovOp_log_neg_of_gt hN hμ hγ hε hσ hK hR⟩

/-- Uniform strict positivity of `stochLogQuadratic (stochPhi R)` on $(0, r_1]$ for every
$r_1 \in (0, \xi_s)$ when $\mathcal{K}_0^s > 1$. -/
theorem stochLogQuadratic_uniform_pos_Ioc {N μ γ β ε σ r₁ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ)
    (hr₁ : r₁ ∈ Ioo 0 (stochPersistenceLevel N μ γ β ε σ)) :
    ∃ c₁ > 0, ∀ R ∈ Ioc 0 r₁, c₁ ≤ stochLogQuadratic μ γ β σ (stochPhi N ε R) := by
  obtain ⟨_, hfN, _, _, _, _, _⟩ := superthreshold_disc hN hμ hγ hσ hK
  have hξ_mem := stochPersistenceLevel_mem_Ioo hN hμ hγ hε hσ hK
  have hr₁_Ioo : r₁ ∈ Ioo 0 N := ⟨hr₁.1, hr₁.2.trans hξ_mem.2⟩
  have hfr₁ : 0 < stochLogQuadratic μ γ β σ (stochPhi N ε r₁) := by
    rw [← stochLyapunovOp_log hr₁.1.ne']
    exact stochLyapunovOp_log_pos_of_lt hN hμ hγ hε hσ hK hr₁
  let a := stochPhi N ε r₁
  let c₁ := min (stochLogQuadratic μ γ β σ a) (stochLogQuadratic μ γ β σ N)
  refine ⟨c₁, lt_min hfr₁ hfN, fun R hR ↦ ?_⟩
  let u := stochPhi N ε R
  have hR_Ioo : R ∈ Ioo 0 N := ⟨hR.1, hR.2.trans_lt hr₁_Ioo.2⟩
  have hu_ge_a : a ≤ u :=
    (stochPhi_strictAntiOn_Icc hN hε).antitoneOn ⟨hR.1.le, hR_Ioo.2.le⟩
      ⟨hr₁.1.le, hr₁_Ioo.2.le⟩ hR.2
  have hu_lt_N : u < N := (stochPhi_mem_Ioo hε hR_Ioo).2
  have ha_lt_N : a < N := hu_ge_a.trans_lt hu_lt_N
  have hconc : (N - a) * stochLogQuadratic μ γ β σ u =
      (N - u) * stochLogQuadratic μ γ β σ a + (u - a) * stochLogQuadratic μ γ β σ N +
        (1 / 2 : ℝ) * σ ^ 2 * (u - a) * (N - u) * (N - a) := by
    rw [stochLogQuadratic_apply, stochLogQuadratic_apply, stochLogQuadratic_apply]
    ring
  have hextra : 0 ≤ (1 / 2 : ℝ) * σ ^ 2 * (u - a) * (N - u) * (N - a) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu_ge_a))
      (sub_nonneg.mpr hu_lt_N.le)) (sub_nonneg.mpr ha_lt_N.le)
  have hc₁_a : c₁ ≤ stochLogQuadratic μ γ β σ a := min_le_left _ _
  have hc₁_N : c₁ ≤ stochLogQuadratic μ γ β σ N := min_le_right _ _
  have h1 : (N - u) * c₁ ≤ (N - u) * stochLogQuadratic μ γ β σ a :=
    mul_le_mul_of_nonneg_left hc₁_a (sub_nonneg.mpr hu_lt_N.le)
  have h2 : (u - a) * c₁ ≤ (u - a) * stochLogQuadratic μ γ β σ N :=
    mul_le_mul_of_nonneg_left hc₁_N (sub_nonneg.mpr hu_ge_a)
  have hprod : (N - a) * c₁ ≤ (N - a) * stochLogQuadratic μ γ β σ u := by linarith
  exact le_of_mul_le_mul_left hprod (sub_pos.mpr ha_lt_N)

/-- Uniform strict negativity of `stochLogQuadratic (stochPhi R)` on $[r_2, N)$ for every
$r_2 \in (\xi_s, N)$ when $\mathcal{K}_0^s > 1$. -/
theorem stochLogQuadratic_uniform_neg_Ico {N μ γ β ε σ r₂ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ)
    (hr₂ : r₂ ∈ Ioo (stochPersistenceLevel N μ γ β ε σ) N) :
    ∃ c₂ > 0, ∀ R ∈ Ico r₂ N, stochLogQuadratic μ γ β σ (stochPhi N ε R) ≤ -c₂ := by
  obtain ⟨_, _, _, _, hD_pos, _, _⟩ := superthreshold_disc hN hμ hγ hσ hK
  have hξ_mem := stochPersistenceLevel_mem_Ioo hN hμ hγ hε hσ hK
  have hr₂_Ioo : r₂ ∈ Ioo 0 N := ⟨hξ_mem.1.trans hr₂.1, hr₂.2⟩
  have hfr₂ : stochLogQuadratic μ γ β σ (stochPhi N ε r₂) < 0 := by
    rw [← stochLyapunovOp_log hr₂_Ioo.1.ne']
    exact stochLyapunovOp_log_neg_of_gt hN hμ hγ hε hσ hK hr₂
  refine ⟨-stochLogQuadratic μ γ β σ (stochPhi N ε r₂), neg_pos.mpr hfr₂, fun R hR ↦ ?_⟩
  have hR_Ioo : R ∈ Ioo 0 N := ⟨hr₂_Ioo.1.trans_le hR.1, hR.2⟩
  have hphi_le : stochPhi N ε R ≤ stochPhi N ε r₂ :=
    (stochPhi_strictAntiOn_Icc hN hε).antitoneOn ⟨hr₂_Ioo.1.le, hr₂_Ioo.2.le⟩
      ⟨hR_Ioo.1.le, hR_Ioo.2.le⟩ hR.1
  have hphi_r₂_lt : stochPhi N ε r₂ ≤ β / σ ^ 2 := by
    have hlt_ξ := stochPhi_strictAntiOn hN hε hξ_mem hr₂_Ioo hr₂.1
    rw [stochPhi_stochPersistenceLevel hN hμ hγ hε hσ hK] at hlt_ξ
    have hη_le : (β - Real.sqrt (β ^ 2 - 2 * σ ^ 2 * (γ + μ))) / σ ^ 2 ≤ β / σ ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [Real.sqrt_pos.mpr hD_pos]) (sq_pos_of_pos hσ).le
    exact hlt_ξ.le.trans hη_le
  simpa using (stochLogQuadratic_strictMonoOn hσ).monotoneOn
    (hphi_le.trans hphi_r₂_lt) hphi_r₂_lt hphi_le

private lemma split_integral_Ioc_nnvolume {f : ℝ≥0 → ℝ} {T₀ t : ℝ≥0} (hT₀ : T₀ ≤ t)
    (hf : IntegrableOn f (Ioc 0 t) nnvolume) :
    ∫ s in Ioc 0 t, f s ∂nnvolume =
      (∫ s in Ioc 0 T₀, f s ∂nnvolume) + (∫ s in Ioc T₀ t, f s ∂nnvolume) := by
  have hunion : Ioc (0 : ℝ≥0) t = Ioc 0 T₀ ∪ Ioc T₀ t :=
    (Ioc_union_Ioc_eq_Ioc zero_le hT₀).symm
  have hdisj : Disjoint (Ioc (0 : ℝ≥0) T₀) (Ioc T₀ t) := Ioc_disjoint_Ioc_of_le le_rfl
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc
    (hf.mono_set (Ioc_subset_Ioc_right hT₀)) (hf.mono_set (Ioc_subset_Ioc_left zero_le))]

/-- Almost-sure upper oscillation bound $\limsup_{t \to \infty} R_t \ge \xi_s$ (with probability
$1$) along any $(0, N)$-valued `IsItoProcess` solution when $\mathcal{K}_0^s > 1$. -/
theorem stoch_persistence_limsup_ge
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W R : ℝ≥0 → Ω → ℝ} {N μ γ β ε σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ)
    (hR : IsItoProcess ℱ W P R (fun t ω ↦ amrDrift N μ γ β ε (R t ω))
      (fun t ω ↦ amrVolatility N ε σ (R t ω)))
    (hR_Ioo : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω ∈ Ioo 0 N) :
    let ξ_s := stochPersistenceLevel N μ γ β ε σ
    (∀ᵐ ω ∂P, ∀ r < ξ_s, ∀ T : ℝ≥0, ∃ t ≥ T, r < R t ω) ∧
    (∀ᵐ ω ∂P, ξ_s ≤ Filter.limsup (fun t : ℝ≥0 ↦ R t ω) atTop) ∧
    P {ω | ξ_s ≤ Filter.limsup (fun t : ℝ≥0 ↦ R t ω) atTop} = 1 := by
  intro ξ_s
  have : IsProbabilityMeasure P := (hR.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hξ_mem := stochPersistenceLevel_mem_Ioo hN hμ hγ hε hσ hK
  have hrec : ∀ᵐ ω ∂P, ∀ r < ξ_s, ∀ T : ℝ≥0, ∃ t ≥ T, r < R t ω := by
    filter_upwards [stoch_log_ito hR hR_Ioo,
      stoch_log_ito_martingale_div_tendsto_zero hN hε hR hR_Ioo,
      hR.ae_continuous_X, hR_Ioo] with ω hito hm_lim hcR hmem r hr T
    by_cases hr0 : r ≤ 0
    · exact ⟨T, le_rfl, hr0.trans_lt (hmem T).1⟩
    · push Not at hr0
      by_contra! hstay
      obtain ⟨c₁, hc₁, hc₁_le⟩ :=
        stochLogQuadratic_uniform_pos_Ioc hN hμ hγ hε hσ hK ⟨hr0, hr⟩
      let M : ℝ≥0 → ℝ := fun t ↦ hR.isFilteredPreBrownian.localItoIntegral
        (fun s ω' ↦ deriv Real.log (R s ω') * amrVolatility N ε σ (R s ω')) t ω
      let C₀ : ℝ := Real.log (R 0 ω) +
        ∫ s in Ioc 0 T, stochLogQuadratic μ γ β σ (stochPhi N ε (R s ω)) ∂nnvolume
      have hconst_div : Tendsto
          (fun t : ℝ≥0 ↦ (Real.log N - C₀ + c₁ * (T : ℝ)) / (t : ℝ) - M t / (t : ℝ))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ≥0 ↦ (Real.log N - C₀ + c₁ * (T : ℝ)) / (t : ℝ))
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
        simpa only [sub_zero] using h1.sub hm_lim
      obtain ⟨t, ht_ge, ht_lt⟩ := ((eventually_ge_atTop (T + 1)).and
        (hconst_div.eventually (Iio_mem_nhds hc₁))).exists
      have hTt : T ≤ t := (le_add_of_nonneg_right zero_le).trans ht_ge
      have ht_pos : (0 : ℝ) < (t : ℝ) := by
        have h1 : (1 : ℝ) ≤ (t : ℝ) := by
          have : (T + 1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
          linarith [T.coe_nonneg]
        linarith
      have hint := stochLogQuadratic_integrableOn_Ioc (μ := μ) (γ := γ) (β := β) (σ := σ)
        hε hcR hmem t
      have hfin : nnvolume (Ioc T t) ≠ ∞ := by simp [nnvolume_Ioc]
      have htail : c₁ * ((t : ℝ) - (T : ℝ)) ≤
          ∫ s in Ioc T t, stochLogQuadratic μ γ β σ (stochPhi N ε (R s ω)) ∂nnvolume := by
        calc c₁ * ((t : ℝ) - (T : ℝ))
            = ∫ _ in Ioc T t, c₁ ∂nnvolume := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
                ENNReal.coe_toReal, NNReal.coe_sub hTt, mul_comm]
          _ ≤ ∫ s in Ioc T t, stochLogQuadratic μ γ β σ (stochPhi N ε (R s ω)) ∂nnvolume :=
              setIntegral_mono_on (integrableOn_const (hs := hfin))
                (hint.mono_set (Ioc_subset_Ioc_left zero_le)) measurableSet_Ioc
                fun s hs ↦ hc₁_le (R s ω) ⟨(hmem s).1, hstay s hs.1.le⟩
      have hsplit := split_integral_Ioc_nnvolume hTt hint
      have heq_t := hito t
      have hlog_N : Real.log (R t ω) ≤ Real.log N :=
        Real.log_le_log (hmem t).1 (hmem t).2.le
      have hc₁_le_div : c₁ ≤ (Real.log N - C₀ + c₁ * (T : ℝ)) / (t : ℝ) - M t / (t : ℝ) := by
        have hlin : c₁ * (t : ℝ) ≤ (Real.log N - C₀ + c₁ * (T : ℝ)) - M t := by
          dsimp only [C₀]; linarith
        rw [← sub_div, le_div_iff₀ ht_pos]
        exact hlin
      linarith [mem_Iio.mp ht_lt]
  have hlimsup : ∀ᵐ ω ∂P, ξ_s ≤ Filter.limsup (fun t : ℝ≥0 ↦ R t ω) atTop := by
    filter_upwards [hrec, hR_Ioo] with ω hω hmem
    by_contra! hlt
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ≥0 ↦ R t ω) := by
      refine ⟨N, ?_⟩
      change ∀ᶠ (t : ℝ≥0) in atTop, R t ω ≤ N
      exact Eventually.of_forall fun t ↦ (hmem t).2.le
    let r : ℝ := (Filter.limsup (fun t : ℝ≥0 ↦ R t ω) atTop + ξ_s) / 2
    have hev := Filter.eventually_lt_of_limsup_lt (u := fun t : ℝ≥0 ↦ R t ω)
      (b := r) (by dsimp [r]; linarith) hbdd
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev
    obtain ⟨t, htT, hrt⟩ := hω r (by dsimp [r]; linarith) T
    exact absurd hrt (not_lt_of_ge (hT t htT).le)
  exact ⟨hrec, hlimsup, prob_eq_one_of_ae hlimsup⟩

/-- Almost-sure lower oscillation bound $\liminf_{t \to \infty} R_t \le \xi_s$ (with probability
$1$) along any $(0, N)$-valued `IsItoProcess` solution when $\mathcal{K}_0^s > 1$. -/
theorem stoch_persistence_liminf_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W R : ℝ≥0 → Ω → ℝ} {N μ γ β ε σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ)
    (hR : IsItoProcess ℱ W P R (fun t ω ↦ amrDrift N μ γ β ε (R t ω))
      (fun t ω ↦ amrVolatility N ε σ (R t ω)))
    (hR_Ioo : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω ∈ Ioo 0 N) :
    let ξ_s := stochPersistenceLevel N μ γ β ε σ
    (∀ᵐ ω ∂P, ∀ r > ξ_s, ∀ T : ℝ≥0, ∃ t ≥ T, R t ω < r) ∧
    (∀ᵐ ω ∂P, Filter.liminf (fun t : ℝ≥0 ↦ R t ω) atTop ≤ ξ_s) ∧
    P {ω | Filter.liminf (fun t : ℝ≥0 ↦ R t ω) atTop ≤ ξ_s} = 1 := by
  intro ξ_s
  have : IsProbabilityMeasure P := (hR.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hξ_mem := stochPersistenceLevel_mem_Ioo hN hμ hγ hε hσ hK
  have hrec : ∀ᵐ ω ∂P, ∀ r > ξ_s, ∀ T : ℝ≥0, ∃ t ≥ T, R t ω < r := by
    filter_upwards [stoch_log_ito hR hR_Ioo,
      stoch_log_ito_martingale_div_tendsto_zero hN hε hR hR_Ioo,
      hR.ae_continuous_X, hR_Ioo] with ω hito hm_lim hcR hmem r hr T
    by_cases hrN : N ≤ r
    · exact ⟨T, le_rfl, (hmem T).2.trans_le hrN⟩
    · push Not at hrN
      by_contra! hstay
      obtain ⟨c₂, hc₂, hc₂_le⟩ :=
        stochLogQuadratic_uniform_neg_Ico hN hμ hγ hε hσ hK ⟨hr, hrN⟩
      let M : ℝ≥0 → ℝ := fun t ↦ hR.isFilteredPreBrownian.localItoIntegral
        (fun s ω' ↦ deriv Real.log (R s ω') * amrVolatility N ε σ (R s ω')) t ω
      let C₀ : ℝ := Real.log (R 0 ω) +
        ∫ s in Ioc 0 T, stochLogQuadratic μ γ β σ (stochPhi N ε (R s ω)) ∂nnvolume
      have hconst_div : Tendsto
          (fun t : ℝ≥0 ↦ (C₀ + c₂ * (T : ℝ) - Real.log r) / (t : ℝ) + M t / (t : ℝ))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ≥0 ↦ (C₀ + c₂ * (T : ℝ) - Real.log r) / (t : ℝ))
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
        simpa only [add_zero] using h1.add hm_lim
      obtain ⟨t, ht_ge, ht_lt⟩ := ((eventually_ge_atTop (T + 1)).and
        (hconst_div.eventually (Iio_mem_nhds hc₂))).exists
      have hTt : T ≤ t := (le_add_of_nonneg_right zero_le).trans ht_ge
      have ht_pos : (0 : ℝ) < (t : ℝ) := by
        have h1 : (1 : ℝ) ≤ (t : ℝ) := by
          have : (T + 1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
          linarith [T.coe_nonneg]
        linarith
      have hint := stochLogQuadratic_integrableOn_Ioc (μ := μ) (γ := γ) (β := β) (σ := σ)
        hε hcR hmem t
      have hfin : nnvolume (Ioc T t) ≠ ∞ := by simp [nnvolume_Ioc]
      have htail : ∫ s in Ioc T t, stochLogQuadratic μ γ β σ (stochPhi N ε (R s ω)) ∂nnvolume ≤
          -c₂ * ((t : ℝ) - (T : ℝ)) := by
        calc ∫ s in Ioc T t, stochLogQuadratic μ γ β σ (stochPhi N ε (R s ω)) ∂nnvolume
            ≤ ∫ _ in Ioc T t, (-c₂) ∂nnvolume :=
              setIntegral_mono_on (hint.mono_set (Ioc_subset_Ioc_left zero_le))
                (integrableOn_const (hs := hfin)) measurableSet_Ioc
                fun s hs ↦ hc₂_le (R s ω) ⟨hstay s hs.1.le, (hmem s).2⟩
          _ = -c₂ * ((t : ℝ) - (T : ℝ)) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
                ENNReal.coe_toReal, NNReal.coe_sub hTt, mul_comm]
      have hsplit := split_integral_Ioc_nnvolume hTt hint
      have heq_t := hito t
      have hr_pos : 0 < r := hξ_mem.1.trans hr
      have hlog_r : Real.log r ≤ Real.log (R t ω) :=
        Real.log_le_log hr_pos (hstay t hTt)
      have hc₂_le_div : c₂ ≤ (C₀ + c₂ * (T : ℝ) - Real.log r) / (t : ℝ) + M t / (t : ℝ) := by
        have hlin : c₂ * (t : ℝ) ≤ (C₀ + c₂ * (T : ℝ) - Real.log r) + M t := by
          dsimp only [C₀]; linarith
        rw [← add_div, le_div_iff₀ ht_pos]
        exact hlin
      linarith [mem_Iio.mp ht_lt]
  have hliminf : ∀ᵐ ω ∂P, Filter.liminf (fun t : ℝ≥0 ↦ R t ω) atTop ≤ ξ_s := by
    filter_upwards [hrec, hR_Ioo] with ω hω hmem
    by_contra! hgt
    have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop (fun t : ℝ≥0 ↦ R t ω) := by
      refine ⟨0, ?_⟩
      change ∀ᶠ (t : ℝ≥0) in atTop, 0 ≤ R t ω
      exact Eventually.of_forall fun t ↦ (hmem t).1.le
    let r : ℝ := (ξ_s + Filter.liminf (fun t : ℝ≥0 ↦ R t ω) atTop) / 2
    have hev := Filter.eventually_lt_of_lt_liminf (u := fun t : ℝ≥0 ↦ R t ω)
      (b := r) (by dsimp [r]; linarith) hbdd
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev
    obtain ⟨t, htT, hrt⟩ := hω r (by dsimp [r]; linarith) T
    exact absurd hrt (not_lt_of_ge (hT t htT).le)
  exact ⟨hrec, hliminf, prob_eq_one_of_ae hliminf⟩

private lemma exists_halfline_poisson_solution {b_t : ℝ → ℝ} (hb_t : ContDiff ℝ 2 b_t)
    {c_neg c_pos A B : ℝ} (hc_neg : 0 < c_neg) (hc_pos : 0 < c_pos)
    (hA0 : A ≤ 0) (h_neg : ∀ y ≤ A, c_neg ≤ b_t y) (h_pos : ∀ y ≥ B, b_t y ≤ -c_pos) :
    ∃ (U : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧ ContDiff ℝ 2 U ∧ (∀ y : ℝ, |deriv U y| ≤ M) ∧
      ∀ y ≤ 0, U y ≤ 0 ∧ b_t y * deriv U y + (1 / 2 : ℝ) * deriv (deriv U) y = 1 := by
  let p : ℝ → ℝ := fun y ↦ Real.exp (2 * ∫ u in (0 : ℝ)..y, b_t u)
  have hp_cd : ContDiff ℝ 3 p := contDiff_exp_two_integral hb_t
  have hp_pos : ∀ y, 0 < p y := fun _ ↦ Real.exp_pos _
  have hp_int : Integrable p volume :=
    integrable_exp_two_integral_of_eventually_ge_pos_le_neg hb_t.continuous hc_neg hc_pos
      h_neg h_pos
  have hp_deriv : ∀ y, HasDerivAt p (2 * b_t y * p y) y := fun y ↦
    (((hb_t.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt.const_mul 2).exp).congr_deriv
      (by ring)
  let I₀ : ℝ := ∫ v in Iic (0 : ℝ), 2 * p v
  let J : ℝ → ℝ := fun y ↦ I₀ + ∫ v in (0 : ℝ)..y, 2 * p v
  have hJ_deriv : ∀ y, HasDerivAt J (2 * p y) y := fun y ↦
    ((hp_cd.continuous.const_mul 2).integral_hasStrictDerivAt 0 y).hasDerivAt.const_add I₀
  have hJ_cd : ContDiff ℝ 1 J :=
    contDiff_one_iff_deriv.mpr ⟨fun y ↦ (hJ_deriv y).differentiableAt, by
      rw [show deriv J = fun y ↦ 2 * p y from funext fun y ↦ (hJ_deriv y).deriv]
      exact continuous_const.mul hp_cd.continuous⟩
  have hJ_eq_Iic : ∀ y ≤ 0, J y = ∫ v in Iic y, 2 * p v := fun y hy ↦ by
    have h2p : Integrable (fun v ↦ 2 * p v) volume := hp_int.const_mul 2
    have hunion : Iic (0 : ℝ) = Iic y ∪ Ioc y 0 := by
      ext z; simp only [mem_Iic, mem_union, mem_Ioc]
      exact ⟨fun hz ↦ by_cases (fun hzy : z ≤ y ↦ Or.inl hzy)
        (fun hzy ↦ Or.inr ⟨lt_of_not_ge hzy, hz⟩),
        fun h ↦ h.elim (fun hzy ↦ hzy.trans hy) And.right⟩
    have hdisj : Disjoint (Iic y) (Ioc y 0) :=
      disjoint_left.mpr fun _ hz1 hz2 ↦ not_lt_of_ge hz1 hz2.1
    have hsplit : I₀ = (∫ v in Iic y, 2 * p v) + (∫ v in Ioc y 0, 2 * p v) := by
      dsimp only [I₀]
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc h2p.integrableOn h2p.integrableOn]
    have hint_symm : ∫ v in (0 : ℝ)..y, 2 * p v = -∫ v in Ioc y 0, 2 * p v := by
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy]
    dsimp only [J]
    linarith
  let q : ℝ → ℝ := fun y ↦ (p y)⁻¹ * J y
  have hq_deriv : ∀ y, HasDerivAt q (-2 * b_t y * q y + 2) y := fun y ↦ by
    have hinv_d : HasDerivAt (fun z ↦ (p z)⁻¹) (-(2 * b_t y * p y) / (p y) ^ 2) y :=
      (hp_deriv y).inv (hp_pos y).ne'
    refine (hinv_d.mul (hJ_deriv y)).congr_deriv ?_
    dsimp only [q]
    have hp_ne : p y ≠ 0 := (hp_pos y).ne'
    field_simp [hp_ne]
  have hq_cd : ContDiff ℝ 1 q :=
    ((hp_cd.of_le (by norm_num)).inv fun y ↦ (hp_pos y).ne').mul hJ_cd
  have hq_nonneg : ∀ y ≤ 0, 0 ≤ q y := fun y hy ↦ by
    dsimp only [q]
    rw [hJ_eq_Iic y hy]
    exact mul_nonneg (inv_nonneg.mpr (hp_pos y).le)
      (setIntegral_nonneg measurableSet_Iic fun v _ ↦ by positivity [hp_pos v])
  let B_neg : ℝ := ∫ w in Iic (0 : ℝ), 2 * Real.exp ((2 * c_neg) * w)
  have hq_le_A : ∀ y ≤ A, q y ≤ B_neg := fun y hy ↦ by
    have hy0 : y ≤ 0 := hy.trans hA0
    have h2p_int : IntegrableOn (fun v ↦ (p y)⁻¹ * (2 * p v)) (Iic y) volume :=
      (hp_int.const_mul 2 |>.const_mul (p y)⁻¹).integrableOn
    have hexp_int : IntegrableOn (fun v ↦ 2 * Real.exp (2 * c_neg * (v - y))) (Iic y) volume := by
      have h1 := (integrableOn_exp_mul_Iic (a := 2 * c_neg) (by positivity) y).const_mul
        (2 * Real.exp (-2 * c_neg * y))
      refine h1.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Iic fun v _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        mul_assoc (2 : ℝ) (Real.exp _) (Real.exp _), ← Real.exp_add]
      exact le_of_eq (by congr 2; ring)
    have hpt : ∀ v ∈ Iic y, (p y)⁻¹ * (2 * p v) ≤ 2 * Real.exp (2 * c_neg * (v - y)) :=
      fun v (hv : v ≤ y) ↦ by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hb_t.continuous.intervalIntegrable (μ := volume) 0 v)
          (hb_t.continuous.intervalIntegrable (μ := volume) v y)
        have hlow : (y - v) * c_neg ≤ ∫ u in v..y, b_t u := by
          calc (y - v) * c_neg = ∫ _ in v..y, c_neg := by simp
            _ ≤ ∫ u in v..y, b_t u :=
              intervalIntegral.integral_mono_on hv intervalIntegrable_const
                (hb_t.continuous.intervalIntegrable (μ := volume) v y)
                fun u hu ↦ h_neg u (hu.2.trans hy)
        have hexp_eq : (p y)⁻¹ * (2 * p v) =
            2 * Real.exp (2 * (∫ u in (0 : ℝ)..v, b_t u) - 2 * (∫ u in (0 : ℝ)..y, b_t u)) := by
          dsimp only [p]; rw [Real.exp_sub]; field_simp [(Real.exp_pos _).ne']
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    have hshift : ∫ v in Iic y, 2 * Real.exp (2 * c_neg * (v - y)) = B_neg := by
      let g : ℝ → ℝ := (Iic (0 : ℝ)).indicator fun w ↦ 2 * Real.exp ((2 * c_neg) * w)
      have hind_eq : (fun v ↦ g (v - y)) =
          (Iic y).indicator fun v ↦ 2 * Real.exp (2 * c_neg * (v - y)) := by
        ext v; simp only [g, Set.indicator_apply, mem_Iic, sub_nonpos, mul_assoc]
      rw [← integral_indicator measurableSet_Iic, ← hind_eq, integral_sub_right_eq_self g y,
        integral_indicator measurableSet_Iic]
    dsimp only [q]
    rw [hJ_eq_Iic y hy0, ← integral_const_mul, ← hshift]
    exact setIntegral_mono_on h2p_int hexp_int measurableSet_Iic hpt
  let ψ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let θ : ℝ → ℝ := fun y ↦ if y ≤ 0 then 1 else ψ y
  have hθ_one_lt : ∀ z : ℝ, z < 1 → θ z = 1 := fun z hz ↦ by
    dsimp only [θ]; split_ifs with hz0
    · rfl
    · refine ψ.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (lt_of_not_ge hz0)]
      exact hz.le
  have hθ_cd : ContDiff ℝ 1 θ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y < 1
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hy] with z hz
      exact hθ_one_lt z hz
    · have hy_pos : 0 < y := by linarith
      refine (ψ.contDiff.contDiffAt (n := 1)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hy_pos] with z (hz : 0 < z)
      simp [θ, not_le_of_gt hz]
  have hθ_zero_ge : ∀ y : ℝ, 2 ≤ y → θ y = 0 := fun y hy ↦ by
    have hy0 : ¬ y ≤ 0 := by linarith
    simp only [θ, hy0, ↓reduceIte]
    refine ψ.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    exact hy
  let U : ℝ → ℝ := fun y ↦ ∫ u in (0 : ℝ)..y, θ u * q u
  have hU_deriv : ∀ y, HasDerivAt U (θ y * q y) y := fun y ↦
    ((hθ_cd.continuous.mul hq_cd.continuous).integral_hasStrictDerivAt 0 y).hasDerivAt
  have hU_cd : ContDiff ℝ 2 U := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun y ↦ (hU_deriv y).differentiableAt, by simp, ?_⟩
    rw [show deriv U = fun y ↦ θ y * q y from funext fun y ↦ (hU_deriv y).deriv]
    exact hθ_cd.mul hq_cd
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc : IsCompact (Icc A 2)).exists_bound_of_continuousOn
    (hθ_cd.continuous.mul hq_cd.continuous).continuousOn
  let M : ℝ := max (max B_neg M₀) 0
  refine ⟨U, M, le_max_right _ _, hU_cd, fun y ↦ ?_, fun y hy ↦ ?_⟩
  · rw [(hU_deriv y).deriv]
    by_cases hyA : y ≤ A
    · have hy0 : y ≤ 0 := hyA.trans hA0
      rw [hθ_one_lt y (by linarith), one_mul, abs_of_nonneg (hq_nonneg y hy0)]
      exact (hq_le_A y hyA).trans ((le_max_left B_neg M₀).trans (le_max_left _ _))
    · by_cases hy2 : 2 ≤ y
      · rw [hθ_zero_ge y hy2, zero_mul, abs_zero]
        exact le_max_right _ _
      · have hmem : y ∈ Icc A 2 := ⟨le_of_not_ge hyA, le_of_not_ge hy2⟩
        exact (Real.norm_eq_abs _ ▸ hM₀ y hmem).trans
          ((le_max_right B_neg M₀).trans (le_max_left _ _))
  · refine ⟨?_, ?_⟩
    · dsimp only [U]
      rw [intervalIntegral.integral_symm]
      have hnn : 0 ≤ ∫ u in y..(0 : ℝ), θ u * q u :=
        intervalIntegral.integral_nonneg hy fun u hu ↦ by
          rw [hθ_one_lt u (by linarith [hu.2]), one_mul]
          exact hq_nonneg u hu.2
      linarith
    · have hev : deriv U =ᶠ[𝓝 y] q := by
        filter_upwards [isOpen_Iio.mem_nhds (by linarith : y < 1)] with z hz
        rw [(hU_deriv z).deriv, hθ_one_lt z hz, one_mul]
      rw [hev.self_of_nhds, ((hq_deriv y).congr_of_eventuallyEq hev).deriv]
      ring

private lemma contDiffOn_lamperti_vol_two {N ε σ x₀ : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 < σ) (hx₀ : x₀ ∈ Ioo 0 N) :
    ContDiffOn ℝ 2 (lampertiTransform (amrVolatility N ε σ) x₀) (Ioo 0 N) := by
  let σ_d := amrVolatility N ε σ
  have hσ_cont := (stochVolatility_contDiffOn (N := N) (σ := σ) hε 0).continuousOn
  have hσ_pos : ∀ u ∈ Ioo 0 N, 0 < σ_d u := fun _ hu ↦ stochVolatility_pos_on_Ioo hε hσ hu
  have hinv_c1 : ContDiffOn ℝ 1 (fun u ↦ (σ_d u)⁻¹) (Ioo 0 N) :=
    (stochVolatility_contDiffOn hε 1).inv fun u hu ↦ (hσ_pos u hu).ne'
  rw [isOpen_Ioo.contDiffOn_iff]
  intro x hx
  have h11 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
  rw [h11, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun z ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((σ_d z)⁻¹), ?_, ?_⟩
  · exact ⟨Ioo 0 N, isOpen_Ioo.mem_nhds hx, fun z hz ↦
      (hasStrictDerivAt_lampertiTransform_of_mem_Ioo hx₀ hσ_cont hσ_pos hz).hasDerivAt
        |>.hasFDerivAt⟩
  · have hlin : ContDiff ℝ 1 (fun c : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff
    exact hlin.contDiffAt.comp x (hinv_c1.contDiffAt (isOpen_Ioo.mem_nhds hx))

private lemma lamperti_comp_derivs_on_Ioo {N μ γ β ε σ x₀ : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 < σ) (hx₀ : x₀ ∈ Ioo 0 N)
    {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) {x : ℝ} (hx : x ∈ Ioo 0 N) :
    let Λ := lampertiTransform (amrVolatility N ε σ) x₀
    let F := fun z ↦ U (Λ z)
    deriv F x * amrVolatility N ε σ x = deriv U (Λ x) ∧
      deriv F x * amrDrift N μ γ β ε x +
        (1 / 2 : ℝ) * deriv (deriv F) x * (amrVolatility N ε σ x) ^ 2 =
      stochReducedDrift N μ γ β ε σ x₀ (Λ x) * deriv U (Λ x) +
        (1 / 2 : ℝ) * deriv (deriv U) (Λ x) := by
  intro Λ F
  let σ_d := amrVolatility N ε σ
  have hσ_cont := (stochVolatility_contDiffOn (N := N) (σ := σ) hε 0).continuousOn
  have hσ_pos : ∀ z ∈ Ioo 0 N, 0 < σ_d z := fun _ hz ↦ stochVolatility_pos_on_Ioo hε hσ hz
  have hF_deriv_on : ∀ z ∈ Ioo 0 N, HasDerivAt F (deriv U (Λ z) * (σ_d z)⁻¹) z := fun z hz ↦
    ((hU.differentiable (by norm_num) (Λ z)).hasDerivAt).comp z
      (hasStrictDerivAt_lampertiTransform_of_mem_Ioo hx₀ hσ_cont hσ_pos hz).hasDerivAt
  have hF'_eq : deriv F x = deriv U (Λ x) * (σ_d x)⁻¹ := (hF_deriv_on x hx).deriv
  have hσ_ne : σ_d x ≠ 0 := (hσ_pos x hx).ne'
  refine ⟨by rw [hF'_eq, inv_mul_cancel_right₀ hσ_ne], ?_⟩
  have hev : deriv F =ᶠ[𝓝 x] fun z ↦ deriv U (Λ z) * (σ_d z)⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact (hF_deriv_on z hz).deriv
  have hdU' : DifferentiableAt ℝ (deriv U) (Λ x) :=
    (hU.deriv' (n := 1)).differentiable one_ne_zero (Λ x)
  have hd_left : HasDerivAt (fun z ↦ deriv U (Λ z))
      (deriv (deriv U) (Λ x) * (σ_d x)⁻¹) x :=
    hdU'.hasDerivAt.comp x
      (hasStrictDerivAt_lampertiTransform_of_mem_Ioo hx₀ hσ_cont hσ_pos hx).hasDerivAt
  have hd_right : HasDerivAt (fun z ↦ (σ_d z)⁻¹) (-deriv σ_d x / (σ_d x) ^ 2) x := by
    have hd_vol : HasDerivAt σ_d (deriv σ_d x) x :=
      (stochVolatility_hasDerivAt (N := N) (ε := ε) (σ := σ) (by nlinarith [hx.1])).congr_deriv
        (stochVolatility_hasDerivAt (N := N) (ε := ε) (σ := σ) (by nlinarith [hx.1])).deriv.symm
    exact hd_vol.inv hσ_ne
  have hF''_eq : deriv (deriv F) x =
      (deriv (deriv U) (Λ x) * (σ_d x)⁻¹) * (σ_d x)⁻¹ +
        deriv U (Λ x) * (-deriv σ_d x / (σ_d x) ^ 2) :=
    ((hd_left.mul hd_right).congr_of_eventuallyEq hev).deriv
  rw [hF'_eq, hF''_eq, stochReducedDrift_lamperti hε hσ hx₀ hx]
  change (deriv U (Λ x) * (σ_d x)⁻¹) * amrDrift N μ γ β ε x +
      (1 / 2 : ℝ) * ((deriv (deriv U) (Λ x) * (σ_d x)⁻¹) * (σ_d x)⁻¹ +
        deriv U (Λ x) * (-deriv σ_d x / (σ_d x) ^ 2)) * (σ_d x) ^ 2 =
    (amrDrift N μ γ β ε x / σ_d x - (1 / 2 : ℝ) * deriv σ_d x) * deriv U (Λ x) +
      (1 / 2 : ℝ) * deriv (deriv U) (Λ x)
  field_simp [hσ_ne]
  ring

private lemma ae_no_stay_by_poisson
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W R : ℝ≥0 → Ω → ℝ} {N μ γ β ε σ x₀ : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 < σ) (hx₀ : x₀ ∈ Ioo 0 N)
    {U : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hU : ContDiff ℝ 2 U) (hU'_bd : ∀ y, |deriv U y| ≤ M)
    {S : ℝ → Prop}
    (hside : ∀ x ∈ Ioo 0 N,
      S x → U (lampertiTransform (amrVolatility N ε σ) x₀ x) ≤ 0 ∧
        stochReducedDrift N μ γ β ε σ x₀
          (lampertiTransform (amrVolatility N ε σ) x₀ x) *
            deriv U (lampertiTransform (amrVolatility N ε σ) x₀ x) +
          (1 / 2 : ℝ) * deriv (deriv U) (lampertiTransform (amrVolatility N ε σ) x₀ x) = 1)
    (hR : IsItoProcess ℱ W P R (fun t ω ↦ amrDrift N μ γ β ε (R t ω))
      (fun t ω ↦ amrVolatility N ε σ (R t ω)))
    (hR_Ioo : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω ∈ Ioo 0 N) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ t ≥ T, ¬ S (R t ω) := by
  let Λ := lampertiTransform (amrVolatility N ε σ) x₀
  let F : ℝ → ℝ := fun z ↦ U (Λ z)
  have hF_c2 : ContDiffOn ℝ 2 F (Ioo 0 N) :=
    hU.comp_contDiffOn (contDiffOn_lamperti_vol_two hε hσ hx₀)
  have hpred_dF : IsStronglyPredictable ℱ (fun s ω ↦ deriv F (R s ω)) :=
    ((measurable_deriv F).comp hR.isStronglyPredictable_X.measurable).stronglyMeasurable
  have hpred_int : IsStronglyPredictable ℱ
      (fun s ω ↦ deriv F (R s ω) * amrVolatility N ε σ (R s ω)) :=
    hpred_dF.mul hR.locallyBrownianIntegrable_diff.isStronglyPredictable
  have hbd_int : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      |deriv F (R t ω) * amrVolatility N ε σ (R t ω)| ≤ M := by
    filter_upwards [hR_Ioo] with ω hmem t
    rw [(lamperti_comp_derivs_on_Ioo (μ := μ) (γ := γ) (β := β) hε hσ hx₀ hU (hmem t)).1]
    exact hU'_bd _
  have hm_lim := hR.isFilteredPreBrownian.ae_tendsto_nnreal_localItoIntegral_div_zero_of_ae_bound
    hR.ae_continuous_W hpred_int hM hbd_int
  let b_t := stochReducedDrift N μ γ β ε σ x₀
  have hb_t_cont : Continuous b_t :=
    (stochReducedDrift_contDiff (hx₀.1.trans hx₀.2) hε hσ hx₀).continuous
  have hU'_cont : Continuous (deriv U) := hU.continuous_deriv (by norm_num)
  have hU''_cont : Continuous (deriv (deriv U)) := (hU.deriv' (n := 1)).continuous_deriv_one
  have hΛ_cont : ContinuousOn Λ (Ioo 0 N) :=
    continuousOn_lampertiTransform_Ioo hx₀ (stochVolatility_contDiffOn hε 0).continuousOn
      fun _ hu ↦ stochVolatility_pos_on_Ioo hε hσ hu
  filter_upwards [hR.comp_contDiffOn_indist isOpen_Ioo hF_c2 hR_Ioo, hm_lim,
    hR.ae_continuous_X, hR_Ioo] with ω hito hmlim hcR hmem T
  by_contra! hstay
  let M_proc : ℝ≥0 → ℝ := fun t ↦ hR.isFilteredPreBrownian.localItoIntegral
    (fun s ω' ↦ deriv F (R s ω') * amrVolatility N ε σ (R s ω')) t ω
  let g : ℝ≥0 → ℝ := fun s ↦ b_t (Λ (R s ω)) * deriv U (Λ (R s ω)) +
    (1 / 2 : ℝ) * deriv (deriv U) (Λ (R s ω))
  have hg_cont : Continuous g := by
    have hΛR : Continuous (fun s ↦ Λ (R s ω)) := hΛ_cont.comp_continuous hcR hmem
    exact ((hb_t_cont.comp hΛR).mul (hU'_cont.comp hΛR)).add
      (continuous_const.mul (hU''_cont.comp hΛR))
  let C₀ : ℝ := F (R 0 ω) + ∫ s in Ioc 0 T, g s ∂nnvolume
  have hdiv_lim : Tendsto (fun t : ℝ≥0 ↦ (-(C₀ - (T : ℝ))) / (t : ℝ) - M_proc t / (t : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ≥0 ↦ (-(C₀ - (T : ℝ))) / (t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    simpa only [sub_zero] using h1.sub hmlim
  obtain ⟨t, ht_ge, ht_lt⟩ := ((eventually_ge_atTop (T + 1)).and
    (hdiv_lim.eventually (Iio_mem_nhds zero_lt_one))).exists
  have hTt : T ≤ t := (le_add_of_nonneg_right zero_le).trans ht_ge
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : (T + 1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
    linarith [T.coe_nonneg]
  have hito_t := hito t
  have hint_eq : ∫ s in Ioc 0 t, (deriv F (R s ω) * amrDrift N μ γ β ε (R s ω) +
        (1 / 2) * deriv (deriv F) (R s ω) * (amrVolatility N ε σ (R s ω)) ^ 2) ∂nnvolume =
      ∫ s in Ioc 0 t, g s ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      (lamperti_comp_derivs_on_Ioo hε hσ hx₀ hU (hmem s)).2
  rw [hint_eq, split_integral_Ioc_nnvolume hTt hg_cont.integrableOn_Ioc] at hito_t
  have htail_one : ∫ s in Ioc T t, g s ∂nnvolume = (t : ℝ) - (T : ℝ) := by
    have hcongr : ∫ s in Ioc T t, g s ∂nnvolume = ∫ _ in Ioc T t, (1 : ℝ) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        (hside (R s ω) (hmem s) (hstay s hs.1.le)).2
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, nnvolume_Ioc,
      ENNReal.coe_toReal, NNReal.coe_sub hTt]
  have hFt_nonpos : F (R t ω) ≤ 0 := (hside (R t ω) (hmem t) (hstay t hTt)).1
  have h1_le : (1 : ℝ) ≤ (-(C₀ - (T : ℝ))) / (t : ℝ) - M_proc t / (t : ℝ) := by
    rw [← sub_div, le_div_iff₀ ht_pos]
    dsimp only [C₀]
    linarith
  linarith [mem_Iio.mp ht_lt]

/-- Recurrent neighborhood and exact level visits to $\xi_s = \mathrm{stochPersistenceLevel}$ along
any $(0, N)$-valued `IsItoProcess` solution when $\mathcal{K}_0^s > 1$: almost surely (and with
probability $1$), for every $T \ge 0$ there exists $t \ge T$ such that $R_t = \xi_s$. -/
theorem stoch_persistence_visits_level
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W R : ℝ≥0 → Ω → ℝ} {N μ γ β ε σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ)
    (hR : IsItoProcess ℱ W P R (fun t ω ↦ amrDrift N μ γ β ε (R t ω))
      (fun t ω ↦ amrVolatility N ε σ (R t ω)))
    (hR_Ioo : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω ∈ Ioo 0 N) :
    let ξ_s := stochPersistenceLevel N μ γ β ε σ
    (∀ᵐ ω ∂P, ∀ δ > 0, ∀ T : ℝ≥0, ∃ t ≥ T, |R t ω - ξ_s| < δ) ∧
    (∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ t ≥ T, R t ω = ξ_s) ∧
    P {ω | ∀ T : ℝ≥0, ∃ t ≥ T, R t ω = ξ_s} = 1 := by
  intro ξ_s
  have : IsProbabilityMeasure P := (hR.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hξ_mem := stochPersistenceLevel_mem_Ioo hN hμ hγ hε hσ hK
  let b_t := stochReducedDrift N μ γ β ε σ ξ_s
  have hb_t_cd : ContDiff ℝ 2 b_t := stochReducedDrift_contDiff hN hε hσ hξ_mem
  obtain ⟨c_neg, c_pos, A, B, hc_neg, hc_pos, hA0, hB0, h_neg, h_pos⟩ :=
    speedDensity_bounds_of_gt_one (β := β) hN hμ hγ hε hσ hK hξ_mem
  obtain ⟨U_lo, M_lo, hM_lo, hU_lo_cd, hU_lo_bd, hU_lo_eq⟩ :=
    exists_halfline_poisson_solution hb_t_cd hc_neg hc_pos hA0 h_neg h_pos
  let b_flip : ℝ → ℝ := fun y ↦ -b_t (-y)
  have hb_flip_cd : ContDiff ℝ 2 b_flip := (hb_t_cd.comp contDiff_neg).neg
  obtain ⟨U_fl, M_fl, hM_fl, hU_fl_cd, hU_fl_bd, hU_fl_eq⟩ :=
    exists_halfline_poisson_solution hb_flip_cd hc_pos hc_neg (neg_nonpos.mpr hB0)
      (fun y (hy : y ≤ -B) ↦ by dsimp only [b_flip]; linarith [h_pos (-y) (by linarith)])
      (fun y (hy : -A ≤ y) ↦ by dsimp only [b_flip]; linarith [h_neg (-y) (by linarith)])
  let U_hi : ℝ → ℝ := fun y ↦ U_fl (-y)
  have hU_hi_cd : ContDiff ℝ 2 U_hi := hU_fl_cd.comp contDiff_neg
  have hU_hi_d1 : ∀ y, deriv U_hi y = -deriv U_fl (-y) := fun y ↦ by
    have hd := (hU_fl_cd.differentiable (by norm_num) (-y)).hasDerivAt.comp y (hasDerivAt_neg y)
    have hfun : (fun z ↦ U_fl (-z)) = U_fl ∘ Neg.neg := rfl
    rw [show U_hi = U_fl ∘ Neg.neg from hfun, hd.deriv]
    ring
  have hU_hi_d2 : ∀ y, deriv (deriv U_hi) y = deriv (deriv U_fl) (-y) := fun y ↦ by
    have hd := (((hU_fl_cd.deriv' (n := 1)).differentiable one_ne_zero (-y)).hasDerivAt.comp y
      (hasDerivAt_neg y)).neg
    have hfun : (fun z ↦ -deriv U_fl (-z)) = -deriv U_fl ∘ Neg.neg := rfl
    rw [funext hU_hi_d1, hfun, hd.deriv]
    ring
  have hΛ_mono := strictMonoOn_lampertiTransform_Ioo hξ_mem
    (stochVolatility_contDiffOn hε 0).continuousOn
    fun _ hu ↦ stochVolatility_pos_on_Ioo hε hσ hu
  have habove : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ t ≥ T, ξ_s < R t ω := by
    have h := ae_no_stay_by_poisson (S := fun x ↦ x ≤ ξ_s) hε hσ hξ_mem hM_lo hU_lo_cd hU_lo_bd
      (fun x hx hxle ↦ by
        have hΛ_nonpos : lampertiTransform (amrVolatility N ε σ) ξ_s x ≤ 0 := by
          simpa only [lampertiTransform_self] using hΛ_mono.monotoneOn hx hξ_mem hxle
        exact hU_lo_eq _ hΛ_nonpos) hR hR_Ioo
    exact h.mono fun _ hω T ↦ let ⟨t, ht, hnot⟩ := hω T; ⟨t, ht, lt_of_not_ge hnot⟩
  have hbelow : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ t ≥ T, R t ω < ξ_s := by
    have h := ae_no_stay_by_poisson (S := fun x ↦ ξ_s ≤ x) hε hσ hξ_mem hM_fl hU_hi_cd
      (fun y ↦ by rw [hU_hi_d1, abs_neg]; exact hU_fl_bd (-y))
      (fun x hx hxge ↦ by
        have hΛ_nonneg : 0 ≤ lampertiTransform (amrVolatility N ε σ) ξ_s x := by
          simpa only [lampertiTransform_self] using hΛ_mono.monotoneOn hξ_mem hx hxge
        have hfl := hU_fl_eq (-lampertiTransform (amrVolatility N ε σ) ξ_s x)
          (neg_nonpos.mpr hΛ_nonneg)
        refine ⟨hfl.1, ?_⟩
        rw [hU_hi_d1, hU_hi_d2]
        have hb : b_flip (-lampertiTransform (amrVolatility N ε σ) ξ_s x) =
            -b_t (lampertiTransform (amrVolatility N ε σ) ξ_s x) := by
          dsimp only [b_flip]; rw [neg_neg]
        rw [hb] at hfl
        linarith [hfl.2]) hR hR_Ioo
    exact h.mono fun _ hω T ↦ let ⟨t, ht, hnot⟩ := hω T; ⟨t, ht, lt_of_not_ge hnot⟩
  have hexact : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ t ≥ T, R t ω = ξ_s := by
    filter_upwards [habove, hbelow, hR.ae_continuous_X] with ω hhi hlo hcR T
    obtain ⟨t₁, ht₁, hgt⟩ := hhi T
    obtain ⟨t₂, ht₂, hlt⟩ := hlo t₁
    have hmem : ξ_s ∈ Icc (R t₂ ω) (R t₁ ω) := ⟨hlt.le, hgt.le⟩
    obtain ⟨t, ht_Icc, hRt⟩ := intermediate_value_Icc' ht₂ hcR.continuousOn hmem
    exact ⟨t, ht₁.trans ht_Icc.1, hRt⟩
  have hnhds : ∀ᵐ ω ∂P, ∀ δ > 0, ∀ T : ℝ≥0, ∃ t ≥ T, |R t ω - ξ_s| < δ := by
    filter_upwards [hexact] with ω hω δ hδ T
    obtain ⟨t, ht, hRt⟩ := hω T
    exact ⟨t, ht, by simp [hRt, hδ]⟩
  exact ⟨hnhds, hexact, prob_eq_one_of_ae hexact⟩

/-- Superthreshold stochastic persistence along any $(0, N)$-valued `IsItoProcess` solution when
$\mathcal{K}_0^s > 1$: $\xi_s \in (0, N)$, $\limsup_{t \to \infty} R_t \ge \xi_s$ and
$\liminf_{t \to \infty} R_t \le \xi_s$ almost surely (and with probability $1$), and $R_t$ visits
both every $\delta$-neighborhood of $\xi_s$ and the exact level $\xi_s$ at arbitrarily large times
almost surely. -/
theorem stoch_persistence_of_itoProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W R : ℝ≥0 → Ω → ℝ} {N μ γ β ε σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ)
    (hR : IsItoProcess ℱ W P R (fun t ω ↦ amrDrift N μ γ β ε (R t ω))
      (fun t ω ↦ amrVolatility N ε σ (R t ω)))
    (hR_Ioo : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω ∈ Ioo 0 N) :
    let ξ_s := stochPersistenceLevel N μ γ β ε σ
    ξ_s ∈ Ioo 0 N ∧
      (∀ᵐ ω ∂P, ξ_s ≤ Filter.limsup (fun t : ℝ≥0 ↦ R t ω) atTop) ∧
      P {ω | ξ_s ≤ Filter.limsup (fun t : ℝ≥0 ↦ R t ω) atTop} = 1 ∧
      (∀ᵐ ω ∂P, Filter.liminf (fun t : ℝ≥0 ↦ R t ω) atTop ≤ ξ_s) ∧
      P {ω | Filter.liminf (fun t : ℝ≥0 ↦ R t ω) atTop ≤ ξ_s} = 1 ∧
      (∀ᵐ ω ∂P, ∀ δ > 0, ∀ T : ℝ≥0, ∃ t ≥ T, |R t ω - ξ_s| < δ) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ t ≥ T, R t ω = ξ_s) ∧
      P {ω | ∀ T : ℝ≥0, ∃ t ≥ T, R t ω = ξ_s} = 1 := by
  obtain ⟨_, hsup_ae, hsup_p⟩ := stoch_persistence_limsup_ge hN hμ hγ hε hσ hK hR hR_Ioo
  obtain ⟨_, hinf_ae, hinf_p⟩ := stoch_persistence_liminf_le hN hμ hγ hε hσ hK hR hR_Ioo
  obtain ⟨hnhds, hexact, hexact_p⟩ := stoch_persistence_visits_level hN hμ hγ hε hσ hK hR hR_Ioo
  exact ⟨stochPersistenceLevel_mem_Ioo hN hμ hγ hε hσ hK, hsup_ae, hsup_p, hinf_ae, hinf_p,
    hnhds, hexact, hexact_p⟩

/-- Superthreshold stochastic persistence for $R_0 \in (0, N)$ when $\mathcal{K}_0^s > 1$:
$\xi_s = \mathrm{stochPersistenceLevel} \in (0, N)$, a global $(0, N)$-valued Brownian Itô solution
starting at $R_0$ exists, and every $(0, N)$-valued `IsItoProcess` solution starting almost surely
at $R_0$ satisfies the $\ln R_0$-anchored logarithmic Itô formula,
$\limsup_{t \to \infty} R_t \ge \xi_s$ and $\liminf_{t \to \infty} R_t \le \xi_s$ almost surely
(with probability $1$), and recurrent neighborhood and exact visits $R_t = \xi_s$ for arbitrarily
large $t$ almost surely (with probability $1$). -/
theorem stoch_persistence.{u} {N μ γ β ε σ R₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ) (hR₀ : R₀ ∈ Ioo 0 N) :
    let ξ_s := stochPersistenceLevel N μ γ β ε σ
    ξ_s ∈ Ioo 0 N ∧
      ExistsSDESolutionOn (amrDrift N μ γ β ε) (amrVolatility N ε σ) (Ioo 0 N) R₀ ∧
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W R : ℝ≥0 → Ω → ℝ}
        (hR : IsItoProcess ℱ W P R (fun t ω ↦ amrDrift N μ γ β ε (R t ω))
          (fun t ω ↦ amrVolatility N ε σ (R t ω))),
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω ∈ Ioo 0 N) →
        (∀ᵐ ω ∂P, R 0 ω = R₀) →
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          Real.log (R t ω) =
            Real.log R₀ +
              (∫ s in Ioc 0 t, stochLogQuadratic μ γ β σ (stochPhi N ε (R s ω)) ∂nnvolume) +
              hR.isFilteredPreBrownian.localItoIntegral
                (fun s ω' ↦ deriv Real.log (R s ω') * amrVolatility N ε σ (R s ω')) t ω) ∧
        (∀ᵐ ω ∂P, ξ_s ≤ Filter.limsup (fun t : ℝ≥0 ↦ R t ω) atTop) ∧
        P {ω | ξ_s ≤ Filter.limsup (fun t : ℝ≥0 ↦ R t ω) atTop} = 1 ∧
        (∀ᵐ ω ∂P, Filter.liminf (fun t : ℝ≥0 ↦ R t ω) atTop ≤ ξ_s) ∧
        P {ω | Filter.liminf (fun t : ℝ≥0 ↦ R t ω) atTop ≤ ξ_s} = 1 ∧
        (∀ᵐ ω ∂P, ∀ δ > 0, ∀ T : ℝ≥0, ∃ t ≥ T, |R t ω - ξ_s| < δ) ∧
        (∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ t ≥ T, R t ω = ξ_s) ∧
        P {ω | ∀ T : ℝ≥0, ∃ t ≥ T, R t ω = ξ_s} = 1 := by
  intro ξ_s
  refine ⟨stochPersistenceLevel_mem_Ioo hN hμ hγ hε hσ hK,
    stoch_existsSDESolutionOn_Ioo hN hμ hγ hε hσ hR₀, ?_⟩
  intro Ω mΩ ℱ P W R hR hR_Ioo hR0
  have hito_R₀ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Real.log (R t ω) =
        Real.log R₀ +
          (∫ s in Ioc 0 t, stochLogQuadratic μ γ β σ (stochPhi N ε (R s ω)) ∂nnvolume) +
          hR.isFilteredPreBrownian.localItoIntegral
            (fun s ω' ↦ deriv Real.log (R s ω') * amrVolatility N ε σ (R s ω')) t ω := by
    filter_upwards [stoch_log_ito hR hR_Ioo, hR0] with ω hito h0 t
    rw [← h0]
    exact hito t
  exact ⟨hito_R₀, (stoch_persistence_of_itoProcess hN hμ hγ hε hσ hK hR hR_Ioo).2⟩

end Persistence

/-! ### 2. Stationary Distribution and Total-Variation Ergodicity -/

section StationaryDistribution

/-- Stationary probability existence, $(0, N)$-supported uniqueness, and continuous-time
total-variation ergodicity for the stochastic AMR equation when $\mathcal{K}_0^s > 1$ and
$R_0 \in (0, N)$: there exist a filtered probability space, continuous driving Brownian motion $W$
with pushforward law `canonicalWienerMeasure`, $(0, N)$-valued `IsItoProcess` solution $R$ starting
at $R_0$, Markov transition semigroup $(\kappa_t)$, and stationary probability measure $\mu_\infty$
supported on $(0, N)$ that is invariant under $\kappa_t$ for all $t \ge 0$, uniquely invariant
among all probability measures supported on $(0, N)$ for every $\Delta > 0$, and attracts the
marginal law $\mathbb{P} \circ R_t^{-1}$ in total variation as $t \to \infty$. -/
theorem stoch_stationary_distribution {N μ γ β ε σ R₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ) (hR₀ : R₀ ∈ Ioo 0 N) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
      let _ : MeasurableSpace Ω := mΩ
      ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℝ≥0 mΩ)
        (W R : ℝ≥0 → Ω → ℝ) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
        (κ : ℝ → Kernel ℝ ℝ) (μ_inf : Measure ℝ) (_ : IsProbabilityMeasure μ_inf),
        P.map (fun ω ↦ (⟨fun t ↦ W t ω, hcW ω⟩ : C(ℝ≥0, ℝ))) = canonicalWienerMeasure ∧
        (∀ t ω, R t ω ∈ Ioo 0 N) ∧
        (∀ ω, R 0 ω = R₀) ∧
        IsItoProcess ℱ W P R (fun t ω ↦ amrDrift N μ γ β ε (R t ω))
          (fun t ω ↦ amrVolatility N ε σ (R t ω)) ∧
        (∀ t : ℝ≥0, P.map (R t) = κ (t : ℝ) R₀) ∧
        IsMarkovSemigroup κ ∧
        μ_inf (Ioo 0 N)ᶜ = 0 ∧
        (∀ t : ℝ, 0 ≤ t → (κ t).Invariant μ_inf) ∧
        (∀ Δ : ℝ, 0 < Δ → ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
          ν (Ioo 0 N)ᶜ = 0 → (κ Δ).Invariant ν → ν = μ_inf) ∧
        Tendsto (fun t : ℝ≥0 ↦ tvDist (P.map (R t)) μ_inf) atTop (𝓝 0) :=
  exists_boundedInterval_ergodic_diffusion hR₀ (stochVolatility_contDiffOn hε 2)
    (fun _ hx ↦ stochVolatility_pos_on_Ioo hε hσ hx)
    (stochLamperti_tendsto_zero hN hε hσ hR₀) (stochLamperti_tendsto_N hN hε hσ hR₀)
    (stochReducedDrift_contDiff hN hε hσ hR₀)
    (fun _ hx ↦ stochReducedDrift_lamperti hε hσ hR₀ hx)
    (integrable_speedDensity_of_gt_one hN hμ hγ hε hσ hK hR₀)

end StationaryDistribution

end Papers.arxiv_2411_05235

end
