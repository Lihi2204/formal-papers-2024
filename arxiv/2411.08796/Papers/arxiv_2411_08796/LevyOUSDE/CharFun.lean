module

/- Source paper attribution (adapted work):
   Adapted from: Fabián Crocce and Ernesto Mordecki, "Optimal stopping for Markov processes with
   positive jumps", arXiv:2411.08796 (v1), https://arxiv.org/abs/2411.08796. Copyright (c) 2024
   Fabián Crocce and Ernesto Mordecki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2411_08796.LevyOUSDE.Noise

import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
import PaperLib.Probability.StochasticProcess.Optional.Cadlag
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Discounted Dynkin Identity, Characteristic Function, and Integral Generator Equation

Discounted Itô–Dynkin expectation identity (`\eqref{eq:itoO-U-expectation}`), infinite-horizon
Green-operator inversion, exact closed-form characteristic function `levyOUCharFun`, frequency
derivative `deriv_levyOUCharFun`, and integral generator equation (`\eqref{eq:hxtz}`) for the
Lévy-driven Ornstein–Uhlenbeck process (`lines 796–864` of `arXiv:2411.08796v1`).

## Main declarations

* `Papers.«arxiv-2411.08796».integral_exp_neg_mul_levyOUProcess_sub_eq`,
  `ProbabilityTheory.tendsto_exp_neg_mul_integral_levyOUProcess`,
  `Papers.«arxiv-2411.08796».integral_Ioi_integral_levyOUProcess_eq`.
* `Papers.«arxiv-2411.08796».levyOUCharFun`, `Papers.«arxiv-2411.08796».levyOUCharFun_def`,
  `Papers.«arxiv-2411.08796».levyOUCharFun_zero_freq`,
  `Papers.«arxiv-2411.08796».levyOUCharFun_zero_time`,
  `Papers.«arxiv-2411.08796».levyOUCharFun_eq`, `Papers.«arxiv-2411.08796».deriv_levyOUCharFun`,
  `Papers.«arxiv-2411.08796».levyOUCharFun_sub_exp_eq_integral`,
  `Papers.«arxiv-2411.08796».levyOUCharFun_one_sub_exp_eq_integral`.

## Source correspondence

* `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`,
  `\label{section:application}`):
  * `\label{eq:itoO-U-expectation}` (`lines 796–810`):
    `integral_exp_neg_mul_levyOUProcess_sub_eq`,
    `tendsto_exp_neg_mul_integral_levyOUProcess`,
    `integral_Ioi_integral_levyOUProcess_eq`.
  * `\label{eq:hxtz}` (`lines 827–844`): `levyOUCharFun`, `levyOUCharFun_eq`,
    `deriv_levyOUCharFun`, `levyOUCharFun_sub_exp_eq_integral`,
    `levyOUCharFun_one_sub_exp_eq_integral`.

## Formalization notes

* Section 4, lines 831–843 (`\eqref{eq:hxtz}`, `arXiv:2411.08796v1`): the diffusion generator term
  is written $-\frac{z^2}{2}$, specializing the general volatility parameter $\sigma$ of line 754
  to $\sigma = 1$. Both the general-$\sigma$ identity (`levyOUCharFun_sub_exp_eq_integral`) and
  the $\sigma = 1$ specialization (`levyOUCharFun_one_sub_exp_eq_integral`) are formalized here.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2411_08796

/-! ### Discounted Itô–Dynkin expectation and Green-operator identities -/

section DiscountedDynkinAndGreen

/-- **Discounted Itô–Dynkin expectation identity (`\eqref{eq:itoO-U-expectation}`, line 798)**:
for `0 < γ`, `0 ≤ lam`, `0 < β`, `0 ≤ t`, and `α σ x : ℝ`,
`𝔼_x[e^{-α t} X_t] - x = -𝔼_x[∫_0^t (X_{s^-} (α + γ) - λ / β) e^{-α s} ds]`. -/
theorem integral_exp_neg_mul_levyOUProcess_sub_eq {γ : ℝ} (hγ : 0 < γ) {lam β : ℝ}
    (hlam : 0 ≤ lam) (hβ : 0 < β) (α σ x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (-α * t) * levyOUProcess γ σ lam β x t ω ∂(levyOUNoiseMeasure lam β) - x =
      -∫ ω, (∫ s in (0 : ℝ)..t,
          (pathLeftLim (fun u ↦ levyOUProcess γ σ lam β x u ω) s * (α + γ) - lam / β) *
            Real.exp (-α * s))
        ∂(levyOUNoiseMeasure lam β) := by
  let P := levyOUNoiseMeasure lam β
  let μ := volume.restrict (Ioc (0 : ℝ) t)
  let X : ℝ → LevyOUNoiseSpace → ℝ := fun s ω ↦ levyOUProcess γ σ lam β x s ω
  let X_ : ℝ → LevyOUNoiseSpace → ℝ := fun s ω ↦ pathLeftLim (fun u ↦ X u ω) s
  have hX_meas : Measurable (Function.uncurry fun (ω : LevyOUNoiseSpace) (s : ℝ) ↦ X (max s 0) ω) :=
    measurable_levyOUProcess_uncurry γ σ lam β x
  have hX_prod_int : Integrable (fun q : LevyOUNoiseSpace × ℝ ↦ X q.2 q.1) (P.prod μ) := by
    have heq_ae : (fun q : LevyOUNoiseSpace × ℝ ↦ X q.2 q.1) =ᵐ[P.prod μ]
        fun q ↦ X (max q.2 0) q.1 := by
      have hae_s : ∀ᵐ q : LevyOUNoiseSpace × ℝ ∂(P.prod μ), q.2 ∈ Ioc 0 t :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae_s] with q hq
      rw [max_eq_left hq.1.le]
    rw [integrable_congr heq_ae]
    change Integrable (Function.uncurry fun ω s ↦ X (max s 0) ω) (P.prod μ)
    rw [integrable_prod_iff' hX_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (integrable_levyOUProcess_and_parts hlam hβ hs.1.le).congr
        (ae_of_all _ fun ω ↦ by dsimp [X]; rw [max_eq_left hs.1.le])
    · let M : ℝ := |x| + |σ| / Real.sqrt (Real.pi * γ) + lam * t / β
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono' ?_ ?_
      · exact hX_meas.stronglyMeasurable.norm.integral_prod_left.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hle := integral_abs_levyOUProcess_le hγ hlam hβ σ x hs.1.le
        have hcongr : ∫ ω, ‖Function.uncurry (fun ω s ↦ X (max s 0) ω) (ω, s)‖ ∂P =
            ∫ ω, |X s ω| ∂P :=
          integral_congr_ae (ae_of_all _ fun ω ↦ by
            change ‖X (max s 0) ω‖ = |X s ω|
            rw [max_eq_left hs.1.le, Real.norm_eq_abs])
        rw [hcongr]
        have hexp1 : Real.exp (-γ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        calc ∫ ω, |X s ω| ∂P
            ≤ |x| * Real.exp (-γ * s) + |σ| / Real.sqrt (Real.pi * γ) + lam * s / β := hle
          _ ≤ |x| * 1 + |σ| / Real.sqrt (Real.pi * γ) + lam * t / β := by gcongr; exact hs.2
          _ = M := by dsimp [M]; ring
  have hcongr_ω (ω : LevyOUNoiseSpace) :
      (∫ s in (0 : ℝ)..t, (X_ s ω * (α + γ) - lam / β) * Real.exp (-α * s)) =
        ∫ s, (X s ω * (α + γ) - lam / β) * Real.exp (-α * s) ∂μ := by
    rw [intervalIntegral.integral_of_le ht]
    refine integral_congr_ae ?_
    have hcad_ω := isCadlag_levyOUProcess γ σ lam β x ω
    have hcnt : {u : ℝ≥0 | X u ω ≠ Function.leftLim (fun v : ℝ≥0 ↦ X v ω) u}.Countable :=
      MeasureTheory.countable_jump_ne_of_isCadlag hcad_ω
    have himg_cnt :
        (((↑) : ℝ≥0 → ℝ) ''
          {u : ℝ≥0 | X u ω ≠ Function.leftLim (fun v : ℝ≥0 ↦ X v ω) u}).Countable :=
      hcnt.image _
    have hsub : {s : ℝ | 0 < s ∧ X_ s ω ≠ X s ω} ⊆
        ((↑) : ℝ≥0 → ℝ) '' {u : ℝ≥0 | X u ω ≠ Function.leftLim (fun v : ℝ≥0 ↦ X v ω) u} := by
      rintro s ⟨hs, hne⟩
      let u : ℝ≥0 := ⟨s, hs.le⟩
      have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
      have hmap : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[<] u) (𝓝[<] s) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((NNReal.continuous_coe.tendsto u).mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with v (hv : v < u); exact hv)
      have hlim_eq : X_ s ω = Function.leftLim (fun v : ℝ≥0 ↦ X v ω) u :=
        tendsto_nhds_unique ((tendsto_pathLeftLim hcad_ω hs).comp hmap)
          (hcad_ω.tendsto_nhdsLT_leftLim u)
      exact ⟨u, fun hge ↦ hne (hlim_eq.trans hge.symm), rfl⟩
    have hae_ll : ∀ᵐ s ∂μ, X_ s ω = X s ω := by
      rw [ae_restrict_iff' measurableSet_Ioc, eventually_iff_exists_mem]
      refine ⟨({s : ℝ | 0 < s ∧ X_ s ω ≠ X s ω})ᶜ, ?_, fun s hs hmem ↦ by
        by_contra hne; exact hs ⟨hmem.1, hne⟩⟩
      rw [mem_ae_iff, compl_compl]
      exact measure_mono_null hsub (himg_cnt.measure_zero volume)
    filter_upwards [hae_ll] with s hs
    rw [hs]
  have hswap : ∫ ω, (∫ s in (0 : ℝ)..t,
      (X_ s ω * (α + γ) - lam / β) * Real.exp (-α * s)) ∂P =
      ∫ s in (0 : ℝ)..t, ((∫ ω, X s ω ∂P) * (α + γ) - lam / β) * Real.exp (-α * s) := by
    simp_rw [hcongr_ω]
    have hF_int : Integrable (fun q : LevyOUNoiseSpace × ℝ ↦
        (X q.2 q.1 * (α + γ) - lam / β) * Real.exp (-α * q.2)) (P.prod μ) := by
      obtain ⟨E_bd, hE_bd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).bddAbove_image
        (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-α * s)).continuousOn
      have hae_s : ∀ᵐ q : LevyOUNoiseSpace × ℝ ∂(P.prod μ), q.2 ∈ Ioc 0 t :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      have h1 : Integrable (fun q : LevyOUNoiseSpace × ℝ ↦
          X q.2 q.1 * ((α + γ) * Real.exp (-α * q.2))) (P.prod μ) := by
        refine (hX_prod_int.norm.const_mul (|α + γ| * max E_bd 0)).mono'
          (hX_prod_int.aestronglyMeasurable.mul (by fun_prop)) ?_
        filter_upwards [hae_s] with q hq
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hE : Real.exp (-α * q.2) ≤ max E_bd 0 :=
          (hE_bd (mem_image_of_mem _ (Ioc_subset_Icc_self hq))).trans (le_max_left _ _)
        calc |X q.2 q.1| * (|α + γ| * Real.exp (-α * q.2))
            ≤ |X q.2 q.1| * (|α + γ| * max E_bd 0) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (abs_nonneg _)) (abs_nonneg _)
          _ = |α + γ| * max E_bd 0 * ‖X q.2 q.1‖ := by rw [Real.norm_eq_abs]; ring
      have h2 : Integrable (fun q : LevyOUNoiseSpace × ℝ ↦ (lam / β) * Real.exp (-α * q.2))
          (P.prod μ) := by
        refine Integrable.of_bound (by fun_prop) ((lam / β) * max E_bd 0) ?_
        filter_upwards [hae_s] with q hq
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hlam hβ.le),
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          ((hE_bd (mem_image_of_mem _ (Ioc_subset_Icc_self hq))).trans (le_max_left _ _))
          (div_nonneg hlam hβ.le)
      exact (h1.sub h2).congr (ae_of_all _ fun q ↦ by simp only [Pi.sub_apply]; ring)
    rw [integral_integral_swap hF_int, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hi_s : Integrable (X s) P := integrable_levyOUProcess_and_parts hlam hβ hs.1.le
    rw [integral_mul_const, integral_sub (hi_s.mul_const _) (integrable_const _),
      integral_mul_const, integral_const, probReal_univ, one_smul]
  rw [hswap]
  have heq_mean : ∫ ω, Real.exp (-α * t) * X t ω ∂P =
      Real.exp (-α * t) * ((1 - Real.exp (-γ * t)) * (lam / (β * γ)) + x * Real.exp (-γ * t)) := by
    rw [integral_const_mul, integral_levyOUProcess hγ hlam hβ σ x ht]
  have heq_rhs : (∫ s in (0 : ℝ)..t, ((∫ ω, X s ω ∂P) * (α + γ) - lam / β) * Real.exp (-α * s)) =
      ∫ s in (0 : ℝ)..t,
        (((1 - Real.exp (-γ * s)) * (lam / (β * γ)) + x * Real.exp (-γ * s)) * (α + γ) -
          lam / β) * Real.exp (-α * s) := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [integral_levyOUProcess hγ hlam hβ σ x hs.1.le]
  let g : ℝ → ℝ := fun s ↦
    Real.exp (-α * s) * ((1 - Real.exp (-γ * s)) * (lam / (β * γ)) + x * Real.exp (-γ * s))
  have hg_deriv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt g (-((((1 - Real.exp (-γ * s)) * (lam / (β * γ)) + x * Real.exp (-γ * s)) *
        (α + γ) - lam / β) * Real.exp (-α * s))) s := by
    intro s _
    have ha : HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u)) (-α * Real.exp (-α * s)) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -α * u) (-α) s := by
        simpa using (hasDerivAt_id s).const_mul (-α)
      exact hlin.exp.congr_deriv (by ring)
    have hg1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-γ * u)) (-γ * Real.exp (-γ * s)) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -γ * u) (-γ) s := by
        simpa using (hasDerivAt_id s).const_mul (-γ)
      exact hlin.exp.congr_deriv (by ring)
    have hm : HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (-γ * u)) * (lam / (β * γ)) +
        x * Real.exp (-γ * u))
        ((0 - (-γ * Real.exp (-γ * s))) * (lam / (β * γ)) + x * (-γ * Real.exp (-γ * s))) s :=
      (((hasDerivAt_const s (1 : ℝ)).sub hg1).mul_const _).add (hg1.const_mul x)
    refine (ha.mul hm).congr_deriv ?_
    field_simp [hγ.ne', hβ.ne']; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  have hg0 : g 0 = x := by simp [g]
  rw [heq_mean, heq_rhs]; rw [intervalIntegral.integral_neg] at hftc
  change g t - x = _; linarith [hftc, hg0]

/-- Exponential decay of the discounted expectation `e^{-α t} 𝔼_x[X_t] → 0` as `t → ∞`
for `α > 0` and `γ > 0` (`line 806`). -/
theorem tendsto_exp_neg_mul_integral_levyOUProcess {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) (σ x : ℝ) :
    Tendsto (fun t : ℝ ↦
        Real.exp (-α * t) * ∫ ω, levyOUProcess γ σ lam β x t ω ∂(levyOUNoiseMeasure lam β))
      atTop (𝓝 0) := by
  have heq : (fun t : ℝ ↦
      Real.exp (-α * t) * ∫ ω, levyOUProcess γ σ lam β x t ω ∂(levyOUNoiseMeasure lam β)) =ᶠ[atTop]
      fun t ↦ Real.exp (-α * t) * ((1 - Real.exp (-γ * t)) * (lam / (β * γ)) +
        x * Real.exp (-γ * t)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [integral_levyOUProcess hγ hlam hβ σ x ht]
  refine Tendsto.congr' heq.symm ?_
  have h_eα : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  have h_eγ : Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))
  simpa using h_eα.mul (((tendsto_const_nhds.sub h_eγ).mul_const _).add
    (tendsto_const_nhds.mul h_eγ))

/-- **Infinite-horizon Green-operator inversion identity (`lines 808–810`)**:
for `α > 0`, `γ > 0`, `0 ≤ lam`, `0 < β`, and `σ x : ℝ`,
`x = ∫ s in Ioi 0, 𝔼_x[X_s (α + γ) - λ / β] e^{-α s} ds`. -/
theorem integral_Ioi_integral_levyOUProcess_eq {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) (σ x : ℝ) :
    x = ∫ s in Ioi (0 : ℝ),
      ((∫ ω, levyOUProcess γ σ lam β x s ω ∂(levyOUNoiseMeasure lam β)) * (α + γ) - lam / β) *
        Real.exp (-α * s) := by
  let f : ℝ → ℝ := fun s ↦
    (((1 - Real.exp (-γ * s)) * (lam / (β * γ)) + x * Real.exp (-γ * s)) * (α + γ) - lam / β) *
      Real.exp (-α * s)
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-α * s)) (Ioi (0 : ℝ)) volume :=
      exp_neg_integrableOn_Ioi 0 hα
    have h2 : IntegrableOn (fun s : ℝ ↦ Real.exp (-(α + γ) * s)) (Ioi (0 : ℝ)) volume :=
      exp_neg_integrableOn_Ioi 0 (add_pos hα hγ)
    have hsplit : f = fun s ↦ ((lam / (β * γ)) * (α + γ) - lam / β) * Real.exp (-α * s) +
        ((x - lam / (β * γ)) * (α + γ)) * Real.exp (-(α + γ) * s) := by
      ext s; dsimp [f]
      rw [show -(α + γ) * s = -γ * s + -α * s by ring, Real.exp_add]; ring
    rw [hsplit]; exact (h1.const_mul _).add (h2.const_mul _)
  have hlim_int : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, f s) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), f s)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hf_int tendsto_id
  have hlim_lhs : Tendsto (fun t : ℝ ↦ x - Real.exp (-α * t) *
      ∫ ω, levyOUProcess γ σ lam β x t ω ∂(levyOUNoiseMeasure lam β)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_exp_neg_mul_integral_levyOUProcess hα hγ hlam hβ σ x)
  have heq_t : (fun t : ℝ ↦ x - Real.exp (-α * t) *
      ∫ ω, levyOUProcess γ σ lam β x t ω ∂(levyOUNoiseMeasure lam β)) =ᶠ[atTop]
      fun t ↦ ∫ s in (0 : ℝ)..t, f s := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    let g : ℝ → ℝ := fun s ↦
      Real.exp (-α * s) * ((1 - Real.exp (-γ * s)) * (lam / (β * γ)) + x * Real.exp (-γ * s))
    have hg_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt g (-f s) s := by
      intro s _
      have ha : HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u)) (-α * Real.exp (-α * s)) s := by
        have hlin : HasDerivAt (fun u : ℝ ↦ -α * u) (-α) s := by
          simpa using (hasDerivAt_id s).const_mul (-α)
        exact hlin.exp.congr_deriv (by ring)
      have hg1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-γ * u)) (-γ * Real.exp (-γ * s)) s := by
        have hlin : HasDerivAt (fun u : ℝ ↦ -γ * u) (-γ) s := by
          simpa using (hasDerivAt_id s).const_mul (-γ)
        exact hlin.exp.congr_deriv (by ring)
      have hm : HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (-γ * u)) * (lam / (β * γ)) +
          x * Real.exp (-γ * u))
          ((0 - (-γ * Real.exp (-γ * s))) * (lam / (β * γ)) + x * (-γ * Real.exp (-γ * s))) s :=
        (((hasDerivAt_const s (1 : ℝ)).sub hg1).mul_const _).add (hg1.const_mul x)
      refine (ha.mul hm).congr_deriv ?_
      dsimp [f]; field_simp [hγ.ne', hβ.ne']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    have hg0 : g 0 = x := by simp [g]
    rw [intervalIntegral.integral_neg] at hftc
    rw [integral_levyOUProcess hγ hlam hβ σ x ht]
    change x - g t = _
    linarith [hftc, hg0]
  have hcongr_Ioi : ∫ s in Ioi (0 : ℝ), f s = ∫ s in Ioi (0 : ℝ),
      ((∫ ω, levyOUProcess γ σ lam β x s ω ∂(levyOUNoiseMeasure lam β)) * (α + γ) - lam / β) *
        Real.exp (-α * s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    dsimp [f]
    change (((1 - Real.exp (-γ * s)) * (lam / (β * γ)) + x * Real.exp (-γ * s)) * (α + γ) -
        lam / β) * Real.exp (-α * s) =
      ((∫ ω, levyOUProcess γ σ lam β x s ω ∂(levyOUNoiseMeasure lam β)) * (α + γ) - lam / β) *
        Real.exp (-α * s)
    rw [integral_levyOUProcess hγ hlam hβ σ x hs.le]
  rw [← hcongr_Ioi]
  exact tendsto_nhds_unique hlim_lhs (hlim_int.congr' heq_t.symm)

end DiscountedDynkinAndGreen

/-! ### Exact characteristic function and integral generator equation (`\eqref{eq:hxtz}`) -/

section CharacteristicFunctionAndGenerator

/-- Characteristic function `h(x, t, z) = 𝔼_x[e^{i z X_t}]` of the Lévy-driven
Ornstein–Uhlenbeck process `levyOUProcess γ σ lam β x t`. -/
noncomputable def levyOUCharFun (γ σ lam β x t z : ℝ) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * (z : ℂ) * (levyOUProcess γ σ lam β x t ω : ℂ))
    ∂(levyOUNoiseMeasure lam β)

/-- Definitional unfolding of `ProbabilityTheory.levyOUCharFun`. -/
theorem levyOUCharFun_def (γ σ lam β x t z : ℝ) :
    levyOUCharFun γ σ lam β x t z =
      ∫ ω, Complex.exp (Complex.I * (z : ℂ) * (levyOUProcess γ σ lam β x t ω : ℂ))
        ∂(levyOUNoiseMeasure lam β) := rfl

@[simp, grind =]
theorem levyOUCharFun_zero_freq (γ σ lam β x t : ℝ) :
    levyOUCharFun γ σ lam β x t 0 = 1 := by
  simp [levyOUCharFun_def]

@[simp, grind =]
theorem levyOUCharFun_zero_time (γ σ lam β x z : ℝ) :
    levyOUCharFun γ σ lam β x 0 z = Complex.exp (Complex.I * (z : ℂ) * (x : ℂ)) := by
  simp [levyOUCharFun_def]

private lemma cpow_div_eq_exp_sub_log {z₁ z₂ a : ℂ} (hz₁ : 0 < z₁.re) (hz₂ : 0 < z₂.re) :
    (z₁ / z₂) ^ a = Complex.exp (a * (Complex.log z₁ - Complex.log z₂)) := by
  have hz₁0 : z₁ ≠ 0 := fun h ↦ by simp [h] at hz₁
  have hz₂0 : z₂ ≠ 0 := fun h ↦ by simp [h] at hz₂
  have hdiv0 : z₁ / z₂ ≠ 0 := div_ne_zero hz₁0 hz₂0
  have ha1 : |z₁.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz₁)
  have ha2 : |z₂.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz₂)
  have harg_mem : z₁.arg - z₂.arg ∈ Ioc (-Real.pi) Real.pi := by
    have h1 := abs_lt.mp ha1; have h2 := abs_lt.mp ha2
    exact ⟨by linarith, by linarith⟩
  have hlog : Complex.log (z₁ / z₂) = Complex.log z₁ - Complex.log z₂ := by
    have harg_inv : z₂⁻¹.arg = -z₂.arg :=
      Complex.arg_inv z₂ |>.trans (ite_eq_right_iff.mpr fun h ↦ absurd h
        (by linarith [abs_lt.mp ha2, Real.pi_pos]))
    have hadd : z₁.arg + z₂⁻¹.arg ∈ Ioc (-Real.pi) Real.pi := by
      rw [harg_inv, ← sub_eq_add_neg]; exact harg_mem
    have hlm := (Complex.log_mul_eq_add_log_iff hz₁0 (inv_ne_zero hz₂0)).mpr hadd
    have hlinv : Complex.log z₂⁻¹ = -Complex.log z₂ :=
      Complex.log_inv z₂ (by linarith [abs_lt.mp ha2, Real.pi_pos])
    rw [div_eq_mul_inv, hlm, hlinv, sub_eq_add_neg]
  rw [Complex.cpow_def_of_ne_zero hdiv0, hlog, mul_comm]

private lemma integrableOn_exp_neg_mul_Ioi_aux {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(r * y))) (Ioi (0 : ℝ)) volume := by
  simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 hr

private lemma real_ou_laplace_exponent {γ lam β c : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hβ : 0 < β) (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ioc (0 : ℝ) t,
        ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-(c * Real.exp (-γ * (t - s)) * y)))
          ∂(expJumpLevyMeasure lam β)) =
      (lam / γ) * Real.log ((β + c) / (β + c * Real.exp (-γ * t))) := by
  have hinner (s : ℝ) :
      ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-(c * Real.exp (-γ * (t - s)) * y)))
          ∂(expJumpLevyMeasure lam β) =
        lam * (c * Real.exp (-γ * (t - s)) / (β + c * Real.exp (-γ * (t - s)))) := by
    let a : ℝ := c * Real.exp (-γ * (t - s))
    have ha : 0 ≤ a := mul_nonneg hc (Real.exp_nonneg _)
    rw [setIntegral_Ioi_expJumpLevyMeasure_eq hlam hβ (by fun_prop)]
    congr 1
    have hi1 : IntegrableOn (fun y : ℝ ↦ β * Real.exp (-(β * y))) (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_neg_mul_Ioi_aux hβ).const_mul β
    have hi2 : IntegrableOn (fun y : ℝ ↦ β * Real.exp (-((β + a) * y))) (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_neg_mul_Ioi_aux (by linarith : 0 < β + a)).const_mul β
    have heq : (fun y : ℝ ↦ (β * Real.exp (-(β * y))) * (1 - Real.exp (-(a * y)))) =
        fun y ↦ β * Real.exp (-(β * y)) - β * Real.exp (-((β + a) * y)) := by
      ext y; rw [show -((β + a) * y) = -(β * y) + -(a * y) by ring, Real.exp_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ congrFun heq y, integral_sub hi1 hi2]
    have hval1 : ∫ y in Ioi (0 : ℝ), β * Real.exp (-(β * y)) = 1 := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hβ
      simp only [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, mul_one, one_div] at h
      rw [integral_const_mul, h, Real.rpow_one, mul_inv_cancel₀ hβ.ne']
    have hval2 : ∫ y in Ioi (0 : ℝ), β * Real.exp (-((β + a) * y)) = β / (β + a) := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one (by linarith : 0 < β + a)
      simp only [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, mul_one, one_div] at h
      rw [integral_const_mul, h, Real.rpow_one, div_eq_mul_inv]
    rw [hval1, hval2]
    have hba : β + a ≠ 0 := by linarith
    calc 1 - β / (β + a) = a / (β + a) := by field_simp; ring
      _ = c * Real.exp (-γ * (t - s)) / (β + c * Real.exp (-γ * (t - s))) := rfl
  rw [setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hinner s, integral_const_mul,
    ← intervalIntegral.integral_of_le ht]
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ -((1 / γ) * Real.log (β + c * Real.exp (-γ * (t - u)))))
        (-(c * Real.exp (-γ * (t - s)) / (β + c * Real.exp (-γ * (t - s))))) s := by
    intro s _
    have hpos : 0 < β + c * Real.exp (-γ * (t - s)) := by
      linarith [mul_nonneg hc (Real.exp_nonneg (-γ * (t - s)))]
    have hlin : HasDerivAt (fun u : ℝ ↦ -γ * (t - u)) γ s := by
      simpa using (((hasDerivAt_id s).const_sub t).const_mul (-γ)).congr_deriv (by ring)
    have harg : HasDerivAt (fun u : ℝ ↦ β + c * Real.exp (-γ * (t - u)))
        (c * (γ * Real.exp (-γ * (t - s)))) s :=
      ((hasDerivAt_const s β).add ((hlin.exp).const_mul c)).congr_deriv (by ring)
    refine (((harg.log hpos.ne').const_mul (1 / γ)).neg).congr_deriv ?_
    field_simp [hγ.ne', hpos.ne']
  have hcont : ContinuousOn
      (fun s ↦ c * Real.exp (-γ * (t - s)) / (β + c * Real.exp (-γ * (t - s)))) (uIcc 0 t) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun s _ ↦ by
      linarith [mul_nonneg hc (Real.exp_nonneg (-γ * (t - s)))]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.neg.intervalIntegrable
  simp only [intervalIntegral.integral_neg, sub_self, mul_zero, Real.exp_zero, mul_one,
    sub_zero] at hftc
  have hint_val : ∫ s in (0 : ℝ)..t,
      c * Real.exp (-γ * (t - s)) / (β + c * Real.exp (-γ * (t - s))) =
      1 / γ * (Real.log (β + c) - Real.log (β + c * Real.exp (-γ * t))) := by
    linarith
  rw [hint_val,
    ← Real.log_div (by linarith) (by linarith [mul_nonneg hc (Real.exp_nonneg (-γ * t))])]
  ring

private lemma expJump_poisson_charFun {γ lam β : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hβ : 0 < β)
    {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    ∫ ν : Measure (ℝ × ℝ), Complex.exp (Complex.I * (z : ℂ) * (jumpDrivenOU γ lam β t ν : ℂ))
        ∂(((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw) =
      (((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (t : ℂ))) /
        ((β : ℂ) - Complex.I * (z : ℂ))) ^ ((lam / γ : ℝ) : ℂ) := by
  let Q := expJumpLevyMeasure lam β
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod Q
  let P := Λ.poissonLaw
  let A : Set (ℝ × ℝ) := Ioc (0 : ℝ) t ×ˢ Ioi (0 : ℝ)
  have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioi
  have hi_j := (integrable_jumpDrivenOU (γ := γ) hlam hβ ht).1
  have hj_nn : ∀ᵐ ν ∂P, 0 ≤ jumpDrivenOU γ lam β t ν := by
    filter_upwards [jumpDrivenOU_ae_eq_setIntegral γ lam β ht] with ν hν
    rw [hν]; exact setIntegral_nonneg hA fun p hp ↦ mul_nonneg (Real.exp_nonneg _) hp.2.le
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let F (w : ℂ) : ℂ := ∫ ν : Measure (ℝ × ℝ), Complex.exp (-w * (jumpDrivenOU γ lam β t ν : ℂ)) ∂P
  let G (w : ℂ) : ℂ :=
    Complex.exp (((lam / γ : ℝ) : ℂ) *
      (Complex.log ((β : ℂ) + w * Complex.exp (-(γ : ℂ) * (t : ℂ))) - Complex.log ((β : ℂ) + w)))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hre_ball {w₀ w : ℂ} (hw : w ∈ Metric.ball w₀ (w₀.re / 2)) : w₀.re / 2 ≤ w.re := by
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    linarith [(abs_lt.mp ((Complex.abs_re_le_norm (w - w₀)).trans_lt hw)).1, Complex.sub_re w w₀]
  have hd_exp (c w : ℂ) : HasDerivAt (fun u ↦ Complex.exp (-u * c))
      (-c * Complex.exp (-w * c)) w := by
    simpa [mul_comm] using (show HasDerivAt (fun u : ℂ ↦ -u * c) (-c) w by
      simpa using (hasDerivAt_id w).neg.mul_const c).cexp
  have haes_exp (w : ℂ) :
      AEStronglyMeasurable (fun ν ↦ Complex.exp (-w * (jumpDrivenOU γ lam β t ν : ℂ))) P :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.comp_aemeasurable
      hi_j.aemeasurable
  have hF_diff : DifferentiableOn ℂ F U := fun w₀ (hw₀ : 0 < w₀.re) ↦ by
    have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
      (F := fun w ν ↦ Complex.exp (-w * (jumpDrivenOU γ lam β t ν : ℂ)))
      (F' := fun w ν ↦ -(jumpDrivenOU γ lam β t ν : ℂ) *
        Complex.exp (-w * (jumpDrivenOU γ lam β t ν : ℂ)))
      (x₀ := w₀) (bound := fun ν ↦ |jumpDrivenOU γ lam β t ν|)
      (Metric.ball_mem_nhds w₀ (half_pos hw₀))
      (.of_forall haes_exp)
      (Integrable.of_bound (haes_exp w₀) 1 (by
        filter_upwards [hj_nn] with ν hν
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
          Complex.ofReal_im, mul_zero, sub_zero]
        nlinarith [hw₀.le]))
      ((Complex.continuous_ofReal.neg.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable.comp_aemeasurable
        hi_j.aemeasurable)
      (by filter_upwards [hj_nn] with ν hν w hw
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have hexp1 : Real.exp (-w.re * jumpDrivenOU γ lam β t ν) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hre_ball hw])
          simpa using mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _))
      hi_j.abs
      (ae_of_all _ fun ν w _ ↦ hd_exp (jumpDrivenOU γ lam β t ν : ℂ) w)
    exact hder.2.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U := fun w (hw : 0 < w.re) ↦ by
    have hz1 : ((β : ℂ) + w * Complex.exp (-(γ : ℂ) * (t : ℂ))) ∈ Complex.slitPlane := by
      left
      have he : Complex.exp (-(γ : ℂ) * (t : ℂ)) = (Real.exp (-γ * t) : ℂ) := by
        rw [show -(γ : ℂ) * (t : ℂ) = ((-γ * t : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
      rw [he, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      linarith [mul_pos hw (Real.exp_pos (-γ * t))]
    have hz2 : ((β : ℂ) + w) ∈ Complex.slitPlane :=
      Or.inl (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)
    have hd1 : HasDerivAt
        (fun u ↦ Complex.log ((β : ℂ) + u * Complex.exp (-(γ : ℂ) * (t : ℂ))))
        (Complex.exp (-(γ : ℂ) * (t : ℂ)) /
          ((β : ℂ) + w * Complex.exp (-(γ : ℂ) * (t : ℂ)))) w := by
      have harg : HasDerivAt (fun u : ℂ ↦ (β : ℂ) + u * Complex.exp (-(γ : ℂ) * (t : ℂ)))
          (Complex.exp (-(γ : ℂ) * (t : ℂ))) w := by
        have hadd := (hasDerivAt_const w (β : ℂ)).add
          ((hasDerivAt_id w).mul_const (Complex.exp (-(γ : ℂ) * (t : ℂ))))
        exact (hadd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by simp)
      exact HasDerivAt.clog harg hz1
    have hd2 : HasDerivAt (fun u ↦ Complex.log ((β : ℂ) + u)) (1 / ((β : ℂ) + w)) w := by
      have harg : HasDerivAt (fun u : ℂ ↦ (β : ℂ) + u) 1 w := by
        have hadd := (hasDerivAt_const w (β : ℂ)).add (hasDerivAt_id w)
        exact (hadd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by simp)
      exact HasDerivAt.clog harg hz2
    exact (((hd1.sub hd2).const_mul _).cexp).differentiableAt.differentiableWithinAt
  have hreal_eq (c : ℝ) (hc : 0 < c) : F (c : ℂ) = G (c : ℂ) := by
    have hreal_F : F (c : ℂ) = ((∫ ν, Real.exp (-c * jumpDrivenOU γ lam β t ν) ∂P : ℝ) : ℂ) :=
      (integral_congr_ae (ae_of_all _ fun _ ↦ by
        simp [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg])).trans
        (integral_ofReal (𝕜 := ℂ))
    have hreal_G : G (c : ℂ) =
        ((Real.exp (-(lam / γ * Real.log ((β + c) / (β + c * Real.exp (-γ * t))))) : ℝ) : ℂ) := by
      dsimp [G]
      have hpos1 : 0 < β + c * Real.exp (-γ * t) := by positivity
      have hpos2 : 0 < β + c := by positivity
      have hlog1 : Complex.log ((β : ℂ) + (c : ℂ) * Complex.exp (-(γ : ℂ) * (t : ℂ))) =
          (Real.log (β + c * Real.exp (-γ * t)) : ℂ) := by
        have he : Complex.exp (-(γ : ℂ) * (t : ℂ)) = (Real.exp (-γ * t) : ℂ) := by
          rw [show -(γ : ℂ) * (t : ℂ) = ((-γ * t : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
        rw [he, ← Complex.ofReal_mul, ← Complex.ofReal_add]
        exact (Complex.ofReal_log hpos1.le).symm
      have hlog2 : Complex.log ((β : ℂ) + (c : ℂ)) = (Real.log (β + c) : ℂ) := by
        rw [← Complex.ofReal_add]; exact (Complex.ofReal_log hpos2.le).symm
      rw [hlog1, hlog2, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      congr 2
      rw [Real.log_div hpos2.ne' hpos1.ne']; ring
    rw [hreal_F, hreal_G]; congr 1
    let f_lp : ℝ × ℝ → ℝ≥0∞ :=
      A.indicator (fun p ↦ ENNReal.ofReal (c * Real.exp (-γ * (t - p.1)) * p.2))
    have hf_lp : Measurable f_lp :=
      (ENNReal.measurable_ofReal.comp ((measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul
          (measurable_const.sub measurable_fst)))).mul measurable_snd)).indicator hA
    have hint_exp : Integrable (fun ν ↦ Real.exp (-c * jumpDrivenOU γ lam β t ν)) P :=
      Integrable.of_bound
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).aestronglyMeasurable.comp_aemeasurable
          hi_j.aemeasurable)
        1 (by filter_upwards [hj_nn] with ν hν
              rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; nlinarith)
    have hae_int_A : ∀ᵐ ν ∂P,
        IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-γ * (t - p.1)) * p.2) A ν := by
      let g_A : ℝ × ℝ → ℝ := A.indicator (fun p ↦ Real.exp (-γ * (t - p.1)) * p.2)
      have hg_m : Measurable g_A :=
        ((Real.continuous_exp.measurable.comp (measurable_const.mul
          (measurable_const.sub measurable_fst))).mul measurable_snd).indicator hA
      have hg_nn : ∀ p, 0 ≤ g_A p := fun p ↦ by
        by_cases hp : p ∈ A
        · simp [g_A, hp, mul_nonneg (Real.exp_nonneg _) hp.2.le]
        · simp [g_A, hp]
      have hint_g : Integrable g_A Λ := by
        rw [integrable_indicator_iff hA, IntegrableOn, ← Measure.prod_restrict,
          Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
        have hs : Integrable (fun s : ℝ ↦ Real.exp (-γ * (t - s))) (volume.restrict (Ioc 0 t)) :=
          (Continuous.intervalIntegrable (by fun_prop) 0 t).1
        exact hs.mul_prod (integrableOn_id_expJumpLevyMeasure hβ)
      have hjoin_lt : ∫⁻ ν, ∫⁻ p, ENNReal.ofReal (g_A p) ∂ν ∂P < ∞ := by
        rw [← Measure.lintegral_join (f := fun p ↦ ENNReal.ofReal (g_A p))
            (ENNReal.measurable_ofReal.comp hg_m).aemeasurable, Measure.join_poissonLaw]
        simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hg_nn _)] using hint_g.2
      have hae_lt := ae_lt_top (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg_m))
        hjoin_lt.ne
      filter_upwards [hae_lt] with ν hν
      refine ⟨(by fun_prop : Measurable fun p : ℝ × ℝ ↦
        Real.exp (-γ * (t - p.1)) * p.2).aestronglyMeasurable, ?_⟩
      have heq_lin : ∫⁻ p in A, ‖Real.exp (-γ * (t - p.1)) * p.2‖ₑ ∂ν =
          ∫⁻ p, ENNReal.ofReal (g_A p) ∂ν := by
        rw [← lintegral_indicator hA]
        refine lintegral_congr fun p ↦ ?_
        by_cases hp : p ∈ A
        · simp only [g_A, indicator_of_mem hp]
          rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_nonneg _) hp.2.le)]
        · simp [g_A, hp]
      rwa [HasFiniteIntegral, heq_lin]
    have hlhs_ofReal : ENNReal.ofReal (∫ ν, Real.exp (-c * jumpDrivenOU γ lam β t ν) ∂P) =
        P.laplaceFunctional id f_lp := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
        Measure.laplaceFunctional_def]
      refine lintegral_congr_ae ?_
      filter_upwards [jumpDrivenOU_ae_eq_setIntegral γ lam β ht, hae_int_A] with ν hν hν_int
      rw [hν, id_eq, lintegral_indicator hA]
      have hset_int : ∫⁻ p in A, ENNReal.ofReal (c * Real.exp (-γ * (t - p.1)) * p.2) ∂ν =
          ENNReal.ofReal (c * ∫ p in A, Real.exp (-γ * (t - p.1)) * p.2 ∂ν) := by
        have hc_int : IntegrableOn (fun p : ℝ × ℝ ↦ c * (Real.exp (-γ * (t - p.1)) * p.2)) A ν :=
          hν_int.const_mul c
        have heq_int : ∫⁻ p in A, ENNReal.ofReal (c * Real.exp (-γ * (t - p.1)) * p.2) ∂ν =
            ∫⁻ p in A, ENNReal.ofReal (c * (Real.exp (-γ * (t - p.1)) * p.2)) ∂ν := by
          refine setLIntegral_congr_fun hA fun p _ ↦ by ring_nf
        rw [heq_int, ← ofReal_integral_eq_lintegral_ofReal hc_int
          (ae_restrict_of_forall_mem hA fun p hp ↦
            mul_nonneg hc.le (mul_nonneg (Real.exp_nonneg _) hp.2.le)),
          integral_const_mul]
      rw [hset_int]
      have hnn_int : 0 ≤ c * ∫ p in A, Real.exp (-γ * (t - p.1)) * p.2 ∂ν :=
        mul_nonneg hc.le (setIntegral_nonneg hA fun p hp ↦ mul_nonneg (Real.exp_nonneg _) hp.2.le)
      have hexp_eq :
          (ENNReal.expNeg (ENNReal.ofReal (c * ∫ p in A, Real.exp (-γ * (t - p.1)) * p.2 ∂ν)) :
            ℝ≥0∞) =
          ENNReal.ofReal (Real.exp (-c * ∫ p in A, Real.exp (-γ * (t - p.1)) * p.2 ∂ν)) := by
        let r : ℝ≥0 := ⟨c * ∫ p in A, Real.exp (-γ * (t - p.1)) * p.2 ∂ν, hnn_int⟩
        rw [ENNReal.ofReal_eq_coe_nnreal hnn_int]
        change (ENNReal.expNeg r : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-c * _))
        have hr_coe : (r : ℝ) = c * ∫ p in A, Real.exp (-γ * (t - p.1)) * p.2 ∂ν := rfl
        rw [ENNReal.expNeg_coe, ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ (Real.exp_pos _).le,
          hr_coe]
        congr 2; ring
      exact hexp_eq.symm
    have hlap_val : P.laplaceFunctional id f_lp =
        ENNReal.ofReal
          (Real.exp (-(lam / γ * Real.log ((β + c) / (β + c * Real.exp (-γ * t)))))) := by
      rw [Measure.laplaceFunctional_poissonLaw Λ hf_lp]
      have h1_eq : (fun p : ℝ × ℝ ↦ 1 - (ENNReal.expNeg (f_lp p) : ℝ≥0∞)) =
          A.indicator
            (fun p ↦ ENNReal.ofReal (1 - Real.exp (-(c * Real.exp (-γ * (t - p.1)) * p.2)))) := by
        ext p
        by_cases hp : p ∈ A
        · have hnn : 0 ≤ c * Real.exp (-γ * (t - p.1)) * p.2 :=
            mul_nonneg (mul_nonneg hc.le (Real.exp_nonneg _)) hp.2.le
          let r : ℝ≥0 := ⟨c * Real.exp (-γ * (t - p.1)) * p.2, hnn⟩
          have hcoe : (ENNReal.expNeg (f_lp p) : ℝ≥0∞) =
              ENNReal.ofReal (Real.exp (-(c * Real.exp (-γ * (t - p.1)) * p.2))) := by
            simp only [f_lp, indicator_of_mem hp]
            rw [ENNReal.ofReal_eq_coe_nnreal hnn]
            change (ENNReal.expNeg r : ℝ≥0∞) = _
            rw [ENNReal.expNeg_coe, ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ (Real.exp_pos _).le]
            rfl
          rw [hcoe, indicator_of_mem hp, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
        · simp [f_lp, hp]
      have hQ_eq : Q.restrict (Ioi (0 : ℝ)) = Q := by
        refine Measure.restrict_eq_self_of_ae_mem ?_
        rw [ae_iff, show {a : ℝ | a ∉ Ioi (0 : ℝ)} = Iic 0 by ext; simp]
        exact (isSubordinatorLevyMeasure_expJumpLevyMeasure lam β).1.2
      rw [h1_eq, lintegral_indicator hA, ← Measure.prod_restrict,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left Ioc_subset_Ioi_self, hQ_eq]
      let h_int : ℝ × ℝ → ℝ := fun p ↦ 1 - Real.exp (-(c * Real.exp (-γ * (t - p.1)) * p.2))
      have hint_h : Integrable h_int ((volume.restrict (Ioc (0 : ℝ) t)).prod Q) := by
        have hdom : Integrable (fun p : ℝ × ℝ ↦ c * p.2)
            ((volume.restrict (Ioc (0 : ℝ) t)).prod Q) := by
          have hQ_int : Integrable (fun y : ℝ ↦ c * y) Q := by
            have h1 : Integrable (fun y : ℝ ↦ c * y) (Q.restrict (Ioi (0 : ℝ))) :=
              (integrableOn_id_expJumpLevyMeasure (lam := lam) hβ).const_mul c
            rwa [hQ_eq] at h1
          have hvol_1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) t)) :=
            integrableOn_const (hs := measure_Ioc_lt_top.ne) (eNorm_ne_top)
          simpa using hvol_1.mul_prod hQ_int
        refine hdom.mono' (by fun_prop) ?_
        have h1 : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) t)).prod Q), q.1 ∈ Ioc 0 t :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
        have h2 : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) t)).prod Q), q.2 ∈ Ioi 0 :=
          Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr (by
            rw [show {a : ℝ | ¬a ∈ Ioi (0 : ℝ)} = Iic 0 by ext; simp]
            exact (isSubordinatorLevyMeasure_expJumpLevyMeasure lam β).1.2))
        filter_upwards [h1, h2] with p hp1 hp2
        have harg_nn : 0 ≤ c * Real.exp (-γ * (t - p.1)) * p.2 :=
          mul_nonneg (mul_nonneg hc.le (Real.exp_nonneg _)) hp2.le
        have harg_le : c * Real.exp (-γ * (t - p.1)) * p.2 ≤ c * p.2 := by
          have hexp1 : Real.exp (-γ * (t - p.1)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
              (sub_nonneg.mpr hp1.2))
          calc c * Real.exp (-γ * (t - p.1)) * p.2
              ≤ c * 1 * p.2 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp1 hc.le) hp2.le
            _ = c * p.2 := by ring
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
        linarith [Real.add_one_le_exp (-(c * Real.exp (-γ * (t - p.1)) * p.2))]
      have hae_nn : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) t)).prod Q), 0 ≤ h_int p := by
        have h2 : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) t)).prod Q), q.2 ∈ Ioi 0 :=
          Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr (by
            rw [show {a : ℝ | ¬a ∈ Ioi (0 : ℝ)} = Iic 0 by ext; simp]
            exact (isSubordinatorLevyMeasure_expJumpLevyMeasure lam β).1.2))
        filter_upwards [h2] with p hp2
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg (mul_nonneg hc.le (Real.exp_nonneg _)) hp2.le)))
      have hof_prod : ∫⁻ p, ENNReal.ofReal (h_int p)
          ∂((volume.restrict (Ioc (0 : ℝ) t)).prod Q) =
          ENNReal.ofReal (∫ p, h_int p ∂((volume.restrict (Ioc (0 : ℝ) t)).prod Q)) :=
        (ofReal_integral_eq_lintegral_ofReal hint_h hae_nn).symm
      change (ENNReal.expNeg (∫⁻ p, ENNReal.ofReal (h_int p)
        ∂((volume.restrict (Ioc (0 : ℝ) t)).prod Q)) : ℝ≥0∞) = _
      rw [hof_prod]
      have hint_eq : ∫ p, h_int p ∂((volume.restrict (Ioc (0 : ℝ) t)).prod Q) =
          (lam / γ) * Real.log ((β + c) / (β + c * Real.exp (-γ * t))) := by
        rw [integral_prod h_int hint_h]
        have hinner_eq : ∀ s : ℝ,
            ∫ y, h_int (s, y) ∂Q = ∫ y in Ioi (0 : ℝ), h_int (s, y) ∂Q := fun s ↦ by
          conv_lhs => rw [← hQ_eq]
        simp_rw [hinner_eq]
        exact real_ou_laplace_exponent hγ hlam hβ hc.le ht
      rw [hint_eq]
      have hexp_nn : 0 ≤ (lam / γ) * Real.log ((β + c) / (β + c * Real.exp (-γ * t))) := by
        have h1 : 1 ≤ (β + c) / (β + c * Real.exp (-γ * t)) :=
          (one_le_div (by positivity)).mpr <| by
            have hexp1 : Real.exp (-γ * t) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) ht)
            nlinarith
        exact mul_nonneg (div_nonneg hlam hγ.le) (Real.log_nonneg h1)
      let r : ℝ≥0 := ⟨(lam / γ) * Real.log ((β + c) / (β + c * Real.exp (-γ * t))), hexp_nn⟩
      rw [ENNReal.ofReal_eq_coe_nnreal hexp_nn]
      change (ENNReal.expNeg r : ℝ≥0∞) = _
      rw [ENNReal.expNeg_coe, ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ (Real.exp_pos _).le]
      rfl
    have heq_ofReal : ENNReal.ofReal (∫ ν, Real.exp (-c * jumpDrivenOU γ lam β t ν) ∂P) =
        ENNReal.ofReal
          (Real.exp (-(lam / γ * Real.log ((β + c) / (β + c * Real.exp (-γ * t)))))) :=
      hlhs_ofReal.trans hlap_val
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
      (Real.exp_nonneg _)).mp heq_ofReal
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have ha_pos (n : ℕ) : 0 < a n := by positivity
  have ha_zero : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have heqU : EqOn F G U := (hF_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hG_diff.analyticOnNhd hU_open) (convex_halfSpace_re_gt 0).isPreconnected (by simp [U])
    ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto (1 : ℝ)).comp
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ha_zero))
      (.of_forall fun n h1 ↦ by linarith [Complex.ofReal_eq_one.mp h1, ha_pos n])).frequently
      (Eventually.of_forall fun n ↦ hreal_eq (1 + a n) (by linarith [ha_pos n])).frequently)
  let wseq (n : ℕ) : ℂ := (a n : ℂ) - Complex.I * (z : ℂ)
  have hwseq_mem (n : ℕ) : wseq n ∈ U := by simpa [U, wseq] using ha_pos n
  have hwseq_tendsto : Tendsto wseq atTop (𝓝 (-(Complex.I * (z : ℂ)))) := by
    simpa [wseq, zero_sub] using ((Complex.continuous_ofReal.tendsto 0).comp ha_zero).sub
      tendsto_const_nhds
  have hlim_F : Tendsto (fun n : ℕ ↦ F (wseq n)) atTop
      (𝓝 (∫ ν, Complex.exp (Complex.I * (z : ℂ) * (jumpDrivenOU γ lam β t ν : ℂ)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ haes_exp (wseq n)) (integrable_const 1) (fun n ↦ by
        filter_upwards [hj_nn] with ν hν
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hre : 0 ≤ (wseq n).re := (hwseq_mem n).le
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
          Complex.ofReal_im, mul_zero, sub_zero]
        nlinarith)
      (ae_of_all _ fun ν ↦ by
        have hlim := ((by fun_prop : Continuous fun w : ℂ ↦
          Complex.exp (-w * (jumpDrivenOU γ lam β t ν : ℂ))).tendsto _).comp hwseq_tendsto
        simpa [Function.comp_def, neg_neg] using hlim)
  have hz1_re : 0 < ((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (t : ℂ))).re := by
    have he : Complex.exp (-(γ : ℂ) * (t : ℂ)) = (Real.exp (-γ * t) : ℂ) := by
      rw [show -(γ : ℂ) * (t : ℂ) = ((-γ * t : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
    rw [he, Complex.sub_re, Complex.ofReal_re, mul_assoc, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, ← Complex.ofReal_mul, Complex.ofReal_im, mul_zero, sub_zero, sub_zero]
    exact hβ
  have hz2_re : 0 < ((β : ℂ) - Complex.I * (z : ℂ)).re := by simpa using hβ
  have hz1_sp : ((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (t : ℂ))) ∈
      Complex.slitPlane := Or.inl hz1_re
  have hz2_sp : ((β : ℂ) - Complex.I * (z : ℂ)) ∈ Complex.slitPlane := Or.inl hz2_re
  have hlim_G : Tendsto (fun n : ℕ ↦ G (wseq n)) atTop
      (𝓝 (G (-(Complex.I * (z : ℂ))))) := by
    have hcont : ContinuousAt G (-(Complex.I * (z : ℂ))) := by
      dsimp [G]
      refine Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul ?_)
      refine ContinuousAt.sub ?_ ?_
      · exact (continuousAt_clog (by simpa [sub_eq_add_neg, neg_mul] using hz1_sp)).comp
          (by fun_prop)
      · exact (continuousAt_clog (by simpa [sub_eq_add_neg] using hz2_sp)).comp
          (by fun_prop)
    exact hcont.tendsto.comp hwseq_tendsto
  have heq_seq : (fun n : ℕ ↦ F (wseq n)) = fun n ↦ G (wseq n) := funext fun n ↦ heqU (hwseq_mem n)
  rw [heq_seq] at hlim_F
  have hG_lim_eq := tendsto_nhds_unique hlim_F hlim_G
  rw [hG_lim_eq]; dsimp [G]
  rw [cpow_div_eq_exp_sub_log hz1_re hz2_re]
  simp [sub_eq_add_neg, neg_mul]

/-- **Exact closed-form characteristic function of the Lévy-driven Ornstein–Uhlenbeck process**:
for `0 < γ`, `0 ≤ lam`, `0 < β`, `0 ≤ t`, and `σ x z : ℝ`,
`𝔼_x[e^{i z X_t}] =`
`exp(i z x e^{-γ t} - σ^2 z^2 / (4 γ) (1 - e^{-2 γ t})) * ((β - i z e^{-γ t}) / (β - i z))^{λ / γ}`.
-/
theorem levyOUCharFun_eq {γ : ℝ} (hγ : 0 < γ) {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β)
    (σ x : ℝ) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    levyOUCharFun γ σ lam β x t z =
      Complex.exp (Complex.I * (z : ℂ) * (x : ℂ) * Complex.exp (-(γ : ℂ) * (t : ℂ)) -
        ((σ ^ 2 * z ^ 2 / (4 * γ) * (1 - Real.exp (-2 * γ * t)) : ℝ) : ℂ)) *
      (((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (t : ℂ))) /
        ((β : ℂ) - Complex.I * (z : ℂ))) ^ ((lam / γ : ℝ) : ℂ) := by
  have hB : IsBrownianReal (fun r (w : C(ℝ≥0, ℝ)) ↦ w r) canonicalWienerMeasure :=
    isBrownianReal_eval_canonicalWienerMeasure
  let W_OU : C(ℝ≥0, ℝ) → ℝ := fun w ↦
    ornsteinUhlenbeckPathwise γ 0 σ x (fun r w' ↦ w' r) t.toNNReal w
  have hlaw_w : HasLaw W_OU
      (gaussianReal (ornsteinUhlenbeckMean γ 0 t.toNNReal x) (ornsteinUhlenbeckVar γ σ t.toNNReal))
      canonicalWienerMeasure := hB.hasLaw_ornsteinUhlenbeckPathwise hγ 0 σ x t.toNNReal
  rw [levyOUCharFun_def]
  have hcongr : (fun ω : LevyOUNoiseSpace ↦
      Complex.exp (Complex.I * (z : ℂ) * (levyOUProcess γ σ lam β x t ω : ℂ))) =
      fun ω ↦ Complex.exp (Complex.I * (z : ℂ) * (W_OU ω.1 : ℂ)) *
        Complex.exp (Complex.I * (z : ℂ) * (jumpDrivenOU γ lam β t ω.2 : ℂ)) := by
    ext ω
    rw [levyOUProcess_eq_wiener_add_jump γ σ lam β x ht ω, Complex.ofReal_add, mul_add,
      Complex.exp_add]
  rw [hcongr, levyOUNoiseMeasure_def, integral_prod_mul
    (f := fun w : C(ℝ≥0, ℝ) ↦ Complex.exp (Complex.I * (z : ℂ) * (W_OU w : ℂ)))
    (g := fun ν : Measure (ℝ × ℝ) ↦
      Complex.exp (Complex.I * (z : ℂ) * (jumpDrivenOU γ lam β t ν : ℂ)))]
  have hw_char : ∫ w : C(ℝ≥0, ℝ), Complex.exp (Complex.I * (z : ℂ) * (W_OU w : ℂ))
      ∂canonicalWienerMeasure =
      Complex.exp (Complex.I * (z : ℂ) * (x : ℂ) * Complex.exp (-(γ : ℂ) * (t : ℂ)) -
        ((σ ^ 2 * z ^ 2 / (4 * γ) * (1 - Real.exp (-2 * γ * t)) : ℝ) : ℂ)) := by
    have hcf := charFun_gaussianReal (μ := ornsteinUhlenbeckMean γ 0 t.toNNReal x)
      (v := ornsteinUhlenbeckVar γ σ t.toNNReal) z
    rw [charFun_apply_real, ← hlaw_w.map_eq,
      integral_map hlaw_w.aemeasurable (by fun_prop)] at hcf
    have hcf' : ∫ w, Complex.exp (Complex.I * (z : ℂ) * (W_OU w : ℂ)) ∂canonicalWienerMeasure =
        Complex.exp ((z : ℂ) * (ornsteinUhlenbeckMean γ 0 t.toNNReal x : ℂ) * Complex.I -
          ((ornsteinUhlenbeckVar γ σ t.toNNReal : ℝ) : ℂ) * (z : ℂ) ^ 2 / 2) := by
      refine (integral_congr_ae (ae_of_all _ fun w ↦ ?_)).trans hcf
      congr 1; ring
    rw [hcf']; congr 1
    rw [ornsteinUhlenbeckMean_apply, Real.coe_toNNReal t ht, coe_ornsteinUhlenbeckVar hγ ht σ]
    push_cast; ring
  rw [hw_char, expJump_poisson_charFun hγ hlam hβ ht z]

/-- **Frequency derivative of the characteristic function (`line 840`)**:
for `0 < γ`, `0 ≤ lam`, `0 < β`, `0 ≤ t`, and `σ x z : ℝ`,
`∂/∂z h(x, t, z) = 𝔼_x[i X_t e^{i z X_t}]`. -/
theorem deriv_levyOUCharFun {γ : ℝ} (_hγ : 0 < γ) {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β)
    (σ x : ℝ) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    deriv (levyOUCharFun γ σ lam β x t) z =
      ∫ ω, Complex.I * (levyOUProcess γ σ lam β x t ω : ℂ) *
        Complex.exp (Complex.I * (z : ℂ) * (levyOUProcess γ σ lam β x t ω : ℂ))
        ∂(levyOUNoiseMeasure lam β) := by
  let P := levyOUNoiseMeasure lam β
  let X : LevyOUNoiseSpace → ℝ := fun ω ↦ levyOUProcess γ σ lam β x t ω
  have hX_int : Integrable X P := integrable_levyOUProcess_and_parts hlam hβ ht
  have haes_exp (u : ℝ) :
      AEStronglyMeasurable (fun ω ↦ Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ))) P :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.comp_aemeasurable
      hX_int.aemeasurable
  have haes_deriv :
      AEStronglyMeasurable
        (fun ω ↦ Complex.I * (X ω : ℂ) * Complex.exp (Complex.I * (z : ℂ) * (X ω : ℂ))) P :=
    ((continuous_const.mul Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable.comp_aemeasurable
      hX_int.aemeasurable
  have hhasDeriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := fun (u : ℝ) ω ↦ Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)))
    (F' := fun (u : ℝ) ω ↦ Complex.I * (X ω : ℂ) *
      Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)))
    (x₀ := z) (bound := fun ω ↦ |X ω|) (s := univ) univ_mem
    (.of_forall haes_exp)
    (Integrable.of_bound (haes_exp z) 1 (ae_of_all _ fun ω ↦ by
      rw [Complex.norm_exp]; simp [Complex.mul_re]))
    haes_deriv
    (ae_of_all _ fun ω (u : ℝ) _ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp]
      simp [Complex.mul_re])
    hX_int.abs
    (ae_of_all _ fun ω (u : ℝ) _ ↦ by
      have hid : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have hlin : HasDerivAt (fun v : ℝ ↦ Complex.I * (v : ℂ) * (X ω : ℂ))
          (Complex.I * (X ω : ℂ)) u := by
        simpa using ((hid.const_mul Complex.I).mul_const (X ω : ℂ))
      exact hlin.cexp.congr_deriv (by ring))).2
  exact hhasDeriv.deriv

/-- **Integral generator equation (`\eqref{eq:hxtz}`, lines 836–844)** for general volatility `σ`:
for `0 < γ`, `0 ≤ lam`, `0 < β`, `0 ≤ t`, and `σ x z : ℝ`,
`h(x, t, z) - e^{i z x} =`
`∫_0^t (-γ z ∂_z h(x, s, z) + (-σ^2 z^2 / 2 + λ i z / (β - i z)) h(x, s, z)) ds`. -/
theorem levyOUCharFun_sub_exp_eq_integral {γ : ℝ} (hγ : 0 < γ) {lam β : ℝ} (hlam : 0 ≤ lam)
    (hβ : 0 < β) (σ x : ℝ) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    levyOUCharFun γ σ lam β x t z - Complex.exp (Complex.I * (z : ℂ) * (x : ℂ)) =
      ∫ s in (0 : ℝ)..t,
        (-(γ : ℂ) * (z : ℂ) * deriv (levyOUCharFun γ σ lam β x s) z +
          (-((σ : ℂ) ^ 2) * (z : ℂ) ^ 2 / 2 +
            (lam : ℂ) * Complex.I * (z : ℂ) / ((β : ℂ) - Complex.I * (z : ℂ))) *
            levyOUCharFun γ σ lam β x s z) := by
  let H : ℝ → ℝ → ℂ := fun s u ↦
    Complex.exp (Complex.I * (u : ℂ) * (x : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ)) -
        ((σ ^ 2 * u ^ 2 / (4 * γ) * (1 - Real.exp (-2 * γ * s)) : ℝ) : ℂ) +
      ((lam / γ : ℝ) : ℂ) *
        (Complex.log ((β : ℂ) - Complex.I * (u : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ))) -
          Complex.log ((β : ℂ) - Complex.I * (u : ℂ))))
  have hre1 (s u : ℝ) :
      0 < ((β : ℂ) - Complex.I * (u : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ))).re := by
    have he : Complex.exp (-(γ : ℂ) * (s : ℂ)) = (Real.exp (-γ * s) : ℂ) := by
      rw [show -(γ : ℂ) * (s : ℂ) = ((-γ * s : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
    rw [he, Complex.sub_re, Complex.ofReal_re, mul_assoc, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, ← Complex.ofReal_mul, Complex.ofReal_im, mul_zero, sub_zero, sub_zero]
    exact hβ
  have hH_eq : ∀ {s : ℝ}, 0 ≤ s → ∀ u : ℝ, levyOUCharFun γ σ lam β x s u = H s u := by
    intro s hs u
    rw [levyOUCharFun_eq hγ hlam hβ σ x hs u]
    dsimp [H]
    rw [cpow_div_eq_exp_sub_log (hre1 s u) (by simpa using hβ), ← Complex.exp_add]
  have hderiv_u : ∀ {s : ℝ}, 0 ≤ s →
      deriv (levyOUCharFun γ σ lam β x s) z =
        H s z * (Complex.I * (x : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ)) -
          (σ : ℂ) ^ 2 * (z : ℂ) / (2 * (γ : ℂ)) * (1 - Real.exp (-2 * γ * s)) +
          ((lam / γ : ℝ) : ℂ) *
            ((-Complex.I * Complex.exp (-(γ : ℂ) * (s : ℂ))) /
              ((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ))) -
              (-Complex.I) / ((β : ℂ) - Complex.I * (z : ℂ)))) := by
    intro s hs
    have hfun : levyOUCharFun γ σ lam β x s = H s := funext (hH_eq hs)
    rw [hfun]
    have hz1 : ((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ))) ∈
        Complex.slitPlane := Or.inl (hre1 s z)
    have hz2 : ((β : ℂ) - Complex.I * (z : ℂ)) ∈ Complex.slitPlane :=
      Or.inl (by simpa using hβ)
    have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun u : ℝ ↦
        Complex.I * (u : ℂ) * (x : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ)))
        (Complex.I * (x : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ))) z := by
      simpa using (((hid.const_mul Complex.I).mul_const (x : ℂ)).mul_const
        (Complex.exp (-(γ : ℂ) * (s : ℂ))))
    have h2 : HasDerivAt (fun u : ℝ ↦
        ((σ ^ 2 * u ^ 2 / (4 * γ) * (1 - Real.exp (-2 * γ * s)) : ℝ) : ℂ))
        ((σ : ℂ) ^ 2 * (z : ℂ) / (2 * (γ : ℂ)) * (1 - Real.exp (-2 * γ * s))) z := by
      have hsq : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2) (2 * (z : ℂ)) z := by
        simpa [pow_two] using ((hid.mul hid).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
          change ((u : ℂ) * (u : ℂ)) = (u : ℂ) * (u : ℂ); rfl)).congr_deriv (by ring)
      have hscaled := ((hsq.const_mul ((σ : ℂ) ^ 2)).div_const (4 * (γ : ℂ))).mul_const
        ((1 - Real.exp (-2 * γ * s) : ℝ) : ℂ)
      refine hscaled.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
      · push_cast; ring
      · push_cast; field_simp [hγ.ne']; ring
    have h3a : HasDerivAt (fun u : ℝ ↦
        Complex.log ((β : ℂ) - Complex.I * (u : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ))))
        ((-Complex.I * Complex.exp (-(γ : ℂ) * (s : ℂ))) /
          ((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ)))) z := by
      have hd_arg : HasDerivAt (fun u : ℝ ↦
          (β : ℂ) - Complex.I * (u : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ)))
          (-Complex.I * Complex.exp (-(γ : ℂ) * (s : ℂ))) z := by
        have hm := (hid.const_mul Complex.I).mul_const (Complex.exp (-(γ : ℂ) * (s : ℂ)))
        have hsub := (hasDerivAt_const z (β : ℂ)).sub hm
        exact (hsub.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
          change (β : ℂ) - Complex.I * (u : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ)) =
            (β : ℂ) - (Complex.I * (u : ℂ)) * Complex.exp (-(γ : ℂ) * (s : ℂ)); ring)).congr_deriv
          (by ring)
      exact HasDerivAt.clog_real hd_arg hz1
    have h3b : HasDerivAt (fun u : ℝ ↦ Complex.log ((β : ℂ) - Complex.I * (u : ℂ)))
        ((-Complex.I) / ((β : ℂ) - Complex.I * (z : ℂ))) z := by
      have hd_arg : HasDerivAt (fun u : ℝ ↦ (β : ℂ) - Complex.I * (u : ℂ)) (-Complex.I) z := by
        have hsub := (hasDerivAt_const z (β : ℂ)).sub (hid.const_mul Complex.I)
        exact (hsub.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ rfl)).congr_deriv (by ring)
      exact HasDerivAt.clog_real hd_arg hz2
    have htot := (((h1.sub h2).add ((h3a.sub h3b).const_mul ((lam / γ : ℝ) : ℂ))).cexp)
    exact htot.deriv
  have hderiv_s : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ H r z)
        (-(γ : ℂ) * (z : ℂ) * (H s z * (Complex.I * (x : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ)) -
            (σ : ℂ) ^ 2 * (z : ℂ) / (2 * (γ : ℂ)) * (1 - Real.exp (-2 * γ * s)) +
            ((lam / γ : ℝ) : ℂ) *
              ((-Complex.I * Complex.exp (-(γ : ℂ) * (s : ℂ))) /
                ((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ))) -
                (-Complex.I) / ((β : ℂ) - Complex.I * (z : ℂ))))) +
          (-((σ : ℂ) ^ 2) * (z : ℂ) ^ 2 / 2 +
            (lam : ℂ) * Complex.I * (z : ℂ) / ((β : ℂ) - Complex.I * (z : ℂ))) * H s z) s := by
    intro s _
    have hz1 : ((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ))) ∈
        Complex.slitPlane := Or.inl (hre1 s z)
    have hne1 : ((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ))) ≠ 0 :=
      Complex.slitPlane_ne_zero hz1
    have hne2 : ((β : ℂ) - Complex.I * (z : ℂ)) ≠ 0 :=
      Complex.slitPlane_ne_zero (Or.inl (by simpa using hβ))
    have hid : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have hexp1 : HasDerivAt (fun r : ℝ ↦ Complex.exp (-(γ : ℂ) * (r : ℂ)))
        (-(γ : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ))) s :=
      (hid.const_mul (-(γ : ℂ))).cexp.congr_deriv (by ring)
    have h1 : HasDerivAt (fun r : ℝ ↦
        Complex.I * (z : ℂ) * (x : ℂ) * Complex.exp (-(γ : ℂ) * (r : ℂ)))
        (Complex.I * (z : ℂ) * (x : ℂ) * (-(γ : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ)))) s :=
      hexp1.const_mul _
    have h2 : HasDerivAt (fun r : ℝ ↦
        ((σ ^ 2 * z ^ 2 / (4 * γ) * (1 - Real.exp (-2 * γ * r)) : ℝ) : ℂ))
        ((σ : ℂ) ^ 2 * (z : ℂ) ^ 2 / 2 * (Real.exp (-2 * γ * s))) s := by
      have hexp2 : HasDerivAt (fun r : ℝ ↦ Complex.exp (-2 * (γ : ℂ) * (r : ℂ)))
          ((-2 * (γ : ℂ)) * Complex.exp (-2 * (γ : ℂ) * (s : ℂ))) s :=
        (hid.const_mul (-2 * (γ : ℂ))).cexp.congr_deriv (by ring)
      have hsc := ((hasDerivAt_const s (1 : ℂ)).sub hexp2).const_mul
        ((σ ^ 2 * z ^ 2 / (4 * γ) : ℝ) : ℂ)
      refine hsc.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_) |>.congr_deriv ?_
      · change ((σ ^ 2 * z ^ 2 / (4 * γ) * (1 - Real.exp (-2 * γ * r)) : ℝ) : ℂ) =
          ((σ ^ 2 * z ^ 2 / (4 * γ) : ℝ) : ℂ) * (1 - Complex.exp (-2 * (γ : ℂ) * (r : ℂ)))
        push_cast; ring
      · push_cast; field_simp [hγ.ne']; ring
    have h3 : HasDerivAt (fun r : ℝ ↦
        Complex.log ((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (r : ℂ))))
        ((-(Complex.I * (z : ℂ)) * (-(γ : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ)))) /
          ((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ)))) s := by
      have hd_arg : HasDerivAt (fun r : ℝ ↦
          (β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (r : ℂ)))
          (-(Complex.I * (z : ℂ)) * (-(γ : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ)))) s := by
        have hsub := (hasDerivAt_const s (β : ℂ)).sub (hexp1.const_mul (Complex.I * (z : ℂ)))
        refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_) |>.congr_deriv ?_
        · change (β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (r : ℂ)) =
            (β : ℂ) - (Complex.I * (z : ℂ)) * Complex.exp (-(γ : ℂ) * (r : ℂ)); ring
        · ring
      exact HasDerivAt.clog_real hd_arg hz1
    have htot := ((h1.sub h2).add (((h3.sub
      (hasDerivAt_const s (Complex.log ((β : ℂ) - Complex.I * (z : ℂ))))).const_mul
      ((lam / γ : ℝ) : ℂ)))).cexp
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ rfl)).congr_deriv ?_
    dsimp [H]; push_cast; field_simp [hγ.ne', hne1, hne2]; ring
  have hcont_rhs : ContinuousOn (fun s ↦
      -(γ : ℂ) * (z : ℂ) * (H s z * (Complex.I * (x : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ)) -
          (σ : ℂ) ^ 2 * (z : ℂ) / (2 * (γ : ℂ)) * (1 - Real.exp (-2 * γ * s)) +
          ((lam / γ : ℝ) : ℂ) *
            ((-Complex.I * Complex.exp (-(γ : ℂ) * (s : ℂ))) /
              ((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ))) -
              (-Complex.I) / ((β : ℂ) - Complex.I * (z : ℂ))))) +
        (-((σ : ℂ) ^ 2) * (z : ℂ) ^ 2 / 2 +
          (lam : ℂ) * Complex.I * (z : ℂ) /
            ((β : ℂ) - Complex.I * (z : ℂ))) * H s z) (Icc 0 t) := by
    have hH_cont : ContinuousOn (fun s : ℝ ↦ H s z) (Icc 0 t) := by
      dsimp [H]
      refine ContinuousOn.cexp ((ContinuousOn.sub (by fun_prop) (by fun_prop)).add
        (continuousOn_const.mul (ContinuousOn.sub ?_ continuousOn_const)))
      exact (Continuous.continuousOn (by fun_prop)).clog fun s _ ↦ Or.inl (hre1 s z)
    have hdiv_cont : ContinuousOn (fun s : ℝ ↦
        (-Complex.I * Complex.exp (-(γ : ℂ) * (s : ℂ))) /
          ((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ)))) (Icc 0 t) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun s _ ↦
        Complex.slitPlane_ne_zero (Or.inl (hre1 s z))
    have hterm_cont : ContinuousOn (fun s : ℝ ↦
        Complex.I * (x : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ)) -
          (σ : ℂ) ^ 2 * (z : ℂ) / (2 * (γ : ℂ)) * (1 - Real.exp (-2 * γ * s)) +
          ((lam / γ : ℝ) : ℂ) *
            ((-Complex.I * Complex.exp (-(γ : ℂ) * (s : ℂ))) /
              ((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ))) -
              (-Complex.I) / ((β : ℂ) - Complex.I * (z : ℂ)))) (Icc 0 t) :=
      ((Continuous.continuousOn (by fun_prop)).sub (Continuous.continuousOn (by fun_prop))).add
        (continuousOn_const.mul (hdiv_cont.sub continuousOn_const))
    exact (continuousOn_const.mul (hH_cont.mul hterm_cont)).add
      (continuousOn_const.mul hH_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s
    (by rw [← uIcc_of_le ht] at hcont_rhs; exact hcont_rhs.intervalIntegrable)
  have hcongr_int : (∫ s in (0 : ℝ)..t,
      -(γ : ℂ) * (z : ℂ) * deriv (levyOUCharFun γ σ lam β x s) z +
        (-((σ : ℂ) ^ 2) * (z : ℂ) ^ 2 / 2 +
          (lam : ℂ) * Complex.I * (z : ℂ) / ((β : ℂ) - Complex.I * (z : ℂ))) *
          levyOUCharFun γ σ lam β x s z) =
      ∫ s in (0 : ℝ)..t,
        (-(γ : ℂ) * (z : ℂ) * (H s z * (Complex.I * (x : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ)) -
            (σ : ℂ) ^ 2 * (z : ℂ) / (2 * (γ : ℂ)) * (1 - Real.exp (-2 * γ * s)) +
            ((lam / γ : ℝ) : ℂ) *
              ((-Complex.I * Complex.exp (-(γ : ℂ) * (s : ℂ))) /
                ((β : ℂ) - Complex.I * (z : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ))) -
                (-Complex.I) / ((β : ℂ) - Complex.I * (z : ℂ))))) +
          (-((σ : ℂ) ^ 2) * (z : ℂ) ^ 2 / 2 +
            (lam : ℂ) * Complex.I * (z : ℂ) / ((β : ℂ) - Complex.I * (z : ℂ))) * H s z) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs; rw [hH_eq hs.1 z, hderiv_u hs.1]
  have hH0 : H 0 z = Complex.exp (Complex.I * (z : ℂ) * (x : ℂ)) := by simp [H]
  rw [hcongr_int, hftc, hH0, hH_eq ht z]

/-- **Integral generator equation (`\eqref{eq:hxtz}`, line 843)** specialized to `σ = 1`:
for `0 < γ`, `0 ≤ lam`, `0 < β`, `0 ≤ t`, and `x z : ℝ`,
`h(x, t, z) - e^{i z x} =`
`∫_0^t (-γ z ∂_z h(x, s, z) + (-z^2 / 2 + λ i z / (β - i z)) h(x, s, z)) ds`. -/
theorem levyOUCharFun_one_sub_exp_eq_integral {γ : ℝ} (hγ : 0 < γ) {lam β : ℝ} (hlam : 0 ≤ lam)
    (hβ : 0 < β) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    levyOUCharFun γ 1 lam β x t z - Complex.exp (Complex.I * (z : ℂ) * (x : ℂ)) =
      ∫ s in (0 : ℝ)..t,
        (-(γ : ℂ) * (z : ℂ) * deriv (levyOUCharFun γ 1 lam β x s) z +
          (-(z : ℂ) ^ 2 / 2 +
            (lam : ℂ) * Complex.I * (z : ℂ) / ((β : ℂ) - Complex.I * (z : ℂ))) *
            levyOUCharFun γ 1 lam β x s z) := by
  simpa using levyOUCharFun_sub_exp_eq_integral hγ hlam hβ 1 x ht z

end CharacteristicFunctionAndGenerator

end Papers.arxiv_2411_08796
