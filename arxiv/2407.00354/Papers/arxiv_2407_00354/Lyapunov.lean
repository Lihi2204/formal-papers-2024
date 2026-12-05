module

public import Papers.arxiv_2407_00354.Defs
public import Papers.arxiv_2407_00354.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mass Bounds and Lyapunov Convergence (`arXiv:2407.00354`)

Establishes the calculus limit lemma (`\label{lem:lemma1}`), uniform positive a priori bounds
`ρ_m ≤ ρ(t) ≤ ρ_M` (`\label{0519}`), Lyapunov monotonicity and dissipation integrability (Step 2),
and convergence of `totalMass u t` to an equilibrium limit `ρ* ∈ [ρ_m, ρ_M]` with vanishing
weighted ratio deviation (Step 3) for Shen Bian and Jiale Bu,
*On selection dynamics for a nonlocal phenotype-structured model*
(`main.tex`, `arXiv:2407.00354`).

## Main declarations

- `tendsto_of_hasDerivAt_of_integrableOn_deriv`: calculus limit lemma (`p' ∈ L¹`).
- `Papers.arxiv_2407_00354.totalMass_mem_Icc`: uniform positive bounds `ρ_m ≤ ρ(t) ≤ ρ_M`.
- `exists_tendsto_totalMass`: convergence `totalMass u t → ρ*` in `[ρ_m, ρ_M]`
  and `∫ x, |b x / d x - lyapunovQ ρ*| * u t x → 0` as `t → ∞`.

## Source correspondence

`main.tex` (Section 2):
- `\label{lem:lemma1}` (lines 156–160):
  `Papers.arxiv_2407_00354.tendsto_of_hasDerivAt_of_integrableOn_deriv`.
- `\label{0519}` (lines 204–211, Step 1 lines 220–238): `Papers.arxiv_2407_00354.totalMass_mem_Icc`.
- `\label{eq8}`–`\label{eq26}` (Steps 2–3 lines 240–310):
  `Papers.arxiv_2407_00354.exists_tendsto_totalMass`.
-/

@[expose] public section

open BoundedContinuousFunction Filter MeasureTheory Set
open scoped intervalIntegral Topology

namespace Papers.arxiv_2407_00354

/-! ### 1. Calculus Limit, Test-Integral Regularity, and Support Measure Helpers -/

section Helpers

/-- **Calculus limit lemma** (`\label{lem:lemma1}`): any function differentiable on `(0, ∞)` with
integrable derivative on `(0, ∞)` admits a finite limit as `t → ∞`. -/
theorem tendsto_of_hasDerivAt_of_integrableOn_deriv {p p' : ℝ → ℝ}
    (hp_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt p (p' t) t)
    (hp'_int : IntegrableOn p' (Ioi 0) volume) :
    ∃ L : ℝ, Tendsto p atTop (𝓝 L) :=
  ⟨limUnder atTop p,
    MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hp_deriv hp'_int⟩

/-- Integrability of `x ↦ ψ x * u t x` for a bounded measurable test function `ψ` and a
selection solution `u` at time `t ≥ 0`. -/
theorem integrable_mul_sol {b d ψ : ℝ → ℝ} {c₀ M_ψ t : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d c₀ u₀ u)
    (hψ_meas : AEStronglyMeasurable ψ volume) (hψ_bdd : ∀ x, |ψ x| ≤ M_ψ) (ht : 0 ≤ t) :
    Integrable (fun x ↦ ψ x * u t x) volume :=
  (hu.integrable ht).bdd_mul hψ_meas (Eventually.of_forall hψ_bdd)

private lemma integral_sub_add_eq {g₁ g₂ g₃ : ℝ → ℝ}
    (h₁ : Integrable g₁ volume) (h₂ : Integrable g₂ volume) (h₃ : Integrable g₃ volume) :
    (∫ x, g₁ x) - (∫ x, g₂ x) + (∫ x, g₃ x) = ∫ x, g₁ x - g₂ x + g₃ x := by
  have hsub := integral_sub h₁ h₂
  have hadd := integral_add (h₁.sub h₂) h₃
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
  rw [← hsub, ← hadd]

private lemma continuousOn_integral_mul {b d ψ : ℝ → ℝ} {c₀ M_ψ : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d c₀ u₀ u)
    (hψ_meas : AEStronglyMeasurable ψ volume) (hψ_bdd : ∀ x, |ψ x| ≤ M_ψ) :
    ContinuousOn (fun t ↦ ∫ x, ψ x * u t x) (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
  intro t₀ ε hε
  set M := max M_ψ 0 + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp hu.continuous_lp t₀ (ε / M) (div_pos hε hM_pos)
  refine ⟨δ, hδ, fun t hdist ↦ ?_⟩
  rw [Set.domRestrict_apply, Set.domRestrict_apply, Real.dist_eq]
  have hint_t := integrable_mul_sol hu hψ_meas hψ_bdd t.2
  have hint_t0 := integrable_mul_sol hu hψ_meas hψ_bdd t₀.2
  rw [← integral_sub hint_t hint_t0]
  have hnorm : |∫ x, (ψ x * u t.1 x - ψ x * u t₀.1 x)| ≤
      ∫ x, M * |u t.1 x - u t₀.1 x| := by
    have h1 : |∫ x, (ψ x * u t.1 x - ψ x * u t₀.1 x)| ≤
        ∫ x, |ψ x * u t.1 x - ψ x * u t₀.1 x| := by
      simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    refine h1.trans (integral_mono (hint_t.sub hint_t0).abs
      (((hu.integrable t.2).sub (hu.integrable t₀.2)).abs.const_mul M) fun x ↦ ?_)
    have hfac : ψ x * u t.1 x - ψ x * u t₀.1 x = ψ x * (u t.1 x - u t₀.1 x) := by ring
    rw [hfac, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hψ_bdd x).trans (by linarith [le_max_left M_ψ 0]))
      (abs_nonneg _)
  have hL1 : ∫ x, |u t.1 x - u t₀.1 x| =
      dist ((hu.integrable t.2).toL1 (u t.1)) ((hu.integrable t₀.2).toL1 (u t₀.1)) := by
    rw [dist_eq_norm, ← Integrable.toL1_sub _ _ (hu.integrable t.2) (hu.integrable t₀.2),
      Integrable.norm_toL1_eq_lintegral_norm,
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hu.integrable t.2).sub (hu.integrable t₀.2)).norm.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  rw [integral_const_mul, hL1] at hnorm
  calc |∫ x, (ψ x * u t.1 x - ψ x * u t₀.1 x)|
      ≤ M * dist ((hu.integrable t.2).toL1 (u t.1)) ((hu.integrable t₀.2).toL1 (u t₀.1)) := hnorm
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hcont t hdist) hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

private lemma continuousOn_fitness_mul_sol {b d ψ : ℝ → ℝ} {b_M d_M M_ψ : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hb_abs : ∀ x, |b x| ≤ b_M) (hd_nn : ∀ x, 0 ≤ d x) (hd_le : ∀ x, d x ≤ d_M)
    (hψ_cont : Continuous ψ) (hψ_bdd : ∀ x, |ψ x| ≤ M_ψ) :
    ContinuousOn (fun t ↦ ∫ x, ψ x * (fitness b d 1 x (totalMass u t) * u t x)) (Ici 0) := by
  have hbM_nn : 0 ≤ b_M := (abs_nonneg _).trans (hb_abs 0)
  have hdM_nn : 0 ≤ d_M := (hd_nn 0).trans (hd_le 0)
  have h1_bdd : ∀ x, |ψ x * b x| ≤ max M_ψ 0 * b_M := fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hψ_bdd x).trans (le_max_left _ _)) (hb_abs x) (abs_nonneg _)
      (le_max_right _ _)
  have h2_bdd : ∀ x, |ψ x * d x| ≤ max M_ψ 0 * d_M := fun x ↦ by
    rw [abs_mul, abs_of_nonneg (hd_nn x)]
    exact mul_le_mul ((hψ_bdd x).trans (le_max_left _ _)) (hd_le x) (hd_nn x)
      (le_max_right _ _)
  have h1_cont := continuousOn_integral_mul hu (hψ_cont.mul hb_cont).aestronglyMeasurable h1_bdd
  have h2_cont := continuousOn_integral_mul hu (hψ_cont.mul hd_cont).aestronglyMeasurable h2_bdd
  have hρ_cont : ContinuousOn (totalMass u) (Ici 0) := hu.continuousOn_totalMass
  have heq : EqOn (fun t ↦ ∫ x, ψ x * (fitness b d 1 x (totalMass u t) * u t x))
      (fun t ↦ (1 / (1 + totalMass u t)) * (∫ x, (ψ x * b x) * u t x) -
        totalMass u t * (∫ x, (ψ x * d x) * u t x)) (Ici 0) := by
    intro t ht
    dsimp only
    have hint1 : Integrable (fun x ↦ (ψ x * b x) * u t x) volume :=
      integrable_mul_sol hu (hψ_cont.mul hb_cont).aestronglyMeasurable h1_bdd ht
    have hint2 : Integrable (fun x ↦ (ψ x * d x) * u t x) volume :=
      integrable_mul_sol hu (hψ_cont.mul hd_cont).aestronglyMeasurable h2_bdd ht
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hint1.const_mul (1 / (1 + totalMass u t))) (hint2.const_mul (totalMass u t))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [fitness_def, one_mul]; ring
  refine ContinuousOn.congr ?_ heq
  exact ((continuousOn_const.div (continuousOn_const.add hρ_cont)
    fun t ht ↦ by dsimp; nlinarith [totalMass_nonneg (hu.nonneg (mem_Ici.mp ht))]).mul
    h1_cont).sub (hρ_cont.mul h2_cont)

private lemma cauchy_schwarz_weight {w f g : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hf2 : Integrable (fun x ↦ f x ^ 2 * w x) volume)
    (hfg : Integrable (fun x ↦ f x * g x * w x) volume)
    (hg2 : Integrable (fun x ↦ g x ^ 2 * w x) volume) :
    (∫ x, f x * g x * w x) ^ 2 ≤ (∫ x, f x ^ 2 * w x) * (∫ x, g x ^ 2 * w x) := by
  set A := ∫ x, f x ^ 2 * w x
  set B := ∫ x, f x * g x * w x
  set C := ∫ x, g x ^ 2 * w x
  have hA : 0 ≤ A := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw x)
  have hC : 0 ≤ C := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw x)
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A + 2 * s * B + C := fun s ↦ by
    have hnn : 0 ≤ ∫ x, (s * f x + g x) ^ 2 * w x :=
      integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw x)
    have hint1 := hf2.const_mul (s ^ 2)
    have hint2 := hfg.const_mul (2 * s)
    have h12 : (∫ x, s ^ 2 * (f x ^ 2 * w x) + 2 * s * (f x * g x * w x)) =
        s ^ 2 * A + 2 * s * B := by
      have h := integral_add hint1 hint2
      simpa only [Pi.add_apply, integral_const_mul] using h
    have h123 : ∫ x, (s * f x + g x) ^ 2 * w x =
        (∫ x, s ^ 2 * (f x ^ 2 * w x) + 2 * s * (f x * g x * w x)) + C := by
      have hid : (fun x ↦ (s * f x + g x) ^ 2 * w x) =
          fun x ↦ (s ^ 2 * (f x ^ 2 * w x) + 2 * s * (f x * g x * w x)) + g x ^ 2 * w x := by
        ext x; ring
      rw [hid]
      exact integral_add (hint1.add hint2) hg2
    linarith [hnn, h12, h123]
  rcases hA.eq_or_lt with hA0 | hA_pos
  · have hquad_all : ∀ s : ℝ, 0 ≤ 2 * s * B + C := fun s ↦ by
      have hs := hquad s; rw [← hA0, mul_zero, zero_add] at hs; exact hs
    have hB0 : B = 0 := by
      by_contra hne
      have hneg := hquad_all (-(C + 1) / (2 * B))
      have heq : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by field_simp; ring
      linarith
    rw [hB0, zero_pow two_ne_zero]; exact mul_nonneg hA hC
  · have hmin := hquad (-B / A)
    have heq : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp; ring
    rw [heq, le_div_iff₀ hA_pos, zero_mul, sub_nonneg] at hmin
    exact hmin

private lemma ae_zero_compl_support_densityMeasure {u₀ : ℝ → ℝ}
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_meas : AEMeasurable u₀ volume) :
    ∀ᵐ x ∂volume, x ∉ (densityMeasure u₀).support → u₀ x = 0 := by
  have hcomp : densityMeasure u₀ (densityMeasure u₀).supportᶜ = 0 :=
    Measure.measure_compl_support
  rw [densityMeasure_def, withDensity_apply _ Measure.isOpen_compl_support.measurableSet] at hcomp
  have hae : ∀ᵐ x ∂volume.restrict (densityMeasure u₀).supportᶜ,
      ENNReal.ofReal (u₀ x) = 0 :=
    (lintegral_eq_zero_iff' hu₀_meas.restrict.ennreal_ofReal).mp hcomp
  rw [ae_restrict_iff' Measure.isOpen_compl_support.measurableSet] at hae
  filter_upwards [hae] with x hx hmem
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hx hmem)) (hu₀_nn x)

/-- Any weighted integral `∫ x in S, g x * u t x` vanishes whenever `S` is measurable and
`S ⊆ (densityMeasure u₀).supportᶜ`, for any selection solution `u` with `c₀ ≥ 0`. -/
theorem setIntegral_compl_support_eq_zero {b d g : ℝ → ℝ} {c₀ t : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hc₀ : 0 ≤ c₀) (hu : IsSelectionSolution b d c₀ u₀ u) (ht : 0 ≤ t)
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS : S ⊆ (densityMeasure u₀).supportᶜ) :
    ∫ x in S, g x * u t x = 0 := by
  have h0 := ae_zero_compl_support_densityMeasure hu.nonneg_initial
    hu.integrable_initial.aemeasurable
  have hae : ∀ᵐ x ∂volume.restrict S, g x * u t x = 0 := by
    rw [ae_restrict_iff' hS_meas]
    filter_upwards [h0] with x hx hxs
    rw [semiExplicit_formula hc₀ hu t ht x, hx (hS hxs), zero_mul, mul_zero]
  exact integral_eq_zero_of_ae hae

private lemma setIntegral_fitness_intervalIntegrable {b d : ℝ → ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u) (x : ℝ)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) :
    IntervalIntegrable (fun s ↦ fitness b d 1 x (totalMass u s)) volume t₀ t := by
  have hρ_cont : ContinuousOn (totalMass u) (Ici 0) := hu.continuousOn_totalMass
  have hg_cont : ContinuousOn (fun s ↦ fitness b d 1 x (totalMass u s)) (Ici 0) := by
    have heq : (fun s ↦ fitness b d 1 x (totalMass u s)) =
        fun s ↦ b x / (1 + 1 * totalMass u s) - d x * totalMass u s :=
      funext fun s ↦ fitness_def b d 1 x (totalMass u s)
    rw [heq]
    exact (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul hρ_cont))
      fun s hs ↦ by dsimp; nlinarith [totalMass_nonneg (hu.nonneg (mem_Ici.mp hs))]).sub
      (continuousOn_const.mul hρ_cont)
  exact (hg_cont.mono (by rw [uIcc_of_le ht]; exact fun _ h ↦ ht₀.trans h.1)).intervalIntegrable

/-- Shifted semi-explicit identity `u t x = u t₀ x * exp (∫ s in t₀..t, fitness b d 1 x (ρ s))`
for `0 ≤ t₀ ≤ t`. -/
theorem semiExplicit_shift {b d : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d 1 u₀ u)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (x : ℝ) :
    u t x = u t₀ x * Real.exp (∫ s in t₀..t, fitness b d 1 x (totalMass u s)) := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (setIntegral_fitness_intervalIntegrable hu x le_rfl ht₀)
    (setIntegral_fitness_intervalIntegrable hu x ht₀ ht)
  rw [semiExplicit_formula zero_le_one hu t (ht₀.trans ht) x,
    semiExplicit_formula zero_le_one hu t₀ ht₀ x, ← hadj, Real.exp_add, mul_assoc]

/-- Exponential upper bound on `∫ x in S, u t x` whenever `fitness b d 1 x (totalMass u s) ≤ α`
for all `s ∈ [t₀, t]` and `x ∈ S`. -/
theorem setIntegral_le_exp_of_fitness_le {b d : ℝ → ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    {S : Set ℝ} (hS : MeasurableSet S) {t₀ t α : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t)
    (hle : ∀ s ∈ Icc t₀ t, ∀ x ∈ S, fitness b d 1 x (totalMass u s) ≤ α) :
    ∫ x in S, u t x ≤ (∫ x in S, u t₀ x) * Real.exp (α * (t - t₀)) := by
  have hpt : ∀ x ∈ S, u t x ≤ u t₀ x * Real.exp (α * (t - t₀)) := fun x hx ↦ by
    rw [semiExplicit_shift hu ht₀ ht x]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hu.nonneg ht₀ x)
    have hint := intervalIntegral.integral_mono_on ht
      (setIntegral_fitness_intervalIntegrable hu x ht₀ ht) intervalIntegrable_const
      fun s hs ↦ hle s hs x hx
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - t₀) α] at hint
  have hint_t : IntegrableOn (u t) S volume := (hu.integrable (ht₀.trans ht)).integrableOn
  have hint_t0 : IntegrableOn (fun x ↦ u t₀ x * Real.exp (α * (t - t₀))) S volume :=
    ((hu.integrable ht₀).mul_const _).integrableOn
  refine (setIntegral_mono_on hint_t hint_t0 hS hpt).trans_eq ?_
  rw [integral_mul_const]

/-- Exponential lower bound on `∫ x in S, u t x` whenever `η ≤ fitness b d 1 x (totalMass u s)`
for all `s ∈ [t₀, t]` and `x ∈ S`. -/
theorem exp_mul_setIntegral_le_of_fitness_ge {b d : ℝ → ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    {S : Set ℝ} (hS : MeasurableSet S) {t₀ t η : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t)
    (hge : ∀ s ∈ Icc t₀ t, ∀ x ∈ S, η ≤ fitness b d 1 x (totalMass u s)) :
    (∫ x in S, u t₀ x) * Real.exp (η * (t - t₀)) ≤ ∫ x in S, u t x := by
  have hpt : ∀ x ∈ S, u t₀ x * Real.exp (η * (t - t₀)) ≤ u t x := fun x hx ↦ by
    rw [semiExplicit_shift hu ht₀ ht x]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hu.nonneg ht₀ x)
    have hint := intervalIntegral.integral_mono_on ht intervalIntegrable_const
      (setIntegral_fitness_intervalIntegrable hu x ht₀ ht) fun s hs ↦ hge s hs x hx
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - t₀) η] at hint
  have hint_t : IntegrableOn (u t) S volume := (hu.integrable (ht₀.trans ht)).integrableOn
  have hint_t0 : IntegrableOn (fun x ↦ u t₀ x * Real.exp (η * (t - t₀))) S volume :=
    ((hu.integrable ht₀).mul_const _).integrableOn
  refine (Eq.symm ?_).trans_le (setIntegral_mono_on hint_t0 hint_t hS hpt)
  rw [integral_mul_const]

end Helpers

/-! ### 2. Uniform Positive A Priori Mass Bounds (Step 1, `\label{0519}`) -/

section MassBounds

private lemma totalMass_pos_of_pos_initial {b d : ℝ → ℝ} {d_M : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_nn : ∀ x, 0 ≤ b x) (hdM : ∀ x, d x ≤ d_M) (hρ0 : 0 < totalMass u 0) :
    ∀ t ≥ 0, 0 < totalMass u t := by
  intro t ht
  set J := -d_M * ∫ s in 0..t, totalMass u s
  have hρ_int : IntervalIntegrable (totalMass u) volume 0 t :=
    (hu.continuousOn_totalMass.mono (by
      rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hpt : ∀ x, u₀ x * Real.exp J ≤ u t x := fun x ↦ by
    rw [semiExplicit_formula zero_le_one hu t ht x]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hu.nonneg_initial x)
    have hle := intervalIntegral.integral_mono_on ht (hρ_int.const_mul (-d_M))
      (setIntegral_fitness_intervalIntegrable hu x le_rfl ht) fun s hs ↦ ?_
    · rwa [intervalIntegral.integral_const_mul] at hle
    · have hρs : 0 ≤ totalMass u s := totalMass_nonneg (hu.nonneg hs.1)
      have hdiv : 0 ≤ b x / (1 + 1 * totalMass u s) := div_nonneg (hb_nn x) (by nlinarith)
      rw [fitness_def]
      linarith [mul_le_mul_of_nonneg_right (hdM x) hρs]
  have hint_pos : 0 < ∫ x, u₀ x * Real.exp J := by
    rw [integral_mul_const]
    have hinit : ∫ x, u₀ x = totalMass u 0 := by
      rw [totalMass_def]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ (hu.initial x).symm)
    rw [hinit]
    exact mul_pos hρ0 (Real.exp_pos J)
  exact hint_pos.trans_le
    (integral_mono (hu.integrable_initial.mul_const _) (hu.integrable ht) hpt)

private lemma totalMass_ge_min {b d : ℝ → ℝ} {b_m d_M r_m : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_meas : AEStronglyMeasurable b volume)
    (hd_meas : AEStronglyMeasurable d volume) {b_M : ℝ} (hb : ∀ x, |b x| ≤ b_M) (hbM : 0 ≤ b_M)
    (hd_nn : ∀ x, 0 ≤ d x) (hdM : ∀ x, d x ≤ d_M) (hbm : 0 < b_m) (hb_lo : ∀ x, b_m < b x)
    (hd_lt : ∀ x, d x < d_M) (hrm_pos : 0 < r_m) (hrm : r_m * (1 + r_m) = b_m / d_M)
    (hρ0 : 0 < totalMass u 0) :
    ∀ t ≥ 0, min r_m (totalMass u 0) ≤ totalMass u t := by
  have hdM_pos : 0 < d_M := (hd_nn 0).trans_lt (hd_lt 0)
  have hρ_pos : ∀ s ≥ 0, 0 < totalMass u s :=
    totalMass_pos_of_pos_initial hu (fun x ↦ (hbm.trans (hb_lo x)).le) hdM hρ0
  intro t ht
  by_contra hlt
  push Not at hlt
  set m := min r_m (totalMass u 0)
  have ht_pos : 0 < t := lt_of_le_of_ne ht fun h0 ↦ by
    subst h0; exact (min_le_right r_m (totalMass u 0)).not_gt hlt
  set S : Set ℝ := Icc 0 t ∩ totalMass u ⁻¹' Ici m
  have hS_eq : S = Icc 0 t ∩ (Ici 0 ∩ totalMass u ⁻¹' Ici m) :=
    Subset.antisymm (fun _ h ↦ ⟨h.1, h.1.1, h.2⟩) (fun _ h ↦ ⟨h.1, h.2.2⟩)
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Icc.inter
      (hu.continuousOn_totalMass.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici)
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
  set s₀ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_comp.sSup_mem ⟨0, ⟨le_rfl, ht⟩, min_le_right _ _⟩
  have hs₀_ge : m ≤ totalMass u s₀ := hs₀_mem.2
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦
    (heq ▸ hs₀_ge).not_gt hlt
  obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope (totalMass u)
    (fun c ↦ ∫ x, fitness b d 1 x (totalMass u c) * u c x) hs₀_lt
    (hu.continuousOn_totalMass.mono fun s hs ↦ hs₀_mem.1.1.trans hs.1)
    fun c hc ↦ hasDerivAt_totalMass zero_le_one hb_meas hd_meas hbM hb hd_nn hdM hu
      (hs₀_mem.1.1.trans_lt hc.1)
  have hc_lt_m : totalMass u c < m := by
    by_contra hle
    push Not at hle
    exact hc_mem.1.not_ge (le_csSup hS_comp.bddAbove
      ⟨⟨hs₀_mem.1.1.trans hc_mem.1.le, hc_mem.2.le⟩, hle⟩)
  have hc_lt_rm : totalMass u c < r_m := hc_lt_m.trans_le (min_le_left _ _)
  have hc_pos : 0 < totalMass u c := hρ_pos c (hs₀_mem.1.1.trans hc_mem.1.le)
  have hquad_lt : totalMass u c * (1 + totalMass u c) < b_m / d_M := by
    rw [← hrm]; nlinarith [hc_pos, hrm_pos]
  set δ := b_m / (1 + totalMass u c) - d_M * totalMass u c
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    rw [lt_div_iff₀ hdM_pos] at hquad_lt
    rw [sub_pos, lt_div_iff₀ (by linarith : 0 < 1 + totalMass u c)]
    nlinarith
  have hc_fit : ∀ x, δ * u c x ≤ fitness b d 1 x (totalMass u c) * u c x := fun x ↦ by
    refine mul_le_mul_of_nonneg_right ?_ (hu.nonneg (hs₀_mem.1.1.trans hc_mem.1.le) x)
    rw [fitness_def, one_mul]
    have h1 := div_le_div_of_nonneg_right (hb_lo x).le (by linarith : 0 ≤ 1 + totalMass u c)
    have h2 := mul_le_mul_of_nonneg_right (hd_lt x).le hc_pos.le
    dsimp [δ]; linarith
  have hfit_int : Integrable (fun x ↦ fitness b d 1 x (totalMass u c) * u c x) volume :=
    (hasDerivAt_integral_mul (ψ := fun _ ↦ (1 : ℝ)) (M_ψ := 1) zero_le_one hb_meas hd_meas
      hbM hb hd_nn hdM hu aestronglyMeasurable_const (fun _ ↦ by norm_num)
      (hs₀_mem.1.1.trans_lt hc_mem.1)).1.congr (Eventually.of_forall fun x ↦ one_mul _)
  have hderiv_pos : 0 < ∫ x, fitness b d 1 x (totalMass u c) * u c x := by
    have hmono := integral_mono ((hu.integrable (hs₀_mem.1.1.trans hc_mem.1.le)).const_mul δ)
      hfit_int hc_fit
    rw [integral_const_mul] at hmono
    exact (mul_pos hδ_pos hc_pos).trans_le hmono
  have hslope_neg : (totalMass u t - totalMass u s₀) / (t - s₀) < 0 :=
    div_neg_of_neg_of_pos (by linarith [hs₀_ge, hlt]) (sub_pos.mpr hs₀_lt)
  linarith

private lemma totalMass_le_max {b d : ℝ → ℝ} {b_M d_m r_M : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_meas : AEStronglyMeasurable b volume)
    (hd_meas : AEStronglyMeasurable d volume) (hb : ∀ x, |b x| ≤ b_M) (hbM : 0 ≤ b_M)
    (hd_nn : ∀ x, 0 ≤ d x) {d_M : ℝ} (hdM : ∀ x, d x ≤ d_M) (hb_lt : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lo : ∀ x, d_m < d x) (hrM_pos : 0 < r_M)
    (hrM : r_M * (1 + r_M) = b_M / d_m) :
    ∀ t ≥ 0, totalMass u t ≤ max r_M (totalMass u 0) := by
  intro t ht
  by_contra hgt
  push Not at hgt
  set M := max r_M (totalMass u 0)
  have ht_pos : 0 < t := lt_of_le_of_ne ht fun h0 ↦ by
    subst h0; exact (le_max_right r_M (totalMass u 0)).not_gt hgt
  set S : Set ℝ := Icc 0 t ∩ totalMass u ⁻¹' Iic M
  have hS_eq : S = Icc 0 t ∩ (Ici 0 ∩ totalMass u ⁻¹' Iic M) :=
    Subset.antisymm (fun _ h ↦ ⟨h.1, h.1.1, h.2⟩) (fun _ h ↦ ⟨h.1, h.2.2⟩)
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Icc.inter
      (hu.continuousOn_totalMass.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic)
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
  set s₀ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_comp.sSup_mem ⟨0, ⟨le_rfl, ht⟩, le_max_right _ _⟩
  have hs₀_le : totalMass u s₀ ≤ M := hs₀_mem.2
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦
    (heq ▸ hs₀_le).not_gt hgt
  obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope (totalMass u)
    (fun c ↦ ∫ x, fitness b d 1 x (totalMass u c) * u c x) hs₀_lt
    (hu.continuousOn_totalMass.mono fun s hs ↦ hs₀_mem.1.1.trans hs.1)
    fun c hc ↦ hasDerivAt_totalMass zero_le_one hb_meas hd_meas hbM hb hd_nn hdM hu
      (hs₀_mem.1.1.trans_lt hc.1)
  have hc_gt_M : M < totalMass u c := by
    by_contra hle
    push Not at hle
    exact hc_mem.1.not_ge (le_csSup hS_comp.bddAbove
      ⟨⟨hs₀_mem.1.1.trans hc_mem.1.le, hc_mem.2.le⟩, hle⟩)
  have hc_gt_rM : r_M < totalMass u c := (le_max_left _ _).trans_lt hc_gt_M
  have hc_pos : 0 < totalMass u c := hrM_pos.trans hc_gt_rM
  have hquad_gt : b_M / d_m < totalMass u c * (1 + totalMass u c) := by
    rw [← hrM]; nlinarith [hrM_pos, hc_gt_rM]
  set δ := d_m * totalMass u c - b_M / (1 + totalMass u c)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    rw [div_lt_iff₀ hdm] at hquad_gt
    rw [sub_pos, div_lt_iff₀ (by linarith : 0 < 1 + totalMass u c)]
    nlinarith
  have hc_fit : ∀ x, fitness b d 1 x (totalMass u c) * u c x ≤ (-δ) * u c x := fun x ↦ by
    refine mul_le_mul_of_nonneg_right ?_ (hu.nonneg (hs₀_mem.1.1.trans hc_mem.1.le) x)
    rw [fitness_def, one_mul]
    have h1 := div_le_div_of_nonneg_right (hb_lt x).le (by linarith : 0 ≤ 1 + totalMass u c)
    have h2 := mul_le_mul_of_nonneg_right (hd_lo x).le hc_pos.le
    dsimp [δ]; linarith
  have hfit_int : Integrable (fun x ↦ fitness b d 1 x (totalMass u c) * u c x) volume :=
    (hasDerivAt_integral_mul (ψ := fun _ ↦ (1 : ℝ)) (M_ψ := 1) zero_le_one hb_meas hd_meas
      hbM hb hd_nn hdM hu aestronglyMeasurable_const (fun _ ↦ by norm_num)
      (hs₀_mem.1.1.trans_lt hc_mem.1)).1.congr (Eventually.of_forall fun x ↦ one_mul _)
  have hderiv_neg : ∫ x, fitness b d 1 x (totalMass u c) * u c x < 0 := by
    have hmono := integral_mono hfit_int
      ((hu.integrable (hs₀_mem.1.1.trans hc_mem.1.le)).const_mul (-δ)) hc_fit
    rw [integral_const_mul] at hmono
    exact hmono.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hδ_pos) hc_pos)
  have hslope_pos : 0 < (totalMass u t - totalMass u s₀) / (t - s₀) :=
    div_pos (by linarith [hs₀_le, hgt]) (sub_pos.mpr hs₀_lt)
  linarith

/-- **Uniform positive a priori bounds on total mass** (`\label{0519}`): under bounded positive
continuous `b, d` with positive roots `r_m, r_M > 0` and positive initial mass `totalMass u 0 > 0`,
total mass stays in `[min r_m (totalMass u 0), max r_M (totalMass u 0)]` for all `t ≥ 0`. -/
theorem totalMass_mem_Icc {b d : ℝ → ℝ} {b_m b_M d_m d_M r_m r_M : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (hrm_pos : 0 < r_m) (hrm : r_m * (1 + r_m) = b_m / d_M)
    (hrM_pos : 0 < r_M) (hrM : r_M * (1 + r_M) = b_M / d_m)
    (hρ0 : 0 < totalMass u 0) :
    ∀ t ≥ 0, min r_m (totalMass u 0) ≤ totalMass u t ∧ totalMass u t ≤ max r_M (totalMass u 0) :=
  fun t ht ↦ by
    have hb_abs : ∀ x, |b x| ≤ b_M := fun x ↦ by
      rw [abs_of_pos (hbm.trans (hb_lower x))]; exact (hb_upper x).le
    have hbM_nn : 0 ≤ b_M := (hbm.trans (hb_lower 0)).le.trans (hb_upper 0).le
    have hd_nn : ∀ x, 0 ≤ d x := fun x ↦ (hdm.trans (hd_lower x)).le
    have hdM_le : ∀ x, d x ≤ d_M := fun x ↦ (hd_upper x).le
    exact ⟨totalMass_ge_min hu hb_cont.aestronglyMeasurable hd_cont.aestronglyMeasurable
        hb_abs hbM_nn hd_nn hdM_le hbm hb_lower hd_upper hrm_pos hrm hρ0 t ht,
      totalMass_le_max hu hb_cont.aestronglyMeasurable hd_cont.aestronglyMeasurable
        hb_abs hbM_nn hd_nn hdM_le hb_upper hdm hd_lower hrM_pos hrM t ht⟩

end MassBounds

/-! ### 3. Lyapunov Functionals and Convergence of Total Mass (Steps 2–3) -/

section LyapunovConvergence

/-- Uniform pointwise bounds and ratio regularity derived from positive uniform bounds on `b, d`. -/
theorem assume1_ratio_props {b d : ℝ → ℝ} {b_m b_M d_m d_M : ℝ}
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M) :
    (∀ x, |b x| ≤ b_M) ∧ 0 ≤ b_M ∧ (∀ x, 0 ≤ d x) ∧ (∀ x, d x ≠ 0) ∧
      (∀ x, d x ≤ d_M) ∧ Continuous (fun x ↦ b x / d x) ∧ (∀ x, |b x / d x| ≤ b_M / d_m) := by
  have hb_abs : ∀ x, |b x| ≤ b_M := fun x ↦ by
    rw [abs_of_pos (hbm.trans (hb_lower x))]; exact (hb_upper x).le
  have hbM_nn : 0 ≤ b_M := (hbm.trans (hb_lower 0)).le.trans (hb_upper 0).le
  have hd_nn : ∀ x, 0 ≤ d x := fun x ↦ (hdm.trans (hd_lower x)).le
  have hd_ne : ∀ x, d x ≠ 0 := fun x ↦ (hdm.trans (hd_lower x)).ne'
  have hdM_le : ∀ x, d x ≤ d_M := fun x ↦ (hd_upper x).le
  have hbd_cont : Continuous (fun x ↦ b x / d x) := hb_cont.div hd_cont hd_ne
  have hbd_bdd : ∀ x, |b x / d x| ≤ b_M / d_m := fun x ↦ by
    rw [abs_div, abs_of_pos (hdm.trans (hd_lower x))]
    exact div_le_div₀ hbM_nn (hb_abs x) hdm (hd_lower x).le
  exact ⟨hb_abs, hbM_nn, hd_nn, hd_ne, hdM_le, hbd_cont, hbd_bdd⟩

private lemma fit_bdd_of_bounds {b d : ℝ → ℝ} {b_M d_M ρ_M r : ℝ}
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hb_abs : ∀ x, |b x| ≤ b_M) (hd_nn : ∀ x, 0 ≤ d x) (hdM_le : ∀ x, d x ≤ d_M)
    (hr_nn : 0 ≤ r) (hr_hi : r ≤ ρ_M) :
    Continuous (fun x ↦ fitness b d 1 x r) ∧ ∀ x, |fitness b d 1 x r| ≤ b_M + d_M * ρ_M := by
  have hfit_cont : Continuous (fun x ↦ fitness b d 1 x r) := by
    have heq : (fun x ↦ fitness b d 1 x r) = fun x ↦ b x / (1 + r) - d x * r := by
      ext x; rw [fitness_def, one_mul]
    rw [heq]; exact (hb_cont.div_const _).sub (hd_cont.mul_const _)
  have hfit_bdd : ∀ x, |fitness b d 1 x r| ≤ b_M + d_M * ρ_M := fun x ↦ by
    have hbd := abs_fitness_le_of_bounds (d_M := d_M) zero_le_one hr_nn (hb_abs x)
      (by rw [abs_of_nonneg (hd_nn x)]; exact hdM_le x)
    exact hbd.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hr_hi ((hd_nn 0).trans (hdM_le 0))))
  exact ⟨hfit_cont, hfit_bdd⟩

private lemma integrable_ratio_sub_abs_sol {b d : ℝ → ℝ} {b_M d_m c₀ t : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d c₀ u₀ u)
    (hbd_cont : Continuous (fun x ↦ b x / d x)) (hbd_bdd : ∀ x, |b x / d x| ≤ b_M / d_m)
    (ht : 0 ≤ t) (q : ℝ) :
    Integrable (fun x ↦ |b x / d x - q| * u t x) volume :=
  integrable_mul_sol hu (hbd_cont.sub (continuous_const (y := q))).abs.aestronglyMeasurable
    (M_ψ := b_M / d_m + |q|)
    (fun x ↦ by rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hbd_bdd x) le_rfl)) ht

private lemma integrable_ratio_sub_sq_sol {b d : ℝ → ℝ} {b_M d_m c₀ t : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d c₀ u₀ u)
    (hbd_cont : Continuous (fun x ↦ b x / d x)) (hbd_bdd : ∀ x, |b x / d x| ≤ b_M / d_m)
    (ht : 0 ≤ t) (q : ℝ) :
    Integrable (fun x ↦ (b x / d x - q) ^ 2 * u t x) volume :=
  integrable_mul_sol hu ((hbd_cont.sub (continuous_const (y := q))).pow 2).aestronglyMeasurable
    (M_ψ := (b_M / d_m + |q|) ^ 2)
    (fun x ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hbd_bdd x) le_rfl)) 2) ht

private lemma continuousOn_dissipation {b d : ℝ → ℝ} {b_m b_M d_m d_M ρ_m : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (hρ_m_pos : 0 < ρ_m) (hρ_lo : ∀ t ≥ 0, ρ_m ≤ totalMass u t) :
    ContinuousOn (fun t ↦ ∫ x, (fitness b d 1 x (totalMass u t)) ^ 2 * u t x) (Ici 0) := by
  obtain ⟨hb_abs, hbM_nn, hd_nn, _, hdM_le, _, _⟩ := assume1_ratio_props hb_cont hd_cont
    hbm hb_lower hb_upper hdm hd_lower hd_upper
  have hb2_bdd : ∀ x, |b x ^ 2| ≤ b_M ^ 2 := fun x ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb_abs x) 2
  have hbd_bdd : ∀ x, |b x * d x| ≤ b_M * d_M := fun x ↦ by
    rw [abs_mul, abs_of_nonneg (hd_nn x)]
    exact mul_le_mul (hb_abs x) (hdM_le x) (hd_nn x) hbM_nn
  have hd2_bdd : ∀ x, |d x ^ 2| ≤ d_M ^ 2 := fun x ↦ by
    rw [abs_pow, abs_of_nonneg (hd_nn x)]
    exact pow_le_pow_left₀ (hd_nn x) (hdM_le x) 2
  have hb2_cont := continuousOn_integral_mul hu (hb_cont.pow 2).aestronglyMeasurable hb2_bdd
  have hbd_cont := continuousOn_integral_mul hu (hb_cont.mul hd_cont).aestronglyMeasurable hbd_bdd
  have hd2_cont := continuousOn_integral_mul hu (hd_cont.pow 2).aestronglyMeasurable hd2_bdd
  set ρ := totalMass u
  have hρ_cont : ContinuousOn ρ (Ici 0) := hu.continuousOn_totalMass
  have heq : EqOn (fun t ↦ ∫ x, (fitness b d 1 x (ρ t)) ^ 2 * u t x)
      (fun t ↦ (1 / (1 + ρ t) ^ 2) * (∫ x, b x ^ 2 * u t x) -
        (2 * ρ t / (1 + ρ t)) * (∫ x, (b x * d x) * u t x) +
        (ρ t) ^ 2 * (∫ x, d x ^ 2 * u t x)) (Ici 0) := fun t ht ↦ by
    dsimp only
    have h1 : Integrable (fun x ↦ b x ^ 2 * u t x) volume :=
      integrable_mul_sol hu (hb_cont.pow 2).aestronglyMeasurable hb2_bdd ht
    have h2 : Integrable (fun x ↦ (b x * d x) * u t x) volume :=
      integrable_mul_sol hu (hb_cont.mul hd_cont).aestronglyMeasurable hbd_bdd ht
    have h3 : Integrable (fun x ↦ d x ^ 2 * u t x) volume :=
      integrable_mul_sol hu (hd_cont.pow 2).aestronglyMeasurable hd2_bdd ht
    rw [← integral_const_mul (1 / (1 + ρ t) ^ 2), ← integral_const_mul (2 * ρ t / (1 + ρ t)),
      ← integral_const_mul ((ρ t) ^ 2),
      integral_sub_add_eq (h1.const_mul (1 / (1 + ρ t) ^ 2))
        (h2.const_mul (2 * ρ t / (1 + ρ t))) (h3.const_mul ((ρ t) ^ 2))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have h1r : 1 + ρ t ≠ 0 := by linarith [hρ_lo t ht, hρ_m_pos]
    dsimp only; rw [fitness_def, one_mul]; field_simp; ring
  refine ContinuousOn.congr ?_ heq
  have hden : ∀ t ∈ Ici (0 : ℝ), 1 + ρ t ≠ 0 := fun t ht ↦ by linarith [hρ_lo t ht, hρ_m_pos]
  exact (((continuousOn_const.div ((continuousOn_const.add hρ_cont).pow 2)
    fun t ht ↦ pow_ne_zero 2 (hden t ht)).mul hb2_cont).sub
    (((continuousOn_const.mul hρ_cont).div (continuousOn_const.add hρ_cont) hden).mul
      hbd_cont)).add ((hρ_cont.pow 2).mul hd2_cont)

private lemma lyapunovFirst_hasDerivAt {b d : ℝ → ℝ}
    {b_m b_M d_m d_M ρ_m : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (hρ_m_pos : 0 < ρ_m) (hρ_lo : ∀ t ≥ 0, ρ_m ≤ totalMass u t) :
    ContinuousOn (fun t ↦ ∫ x, (b x / d x - lyapunovP (totalMass u t)) * u t x) (Ici 0) ∧
      ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun s ↦ ∫ x, (b x / d x - lyapunovP (totalMass u s)) * u s x)
          (∫ x, ((1 + totalMass u t) / d x) * (fitness b d 1 x (totalMass u t)) ^ 2 * u t x) t := by
  obtain ⟨hb_abs, hbM_nn, hd_nn, hd_ne, hdM_le, hbd_cont, hbd_bdd⟩ :=
    assume1_ratio_props hb_cont hd_cont hbm hb_lower hb_upper hdm hd_lower hd_upper
  set ρ := totalMass u
  set V : ℝ → ℝ := fun t ↦ ∫ x, (b x / d x - lyapunovP (ρ t)) * u t x
  have hV_eq : ∀ t ≥ 0, V t = (∫ x, (b x / d x) * u t x) - lyapunovP (ρ t) * ρ t := by
    intro t ht
    have hint1 := integrable_mul_sol hu hbd_cont.aestronglyMeasurable hbd_bdd ht
    have hint2 : Integrable (fun x ↦ lyapunovP (ρ t) * u t x) volume :=
      (hu.integrable ht).const_mul _
    have hsplit : (fun x ↦ (b x / d x - lyapunovP (ρ t)) * u t x) =
        fun x ↦ (b x / d x) * u t x - lyapunovP (ρ t) * u t x := by ext x; ring
    have hρeq : ∫ x, u t x = ρ t := (totalMass_def u t).symm
    dsimp [V]
    rw [hsplit, integral_sub hint1 hint2, integral_const_mul, hρeq]
  have hV_cont : ContinuousOn V (Ici 0) := by
    refine ContinuousOn.congr ?_ fun t ht ↦ hV_eq t ht
    have h1 := continuousOn_integral_mul hu hbd_cont.aestronglyMeasurable hbd_bdd
    have hP_cont : ContinuousOn (fun t ↦ lyapunovP (ρ t)) (Ici 0) := by
      have heq : (fun t ↦ lyapunovP (ρ t)) = fun t ↦ (1 / 3 : ℝ) * (ρ t) ^ 2 + 1 / 2 * ρ t :=
        funext fun t ↦ lyapunovP_def (ρ t)
      rw [heq]
      exact (continuousOn_const.mul (hu.continuousOn_totalMass.pow 2)).add
        (continuousOn_const.mul hu.continuousOn_totalMass)
    exact h1.sub (hP_cont.mul hu.continuousOn_totalMass)
  refine ⟨hV_cont, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have hd1 := hasDerivAt_integral_mul zero_le_one hb_cont.aestronglyMeasurable
    hd_cont.aestronglyMeasurable hbM_nn hb_abs hd_nn hdM_le hu
    hbd_cont.aestronglyMeasurable hbd_bdd ht_pos
  have hρ' := hasDerivAt_totalMass zero_le_one hb_cont.aestronglyMeasurable
    hd_cont.aestronglyMeasurable hbM_nn hb_abs hd_nn hdM_le hu ht_pos
  have hsub := hd1.2.sub (((hasDerivAt_lyapunovP (ρ t)).comp t hρ').mul hρ')
  dsimp only [Function.comp_apply] at hsub
  have hcongr : V =ᶠ[𝓝 t] fun s ↦ (∫ x, (b x / d x) * u s x) - lyapunovP (ρ s) * ρ s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using hV_eq s hs.le
  refine (hsub.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hd1_int : Integrable (fun x ↦ (b x / d x) * (fitness b d 1 x (ρ t) * u t x)) volume :=
    hd1.1
  have hint2 : Integrable (fun x ↦ fitness b d 1 x (ρ t) * u t x) volume :=
    (hasDerivAt_integral_mul (ψ := fun _ ↦ (1 : ℝ)) (M_ψ := 1) zero_le_one
      hb_cont.aestronglyMeasurable hd_cont.aestronglyMeasurable hbM_nn hb_abs hd_nn hdM_le hu
      aestronglyMeasurable_const (fun _ ↦ by norm_num) ht_pos).1.congr
      (Eventually.of_forall fun x ↦ one_mul _)
  change (∫ x, b x / d x * (fitness b d 1 x (ρ t) * u t x)) -
      ((2 / 3 * ρ t + 1 / 2) * (∫ x, fitness b d 1 x (ρ t) * u t x) * ρ t +
        lyapunovP (ρ t) * ∫ x, fitness b d 1 x (ρ t) * u t x) = _
  have hid_deriv : ((2 / 3 * ρ t + 1 / 2) * (∫ x, fitness b d 1 x (ρ t) * u t x) * ρ t +
        lyapunovP (ρ t) * ∫ x, fitness b d 1 x (ρ t) * u t x) =
      ∫ x, lyapunovQ (ρ t) * (fitness b d 1 x (ρ t) * u t x) := by
    rw [integral_const_mul, ← lyapunovP_identity (ρ t)]; ring
  rw [hid_deriv, ← integral_sub hd1_int (hint2.const_mul (lyapunovQ (ρ t)))]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have h1r : 1 + ρ t ≠ 0 := by linarith [hρ_lo t ht_pos.le, hρ_m_pos]
  have hmul := one_add_mul_fitness_unit (hd_ne x) h1r (b := b)
  have hid : b x / d x * (fitness b d 1 x (ρ t) * u t x) -
      lyapunovQ (ρ t) * (fitness b d 1 x (ρ t) * u t x) =
      (b x / d x - lyapunovQ (ρ t)) * (fitness b d 1 x (ρ t) * u t x) := by ring
  rw [hid, show b x / d x - lyapunovQ (ρ t) =
      ((1 + ρ t) / d x) * fitness b d 1 x (ρ t) by
    rw [lyapunovQ_def, div_mul_eq_mul_div, eq_div_iff (hd_ne x), hmul]; ring]
  ring

private lemma lyapunovFirst_tendsto_and_integrableOn {b d : ℝ → ℝ}
    {b_m b_M d_m d_M ρ_m ρ_M : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (hρ_m_pos : 0 < ρ_m) (hρ_bnd : ∀ t ≥ 0, ρ_m ≤ totalMass u t ∧ totalMass u t ≤ ρ_M) :
    ∃ L : ℝ,
      Tendsto (fun t ↦ ∫ x, (b x / d x - lyapunovP (totalMass u t)) * u t x) atTop (𝓝 L) ∧
        IntegrableOn (fun t ↦ ∫ x, (fitness b d 1 x (totalMass u t)) ^ 2 * u t x)
          (Ioi 0) volume := by
  obtain ⟨hb_abs, hbM_nn, hd_nn, hd_ne, hdM_le, hbd_cont, hbd_bdd⟩ :=
    assume1_ratio_props hb_cont hd_cont hbm hb_lower hb_upper hdm hd_lower hd_upper
  have hρM_nn : 0 ≤ ρ_M := hρ_m_pos.le.trans ((hρ_bnd 0 le_rfl).1.trans (hρ_bnd 0 le_rfl).2)
  set ρ := totalMass u
  set V : ℝ → ℝ := fun t ↦ ∫ x, (b x / d x - lyapunovP (ρ t)) * u t x
  set V' : ℝ → ℝ := fun t ↦ ∫ x, ((1 + ρ t) / d x) * (fitness b d 1 x (ρ t)) ^ 2 * u t x
  set I : ℝ → ℝ := fun t ↦ ∫ x, (fitness b d 1 x (ρ t)) ^ 2 * u t x
  obtain ⟨hV_cont, hV_deriv⟩ := lyapunovFirst_hasDerivAt hu hb_cont hd_cont hbm hb_lower hb_upper
    hdm hd_lower hd_upper hρ_m_pos fun t ht ↦ (hρ_bnd t ht).1
  have hV'_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ V' t := fun t ht ↦ integral_nonneg fun x ↦
    mul_nonneg (mul_nonneg (div_nonneg (by linarith [(hρ_bnd t ht.le).1]) (hd_nn x))
      (sq_nonneg _)) (hu.nonneg ht.le x)
  have hmono : MonotoneOn V (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hV_cont
      (fun t ht ↦ (hV_deriv t (by simpa only [interior_Ici] using ht)).hasDerivWithinAt)
      (fun t ht ↦ hV'_nn t (by simpa only [interior_Ici] using ht))
  have hbdd : BddAbove (V '' Ici 0) := by
    refine ⟨(b_M / d_m) * ρ_M, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    have hP_nn : 0 ≤ lyapunovP (ρ t) := by
      rw [lyapunovP_def]; nlinarith [(hρ_bnd t ht).1, hρ_m_pos]
    have hintL : Integrable (fun x ↦ (b x / d x - lyapunovP (ρ t)) * u t x) volume :=
      integrable_mul_sol hu (hbd_cont.sub continuous_const).aestronglyMeasurable
        (fun x ↦ (abs_sub _ _).trans (add_le_add (hbd_bdd x) le_rfl)) ht
    have hle := integral_mono hintL ((hu.integrable ht).const_mul (b_M / d_m)) fun x ↦
      mul_le_mul_of_nonneg_right
        (by linarith [(le_abs_self (b x / d x)).trans (hbd_bdd x)]) (hu.nonneg ht x)
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (hρ_bnd t ht).2 (div_nonneg hbM_nn hdm.le))
  set L := sSup (V '' Ici 0)
  have hL : Tendsto V atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (s := V '' Ici 0)
      ⟨V 0, ⟨0, self_mem_Ici, rfl⟩⟩ (sub_lt_self L hε)
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have h1 : V t₀ ≤ V t := hmono ht₀ (ht₀.trans ht) ht
    have h2 : V t ≤ L := le_csSup hbdd ⟨t, ht₀.trans ht, rfl⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hV'_int : IntegrableOn V' (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hV_cont 0 self_mem_Ici) hV_deriv hV'_nn hL
  have hI_cont := continuousOn_dissipation hu hb_cont hd_cont hbm hb_lower hb_upper hdm hd_lower
    hd_upper hρ_m_pos fun t ht ↦ (hρ_bnd t ht).1
  have hI_int : IntegrableOn I (Ioi 0) volume := by
    refine (hV'_int.const_mul (d_M / (1 + ρ_m))).mono'
      ((hI_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_nn : 0 ≤ t := ht.le
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x ↦
      mul_nonneg (sq_nonneg _) (hu.nonneg ht_nn x))]
    obtain ⟨hfit_cont, hfit_bdd⟩ := fit_bdd_of_bounds hb_cont hd_cont hb_abs hd_nn hdM_le
      (totalMass_nonneg (hu.nonneg ht_nn)) (hρ_bnd t ht_nn).2
    have hI_mem : Integrable (fun x ↦ fitness b d 1 x (ρ t) ^ 2 * u t x) volume :=
      integrable_mul_sol hu (hfit_cont.pow 2).aestronglyMeasurable
        (fun x ↦ by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hfit_bdd x) 2) ht_nn
    have hV'_mem : Integrable (fun x ↦ ((1 + ρ t) / d x) * fitness b d 1 x (ρ t) ^ 2 * u t x)
        volume :=
      integrable_mul_sol hu
        (((continuous_const (y := 1 + ρ t)).div hd_cont hd_ne).mul
          (hfit_cont.pow 2)).aestronglyMeasurable
        (M_ψ := ((1 + ρ_M) / d_m) * (b_M + d_M * ρ_M) ^ 2) (fun x ↦ by
          rw [abs_mul, abs_div, abs_of_pos (by linarith [(hρ_bnd t ht_nn).1]),
            abs_of_pos (hdm.trans (hd_lower x)), abs_pow]
          exact mul_le_mul (div_le_div₀ (by linarith [hρM_nn]) (by linarith [(hρ_bnd t ht_nn).2])
            hdm (hd_lower x).le) (pow_le_pow_left₀ (abs_nonneg _) (hfit_bdd x) 2) (sq_nonneg _)
            (div_nonneg (by linarith [hρM_nn]) hdm.le)) ht_nn
    have hpt : ∀ x, fitness b d 1 x (ρ t) ^ 2 * u t x ≤
        (d_M / (1 + ρ_m)) * (((1 + ρ t) / d x) * fitness b d 1 x (ρ t) ^ 2 * u t x) := fun x ↦ by
      have h1 : 1 ≤ (d_M / (1 + ρ_m)) * ((1 + ρ t) / d x) := by
        have hpos : 0 < (1 + ρ_m) * d x := mul_pos (by linarith) (hdm.trans (hd_lower x))
        rw [div_mul_div_comm, mul_comm d_M, one_le_div hpos]
        exact mul_le_mul (by linarith [(hρ_bnd t ht_nn).1]) (hdM_le x) (hd_nn x)
          (by linarith [(hρ_bnd t ht_nn).1, hρ_m_pos])
      calc fitness b d 1 x (ρ t) ^ 2 * u t x
          ≤ ((d_M / (1 + ρ_m)) * ((1 + ρ t) / d x)) * (fitness b d 1 x (ρ t) ^ 2 * u t x) :=
            le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (hu.nonneg ht_nn x)) h1
        _ = (d_M / (1 + ρ_m)) * (((1 + ρ t) / d x) * fitness b d 1 x (ρ t) ^ 2 * u t x) := by
            ring
    have hmono_int := integral_mono hI_mem (hV'_mem.const_mul (d_M / (1 + ρ_m))) hpt
    rwa [integral_const_mul] at hmono_int
  exact ⟨L, hL, hI_int⟩

private lemma lyapunovSecond_hasDerivAt {b d : ℝ → ℝ}
    {b_m b_M d_m d_M : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M) :
    ContinuousOn (fun t ↦ ∫ x, (b x / d x - lyapunovQ (totalMass u t)) ^ 2 * u t x) (Ici 0) ∧
      ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun s ↦ ∫ x, (b x / d x - lyapunovQ (totalMass u s)) ^ 2 * u s x)
          ((∫ x, (b x / d x - lyapunovQ (totalMass u t)) ^ 2 *
              (fitness b d 1 x (totalMass u t) * u t x)) -
            2 * (2 * totalMass u t + 1) * (∫ x, (b x / d x - lyapunovQ (totalMass u t)) * u t x) *
              (∫ x, fitness b d 1 x (totalMass u t) * u t x)) t := by
  obtain ⟨hb_abs, hbM_nn, hd_nn, _, hdM_le, hbd_cont, hbd_bdd⟩ :=
    assume1_ratio_props hb_cont hd_cont hbm hb_lower hb_upper hdm hd_lower hd_upper
  have hbd2_bdd : ∀ x, |(b x / d x) ^ 2| ≤ (b_M / d_m) ^ 2 := fun x ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd_bdd x) 2
  set ρ := totalMass u
  set L₂ : ℝ → ℝ := fun t ↦ ∫ x, (b x / d x - lyapunovQ (ρ t)) ^ 2 * u t x
  have hL₂_eq : ∀ t ≥ 0, L₂ t = (∫ x, (b x / d x) ^ 2 * u t x) -
      2 * lyapunovQ (ρ t) * (∫ x, (b x / d x) * u t x) + lyapunovQ (ρ t) ^ 2 * ρ t := by
    intro t ht
    have h1 : Integrable (fun x ↦ (b x / d x) ^ 2 * u t x) volume :=
      integrable_mul_sol hu (hbd_cont.pow 2).aestronglyMeasurable hbd2_bdd ht
    have h2 : Integrable (fun x ↦ (b x / d x) * u t x) volume :=
      integrable_mul_sol hu hbd_cont.aestronglyMeasurable hbd_bdd ht
    have hqm : lyapunovQ (ρ t) ^ 2 * ρ t = ∫ x, lyapunovQ (ρ t) ^ 2 * u t x := by
      dsimp only [ρ]; rw [integral_const_mul, totalMass_def]
    rw [hqm, ← integral_const_mul (2 * lyapunovQ (ρ t)),
      integral_sub_add_eq h1 (h2.const_mul (2 * lyapunovQ (ρ t)))
        ((hu.integrable ht).const_mul (lyapunovQ (ρ t) ^ 2))]
    dsimp [L₂]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hL₂_cont : ContinuousOn L₂ (Ici 0) := by
    refine ContinuousOn.congr ?_ fun t ht ↦ hL₂_eq t ht
    have h1 := continuousOn_integral_mul hu (hbd_cont.pow 2).aestronglyMeasurable hbd2_bdd
    have h2 := continuousOn_integral_mul hu hbd_cont.aestronglyMeasurable hbd_bdd
    have hQ_cont : ContinuousOn (fun t ↦ lyapunovQ (ρ t)) (Ici 0) := by
      have heq : (fun t ↦ lyapunovQ (ρ t)) = fun t ↦ ρ t ^ 2 + ρ t :=
        funext fun t ↦ lyapunovQ_def (ρ t)
      rw [heq]; exact (hu.continuousOn_totalMass.pow 2).add hu.continuousOn_totalMass
    exact (h1.sub ((continuousOn_const.mul hQ_cont).mul h2)).add
      ((hQ_cont.pow 2).mul hu.continuousOn_totalMass)
  refine ⟨hL₂_cont, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have ht_nn : 0 ≤ t := ht_pos.le
  have h1 := hasDerivAt_integral_mul zero_le_one hb_cont.aestronglyMeasurable
    hd_cont.aestronglyMeasurable hbM_nn hb_abs hd_nn hdM_le hu
    (hbd_cont.pow 2).aestronglyMeasurable hbd2_bdd ht_pos
  have h2 := hasDerivAt_integral_mul zero_le_one hb_cont.aestronglyMeasurable
    hd_cont.aestronglyMeasurable hbM_nn hb_abs hd_nn hdM_le hu
    hbd_cont.aestronglyMeasurable hbd_bdd ht_pos
  have hρ' := hasDerivAt_totalMass zero_le_one hb_cont.aestronglyMeasurable
    hd_cont.aestronglyMeasurable hbM_nn hb_abs hd_nn hdM_le hu ht_pos
  have hQ := (hasDerivAt_lyapunovQ (ρ t)).comp t hρ'
  have hcomb := (h1.2.sub ((hQ.const_mul 2).mul h2.2)).add ((hQ.pow 2).mul hρ')
  dsimp only [Function.comp_apply, Pi.pow_apply] at hcomb
  have hcongr : L₂ =ᶠ[𝓝 t] fun s ↦ (∫ x, (b x / d x) ^ 2 * u s x) -
      2 * lyapunovQ (ρ s) * (∫ x, (b x / d x) * u s x) + lyapunovQ (ρ s) ^ 2 * ρ s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using hL₂_eq s hs.le
  refine (hcomb.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hint3 : Integrable (fun x ↦ fitness b d 1 x (ρ t) * u t x) volume :=
    (hasDerivAt_integral_mul (ψ := fun _ ↦ (1 : ℝ)) (M_ψ := 1) zero_le_one
      hb_cont.aestronglyMeasurable hd_cont.aestronglyMeasurable hbM_nn hb_abs hd_nn hdM_le hu
      aestronglyMeasurable_const (fun _ ↦ by norm_num) ht_pos).1.congr
      (Eventually.of_forall fun x ↦ one_mul _)
  have hint_bd := integrable_mul_sol hu hbd_cont.aestronglyMeasurable hbd_bdd ht_nn
  have h1' : Integrable (fun x ↦ (b x / d x) ^ 2 * (fitness b d 1 x (ρ t) * u t x)) volume := h1.1
  have h2' : Integrable (fun x ↦ (b x / d x) * (fitness b d 1 x (ρ t) * u t x)) volume := h2.1
  change (∫ x, (b x / d x) ^ 2 * (fitness b d 1 x (ρ t) * u t x)) -
      (2 * ((2 * ρ t + 1) * ∫ x, fitness b d 1 x (ρ t) * u t x) * (∫ x, (b x / d x) * u t x) +
        2 * lyapunovQ (ρ t) * (∫ x, (b x / d x) * (fitness b d 1 x (ρ t) * u t x))) +
      ((2 : ℝ) * lyapunovQ (ρ t) ^ (2 - 1) *
          ((2 * ρ t + 1) * ∫ x, fitness b d 1 x (ρ t) * u t x) * ρ t +
        lyapunovQ (ρ t) ^ 2 * ∫ x, fitness b d 1 x (ρ t) * u t x) = _
  have hpart1 : (∫ x, (b x / d x) ^ 2 * (fitness b d 1 x (ρ t) * u t x)) -
      2 * lyapunovQ (ρ t) * (∫ x, (b x / d x) * (fitness b d 1 x (ρ t) * u t x)) +
      lyapunovQ (ρ t) ^ 2 * (∫ x, fitness b d 1 x (ρ t) * u t x) =
      ∫ x, (b x / d x - lyapunovQ (ρ t)) ^ 2 * (fitness b d 1 x (ρ t) * u t x) := by
    rw [← integral_const_mul (2 * lyapunovQ (ρ t)), ← integral_const_mul (lyapunovQ (ρ t) ^ 2),
      integral_sub_add_eq h1' (h2'.const_mul (2 * lyapunovQ (ρ t)))
        (hint3.const_mul (lyapunovQ (ρ t) ^ 2))]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hpart2 : 2 * ((2 * ρ t + 1) * ∫ x, fitness b d 1 x (ρ t) * u t x) *
        (∫ x, (b x / d x) * u t x) -
      ((2 : ℝ) * lyapunovQ (ρ t) ^ (2 - 1) *
          ((2 * ρ t + 1) * ∫ x, fitness b d 1 x (ρ t) * u t x)) * ρ t =
      2 * (2 * ρ t + 1) * (∫ x, (b x / d x - lyapunovQ (ρ t)) * u t x) *
        (∫ x, fitness b d 1 x (ρ t) * u t x) := by
    have hpow1 : lyapunovQ (ρ t) ^ (2 - 1) = lyapunovQ (ρ t) := by norm_num
    have hdiff : (∫ x, (b x / d x) * u t x) - lyapunovQ (ρ t) * ρ t =
        ∫ x, (b x / d x - lyapunovQ (ρ t)) * u t x := by
      have hqm : lyapunovQ (ρ t) * ρ t = ∫ x, lyapunovQ (ρ t) * u t x := by
        dsimp only [ρ]; rw [integral_const_mul, totalMass_def]
      rw [hqm, ← integral_sub hint_bd ((hu.integrable ht_nn).const_mul (lyapunovQ (ρ t)))]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rw [hpow1]
    calc 2 * ((2 * ρ t + 1) * ∫ x, fitness b d 1 x (ρ t) * u t x) *
            (∫ x, (b x / d x) * u t x) -
          (2 * lyapunovQ (ρ t) * ((2 * ρ t + 1) * ∫ x, fitness b d 1 x (ρ t) * u t x)) * ρ t
        = 2 * (2 * ρ t + 1) * ((∫ x, (b x / d x) * u t x) - lyapunovQ (ρ t) * ρ t) *
            (∫ x, fitness b d 1 x (ρ t) * u t x) := by ring
      _ = 2 * (2 * ρ t + 1) * (∫ x, (b x / d x - lyapunovQ (ρ t)) * u t x) *
            (∫ x, fitness b d 1 x (ρ t) * u t x) := by rw [hdiff]
  linarith [hpart1, hpart2]

private lemma continuousOn_lyapunovSecond_deriv {b d : ℝ → ℝ}
    {b_m b_M d_m d_M ρ_M : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (hρ_hi : ∀ t ≥ 0, totalMass u t ≤ ρ_M) :
    ContinuousOn (fun t ↦
      (∫ x, (b x / d x - lyapunovQ (totalMass u t)) ^ 2 *
          (fitness b d 1 x (totalMass u t) * u t x)) -
        2 * (2 * totalMass u t + 1) * (∫ x, (b x / d x - lyapunovQ (totalMass u t)) * u t x) *
          (∫ x, fitness b d 1 x (totalMass u t) * u t x)) (Ici 0) := by
  obtain ⟨hb_abs, hbM_nn, hd_nn, _, hdM_le, hbd_cont, hbd_bdd⟩ :=
    assume1_ratio_props hb_cont hd_cont hbm hb_lower hb_upper hdm hd_lower hd_upper
  have hbd2_bdd : ∀ x, |(b x / d x) ^ 2| ≤ (b_M / d_m) ^ 2 := fun x ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd_bdd x) 2
  set ρ := totalMass u
  have hf2 := continuousOn_fitness_mul_sol hu hb_cont hd_cont hb_abs hd_nn hdM_le
    (hbd_cont.pow 2) hbd2_bdd
  have hf1 := continuousOn_fitness_mul_sol hu hb_cont hd_cont hb_abs hd_nn hdM_le
    hbd_cont hbd_bdd
  have hf0 := continuousOn_fitness_mul_sol hu hb_cont hd_cont hb_abs hd_nn hdM_le
    (continuous_const (y := (1 : ℝ))) (M_ψ := 1) fun _ ↦ by norm_num
  have hbd_int := continuousOn_integral_mul hu hbd_cont.aestronglyMeasurable hbd_bdd
  have hQ_cont : ContinuousOn (fun t ↦ lyapunovQ (ρ t)) (Ici 0) := by
    have heq : (fun t ↦ lyapunovQ (ρ t)) = fun t ↦ ρ t ^ 2 + ρ t :=
      funext fun t ↦ lyapunovQ_def (ρ t)
    rw [heq]; exact (hu.continuousOn_totalMass.pow 2).add hu.continuousOn_totalMass
  have heq : EqOn (fun t ↦
      (∫ x, (b x / d x - lyapunovQ (ρ t)) ^ 2 * (fitness b d 1 x (ρ t) * u t x)) -
        2 * (2 * ρ t + 1) * (∫ x, (b x / d x - lyapunovQ (ρ t)) * u t x) *
          (∫ x, fitness b d 1 x (ρ t) * u t x))
      (fun t ↦ ((∫ x, (b x / d x) ^ 2 * (fitness b d 1 x (ρ t) * u t x)) -
          2 * lyapunovQ (ρ t) * (∫ x, (b x / d x) * (fitness b d 1 x (ρ t) * u t x)) +
          lyapunovQ (ρ t) ^ 2 * (∫ x, 1 * (fitness b d 1 x (ρ t) * u t x))) -
        2 * (2 * ρ t + 1) * ((∫ x, (b x / d x) * u t x) - lyapunovQ (ρ t) * ρ t) *
          (∫ x, 1 * (fitness b d 1 x (ρ t) * u t x))) (Ici 0) := by
    intro t ht
    dsimp only
    obtain ⟨hfit_cont, hfit_bdd⟩ := fit_bdd_of_bounds hb_cont hd_cont hb_abs hd_nn hdM_le
      (totalMass_nonneg (hu.nonneg ht)) (hρ_hi t ht)
    have hI1 : Integrable (fun x ↦ (b x / d x) ^ 2 * (fitness b d 1 x (ρ t) * u t x)) volume :=
      (integrable_mul_sol hu ((hbd_cont.pow 2).mul hfit_cont).aestronglyMeasurable
        (M_ψ := (b_M / d_m) ^ 2 * (b_M + d_M * ρ_M)) (fun x ↦ by
          dsimp only [Pi.mul_apply, Pi.pow_apply]
          rw [abs_mul]; exact mul_le_mul (hbd2_bdd x) (hfit_bdd x) (abs_nonneg _) (sq_nonneg _))
        ht).congr (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.mul_apply, Pi.pow_apply]; ring)
    have hI2 : Integrable (fun x ↦ (b x / d x) * (fitness b d 1 x (ρ t) * u t x)) volume :=
      (integrable_mul_sol hu (hbd_cont.mul hfit_cont).aestronglyMeasurable
        (M_ψ := (b_M / d_m) * (b_M + d_M * ρ_M)) (fun x ↦ by
          dsimp only [Pi.mul_apply]
          rw [abs_mul]; exact mul_le_mul (hbd_bdd x) (hfit_bdd x) (abs_nonneg _)
            (div_nonneg hbM_nn hdm.le)) ht).congr (Eventually.of_forall fun x ↦ by
              dsimp only [Pi.mul_apply]; ring)
    have hI3 : Integrable (fun x ↦ 1 * (fitness b d 1 x (ρ t) * u t x)) volume :=
      (integrable_mul_sol hu hfit_cont.aestronglyMeasurable hfit_bdd ht).congr
        (Eventually.of_forall fun x ↦ by ring)
    have hbd_mem := integrable_mul_sol hu hbd_cont.aestronglyMeasurable hbd_bdd ht
    have heq1 : (∫ x, (b x / d x) ^ 2 * (fitness b d 1 x (ρ t) * u t x)) -
          2 * lyapunovQ (ρ t) * (∫ x, (b x / d x) * (fitness b d 1 x (ρ t) * u t x)) +
          lyapunovQ (ρ t) ^ 2 * (∫ x, 1 * (fitness b d 1 x (ρ t) * u t x)) =
        ∫ x, (b x / d x - lyapunovQ (ρ t)) ^ 2 * (fitness b d 1 x (ρ t) * u t x) := by
      rw [← integral_const_mul (2 * lyapunovQ (ρ t)), ← integral_const_mul (lyapunovQ (ρ t) ^ 2),
        integral_sub_add_eq hI1 (hI2.const_mul (2 * lyapunovQ (ρ t)))
          (hI3.const_mul (lyapunovQ (ρ t) ^ 2))]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have heq2 : (∫ x, (b x / d x) * u t x) - lyapunovQ (ρ t) * ρ t =
        ∫ x, (b x / d x - lyapunovQ (ρ t)) * u t x := by
      have hqm : lyapunovQ (ρ t) * ρ t = ∫ x, lyapunovQ (ρ t) * u t x := by
        dsimp only [ρ]; rw [integral_const_mul, totalMass_def]
      rw [hqm, ← integral_sub hbd_mem ((hu.integrable ht).const_mul (lyapunovQ (ρ t)))]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have heq3 : ∫ x, 1 * (fitness b d 1 x (ρ t) * u t x) =
        ∫ x, fitness b d 1 x (ρ t) * u t x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ one_mul _)
    rw [heq1, heq2, heq3]
  refine ContinuousOn.congr ?_ heq
  exact ((hf2.sub ((continuousOn_const.mul hQ_cont).mul hf1)).add
    ((hQ_cont.pow 2).mul hf0)).sub
    (((continuousOn_const.mul ((continuousOn_const.mul hu.continuousOn_totalMass).add
      continuousOn_const)).mul (hbd_int.sub (hQ_cont.mul hu.continuousOn_totalMass))).mul hf0)

private lemma lyapunovSecond_deriv_norm_le {b d : ℝ → ℝ}
    {b_m b_M d_m d_M ρ_m ρ_M t : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (hρ_m_pos : 0 < ρ_m) (ht_nn : 0 ≤ t)
    (ht_lo : ρ_m ≤ totalMass u t) (ht_hi : totalMass u t ≤ ρ_M) :
    ‖(∫ x, (b x / d x - lyapunovQ (totalMass u t)) ^ 2 *
          (fitness b d 1 x (totalMass u t) * u t x)) -
        2 * (2 * totalMass u t + 1) * (∫ x, (b x / d x - lyapunovQ (totalMass u t)) * u t x) *
          (∫ x, fitness b d 1 x (totalMass u t) * u t x)‖ ≤
      (((1 + ρ_M) / d_m) ^ 2 * (b_M + d_M * ρ_M) +
        2 * (2 * ρ_M + 1) * ((1 + ρ_M) / d_m) * ρ_M) *
        ∫ x, (fitness b d 1 x (totalMass u t)) ^ 2 * u t x := by
  obtain ⟨hb_abs, hbM_nn, hd_nn, hd_ne, hdM_le, hbd_cont, hbd_bdd⟩ :=
    assume1_ratio_props hb_cont hd_cont hbm hb_lower hb_upper hdm hd_lower hd_upper
  set ρ := totalMass u
  set I := ∫ x, fitness b d 1 x (ρ t) ^ 2 * u t x
  set C₁ := ((1 + ρ_M) / d_m) ^ 2 * (b_M + d_M * ρ_M)
  set C₂ := 2 * (2 * ρ_M + 1) * ((1 + ρ_M) / d_m) * ρ_M
  have h1r : 1 + ρ t ≠ 0 := by linarith [ht_lo, hρ_m_pos]
  have hρM_nn : 0 ≤ ρ_M := hρ_m_pos.le.trans (ht_lo.trans ht_hi)
  have hdiv_nn : 0 ≤ (1 + ρ_M) / d_m := div_nonneg (by linarith [hρM_nn]) hdm.le
  have hfitB_nn : 0 ≤ b_M + d_M * ρ_M :=
    add_nonneg hbM_nn (mul_nonneg ((hd_nn 0).trans (hdM_le 0)) hρM_nn)
  obtain ⟨hfit_cont, hfit_bdd⟩ := fit_bdd_of_bounds hb_cont hd_cont hb_abs hd_nn hdM_le
    (totalMass_nonneg (hu.nonneg ht_nn)) ht_hi
  have h_abs_int : Integrable (fun x ↦ |fitness b d 1 x (ρ t)| * u t x) volume :=
    integrable_mul_sol hu hfit_cont.abs.aestronglyMeasurable
      (fun x ↦ by rw [abs_abs]; exact hfit_bdd x) ht_nn
  have hI_mem : Integrable (fun x ↦ fitness b d 1 x (ρ t) ^ 2 * u t x) volume :=
    integrable_mul_sol hu (hfit_cont.pow 2).aestronglyMeasurable
      (fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hfit_bdd x) 2) ht_nn
  have h_prod_int : Integrable
      (fun x ↦ (b x / d x - lyapunovQ (ρ t)) ^ 2 * (fitness b d 1 x (ρ t) * u t x)) volume :=
    (integrable_mul_sol hu
      (((hbd_cont.sub (continuous_const (y := lyapunovQ (ρ t)))).pow 2).mul
        hfit_cont).aestronglyMeasurable
      (M_ψ := (b_M / d_m + |lyapunovQ (ρ t)|) ^ 2 * (b_M + d_M * ρ_M))
      (fun x ↦ by
        dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
        rw [abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
          (add_le_add (hbd_bdd x) le_rfl)) 2) (hfit_bdd x) (abs_nonneg _) (sq_nonneg _))
      ht_nn).congr (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]; ring)
  have hsub_id : ∀ x, b x / d x - lyapunovQ (ρ t) = ((1 + ρ t) / d x) * fitness b d 1 x (ρ t) :=
    fun x ↦ by
      have hmul := one_add_mul_fitness_unit (hd_ne x) h1r (b := b) (r := ρ t)
      rw [lyapunovQ_def, div_mul_eq_mul_div, eq_div_iff (hd_ne x), hmul]; ring
  have hT1 : |∫ x, (b x / d x - lyapunovQ (ρ t)) ^ 2 * (fitness b d 1 x (ρ t) * u t x)| ≤
      C₁ * I := by
    have hnorm : |∫ x, (b x / d x - lyapunovQ (ρ t)) ^ 2 * (fitness b d 1 x (ρ t) * u t x)| ≤
        ∫ x, |(b x / d x - lyapunovQ (ρ t)) ^ 2 * (fitness b d 1 x (ρ t) * u t x)| := by
      simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    refine hnorm.trans ((integral_mono h_prod_int.abs (hI_mem.const_mul C₁) fun x ↦ ?_).trans_eq
      (integral_const_mul _ _))
    dsimp only
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (hu.nonneg ht_nn x), hsub_id x, abs_mul,
      mul_pow, abs_of_nonneg (div_nonneg (by linarith [ht_lo, hρ_m_pos]) (hd_nn x))]
    have hsq : ((1 + ρ t) / d x) ^ 2 ≤ ((1 + ρ_M) / d_m) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (by linarith [ht_lo, hρ_m_pos]) (hd_nn x))
        (div_le_div₀ (by linarith [hρM_nn]) (by linarith [ht_hi]) hdm (hd_lower x).le) 2
    calc ((1 + ρ t) / d x) ^ 2 * |fitness b d 1 x (ρ t)| ^ 2 *
          (|fitness b d 1 x (ρ t)| * u t x)
        = ((1 + ρ t) / d x) ^ 2 * |fitness b d 1 x (ρ t)| *
            (fitness b d 1 x (ρ t) ^ 2 * u t x) := by rw [sq_abs]; ring
      _ ≤ C₁ * (fitness b d 1 x (ρ t) ^ 2 * u t x) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hsq (hfit_bdd x) (abs_nonneg _) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) (hu.nonneg ht_nn x))
  have hCS : (∫ x, |fitness b d 1 x (ρ t)| * u t x) ^ 2 ≤ ρ_M * I := by
    have h1 := cauchy_schwarz_weight (w := u t) (f := fun x ↦ |fitness b d 1 x (ρ t)|)
      (g := fun _ ↦ 1) (hu.nonneg ht_nn)
      (hI_mem.congr (Eventually.of_forall fun x ↦ by dsimp only; rw [sq_abs]))
      (h_abs_int.congr (Eventually.of_forall fun x ↦ by dsimp only; rw [mul_one]))
      ((hu.integrable ht_nn).congr (Eventually.of_forall fun x ↦ by simp))
    have heq1 : ∫ x, |fitness b d 1 x (ρ t)| * 1 * u t x =
        ∫ x, |fitness b d 1 x (ρ t)| * u t x := by simp
    have heq2 : ∫ x, |fitness b d 1 x (ρ t)| ^ 2 * u t x = I := by simp only [I, sq_abs]
    have heq3 : ∫ x, (1 : ℝ) ^ 2 * u t x = ρ t := by
      simp only [one_pow, one_mul]; exact (totalMass_def u t).symm
    rw [heq1, heq2, heq3] at h1
    have hI_nn : 0 ≤ I := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hu.nonneg ht_nn x)
    exact (h1.trans (mul_le_mul_of_nonneg_left ht_hi hI_nn)).trans_eq (mul_comm I ρ_M)
  have hT2a : |∫ x, (b x / d x - lyapunovQ (ρ t)) * u t x| ≤
      ((1 + ρ_M) / d_m) * ∫ x, |fitness b d 1 x (ρ t)| * u t x := by
    have hint_diff : Integrable (fun x ↦ (b x / d x - lyapunovQ (ρ t)) * u t x) volume :=
      integrable_mul_sol hu
        (hbd_cont.sub (continuous_const (y := lyapunovQ (ρ t)))).aestronglyMeasurable
        (fun x ↦ (abs_sub _ _).trans (add_le_add (hbd_bdd x) le_rfl)) ht_nn
    have hnorm : |∫ x, (b x / d x - lyapunovQ (ρ t)) * u t x| ≤
        ∫ x, |(b x / d x - lyapunovQ (ρ t)) * u t x| := by
      simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    refine hnorm.trans ((integral_mono hint_diff.abs (h_abs_int.const_mul _) fun x ↦ ?_).trans_eq
      (integral_const_mul _ _))
    dsimp only
    rw [hsub_id x, abs_mul, abs_mul, abs_of_nonneg (hu.nonneg ht_nn x),
      abs_of_nonneg (div_nonneg (by linarith [ht_lo, hρ_m_pos]) (hd_nn x)), mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (hu.nonneg ht_nn x))
    exact div_le_div₀ (by linarith [hρM_nn]) (by linarith [ht_hi]) hdm (hd_lower x).le
  have hT2b : |∫ x, fitness b d 1 x (ρ t) * u t x| ≤ ∫ x, |fitness b d 1 x (ρ t)| * u t x := by
    have hint_f := integrable_mul_sol hu hfit_cont.aestronglyMeasurable hfit_bdd ht_nn
    have hnorm : |∫ x, fitness b d 1 x (ρ t) * u t x| ≤
        ∫ x, |fitness b d 1 x (ρ t) * u t x| := by
      simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    refine hnorm.trans (integral_mono hint_f.abs h_abs_int fun x ↦ ?_)
    dsimp only; rw [abs_mul, abs_of_nonneg (hu.nonneg ht_nn x)]
  have hT2 : |2 * (2 * ρ t + 1) * (∫ x, (b x / d x - lyapunovQ (ρ t)) * u t x) *
      (∫ x, fitness b d 1 x (ρ t) * u t x)| ≤ C₂ * I := by
    have h2ρ_pos : 0 ≤ 2 * ρ t + 1 := by linarith [ht_lo, hρ_m_pos]
    have h2ρ_le : 2 * ρ t + 1 ≤ 2 * ρ_M + 1 := by linarith [ht_hi]
    have hint_nn : 0 ≤ ∫ x, |fitness b d 1 x (ρ t)| * u t x :=
      integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hu.nonneg ht_nn x)
    have h2M_nn : 0 ≤ 2 * (2 * ρ_M + 1) := by linarith [hρM_nn]
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two h2ρ_pos)]
    calc 2 * (2 * ρ t + 1) * |∫ x, (b x / d x - lyapunovQ (ρ t)) * u t x| *
          |∫ x, fitness b d 1 x (ρ t) * u t x|
        ≤ 2 * (2 * ρ_M + 1) * (((1 + ρ_M) / d_m) * ∫ x, |fitness b d 1 x (ρ t)| * u t x) *
            (∫ x, |fitness b d 1 x (ρ t)| * u t x) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2ρ_le zero_le_two) hT2a
            (abs_nonneg _) h2M_nn) hT2b (abs_nonneg _)
            (mul_nonneg h2M_nn (mul_nonneg hdiv_nn hint_nn))
      _ = 2 * (2 * ρ_M + 1) * ((1 + ρ_M) / d_m) *
            (∫ x, |fitness b d 1 x (ρ t)| * u t x) ^ 2 := by ring
      _ ≤ 2 * (2 * ρ_M + 1) * ((1 + ρ_M) / d_m) * (ρ_M * I) :=
          mul_le_mul_of_nonneg_left hCS (mul_nonneg h2M_nn hdiv_nn)
      _ = C₂ * I := by ring
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans ((add_le_add hT1 hT2).trans_eq (by ring))

private lemma tendsto_lyapunovSecond_zero {b d : ℝ → ℝ}
    {b_m b_M d_m d_M ρ_m ρ_M : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (hρ_m_pos : 0 < ρ_m) (hρ_bnd : ∀ t ≥ 0, ρ_m ≤ totalMass u t ∧ totalMass u t ≤ ρ_M)
    (hI_int : IntegrableOn (fun t ↦ ∫ x, (fitness b d 1 x (totalMass u t)) ^ 2 * u t x)
      (Ioi 0) volume) :
    Tendsto (fun t ↦ ∫ x, (b x / d x - lyapunovQ (totalMass u t)) ^ 2 * u t x) atTop (𝓝 0) := by
  obtain ⟨hb_abs, _, hd_nn, hd_ne, hdM_le, hbd_cont, hbd_bdd⟩ :=
    assume1_ratio_props hb_cont hd_cont hbm hb_lower hb_upper hdm hd_lower hd_upper
  have hρM_nn : 0 ≤ ρ_M := hρ_m_pos.le.trans ((hρ_bnd 0 le_rfl).1.trans (hρ_bnd 0 le_rfl).2)
  set ρ := totalMass u
  set L₂ : ℝ → ℝ := fun t ↦ ∫ x, (b x / d x - lyapunovQ (ρ t)) ^ 2 * u t x
  obtain ⟨hL₂_cont, hL₂_deriv⟩ := lyapunovSecond_hasDerivAt hu hb_cont hd_cont hbm hb_lower hb_upper
    hdm hd_lower hd_upper
  have hL₂_int : IntegrableOn L₂ (Ioi 0) volume := by
    set C₀ := ((1 + ρ_M) / d_m) ^ 2
    refine (hI_int.const_mul C₀).mono'
      ((hL₂_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_nn : 0 ≤ t := ht.le
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x ↦
      mul_nonneg (sq_nonneg _) (hu.nonneg ht_nn x))]
    obtain ⟨hfit_cont, hfit_bdd⟩ := fit_bdd_of_bounds hb_cont hd_cont hb_abs hd_nn hdM_le
      (totalMass_nonneg (hu.nonneg ht_nn)) (hρ_bnd t ht_nn).2
    have hL₂_mem := integrable_ratio_sub_sq_sol hu hbd_cont hbd_bdd ht_nn (lyapunovQ (ρ t))
    have hI_mem : Integrable (fun x ↦ fitness b d 1 x (ρ t) ^ 2 * u t x) volume :=
      integrable_mul_sol hu (hfit_cont.pow 2).aestronglyMeasurable
        (fun x ↦ by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hfit_bdd x) 2) ht_nn
    have hmono := integral_mono hL₂_mem (hI_mem.const_mul C₀) fun x ↦ by
      have hsub : b x / d x - lyapunovQ (ρ t) = ((1 + ρ t) / d x) * fitness b d 1 x (ρ t) := by
        have hmul := one_add_mul_fitness_unit (hd_ne x) (by linarith [(hρ_bnd t ht_nn).1, hρ_m_pos])
          (b := b) (r := ρ t)
        rw [lyapunovQ_def, div_mul_eq_mul_div, eq_div_iff (hd_ne x), hmul]; ring
      have hsq : ((1 + ρ t) / d x) ^ 2 ≤ C₀ :=
        pow_le_pow_left₀ (div_nonneg (by linarith [(hρ_bnd t ht_nn).1]) (hd_nn x))
          (div_le_div₀ (by linarith [hρM_nn]) (by linarith [(hρ_bnd t ht_nn).2]) hdm
            (hd_lower x).le) 2
      calc (b x / d x - lyapunovQ (ρ t)) ^ 2 * u t x
          = ((1 + ρ t) / d x) ^ 2 * (fitness b d 1 x (ρ t) ^ 2 * u t x) := by rw [hsub]; ring
        _ ≤ C₀ * (fitness b d 1 x (ρ t) ^ 2 * u t x) :=
            mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg _) (hu.nonneg ht_nn x))
    rwa [integral_const_mul] at hmono
  have hL₂'_cont := continuousOn_lyapunovSecond_deriv hu hb_cont hd_cont hbm hb_lower hb_upper
    hdm hd_lower hd_upper fun t ht ↦ (hρ_bnd t ht).2
  set C := ((1 + ρ_M) / d_m) ^ 2 * (b_M + d_M * ρ_M) +
    2 * (2 * ρ_M + 1) * ((1 + ρ_M) / d_m) * ρ_M
  set L₂' : ℝ → ℝ := fun t ↦
    (∫ x, (b x / d x - lyapunovQ (ρ t)) ^ 2 * (fitness b d 1 x (ρ t) * u t x)) -
      2 * (2 * ρ t + 1) * (∫ x, (b x / d x - lyapunovQ (ρ t)) * u t x) *
        (∫ x, fitness b d 1 x (ρ t) * u t x)
  have hL₂'_int : IntegrableOn L₂' (Ioi 0) volume :=
    (hI_int.const_mul C).mono'
      ((hL₂'_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact lyapunovSecond_deriv_norm_le hu hb_cont hd_cont hbm hb_lower hb_upper hdm hd_lower
        hd_upper hρ_m_pos ht.le (hρ_bnd t ht.le).1 (hρ_bnd t ht.le).2
  exact MeasureTheory.tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hL₂_deriv hL₂'_int hL₂_int

private lemma tendsto_l1_ratio_sub_of_l2 {b d : ℝ → ℝ} {b_M d_m ρ_m ρ_M : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hbd_cont : Continuous (fun x ↦ b x / d x)) (hbd_bdd : ∀ x, |b x / d x| ≤ b_M / d_m)
    (hρ_m_pos : 0 < ρ_m) (hρ_bnd : ∀ t ≥ 0, ρ_m ≤ totalMass u t ∧ totalMass u t ≤ ρ_M)
    (hL₂_tend : Tendsto (fun t ↦ ∫ x, (b x / d x - lyapunovQ (totalMass u t)) ^ 2 * u t x)
      atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∫ x, |b x / d x - lyapunovQ (totalMass u t)| * u t x) atTop (𝓝 0) := by
  have hρM_pos : 0 < ρ_M := hρ_m_pos.trans_le ((hρ_bnd 0 le_rfl).1.trans (hρ_bnd 0 le_rfl).2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t₀, ht₀⟩ := Metric.tendsto_atTop.mp hL₂_tend (ε ^ 2 / ρ_M) (by positivity)
  refine ⟨max t₀ 0, fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t := (le_max_right _ _).trans ht
  have hL2_lt : ∫ x, (b x / d x - lyapunovQ (totalMass u t)) ^ 2 * u t x < ε ^ 2 / ρ_M := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦
      mul_nonneg (sq_nonneg _) (hu.nonneg ht_nn x))] using ht₀ t ((le_max_left _ _).trans ht)
  have h1 := integrable_ratio_sub_abs_sol hu hbd_cont hbd_bdd ht_nn (lyapunovQ (totalMass u t))
  have h2 := integrable_ratio_sub_sq_sol hu hbd_cont hbd_bdd ht_nn (lyapunovQ (totalMass u t))
  have hcs := cauchy_schwarz_weight (w := u t)
    (f := fun x ↦ |b x / d x - lyapunovQ (totalMass u t)|) (g := fun _ ↦ 1) (hu.nonneg ht_nn)
    (h2.congr (Eventually.of_forall fun x ↦ by dsimp only; rw [sq_abs]))
    (h1.congr (Eventually.of_forall fun x ↦ by dsimp only; rw [mul_one]))
    ((hu.integrable ht_nn).congr (Eventually.of_forall fun x ↦ by simp))
  have heq1 : ∫ x, |b x / d x - lyapunovQ (totalMass u t)| * 1 * u t x =
      ∫ x, |b x / d x - lyapunovQ (totalMass u t)| * u t x := by simp
  have heq2 : ∫ x, |b x / d x - lyapunovQ (totalMass u t)| ^ 2 * u t x =
      ∫ x, (b x / d x - lyapunovQ (totalMass u t)) ^ 2 * u t x := by simp_rw [sq_abs]
  have heq3 : ∫ x, (1 : ℝ) ^ 2 * u t x = totalMass u t := by
    simp only [one_pow, one_mul]; exact (totalMass_def u t).symm
  rw [heq1, heq2, heq3] at hcs
  have hsq_lt : (∫ x, |b x / d x - lyapunovQ (totalMass u t)| * u t x) ^ 2 < ε ^ 2 := by
    calc (∫ x, |b x / d x - lyapunovQ (totalMass u t)| * u t x) ^ 2
        ≤ (∫ x, (b x / d x - lyapunovQ (totalMass u t)) ^ 2 * u t x) * totalMass u t := hcs
      _ ≤ (∫ x, (b x / d x - lyapunovQ (totalMass u t)) ^ 2 * u t x) * ρ_M :=
          mul_le_mul_of_nonneg_left (hρ_bnd t ht_nn).2
            (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hu.nonneg ht_nn x))
      _ < (ε ^ 2 / ρ_M) * ρ_M := mul_lt_mul_of_pos_right hL2_lt hρM_pos
      _ = ε ^ 2 := div_mul_cancel₀ _ hρM_pos.ne'
  have h_abs := lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦
    mul_nonneg (abs_nonneg _) (hu.nonneg ht_nn x))]

/-- **Existence of total mass limit and vanishing weighted ratio deviation** (`\label{eq23}`,
`\label{eq26}`): under positive bounded continuous `b, d` and uniform positive bounds
`ρ_m ≤ totalMass u t ≤ ρ_M`, there exists `ρ* ∈ [ρ_m, ρ_M]` with `totalMass u t → ρ*` and
`∫ x, |b x / d x - lyapunovQ ρ*| * u t x → 0` as `t → ∞`. -/
theorem exists_tendsto_totalMass {b d : ℝ → ℝ} {b_m b_M d_m d_M ρ_m ρ_M : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (hρ_m_pos : 0 < ρ_m) (hρ_bnd : ∀ t ≥ 0, ρ_m ≤ totalMass u t ∧ totalMass u t ≤ ρ_M) :
    ∃ ρ_star ∈ Icc ρ_m ρ_M, Tendsto (totalMass u) atTop (𝓝 ρ_star) ∧
      Tendsto (fun t ↦ ∫ x, |b x / d x - lyapunovQ ρ_star| * u t x) atTop (𝓝 0) := by
  obtain ⟨L, hL_tend, hI_int⟩ := lyapunovFirst_tendsto_and_integrableOn hu hb_cont hd_cont
    hbm hb_lower hb_upper hdm hd_lower hd_upper hρ_m_pos hρ_bnd
  have hL₂_tend := tendsto_lyapunovSecond_zero hu hb_cont hd_cont hbm hb_lower hb_upper
    hdm hd_lower hd_upper hρ_m_pos hρ_bnd hI_int
  obtain ⟨_, _, _, _, _, hbd_cont, hbd_bdd⟩ :=
    assume1_ratio_props hb_cont hd_cont hbm hb_lower hb_upper hdm hd_lower hd_upper
  have hL₁_zero := tendsto_l1_ratio_sub_of_l2 hu hbd_cont hbd_bdd hρ_m_pos hρ_bnd hL₂_tend
  have hQdiff_zero : Tendsto (fun t ↦ ∫ x, (b x / d x - lyapunovQ (totalMass u t)) * u t x)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hL₁_zero)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    have h1 : |∫ x, (b x / d x - lyapunovQ (totalMass u t)) * u t x| ≤
        ∫ x, |(b x / d x - lyapunovQ (totalMass u t)) * u t x| := by
      simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    refine h1.trans_eq (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    dsimp only; rw [abs_mul, abs_of_nonneg (hu.nonneg ht x)]
  have hPhi_tend : Tendsto (fun t ↦ lyapunovPhi (totalMass u t)) atTop (𝓝 L) := by
    have hdiff : Tendsto (fun t ↦
        (∫ x, (b x / d x - lyapunovP (totalMass u t)) * u t x) -
          (∫ x, (b x / d x - lyapunovQ (totalMass u t)) * u t x)) atTop (𝓝 L) := by
      simpa only [sub_zero] using hL_tend.sub hQdiff_zero
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h1 : Integrable (fun x ↦ (b x / d x - lyapunovP (totalMass u t)) * u t x) volume :=
      integrable_mul_sol hu
        (hbd_cont.sub (continuous_const (y := lyapunovP (totalMass u t)))).aestronglyMeasurable
        (fun x ↦ (abs_sub _ _).trans (add_le_add (hbd_bdd x) le_rfl)) ht
    have h2 : Integrable (fun x ↦ (b x / d x - lyapunovQ (totalMass u t)) * u t x) volume :=
      integrable_mul_sol hu
        (hbd_cont.sub (continuous_const (y := lyapunovQ (totalMass u t)))).aestronglyMeasurable
        (fun x ↦ (abs_sub _ _).trans (add_le_add (hbd_bdd x) le_rfl)) ht
    rw [← integral_sub h1 h2]
    have hid : ∫ x, ((b x / d x - lyapunovP (totalMass u t)) * u t x -
          (b x / d x - lyapunovQ (totalMass u t)) * u t x) =
        ∫ x, (lyapunovQ (totalMass u t) - lyapunovP (totalMass u t)) * u t x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rw [hid, integral_const_mul, ← totalMass_def, mul_comm, ← lyapunovPhi_def]
  have hρ_cauchy : CauchySeq (totalMass u) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨t₀, ht₀⟩ := Metric.tendsto_atTop.mp hPhi_tend ((ρ_m * ε) / 2) (by positivity)
    refine ⟨max t₀ 0, fun s hs t ht ↦ ?_⟩
    have hs_nn : 0 ≤ s := (le_max_right _ _).trans hs
    have ht_nn : 0 ≤ t := (le_max_right _ _).trans ht
    have hmul := mul_abs_sub_le_abs_lyapunovPhi_sub hρ_m_pos.le
      (hρ_bnd s hs_nn).1 (hρ_bnd t ht_nn).1
    have hs_dist := ht₀ s ((le_max_left _ _).trans hs)
    have ht_dist := ht₀ t ((le_max_left _ _).trans ht)
    rw [Real.dist_eq] at hs_dist ht_dist ⊢
    have htri : |lyapunovPhi (totalMass u s) - lyapunovPhi (totalMass u t)| < ρ_m * ε :=
      (abs_sub_le _ L _).trans_lt (by rw [abs_sub_comm L]; linarith)
    exact lt_of_mul_lt_mul_left (hmul.trans_lt htri) hρ_m_pos.le
  obtain ⟨ρ_star, hρ_tend⟩ := cauchySeq_tendsto_of_complete hρ_cauchy
  have hρ_mem : ρ_star ∈ Icc ρ_m ρ_M :=
    ⟨ge_of_tendsto hρ_tend (Eventually.mono (eventually_ge_atTop 0) fun t ht ↦ (hρ_bnd t ht).1),
      le_of_tendsto hρ_tend (Eventually.mono (eventually_ge_atTop 0) fun t ht ↦ (hρ_bnd t ht).2)⟩
  have hQ_cont : Continuous lyapunovQ := by
    have heq : lyapunovQ = fun r ↦ r ^ 2 + r := funext lyapunovQ_def
    rw [heq]; exact (continuous_pow 2).add continuous_id
  have hQ_zero : Tendsto (fun t ↦ |lyapunovQ (totalMass u t) - lyapunovQ ρ_star| * ρ_M)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ |lyapunovQ (totalMass u t) - lyapunovQ ρ_star| * ρ_M)
        atTop (𝓝 (|lyapunovQ ρ_star - lyapunovQ ρ_star| * ρ_M)) :=
      (((hQ_cont.continuousAt.tendsto.comp hρ_tend).sub tendsto_const_nhds).abs).mul_const ρ_M
    simpa only [sub_self, abs_zero, zero_mul] using hlim
  have h_star_zero : Tendsto (fun t ↦ ∫ x, |b x / d x - lyapunovQ ρ_star| * u t x)
      atTop (𝓝 0) := by
    have hsum : Tendsto (fun t ↦ (∫ x, |b x / d x - lyapunovQ (totalMass u t)| * u t x) +
        |lyapunovQ (totalMass u t) - lyapunovQ ρ_star| * ρ_M) atTop (𝓝 0) := by
      simpa only [add_zero] using hL₁_zero.add hQ_zero
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x ↦
      mul_nonneg (abs_nonneg _) (hu.nonneg ht x))]
    have h0 := integrable_ratio_sub_abs_sol hu hbd_cont hbd_bdd ht (lyapunovQ ρ_star)
    have h1 := integrable_ratio_sub_abs_sol hu hbd_cont hbd_bdd ht (lyapunovQ (totalMass u t))
    have h2 : Integrable (fun x ↦ |lyapunovQ (totalMass u t) - lyapunovQ ρ_star| * u t x) volume :=
      (hu.integrable ht).const_mul _
    have hmono := integral_mono h0 (h1.add h2) fun x ↦ by
      have htri : |b x / d x - lyapunovQ ρ_star| ≤
          |b x / d x - lyapunovQ (totalMass u t)| +
            |lyapunovQ (totalMass u t) - lyapunovQ ρ_star| :=
        abs_sub_le _ _ _
      calc |b x / d x - lyapunovQ ρ_star| * u t x
          ≤ (|b x / d x - lyapunovQ (totalMass u t)| +
              |lyapunovQ (totalMass u t) - lyapunovQ ρ_star|) * u t x :=
            mul_le_mul_of_nonneg_right htri (hu.nonneg ht x)
        _ = |b x / d x - lyapunovQ (totalMass u t)| * u t x +
              |lyapunovQ (totalMass u t) - lyapunovQ ρ_star| * u t x := by ring
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add h1 h2, integral_const_mul, ← totalMass_def] at hmono
    exact hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hρ_bnd t ht).2 (abs_nonneg _)))
  exact ⟨ρ_star, hρ_mem, hρ_tend, h_star_zero⟩

end LyapunovConvergence

end Papers.arxiv_2407_00354
