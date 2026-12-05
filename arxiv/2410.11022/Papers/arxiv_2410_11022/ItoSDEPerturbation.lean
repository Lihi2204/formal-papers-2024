module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harley Wiltzer, Marc G. Bellemare, David
   Meger, Patrick Shafto, Yash Jhaveri, "Action Gaps and Advantages in Continuous-Time
   Distributional Reinforcement Learning", arXiv:2410.11022 (v1),
   https://arxiv.org/abs/2410.11022. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11022.ItoSDEMomentBounds
public import Papers.arxiv_2410_11022.ItoSDESolution
public import Papers.arxiv_2410_11022.ItoSDEUniqueness
public import Papers.arxiv_2410_11022.Setting

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Policy Perturbation Moment Estimates (Lemmas B.2–B.3 and Eq. `(B.5)`)

This module formalizes the `2q`-moment and `p`-moment policy perturbation Grönwall bounds comparing
an `(h, a)`-persistent modified policy `persistentMod π h a t` with its underlying policy `π`
from Appendix B.1 of Wiltzer, Bellemare, Meger, Shafto, and Jhaveri, *Action Gaps and Advantages
in Continuous-Time Distributional Reinforcement Learning* (`arXiv:2410.11022v1`), under standard
Lean axioms:

1. **Short-time policy perturbation bound (Lemma B.2)**: `shorttimeGronwallConst`,
   `lintegral_enorm_persistentMod_sub_policy_rpow_le_short`, and
   `integral_norm_persistentMod_sub_policy_rpow_le_short`.
2. **Long-time policy perturbation bound (Lemma B.3) and unbounded-`h` counterexample**:
   `longtimeGronwallConst`, `lintegral_enorm_persistentMod_sub_policy_rpow_le_long`,
   `integral_norm_persistentMod_sub_policy_rpow_le_long`, `longtimeGronwallUniformConst`,
   `integral_norm_persistentMod_sub_policy_rpow_le_long_of_le`, and the deterministic ODE
   counterexample `not_literal_longtimeGronwall_unbounded_h` showing the necessity of bounding `h`
   or retaining the `h`-exponential factor when `T = ∞`.
3. **All-time `L^p` bound (Eq. `(B.5)`) and `h ↓ 0` convergence**: `memLp_persistentMod_sub_policy`,
   `alltimeGronwallConst`, `integral_norm_persistentMod_sub_policy_rpow_le_Icc`, and
   `tendsto_integral_norm_persistentMod_sub_policy_rpow_zero`.

## Main declarations

* `Papers.«arxiv-2410.11022».shorttimeGronwallConst`,
  `Papers.«arxiv-2410.11022».lintegral_enorm_persistentMod_sub_policy_rpow_le_short`,
  `Papers.«arxiv-2410.11022».integral_norm_persistentMod_sub_policy_rpow_le_short`.
* `Papers.«arxiv-2410.11022».longtimeGronwallConst`,
  `Papers.«arxiv-2410.11022».lintegral_enorm_persistentMod_sub_policy_rpow_le_long`,
  `Papers.«arxiv-2410.11022».integral_norm_persistentMod_sub_policy_rpow_le_long`,
  `Papers.«arxiv-2410.11022».longtimeGronwallUniformConst`,
  `Papers.«arxiv-2410.11022».integral_norm_persistentMod_sub_policy_rpow_le_long_of_le`,
  `Papers.«arxiv-2410.11022».not_literal_longtimeGronwall_unbounded_h`.
* `Papers.«arxiv-2410.11022».memLp_persistentMod_sub_policy`,
  `Papers.«arxiv-2410.11022».alltimeGronwallConst`,
  `Papers.«arxiv-2410.11022».integral_norm_persistentMod_sub_policy_rpow_le_Icc`,
  `Papers.«arxiv-2410.11022».tendsto_integral_norm_persistentMod_sub_policy_rpow_zero`.

## Source correspondence

* `sections/appendix/proofs.tex`: `\label{lem:shorttimeGronwall}`
  (lines 57–91), `\label{lem:longtimeGronwall}` (lines 93–118), state `L^p` convergence (lines
  120–124), and `\label{eqn:alltimeGronwallsummary}` (lines 181–186).

## Formalization notes

* In `sections/appendix/proofs.tex:93-101`
  (`\label{lem:longtimeGronwall}`), the stated right-hand side omits the exponential factor
  `exp(C * (h ^ q + 1) * h ^ q)` coming from Lemma B.2 at `t + h`, which cannot be absorbed
  into a constant independent of `h` when `T = ∞` (`not_literal_longtimeGronwall_unbounded_h`). It
  holds both with the explicit `h`-exponential factor (`longtimeGronwallConst`) and literally when
  `h ≤ H` (`longtimeGronwallUniformConst`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_11022

/-! ### 1. Short-Time Policy Perturbation Bound (Lemma B.2) -/

section ShortTimePerturbation

/-- Positive Grönwall constant for the short-time `2q`-moment perturbation bound
(`lem:shorttimeGronwall`) depending on state dimension `n`, moment half-order `q`, `C₁`, and
`C₂`. -/
def shorttimeGronwallConst (n : ℕ) (q C₁ C₂ : ℝ) : ℝ :=
  diffGronwallConst n q * (2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q) +
    2 * actionGronwallConst n q * C₁ ^ (2 * q) +
    diffGronwallConst n q * C₂ ^ (2 * q)

/-- Definitional expansion of `shorttimeGronwallConst`. -/
theorem shorttimeGronwallConst_def (n : ℕ) (q C₁ C₂ : ℝ) :
    shorttimeGronwallConst n q C₁ C₂ =
      diffGronwallConst n q * (2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q) +
        2 * actionGronwallConst n q * C₁ ^ (2 * q) +
        diffGronwallConst n q * C₂ ^ (2 * q) := by rfl

/-- `shorttimeGronwallConst n q C₁ C₂` is strictly positive whenever `q ≥ 1` and `C₁, C₂ > 0`. -/
theorem shorttimeGronwallConst_pos {n : ℕ} {q C₁ C₂ : ℝ} (hq : 1 ≤ q) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) : 0 < shorttimeGronwallConst n q C₁ C₂ := by
  rw [shorttimeGronwallConst_def]
  have hd : 0 < diffGronwallConst n q := diffGronwallConst_pos hq
  have ha : 0 < actionGronwallConst n q := actionGronwallConst_pos hq
  positivity

private lemma one_add_mul_exp_le_exp_two_mul {z : ℝ} (hz : 0 ≤ z) :
    1 + z * Real.exp z ≤ Real.exp (2 * z) := by
  have h1 : (1 : ℝ) ≤ Real.exp z := Real.one_le_exp hz
  have h2 : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  calc
    1 + z * Real.exp z ≤ Real.exp z + z * Real.exp z := add_le_add h1 le_rfl
    _ = (1 + z) * Real.exp z := by ring
    _ ≤ Real.exp z * Real.exp z := mul_le_mul_of_nonneg_right h2 (Real.exp_pos z).le
    _ = Real.exp (2 * z) := by rw [← Real.exp_add, two_mul]

private lemma rpow_two_mul_sub_one_add_mul' {Δ q : ℝ} (hΔ : 0 ≤ Δ) (hq : 1 ≤ q) :
    (Δ ^ (2 * q - 1) + Δ ^ (q - 1)) * Δ = (Δ ^ q + 1) * Δ ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · rw [mul_zero, Real.zero_rpow hq0.ne', mul_zero]
  · have h1 : Δ ^ (2 * q - 1) * Δ = Δ ^ (2 * q) := by
      rw [← Real.rpow_add_one hΔ_pos.ne', sub_add_cancel]
    have h2 : Δ ^ (q - 1) * Δ = Δ ^ q := by
      rw [← Real.rpow_add_one hΔ_pos.ne', sub_add_cancel]
    have h3 : Δ ^ (2 * q) = Δ ^ q * Δ ^ q := by
      rw [← Real.rpow_add hΔ_pos]; ring_nf
    rw [add_mul, h1, h2, h3]; ring

/-- **Lemma B.2 (`ℝ≥0∞` form)**: under `IsActionItoRegular b σ C₁`, `IsPolicy π`, and
`IsAveragedItoRegular b σ π C₂`, any strong solutions `X_mod` and `X_pi` starting at `(t, x)`
satisfy the short-time `2q`-moment Grönwall bound for all `q ≥ 1` and `s ≥ t`. -/
theorem lintegral_enorm_persistentMod_sub_policy_rpow_le_short
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t h : ℝ} {x : EuclideanSpace ℝ (Fin n)} {a : A}
    {X_mod X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) X_mod)
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    {q s : ℝ} (hq : 1 ≤ q) (hts : t ≤ s) :
    ∫⁻ ω, ‖X_mod s ω - X_pi s ω‖ₑ ^ (2 * q) ∂P ≤
      ENNReal.ofReal (shorttimeGronwallConst n q C₁ C₂ * (1 + ‖x‖) ^ (2 * q) *
        ((s - t) ^ q + 1) * (s - t) ^ q *
        Real.exp (shorttimeGronwallConst n q C₁ C₂ * ((s - t) ^ q + 1) * (s - t) ^ q)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hC₁ : 0 < C₁ := (isActionItoRegular_iff.mp hreg).1
  have havg' := isAveragedItoRegular_iff.mp havg
  have hC₂ : 0 < C₂ := havg'.1
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have h2q0 : 0 < 2 * q := by positivity
  have h2q1 : 1 ≤ 2 * q := by linarith
  have hM₀ : ∫⁻ ω, ‖X_mod t ω - X_pi t ω‖ₑ ^ (2 * q) ∂P ≤ ENNReal.ofReal 0 := by
    have hzero : (fun ω ↦ ‖X_mod t ω - X_pi t ω‖ₑ ^ (2 * q)) =ᵐ[P] 0 := by
      filter_upwards [hX_mod.init_ae_eq, hX_pi.init_ae_eq] with ω hm hp
      simp [hm, hp, hq0]
    rw [lintegral_congr_ae hzero]
    simp
  let F : ℝ → Ω → ℝ≥0∞ := fun u ω ↦
    ENNReal.ofReal (2 * C₁) * (ENNReal.ofReal (1 + ‖x‖) + ‖X_mod (max t u) ω - x‖ₑ)
  have hF_meas : Measurable (Function.uncurry F) := by
    have hm : Measurable (fun p : ℝ × Ω ↦ ‖X_mod (max t p.1) p.2 - x‖ₑ) :=
      (hX_mod.measurable_uncurry_max.sub measurable_const).eNorm
    exact measurable_const.mul (measurable_const.add hm)
  have hF_bdd : ∀ u ∈ Set.Ioc t s, ∀ ω,
      ‖avgDrift b (persistentMod π h a t) u (X_mod u ω) -
          avgDrift b π u (X_mod u ω)‖ₑ ≤ F u ω ∧
        ‖avgDiffusion σ (persistentMod π h a t) u (X_mod u ω) -
          avgDiffusion σ π u (X_mod u ω)‖ₑ ≤ F u ω := fun u hu ω ↦ by
    have h1y : 1 + ‖X_mod u ω‖ ≤ (1 + ‖x‖) + ‖X_mod (max t u) ω - x‖ := by
      have htri : ‖X_mod u ω‖ ≤ ‖x‖ + ‖X_mod (max t u) ω - x‖ := by
        calc
          ‖X_mod u ω‖ = ‖x + (X_mod u ω - x)‖ := by rw [add_sub_cancel]
          _ ≤ ‖x‖ + ‖X_mod u ω - x‖ := norm_add_le _ _
          _ = ‖x‖ + ‖X_mod (max t u) ω - x‖ := by rw [max_eq_right hu.1.le]
      linarith
    have hπm : IsPolicy (persistentMod π h a t) := hπ.persistentMod h a t
    have hb_norm : ‖avgDrift b (persistentMod π h a t) u (X_mod u ω) -
        avgDrift b π u (X_mod u ω)‖ ≤ 2 * C₁ * ((1 + ‖x‖) + ‖X_mod (max t u) ω - x‖) := by
      calc
        ‖avgDrift b (persistentMod π h a t) u (X_mod u ω) - avgDrift b π u (X_mod u ω)‖
          ≤ ‖avgDrift b (persistentMod π h a t) u (X_mod u ω)‖ +
              ‖avgDrift b π u (X_mod u ω)‖ := norm_sub_le _ _
        _ ≤ C₁ * (1 + ‖X_mod u ω‖) + C₁ * (1 + ‖X_mod u ω‖) :=
            add_le_add (hreg.norm_avgDrift_le hπm u _) (hreg.norm_avgDrift_le hπ u _)
        _ = 2 * C₁ * (1 + ‖X_mod u ω‖) := by ring
        _ ≤ 2 * C₁ * ((1 + ‖x‖) + ‖X_mod (max t u) ω - x‖) :=
            mul_le_mul_of_nonneg_left h1y (by positivity)
    have hσ_norm : ‖avgDiffusion σ (persistentMod π h a t) u (X_mod u ω) -
        avgDiffusion σ π u (X_mod u ω)‖ ≤ 2 * C₁ * ((1 + ‖x‖) + ‖X_mod (max t u) ω - x‖) := by
      calc
        ‖avgDiffusion σ (persistentMod π h a t) u (X_mod u ω) -
            avgDiffusion σ π u (X_mod u ω)‖
          ≤ ‖avgDiffusion σ (persistentMod π h a t) u (X_mod u ω)‖ +
              ‖avgDiffusion σ π u (X_mod u ω)‖ := norm_sub_le _ _
        _ ≤ C₁ * (1 + ‖X_mod u ω‖) + C₁ * (1 + ‖X_mod u ω‖) :=
            add_le_add (hreg.norm_avgDiffusion_le hπm u _) (hreg.norm_avgDiffusion_le hπ u _)
        _ = 2 * C₁ * (1 + ‖X_mod u ω‖) := by ring
        _ ≤ 2 * C₁ * ((1 + ‖x‖) + ‖X_mod (max t u) ω - x‖) :=
            mul_le_mul_of_nonneg_left h1y (by positivity)
    have hF_eq : F u ω = ENNReal.ofReal (2 * C₁ * ((1 + ‖x‖) + ‖X_mod (max t u) ω - x‖)) := by
      dsimp only [F]
      rw [← ofReal_norm, ← ENNReal.ofReal_add (by positivity) (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
    rw [hF_eq]
    refine ⟨?_, ?_⟩
    · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hb_norm
    · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hσ_norm
  let z_s : ℝ := actionGronwallConst n q * C₁ ^ (2 * q) * ((s - t) ^ q + 1) * (s - t) ^ q
  have hz_s : 0 ≤ z_s := mul_nonneg (mul_nonneg (mul_nonneg (actionGronwallConst_pos hq).le
    (by positivity)) (add_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hts) _) zero_le_one))
    (Real.rpow_nonneg (sub_nonneg.mpr hts) _)
  let M_F : ℝ := (s - t) * (2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
    Real.exp (2 * z_s)
  have hMF_nn : 0 ≤ M_F := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hts)
    (by positivity)) (by positivity)) (by positivity)) (Real.exp_pos _).le
  have hM_F : ∫⁻ u in Set.Ioc t s, (∫⁻ ω, F u ω ^ (2 * q) ∂P) ∂volume ≤ ENNReal.ofReal M_F := by
    have hinner : ∀ u ∈ Set.Ioc t s, ∫⁻ ω, F u ω ^ (2 * q) ∂P ≤
        ENNReal.ofReal ((2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
          Real.exp (2 * z_s)) := fun u hu ↦ by
      have hmom_u := lintegral_enorm_sub_init_rpow_le_of_linear_growth hB hc hX_mod hC₁
        (hreg.norm_avgDrift_le (hπ.persistentMod h a t))
        (hreg.norm_avgDiffusion_le (hπ.persistentMod h a t)) hq hu.1.le
      have hzu_le : actionGronwallConst n q * C₁ ^ (2 * q) * ((u - t) ^ q + 1) * (u - t) ^ q ≤
          z_s := by
        have hut : u - t ≤ s - t := sub_le_sub_right hu.2 t
        have hrp : (u - t) ^ q ≤ (s - t) ^ q :=
          Real.rpow_le_rpow (sub_nonneg.mpr hu.1.le) hut (by linarith)
        have ha : 0 ≤ actionGronwallConst n q := (actionGronwallConst_pos hq).le
        dsimp only [z_s]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hrp le_rfl) (by positivity)) hrp
          (Real.rpow_nonneg (sub_nonneg.mpr hu.1.le) _) (by positivity)
      have hmom_s : ∫⁻ ω, ‖X_mod u ω - x‖ₑ ^ (2 * q) ∂P ≤
          ENNReal.ofReal ((1 + ‖x‖) ^ (2 * q) * (z_s * Real.exp z_s)) := by
        refine hmom_u.trans (ENNReal.ofReal_le_ofReal ?_)
        have hexp : Real.exp (actionGronwallConst n q * C₁ ^ (2 * q) *
            ((u - t) ^ q + 1) * (u - t) ^ q) ≤ Real.exp z_s := Real.exp_le_exp.mpr hzu_le
        calc
          actionGronwallConst n q * C₁ ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
              ((u - t) ^ q + 1) * (u - t) ^ q *
              Real.exp (actionGronwallConst n q * C₁ ^ (2 * q) *
                ((u - t) ^ q + 1) * (u - t) ^ q)
            = (1 + ‖x‖) ^ (2 * q) *
                ((actionGronwallConst n q * C₁ ^ (2 * q) * ((u - t) ^ q + 1) * (u - t) ^ q) *
                  Real.exp (actionGronwallConst n q * C₁ ^ (2 * q) *
                    ((u - t) ^ q + 1) * (u - t) ^ q)) := by ring
          _ ≤ (1 + ‖x‖) ^ (2 * q) * (z_s * Real.exp z_s) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul hzu_le hexp (Real.exp_pos _).le hz_s)
                (by positivity)
      have hconst_pow :
          (ENNReal.ofReal (2 * C₁)) ^ (2 * q) * ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) =
            ENNReal.ofReal ((2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) h2q0.le,
          ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num) hC₁.le]
        congr 1
        have h4 : (2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (2 * q - 1) = (2 : ℝ) ^ (4 * q - 1) := by
          rw [← Real.rpow_add zero_lt_two]; ring_nf
        calc
          (2 : ℝ) ^ (2 * q) * C₁ ^ (2 * q) * (2 : ℝ) ^ (2 * q - 1)
            = ((2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (2 * q - 1)) * C₁ ^ (2 * q) := by ring
          _ = (2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q) := by rw [h4]
      have hpt : ∀ ω, F u ω ^ (2 * q) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q)) *
            (ENNReal.ofReal ((1 + ‖x‖) ^ (2 * q)) + ‖X_mod u ω - x‖ₑ ^ (2 * q)) := fun ω ↦ by
        dsimp only [F]
        rw [max_eq_right hu.1.le, ENNReal.mul_rpow_of_nonneg _ _ h2q0.le]
        have hrp1 : ENNReal.ofReal (1 + ‖x‖) ^ (2 * q) = ENNReal.ofReal ((1 + ‖x‖) ^ (2 * q)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) h2q0.le
        calc
          ENNReal.ofReal (2 * C₁) ^ (2 * q) *
              (ENNReal.ofReal (1 + ‖x‖) + ‖X_mod u ω - x‖ₑ) ^ (2 * q)
            ≤ ENNReal.ofReal (2 * C₁) ^ (2 * q) * (ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
                (ENNReal.ofReal (1 + ‖x‖) ^ (2 * q) + ‖X_mod u ω - x‖ₑ ^ (2 * q))) := by
              gcongr; exact ennreal_add_rpow_le _ _ h2q1
          _ = (ENNReal.ofReal (2 * C₁) ^ (2 * q) * ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1))) *
                (ENNReal.ofReal ((1 + ‖x‖) ^ (2 * q)) + ‖X_mod u ω - x‖ₑ ^ (2 * q)) := by
              rw [mul_assoc, hrp1]
          _ = _ := by rw [hconst_pow]
      have hmeas_u : Measurable (fun ω ↦ ‖X_mod u ω - x‖ₑ ^ (2 * q)) :=
        ((hX_mod.measurable_of_ge hu.1.le).sub measurable_const).eNorm.pow_const _
      calc
        ∫⁻ ω, F u ω ^ (2 * q) ∂P
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q)) *
              (ENNReal.ofReal ((1 + ‖x‖) ^ (2 * q)) + ∫⁻ ω, ‖X_mod u ω - x‖ₑ ^ (2 * q) ∂P) := by
            refine (lintegral_mono hpt).trans ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
              lintegral_const, measure_univ, mul_one]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q)) *
              (ENNReal.ofReal ((1 + ‖x‖) ^ (2 * q)) +
                ENNReal.ofReal ((1 + ‖x‖) ^ (2 * q) * (z_s * Real.exp z_s))) := by gcongr
        _ = ENNReal.ofReal ((2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q) *
              ((1 + ‖x‖) ^ (2 * q) * (1 + z_s * Real.exp z_s))) := by
            rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity)
              (mul_nonneg hz_s (Real.exp_pos _).le)), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
              Real.exp (2 * z_s)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc
              (2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q) *
                  ((1 + ‖x‖) ^ (2 * q) * (1 + z_s * Real.exp z_s))
                ≤ (2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q) *
                    ((1 + ‖x‖) ^ (2 * q) * Real.exp (2 * z_s)) := by
                  gcongr; exact one_add_mul_exp_le_exp_two_mul hz_s
              _ = (2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
                    Real.exp (2 * z_s) := by ring
    calc
      ∫⁻ u in Set.Ioc t s, (∫⁻ ω, F u ω ^ (2 * q) ∂P) ∂volume
        ≤ ∫⁻ _u in Set.Ioc t s,
            ENNReal.ofReal ((2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
              Real.exp (2 * z_s)) ∂volume :=
          setLIntegral_mono' measurableSet_Ioc hinner
      _ = ENNReal.ofReal M_F := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [M_F]; ring
  have hmain := lintegral_enorm_sde_diff_rpow_le hB hc le_rfl hts hX_mod hX_pi hC₂
    (fun _ _ y₁ y₂ ↦ havg'.2 _ y₁ y₂) hq le_rfl hMF_nn hM₀ hF_meas hF_bdd hM_F
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  let K_s := shorttimeGronwallConst n q C₁ C₂
  have hK_s : 0 < K_s := shorttimeGronwallConst_pos hq hC₁ hC₂
  have hdt : ((s - t) ^ (2 * q - 1) + (s - t) ^ (q - 1)) * (s - t) =
      ((s - t) ^ q + 1) * (s - t) ^ q := rpow_two_mul_sub_one_add_mul' (sub_nonneg.mpr hts) hq
  have hpre : diffGronwallConst n q * (2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q) ≤ K_s := by
    dsimp only [K_s]; rw [shorttimeGronwallConst_def]
    have := (actionGronwallConst_pos (n := n) hq).le
    have := (diffGronwallConst_pos (n := n) hq).le
    linarith [show 0 ≤ 2 * actionGronwallConst n q * C₁ ^ (2 * q) by positivity,
      show 0 ≤ diffGronwallConst n q * C₂ ^ (2 * q) by positivity]
  have hexp_coeff :
      2 * actionGronwallConst n q * C₁ ^ (2 * q) + diffGronwallConst n q * C₂ ^ (2 * q) ≤ K_s := by
    dsimp only [K_s]; rw [shorttimeGronwallConst_def]
    have h0 : 0 ≤ diffGronwallConst n q * (2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q) := by
      have := (diffGronwallConst_pos (n := n) hq).le; positivity
    linarith
  have hdt_nn : 0 ≤ ((s - t) ^ q + 1) * (s - t) ^ q :=
    mul_nonneg (add_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hts) _) zero_le_one)
      (Real.rpow_nonneg (sub_nonneg.mpr hts) _)
  calc
    (2 ^ (2 * q - 1) * 0 +
          diffGronwallConst n q * ((s - t) ^ (2 * q - 1) + (s - t) ^ (q - 1)) * M_F) *
        Real.exp (diffGronwallConst n q * C₂ ^ (2 * q) * ((s - t) ^ q + 1) * (s - t) ^ q)
      = (diffGronwallConst n q * (2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q)) * (1 + ‖x‖) ^ (2 * q) *
          (((s - t) ^ (2 * q - 1) + (s - t) ^ (q - 1)) * (s - t)) *
          (Real.exp (2 * z_s) *
            Real.exp (diffGronwallConst n q * C₂ ^ (2 * q) * ((s - t) ^ q + 1) * (s - t) ^ q)) := by
        dsimp only [M_F]; ring
    _ = (diffGronwallConst n q * (2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q)) * (1 + ‖x‖) ^ (2 * q) *
          ((s - t) ^ q + 1) * (s - t) ^ q *
          Real.exp ((2 * actionGronwallConst n q * C₁ ^ (2 * q) +
            diffGronwallConst n q * C₂ ^ (2 * q)) * ((s - t) ^ q + 1) * (s - t) ^ q) := by
        rw [hdt, ← Real.exp_add]; dsimp only [z_s]; ring_nf
    _ ≤ K_s * (1 + ‖x‖) ^ (2 * q) * ((s - t) ^ q + 1) * (s - t) ^ q *
          Real.exp (K_s * ((s - t) ^ q + 1) * (s - t) ^ q) := by
        refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpre (by positivity))
              (add_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hts) _) zero_le_one))
            (Real.rpow_nonneg (sub_nonneg.mpr hts) _)
        · rw [mul_assoc, mul_assoc K_s]
          exact mul_le_mul_of_nonneg_right hexp_coeff hdt_nn

/-- **Lemma B.2 (`lem:shorttimeGronwall`)**: Bochner integral `2q`-moment perturbation bound
comparing `X_mod s` and `X_pi s` for `q ≥ 1` and `s ≥ t`. -/
theorem integral_norm_persistentMod_sub_policy_rpow_le_short
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t h : ℝ} {x : EuclideanSpace ℝ (Fin n)} {a : A}
    {X_mod X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) X_mod)
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    {q s : ℝ} (hq : 1 ≤ q) (hts : t ≤ s) :
    ∫ ω, ‖X_mod s ω - X_pi s ω‖ ^ (2 * q) ∂P ≤
      shorttimeGronwallConst n q C₁ C₂ * (1 + ‖x‖) ^ (2 * q) *
        ((s - t) ^ q + 1) * (s - t) ^ q *
        Real.exp (shorttimeGronwallConst n q C₁ C₂ * ((s - t) ^ q + 1) * (s - t) ^ q) := by
  have hC₁ : 0 < C₁ := (isActionItoRegular_iff.mp hreg).1
  have hC₂ : 0 < C₂ := (isAveragedItoRegular_iff.mp havg).1
  have hRHS_nn : 0 ≤ shorttimeGronwallConst n q C₁ C₂ * (1 + ‖x‖) ^ (2 * q) *
      ((s - t) ^ q + 1) * (s - t) ^ q *
      Real.exp (shorttimeGronwallConst n q C₁ C₂ * ((s - t) ^ q + 1) * (s - t) ^ q) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (shorttimeGronwallConst_pos hq hC₁ hC₂).le (by positivity))
      (add_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hts) _) zero_le_one))
      (Real.rpow_nonneg (sub_nonneg.mpr hts) _)) (Real.exp_pos _).le
  refine (ENNReal.ofReal_le_ofReal_iff hRHS_nn).mp ?_
  refine (Real.ofReal_le_eNorm _).trans
    ((eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun ω ↦ ?_).trans
      (lintegral_enorm_persistentMod_sub_policy_rpow_le_short hB hc hreg hπ havg hX_mod hX_pi
        hq hts)))
  rw [Real.eNorm_eq_ofReal (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
    ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]

end ShortTimePerturbation

/-! ### 2. Long-Time Policy Perturbation Bound (Lemma B.3) & Unbounded-`h` Counterexample -/

section LongTimePerturbation

/-- Positive Grönwall constant for the long-time `2q`-moment perturbation bound
(`lem:longtimeGronwall`) with explicit `h`-exponential factor. -/
def longtimeGronwallConst (n : ℕ) (q C₁ C₂ : ℝ) : ℝ :=
  max ((2 : ℝ) ^ (2 * q - 1) * shorttimeGronwallConst n q C₁ C₂)
    (diffGronwallConst n q * C₂ ^ (2 * q))

/-- Definitional expansion of `longtimeGronwallConst`. -/
theorem longtimeGronwallConst_def (n : ℕ) (q C₁ C₂ : ℝ) :
    longtimeGronwallConst n q C₁ C₂ =
      max ((2 : ℝ) ^ (2 * q - 1) * shorttimeGronwallConst n q C₁ C₂)
        (diffGronwallConst n q * C₂ ^ (2 * q)) := by rfl

/-- `longtimeGronwallConst n q C₁ C₂` is strictly positive whenever `q ≥ 1` and `C₁, C₂ > 0`. -/
theorem longtimeGronwallConst_pos {n : ℕ} {q C₁ C₂ : ℝ} (hq : 1 ≤ q) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) : 0 < longtimeGronwallConst n q C₁ C₂ := by
  rw [longtimeGronwallConst_def]
  exact lt_max_of_lt_left (mul_pos (by positivity) (shorttimeGronwallConst_pos hq hC₁ hC₂))

/-- `h`-bounded Grönwall constant for the literal Lemma B.3 bound when `h ≤ H`. -/
def longtimeGronwallUniformConst (n : ℕ) (q C₁ C₂ H : ℝ) : ℝ :=
  max ((2 : ℝ) ^ (2 * q - 1) * shorttimeGronwallConst n q C₁ C₂ *
      Real.exp (shorttimeGronwallConst n q C₁ C₂ * (H ^ q + 1) * H ^ q))
    (diffGronwallConst n q * C₂ ^ (2 * q))

/-- Definitional expansion of `longtimeGronwallUniformConst`. -/
theorem longtimeGronwallUniformConst_def (n : ℕ) (q C₁ C₂ H : ℝ) :
    longtimeGronwallUniformConst n q C₁ C₂ H =
      max ((2 : ℝ) ^ (2 * q - 1) * shorttimeGronwallConst n q C₁ C₂ *
          Real.exp (shorttimeGronwallConst n q C₁ C₂ * (H ^ q + 1) * H ^ q))
        (diffGronwallConst n q * C₂ ^ (2 * q)) := by rfl

/-- `longtimeGronwallUniformConst n q C₁ C₂ H` is strictly positive whenever `q ≥ 1` and
`C₁, C₂ > 0`. -/
theorem longtimeGronwallUniformConst_pos {n : ℕ} {q C₁ C₂ H : ℝ} (hq : 1 ≤ q) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) : 0 < longtimeGronwallUniformConst n q C₁ C₂ H := by
  rw [longtimeGronwallUniformConst_def]
  exact lt_max_of_lt_left
    (mul_pos (mul_pos (by positivity) (shorttimeGronwallConst_pos hq hC₁ hC₂)) (Real.exp_pos _))

/-- **Lemma B.3 (`ℝ≥0∞` form)**: for all `h ≥ 0` and `s ≥ t + h`, bounds
`∫⁻ ω, ‖X_mod s ω - X_pi s ω‖ₑ ^ (2 * q) ∂P` with the explicit `h`-exponential factor from
Lemma B.2 at `t + h`. -/
theorem lintegral_enorm_persistentMod_sub_policy_rpow_le_long
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t h : ℝ} (hh : 0 ≤ h) {x : EuclideanSpace ℝ (Fin n)} {a : A}
    {X_mod X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) X_mod)
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    {q s : ℝ} (hq : 1 ≤ q) (hths : t + h ≤ s) :
    ∫⁻ ω, ‖X_mod s ω - X_pi s ω‖ₑ ^ (2 * q) ∂P ≤
      ENNReal.ofReal (longtimeGronwallConst n q C₁ C₂ * (1 + ‖x‖) ^ (2 * q) *
        (h ^ q + 1) * h ^ q *
        Real.exp (shorttimeGronwallConst n q C₁ C₂ * (h ^ q + 1) * h ^ q) *
        Real.exp (longtimeGronwallConst n q C₁ C₂ * ((s - t - h) ^ q + 1) *
          (s - t - h) ^ q)) := by
  have hC₁ : 0 < C₁ := (isActionItoRegular_iff.mp hreg).1
  have havg' := isAveragedItoRegular_iff.mp havg
  have hC₂ : 0 < C₂ := havg'.1
  have h2q0 : 0 < 2 * q := by positivity
  let K_s := shorttimeGronwallConst n q C₁ C₂
  let M₀ : ℝ := K_s * (1 + ‖x‖) ^ (2 * q) * (h ^ q + 1) * h ^ q *
    Real.exp (K_s * (h ^ q + 1) * h ^ q)
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (shorttimeGronwallConst_pos hq hC₁ hC₂).le (by positivity))
    (add_nonneg (Real.rpow_nonneg hh _) zero_le_one)) (Real.rpow_nonneg hh _))
    (Real.exp_pos _).le
  have hM₀ : ∫⁻ ω, ‖X_mod (t + h) ω - X_pi (t + h) ω‖ₑ ^ (2 * q) ∂P ≤ ENNReal.ofReal M₀ := by
    have hshort := lintegral_enorm_persistentMod_sub_policy_rpow_le_short hB hc hreg hπ havg hX_mod
      hX_pi hq (le_add_of_nonneg_right hh)
    simpa only [add_sub_cancel_left] using hshort
  have hbdd : ∀ u ∈ Set.Ioc (t + h) s, ∀ ω,
      ‖avgDrift b (persistentMod π h a t) u (X_mod u ω) -
          avgDrift b π u (X_mod u ω)‖ₑ ≤ (0 : ℝ≥0∞) ∧
        ‖avgDiffusion σ (persistentMod π h a t) u (X_mod u ω) -
          avgDiffusion σ π u (X_mod u ω)‖ₑ ≤ (0 : ℝ≥0∞) := fun u hu ω ↦ by
    have hnot : u ∉ Set.Ico t (t + h) := fun hm ↦ not_lt.mpr hm.2.le hu.1
    rw [avgDrift_persistentMod_of_notMem_Ico _ _ _ hnot,
      avgDiffusion_persistentMod_of_notMem_Ico _ _ _ hnot]
    simp
  have hmain := lintegral_enorm_sde_diff_rpow_le hB hc (le_add_of_nonneg_right hh) hths hX_mod hX_pi
    hC₂ (fun _ _ y₁ y₂ ↦ havg'.2 _ y₁ y₂) hq hM₀_nn le_rfl hM₀ (F := 0) measurable_const hbdd
    (by simp [h2q0])
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsub : s - (t + h) = s - t - h := by ring
  rw [hsub]
  have hdt_nn : 0 ≤ ((s - t - h) ^ q + 1) * (s - t - h) ^ q :=
    mul_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) zero_le_one)
      (Real.rpow_nonneg (by linarith) _)
  let K_l := longtimeGronwallConst n q C₁ C₂
  have hK_l_nn : 0 ≤ K_l := (longtimeGronwallConst_pos hq hC₁ hC₂).le
  have h1 : 2 ^ (2 * q - 1) * K_s ≤ K_l := le_max_left _ _
  have h2 : diffGronwallConst n q * C₂ ^ (2 * q) ≤ K_l := le_max_right _ _
  calc
    (2 ^ (2 * q - 1) * M₀ +
          diffGronwallConst n q * ((s - t - h) ^ (2 * q - 1) + (s - t - h) ^ (q - 1)) * 0) *
        Real.exp (diffGronwallConst n q * C₂ ^ (2 * q) * ((s - t - h) ^ q + 1) *
          (s - t - h) ^ q)
      = (2 ^ (2 * q - 1) * K_s) * (1 + ‖x‖) ^ (2 * q) * (h ^ q + 1) * h ^ q *
          Real.exp (K_s * (h ^ q + 1) * h ^ q) *
          Real.exp (diffGronwallConst n q * C₂ ^ (2 * q) * ((s - t - h) ^ q + 1) *
            (s - t - h) ^ q) := by
        dsimp only [M₀]; ring
    _ ≤ K_l * (1 + ‖x‖) ^ (2 * q) * (h ^ q + 1) * h ^ q *
          Real.exp (K_s * (h ^ q + 1) * h ^ q) *
          Real.exp (K_l * ((s - t - h) ^ q + 1) * (s - t - h) ^ q) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (by positivity))
              (add_nonneg (Real.rpow_nonneg hh _) zero_le_one))
            (Real.rpow_nonneg hh _))
          (Real.exp_pos _).le)
          (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK_l_nn (by positivity))
            (add_nonneg (Real.rpow_nonneg hh _) zero_le_one)) (Real.rpow_nonneg hh _))
            (Real.exp_pos _).le)
        rw [mul_assoc, mul_assoc K_l]
        exact mul_le_mul_of_nonneg_right h2 hdt_nn

/-- **Lemma B.3 (explicit `h`-exponential form)**: Bochner integral `2q`-moment bound for all
`q ≥ 1`, `h ≥ 0`, and `s ≥ t + h`. -/
theorem integral_norm_persistentMod_sub_policy_rpow_le_long
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t h : ℝ} (hh : 0 ≤ h) {x : EuclideanSpace ℝ (Fin n)} {a : A}
    {X_mod X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) X_mod)
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    {q s : ℝ} (hq : 1 ≤ q) (hths : t + h ≤ s) :
    ∫ ω, ‖X_mod s ω - X_pi s ω‖ ^ (2 * q) ∂P ≤
      longtimeGronwallConst n q C₁ C₂ * (1 + ‖x‖) ^ (2 * q) * (h ^ q + 1) * h ^ q *
        Real.exp (shorttimeGronwallConst n q C₁ C₂ * (h ^ q + 1) * h ^ q) *
        Real.exp (longtimeGronwallConst n q C₁ C₂ * ((s - t - h) ^ q + 1) *
          (s - t - h) ^ q) := by
  have hC₁ : 0 < C₁ := (isActionItoRegular_iff.mp hreg).1
  have hC₂ : 0 < C₂ := (isAveragedItoRegular_iff.mp havg).1
  have hRHS_nn : 0 ≤ longtimeGronwallConst n q C₁ C₂ * (1 + ‖x‖) ^ (2 * q) *
      (h ^ q + 1) * h ^ q *
      Real.exp (shorttimeGronwallConst n q C₁ C₂ * (h ^ q + 1) * h ^ q) *
      Real.exp (longtimeGronwallConst n q C₁ C₂ * ((s - t - h) ^ q + 1) * (s - t - h) ^ q) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (longtimeGronwallConst_pos hq hC₁ hC₂).le (by positivity))
      (add_nonneg (Real.rpow_nonneg hh _) zero_le_one))
      (Real.rpow_nonneg hh _)) (Real.exp_pos _).le) (Real.exp_pos _).le
  refine (ENNReal.ofReal_le_ofReal_iff hRHS_nn).mp ?_
  refine (Real.ofReal_le_eNorm _).trans
    ((eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun ω ↦ ?_).trans
      (lintegral_enorm_persistentMod_sub_policy_rpow_le_long hB hc hreg hπ havg hh hX_mod hX_pi
        hq hths)))
  rw [Real.eNorm_eq_ofReal (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
    ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]

/-- **Lemma B.3 (literal RHS for bounded `h ≤ H`)**: when `0 ≤ h ≤ H` and `s ≥ t + h`, recovers
the literal Lemma B.3 bound with `C = longtimeGronwallUniformConst n q C₁ C₂ H` independent of
`h` and `s`. -/
theorem integral_norm_persistentMod_sub_policy_rpow_le_long_of_le
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t h H : ℝ} (hh : 0 ≤ h) (hhH : h ≤ H) {x : EuclideanSpace ℝ (Fin n)} {a : A}
    {X_mod X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) X_mod)
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    {q s : ℝ} (hq : 1 ≤ q) (hths : t + h ≤ s) :
    ∫ ω, ‖X_mod s ω - X_pi s ω‖ ^ (2 * q) ∂P ≤
      longtimeGronwallUniformConst n q C₁ C₂ H * (1 + ‖x‖) ^ (2 * q) * (h ^ q + 1) * h ^ q *
        Real.exp (longtimeGronwallUniformConst n q C₁ C₂ H * ((s - t - h) ^ q + 1) *
          (s - t - h) ^ q) := by
  have hC₁ : 0 < C₁ := (isActionItoRegular_iff.mp hreg).1
  have hC₂ : 0 < C₂ := (isAveragedItoRegular_iff.mp havg).1
  have hRHS_nn : 0 ≤ longtimeGronwallUniformConst n q C₁ C₂ H * (1 + ‖x‖) ^ (2 * q) *
      (h ^ q + 1) * h ^ q *
      Real.exp (longtimeGronwallUniformConst n q C₁ C₂ H * ((s - t - h) ^ q + 1) *
        (s - t - h) ^ q) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (longtimeGronwallUniformConst_pos hq hC₁ hC₂).le (by positivity))
      (add_nonneg (Real.rpow_nonneg hh _) zero_le_one))
      (Real.rpow_nonneg hh _)) (Real.exp_pos _).le
  refine (ENNReal.ofReal_le_ofReal_iff hRHS_nn).mp ?_
  refine (Real.ofReal_le_eNorm _).trans
    ((eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun ω ↦ ?_).trans
      ((lintegral_enorm_persistentMod_sub_policy_rpow_le_long hB hc hreg hπ havg hh hX_mod hX_pi
        hq hths).trans (ENNReal.ofReal_le_ofReal ?_))))
  · rw [Real.eNorm_eq_ofReal (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
      ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
  · have hK_s := (shorttimeGronwallConst_pos (n := n) hq hC₁ hC₂).le
    have hK_l := (longtimeGronwallConst_pos (n := n) hq hC₁ hC₂).le
    have hK_u := (longtimeGronwallUniformConst_pos (n := n) (H := H) hq hC₁ hC₂).le
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    have hexp_h : Real.exp (shorttimeGronwallConst n q C₁ C₂ * (h ^ q + 1) * h ^ q) ≤
        Real.exp (shorttimeGronwallConst n q C₁ C₂ * (H ^ q + 1) * H ^ q) := by
      refine Real.exp_le_exp.mpr ?_
      have hrp : h ^ q ≤ H ^ q := Real.rpow_le_rpow hh hhH hq0.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hrp le_rfl) hK_s) hrp
        (Real.rpow_nonneg hh _) (mul_nonneg hK_s (add_nonneg (Real.rpow_nonneg (hh.trans hhH) _)
          zero_le_one))
    have hKl_le : longtimeGronwallConst n q C₁ C₂ ≤ longtimeGronwallUniformConst n q C₁ C₂ H := by
      rw [longtimeGronwallConst_def, longtimeGronwallUniformConst_def]
      refine max_le (le_max_of_le_left ?_) (le_max_right _ _)
      exact le_mul_of_one_le_right (mul_nonneg (by positivity) hK_s) (Real.one_le_exp
        (mul_nonneg (mul_nonneg hK_s (add_nonneg (Real.rpow_nonneg (hh.trans hhH) _)
          zero_le_one)) (Real.rpow_nonneg (hh.trans hhH) _)))
    have hpref : longtimeGronwallConst n q C₁ C₂ *
        Real.exp (shorttimeGronwallConst n q C₁ C₂ * (h ^ q + 1) * h ^ q) ≤
        longtimeGronwallUniformConst n q C₁ C₂ H := by
      rw [longtimeGronwallConst_def, max_mul_of_nonneg _ _ (Real.exp_pos _).le]
      refine max_le ?_ ?_
      · calc
          (2 : ℝ) ^ (2 * q - 1) * shorttimeGronwallConst n q C₁ C₂ *
              Real.exp (shorttimeGronwallConst n q C₁ C₂ * (h ^ q + 1) * h ^ q)
            ≤ (2 : ℝ) ^ (2 * q - 1) * shorttimeGronwallConst n q C₁ C₂ *
                Real.exp (shorttimeGronwallConst n q C₁ C₂ * (H ^ q + 1) * H ^ q) :=
              mul_le_mul_of_nonneg_left hexp_h (mul_nonneg (by positivity) hK_s)
          _ ≤ longtimeGronwallUniformConst n q C₁ C₂ H := le_max_left _ _
      · calc
          diffGronwallConst n q * C₂ ^ (2 * q) *
              Real.exp (shorttimeGronwallConst n q C₁ C₂ * (h ^ q + 1) * h ^ q)
            ≤ (2 : ℝ) ^ (2 * q - 1) * shorttimeGronwallConst n q C₁ C₂ *
                Real.exp (shorttimeGronwallConst n q C₁ C₂ * (H ^ q + 1) * H ^ q) := by
              refine mul_le_mul ?_ hexp_h (Real.exp_pos _).le (mul_nonneg (by positivity) hK_s)
              have h1 : 1 ≤ (2 : ℝ) ^ (2 * q - 1) :=
                Real.one_le_rpow one_le_two (by linarith)
              have h2 :
                  diffGronwallConst n q * C₂ ^ (2 * q) ≤ shorttimeGronwallConst n q C₁ C₂ := by
                rw [shorttimeGronwallConst_def]
                have := (diffGronwallConst_pos (n := n) hq).le
                have := (actionGronwallConst_pos (n := n) hq).le
                linarith [show 0 ≤ diffGronwallConst n q * (2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q)
                    by positivity,
                  show 0 ≤ 2 * actionGronwallConst n q * C₁ ^ (2 * q) by positivity]
              calc
                diffGronwallConst n q * C₂ ^ (2 * q)
                  ≤ 1 * shorttimeGronwallConst n q C₁ C₂ := by linarith
                _ ≤ (2 : ℝ) ^ (2 * q - 1) * shorttimeGronwallConst n q C₁ C₂ :=
                    mul_le_mul_of_nonneg_right h1 hK_s
          _ ≤ longtimeGronwallUniformConst n q C₁ C₂ H := le_max_left _ _
    have hdt_nn : 0 ≤ ((s - t - h) ^ q + 1) * (s - t - h) ^ q :=
      mul_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) zero_le_one)
        (Real.rpow_nonneg (by linarith) _)
    calc
      longtimeGronwallConst n q C₁ C₂ * (1 + ‖x‖) ^ (2 * q) * (h ^ q + 1) * h ^ q *
          Real.exp (shorttimeGronwallConst n q C₁ C₂ * (h ^ q + 1) * h ^ q) *
          Real.exp (longtimeGronwallConst n q C₁ C₂ * ((s - t - h) ^ q + 1) *
            (s - t - h) ^ q)
        = (longtimeGronwallConst n q C₁ C₂ *
              Real.exp (shorttimeGronwallConst n q C₁ C₂ * (h ^ q + 1) * h ^ q)) *
            (1 + ‖x‖) ^ (2 * q) * (h ^ q + 1) * h ^ q *
            Real.exp (longtimeGronwallConst n q C₁ C₂ * ((s - t - h) ^ q + 1) *
              (s - t - h) ^ q) := by ring
      _ ≤ longtimeGronwallUniformConst n q C₁ C₂ H * (1 + ‖x‖) ^ (2 * q) *
            (h ^ q + 1) * h ^ q *
            Real.exp (longtimeGronwallUniformConst n q C₁ C₂ H * ((s - t - h) ^ q + 1) *
              (s - t - h) ^ q) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpref (by positivity))
              (add_nonneg (Real.rpow_nonneg hh _) zero_le_one))
            (Real.rpow_nonneg hh _))
            (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
          rw [mul_assoc, mul_assoc (longtimeGronwallUniformConst n q C₁ C₂ H)]
          exact mul_le_mul_of_nonneg_right hKl_le hdt_nn

/-! #### Deterministic ODE Counterexample to Unbounded-`h` Literal Lemma B.3 -/

private def unboundedOdeDrift (_ : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    EuclideanSpace ℝ (Fin 1) :=
  if a = 0 then 0 else y + EuclideanSpace.single 0 1

private def unboundedOdePolicy : ℝ → EuclideanSpace ℝ (Fin 1) → Measure (Fin 2) :=
  fun _ _ ↦ Measure.dirac 0

private lemma isPolicy_unboundedOdePolicy : IsPolicy unboundedOdePolicy :=
  isPolicy_dirac 0

private lemma isActionItoRegular_unboundedOde :
    IsActionItoRegular unboundedOdeDrift (0 : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 →
      Matrix (Fin 1) (Fin 1) ℝ) 1 := by
  refine isActionItoRegular_iff.mpr ⟨zero_lt_one, fun _ x a ↦ ?_, fun _ x y a ↦ ?_⟩
  · dsimp only [unboundedOdeDrift]
    have he0 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.single, PiLp.norm_single]
    split_ifs
    · simp only [Pi.zero_apply, norm_zero, zero_add, one_mul]
      exact add_nonneg zero_le_one (norm_nonneg x)
    · simpa [one_mul] using (norm_add_le x _).trans_eq (by rw [he0, add_comm])
  · dsimp only [unboundedOdeDrift]
    split_ifs <;> simp

private lemma isAveragedItoRegular_unboundedOde :
    IsAveragedItoRegular unboundedOdeDrift (0 : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 →
      Matrix (Fin 1) (Fin 1) ℝ) unboundedOdePolicy 1 := by
  refine isAveragedItoRegular_iff.mpr ⟨zero_lt_one, fun t x y ↦ ?_⟩
  have hd : ∀ z, avgDrift unboundedOdeDrift unboundedOdePolicy t z = 0 := fun z ↦ by
    rw [avgDrift_def, show unboundedOdePolicy t z = Measure.dirac 0 from rfl, integral_dirac]
    simp [unboundedOdeDrift]
  have hs : ∀ z, avgDiffusion (0 : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 →
      Matrix (Fin 1) (Fin 1) ℝ) unboundedOdePolicy t z = 0 := fun z ↦ by
    rw [avgDiffusion_def, avgDiffCov_def]
    simp [actionDiffCov_def]
  simp [hd, hs]

private def unboundedOdeModSol (h : ℝ) (s : ℝ) (_ : MultiWienerSpace (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  (Real.exp (min (max 0 s) h) - 1) • EuclideanSpace.single 0 1

private lemma isStrongItoSDESolution_unboundedOdePolicy :
    IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) 0 0
      (avgDrift unboundedOdeDrift unboundedOdePolicy)
      (avgDiffusion (0 : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 →
        Matrix (Fin 1) (Fin 1) ℝ) unboundedOdePolicy)
      (fun _ _ ↦ 0) := by
  have hzero_d : ∀ t x, avgDrift unboundedOdeDrift unboundedOdePolicy t x = 0 := fun t x ↦ by
    rw [avgDrift_def, show unboundedOdePolicy t x = Measure.dirac 0 from rfl, integral_dirac]
    simp [unboundedOdeDrift]
  have hzero_s : ∀ t x, avgDiffusion (0 : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 →
      Matrix (Fin 1) (Fin 1) ℝ) unboundedOdePolicy t x = 0 := fun t x ↦ by
    rw [avgDiffusion_def, avgDiffCov_def]; simp [actionDiffCov_def]
  let Y₀ := constCoeffWienerProcess (n := 1) 0 0 0 0
  have hY₀ : IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1))
      0 0 0 0 Y₀ :=
    isStrongItoSDESolution_constCoeffWienerProcess le_rfl 0 0 0 (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hY₀_eq : Y₀ = fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) :=
    funext₂ fun s ω ↦ by ext i; simp [Y₀, constCoeffWienerProcess_apply]
  exact (hY₀_eq ▸ hY₀).congr_coeff (fun u _ _ ↦ hzero_d u _) (fun u _ _ ↦ hzero_s u _)

private lemma isStrongItoSDESolution_unboundedOdeMod {h : ℝ} (hh : 0 < h) :
    IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) 0 0
      (avgDrift unboundedOdeDrift (persistentMod unboundedOdePolicy h 1 0))
      (avgDiffusion (0 : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 →
        Matrix (Fin 1) (Fin 1) ℝ) (persistentMod unboundedOdePolicy h 1 0))
      (unboundedOdeModSol h) := by
  let hB := isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)
  let σ₀ : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let Y₀ : ℝ → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    constCoeffWienerProcess 0 0 0 0
  have hY₀ : IsStrongItoSDESolution hB 0 0 0 0 Y₀ :=
    isStrongItoSDESolution_constCoeffWienerProcess le_rfl 0 0 0 (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hs_zero : ∀ u y, avgDiffusion σ₀ (persistentMod unboundedOdePolicy h 1 0) u y = 0 :=
    fun u y ↦ by rw [avgDiffusion_def, avgDiffCov_def]; simp [actionDiffCov_def, σ₀]
  have hito_eq : itoDiffIntegrand 0
      (avgDiffusion σ₀ (persistentMod unboundedOdePolicy h 1 0)) (unboundedOdeModSol h) =
      itoDiffIntegrand 0 0 Y₀ := by
    ext i j u ω
    simp only [itoDiffIntegrand_apply, hs_zero]
    split_ifs <;> rfl
  have hY₀_zero : ∀ s ω, Y₀ s ω = 0 := fun s ω ↦ by
    ext i; simp [Y₀, constCoeffWienerProcess_apply]
  have hb_eq : ∀ u, 0 ≤ u → ∀ ω,
      avgDrift unboundedOdeDrift (persistentMod unboundedOdePolicy h 1 0) u
        (unboundedOdeModSol h u ω) =
        (if u < h then Real.exp u else 0) • e₀ := fun u hu ω ↦ by
    by_cases huh : u < h
    · have hmem : u ∈ Set.Ico (0 : ℝ) (0 + h) := ⟨hu, by linarith⟩
      rw [avgDrift_persistentMod_of_mem_Ico _ _ 1 hmem]
      simp only [huh, ↓reduceIte, unboundedOdeDrift, unboundedOdeModSol, e₀]
      have hne10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne10, ↓reduceIte, max_eq_right hu, min_eq_left huh.le]
      rw [sub_smul, one_smul, sub_add_cancel]
    · have hnot : u ∉ Set.Ico (0 : ℝ) (0 + h) := fun hm ↦ huh (by linarith [hm.2])
      rw [avgDrift_persistentMod_of_notMem_Ico _ _ 1 hnot,
        avgDrift_def, show unboundedOdePolicy u _ = Measure.dirac 0 from rfl, integral_dirac]
      simp [huh, unboundedOdeDrift]
  have hexp_piece : ∀ s ≥ (0 : ℝ), IntervalIntegrable
      (fun u ↦ (if u < h then Real.exp u else 0) • e₀) volume 0 s ∧
      ∫ u in (0 : ℝ)..s, (if u < h then Real.exp u else 0) • e₀ =
        (Real.exp (min s h) - 1) • e₀ := fun s hs ↦ by
    have hreal : IntervalIntegrable (fun u ↦ if u < h then Real.exp u else 0) volume 0 s ∧
        ∫ u in (0 : ℝ)..s, (if u < h then Real.exp u else 0) = Real.exp (min s h) - 1 := by
      by_cases hsh : s ≤ h
      · have hne : ∀ᵐ u ∂volume, u ≠ s := ae_iff.mpr (by simp)
        have hae : (fun u ↦ if u < h then Real.exp u else 0) =ᵐ[volume.restrict (Set.Ioc 0 s)]
            Real.exp := by
          rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [hne] with u hune hu
          simp [((lt_of_le_of_ne hu.2 hune).trans_le hsh)]
        have hae_u : (fun u ↦ if u < h then Real.exp u else 0) =ᵐ[volume.restrict (Set.uIoc 0 s)]
            Real.exp := by simpa only [Set.uIoc_of_le hs] using hae
        have hint : IntervalIntegrable (fun u ↦ if u < h then Real.exp u else 0) volume 0 s :=
          (Real.continuous_exp.intervalIntegrable 0 s).congr_ae hae_u.symm
        have heq : ∫ u in (0 : ℝ)..s, (if u < h then Real.exp u else 0) = Real.exp s - 1 := by
          rw [intervalIntegral.integral_of_le hs, integral_congr_ae hae,
            ← intervalIntegral.integral_of_le hs, integral_exp, Real.exp_zero]
        exact ⟨hint, by rwa [min_eq_left hsh]⟩
      · push Not at hsh
        have hne : ∀ᵐ u ∂volume, u ≠ h := ae_iff.mpr (by simp)
        have hae1 : (fun u ↦ if u < h then Real.exp u else 0) =ᵐ[volume.restrict (Set.Ioc 0 h)]
            Real.exp := by
          rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [hne] with u hune hu
          simp [lt_of_le_of_ne hu.2 hune]
        have hae1_u : (fun u ↦ if u < h then Real.exp u else 0) =ᵐ[volume.restrict (Set.uIoc 0 h)]
            Real.exp := by simpa only [Set.uIoc_of_le hh.le] using hae1
        have hae2 : (fun u ↦ if u < h then Real.exp u else 0) =ᵐ[volume.restrict (Set.Ioc h s)]
            fun _ ↦ 0 := by
          rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
          exact .of_forall fun u hu ↦ by simp [not_lt.mpr hu.1.le]
        have hae2_u : (fun u ↦ if u < h then Real.exp u else 0) =ᵐ[volume.restrict (Set.uIoc h s)]
            fun _ ↦ 0 := by simpa only [Set.uIoc_of_le hsh.le] using hae2
        have hint1 : IntervalIntegrable (fun u ↦ if u < h then Real.exp u else 0) volume 0 h :=
          (Real.continuous_exp.intervalIntegrable 0 h).congr_ae hae1_u.symm
        have hint2 : IntervalIntegrable (fun u ↦ if u < h then Real.exp u else 0) volume h s :=
          (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae2_u.symm
        have heq1 : ∫ u in (0 : ℝ)..h, (if u < h then Real.exp u else 0) = Real.exp h - 1 := by
          rw [intervalIntegral.integral_of_le hh.le, integral_congr_ae hae1,
            ← intervalIntegral.integral_of_le hh.le, integral_exp, Real.exp_zero]
        have heq2 : ∫ u in h..s, (if u < h then Real.exp u else 0) = 0 := by
          rw [intervalIntegral.integral_of_le hsh.le, integral_congr_ae hae2, integral_zero]
        rw [min_eq_right hsh.le]
        refine ⟨hint1.trans hint2, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, heq1, heq2, add_zero]
    refine ⟨⟨Integrable.smul_const hreal.1.1 e₀, Integrable.smul_const hreal.1.2 e₀⟩, ?_⟩
    rw [intervalIntegral.integral_smul_const, hreal.2]
  have hdrift_int : ∀ s ≥ (0 : ℝ), ∀ ω, IntervalIntegrable
      (fun u ↦ avgDrift unboundedOdeDrift (persistentMod unboundedOdePolicy h 1 0) u
        (unboundedOdeModSol h u ω)) volume 0 s := fun s hs ω ↦ by
    refine (hexp_piece s hs).1.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hs]
    exact .of_forall fun u hu ↦ (hb_eq u hu.1.le ω).symm
  refine isStrongItoSDESolution_iff.mpr ⟨le_rfl, fun _ _ ↦ measurable_const, fun _ ↦ ?_,
    .of_forall fun _ ↦ ?_, fun s hs ↦ .of_forall (hdrift_int s hs),
    fun i j ↦ hito_eq ▸ hY₀.locallyBrownianIntegrable i j, fun s hs ↦ ?_⟩
  · exact (((Real.continuous_exp.comp
      ((continuous_const.max continuous_id).min continuous_const)).sub continuous_const).smul
      continuous_const).continuousOn
  · simp [unboundedOdeModSol, min_eq_left hh.le]
  · filter_upwards [hY₀.ae_sde_at hs] with ω hω i
    have hY0_s : multiLocalItoIntegral hB (itoDiffIntegrand 0 0 Y₀ i) s.toNNReal ω = 0 := by
      have hi := hω i
      rw [hY₀_zero s ω, PiLp.zero_apply] at hi
      simp only [PiLp.zero_apply, zero_add, Pi.zero_apply, intervalIntegral.integral_zero,
        add_zero] at hi
      exact hi.symm
    have hito_i : multiLocalItoIntegral hB (itoDiffIntegrand 0 (avgDiffusion σ₀
        (persistentMod unboundedOdePolicy h 1 0)) (unboundedOdeModSol h) i) s.toNNReal ω = 0 := by
      rw [congr_fun hito_eq i]
      exact hY0_s
    have hcongr_b : ∫ u in (0 : ℝ)..s, avgDrift unboundedOdeDrift
        (persistentMod unboundedOdePolicy h 1 0) u (unboundedOdeModSol h u ω) =
        (Real.exp (min s h) - 1) • e₀ := by
      have hae : (fun u ↦ avgDrift unboundedOdeDrift (persistentMod unboundedOdePolicy h 1 0) u
            (unboundedOdeModSol h u ω)) =ᵐ[volume.restrict (Set.Ioc 0 s)]
          fun u ↦ (if u < h then Real.exp u else 0) • e₀ := by
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        exact .of_forall fun u hu ↦ hb_eq u hu.1.le ω
      rw [intervalIntegral.integral_of_le hs, integral_congr_ae hae,
        ← intervalIntegral.integral_of_le hs, (hexp_piece s hs).2]
    have hcoord_int : (∫ u in (0 : ℝ)..s, avgDrift unboundedOdeDrift
        (persistentMod unboundedOdePolicy h 1 0) u (unboundedOdeModSol h u ω) i) =
        ((Real.exp (min s h) - 1) • e₀) i := by
      have hint_b := hdrift_int s hs ω
      let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj i
      have hcomm := L.intervalIntegral_comp_comm hint_b
      change ∫ u in (0 : ℝ)..s, L (avgDrift unboundedOdeDrift
          (persistentMod unboundedOdePolicy h 1 0) u (unboundedOdeModSol h u ω)) = _
      rw [hcomm, hcongr_b]; rfl
    rw [hito_i, hcoord_int]
    simp [unboundedOdeModSol, max_eq_right hs, e₀]

/-- **Unbounded-`h` counterexample to the literal statement of Lemma B.3** (`lem:longtimeGronwall`):
no constant `C > 0` independent of `h` can satisfy the literal Lemma B.3 inequality for all
`h ≥ 0` and `s > t + h` when `T = ∞`. On the deterministic ODE `db = y + e₀` (`a = 1`) vs
`0` (`a = 0`) at `t = 0, x = 0, q = 1, s = h + 1`, the left-hand side grows as `(e^h - 1)^2` while
the literal right-hand side is quadratic in `h`. -/
theorem not_literal_longtimeGronwall_unbounded_h :
    ¬ (∃ C : ℝ, 0 < C ∧
      ∀ {b : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 → EuclideanSpace ℝ (Fin 1)}
        {σ : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ}
        {π : ℝ → EuclideanSpace ℝ (Fin 1) → Measure (Fin 2)},
        IsActionItoRegular b σ 1 → IsPolicy π → IsAveragedItoRegular b σ π 1 →
        ∀ {t h : ℝ}, 0 ≤ h → ∀ {x : EuclideanSpace ℝ (Fin 1)} {a : Fin 2}
          {X_mod X_pi : ℝ → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1)},
          IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) t x
            (avgDrift b (persistentMod π h a t))
            (avgDiffusion σ (persistentMod π h a t)) X_mod →
          IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) t x
            (avgDrift b π) (avgDiffusion σ π) X_pi →
          ∀ {s : ℝ}, t + h < s →
            ∫ ω, ‖X_mod s ω - X_pi s ω‖ ^ (2 * (1 : ℝ)) ∂(multiWienerMeasure (Fin 1)) ≤
              C * (1 + ‖x‖) ^ (2 * (1 : ℝ)) * (h ^ (1 : ℝ) + 1) * h ^ (1 : ℝ) *
                Real.exp (C * ((s - t - h) ^ (1 : ℝ) + 1) * (s - t - h) ^ (1 : ℝ))) := by
  rintro ⟨C, hC, hbound⟩
  let h : ℝ := 32 * C * Real.exp (2 * C) + 1
  have hh_ge1 : 1 ≤ h := by
    have : 0 ≤ 32 * C * Real.exp (2 * C) := by positivity
    dsimp only [h]; linarith
  have hh : 0 < h := zero_lt_one.trans_le hh_ge1
  let σ₀ : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := 0
  have hle := hbound (b := unboundedOdeDrift) (σ := σ₀) (π := unboundedOdePolicy)
    isActionItoRegular_unboundedOde isPolicy_unboundedOdePolicy isAveragedItoRegular_unboundedOde
    (t := 0) (h := h) hh.le (x := 0) (a := 1)
    (isStrongItoSDESolution_unboundedOdeMod hh) isStrongItoSDESolution_unboundedOdePolicy
    (s := h + 1) (by linarith)
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hLHS : ∫ ω, ‖unboundedOdeModSol h (h + 1) ω - (0 : EuclideanSpace ℝ (Fin 1))‖ ^
      (2 * (1 : ℝ)) ∂(multiWienerMeasure (Fin 1)) = (Real.exp h - 1) ^ 2 := by
    have hnorm : ∀ ω, ‖unboundedOdeModSol h (h + 1) ω - 0‖ ^ (2 * (1 : ℝ)) =
        (Real.exp h - 1) ^ 2 := fun ω ↦ by
      dsimp only [unboundedOdeModSol]
      rw [sub_zero, max_eq_right (by linarith : (0 : ℝ) ≤ h + 1),
        min_eq_right (by linarith : h ≤ h + 1), norm_smul, he0_norm, mul_one,
        show (2 * (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm, integral_const, probReal_univ, one_smul]
  have hexp_half : 1 + h / 2 ≤ Real.exp (h / 2) := by linarith [Real.add_one_le_exp (h / 2)]
  have hexp_h : h ^ 2 / 4 ≤ Real.exp h - 1 := by
    have hsq : (1 + h / 2) ^ 2 ≤ Real.exp h := by
      calc
        (1 + h / 2) ^ 2 ≤ (Real.exp (h / 2)) ^ 2 := by nlinarith
        _ = Real.exp (h / 2 + h / 2) := by rw [sq, ← Real.exp_add]
        _ = Real.exp h := by ring_nf
    nlinarith
  have hLHS_ge : h ^ 4 / 16 ≤ (Real.exp h - 1) ^ 2 := by nlinarith
  have hRHS_eq : C * (1 + ‖(0 : EuclideanSpace ℝ (Fin 1))‖) ^ (2 * (1 : ℝ)) *
      (h ^ (1 : ℝ) + 1) * h ^ (1 : ℝ) *
      Real.exp (C * (((h + 1 - 0 - h) ^ (1 : ℝ)) + 1) * (h + 1 - 0 - h) ^ (1 : ℝ)) =
      C * Real.exp (2 * C) * (h + 1) * h := by
    have hsub1 : h + 1 - 0 - h = 1 := by ring
    have h2C : C * (1 + 1) = 2 * C := by ring
    rw [hsub1]
    simp only [norm_zero, add_zero, Real.one_rpow, Real.rpow_one, mul_one, h2C]
    ring
  have hRHS_lt : C * Real.exp (2 * C) * (h + 1) * h < h ^ 4 / 16 := by
    have h1 : h + 1 ≤ 2 * h := by linarith
    have h2 : C * Real.exp (2 * C) * (h + 1) * h ≤ (2 * C * Real.exp (2 * C)) * h ^ 2 := by
      have hpos : 0 ≤ C * Real.exp (2 * C) := by positivity
      calc
        C * Real.exp (2 * C) * (h + 1) * h
          ≤ C * Real.exp (2 * C) * (2 * h) * h := by gcongr
        _ = (2 * C * Real.exp (2 * C)) * h ^ 2 := by ring
    have h3 : (2 * C * Real.exp (2 * C)) * h ^ 2 < h ^ 3 / 16 := by
      have hstrict : 32 * C * Real.exp (2 * C) < h := by dsimp only [h]; linarith
      nlinarith [sq_nonneg h]
    have h4 : h ^ 3 / 16 ≤ h ^ 4 / 16 := by nlinarith [sq_nonneg h]
    linarith
  rw [hLHS, hRHS_eq] at hle
  linarith

end LongTimePerturbation

/-! ### 3. All-Time `L^p` Bound (Eq. `(B.5)`) and `h ↓ 0` State Convergence (`p ≥ 1`) -/

section AllTimeAndConvergence

/-- Positive constant `C_{(B.5)}` for the all-time `L^p` policy-perturbation bound (`1 ≤ p`,
`0 ≤ h ≤ H`, `s ∈ [t, T]`) via `q = max 1 (p / 2)`. -/
def alltimeGronwallConst (n : ℕ) (p C₁ C₂ normX T t H : ℝ) : ℝ :=
  let q := max 1 (p / 2)
  (longtimeGronwallUniformConst n q C₁ C₂ H * (1 + normX) ^ (2 * q) * (H ^ q + 1) *
    Real.exp (longtimeGronwallUniformConst n q C₁ C₂ H * ((max 0 (T - t)) ^ q + 1) *
      (max 0 (T - t)) ^ q)) ^ (p / (2 * q))

/-- Definitional expansion of `alltimeGronwallConst`. -/
theorem alltimeGronwallConst_def (n : ℕ) (p C₁ C₂ normX T t H : ℝ) :
    alltimeGronwallConst n p C₁ C₂ normX T t H =
      let q := max 1 (p / 2)
      (longtimeGronwallUniformConst n q C₁ C₂ H * (1 + normX) ^ (2 * q) * (H ^ q + 1) *
        Real.exp (longtimeGronwallUniformConst n q C₁ C₂ H * ((max 0 (T - t)) ^ q + 1) *
          (max 0 (T - t)) ^ q)) ^ (p / (2 * q)) := by rfl

/-- `alltimeGronwallConst` is strictly positive whenever `C₁, C₂ > 0`, `0 ≤ normX`, and `0 ≤ H`. -/
theorem alltimeGronwallConst_pos {n : ℕ} {p C₁ C₂ normX T t H : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hx : 0 ≤ normX) (hH : 0 ≤ H) :
    0 < alltimeGronwallConst n p C₁ C₂ normX T t H := by
  rw [alltimeGronwallConst_def]
  have hq : 1 ≤ max 1 (p / 2) := le_max_left 1 (p / 2)
  have hKu := longtimeGronwallUniformConst_pos (n := n) (H := H) hq hC₁ hC₂
  exact Real.rpow_pos_of_pos (mul_pos (mul_pos (mul_pos hKu (by positivity))
    (add_pos_of_nonneg_of_pos (Real.rpow_nonneg hH _) zero_lt_one)) (Real.exp_pos _)) _

/-- Under `IsActionItoRegular b σ C₁`, `IsPolicy π`, and `IsAveragedItoRegular b σ π C₂`, the
perturbation difference `X_mod s - X_pi s` belongs to `L^p(P)` for every `p ≥ 1` and `s ≥ t`. -/
theorem memLp_persistentMod_sub_policy
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    {t h : ℝ} {x : EuclideanSpace ℝ (Fin n)} {a : A}
    {X_mod X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) X_mod)
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    {p s : ℝ} (hts : t ≤ s) :
    MemLp (fun ω ↦ X_mod s ω - X_pi s ω) (ENNReal.ofReal p) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hC₁ : 0 < C₁ := (isActionItoRegular_iff.mp hreg).1
  let q : ℝ := max 1 (p / 2)
  have hq : 1 ≤ q := le_max_left 1 (p / 2)
  have hp2q : p ≤ 2 * q := by
    have : p / 2 ≤ q := le_max_right 1 (p / 2)
    linarith
  have hm_mod := memLp_sub_init_of_linear_growth hB hc hX_mod hC₁
    (hreg.norm_avgDrift_le (hπ.persistentMod h a t))
    (hreg.norm_avgDiffusion_le (hπ.persistentMod h a t)) hq hts
  have hm_pi := memLp_sub_init_of_linear_growth hB hc hX_pi hC₁
    (hreg.norm_avgDrift_le hπ) (hreg.norm_avgDiffusion_le hπ) hq hts
  have hsub : (fun ω ↦ X_mod s ω - X_pi s ω) =
      fun ω ↦ (X_mod s ω - x) - (X_pi s ω - x) := by funext ω; abel
  rw [hsub]
  exact (hm_mod.sub hm_pi).mono_exponent (ENNReal.ofReal_le_ofReal hp2q)

/-- **All-time `L^p` bound (Eq. `(B.5)`)**: for all `1 ≤ p`, `0 ≤ h ≤ H`, and `s ∈ [t, T]`,
`∫ ω, ‖X_mod s ω - X_pi s ω‖ ^ p ∂P ≤ alltimeGronwallConst n p C₁ C₂ ‖x‖ T t H * h ^ (p / 2)`. -/
theorem integral_norm_persistentMod_sub_policy_rpow_le_Icc
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t h H T : ℝ} (hh : 0 ≤ h) (hhH : h ≤ H) {x : EuclideanSpace ℝ (Fin n)} {a : A}
    {X_mod X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) X_mod)
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    {p s : ℝ} (hp : 1 ≤ p) (hs : s ∈ Set.Icc t T) :
    ∫ ω, ‖X_mod s ω - X_pi s ω‖ ^ p ∂P ≤
      alltimeGronwallConst n p C₁ C₂ ‖x‖ T t H * h ^ (p / 2) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hC₁ : 0 < C₁ := (isActionItoRegular_iff.mp hreg).1
  have hC₂ : 0 < C₂ := (isAveragedItoRegular_iff.mp havg).1
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let q : ℝ := max 1 (p / 2)
  have hq : 1 ≤ q := le_max_left 1 (p / 2)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp2q : p ≤ 2 * q := by
    have : p / 2 ≤ q := le_max_right 1 (p / 2)
    linarith
  have hH : 0 ≤ H := hh.trans hhH
  let K_s := shorttimeGronwallConst n q C₁ C₂
  let K_l := longtimeGronwallConst n q C₁ C₂
  let K_u := longtimeGronwallUniformConst n q C₁ C₂ H
  have hK_s : 0 < K_s := shorttimeGronwallConst_pos hq hC₁ hC₂
  have hK_l : 0 < K_l := longtimeGronwallConst_pos hq hC₁ hC₂
  have hK_u : 0 < K_u := longtimeGronwallUniformConst_pos hq hC₁ hC₂
  let M₀ : ℝ := K_u * (1 + ‖x‖) ^ (2 * q) * (H ^ q + 1) *
    Real.exp (K_u * ((max 0 (T - t)) ^ q + 1) * (max 0 (T - t)) ^ q)
  have hM₀_pos : 0 < M₀ := mul_pos (mul_pos (mul_pos hK_u (by positivity))
    (add_pos_of_nonneg_of_pos (Real.rpow_nonneg hH _) zero_lt_one)) (Real.exp_pos _)
  have hexp_h : Real.exp (K_s * (h ^ q + 1) * h ^ q) ≤ Real.exp (K_s * (H ^ q + 1) * H ^ q) := by
    refine Real.exp_le_exp.mpr ?_
    have hrp : h ^ q ≤ H ^ q := Real.rpow_le_rpow hh hhH hq0.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hrp le_rfl) hK_s.le) hrp
      (Real.rpow_nonneg hh _) (mul_nonneg hK_s.le (add_nonneg (Real.rpow_nonneg hH _) zero_le_one))
  have hKl_le : K_l ≤ K_u := by
    dsimp only [K_l, K_u]
    rw [longtimeGronwallConst_def, longtimeGronwallUniformConst_def]
    refine max_le (le_max_of_le_left ?_) (le_max_right _ _)
    exact le_mul_of_one_le_right (mul_nonneg (by positivity) hK_s.le) (Real.one_le_exp
      (mul_nonneg (mul_nonneg hK_s.le (add_nonneg (Real.rpow_nonneg hH _) zero_le_one))
        (Real.rpow_nonneg hH _)))
  have hK_s_le : K_s * Real.exp (K_s * (H ^ q + 1) * H ^ q) ≤ K_u := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * q - 1) := Real.one_le_rpow one_le_two (by linarith)
    calc
      K_s * Real.exp (K_s * (H ^ q + 1) * H ^ q)
        ≤ (2 : ℝ) ^ (2 * q - 1) * K_s * Real.exp (K_s * (H ^ q + 1) * H ^ q) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK_s.le h2) (Real.exp_pos _).le
      _ ≤ K_u := le_max_left _ _
  have h2q_bound : ∫⁻ ω, ‖X_mod s ω - X_pi s ω‖ₑ ^ (2 * q) ∂P ≤
      ENNReal.ofReal (M₀ * h ^ q) := by
    by_cases hst : s ≤ t + h
    · refine (lintegral_enorm_persistentMod_sub_policy_rpow_le_short hB hc hreg hπ havg hX_mod
        hX_pi hq hs.1).trans (ENNReal.ofReal_le_ofReal ?_)
      have hst_nn : 0 ≤ s - t := sub_nonneg.mpr hs.1
      have hst_le : s - t ≤ h := sub_le_iff_le_add'.mpr hst
      have hpow_h : (s - t) ^ q ≤ h ^ q := Real.rpow_le_rpow hst_nn hst_le hq0.le
      have hpow_H : (s - t) ^ q ≤ H ^ q := Real.rpow_le_rpow hst_nn (hst_le.trans hhH) hq0.le
      have hexp_s : Real.exp (K_s * ((s - t) ^ q + 1) * (s - t) ^ q) ≤
          Real.exp (K_s * (H ^ q + 1) * H ^ q) := by
        refine Real.exp_le_exp.mpr ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hpow_H le_rfl) hK_s.le) hpow_H
          (Real.rpow_nonneg hst_nn _)
          (mul_nonneg hK_s.le (add_nonneg (Real.rpow_nonneg hH _) zero_le_one))
      have hexp1 : (1 : ℝ) ≤ Real.exp (K_u * ((max 0 (T - t)) ^ q + 1) * (max 0 (T - t)) ^ q) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg hK_u.le
          (add_nonneg (Real.rpow_nonneg (le_max_left 0 _) _) zero_le_one))
          (Real.rpow_nonneg (le_max_left 0 _) _))
      have hprod1 : K_s * Real.exp (K_s * ((s - t) ^ q + 1) * (s - t) ^ q) *
          (H ^ q + 1) * h ^ q ≤
          K_s * Real.exp (K_s * (H ^ q + 1) * H ^ q) * (H ^ q + 1) * h ^ q := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s hK_s.le)
            (add_nonneg (Real.rpow_nonneg hH _) zero_le_one))
          (Real.rpow_nonneg hh _)
      calc
        K_s * (1 + ‖x‖) ^ (2 * q) * ((s - t) ^ q + 1) * (s - t) ^ q *
            Real.exp (K_s * ((s - t) ^ q + 1) * (s - t) ^ q)
          = (1 + ‖x‖) ^ (2 * q) *
              (K_s * Real.exp (K_s * ((s - t) ^ q + 1) * (s - t) ^ q) *
                ((s - t) ^ q + 1) * (s - t) ^ q) := by ring
        _ ≤ (1 + ‖x‖) ^ (2 * q) *
              (K_s * Real.exp (K_s * ((s - t) ^ q + 1) * (s - t) ^ q) *
                (H ^ q + 1) * h ^ q) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hpow_H le_rfl)
              (mul_nonneg hK_s.le (Real.exp_pos _).le)) hpow_h
              (Real.rpow_nonneg hst_nn _)
              (mul_nonneg (mul_nonneg hK_s.le (Real.exp_pos _).le)
                (add_nonneg (Real.rpow_nonneg hH _) zero_le_one))
        _ ≤ (1 + ‖x‖) ^ (2 * q) *
              (K_s * Real.exp (K_s * (H ^ q + 1) * H ^ q) * (H ^ q + 1) * h ^ q) :=
            mul_le_mul_of_nonneg_left hprod1 (by positivity)
        _ = (K_s * Real.exp (K_s * (H ^ q + 1) * H ^ q)) *
              ((1 + ‖x‖) ^ (2 * q) * (H ^ q + 1) * h ^ q) * 1 := by ring
        _ ≤ K_u * ((1 + ‖x‖) ^ (2 * q) * (H ^ q + 1) * h ^ q) *
              Real.exp (K_u * ((max 0 (T - t)) ^ q + 1) * (max 0 (T - t)) ^ q) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right hK_s_le (by
              exact mul_nonneg (mul_nonneg (by positivity)
                (add_nonneg (Real.rpow_nonneg hH _) zero_le_one)) (Real.rpow_nonneg hh _)))
              hexp1 zero_le_one (by
              exact mul_nonneg hK_u.le (mul_nonneg (mul_nonneg (by positivity)
                (add_nonneg (Real.rpow_nonneg hH _) zero_le_one)) (Real.rpow_nonneg hh _)))
        _ = M₀ * h ^ q := by dsimp only [M₀]; ring
    · push Not at hst
      refine (lintegral_enorm_persistentMod_sub_policy_rpow_le_long hB hc hreg hπ havg hh hX_mod
        hX_pi hq hst.le).trans (ENNReal.ofReal_le_ofReal ?_)
      have hKl_pref : K_l * Real.exp (K_s * (h ^ q + 1) * h ^ q) ≤ K_u := by
        dsimp only [K_l, K_u]
        rw [longtimeGronwallConst_def, longtimeGronwallUniformConst_def,
          max_mul_of_nonneg _ _ (Real.exp_pos _).le]
        refine max_le ?_ ?_
        · calc
            (2 : ℝ) ^ (2 * q - 1) * K_s * Real.exp (K_s * (h ^ q + 1) * h ^ q)
              ≤ (2 : ℝ) ^ (2 * q - 1) * K_s * Real.exp (K_s * (H ^ q + 1) * H ^ q) :=
                mul_le_mul_of_nonneg_left hexp_h (mul_nonneg (by positivity) hK_s.le)
            _ ≤ _ := le_max_left _ _
        · have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * q - 1) := Real.one_le_rpow one_le_two (by linarith)
          have hdc : diffGronwallConst n q * C₂ ^ (2 * q) ≤ K_s := by
            dsimp only [K_s]; rw [shorttimeGronwallConst_def]
            have := (diffGronwallConst_pos (n := n) hq).le
            have := (actionGronwallConst_pos (n := n) hq).le
            linarith [show 0 ≤ diffGronwallConst n q * (2 : ℝ) ^ (4 * q - 1) * C₁ ^ (2 * q)
                by positivity,
              show 0 ≤ 2 * actionGronwallConst n q * C₁ ^ (2 * q) by positivity]
          calc
            diffGronwallConst n q * C₂ ^ (2 * q) * Real.exp (K_s * (h ^ q + 1) * h ^ q)
              ≤ (2 : ℝ) ^ (2 * q - 1) * K_s * Real.exp (K_s * (H ^ q + 1) * H ^ q) := by
                refine mul_le_mul ?_ hexp_h (Real.exp_pos _).le (mul_nonneg (by positivity) hK_s.le)
                calc
                  diffGronwallConst n q * C₂ ^ (2 * q) ≤ 1 * K_s := by linarith
                  _ ≤ (2 : ℝ) ^ (2 * q - 1) * K_s := mul_le_mul_of_nonneg_right h2 hK_s.le
            _ ≤ _ := le_max_left _ _
      have hdt_nn : 0 ≤ s - t - h := by linarith
      have hdt_le : s - t - h ≤ max 0 (T - t) := le_max_of_le_right (by linarith [hs.2])
      have hdt_q : (s - t - h) ^ q ≤ (max 0 (T - t)) ^ q :=
        Real.rpow_le_rpow hdt_nn hdt_le hq0.le
      have hexp_dt : Real.exp (K_l * ((s - t - h) ^ q + 1) * (s - t - h) ^ q) ≤
          Real.exp (K_u * ((max 0 (T - t)) ^ q + 1) * (max 0 (T - t)) ^ q) := by
        refine Real.exp_le_exp.mpr ?_
        exact mul_le_mul (mul_le_mul hKl_le (add_le_add hdt_q le_rfl)
          (add_nonneg (Real.rpow_nonneg hdt_nn _) zero_le_one) hK_u.le) hdt_q
          (Real.rpow_nonneg hdt_nn _) (mul_nonneg hK_u.le (add_nonneg
            (Real.rpow_nonneg (le_max_left 0 _) _) zero_le_one))
      have hhq_H : h ^ q + 1 ≤ H ^ q + 1 := add_le_add (Real.rpow_le_rpow hh hhH hq0.le) le_rfl
      calc
        K_l * (1 + ‖x‖) ^ (2 * q) * (h ^ q + 1) * h ^ q *
            Real.exp (K_s * (h ^ q + 1) * h ^ q) *
            Real.exp (K_l * ((s - t - h) ^ q + 1) * (s - t - h) ^ q)
          = (K_l * Real.exp (K_s * (h ^ q + 1) * h ^ q)) * ((1 + ‖x‖) ^ (2 * q) * (h ^ q + 1)) *
              (Real.exp (K_l * ((s - t - h) ^ q + 1) * (s - t - h) ^ q) * h ^ q) := by ring
        _ ≤ K_u * ((1 + ‖x‖) ^ (2 * q) * (H ^ q + 1)) *
              (Real.exp (K_u * ((max 0 (T - t)) ^ q + 1) * (max 0 (T - t)) ^ q) * h ^ q) := by
            refine mul_le_mul
              (mul_le_mul hKl_pref (mul_le_mul_of_nonneg_left hhq_H (by positivity))
                (mul_nonneg (by positivity) (add_nonneg (Real.rpow_nonneg hh _) zero_le_one))
                hK_u.le)
              (mul_le_mul_of_nonneg_right hexp_dt (Real.rpow_nonneg hh _))
              (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hh _))
              (mul_nonneg hK_u.le (mul_nonneg (by positivity)
                (add_nonneg (Real.rpow_nonneg hH _) zero_le_one)))
        _ = M₀ * h ^ q := by dsimp only [M₀]; ring
  have hRHS_nn : 0 ≤ alltimeGronwallConst n p C₁ C₂ ‖x‖ T t H * h ^ (p / 2) :=
    mul_nonneg (alltimeGronwallConst_pos hC₁ hC₂ (norm_nonneg x) hH).le
      (Real.rpow_nonneg hh _)
  refine (ENNReal.ofReal_le_ofReal_iff hRHS_nn).mp ?_
  have hp_rpow : ENNReal.ofReal (∫ ω, ‖X_mod s ω - X_pi s ω‖ ^ p ∂P) ≤
      (∫⁻ ω, ‖X_mod s ω - X_pi s ω‖ₑ ^ (2 * q) ∂P) ^ (p / (2 * q)) := by
    have haes : AEStronglyMeasurable (fun ω ↦ X_mod s ω - X_pi s ω) P :=
      ((hX_mod.measurable_of_ge hs.1).sub (hX_pi.measurable_of_ge hs.1)).aestronglyMeasurable
    have hcomp := eLpNorm_le_eLpNorm_of_exponent_le
      (f := fun ω ↦ X_mod s ω - X_pi s ω) (μ := P) (ENNReal.ofReal_le_ofReal hp2q)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top haes,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top haes,
      ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (by positivity)] at hcomp
    have hpow := ENNReal.rpow_le_rpow hcomp hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_mul, one_div_mul_eq_div] at hpow
    refine (Real.ofReal_le_eNorm _).trans
      ((eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun ω ↦ ?_).trans hpow))
    rw [Real.eNorm_eq_ofReal (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
  refine hp_rpow.trans ((ENNReal.rpow_le_rpow h2q_bound (by positivity)).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM₀_pos.le (Real.rpow_nonneg hh _))
      (by positivity), Real.mul_rpow hM₀_pos.le (Real.rpow_nonneg hh _)]
  have hrp_h : (h ^ q) ^ (p / (2 * q)) = h ^ (p / 2) := by
    rcases hh.eq_or_lt with rfl | hh_pos
    · rw [Real.zero_rpow hq0.ne', Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
    · rw [← Real.rpow_mul hh_pos.le]
      congr 1; field_simp [hq0.ne']
  rw [hrp_h]
  rfl

/-- **Pointwise `L^p` convergence (`p ≥ 1`, `h ↓ 0`)**: for every `s ≥ t` and `1 ≤ p`,
`∫ ω, ‖X_mod s ω - X_pi s ω‖ ^ p ∂P → 0` as `h ↓ 0` along any family of strong solutions
`X_mod h`. -/
theorem tendsto_integral_norm_persistentMod_sub_policy_rpow_zero
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    (havg : IsAveragedItoRegular b σ π C₂)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} {a : A}
    (X_mod : ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    {X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : ∀ h ∈ Set.Ioc (0 : ℝ) 1, IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) (X_mod h))
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    {p s : ℝ} (hp : 1 ≤ p) (hts : t ≤ s) :
    Tendsto (fun h ↦ ∫ ω, ‖X_mod h s ω - X_pi s ω‖ ^ p ∂P) (𝓝[>] 0) (𝓝 0) := by
  let C := alltimeGronwallConst n p C₁ C₂ ‖x‖ s t 1
  have htend0 : Tendsto (fun h : ℝ ↦ h ^ (p / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by positivity : p / 2 ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (p / 2)
        (Or.inr (by positivity))).continuousWithinAt.tendsto
  have htendC : Tendsto (fun h : ℝ ↦ C * h ^ (p / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using htend0.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htendC ?_ ?_
  · exact .of_forall fun h ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    exact integral_norm_persistentMod_sub_policy_rpow_le_Icc hB hc hreg hπ havg hh.1.le hh.2
      (hX_mod h hh) hX_pi hp ⟨hts, le_rfl⟩

end AllTimeAndConvergence

end Papers.arxiv_2410_11022
