module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstić, Tamer Başar, "Sliding-Mode Nash Equilibrium Seeking for a
   Quadratic Duopoly Game", arXiv:2405.15762, https://arxiv.org/abs/2405.15762. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15762.Defs
public import Papers.arxiv_2405_15762.NashEquilibrium
public import PaperLib.Analysis.ODE.SqrtDissipation
public import PaperLib.Optimization.SlidingMode.FiniteTimeLyapunov
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Time Stability of the Average Sliding-Mode Closed-Loop System

This module formalizes Theorem 1 Part I of `arXiv:2405.15762` for the average Filippov
differential inclusion `dĜᵃᵛ/dt̄ ∈ (1/ω) H K Sgn(Ĝᵃᵛ)` (and unscaled `t`-time form
`dĜᵃᵛ/dt ∈ H K Sgn(Ĝᵃᵛ)`). It proves square-root Lyapunov comparison lemmas (both exact and
perturbed), pointwise Filippov dissipation under Assumption 1, global existence and Lyapunov
stability of Filippov solutions, finite-time settling on `Ĝᵃᵛ ≡ 0` within
`t_s ≤ ‖Ĝᵃᵛ(0)‖ / α₀`, and the parameter-error bound
`‖θ̃ᵃᵛ(t)‖ ≤ M_θ ‖θ̃ᵃᵛ(0)‖ - m t` on `[0, t_s)` and `0` on `[t_s, ∞)`.

## Main declarations

- `Papers.arxiv_2405_15762.sqrt_le_sub_of_ac_deriv_le_neg_sqrt`,
  `sqrt_le_perturbed_of_ac_deriv_le`, `sqrt_le_perturbed_Icc_of_ac_deriv_le`: finite-time
  square-root Lyapunov comparison inequalities on absolutely continuous functions.
- `Papers.arxiv_2405_15762.inner_avgMatrixCLM_le`, `inner_avgMatrixCLM_le_neg_alpha0_norm`:
  pointwise Filippov dissipation under Assumption 1.
- `Papers.arxiv_2405_15762.isMarchaudMap_avgSetFieldOrig`, `exists_avgFilippovSolOrig`,
  `exists_avgFilippovSol`, `isAutFilippovSol_avgTheta_of_avgG`,
  `isAutFilippovSol_avgSetField_iff_timeScale`: global Filippov solution existence and time
  rescaling.
- `Papers.arxiv_2405_15762.isLyapunovStableOrigin_avgSetFieldOrig`,
  `isLyapunovStableOrigin_avgSetField`: Lyapunov stability at the origin.
- `Papers.arxiv_2405_15762.avg_finiteTime_sliding_orig`, `avg_finiteTime_sliding_scaled`:
  Theorem 1 Part I in original time `t` and scaled time `t̄ = ω t`.

## Source correspondence

Corresponds to `VSS_2024_SMC-NES_v10.tex` (`arXiv:2405.15762`),
Section II-E (`\label{eq:dotHatGav_event_1}`–`\label{eq:hatGav_event_1}`) and Section III,
Theorem 1 (`\label{thm:NETESC_2}`, lines 491–568, equations `\label{eq:Vav_event_pf2}`–
`\label{eq:tildeTheta_2_20240514}`).

## Formalization Notes

For `Ĝᵃᵛ(0) = 0`, the settling time is `t_s = 0` (`t_s ∈ [0, ‖Ĝᵃᵛ(0)‖/α₀]`); the strict lower
bound `0 < t_s` holds whenever `Ĝᵃᵛ(0) ≠ 0` (`trajSettlingTime_pos_of_ne_zero`). See
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2405_15762

public section

open Filter MeasureTheory intervalIntegral Set
open scoped InnerProductSpace NNReal Topology

/-! ## 1. Finite-Time Square-Root Lyapunov Comparison Lemmas -/

private lemma lipschitzOnWith_sqrt_Ici {δ : ℝ} (hδ : 0 < δ) :
    LipschitzOnWith (Real.toNNReal (1 / (2 * Real.sqrt δ))) Real.sqrt (Set.Ici δ) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  have hsq : Real.sqrt x - Real.sqrt y = (x - y) / (Real.sqrt x + Real.sqrt y) := by
    have hpos : 0 < Real.sqrt x + Real.sqrt y := by
      have hx' : 0 < Real.sqrt x := Real.sqrt_pos.mpr (lt_of_lt_of_le hδ hx)
      have hy' : 0 < Real.sqrt y := Real.sqrt_pos.mpr (lt_of_lt_of_le hδ hy)
      linarith
    have hmul : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
      have hx0 : 0 ≤ x := le_trans hδ.le hx
      have hy0 : 0 ≤ y := le_trans hδ.le hy
      nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
    exact eq_div_of_mul_eq hpos.ne' hmul
  rw [hsq, abs_div]
  have hden : 2 * Real.sqrt δ ≤ |Real.sqrt x + Real.sqrt y| := by
    have h1 : Real.sqrt δ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    have h2 : Real.sqrt δ ≤ Real.sqrt y := Real.sqrt_le_sqrt hy
    have hpos : 0 ≤ Real.sqrt x + Real.sqrt y := by positivity
    rw [abs_of_nonneg hpos]
    linarith
  have h2d : 0 < 2 * Real.sqrt δ := by positivity
  calc
    |x - y| / |Real.sqrt x + Real.sqrt y|
      ≤ |x - y| / (2 * Real.sqrt δ) :=
        div_le_div_of_nonneg_left (abs_nonneg _) h2d hden
    _ = (Real.toNNReal (1 / (2 * Real.sqrt δ)) : ℝ) * |x - y| := by
        rw [Real.coe_toNNReal _ (by positivity)]
        ring

private lemma sqrt_sub_le_of_pos_on_Icc {V : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hV_ac : ODE.IsAbsolutelyContinuousOn V a b)
    (hV_pos : ∀ s ∈ Set.Icc a b, 0 < V s)
    (hderiv : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), deriv V s ≤ -2 * c * Real.sqrt (V s)) :
    Real.sqrt (V b) - Real.sqrt (V a) ≤ -c * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hcont : ContinuousOn V (Set.Icc a b) := hV_ac.continuousOn hab
  obtain ⟨sMin, hsMin, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩ hcont
  have hδ : 0 < V sMin := hV_pos sMin hsMin
  have hmaps : Set.MapsTo V (Set.Icc a b) (Set.Ici (V sMin)) := fun s hs ↦ hmin hs
  have hW_ac : ODE.IsAbsolutelyContinuousOn (fun s ↦ Real.sqrt (V s)) a b :=
    ODE.isAbsolutelyContinuousOn_comp_lipschitz hab (lipschitzOnWith_sqrt_Ici hδ) hmaps hV_ac
  have hW_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
      deriv (fun u ↦ Real.sqrt (V u)) s ≤ -c := by
    filter_upwards [hV_ac.ae_hasDerivAt_deriv hab, hderiv,
      ae_restrict_mem measurableSet_Icc] with s hds hle hs
    have hVs : 0 < V s := hV_pos s hs
    have hcomp : HasDerivAt (fun u ↦ Real.sqrt (V u))
        (1 / (2 * Real.sqrt (V s)) * deriv V s) s :=
      (Real.hasDerivAt_sqrt hVs.ne').comp s hds
    rw [hcomp.deriv]
    have hden : 0 < 2 * Real.sqrt (V s) := by positivity
    rw [one_div_mul_eq_div, div_le_iff₀ hden]
    linarith
  have hint_eq : ∫ s in a..b, deriv (fun u ↦ Real.sqrt (V u)) s =
      Real.sqrt (V b) - Real.sqrt (V a) := hW_ac.integral_deriv_eq_sub hab
  have hint_le : ∫ s in a..b, deriv (fun u ↦ Real.sqrt (V u)) s ≤ ∫ _ in a..b, (-c) := by
    apply intervalIntegral.integral_mono_ae_restrict hab
      (hW_ac.intervalIntegrable_deriv hab) intervalIntegrable_const
    exact hW_ae
  rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul] at hint_le
  linarith

/-- Finite-time square-root Lyapunov comparison inequality (Comparison Theorem): if `V ≥ 0` is
locally absolutely continuous on `[t₀, ∞)` and satisfies `V'(t) ≤ -2 α √(V(t))` a.e. with
`α > 0`, then `√(V(t)) ≤ max 0 (√(V(t₀)) - α (t - t₀))` for all `t ≥ t₀`. -/
theorem sqrt_le_sub_of_ac_deriv_le_neg_sqrt {V : ℝ → ℝ} {t₀ α : ℝ} (hα : 0 < α)
    (hV_nn : ∀ t ≥ t₀, 0 ≤ V t)
    (hV_ac : ∀ T ≥ t₀, ODE.IsAbsolutelyContinuousOn V t₀ T)
    (hderiv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      deriv V t ≤ -2 * α * Real.sqrt (V t)) :
    ∀ t ≥ t₀, Real.sqrt (V t) ≤ max 0 (Real.sqrt (V t₀) - α * (t - t₀)) := by
  have hanti : ∀ a b, t₀ ≤ a → a ≤ b → V b ≤ V a := by
    intro a b ha hab
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hsub : ODE.IsAbsolutelyContinuousOn V a b :=
      (hV_ac b (ha.trans hab)).mono ha hab le_rfl
    have hbd : t₀ < b := lt_of_le_of_lt ha hlt
    have hae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), deriv V s ≤ 0 := by
      have hres : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
          deriv V s ≤ -2 * α * Real.sqrt (V s) :=
        ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left ha) (hderiv b hbd)
      filter_upwards [hres] with s hs
      have hsq : 0 ≤ Real.sqrt (V s) := Real.sqrt_nonneg _
      nlinarith
    have hint := hsub.integral_deriv_eq_sub hab
    have hle : ∫ s in a..b, deriv V s ≤ ∫ _ in a..b, (0 : ℝ) :=
      intervalIntegral.integral_mono_ae_restrict hab (hsub.intervalIntegrable_deriv hab)
        intervalIntegrable_const hae
    rw [hint, intervalIntegral.integral_zero] at hle
    linarith
  intro t ht
  by_cases hVt : V t = 0
  · rw [hVt, Real.sqrt_zero]
    exact le_max_left _ _
  · have hVt_pos : 0 < V t := lt_of_le_of_ne (hV_nn t ht) (Ne.symm hVt)
    have hpos_all : ∀ s ∈ Set.Icc t₀ t, 0 < V s := fun s hs ↦
      lt_of_lt_of_le hVt_pos (hanti s t hs.1 hs.2)
    rcases ht.eq_or_lt with rfl | hlt
    · simp
    have hle := sqrt_sub_le_of_pos_on_Icc ht (hV_ac t ht) hpos_all (hderiv t hlt)
    exact (by linarith : Real.sqrt (V t) ≤ Real.sqrt (V t₀) - α * (t - t₀)).trans
      (le_max_right _ _)

/-- Finite-time vanishing corollary: under `V'(t) ≤ -2 α √(V(t))` a.e. (`α > 0`), `V(t) = 0` for
all `t ≥ t₀ + √(V(t₀)) / α`. -/
theorem eq_zero_of_ac_deriv_le_neg_sqrt {V : ℝ → ℝ} {t₀ α : ℝ} (hα : 0 < α)
    (hV_nn : ∀ t ≥ t₀, 0 ≤ V t)
    (hV_ac : ∀ T ≥ t₀, ODE.IsAbsolutelyContinuousOn V t₀ T)
    (hderiv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      deriv V t ≤ -2 * α * Real.sqrt (V t))
    {t : ℝ} (ht : t₀ + Real.sqrt (V t₀) / α ≤ t) :
    V t = 0 := by
  have ht₀ : t₀ ≤ t := by
    have : 0 ≤ Real.sqrt (V t₀) / α := div_nonneg (Real.sqrt_nonneg _) hα.le
    linarith
  have hle := sqrt_le_sub_of_ac_deriv_le_neg_sqrt hα hV_nn hV_ac hderiv t ht₀
  have hnonpos : Real.sqrt (V t₀) - α * (t - t₀) ≤ 0 := by
    have h1 : Real.sqrt (V t₀) / α ≤ t - t₀ := by linarith
    have h2 : Real.sqrt (V t₀) ≤ (t - t₀) * α := (div_le_iff₀ hα).mp h1
    linarith
  rw [max_eq_left hnonpos] at hle
  have hsq0 : Real.sqrt (V t) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
  exact (Real.sqrt_eq_zero (hV_nn t ht₀)).mp hsq0

/-- Finite-horizon perturbed square-root Lyapunov comparison on `[t₀, T]`: if `V ≥ 0` is
absolutely continuous on `[t₀, T]` and `V'(t) ≤ -2 α √(V(t)) + 2 β` a.e. (`α > 0`, `β ≥ 0`),
then for all `t ∈ [t₀, T]`, `√(V(t)) ≤ max (2 β / α) (√(V(t₀)) - (α / 2) (t - t₀))`. -/
theorem sqrt_le_perturbed_Icc_of_ac_deriv_le {V : ℝ → ℝ} {t₀ T α β : ℝ} (ht₀T : t₀ ≤ T)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hV_ac : ODE.IsAbsolutelyContinuousOn V t₀ T)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      deriv V t ≤ -2 * α * Real.sqrt (V t) + 2 * β) :
    ∀ t ∈ Set.Icc t₀ T,
      Real.sqrt (V t) ≤ max (2 * β / α) (Real.sqrt (V t₀) - (α / 2) * (t - t₀)) := by
  set R : ℝ := 2 * β / α
  have hR_nn : 0 ≤ R := div_nonneg (by linarith) hα.le
  have hcontV : ContinuousOn V (Set.Icc t₀ T) := hV_ac.continuousOn ht₀T
  have hcontW : ContinuousOn (fun s ↦ Real.sqrt (V s)) (Set.Icc t₀ T) :=
    Real.continuous_sqrt.comp_continuousOn hcontV
  have hstep : ∀ a b, t₀ ≤ a → a ≤ b → b ≤ T →
      (∀ s ∈ Set.Icc a b, R < Real.sqrt (V s)) →
      Real.sqrt (V b) - Real.sqrt (V a) ≤ -(α / 2) * (b - a) := by
    intro a b ha hab hb hgt
    have hpos : ∀ s ∈ Set.Icc a b, 0 < V s := fun s hs ↦ by
      have hsq : 0 < Real.sqrt (V s) := lt_of_le_of_lt hR_nn (hgt s hs)
      exact (Real.sqrt_pos).mp hsq
    have hsub_ac : ODE.IsAbsolutelyContinuousOn V a b := hV_ac.mono ha hab hb
    have hsub_deriv : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
        deriv V s ≤ -2 * (α / 2) * Real.sqrt (V s) := by
      have hres := ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc ha hb) hderiv
      filter_upwards [hres, ae_restrict_mem measurableSet_Icc] with s hs hsmem
      have hgt_s : R < Real.sqrt (V s) := hgt s hsmem
      have h2b : 2 * β ≤ α * Real.sqrt (V s) := by
        have := (div_lt_iff₀ hα).mp hgt_s
        linarith
      linarith
    exact sqrt_sub_le_of_pos_on_Icc hab hsub_ac hpos hsub_deriv
  intro t ht
  by_cases hleR : Real.sqrt (V t) ≤ R
  · exact hleR.trans (le_max_left _ _)
  · push Not at hleR
    let S : Set ℝ := {s ∈ Set.Icc t₀ t | Real.sqrt (V s) ≤ R}
    by_cases hS : S.Nonempty
    · exfalso
      have hSbdd : BddAbove S := ⟨t, fun s hs ↦ hs.1.2⟩
      set sStar : ℝ := sSup S
      have hsStar_ge : t₀ ≤ sStar := by
        obtain ⟨s₀, hs₀⟩ := hS
        exact hs₀.1.1.trans (le_csSup hSbdd hs₀)
      have hsStar_le : sStar ≤ t := csSup_le hS fun s hs ↦ hs.1.2
      have hSclosed : IsClosed S := by
        have h1 : IsClosed (Set.Icc t₀ t) := isClosed_Icc
        have hcontW' : ContinuousOn (fun s ↦ Real.sqrt (V s)) (Set.Icc t₀ t) :=
          hcontW.mono (Set.Icc_subset_Icc_right ht.2)
        exact hcontW'.preimage_isClosed_of_isClosed h1 isClosed_Iic
      have hsStar_mem : sStar ∈ S := hSclosed.csSup_mem hS hSbdd
      have hsStar_lt : sStar < t := by
        rcases hsStar_le.eq_or_lt with heq | hlt
        · rw [heq] at hsStar_mem
          linarith [hsStar_mem.2]
        · exact hlt
      have hgt_after : ∀ s ∈ Set.Ioc sStar t, R < Real.sqrt (V s) := by
        intro s hs
        by_contra hle
        push Not at hle
        have hsmem : s ∈ S := ⟨⟨hsStar_ge.trans hs.1.le, hs.2⟩, hle⟩
        linarith [le_csSup hSbdd hsmem, hs.1]
      have hle_near : ∀ s ∈ Set.Ioo sStar t, Real.sqrt (V t) ≤ Real.sqrt (V s) := by
        intro s hs
        have hdec := hstep s t (hsStar_ge.trans hs.1.le) hs.2.le ht.2
          fun u hu ↦ hgt_after u ⟨lt_of_lt_of_le hs.1 hu.1, hu.2⟩
        have hnn : 0 ≤ (α / 2) * (t - s) := by
          have : 0 ≤ t - s := by linarith [hs.2]
          positivity
        linarith
      have hcont_at : ContinuousWithinAt (fun s ↦ Real.sqrt (V s)) (Set.Icc t₀ T) sStar :=
        hcontW sStar ⟨hsStar_ge, hsStar_le.trans ht.2⟩
      have hε : 0 < Real.sqrt (V t) - R := by linarith
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont_at (Real.sqrt (V t) - R) hε
      let s₁ : ℝ := sStar + min ((t - sStar) / 2) (δ / 2)
      have hs₁_gt : sStar < s₁ := by
        have hmin : 0 < min ((t - sStar) / 2) (δ / 2) := lt_min (by linarith) (by linarith)
        linarith
      have hs₁_lt : s₁ < t := by
        have hmin : min ((t - sStar) / 2) (δ / 2) ≤ (t - sStar) / 2 := min_le_left _ _
        linarith
      have hs₁_dist : dist s₁ sStar < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have hmin : min ((t - sStar) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
        linarith
      have hs₁_Icc : s₁ ∈ Set.Icc t₀ T := ⟨hsStar_ge.trans hs₁_gt.le, hs₁_lt.le.trans ht.2⟩
      have hball := hδ hs₁_Icc hs₁_dist
      rw [Real.dist_eq] at hball
      have h1 : Real.sqrt (V s₁) < Real.sqrt (V sStar) + (Real.sqrt (V t) - R) := by
        linarith [(abs_lt.mp hball).2]
      have h2 : Real.sqrt (V t) ≤ Real.sqrt (V s₁) := hle_near s₁ ⟨hs₁_gt, hs₁_lt⟩
      linarith [hsStar_mem.2]
    · have hgt_all : ∀ s ∈ Set.Icc t₀ t, R < Real.sqrt (V s) := by
        intro s hs
        by_contra hle
        push Not at hle
        exact hS ⟨s, hs, hle⟩
      have hdec := hstep t₀ t le_rfl ht.1 ht.2 hgt_all
      exact (by linarith : Real.sqrt (V t) ≤ Real.sqrt (V t₀) - (α / 2) * (t - t₀)).trans
        (le_max_right _ _)

/-- Global perturbed square-root Lyapunov comparison on `[t₀, ∞)`. -/
theorem sqrt_le_perturbed_of_ac_deriv_le {V : ℝ → ℝ} {t₀ α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hV_ac : ∀ T ≥ t₀, ODE.IsAbsolutelyContinuousOn V t₀ T)
    (hderiv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      deriv V t ≤ -2 * α * Real.sqrt (V t) + 2 * β) :
    ∀ t ≥ t₀, Real.sqrt (V t) ≤ max (2 * β / α) (Real.sqrt (V t₀) - (α / 2) * (t - t₀)) := by
  intro t ht
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  exact sqrt_le_perturbed_Icc_of_ac_deriv_le ht hα hβ (hV_ac t ht) (hderiv t hlt)
    t (right_mem_Icc.mpr ht)

/-- Additive-margin form of the perturbed square-root comparison bound. -/
theorem sqrt_le_perturbed_add_of_ac_deriv_le {V : ℝ → ℝ} {t₀ α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hV_ac : ∀ T ≥ t₀, ODE.IsAbsolutelyContinuousOn V t₀ T)
    (hderiv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      deriv V t ≤ -2 * α * Real.sqrt (V t) + 2 * β) :
    ∀ t ≥ t₀, Real.sqrt (V t) ≤ 2 * β / α + max 0 (Real.sqrt (V t₀) - (α / 2) * (t - t₀)) := by
  intro t ht
  have h1 := sqrt_le_perturbed_of_ac_deriv_le hα hβ hV_ac hderiv t ht
  have hR : 0 ≤ 2 * β / α := div_nonneg (by linarith) hα.le
  rcases max_cases (2 * β / α) (Real.sqrt (V t₀) - (α / 2) * (t - t₀)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax] at h1
    linarith [le_max_left (0 : ℝ) (Real.sqrt (V t₀) - (α / 2) * (t - t₀))]
  · rw [hmax] at h1
    linarith [le_max_right (0 : ℝ) (Real.sqrt (V t₀) - (α / 2) * (t - t₀))]

/-- Finite-time entry into the ultimate ball `√(V(t)) ≤ 2 β / α` under perturbed square-root
dissipation. -/
theorem sqrt_le_radius_of_ac_deriv_le_perturbed {V : ℝ → ℝ} {t₀ α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hV_ac : ∀ T ≥ t₀, ODE.IsAbsolutelyContinuousOn V t₀ T)
    (hderiv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      deriv V t ≤ -2 * α * Real.sqrt (V t) + 2 * β)
    {t : ℝ} (ht : t₀ + 2 * Real.sqrt (V t₀) / α ≤ t) :
    Real.sqrt (V t) ≤ 2 * β / α := by
  have ht₀ : t₀ ≤ t := by
    have : 0 ≤ 2 * Real.sqrt (V t₀) / α := div_nonneg (by positivity) hα.le
    linarith
  have h1 := sqrt_le_perturbed_of_ac_deriv_le hα hβ hV_ac hderiv t ht₀
  have hnonpos : Real.sqrt (V t₀) - (α / 2) * (t - t₀) ≤ 0 := by
    have h1' : 2 * Real.sqrt (V t₀) / α ≤ t - t₀ := by linarith
    have h2 : 2 * Real.sqrt (V t₀) ≤ (t - t₀) * α := (div_le_iff₀ hα).mp h1'
    linarith
  have hR : 0 ≤ 2 * β / α := div_nonneg (by linarith) hα.le
  exact h1.trans (max_le le_rfl (hnonpos.trans hR))

/-! ## 2. Pointwise Filippov Dissipation under Assumption 1 -/

/-- Exact coordinatewise Filippov Lyapunov dissipation inequality under Assumption 1:
`⟪z, H K η⟫ ≤ -(α₁ |z₁| + α₂ |z₂|)` for all `η ∈ Sgn(z)`. -/
theorem inner_avgMatrixCLM_le {g : DuopolyGame} {K₁ K₂ : ℝ} (hA1 : Assumption1 g K₁ K₂)
    {z η : EuclideanSpace ℝ (Fin 2)} (hη : η ∈ ODE.euclideanSetValuedSgn z) :
    inner ℝ z (avgMatrixCLM g K₁ K₂ η) ≤
      -(alpha1 g K₁ K₂ * |z.ofLp 0| + alpha2 g K₁ K₂ * |z.ofLp 1|) := by
  have h0 := ODE.mem_setValuedSgn_iff.mp (hη 0)
  have h1 := ODE.mem_setValuedSgn_iff.mp (hη 1)
  have ⟨hd1, hd2⟩ := hA1.diag_mul_neg
  have hinner : inner ℝ z (avgMatrixCLM g K₁ K₂ η) =
      g.h11₁ * K₁ * (z.ofLp 0 * η.ofLp 0) + g.h12₁ * K₂ * (η.ofLp 1 * z.ofLp 0) +
      g.h21₂ * K₁ * (η.ofLp 0 * z.ofLp 1) + g.h22₂ * K₂ * (z.ofLp 1 * η.ofLp 1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, avgMatrixCLM_def]
    simp only [RCLike.inner_apply, conj_trivial, matToEuclidCLM_apply_zero,
      matToEuclidCLM_apply_one, hessian_mul_gainMatrix_00, hessian_mul_gainMatrix_01,
      hessian_mul_gainMatrix_10, hessian_mul_gainMatrix_11]
    ring
  rw [hinner, h0.2, h1.2, alpha1_eq, alpha2_eq]
  have hab1 : g.h11₁ * K₁ = -|g.h11₁ * K₁| := by rw [abs_of_neg hd1, neg_neg]
  have hab2 : g.h22₂ * K₂ = -|g.h22₂ * K₂| := by rw [abs_of_neg hd2, neg_neg]
  have hc1 : g.h12₁ * K₂ * (η.ofLp 1 * z.ofLp 0) ≤ |g.h12₁ * K₂| * |z.ofLp 0| := by
    calc g.h12₁ * K₂ * (η.ofLp 1 * z.ofLp 0)
        ≤ |g.h12₁ * K₂ * (η.ofLp 1 * z.ofLp 0)| := le_abs_self _
      _ = |g.h12₁ * K₂| * (|η.ofLp 1| * |z.ofLp 0|) := by
          rw [abs_mul (g.h12₁ * K₂), abs_mul (η.ofLp 1)]
      _ ≤ |g.h12₁ * K₂| * (1 * |z.ofLp 0|) := by
          gcongr
          exact h1.1
      _ = |g.h12₁ * K₂| * |z.ofLp 0| := by rw [one_mul]
  have hc2 : g.h21₂ * K₁ * (η.ofLp 0 * z.ofLp 1) ≤ |g.h21₂ * K₁| * |z.ofLp 1| := by
    calc g.h21₂ * K₁ * (η.ofLp 0 * z.ofLp 1)
        ≤ |g.h21₂ * K₁ * (η.ofLp 0 * z.ofLp 1)| := le_abs_self _
      _ = |g.h21₂ * K₁| * (|η.ofLp 0| * |z.ofLp 1|) := by
          rw [abs_mul (g.h21₂ * K₁), abs_mul (η.ofLp 0)]
      _ ≤ |g.h21₂ * K₁| * (1 * |z.ofLp 1|) := by
          gcongr
          exact h0.1
      _ = |g.h21₂ * K₁| * |z.ofLp 1| := by rw [one_mul]
  rw [hab1, hab2]
  simp only [abs_neg, abs_abs]
  linarith

/-- Euclidean-norm Filippov dissipation inequality under Assumption 1:
`⟪z, H K η⟫ ≤ -α₀ ‖z‖` for all `η ∈ Sgn(z)`. -/
theorem inner_avgMatrixCLM_le_neg_alpha0_norm {g : DuopolyGame} {K₁ K₂ : ℝ}
    (hA1 : Assumption1 g K₁ K₂) {z η : EuclideanSpace ℝ (Fin 2)}
    (hη : η ∈ ODE.euclideanSetValuedSgn z) :
    inner ℝ z (avgMatrixCLM g K₁ K₂ η) ≤ -(alpha0 g K₁ K₂) * ‖z‖ := by
  have h1 := inner_avgMatrixCLM_le hA1 hη
  have hα0_pos : 0 < alpha0 g K₁ K₂ := hA1.alpha0_pos
  have hle1 : alpha0 g K₁ K₂ ≤ alpha1 g K₁ K₂ := by rw [alpha0_def]; exact min_le_left _ _
  have hle2 : alpha0 g K₁ K₂ ≤ alpha2 g K₁ K₂ := by rw [alpha0_def]; exact min_le_right _ _
  have hnorm : ‖z‖ ≤ |z.ofLp 0| + |z.ofLp 1| := by
    simpa [Fin.sum_univ_two] using SlidingMode.norm_le_sum_abs z
  have hsum : alpha0 g K₁ K₂ * (|z.ofLp 0| + |z.ofLp 1|) ≤
      alpha1 g K₁ K₂ * |z.ofLp 0| + alpha2 g K₁ K₂ * |z.ofLp 1| := by
    nlinarith [abs_nonneg (z.ofLp 0), abs_nonneg (z.ofLp 1)]
  nlinarith

/-! ## 3. Marchaud Regularity, Global Existence, and Time-Rescaling -/

/-- `avgSetFieldOrig` is a Marchaud map on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMarchaudMap_avgSetFieldOrig (g : DuopolyGame) (K₁ K₂ : ℝ) :
    ODE.IsMarchaudMap (avgSetFieldOrig g K₁ K₂) := by
  simpa [avgSetFieldOrig_def] using
    ODE.isMarchaudMap_image_clm (ODE.isMarchaudMap_euclideanSetValuedSgn (ι := Fin 2))
      (avgMatrixCLM g K₁ K₂)

/-- `avgSetField` is a Marchaud map on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMarchaudMap_avgSetField (g : DuopolyGame) (K₁ K₂ ω : ℝ) :
    ODE.IsMarchaudMap (avgSetField g K₁ K₂ ω) := by
  simpa [avgSetField_def] using
    ODE.isMarchaudMap_image_clm (ODE.isMarchaudMap_euclideanSetValuedSgn (ι := Fin 2))
      ((1 / ω) • avgMatrixCLM g K₁ K₂)

/-- Global existence of Filippov solutions for the unscaled average system from every initial
condition `G₀`. -/
theorem exists_avgFilippovSolOrig (g : DuopolyGame) (K₁ K₂ : ℝ)
    (G₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ G : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsAutFilippovSol (avgSetFieldOrig g K₁ K₂) G₀ G := by
  have hM := isMarchaudMap_avgSetFieldOrig g K₁ K₂
  have hR : 0 ≤ ‖avgMatrixCLM g K₁ K₂‖ * Real.sqrt 2 := by positivity
  have hbdd : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ w ∈ avgSetFieldOrig g K₁ K₂ x,
      ‖w‖ ≤ ‖avgMatrixCLM g K₁ K₂‖ * Real.sqrt 2 := by
    intro x w hw
    rw [mem_avgSetFieldOrig_iff] at hw
    obtain ⟨η, hη, rfl⟩ := hw
    have hηn : ‖η‖ ≤ Real.sqrt 2 := by
      simpa using ODE.norm_le_sqrt_card_of_mem_euclideanSetValuedSgn hη
    exact ((avgMatrixCLM g K₁ K₂).le_opNorm η).trans
      (mul_le_mul_of_nonneg_left hηn (norm_nonneg _))
  obtain ⟨G, hinit, hsol⟩ := ODE.exists_isNonautDiffInclusionSolFrom_affine_marchaud
    (A := (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    hM hR hbdd (t₀ := 0) (g := fun _ ↦ 0)
    (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ ↦ ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩) G₀
  refine ⟨G, ODE.isAutFilippovSol_iff.mpr ⟨hinit, ?_⟩⟩
  rw [ODE.isNonautDiffInclusionSolFrom_iff] at hsol ⊢
  refine ⟨hsol.1, fun T hT ↦ ?_⟩
  obtain ⟨v, hv, hrep, hae⟩ := hsol.2 T hT
  refine ⟨v, hv, hrep, ?_⟩
  filter_upwards [hae] with t ht
  simpa using ht

/-- Global existence of Filippov solutions for the time-scaled average system from every initial
condition `G₀`. -/
theorem exists_avgFilippovSol (g : DuopolyGame) (K₁ K₂ ω : ℝ)
    (G₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ G : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsAutFilippovSol (avgSetField g K₁ K₂ ω) G₀ G := by
  have hM := isMarchaudMap_avgSetField g K₁ K₂ ω
  set L := (1 / ω) • avgMatrixCLM g K₁ K₂
  have hR : 0 ≤ ‖L‖ * Real.sqrt 2 := by positivity
  have hbdd : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ w ∈ avgSetField g K₁ K₂ ω x,
      ‖w‖ ≤ ‖L‖ * Real.sqrt 2 := by
    intro x w hw
    rw [mem_avgSetField_iff] at hw
    obtain ⟨η, hη, rfl⟩ := hw
    have hηn : ‖η‖ ≤ Real.sqrt 2 := by
      simpa using ODE.norm_le_sqrt_card_of_mem_euclideanSetValuedSgn hη
    exact (L.le_opNorm η).trans (mul_le_mul_of_nonneg_left hηn (norm_nonneg _))
  obtain ⟨G, hinit, hsol⟩ := ODE.exists_isNonautDiffInclusionSolFrom_affine_marchaud
    (A := (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    hM hR hbdd (t₀ := 0) (g := fun _ ↦ 0)
    (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ ↦ ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩) G₀
  refine ⟨G, ODE.isAutFilippovSol_iff.mpr ⟨hinit, ?_⟩⟩
  rw [ODE.isNonautDiffInclusionSolFrom_iff] at hsol ⊢
  refine ⟨hsol.1, fun T hT ↦ ?_⟩
  obtain ⟨v, hv, hrep, hae⟩ := hsol.2 T hT
  refine ⟨v, hv, hrep, ?_⟩
  filter_upwards [hae] with t ht
  simpa using ht

/-- Lifting an average pseudogradient Filippov solution `G` via `θ̃ = H⁻¹ G` produces a Filippov
solution of the average parameter-error differential inclusion with `H θ̃(t) = G(t)`. -/
theorem isAutFilippovSol_avgTheta_of_avgG {g : DuopolyGame} {K₁ K₂ ω : ℝ}
    (hA1 : Assumption1 g K₁ K₂) {G₀ : EuclideanSpace ℝ (Fin 2)}
    {G : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ODE.IsAutFilippovSol (avgSetField g K₁ K₂ ω) G₀ G) :
    ODE.IsAutFilippovSol (avgThetaSetField g K₁ K₂ ω) (hessianInvCLM g G₀)
      (fun t ↦ hessianInvCLM g (G t)) ∧
      ∀ t, hessianCLM g (hessianInvCLM g (G t)) = G t := by
  have hcomp : ∀ z, hessianCLM g (hessianInvCLM g z) = z := fun z ↦ by
    have h := congrArg (fun L ↦ L z) hA1.hessianCLM_comp_inv
    simpa using h
  have hinv_avg : ∀ η, hessianInvCLM g (avgMatrixCLM g K₁ K₂ η) = gainCLM K₁ K₂ η := fun η ↦ by
    have h1 : (hessianInvCLM g).comp (avgMatrixCLM g K₁ K₂) = gainCLM K₁ K₂ := by
      rw [hessianInvCLM_def, avgMatrixCLM_def, gainCLM_def, ← matToEuclidCLM_mul,
        ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul g.hessian ((Matrix.isUnit_iff_isUnit_det g.hessian).mp
          hA1.isUnit_hessian),
        Matrix.one_mul]
    exact congrArg (fun L ↦ L η) h1
  refine ⟨ODE.isAutFilippovSol_iff.mpr ⟨by simp [hG.init], ?_⟩, fun t ↦ hcomp (G t)⟩
  rw [ODE.isNonautDiffInclusionSolFrom_iff]
  refine ⟨(hessianInvCLM g).continuous.comp_continuousOn hG.continuousOn, fun T hT ↦ ?_⟩
  obtain ⟨v, hv, hrep, hae⟩ := (ODE.isNonautDiffInclusionSolFrom_iff.mp hG.solFrom).2 T hT
  refine ⟨fun s ↦ hessianInvCLM g (v s),
    ⟨(hessianInvCLM g).integrable_comp hv.1, (hessianInvCLM g).integrable_comp hv.2⟩, ?_, ?_⟩
  · intro t ht
    dsimp only
    rw [hrep t ht, map_add,
      (hessianInvCLM g).intervalIntegral_comp_comm
        (hv.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht)))]
  · filter_upwards [hae] with t ht
    rw [mem_avgSetField_iff] at ht
    obtain ⟨η, hη, hveq⟩ := ht
    rw [mem_avgThetaSetField_iff]
    refine ⟨η, by rwa [hcomp (G t)], ?_⟩
    rw [← hveq, map_smul, hinv_avg η]

private lemma ae_comp_mul_left_Icc {c T : ℝ} (hc : 0 < c) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 (c * T))), P t) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), P (c * s) := by
  rw [ae_restrict_iff' measurableSet_Icc] at h ⊢
  rw [ae_iff] at h ⊢
  have hsub : {s : ℝ | ¬(s ∈ Set.Icc 0 T → P (c * s))} ⊆
      (fun s ↦ c * s) ⁻¹' {t : ℝ | ¬(t ∈ Set.Icc 0 (c * T) → P t)} := by
    intro s hs
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_imp] at hs ⊢
    exact ⟨⟨mul_nonneg hc.le hs.1.1, mul_le_mul_of_nonneg_left hs.1.2 hc.le⟩, hs.2⟩
  refine measure_mono_null hsub ?_
  rw [Real.volume_preimage_mul_left hc.ne', h, mul_zero]

/-- Exact time-rescaling equivalence (`t̄ = ω t`, `ω > 0`) between `avgSetField` and
`avgSetFieldOrig`. -/
theorem isAutFilippovSol_avgSetField_iff_timeScale {g : DuopolyGame} {K₁ K₂ ω : ℝ} (hω : 0 < ω)
    {G₀ : EuclideanSpace ℝ (Fin 2)} {GBar : ℝ → EuclideanSpace ℝ (Fin 2)} :
    ODE.IsAutFilippovSol (avgSetField g K₁ K₂ ω) G₀ GBar ↔
      ODE.IsAutFilippovSol (avgSetFieldOrig g K₁ K₂) G₀ (fun t ↦ GBar (ω * t)) := by
  constructor
  · intro hG
    rw [ODE.isAutFilippovSol_iff]
    refine ⟨by simpa using hG.init, ODE.isNonautDiffInclusionSolFrom_iff.mpr ⟨?_, fun T hT ↦ ?_⟩⟩
    · refine hG.continuousOn.comp (continuous_const.mul continuous_id).continuousOn ?_
      intro t ht
      exact mul_nonneg hω.le ht
    · obtain ⟨v, hv, hrep, hae⟩ :=
        (ODE.isNonautDiffInclusionSolFrom_iff.mp hG.solFrom).2 (ω * T) (mul_pos hω hT)
      refine ⟨fun s ↦ ω • v (ω * s), ?_, ?_, ?_⟩
      · have hv' : IntervalIntegrable (fun s ↦ v (ω * s)) volume 0 T := by
          simpa [hω.ne'] using hv.comp_mul_left (c := ω)
        exact hv'.smul ω
      · intro t ht
        dsimp only
        have hwt : ω * t ∈ Set.Icc 0 (ω * T) :=
          ⟨mul_nonneg hω.le ht.1, mul_le_mul_of_nonneg_left ht.2 hω.le⟩
        rw [mul_zero, hrep (ω * t) hwt]
        congr 1
        rw [intervalIntegral.integral_smul,
          intervalIntegral.integral_comp_mul_left (f := v) (a := 0) (b := t) hω.ne',
          mul_zero, smul_smul, mul_inv_cancel₀ hω.ne', one_smul]
      · have hae' : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
            v (ω * s) ∈ avgSetField g K₁ K₂ ω (GBar (ω * s)) :=
          ae_comp_mul_left_Icc hω hae
        filter_upwards [hae'] with s hs
        rw [mem_avgSetField_iff] at hs
        obtain ⟨η, hη, hveq⟩ := hs
        rw [mem_avgSetFieldOrig_iff]
        refine ⟨η, hη, ?_⟩
        rw [← hveq, smul_smul, one_div, mul_inv_cancel₀ hω.ne', one_smul]
  · intro hG
    rw [ODE.isAutFilippovSol_iff]
    refine ⟨by simpa using hG.init, ODE.isNonautDiffInclusionSolFrom_iff.mpr ⟨?_, fun T hT ↦ ?_⟩⟩
    · have hcont : ContinuousOn (fun tBar ↦ GBar (ω * (tBar / ω))) (Set.Ici 0) :=
        hG.continuousOn.comp (continuous_id.div_const ω).continuousOn
          fun tBar htBar ↦ div_nonneg htBar hω.le
      refine hcont.congr fun tBar _ ↦ ?_
      dsimp only
      rw [mul_div_cancel₀ _ hω.ne']
    · obtain ⟨v, hv, hrep, hae⟩ :=
        (ODE.isNonautDiffInclusionSolFrom_iff.mp hG.solFrom).2 (T / ω) (div_pos hT hω)
      refine ⟨fun s ↦ (1 / ω) • v (s / ω), ?_, ?_, ?_⟩
      · have hinv : ω⁻¹ ≠ 0 := inv_ne_zero hω.ne'
        have hv' : IntervalIntegrable (fun s ↦ v (s / ω)) volume 0 T := by
          have h1 := hv.comp_mul_left (c := ω⁻¹)
          have hfun : (fun s : ℝ ↦ v (ω⁻¹ * s)) = fun s ↦ v (s / ω) := by
            funext s; congr 1; ring
          rw [hfun] at h1
          simpa [div_eq_mul_inv, hω.ne', hinv] using h1
        exact hv'.smul (1 / ω)
      · intro tBar htBar
        dsimp only
        have htw : tBar / ω ∈ Set.Icc 0 (T / ω) :=
          ⟨div_nonneg htBar.1 hω.le, div_le_div_of_nonneg_right htBar.2 hω.le⟩
        have h := hrep (tBar / ω) htw
        dsimp only at h
        rw [mul_div_cancel₀ _ hω.ne', mul_zero] at h
        rw [h]
        congr 1
        rw [intervalIntegral.integral_smul,
          intervalIntegral.integral_comp_div (f := v) (a := 0) (b := tBar) hω.ne',
          zero_div, smul_smul, one_div, inv_mul_cancel₀ hω.ne', one_smul]
      · have hinv_pos : 0 < ω⁻¹ := inv_pos.mpr hω
        have hT_eq : T / ω = ω⁻¹ * T := by ring
        rw [hT_eq] at hae
        have hae' : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
            v (ω⁻¹ * s) ∈ avgSetFieldOrig g K₁ K₂ (GBar (ω * (ω⁻¹ * s))) :=
          ae_comp_mul_left_Icc hinv_pos hae
        filter_upwards [hae'] with s hs
        have hs1 : ω⁻¹ * s = s / ω := by ring
        have hs2 : ω * (ω⁻¹ * s) = s := by field_simp [hω.ne']
        rw [hs2, hs1] at hs
        rw [mem_avgSetFieldOrig_iff] at hs
        obtain ⟨η, hη, hveq⟩ := hs
        rw [mem_avgSetField_iff]
        exact ⟨η, hη, by rw [hveq]⟩

/-! ## 4. Theorem 1 Part I: Finite-Time Sliding-Mode Stability of the Average System -/

/-- Norm comparison bound in original time `t`: for every Filippov solution `G` of the average
system under Assumption 1, `‖G(t)‖ ≤ max 0 (‖G₀‖ - α₀ t)` for all `t ≥ 0`. -/
theorem norm_avgGOrig_le_of_sol {g : DuopolyGame} {K₁ K₂ : ℝ} (hA1 : Assumption1 g K₁ K₂)
    {G₀ : EuclideanSpace ℝ (Fin 2)} {G : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ODE.IsAutFilippovSol (avgSetFieldOrig g K₁ K₂) G₀ G) :
    ∀ t ≥ 0, ‖G t‖ ≤ max 0 (‖G₀‖ - alpha0 g K₁ K₂ * t) := by
  let V : ℝ → ℝ := fun t ↦ ‖G t‖ ^ 2
  have hV_nn : ∀ t ≥ 0, 0 ≤ V t := fun t _ ↦ sq_nonneg _
  have hV_ac : ∀ T ≥ 0, ODE.IsAbsolutelyContinuousOn V 0 T := fun T hT ↦
    ODE.isAbsolutelyContinuousOn_norm_sq hT (hG.solFrom.isAbsolutelyContinuousOn hT)
  have hderiv : ∀ T > 0, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      deriv V t ≤ -2 * alpha0 g K₁ K₂ * Real.sqrt (V t) := by
    intro T hT
    filter_upwards [ODE.ae_deriv_norm_sq hT.le (hG.solFrom.isAbsolutelyContinuousOn hT.le),
      hG.solFrom.ae_hasDerivAt_mem hT.le] with t hdV ⟨_, hmem⟩
    rw [hdV]
    rw [mem_avgSetFieldOrig_iff] at hmem
    obtain ⟨η, hη, hveq⟩ := hmem
    rw [← hveq]
    have hinner := inner_avgMatrixCLM_le_neg_alpha0_norm hA1 hη
    have hsq : Real.sqrt (V t) = ‖G t‖ := Real.sqrt_sq (norm_nonneg _)
    rw [hsq]
    linarith
  intro t ht
  have hle := sqrt_le_sub_of_ac_deriv_le_neg_sqrt hA1.alpha0_pos hV_nn hV_ac hderiv t ht
  simpa [V, hG.init, Real.sqrt_sq (norm_nonneg _)] using hle

/-- Norm comparison bound in scaled time `t̄ = ω t`: `‖Ḡ(t̄)‖ ≤ max 0 (‖G₀‖ - (α₀/ω) t̄)`. -/
theorem norm_avgG_le_of_sol {g : DuopolyGame} {K₁ K₂ ω : ℝ} (hA1 : Assumption1 g K₁ K₂)
    (hω : 0 < ω) {G₀ : EuclideanSpace ℝ (Fin 2)} {GBar : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ODE.IsAutFilippovSol (avgSetField g K₁ K₂ ω) G₀ GBar) :
    ∀ tBar ≥ 0, ‖GBar tBar‖ ≤ max 0 (‖G₀‖ - (alpha0 g K₁ K₂ / ω) * tBar) := by
  have hOrig := (isAutFilippovSol_avgSetField_iff_timeScale hω).mp hG
  intro tBar htBar
  have h := norm_avgGOrig_le_of_sol hA1 hOrig (tBar / ω) (div_nonneg htBar hω.le)
  rw [mul_div_cancel₀ _ hω.ne'] at h
  have hmul : alpha0 g K₁ K₂ * (tBar / ω) = (alpha0 g K₁ K₂ / ω) * tBar := by ring
  rwa [hmul] at h

/-- Lyapunov stability of the origin for the unscaled average Filippov system under Assumption 1.
-/
theorem isLyapunovStableOrigin_avgSetFieldOrig {g : DuopolyGame} {K₁ K₂ : ℝ}
    (hA1 : Assumption1 g K₁ K₂) :
    ODE.IsLyapunovStableOrigin (avgSetFieldOrig g K₁ K₂) := by
  apply ODE.isLyapunovStableOrigin_of_norm_le_init
  · rw [mem_avgSetFieldOrig_iff]
    exact ⟨0, fun i ↦ by simp, by simp⟩
  · intro x₀ G hG t ht
    have h := norm_avgGOrig_le_of_sol hA1 hG t ht
    have hsub : ‖x₀‖ - alpha0 g K₁ K₂ * t ≤ ‖x₀‖ := by
      have : 0 ≤ alpha0 g K₁ K₂ * t := mul_nonneg hA1.alpha0_pos.le ht
      linarith
    exact h.trans (max_le (norm_nonneg _) hsub)

/-- Lyapunov stability of the origin for the time-scaled average Filippov system under
Assumption 1. -/
theorem isLyapunovStableOrigin_avgSetField {g : DuopolyGame} {K₁ K₂ ω : ℝ}
    (hA1 : Assumption1 g K₁ K₂) (hω : 0 < ω) :
    ODE.IsLyapunovStableOrigin (avgSetField g K₁ K₂ ω) := by
  apply ODE.isLyapunovStableOrigin_of_norm_le_init
  · rw [mem_avgSetField_iff]
    exact ⟨0, fun i ↦ by simp, by simp⟩
  · intro x₀ GBar hG tBar htBar
    have h := norm_avgG_le_of_sol hA1 hω hG tBar htBar
    have hsub : ‖x₀‖ - (alpha0 g K₁ K₂ / ω) * tBar ≤ ‖x₀‖ := by
      have : 0 ≤ (alpha0 g K₁ K₂ / ω) * tBar :=
        mul_nonneg (div_nonneg hA1.alpha0_pos.le hω.le) htBar
      linarith
    exact h.trans (max_le (norm_nonneg _) hsub)

/-- Whenever `G(0) ≠ 0`, a continuous trajectory that settles in finite time has strictly positive
settling time `0 < ODE.trajSettlingTime G`. -/
theorem trajSettlingTime_pos_of_ne_zero {G : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn G (Set.Ici 0)) (hex : ∃ τ, ODE.SettlesBy G τ) (hne : G 0 ≠ 0) :
    0 < ODE.trajSettlingTime G := by
  refine lt_of_le_of_ne (ODE.trajSettlingTime_nonneg G) fun h0 ↦ hne ?_
  exact ((ODE.trajSettlingTime_eq_zero_iff hcont hex).mp h0.symm) 0 le_rfl

/-- **Theorem 1 Part I (original time `t`)**: under Assumption 1, every Filippov solution `G` of
the average pseudogradient dynamics settles onto the ideal sliding manifold `G(t) ≡ 0` at finite
time `t_s = ODE.trajSettlingTime G ≤ ‖G₀‖ / α₀` (with `0 < t_s` when `G₀ ≠ 0`), and the
corresponding average parameter error `θ̃ᵃᵛ(t) = H⁻¹ G(t)` satisfies
`‖θ̃ᵃᵛ(t)‖ ≤ M_θ ‖θ̃ᵃᵛ(0)‖ - m t` on `[0, t_s)` and `θ̃ᵃᵛ(t) = 0` on `[t_s, ∞)`, where
`M_θ = ‖H⁻¹‖ ‖H‖` depends only on `H` and `m = ‖H⁻¹‖ α₀ > 0`. -/
theorem avg_finiteTime_sliding_orig {g : DuopolyGame} {K₁ K₂ : ℝ} (hA1 : Assumption1 g K₁ K₂)
    {G₀ : EuclideanSpace ℝ (Fin 2)} {G : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ODE.IsAutFilippovSol (avgSetFieldOrig g K₁ K₂) G₀ G) :
    let t_s := ODE.trajSettlingTime G
    let θTilde := fun t ↦ hessianInvCLM g (G t)
    let M_θ := ‖hessianInvCLM g‖ * ‖hessianCLM g‖
    let m := ‖hessianInvCLM g‖ * alpha0 g K₁ K₂
    (0 ≤ t_s ∧ t_s ≤ ‖G₀‖ / alpha0 g K₁ K₂) ∧
    (G₀ ≠ 0 → 0 < t_s) ∧
    0 < m ∧
    (∀ t ≥ t_s, G t = 0) ∧
    (∀ t ∈ Set.Ico 0 t_s, ‖G t‖ ≤ ‖G₀‖ - alpha0 g K₁ K₂ * t) ∧
    (∀ t ∈ Set.Ico 0 t_s, ‖θTilde t‖ ≤ M_θ * ‖θTilde 0‖ - m * t) ∧
    (∀ t ≥ t_s, θTilde t = 0) := by
  intro t_s θTilde M_θ m
  have hα0 : 0 < alpha0 g K₁ K₂ := hA1.alpha0_pos
  have hsettle1 : ODE.SettlesBy G (‖G₀‖ / alpha0 g K₁ K₂) := by
    refine ODE.settlesBy_iff.mpr ⟨div_nonneg (norm_nonneg _) hα0.le, fun t ht ↦ ?_⟩
    have hle := norm_avgGOrig_le_of_sol hA1 hG t (le_trans (div_nonneg (norm_nonneg _) hα0.le) ht)
    have hnp : ‖G₀‖ - alpha0 g K₁ K₂ * t ≤ 0 := by
      have : ‖G₀‖ ≤ t * alpha0 g K₁ K₂ := (div_le_iff₀ hα0).mp ht
      linarith
    rw [max_eq_left hnp] at hle
    exact norm_le_zero_iff.mp hle
  have hts_nn : 0 ≤ t_s := ODE.trajSettlingTime_nonneg G
  have hts_le : t_s ≤ ‖G₀‖ / alpha0 g K₁ K₂ := ODE.trajSettlingTime_le_of_settlesBy hsettle1
  have hts_settle : ODE.SettlesBy G t_s :=
    ODE.settlesBy_trajSettlingTime hG.continuousOn ⟨_, hsettle1⟩
  have hG_Ico : ∀ t ∈ Set.Ico 0 t_s, ‖G t‖ ≤ ‖G₀‖ - alpha0 g K₁ K₂ * t := by
    intro t ht
    have hle := norm_avgGOrig_le_of_sol hA1 hG t ht.1
    have hpos : 0 ≤ ‖G₀‖ - alpha0 g K₁ K₂ * t := by
      have ht1 : t ≤ ‖G₀‖ / alpha0 g K₁ K₂ := ht.2.le.trans hts_le
      have : alpha0 g K₁ K₂ * t ≤ ‖G₀‖ := by
        rw [mul_comm]
        exact (le_div_iff₀ hα0).mp ht1
      linarith
    rwa [max_eq_right hpos] at hle
  have hG₀_eq : G₀ = hessianCLM g (θTilde 0) := by
    have h := congrArg (fun L ↦ L G₀) hA1.hessianCLM_comp_inv
    simpa [θTilde, hG.init] using h.symm
  have hG₀_le : ‖G₀‖ ≤ ‖hessianCLM g‖ * ‖θTilde 0‖ := by
    rw [hG₀_eq]
    exact (hessianCLM g).le_opNorm (θTilde 0)
  refine ⟨⟨hts_nn, hts_le⟩,
    fun hne ↦ trajSettlingTime_pos_of_ne_zero hG.continuousOn ⟨_, hsettle1⟩ (by rwa [hG.init]),
    mul_pos hA1.hessianInvCLM_norm_pos hα0,
    fun t ht ↦ hts_settle.apply_eq_zero ht,
    hG_Ico,
    fun t ht ↦ ?_,
    fun t ht ↦ by simp [θTilde, hts_settle.apply_eq_zero ht]⟩
  calc
    ‖θTilde t‖ ≤ ‖hessianInvCLM g‖ * ‖G t‖ := (hessianInvCLM g).le_opNorm (G t)
    _ ≤ ‖hessianInvCLM g‖ * (‖G₀‖ - alpha0 g K₁ K₂ * t) :=
        mul_le_mul_of_nonneg_left (hG_Ico t ht) (norm_nonneg _)
    _ ≤ ‖hessianInvCLM g‖ * (‖hessianCLM g‖ * ‖θTilde 0‖ - alpha0 g K₁ K₂ * t) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = M_θ * ‖θTilde 0‖ - m * t := by ring

/-- **Theorem 1 Part I (scaled time `t̄ = ω t`)**: matching
`\label{eq:tildeTheta_1_20240514}`–`\label{eq:tildeTheta_2_20240514}` with settling time
`t̄_s ≤ ω ‖G₀‖ / α₀`. -/
theorem avg_finiteTime_sliding_scaled {g : DuopolyGame} {K₁ K₂ ω : ℝ} (hA1 : Assumption1 g K₁ K₂)
    (hω : 0 < ω) {G₀ : EuclideanSpace ℝ (Fin 2)} {GBar : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ODE.IsAutFilippovSol (avgSetField g K₁ K₂ ω) G₀ GBar) :
    let tBar_s := ODE.trajSettlingTime GBar
    let θTildeBar := fun tBar ↦ hessianInvCLM g (GBar tBar)
    let M_θ := ‖hessianInvCLM g‖ * ‖hessianCLM g‖
    let m := ‖hessianInvCLM g‖ * alpha0 g K₁ K₂
    (0 ≤ tBar_s ∧ tBar_s ≤ ω * ‖G₀‖ / alpha0 g K₁ K₂) ∧
    (G₀ ≠ 0 → 0 < tBar_s) ∧
    (∀ tBar ≥ tBar_s, GBar tBar = 0) ∧
    (∀ tBar ∈ Set.Ico 0 tBar_s, ‖GBar tBar‖ ≤ ‖G₀‖ - (alpha0 g K₁ K₂ / ω) * tBar) ∧
    (∀ tBar ∈ Set.Ico 0 tBar_s, ‖θTildeBar tBar‖ ≤ M_θ * ‖θTildeBar 0‖ - (m / ω) * tBar) ∧
    (∀ tBar ≥ tBar_s, θTildeBar tBar = 0) := by
  intro tBar_s θTildeBar M_θ m
  have hα0 : 0 < alpha0 g K₁ K₂ := hA1.alpha0_pos
  have hαω : 0 < alpha0 g K₁ K₂ / ω := div_pos hα0 hω
  have hsettle1 : ODE.SettlesBy GBar (ω * ‖G₀‖ / alpha0 g K₁ K₂) := by
    have hnn : 0 ≤ ω * ‖G₀‖ / alpha0 g K₁ K₂ := div_nonneg (mul_nonneg hω.le (norm_nonneg _)) hα0.le
    refine ODE.settlesBy_iff.mpr ⟨hnn, fun tBar htBar ↦ ?_⟩
    have hle := norm_avgG_le_of_sol hA1 hω hG tBar (hnn.trans htBar)
    have hnp : ‖G₀‖ - (alpha0 g K₁ K₂ / ω) * tBar ≤ 0 := by
      have h1 : ω * ‖G₀‖ ≤ tBar * alpha0 g K₁ K₂ := (div_le_iff₀ hα0).mp htBar
      have h2 : ‖G₀‖ ≤ (alpha0 g K₁ K₂ / ω) * tBar := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hω]
        linarith
      linarith
    rw [max_eq_left hnp] at hle
    exact norm_le_zero_iff.mp hle
  have hts_nn : 0 ≤ tBar_s := ODE.trajSettlingTime_nonneg GBar
  have hts_le : tBar_s ≤ ω * ‖G₀‖ / alpha0 g K₁ K₂ := ODE.trajSettlingTime_le_of_settlesBy hsettle1
  have hts_settle : ODE.SettlesBy GBar tBar_s :=
    ODE.settlesBy_trajSettlingTime hG.continuousOn ⟨_, hsettle1⟩
  have hG_Ico : ∀ tBar ∈ Set.Ico 0 tBar_s, ‖GBar tBar‖ ≤ ‖G₀‖ - (alpha0 g K₁ K₂ / ω) * tBar := by
    intro tBar htBar
    have hle := norm_avgG_le_of_sol hA1 hω hG tBar htBar.1
    have hpos : 0 ≤ ‖G₀‖ - (alpha0 g K₁ K₂ / ω) * tBar := by
      have ht1 : tBar ≤ ω * ‖G₀‖ / alpha0 g K₁ K₂ := htBar.2.le.trans hts_le
      have h1 : alpha0 g K₁ K₂ * tBar ≤ ω * ‖G₀‖ := by
        rw [mul_comm]
        exact (le_div_iff₀ hα0).mp ht1
      have h2 : (alpha0 g K₁ K₂ / ω) * tBar ≤ ‖G₀‖ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hω]
        linarith
      linarith
    rwa [max_eq_right hpos] at hle
  have hG₀_eq : G₀ = hessianCLM g (θTildeBar 0) := by
    have h := congrArg (fun L ↦ L G₀) hA1.hessianCLM_comp_inv
    simpa [θTildeBar, hG.init] using h.symm
  have hG₀_le : ‖G₀‖ ≤ ‖hessianCLM g‖ * ‖θTildeBar 0‖ := by
    rw [hG₀_eq]
    exact (hessianCLM g).le_opNorm (θTildeBar 0)
  refine ⟨⟨hts_nn, hts_le⟩,
    fun hne ↦ trajSettlingTime_pos_of_ne_zero hG.continuousOn ⟨_, hsettle1⟩ (by rwa [hG.init]),
    fun tBar htBar ↦ hts_settle.apply_eq_zero htBar,
    hG_Ico,
    fun tBar htBar ↦ ?_,
    fun tBar htBar ↦ by simp [θTildeBar, hts_settle.apply_eq_zero htBar]⟩
  calc
    ‖θTildeBar tBar‖ ≤ ‖hessianInvCLM g‖ * ‖GBar tBar‖ := (hessianInvCLM g).le_opNorm (GBar tBar)
    _ ≤ ‖hessianInvCLM g‖ * (‖G₀‖ - (alpha0 g K₁ K₂ / ω) * tBar) :=
        mul_le_mul_of_nonneg_left (hG_Ico tBar htBar) (norm_nonneg _)
    _ ≤ ‖hessianInvCLM g‖ * (‖hessianCLM g‖ * ‖θTildeBar 0‖ - (alpha0 g K₁ K₂ / ω) * tBar) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = M_θ * ‖θTildeBar 0‖ - (m / ω) * tBar := by ring

end

end Papers.arxiv_2405_15762
