module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Aigner, Marcus Waurick, "A simple
   way to well-posedness in H1 of a delay differential equation from cell biology",
   arXiv:2406.06630, https://arxiv.org/abs/2406.06630, DOI:
   https://doi.org/10.1016/j.jde.2025.113241. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SobolevDelay.Basic
public import Papers.arxiv_2406_06630.Assumptions
public import Papers.arxiv_2406_06630.Characteristics

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# State-Dependent Maturation Delay and Delayed Evaluation in $H^1$

Given `IsBasicAssumptions I J x₁ x₂ b ε K q β d g` with backward time horizon $h = b / K$,
this module constructs and analyzes the state-dependent maturation delay $\tau(\varphi) \in (0, h)$
solving $y_\varphi(\tau(\varphi)) = x_1$, lifts it to $H^1(-h, 0; \mathbb{R})$ as
`maturationDelayH1`, proves global Lipschitz continuity of $\tau$ on $H^1(-h, 0; I)$, proves
Lipschitz continuity of the delayed evaluation $\varphi \mapsto \varphi(-\tau(\varphi))$ on the
bounded weak-derivative slices $V_\alpha \cap H^1(-h, 0; I)$, and verifies non-constancy on the
Hill-type biological maturation speed `bioMaturationSpeed`.

## Main declarations

* `Papers.arxiv_2406_06630.existsUnique_charFlow_eq`,
  `Papers.arxiv_2406_06630.maturationDelay`,
  `Papers.arxiv_2406_06630.maturationDelay_def`,
  `Papers.arxiv_2406_06630.maturationDelay_mem_Ioo`,
  `Papers.arxiv_2406_06630.maturationDelay_mem_Icc`,
  `Papers.arxiv_2406_06630.charFlow_maturationDelay_eq`,
  `Papers.arxiv_2406_06630.maturationDelay_pos`,
  `Papers.arxiv_2406_06630.maturationDelay_lt_horizon`,
  `Papers.arxiv_2406_06630.eq_maturationDelay_of_charFlow_eq`,
  `Papers.arxiv_2406_06630.maturationDelay_integral_eq`: implicit definition `\label{Eqtau}`
  and interval properties of $\tau(\varphi)$ on $C([-h, 0], I)$.
* `Papers.arxiv_2406_06630.eps_mul_abs_maturationDelay_sub_le`,
  `Papers.arxiv_2406_06630.abs_maturationDelay_sub_le_C0`: continuous-dependence bounds for
  $\tau$ in $C([-h, 0], \mathbb{R})$.
* `Papers.arxiv_2406_06630.maturationDelayH1`,
  `Papers.arxiv_2406_06630.maturationDelayH1_def`,
  `Papers.arxiv_2406_06630.maturationDelayH1_eq`,
  `Papers.arxiv_2406_06630.maturationDelayH1_mem_Icc`,
  `Papers.arxiv_2406_06630.maturationDelayH1_mem_Ioo`,
  `Papers.arxiv_2406_06630.abs_maturationDelayH1_sub_le`,
  `Papers.arxiv_2406_06630.lipschitzOnWith_maturationDelayH1`,
  `Papers.arxiv_2406_06630.lipschitzWith_maturationDelayH1`: Lipschitz continuity of $\tau$ in
  $H^1(-h, 0)$.
* `Papers.arxiv_2406_06630.evalMaturationDelay`,
  `Papers.arxiv_2406_06630.evalMaturationDelay_apply`,
  `Papers.arxiv_2406_06630.evalMaturationDelay_def`,
  `Papers.arxiv_2406_06630.evalMaturationDelay_mem_I`,
  `Papers.arxiv_2406_06630.evalMaturationDelay_lipschitzOn_hasBoundedWeakDeriv`,
  `Papers.arxiv_2406_06630.lipschitzOnWith_evalMaturationDelay_hasBoundedWeakDeriv`: delayed
  evaluation $\varphi \mapsto \varphi(-\tau(\varphi))$ on $V_\alpha$.
* `Papers.arxiv_2406_06630.maturationDelay_bio_zero`,
  `Papers.arxiv_2406_06630.maturationDelay_bio_one`,
  `Papers.arxiv_2406_06630.maturationDelay_bio_zero_ne_one`: concrete Hill-type values and
  non-constancy witness.

## Source correspondence

* Source: Bernhard Aigner and Marcus Waurick, *A simple way to well-posedness in $H^1$ of a delay
  differential equation from cell biology*, `arXiv:2406.06630`.
* `\label{Eqtau}` (lines 159–162), `\label{ywelldefined}` (Remark 2.5, lines 287–295):
  `existsUnique_charFlow_eq`, `maturationDelay`.
* `\label{tauLip}` (Lemma 3.6, lines 412–442): `abs_maturationDelayH1_sub_le`,
  `lipschitzOnWith_maturationDelayH1`, `lipschitzWith_maturationDelayH1`.
* `\label{evtauLip}` (Corollary 3.7, lines 445–455): `evalMaturationDelay`,
  `evalMaturationDelay_lipschitzOn_hasBoundedWeakDeriv`,
  `lipschitzOnWith_evalMaturationDelay_hasBoundedWeakDeriv`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_06630

local instance instArxiv2406MaturationDelayIsFiniteMeasureRestrictIoo (a b : ℝ) :
    IsFiniteMeasure
      (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-! ### 1. State-Dependent Maturation Delay $\tau(\varphi)$ `\label{Eqtau}` -/

section MaturationDelay

variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
  (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)

/-- Existence and uniqueness of the maturation delay $\tau(\varphi) \in (0, h)$ satisfying
`charFlow h_basic φ hφI τ = x₁`. -/
theorem existsUnique_charFlow_eq (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) :
    ∃! s ∈ Ioo 0 (maturationHorizon b K), charFlow h_basic φ hφI s = x₁ := by
  have hx₁_mem : x₁ ∈ Icc (charFlow h_basic φ hφI (maturationHorizon b K))
      (charFlow h_basic φ hφI 0) := by
    rw [charFlow_zero]; exact ⟨(charFlow_at_horizon_lt h_basic φ hφI).le, h_basic.lt_x.le⟩
  obtain ⟨s, hs_Icc, hs_eq⟩ :=
    intermediate_value_Icc' h_basic.pos_horizon.le (continuousOn_charFlow h_basic φ hφI) hx₁_mem
  have hs_ne0 : s ≠ 0 := fun h0 ↦ by rw [h0, charFlow_zero] at hs_eq; linarith [h_basic.lt_x]
  have hs_ne_h : s ≠ maturationHorizon b K := fun hh ↦ by
    rw [hh] at hs_eq; linarith [charFlow_at_horizon_lt h_basic φ hφI]
  have hs_Ioo : s ∈ Ioo 0 (maturationHorizon b K) :=
    ⟨lt_of_le_of_ne hs_Icc.1 hs_ne0.symm, lt_of_le_of_ne hs_Icc.2 hs_ne_h⟩
  refine ⟨s, ⟨hs_Ioo, hs_eq⟩, fun t ⟨ht_Ioo, ht_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_charFlow h_basic φ hφI).injOn
    (Ioo_subset_Icc_self ht_Ioo) (Ioo_subset_Icc_self hs_Ioo) (ht_eq.trans hs_eq.symm)

/-- State-dependent maturation delay $\tau(\varphi) \in (0, h)$ defined by
`charFlow h_basic φ hφI (maturationDelay h_basic φ hφI) = x₁`. -/
def maturationDelay (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) : ℝ :=
  (existsUnique_charFlow_eq h_basic φ hφI).choose

variable (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
  (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I)

/-- Definitional unfolding lemma for `maturationDelay`. -/
theorem maturationDelay_def :
    maturationDelay h_basic φ hφI = (existsUnique_charFlow_eq h_basic φ hφI).choose := by rfl

/-- `maturationDelay` lies strictly inside `(0, h)`. -/
theorem maturationDelay_mem_Ioo :
    maturationDelay h_basic φ hφI ∈ Ioo 0 (maturationHorizon b K) :=
  (existsUnique_charFlow_eq h_basic φ hφI).choose_spec.1.1

/-- `maturationDelay` lies in `[0, h]`. -/
theorem maturationDelay_mem_Icc :
    maturationDelay h_basic φ hφI ∈ Icc 0 (maturationHorizon b K) :=
  Ioo_subset_Icc_self (maturationDelay_mem_Ioo h_basic φ hφI)

/-- Defining characteristic endpoint `charFlow h_basic φ hφI (maturationDelay h_basic φ hφI) = x₁`.
-/
@[simp, grind =]
theorem charFlow_maturationDelay_eq :
    charFlow h_basic φ hφI (maturationDelay h_basic φ hφI) = x₁ :=
  (existsUnique_charFlow_eq h_basic φ hφI).choose_spec.1.2

/-- Strict positivity `0 < maturationDelay h_basic φ hφI`. -/
theorem maturationDelay_pos : 0 < maturationDelay h_basic φ hφI :=
  (maturationDelay_mem_Ioo h_basic φ hφI).1

/-- Strict horizon bound `maturationDelay h_basic φ hφI < maturationHorizon b K`. -/
theorem maturationDelay_lt_horizon :
    maturationDelay h_basic φ hφI < maturationHorizon b K :=
  (maturationDelay_mem_Ioo h_basic φ hφI).2

/-- Any `s ∈ [0, h]` satisfying `charFlow h_basic φ hφI s = x₁` equals `maturationDelay`. -/
theorem eq_maturationDelay_of_charFlow_eq {s : ℝ} (hs : s ∈ Icc 0 (maturationHorizon b K))
    (hseq : charFlow h_basic φ hφI s = x₁) :
    s = maturationDelay h_basic φ hφI :=
  (strictAntiOn_charFlow h_basic φ hφI).injOn hs (maturationDelay_mem_Icc h_basic φ hφI)
    (hseq.trans (charFlow_maturationDelay_eq h_basic φ hφI).symm)

/-- Integral characterization `x₂ - x₁ = ∫ s in 0..τ(φ), g (y_φ s, φ (backTime h s))`. -/
theorem maturationDelay_integral_eq :
    x₂ - x₁ = ∫ s in (0 : ℝ)..maturationDelay h_basic φ hφI,
      g (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)) := by
  have heq := charFlow_integral_eq h_basic φ hφI (maturationDelay_mem_Icc h_basic φ hφI)
  rw [charFlow_maturationDelay_eq] at heq
  linarith

private lemma eps_mul_abs_maturationDelay_sub_le_ordered
    {φ ψ : C(Icc (-maturationHorizon b K) 0, ℝ)}
    {hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I}
    {hψI : ∀ s : Icc (-maturationHorizon b K) 0, ψ s ∈ I} {L_g : ℝ≥0}
    (hg_lip : LipschitzOnWith L_g g (J ×ˢ I))
    (hle : maturationDelay h_basic ψ hψI ≤ maturationDelay h_basic φ hφI) :
    ε * |maturationDelay h_basic φ hφI - maturationDelay h_basic ψ hψI| ≤
      (L_g : ℝ) ^ 2 * (∫ t in (0 : ℝ)..maturationHorizon b K, t * Real.exp ((L_g : ℝ) * t)) *
          ‖φ - ψ‖ +
        (L_g : ℝ) * ∫ t in (0 : ℝ)..maturationHorizon b K,
          |φ (backTime h_basic.pos_horizon.le t) - ψ (backTime h_basic.pos_horizon.le t)| := by
  set τ₁ := maturationDelay h_basic φ hφI
  set τ₂ := maturationDelay h_basic ψ hψI
  have hτ₁_Icc := maturationDelay_mem_Icc h_basic φ hφI
  have hτ₂_Icc := maturationDelay_mem_Icc h_basic ψ hψI
  have h0_Icc : (0 : ℝ) ∈ Icc 0 (maturationHorizon b K) := left_mem_Icc.mpr h_basic.pos_horizon.le
  let fφ : ℝ → ℝ := fun r ↦ g (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r))
  let fψ : ℝ → ℝ := fun r ↦ g (charFlow h_basic ψ hψI r, ψ (backTime h_basic.pos_horizon.le r))
  have hint_φ_τ₁ := intervalIntegrable_g_charFlow h_basic φ hφI h0_Icc hτ₁_Icc hτ₁_Icc.1
  have hint_ψ_τ₁ := intervalIntegrable_g_charFlow h_basic ψ hψI h0_Icc hτ₁_Icc hτ₁_Icc.1
  have hint_ψ_τ₂ := intervalIntegrable_g_charFlow h_basic ψ hψI h0_Icc hτ₂_Icc hτ₂_Icc.1
  have hint_ψ_21 := intervalIntegrable_g_charFlow h_basic ψ hψI hτ₂_Icc hτ₁_Icc hle
  have h_eq_int : ∫ r in (0 : ℝ)..τ₁, fφ r = ∫ r in (0 : ℝ)..τ₂, fψ r := by
    have h1 := maturationDelay_integral_eq h_basic φ hφI
    have h2 := maturationDelay_integral_eq h_basic ψ hψI
    change x₂ - x₁ = ∫ r in (0 : ℝ)..τ₁, fφ r at h1
    change x₂ - x₁ = ∫ r in (0 : ℝ)..τ₂, fψ r at h2
    exact h1.symm.trans h2
  have h_sub_eq : ∫ r in τ₂..τ₁, fψ r = ∫ r in (0 : ℝ)..τ₁, (fψ r - fφ r) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (f := fψ) hint_ψ_τ₂ hint_ψ_21
    have hsub_int := intervalIntegral.integral_sub (f := fψ) (g := fφ) hint_ψ_τ₁ hint_φ_τ₁
    change (∫ r in (0 : ℝ)..τ₂, fψ r) + ∫ r in τ₂..τ₁, fψ r = ∫ r in (0 : ℝ)..τ₁, fψ r at hsplit
    change ∫ r in (0 : ℝ)..τ₁, (fψ r - fφ r) =
      (∫ r in (0 : ℝ)..τ₁, fψ r) - ∫ r in (0 : ℝ)..τ₁, fφ r at hsub_int
    linarith
  have hε_le : ε * |τ₁ - τ₂| ≤ ∫ r in τ₂..τ₁, fψ r := by
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hmono := intervalIntegral.integral_mono_on (f := fun _ ↦ ε) (g := fψ) hle
      intervalIntegrable_const hint_ψ_21 fun r hr ↦ h_basic.eps_le_g
        (charFlow_mem_closedBall h_basic ψ hψI (Icc_subset_Icc hτ₂_Icc.1 hτ₁_Icc.2 hr)) (hψI _)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (τ₁ - τ₂) ε] using hmono
  have hint_phi : IntervalIntegrable (fun t : ℝ ↦
      |φ (backTime h_basic.pos_horizon.le t) - ψ (backTime h_basic.pos_horizon.le t)|)
      volume 0 (maturationHorizon b K) :=
    (((φ - ψ).continuous.comp
      (continuous_backTime h_basic.pos_horizon.le)).abs).intervalIntegrable _ _
  have hint_exp : IntervalIntegrable (fun t : ℝ ↦ t * Real.exp ((L_g : ℝ) * t))
      volume 0 (maturationHorizon b K) :=
    (continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hτ₁_uIcc : τ₁ ∈ uIcc 0 (maturationHorizon b K) :=
    (uIcc_of_le h_basic.pos_horizon.le).symm ▸ hτ₁_Icc
  have h_bound_τ₁ : ∫ r in (0 : ℝ)..τ₁, (fψ r - fφ r) ≤
      ∫ r in (0 : ℝ)..τ₁, ((L_g : ℝ) ^ 2 * ‖φ - ψ‖ * (r * Real.exp ((L_g : ℝ) * r)) +
        (L_g : ℝ) * |φ (backTime h_basic.pos_horizon.le r) -
          ψ (backTime h_basic.pos_horizon.le r)|) := by
    refine intervalIntegral.integral_mono_on hτ₁_Icc.1 (hint_ψ_τ₁.sub hint_φ_τ₁)
      (((hint_exp.mono_set (uIcc_subset_uIcc_left hτ₁_uIcc)).const_mul _).add
        ((hint_phi.mono_set (uIcc_subset_uIcc_left hτ₁_uIcc)).const_mul _)) fun r hr ↦ ?_
    have hr_h : r ∈ Icc 0 (maturationHorizon b K) := Icc_subset_Icc_right hτ₁_Icc.2 hr
    have hdist := hg_lip.dist_le_mul
      (charFlow h_basic ψ hψI r, ψ (backTime h_basic.pos_horizon.le r))
      ⟨charFlow_mem_J h_basic ψ hψI hr_h, hψI _⟩
      (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r))
      ⟨charFlow_mem_J h_basic φ hφI hr_h, hφI _⟩
    rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
    have hmax : max |charFlow h_basic ψ hψI r - charFlow h_basic φ hφI r|
        |ψ (backTime h_basic.pos_horizon.le r) - φ (backTime h_basic.pos_horizon.le r)| ≤
        (L_g : ℝ) * ‖φ - ψ‖ * r * Real.exp ((L_g : ℝ) * r) +
          |φ (backTime h_basic.pos_horizon.le r) -
            ψ (backTime h_basic.pos_horizon.le r)| := by
      refine max_le ?_ ?_
      · rw [abs_sub_comm]
        linarith [abs_charFlow_sub_le h_basic φ ψ hφI hψI hg_lip hr_h,
          abs_nonneg (φ (backTime h_basic.pos_horizon.le r) -
            ψ (backTime h_basic.pos_horizon.le r))]
      · rw [abs_sub_comm]
        have hr0 : 0 ≤ r := hr.1
        linarith [show 0 ≤ (L_g : ℝ) * ‖φ - ψ‖ * r * Real.exp ((L_g : ℝ) * r) by positivity]
    have hmul := (le_abs_self _).trans
      (hdist.trans (mul_le_mul_of_nonneg_left hmax L_g.coe_nonneg))
    calc fψ r - fφ r ≤ (L_g : ℝ) * ((L_g : ℝ) * ‖φ - ψ‖ * r * Real.exp ((L_g : ℝ) * r) +
          |φ (backTime h_basic.pos_horizon.le r) -
            ψ (backTime h_basic.pos_horizon.le r)|) := hmul
      _ = (L_g : ℝ) ^ 2 * ‖φ - ψ‖ * (r * Real.exp ((L_g : ℝ) * r)) +
          (L_g : ℝ) * |φ (backTime h_basic.pos_horizon.le r) -
            ψ (backTime h_basic.pos_horizon.le r)| := by ring
  have h_mono_h : ∫ r in (0 : ℝ)..τ₁, ((L_g : ℝ) ^ 2 * ‖φ - ψ‖ * (r * Real.exp ((L_g : ℝ) * r)) +
      (L_g : ℝ) * |φ (backTime h_basic.pos_horizon.le r) -
        ψ (backTime h_basic.pos_horizon.le r)|) ≤
      ∫ r in (0 : ℝ)..maturationHorizon b K,
        ((L_g : ℝ) ^ 2 * ‖φ - ψ‖ * (r * Real.exp ((L_g : ℝ) * r)) +
          (L_g : ℝ) * |φ (backTime h_basic.pos_horizon.le r) -
            ψ (backTime h_basic.pos_horizon.le r)|) := by
    refine intervalIntegral.integral_mono_interval (μ := volume) le_rfl hτ₁_Icc.1 hτ₁_Icc.2
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
      ((hint_exp.const_mul _).add (hint_phi.const_mul _))
    have hr0 : 0 ≤ r := hr.1.le
    positivity
  rw [intervalIntegral.integral_add (hint_exp.const_mul _) (hint_phi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h_mono_h
  have heq_alg : (L_g : ℝ) ^ 2 * ‖φ - ψ‖ *
        ∫ t in (0 : ℝ)..maturationHorizon b K, t * Real.exp ((L_g : ℝ) * t) =
      (L_g : ℝ) ^ 2 * (∫ t in (0 : ℝ)..maturationHorizon b K, t * Real.exp ((L_g : ℝ) * t)) *
        ‖φ - ψ‖ := by ring
  linarith [hε_le, h_sub_eq, h_bound_τ₁, h_mono_h, heq_alg]

/-- Symmetric integral estimate for `ε * |maturationDelay φ - maturationDelay ψ|`, specializing
both to `C([-h, 0], ℝ)` and to `H¹(-h, 0)`. -/
theorem eps_mul_abs_maturationDelay_sub_le
    (φ ψ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I)
    (hψI : ∀ s : Icc (-maturationHorizon b K) 0, ψ s ∈ I) {L_g : ℝ≥0}
    (hg_lip : LipschitzOnWith L_g g (J ×ˢ I)) :
    ε * |maturationDelay h_basic φ hφI - maturationDelay h_basic ψ hψI| ≤
      (L_g : ℝ) ^ 2 * (∫ t in (0 : ℝ)..maturationHorizon b K, t * Real.exp ((L_g : ℝ) * t)) *
          ‖φ - ψ‖ +
        (L_g : ℝ) * ∫ t in (0 : ℝ)..maturationHorizon b K,
          |φ (backTime h_basic.pos_horizon.le t) - ψ (backTime h_basic.pos_horizon.le t)| := by
  rcases le_total (maturationDelay h_basic ψ hψI) (maturationDelay h_basic φ hφI) with hle | hle
  · exact eps_mul_abs_maturationDelay_sub_le_ordered h_basic hg_lip hle
  · have hsym := eps_mul_abs_maturationDelay_sub_le_ordered h_basic hg_lip hle
    have hnorm : ‖ψ - φ‖ = ‖φ - ψ‖ := norm_sub_rev ψ φ
    have hcongr : ∫ t in (0 : ℝ)..maturationHorizon b K,
        |ψ (backTime h_basic.pos_horizon.le t) - φ (backTime h_basic.pos_horizon.le t)| =
        ∫ t in (0 : ℝ)..maturationHorizon b K,
        |φ (backTime h_basic.pos_horizon.le t) - ψ (backTime h_basic.pos_horizon.le t)| :=
      intervalIntegral.integral_congr fun _ _ ↦ abs_sub_comm _ _
    rwa [abs_sub_comm, hnorm, hcongr] at hsym

/-- Explicit Lipschitz bound for `maturationDelay` in `C([-h, 0], ℝ)`. -/
theorem abs_maturationDelay_sub_le_C0
    (φ ψ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I)
    (hψI : ∀ s : Icc (-maturationHorizon b K) 0, ψ s ∈ I) {L_g : ℝ≥0}
    (hg_lip : LipschitzOnWith L_g g (J ×ˢ I)) :
    |maturationDelay h_basic φ hφI - maturationDelay h_basic ψ hψI| ≤
      (((L_g : ℝ) ^ 2 * (maturationHorizon b K) ^ 2 * Real.exp ((L_g : ℝ) * maturationHorizon b K) +
        (L_g : ℝ) * maturationHorizon b K) / ε) * ‖φ - ψ‖ := by
  have hbase := eps_mul_abs_maturationDelay_sub_le h_basic φ ψ hφI hψI hg_lip
  have hexp_le : ∫ t in (0 : ℝ)..maturationHorizon b K, t * Real.exp ((L_g : ℝ) * t) ≤
      (maturationHorizon b K) ^ 2 * Real.exp ((L_g : ℝ) * maturationHorizon b K) := by
    have hint : IntervalIntegrable (fun t : ℝ ↦ t * Real.exp ((L_g : ℝ) * t))
        volume 0 (maturationHorizon b K) :=
      (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on
      (g := fun _ ↦ maturationHorizon b K * Real.exp ((L_g : ℝ) * maturationHorizon b K))
      h_basic.pos_horizon.le hint (intervalIntegrable_const (μ := (volume : Measure ℝ))) fun t ht ↦
        mul_le_mul ht.2 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L_g.coe_nonneg))
          (Real.exp_pos _).le h_basic.pos_horizon.le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    linarith [show maturationHorizon b K * (maturationHorizon b K *
        Real.exp ((L_g : ℝ) * maturationHorizon b K)) =
      (maturationHorizon b K) ^ 2 * Real.exp ((L_g : ℝ) * maturationHorizon b K) by ring]
  have hphi_le : ∫ t in (0 : ℝ)..maturationHorizon b K,
      |φ (backTime h_basic.pos_horizon.le t) - ψ (backTime h_basic.pos_horizon.le t)| ≤
      maturationHorizon b K * ‖φ - ψ‖ := by
    have hint : IntervalIntegrable (fun t : ℝ ↦
        |φ (backTime h_basic.pos_horizon.le t) - ψ (backTime h_basic.pos_horizon.le t)|)
        volume 0 (maturationHorizon b K) :=
      (((φ - ψ).continuous.comp
        (continuous_backTime h_basic.pos_horizon.le)).abs).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (g := fun _ ↦ ‖φ - ψ‖) h_basic.pos_horizon.le
      hint (intervalIntegrable_const (μ := (volume : Measure ℝ))) fun t _ ↦ by
        simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
          (φ - ψ).norm_coe_le_norm (backTime h_basic.pos_horizon.le t)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmono
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg (L_g : ℝ))) (norm_nonneg (φ - ψ))
  rw [div_mul_eq_mul_div, le_div_iff₀ h_basic.pos_eps, mul_comm]
  linarith [hbase, h1, mul_le_mul_of_nonneg_left hphi_le L_g.coe_nonneg]

end MaturationDelay

/-! ### 2. Sobolev Delay Functional and Delayed Evaluation `\label{tauLip}`, `\label{evtauLip}` -/

section SobolevDelay

variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
  (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)

/-- Maturation delay on `ODE.IntervalH1 (-h) 0`, defined via `TauCeti.W1p.intervalRepresentativeL`
on histories mapping into `I` (and totalized by `0` outside). -/
def maturationDelayH1 (u : ODE.IntervalH1 (-maturationHorizon b K) 0) : ℝ := by
  classical
  exact if hu : Set.range
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆ I
    then maturationDelay h_basic
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u)
      (Set.range_subset_iff.mp hu)
    else 0

/-- Definitional unfolding lemma for `maturationDelayH1`. -/
theorem maturationDelayH1_def (u : ODE.IntervalH1 (-maturationHorizon b K) 0) :
    maturationDelayH1 h_basic u = by
      classical
      exact if hu : Set.range
          (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆ I
        then maturationDelay h_basic
          (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u)
          (Set.range_subset_iff.mp hu)
        else 0 := by rfl

/-- Evaluation of `maturationDelayH1` when the continuous representative maps into `I`. -/
@[simp, grind =]
theorem maturationDelayH1_eq {u : ODE.IntervalH1 (-maturationHorizon b K) 0}
    (hu : Set.range
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆ I) :
    maturationDelayH1 h_basic u = maturationDelay h_basic
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u)
      (Set.range_subset_iff.mp hu) := by
  classical
  rw [maturationDelayH1_def]; split_ifs; rfl

/-- Unconditional interval enclosure `maturationDelayH1 h_basic u ∈ Icc 0 (maturationHorizon b K)`.
-/
theorem maturationDelayH1_mem_Icc (u : ODE.IntervalH1 (-maturationHorizon b K) 0) :
    maturationDelayH1 h_basic u ∈ Icc 0 (maturationHorizon b K) := by
  classical
  rw [maturationDelayH1_def]
  split_ifs with hu
  · exact maturationDelay_mem_Icc h_basic _ _
  · exact left_mem_Icc.mpr h_basic.pos_horizon.le

/-- Strict interior enclosure `maturationDelayH1 h_basic u ∈ Ioo 0 (maturationHorizon b K)` when
the continuous representative maps into `I`. -/
theorem maturationDelayH1_mem_Ioo {u : ODE.IntervalH1 (-maturationHorizon b K) 0}
    (hu : Set.range
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆ I) :
    maturationDelayH1 h_basic u ∈ Ioo 0 (maturationHorizon b K) := by
  rw [maturationDelayH1_eq h_basic hu]
  exact maturationDelay_mem_Ioo h_basic _ _

private lemma integral_abs_intervalRepresentativeL_sub_le
    (u v : ODE.IntervalH1 (-maturationHorizon b K) 0) :
    ∫ t in (0 : ℝ)..maturationHorizon b K,
      |TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u
          (backTime h_basic.pos_horizon.le t) -
        TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) v
          (backTime h_basic.pos_horizon.le t)| ≤
      Real.sqrt (maturationHorizon b K) * ‖u - v‖ := by
  have hneg : -maturationHorizon b K < 0 := neg_lt_zero.mpr h_basic.pos_horizon
  let rep := TauCeti.W1p.intervalRepresentativeL hneg (u - v)
  have h_sub_eq : ∀ t : ℝ,
      |TauCeti.W1p.intervalRepresentativeL hneg u (backTime h_basic.pos_horizon.le t) -
        TauCeti.W1p.intervalRepresentativeL hneg v (backTime h_basic.pos_horizon.le t)| =
        ‖rep (projIcc (-maturationHorizon b K) 0 hneg.le (-t))‖ := fun t ↦ by
    simp only [rep, backTime_def, map_sub, ContinuousMap.sub_apply, Real.norm_eq_abs]
  simp_rw [h_sub_eq, intervalIntegral.integral_comp_neg (a := (0 : ℝ))
      (b := maturationHorizon b K)
      (f := fun s ↦ ‖rep (projIcc (-maturationHorizon b K) 0 hneg.le s)‖),
    neg_zero, intervalIntegral.integral_of_le (neg_nonpos.mpr h_basic.pos_horizon.le),
    integral_Ioc_eq_integral_Ioo]
  have hae : (fun s ↦ ‖rep (projIcc (-maturationHorizon b K) 0 hneg.le s)‖) =ᵐ[volume.restrict
      (Ioo (-maturationHorizon b K) 0)] fun s ↦ ‖TauCeti.W1p.value (u - v) s‖ := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hneg (u - v)] with s hs
    rw [hs]
  rw [integral_congr_ae hae]
  have hL1 := MeasureTheory.Lp.integral_norm_le_mul_norm (TauCeti.W1p.value (u - v))
  simp only [TopologicalSpace.Opens.coe_mk, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_neg_eq_add, zero_add] at hL1
  have hrpow : (ENNReal.ofReal (maturationHorizon b K) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      Real.sqrt (maturationHorizon b K) := by
    rw [show (1 : ℝ) - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num, Real.sqrt_eq_rpow,
      ← ENNReal.toReal_ofReal h_basic.pos_horizon.le]
    simpa only [ENNReal.toReal_ofReal h_basic.pos_horizon.le] using
      (ENNReal.toReal_rpow (ENNReal.ofReal (maturationHorizon b K)) (1 / 2)).symm
  rw [hrpow] at hL1
  exact hL1.trans (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le (u - v))
    (Real.sqrt_nonneg _))

/-- Explicit $H^1$ Lipschitz estimate `\label{tauLip}` (TeX line 439) for `maturationDelayH1`
on histories whose continuous representative maps into `I`. -/
theorem abs_maturationDelayH1_sub_le {L_g : ℝ≥0} (hg_lip : LipschitzOnWith L_g g (J ×ˢ I))
    {u v : ODE.IntervalH1 (-maturationHorizon b K) 0}
    (hu : Set.range
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆ I)
    (hv : Set.range
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) v) ⊆ I) :
    |maturationDelayH1 h_basic u - maturationDelayH1 h_basic v| ≤
      (((L_g : ℝ) ^ 2 *
          (Real.sqrt (maturationHorizon b K) + (Real.sqrt (maturationHorizon b K))⁻¹) *
          (∫ t in (0 : ℝ)..maturationHorizon b K, t * Real.exp ((L_g : ℝ) * t)) +
        (L_g : ℝ) * Real.sqrt (maturationHorizon b K)) / ε) * ‖u - v‖ := by
  rw [maturationDelayH1_eq h_basic hu, maturationDelayH1_eq h_basic hv]
  have hneg : -maturationHorizon b K < 0 := neg_lt_zero.mpr h_basic.pos_horizon
  have hbase := eps_mul_abs_maturationDelay_sub_le h_basic
    (TauCeti.W1p.intervalRepresentativeL hneg u) (TauCeti.W1p.intervalRepresentativeL hneg v)
    (Set.range_subset_iff.mp hu) (Set.range_subset_iff.mp hv) hg_lip
  have hC0 : ‖TauCeti.W1p.intervalRepresentativeL hneg u -
      TauCeti.W1p.intervalRepresentativeL hneg v‖ ≤
      (Real.sqrt (maturationHorizon b K) + (Real.sqrt (maturationHorizon b K))⁻¹) * ‖u - v‖ := by
    rw [← map_sub]
    have h1 := TauCeti.W1p.norm_intervalRepresentativeL_le_sobolevIntervalConst hneg (u - v)
    have h2 := ODE.sobolevIntervalConst_le_sqrt_add_inv_sqrt h_basic.pos_horizon
    rw [show (0 : ℝ) - (-maturationHorizon b K) = maturationHorizon b K by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hL1 := integral_abs_intervalRepresentativeL_sub_le h_basic u v
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..maturationHorizon b K, t * Real.exp ((L_g : ℝ) * t) :=
    intervalIntegral.integral_nonneg h_basic.pos_horizon.le
      fun t ht ↦ mul_nonneg ht.1 (Real.exp_pos _).le
  have hterm1 := mul_le_mul_of_nonneg_left hC0 (mul_nonneg (sq_nonneg (L_g : ℝ)) hint_nn)
  have hterm2 := mul_le_mul_of_nonneg_left hL1 L_g.coe_nonneg
  rw [div_mul_eq_mul_div, le_div_iff₀ h_basic.pos_eps, mul_comm]
  linarith [hbase, hterm1, hterm2]

/-- `maturationDelayH1` is Lipschitz on `{u | range (rep u) ⊆ I}`. -/
theorem lipschitzOnWith_maturationDelayH1 :
    ∃ C : ℝ≥0, LipschitzOnWith C (maturationDelayH1 h_basic)
      {u : ODE.IntervalH1 (-maturationHorizon b K) 0 |
        Set.range (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆
          I} := by
  obtain ⟨L_g, hg_lip⟩ := h_basic.exists_lipschitzOnWith_g
  let Cval : ℝ :=
    ((L_g : ℝ) ^ 2 *
        (Real.sqrt (maturationHorizon b K) + (Real.sqrt (maturationHorizon b K))⁻¹) *
        (∫ t in (0 : ℝ)..maturationHorizon b K, t * Real.exp ((L_g : ℝ) * t)) +
      (L_g : ℝ) * Real.sqrt (maturationHorizon b K)) / ε
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..maturationHorizon b K, t * Real.exp ((L_g : ℝ) * t) :=
    intervalIntegral.integral_nonneg h_basic.pos_horizon.le
      fun t ht ↦ mul_nonneg ht.1 (Real.exp_pos _).le
  have hC_nn : 0 ≤ Cval := div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
    (add_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))) hint_nn)
    (mul_nonneg L_g.coe_nonneg (Real.sqrt_nonneg _))) h_basic.pos_eps.le
  refine ⟨⟨Cval, hC_nn⟩, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_maturationDelayH1_sub_le h_basic hg_lip hu hv

/-- Global `LipschitzWith` for `maturationDelayH1` when `I = univ`. -/
theorem lipschitzWith_maturationDelayH1 (hI : I = univ) :
    ∃ C : ℝ≥0, LipschitzWith C (maturationDelayH1 h_basic) := by
  obtain ⟨C, hC⟩ := lipschitzOnWith_maturationDelayH1 h_basic
  refine ⟨C, ?_⟩
  rw [← lipschitzOnWith_univ]
  have huniv : {u : ODE.IntervalH1 (-maturationHorizon b K) 0 |
      Set.range (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆
        I} = univ := eq_univ_iff_forall.mpr fun _ ↦ (Set.subset_univ _).trans_eq hI.symm
  rwa [huniv] at hC

/-- Delayed evaluation map `u ↦ u(-τ(u))` for
`u : ODE.IntervalH1 (-h) 0`. -/
def evalMaturationDelay (u : ODE.IntervalH1 (-maturationHorizon b K) 0) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u
    ⟨-maturationDelayH1 h_basic u,
      ⟨neg_le_neg (maturationDelayH1_mem_Icc h_basic u).2,
        neg_nonpos.mpr (maturationDelayH1_mem_Icc h_basic u).1⟩⟩

/-- Evaluation formula for `evalMaturationDelay`. -/
@[simp, grind =]
theorem evalMaturationDelay_apply (u : ODE.IntervalH1 (-maturationHorizon b K) 0) :
    evalMaturationDelay h_basic u =
      TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u
        ⟨-maturationDelayH1 h_basic u,
          ⟨neg_le_neg (maturationDelayH1_mem_Icc h_basic u).2,
            neg_nonpos.mpr (maturationDelayH1_mem_Icc h_basic u).1⟩⟩ := by rfl

/-- Definitional unfolding lemma for `evalMaturationDelay`. -/
theorem evalMaturationDelay_def (u : ODE.IntervalH1 (-maturationHorizon b K) 0) :
    evalMaturationDelay h_basic u =
      TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u
        ⟨-maturationDelayH1 h_basic u,
          ⟨neg_le_neg (maturationDelayH1_mem_Icc h_basic u).2,
            neg_nonpos.mpr (maturationDelayH1_mem_Icc h_basic u).1⟩⟩ := by rfl

/-- On `H¹(-h, 0; I)`, `evalMaturationDelay` takes values in `I`. -/
theorem evalMaturationDelay_mem_I {u : ODE.IntervalH1 (-maturationHorizon b K) 0}
    (hu : Set.range
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆ I) :
    evalMaturationDelay h_basic u ∈ I :=
  hu (mem_range_self _)

/-- Delayed evaluation `u ↦ u(-τ(u))` is Lipschitz on
`HasBoundedWeakDeriv α ∩ {u | range rep u ⊆ I}` for every `0 ≤ α`. -/
theorem evalMaturationDelay_lipschitzOn_hasBoundedWeakDeriv {α : ℝ} (hα : 0 ≤ α) :
    ∃ C : ℝ≥0, LipschitzOnWith C (evalMaturationDelay h_basic)
      ({u : ODE.IntervalH1 (-maturationHorizon b K) 0 | ODE.HasBoundedWeakDeriv α u} ∩
        {u : ODE.IntervalH1 (-maturationHorizon b K) 0 |
          Set.range (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆
            I}) := by
  obtain ⟨C_τ, hC_τ⟩ := lipschitzOnWith_maturationDelayH1 h_basic
  have hneg : -maturationHorizon b K < 0 := neg_lt_zero.mpr h_basic.pos_horizon
  let M : ℝ := max α (TauCeti.sobolevIntervalConst (maturationHorizon b K))
  have hM_nn : 0 ≤ M := hα.trans (le_max_left _ _)
  refine ⟨⟨M * ((C_τ : ℝ) + 1), mul_nonneg hM_nn (by positivity)⟩,
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  let su : Icc (-maturationHorizon b K) 0 := ⟨-maturationDelayH1 h_basic u,
    ⟨neg_le_neg (maturationDelayH1_mem_Icc h_basic u).2,
      neg_nonpos.mpr (maturationDelayH1_mem_Icc h_basic u).1⟩⟩
  let sv : Icc (-maturationHorizon b K) 0 := ⟨-maturationDelayH1 h_basic v,
    ⟨neg_le_neg (maturationDelayH1_mem_Icc h_basic v).2,
      neg_nonpos.mpr (maturationDelayH1_mem_Icc h_basic v).1⟩⟩
  have hev := ODE.eval_lipschitzOn_hasBoundedWeakDeriv (u₂ := v) hneg hα hu.1 su sv
  rw [show (0 : ℝ) - (-maturationHorizon b K) = maturationHorizon b K by ring] at hev
  have hdist_s : dist su sv ≤ (C_τ : ℝ) * ‖u - v‖ := by
    rw [Subtype.dist_eq, Real.dist_eq, neg_sub_neg, abs_sub_comm]
    have hmul := hC_τ.dist_le_mul u hu.2 v hv.2
    rwa [Real.dist_eq, dist_eq_norm] at hmul
  rw [Real.dist_eq, dist_eq_norm, evalMaturationDelay_def, evalMaturationDelay_def]
  calc |TauCeti.W1p.intervalRepresentativeL hneg u su -
        TauCeti.W1p.intervalRepresentativeL hneg v sv| ≤ M * (dist su sv + ‖u - v‖) := hev
    _ ≤ M * ((C_τ : ℝ) * ‖u - v‖ + ‖u - v‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hdist_s le_rfl) hM_nn
    _ = M * ((C_τ : ℝ) + 1) * ‖u - v‖ := by ring

/-- Global `LipschitzOnWith` for `evalMaturationDelay` on `HasBoundedWeakDeriv α` when `I =
univ`. -/
theorem lipschitzOnWith_evalMaturationDelay_hasBoundedWeakDeriv (hI : I = univ) {α : ℝ}
    (hα : 0 ≤ α) :
    ∃ C : ℝ≥0, LipschitzOnWith C (evalMaturationDelay h_basic)
      {u : ODE.IntervalH1 (-maturationHorizon b K) 0 | ODE.HasBoundedWeakDeriv α u} := by
  obtain ⟨C, hC⟩ := evalMaturationDelay_lipschitzOn_hasBoundedWeakDeriv h_basic hα
  refine ⟨C, ?_⟩
  have huniv : {u : ODE.IntervalH1 (-maturationHorizon b K) 0 |
      Set.range (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆
        I} = univ := eq_univ_iff_forall.mpr fun _ ↦ (Set.subset_univ _).trans_eq hI.symm
  rwa [huniv, inter_univ] at hC

end SobolevDelay

/-! ### 3. Concrete Hill-Type Biological Delay Witness (`bioMaturationSpeed`) -/

section BiologicalWitness

/-- Explicit maturation delay `τ(0) = 1 / 2` for `bioMaturationSpeed` with `φ = 0`. -/
@[simp, grind =]
theorem maturationDelay_bio_zero :
    maturationDelay isGlobalBasicAssumptions_bio.isBasicAssumptions
      (0 : C(Icc (-maturationHorizon 4 2) 0, ℝ)) (fun _ ↦ mem_univ _) = 1 / 2 := by
  refine (eq_maturationDelay_of_charFlow_eq isGlobalBasicAssumptions_bio.isBasicAssumptions
    (0 : C(Icc (-maturationHorizon 4 2) 0, ℝ)) (fun _ ↦ mem_univ _)
    (by rw [maturationHorizon_bio]; norm_num) ?_).symm
  rw [charFlow_bio_zero (by norm_num)]; norm_num

/-- Explicit maturation delay `τ(1) = 2 / 3` for `bioMaturationSpeed` with `φ = 1`. -/
@[simp, grind =]
theorem maturationDelay_bio_one :
    maturationDelay isGlobalBasicAssumptions_bio.isBasicAssumptions
      (1 : C(Icc (-maturationHorizon 4 2) 0, ℝ)) (fun _ ↦ mem_univ _) = 2 / 3 := by
  refine (eq_maturationDelay_of_charFlow_eq isGlobalBasicAssumptions_bio.isBasicAssumptions
    (1 : C(Icc (-maturationHorizon 4 2) 0, ℝ)) (fun _ ↦ mem_univ _)
    (by rw [maturationHorizon_bio]; norm_num) ?_).symm
  have h23 : charFlow isGlobalBasicAssumptions_bio.isBasicAssumptions
      (ContinuousMap.const (Icc (-maturationHorizon 4 2) 0) 1) (fun _ ↦ mem_univ _)
      (2 / 3 : ℝ) = 0 := by
    rw [charFlow_bio_one (by norm_num)]; norm_num
  simpa only [ContinuousMap.const_one] using h23

/-- Non-constancy witness on `[Nontrivial]` carrier `ℝ` / `H¹(-2, 0)`: `maturationDelayH1` and
`evalMaturationDelay` distinguish `0` and `TauCeti.W1p.const 1` on `bioMaturationSpeed`. -/
theorem maturationDelay_bio_zero_ne_one :
    maturationDelayH1 isGlobalBasicAssumptions_bio.isBasicAssumptions 0 = 1 / 2 ∧
      maturationDelayH1 isGlobalBasicAssumptions_bio.isBasicAssumptions
        (TauCeti.W1p.const 1) = 2 / 3 ∧
      maturationDelayH1 isGlobalBasicAssumptions_bio.isBasicAssumptions 0 ≠
        maturationDelayH1 isGlobalBasicAssumptions_bio.isBasicAssumptions
          (TauCeti.W1p.const 1) ∧
      evalMaturationDelay isGlobalBasicAssumptions_bio.isBasicAssumptions 0 = 0 ∧
      evalMaturationDelay isGlobalBasicAssumptions_bio.isBasicAssumptions
        (TauCeti.W1p.const 1) = 1 := by
  let hb0 := isGlobalBasicAssumptions_bio.isBasicAssumptions
  have hneg : -maturationHorizon 4 2 < 0 := by rw [maturationHorizon_bio]; norm_num
  have h0_rep : TauCeti.W1p.intervalRepresentativeL hneg
      (0 : ODE.IntervalH1 (-maturationHorizon 4 2) 0) = 0 := map_zero _
  have h1_rep : TauCeti.W1p.intervalRepresentativeL hneg
      (TauCeti.W1p.const 1 : ODE.IntervalH1 (-maturationHorizon 4 2) 0) = 1 :=
    (TauCeti.W1p.intervalRepresentativeL_const hneg 1).trans ContinuousMap.const_one
  have hτ0 : maturationDelayH1 hb0 0 = 1 / 2 := by
    rw [maturationDelayH1_eq hb0 (subset_univ _)]
    simpa only [h0_rep] using maturationDelay_bio_zero
  have hτ1 : maturationDelayH1 hb0 (TauCeti.W1p.const 1) = 2 / 3 := by
    rw [maturationDelayH1_eq hb0 (subset_univ _)]
    simpa only [h1_rep] using maturationDelay_bio_one
  refine ⟨hτ0, hτ1, by rw [hτ0, hτ1]; norm_num,
    by simp only [evalMaturationDelay_apply, h0_rep, ContinuousMap.zero_apply],
    by simp only [evalMaturationDelay_apply, h1_rep, ContinuousMap.one_apply]⟩

end BiologicalWitness

end Papers.arxiv_2406_06630
