module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2401_10434.HallInequality
public import Papers.arxiv_2401_10434.SpecialBounds

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.Monotone

/-!
# Steklov Mollification, Parseval Shift Identity, and Heinz Lower Bound

This module completes the boundary harmonic analysis step of Theorem 1.2 (Section 2, equations
`(2.2)`, `(2.3)`, and `(1.7)`) of Boyong Long, *"Some coefficient estimates on complex valued
kernel $\alpha$-harmonic mappings"* (`arXiv:2401.10434`):

- **Steklov mollification**: `hall_integral_ineq_of_monotone'` and
  `hall_integral_ineq_of_antitone'` extend `hall_integral_ineq_of_monotone` and
  `hall_integral_ineq_of_antitone` from continuous lifts to arbitrary monotone or antitone
  boundary lifts $\theta : \mathbb{R} \to \mathbb{R}$ satisfying
  $\theta(x + 2\pi) = \theta(x) \pm 2\pi$.
- **Parseval shift formula `(2.2)`**: `parseval_shift_hallJ_eq` proves
  $1 - 2 J(\varphi) = \sum_{n \in \mathbb{Z}} |d_n|^2 \cos(2n\varphi)$ for the Fourier
  coefficients $d_n$ of any unimodular $2\pi$-periodic $L^2$ boundary map $f(x) = e^{i\theta(x)}$
  a.e.
- **Fourier--Hall kernel identity `(2.3)` and Heinz bound `(1.7)`**: `hallM_parseval_tsum_eq`,
  `hallM_parseval_upper_bound`, and `heinz_coeff_lower_bound_of_monotone_or_antitone`.

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ComplexConjugate InnerProductSpace Interval

namespace Papers.arxiv_2401_10434

/-! ### Steklov Mollification for Non-Continuous Monotone and Antitone Lifts -/

private lemma measurable_of_monotone {θ : ℝ → ℝ} (hθ : Monotone θ) : Measurable θ :=
  measurable_of_countable_not_continuousAt hθ.countable_not_continuousAt

private def steklov (θ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * ∫ t in x..(x + ((n + 1 : ℕ) : ℝ)⁻¹), θ t

private lemma steklov_eq_integral_shift (θ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    steklov θ n x = ((n + 1 : ℕ) : ℝ) * ∫ s in (0 : ℝ)..((n + 1 : ℕ) : ℝ)⁻¹, θ (x + s) := by
  dsimp only [steklov]
  congr 1
  have h := intervalIntegral.integral_comp_add_left (fun t ↦ θ t) x (a := 0)
    (b := ((n + 1 : ℕ) : ℝ)⁻¹)
  simpa only [add_zero] using h.symm

private lemma continuous_steklov {θ : ℝ → ℝ} (hθ : Monotone θ) (n : ℕ) :
    Continuous (steklov θ n) := by
  let δ : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  let F : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, θ t
  have hF : Continuous F :=
    intervalIntegral.continuous_primitive (fun a b ↦ hθ.intervalIntegrable) 0
  have heq : steklov θ n = fun x ↦ ((n + 1 : ℕ) : ℝ) * (F (x + δ) - F x) := by
    ext x
    dsimp only [steklov, F, δ]
    rw [intervalIntegral.integral_interval_sub_left
      hθ.intervalIntegrable hθ.intervalIntegrable]
  rw [heq]
  exact continuous_const.mul ((hF.comp (continuous_id.add continuous_const)).sub hF)

private lemma monotone_steklov {θ : ℝ → ℝ} (hθ : Monotone θ) (n : ℕ) :
    Monotone (steklov θ n) := by
  intro x y hxy
  rw [steklov_eq_integral_shift, steklov_eq_integral_shift]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hx_int : IntervalIntegrable (fun s ↦ θ (x + s)) volume 0 ((n + 1 : ℕ) : ℝ)⁻¹ :=
    Monotone.intervalIntegrable (fun a b hab ↦ hθ (by linarith))
  have hy_int : IntervalIntegrable (fun s ↦ θ (y + s)) volume 0 ((n + 1 : ℕ) : ℝ)⁻¹ :=
    Monotone.intervalIntegrable (fun a b hab ↦ hθ (by linarith))
  exact intervalIntegral.integral_mono_on (by positivity) hx_int hy_int fun s _ ↦
    hθ (by linarith)

private lemma periodic_steklov {θ : ℝ → ℝ} (hθ_mono : Monotone θ)
    (hθ_per : ∀ x : ℝ, θ (x + 2 * Real.pi) = θ x + 2 * Real.pi) (n : ℕ) (x : ℝ) :
    steklov θ n (x + 2 * Real.pi) = steklov θ n x + 2 * Real.pi := by
  let δ : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [steklov_eq_integral_shift, steklov_eq_integral_shift]
  have hshift : (fun s : ℝ ↦ θ (x + 2 * Real.pi + s)) = fun s : ℝ ↦ θ (x + s) + 2 * Real.pi := by
    ext s
    rw [show x + 2 * Real.pi + s = (x + s) + 2 * Real.pi by ring, hθ_per]
  have hint : IntervalIntegrable (fun s ↦ θ (x + s)) volume 0 δ :=
    Monotone.intervalIntegrable (fun a b hab ↦ hθ_mono (by linarith))
  change ((n + 1 : ℕ) : ℝ) * ∫ s in (0 : ℝ)..δ, θ (x + 2 * Real.pi + s) = _
  rw [hshift, intervalIntegral.integral_add hint intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_add]
  congr 1
  dsimp only [δ]
  field_simp [hn_pos.ne']

private lemma steklov_sandwich {θ : ℝ → ℝ} (hθ : Monotone θ) (n : ℕ) (x : ℝ) :
    θ x ≤ steklov θ n x ∧ steklov θ n x ≤ θ (x + ((n + 1 : ℕ) : ℝ)⁻¹) := by
  let δ : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hδ_pos : 0 ≤ δ := by positivity
  have hint : IntervalIntegrable (fun s ↦ θ (x + s)) volume 0 δ :=
    Monotone.intervalIntegrable (fun a b hab ↦ hθ (by linarith))
  have hlo : ∫ _ in (0 : ℝ)..δ, θ x ≤ ∫ s in (0 : ℝ)..δ, θ (x + s) :=
    intervalIntegral.integral_mono_on hδ_pos intervalIntegrable_const hint fun s hs ↦
      hθ (by linarith [hs.1])
  have hhi : ∫ s in (0 : ℝ)..δ, θ (x + s) ≤ ∫ _ in (0 : ℝ)..δ, θ (x + δ) :=
    intervalIntegral.integral_mono_on hδ_pos hint intervalIntegrable_const fun s hs ↦
      hθ (by linarith [hs.2])
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlo hhi
  rw [steklov_eq_integral_shift]
  have hscale : ((n + 1 : ℕ) : ℝ) * (δ * θ x) = θ x := by
    dsimp only [δ]
    field_simp [hn_pos.ne']
  have hscale2 : ((n + 1 : ℕ) : ℝ) * (δ * θ (x + δ)) = θ (x + δ) := by
    dsimp only [δ]
    field_simp [hn_pos.ne']
  exact ⟨hscale ▸ mul_le_mul_of_nonneg_left hlo hn_pos.le,
    (mul_le_mul_of_nonneg_left hhi hn_pos.le).trans_eq hscale2⟩

private lemma tendsto_steklov_of_continuousAt {θ : ℝ → ℝ} (hθ : Monotone θ) {x : ℝ}
    (hx : ContinuousAt θ x) : Tendsto (fun n : ℕ ↦ steklov θ n x) atTop (𝓝 (θ x)) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact tendsto_inv_atTop_zero.comp hnat
  have hδ : Tendsto (fun n : ℕ ↦ x + ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (x + 0)) :=
    tendsto_const_nhds.add hinv
  rw [add_zero] at hδ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hx.tendsto.comp hδ)
    (fun n ↦ (steklov_sandwich hθ n x).1) (fun n ↦ (steklov_sandwich hθ n x).2)

private lemma ae_continuousAt_shift {θ : ℝ → ℝ} (hθ : Monotone θ) (c : ℝ) :
    ∀ᵐ ψ : ℝ, ContinuousAt θ (ψ + c) := by
  let θc : ℝ → ℝ := fun ψ ↦ θ (ψ + c)
  have hmono : Monotone θc := fun a b hab ↦ hθ (by linarith)
  have hcnt : {ψ : ℝ | ¬ContinuousAt θc ψ}.Countable := hmono.countable_not_continuousAt
  have hae : ∀ᵐ ψ : ℝ, ψ ∉ {ψ : ℝ | ¬ContinuousAt θc ψ} := hcnt.ae_notMem volume
  filter_upwards [hae] with ψ hψ
  rw [not_not] at hψ
  have hsub : Tendsto (fun t : ℝ ↦ t - c) (𝓝 (ψ + c)) (𝓝 ψ) := by
    have h0 : ContinuousAt (fun t : ℝ ↦ t - c) (ψ + c) := (continuous_sub_right c).continuousAt
    rwa [ContinuousAt, add_sub_cancel_right] at h0
  have hc : Tendsto (fun t : ℝ ↦ θc (t - c)) (𝓝 (ψ + c)) (𝓝 (θc ψ)) :=
    hψ.tendsto.comp hsub
  simpa only [ContinuousAt, θc, sub_add_cancel, add_sub_cancel_right] using hc

private lemma sin_sq_le_one (x : ℝ) : (Real.sin x) ^ 2 ≤ 1 := by
  nlinarith [Real.sin_sq_add_cos_sq x]

private lemma tendsto_hallJ_steklov {θ : ℝ → ℝ} (hθ : Monotone θ) (φ : ℝ) :
    Tendsto (fun n : ℕ ↦ hallJ (steklov θ n) φ) atTop (𝓝 (hallJ θ φ)) := by
  simp only [hallJ_apply]
  refine tendsto_const_nhds.mul ?_
  let F : ℕ → ℝ → ℝ := fun n ψ ↦
    (Real.sin ((steklov θ n (ψ + φ) - steklov θ n (ψ - φ)) / 2)) ^ 2
  let f : ℝ → ℝ := fun ψ ↦ (Real.sin ((θ (ψ + φ) - θ (ψ - φ)) / 2)) ^ 2
  have hF_meas : ∀ᶠ n : ℕ in atTop,
      AEStronglyMeasurable (F n) (volume.restrict (Ι 0 (2 * Real.pi))) :=
    Eventually.of_forall fun n ↦ by
      have hsc := continuous_steklov hθ n
      have hc : Continuous (F n) := (Real.continuous_sin.comp
        (((hsc.comp (continuous_id.add continuous_const)).sub
          (hsc.comp (continuous_id.sub continuous_const))).div_const 2)).pow 2
      exact hc.aestronglyMeasurable
  have hF_bd : ∀ᶠ n : ℕ in atTop,
      ∀ᵐ ψ ∂volume, ψ ∈ Ι (0 : ℝ) (2 * Real.pi) → ‖F n ψ‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun n ↦ Eventually.of_forall fun ψ _ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sin_sq_le_one _
  have h_ae_lim : ∀ᵐ ψ ∂volume, ψ ∈ Ι (0 : ℝ) (2 * Real.pi) →
      Tendsto (fun n : ℕ ↦ F n ψ) atTop (𝓝 (f ψ)) := by
    have h1 := ae_continuousAt_shift hθ φ
    have h2 := ae_continuousAt_shift hθ (-φ)
    filter_upwards [h1, h2] with ψ hc1 hc2 _
    have hlim1 := tendsto_steklov_of_continuousAt hθ hc1
    have hlim2 : Tendsto (fun n : ℕ ↦ steklov θ n (ψ - φ)) atTop (𝓝 (θ (ψ - φ))) := by
      simpa only [sub_eq_add_neg] using tendsto_steklov_of_continuousAt hθ hc2
    exact (Real.continuous_sin.continuousAt.tendsto.comp
      ((hlim1.sub hlim2).div_const 2)).pow 2
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hF_meas hF_bd intervalIntegrable_const h_ae_lim

private lemma hallJ_le_one {θ : ℝ → ℝ} (hθ : Measurable θ) (φ : ℝ) : hallJ θ φ ≤ 1 := by
  rw [hallJ_apply]
  have hint : IntervalIntegrable (fun ψ ↦ (Real.sin ((θ (ψ + φ) - θ (ψ - φ)) / 2)) ^ 2)
      volume 0 (2 * Real.pi) := by
    have hm : Measurable (fun ψ ↦ (Real.sin ((θ (ψ + φ) - θ (ψ - φ)) / 2)) ^ 2) :=
      (Real.continuous_sin.measurable.comp
        (((hθ.comp (measurable_id.add_const φ)).sub
          (hθ.comp (measurable_id.sub_const φ))).div_const 2)).pow_const 2
    refine (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume)
      (a := 0) (b := 2 * Real.pi)).mono_fun' hm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun ψ ↦ ?_
    change |Real.sin ((θ (ψ + φ) - θ (ψ - φ)) / 2) ^ 2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sin_sq_le_one _
  have hle : ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (Real.sin ((θ (ψ + φ) - θ (ψ - φ)) / 2)) ^ 2 ≤
      ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le hint intervalIntegrable_const fun ψ _ ↦
      sin_sq_le_one _
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
  calc (2 * Real.pi)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (Real.sin ((θ (ψ + φ) - θ (ψ - φ)) / 2)) ^ 2
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := inv_mul_cancel₀ Real.two_pi_pos.ne'

/-- **Integrated Hall inequality (general monotone case)**: for any monotone lift
`θ : ℝ → ℝ` (not assumed continuous) satisfying `θ (x + 2π) = θ x + 2π`,
`(16 / π) * ∫ φ in 0..π/2, hallM φ * hallJ θ φ ≤ 3√3 / π - 27 / (4π^2)`. -/
theorem hall_integral_ineq_of_monotone' {θ : ℝ → ℝ} (hθ_mono : Monotone θ)
    (hθ_per : ∀ x : ℝ, θ (x + 2 * Real.pi) = θ x + 2 * Real.pi) :
    (16 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * hallJ θ φ ≤
      3 * Real.sqrt 3 / Real.pi - 27 / (4 * Real.pi ^ 2) := by
  let F : ℕ → ℝ → ℝ := fun n φ ↦ hallM φ * hallJ (steklov θ n) φ
  let f : ℝ → ℝ := fun φ ↦ hallM φ * hallJ θ φ
  have hF_meas : ∀ᶠ n : ℕ in atTop,
      AEStronglyMeasurable (F n) (volume.restrict (Ι 0 (Real.pi / 2))) :=
    Eventually.of_forall fun n ↦ by
      have hcont : ContinuousOn (F n) (Set.Icc 0 (Real.pi / 2)) :=
        continuousOn_hallM_Icc.mul (continuous_hallJ (continuous_steklov hθ_mono n)).continuousOn
      rw [Set.uIoc_of_le (by positivity)]
      exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound_int : IntervalIntegrable hallM volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by positivity)]
    exact continuousOn_hallM_Icc
  have hF_bd : ∀ᶠ n : ℕ in atTop,
      ∀ᵐ φ ∂volume, φ ∈ Ι (0 : ℝ) (Real.pi / 2) → ‖F n φ‖ ≤ hallM φ :=
    Eventually.of_forall fun n ↦ Eventually.of_forall fun φ hφ ↦ by
      rw [Set.uIoc_of_le (by positivity)] at hφ
      have hM_nn : 0 ≤ hallM φ := hallM_nonneg_on_Icc (Set.Ioc_subset_Icc_self hφ)
      have hJ_nn : 0 ≤ hallJ (steklov θ n) φ := hallJ_nonneg _ _
      have hJ_le : hallJ (steklov θ n) φ ≤ 1 :=
        hallJ_le_one (continuous_steklov hθ_mono n).measurable φ
      dsimp only [F]
      rw [Real.norm_of_nonneg (mul_nonneg hM_nn hJ_nn)]
      exact mul_le_of_le_one_right hM_nn hJ_le
  have h_lim : ∀ᵐ φ ∂volume, φ ∈ Ι (0 : ℝ) (Real.pi / 2) →
      Tendsto (fun n : ℕ ↦ F n φ) atTop (𝓝 (f φ)) :=
    Eventually.of_forall fun φ _ ↦ tendsto_const_nhds.mul (tendsto_hallJ_steklov hθ_mono φ)
  have htend_int : Tendsto (fun n : ℕ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 2), F n φ) atTop
      (𝓝 (∫ φ in (0 : ℝ)..(Real.pi / 2), f φ)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence hallM
      hF_meas hF_bd hbound_int h_lim
  have hev : ∀ n : ℕ, (16 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), F n φ ≤
      3 * Real.sqrt 3 / Real.pi - 27 / (4 * Real.pi ^ 2) := fun n ↦
    hall_integral_ineq_of_monotone (continuous_steklov hθ_mono n)
      (monotone_steklov hθ_mono n) (periodic_steklov hθ_mono hθ_per n)
  exact le_of_tendsto (htend_int.const_mul (16 / Real.pi)) (Eventually.of_forall hev)

/-- **Integrated Hall inequality (general antitone case)**: for any antitone lift
`θ : ℝ → ℝ` (not assumed continuous) satisfying `θ (x + 2π) = θ x - 2π`,
`(16 / π) * ∫ φ in 0..π/2, hallM φ * hallJ θ φ ≤ 3√3 / π - 27 / (4π^2)`. -/
theorem hall_integral_ineq_of_antitone' {θ : ℝ → ℝ} (hθ_anti : Antitone θ)
    (hθ_per : ∀ x : ℝ, θ (x + 2 * Real.pi) = θ x - 2 * Real.pi) :
    (16 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * hallJ θ φ ≤
      3 * Real.sqrt 3 / Real.pi - 27 / (4 * Real.pi ^ 2) := by
  have heq : (fun φ ↦ hallM φ * hallJ θ φ) = fun φ ↦ hallM φ * hallJ (fun x ↦ -θ x) φ := by
    ext φ
    rw [hallJ_neg_fun]
  rw [heq]
  refine hall_integral_ineq_of_monotone' hθ_anti.neg fun x ↦ ?_
  simp only [hθ_per]
  ring

/-! ### Parseval Shift Identity `(2.2)` and Fourier--Hall Sum `(2.3)` -/

private lemma fourier_coe_addCircle_eq_exp (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (2 * Real.pi)) = Complex.exp (Complex.I * (n : ℂ) * x) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma fourier_sub_coe (n : ℤ) (s ψ : ℝ) :
    fourier (-n) ((s - ψ : ℝ) : AddCircle (2 * Real.pi)) =
      fourier n (ψ : AddCircle (2 * Real.pi)) * fourier (-n) (s : AddCircle (2 * Real.pi)) := by
  rw [fourier_coe_addCircle_eq_exp, fourier_coe_addCircle_eq_exp,
    fourier_coe_addCircle_eq_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma fourierCoeffOn_two_pi_eq (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos f n =
      (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (n : ℂ) * φ) * f φ := by
  rw [fourierCoeffOn_eq_integral]
  simp only [smul_eq_mul, Complex.real_smul]
  have h1 : (1 / (2 * Real.pi - 0) : ℝ) = (2 * Real.pi)⁻¹ := by simp [sub_zero]
  rw [h1]
  push_cast
  have hint_eq :
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
          fourier (-n) (φ : AddCircle (2 * Real.pi - 0)) * f φ =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (n : ℂ) * φ) * f φ := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [fourier_coe_apply]
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    rw [sub_zero]
    field_simp [hpi]
  rw [hint_eq]

private lemma fourierCoeff_lift_shift {f : ℝ → ℂ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (ψ : ℝ) (n : ℤ) :
    let f_circ : AddCircle (2 * Real.pi) → ℂ := hf_per.lift
    @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _
        (fun x : AddCircle (2 * Real.pi) ↦ f_circ (x + (ψ : AddCircle (2 * Real.pi)))) n =
      fourier n (ψ : AddCircle (2 * Real.pi)) *
        @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _ f_circ n := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  intro f_circ
  rw [fourierCoeff_eq_intervalIntegral _ n 0, fourierCoeff_eq_intervalIntegral f_circ n 0, zero_add]
  have hlift_add (t : ℝ) :
      f_circ ((t : AddCircle (2 * Real.pi)) + (ψ : AddCircle (2 * Real.pi))) = f (t + ψ) := by
    rw [← QuotientAddGroup.mk_add]
    exact hf_per.lift_coe (t + ψ)
  have hlift_coe (t : ℝ) : f_circ (t : AddCircle (2 * Real.pi)) = f t :=
    hf_per.lift_coe t
  simp only [smul_eq_mul, hlift_add, hlift_coe]
  have hshift :
      ∫ t in (0 : ℝ)..(2 * Real.pi), fourier (-n) (t : AddCircle (2 * Real.pi)) * f (t + ψ) =
        ∫ s in ψ..(ψ + 2 * Real.pi),
          fourier (-n) ((s - ψ : ℝ) : AddCircle (2 * Real.pi)) * f s := by
    have h := intervalIntegral.integral_comp_add_right
      (fun s : ℝ ↦ fourier (-n) ((s - ψ : ℝ) : AddCircle (2 * Real.pi)) * f s) ψ
      (a := 0) (b := 2 * Real.pi)
    rw [zero_add, add_comm (2 * Real.pi) ψ] at h
    simpa only [add_sub_cancel_right] using h
  have hper_g : Function.Periodic
      (fun s : ℝ ↦ fourier (-n) (s : AddCircle (2 * Real.pi)) * f s) (2 * Real.pi) := by
    intro s
    simp only [hf_per s]
    have hmk : ((s + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
        (s : AddCircle (2 * Real.pi)) := AddCircle.coe_add_period (2 * Real.pi) s
    rw [hmk]
  rw [hshift]
  have hpull :
      ∫ s in ψ..(ψ + 2 * Real.pi),
          fourier (-n) ((s - ψ : ℝ) : AddCircle (2 * Real.pi)) * f s =
        fourier n (ψ : AddCircle (2 * Real.pi)) *
          ∫ s in ψ..(ψ + 2 * Real.pi), fourier (-n) (s : AddCircle (2 * Real.pi)) * f s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [fourier_sub_coe]
    ring
  rw [hpull, hper_g.intervalIntegral_add_eq ψ 0, zero_add]
  have hf_mul : (1 / (2 * Real.pi) : ℝ) •
        (fourier n (ψ : AddCircle (2 * Real.pi)) *
          ∫ s in (0 : ℝ)..(2 * Real.pi), fourier (-n) (s : AddCircle (2 * Real.pi)) * f s) =
      fourier n (ψ : AddCircle (2 * Real.pi)) *
        ((1 / (2 * Real.pi) : ℝ) •
          ∫ s in (0 : ℝ)..(2 * Real.pi), fourier (-n) (s : AddCircle (2 * Real.pi)) * f s) := by
    simp only [Complex.real_smul]
    ring
  exact hf_mul

private lemma unitCircleParam_conj_mul_re (a b : ℝ) :
    ((starRingEnd ℂ) (Complex.unitCircleParam a) * Complex.unitCircleParam b).re =
      1 - 2 * (Real.sin ((b - a) / 2)) ^ 2 := by
  have h1 : (starRingEnd ℂ) (Complex.unitCircleParam a) =
      Complex.exp (((-a : ℝ) : ℂ) * Complex.I) := by
    change star (Complex.unitCircleParam a) = _
    rw [Complex.star_unitCircleParam, Complex.unitCircleParam_def]
    congr 1
    push_cast
    ring
  have h2 : Complex.unitCircleParam b = Complex.exp ((b : ℂ) * Complex.I) := by
    rw [Complex.unitCircleParam_def]
    ring_nf
  rw [h1, h2, ← Complex.exp_add, show (((-a : ℝ) : ℂ) * Complex.I + (b : ℂ) * Complex.I) =
    (((b - a : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero]
  have hcos : Real.cos (b - a) = Real.cos (2 * ((b - a) / 2)) := by ring_nf
  rw [hcos, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq ((b - a) / 2)]

private lemma ae_shift_of_ae {p : ℝ → Prop} (h : ∀ᵐ x : ℝ, p x) (c : ℝ) :
    ∀ᵐ ψ : ℝ, p (ψ + c) :=
  (measurePreserving_add_right volume c).quasiMeasurePreserving.ae h

/-- **Parseval shift formula `(2.2)`**: for any $2\pi$-periodic unimodular $L^2$ boundary map
`f` with `Complex.unitCircleParam (θ x) = f x` almost everywhere and Fourier coefficients
`d n = fourierCoeffOn Real.two_pi_pos f n`,
`1 - 2 * hallJ θ φ = ∑' n : ℤ, ‖d n‖^2 * cos (2 * n * φ)`. -/
theorem parseval_shift_hallJ_eq {f : ℝ → ℂ} {θ : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_norm : ∀ x : ℝ, ‖f x‖ = 1)
    (hf_memLp : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hθ_ae : ∀ᵐ x : ℝ, Complex.unitCircleParam (θ x) = f x) (φ : ℝ) :
    HasSum
      (fun n : ℤ ↦ ‖fourierCoeffOn Real.two_pi_pos f n‖ ^ 2 * Real.cos (2 * (n : ℝ) * φ))
      (1 - 2 * hallJ θ φ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let f_circ : AddCircle (2 * Real.pi) → ℂ := hf_per.lift
  have hf_liftIoc : f_circ = AddCircle.liftIoc (2 * Real.pi) 0 f := by
    ext x
    let hx := AddCircle.equivIoc (2 * Real.pi) 0 x
    have hcoe : ((hx : ℝ) : AddCircle (2 * Real.pi)) = x := AddCircle.coe_equivIoc
    have h1 : f_circ ((hx : ℝ) : AddCircle (2 * Real.pi)) = f (hx : ℝ) :=
      hf_per.lift_coe (hx : ℝ)
    have h2 : AddCircle.liftIoc (2 * Real.pi) 0 f ((hx : ℝ) : AddCircle (2 * Real.pi)) =
        f (hx : ℝ) :=
      AddCircle.liftIoc_coe_apply hx.2
    rw [← hcoe, h1, h2]
  have hf_memLp' : MemLp f 2 (volume.restrict (Set.Ioc 0 (0 + 2 * Real.pi))) := by
    simpa only [zero_add] using hf_memLp
  have hf_haar : MemLp f_circ 2 AddCircle.haarAddCircle := by
    rw [hf_liftIoc]
    exact hf_memLp'.memLp_liftIoc.haarAddCircle
  have hfc_eq (n : ℤ) : fourierCoeff f_circ n = fourierCoeffOn Real.two_pi_pos f n := by
    rw [fourierCoeff_eq_intervalIntegral f_circ n 0, zero_add,
      fourierCoeffOn_two_pi_eq f n]
    simp only [smul_eq_mul, Complex.real_smul, one_div]
    have hint_eq :
        ∫ ψ in (0 : ℝ)..(2 * Real.pi),
            fourier (-n) (ψ : AddCircle (2 * Real.pi)) * f_circ (ψ : AddCircle (2 * Real.pi)) =
          ∫ ψ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * (n : ℂ) * ψ) * f ψ := by
      refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
      dsimp only [f_circ]
      rw [hf_per.lift_coe, fourier_coe_addCircle_eq_exp]
      congr 2
      push_cast
      ring
    rw [hint_eq]
  let h_circ : AddCircle (2 * Real.pi) → ℂ :=
    fun x ↦ f_circ (x + (φ : AddCircle (2 * Real.pi)))
  let g_circ : AddCircle (2 * Real.pi) → ℂ :=
    fun x ↦ f_circ (x + ((-φ : ℝ) : AddCircle (2 * Real.pi)))
  have hh_haar : MemLp h_circ 2 AddCircle.haarAddCircle :=
    hf_haar.comp_measurePreserving (measurePreserving_add_right AddCircle.haarAddCircle _)
  have hg_haar : MemLp g_circ 2 AddCircle.haarAddCircle :=
    hf_haar.comp_measurePreserving (measurePreserving_add_right AddCircle.haarAddCircle _)
  let G : Lp ℂ 2 AddCircle.haarAddCircle := hg_haar.toLp g_circ
  let H : Lp ℂ 2 AddCircle.haarAddCircle := hh_haar.toLp h_circ
  have hsum_inner :
      HasSum (fun n : ℤ ↦ ⟪fourierBasis.repr G n, fourierBasis.repr H n⟫_ℂ) ⟪G, H⟫_ℂ := by
    have hs := lp.hasSum_inner (𝕜 := ℂ) (fourierBasis.repr G) (fourierBasis.repr H)
    rwa [fourierBasis.repr.inner_map_map G H] at hs
  have hterm (n : ℤ) :
      ⟪fourierBasis.repr G n, fourierBasis.repr H n⟫_ℂ =
        Complex.exp (Complex.I * (2 * (n : ℂ) * φ)) *
          ((‖fourierCoeffOn Real.two_pi_pos f n‖ ^ 2 : ℝ) : ℂ) := by
    rw [fourierBasis_repr, fourierBasis_repr,
      fourierCoeff_congr_ae hg_haar.coeFn_toLp, fourierCoeff_congr_ae hh_haar.coeFn_toLp]
    have hg_fc : fourierCoeff g_circ n =
        fourier (-n) (φ : AddCircle (2 * Real.pi)) * fourierCoeff f_circ n := by
      have h1 := fourierCoeff_lift_shift hf_per (-φ) n
      have hfneg : fourier n ((-φ : ℝ) : AddCircle (2 * Real.pi)) =
          fourier (-n) (φ : AddCircle (2 * Real.pi)) := by
        rw [fourier_coe_addCircle_eq_exp, fourier_coe_addCircle_eq_exp]
        congr 1
        push_cast
        ring
      simpa only [g_circ, f_circ, hfneg] using h1
    have hh_fc : fourierCoeff h_circ n =
        fourier n (φ : AddCircle (2 * Real.pi)) * fourierCoeff f_circ n :=
      fourierCoeff_lift_shift hf_per φ n
    rw [hg_fc, hh_fc, hfc_eq n, RCLike.inner_apply', map_mul, fourier_neg, Complex.conj_conj]
    have hconj : (starRingEnd ℂ) (fourierCoeffOn Real.two_pi_pos f n) *
        fourierCoeffOn Real.two_pi_pos f n =
        ((‖fourierCoeffOn Real.two_pi_pos f n‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hexp : fourier n (φ : AddCircle (2 * Real.pi)) *
        fourier n (φ : AddCircle (2 * Real.pi)) =
        Complex.exp (Complex.I * (2 * (n : ℂ) * φ)) := by
      rw [fourier_coe_addCircle_eq_exp, ← Complex.exp_add]
      congr 1
      ring
    calc ((fourier n (φ : AddCircle (2 * Real.pi))) *
            (starRingEnd ℂ) (fourierCoeffOn Real.two_pi_pos f n)) *
            (fourier n (φ : AddCircle (2 * Real.pi)) * fourierCoeffOn Real.two_pi_pos f n)
        = (fourier n (φ : AddCircle (2 * Real.pi)) * fourier n (φ : AddCircle (2 * Real.pi))) *
            ((starRingEnd ℂ) (fourierCoeffOn Real.two_pi_pos f n) *
              fourierCoeffOn Real.two_pi_pos f n) := by ring
      _ = _ := by rw [hexp, hconj]
  have hinner_eq : (⟪G, H⟫_ℂ).re = 1 - 2 * hallJ θ φ := by
    have hae : (fun x : AddCircle (2 * Real.pi) ↦ (starRingEnd ℂ) (G x) * H x)
        =ᵐ[AddCircle.haarAddCircle] fun x ↦ (starRingEnd ℂ) (g_circ x) * h_circ x := by
      filter_upwards [hg_haar.coeFn_toLp, hh_haar.coeFn_toLp] with x hxg hxh
      rw [hxg, hxh]
    have h_l2 : ⟪G, H⟫_ℂ =
        (2 * Real.pi)⁻¹ • ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (starRingEnd ℂ) (f (ψ - φ)) * f (ψ + φ) := by
      rw [L2.inner_def]
      simp only [RCLike.inner_apply']
      rw [integral_congr_ae hae, AddCircle.integral_haarAddCircle,
        ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
      refine congrArg ((2 * Real.pi)⁻¹ • ·) (intervalIntegral.integral_congr fun ψ _ ↦ ?_)
      have h1 : g_circ (ψ : AddCircle (2 * Real.pi)) = f (ψ - φ) := by
        dsimp only [g_circ, f_circ]
        rw [← QuotientAddGroup.mk_add, hf_per.lift_coe, ← sub_eq_add_neg]
      have h2 : h_circ (ψ : AddCircle (2 * Real.pi)) = f (ψ + φ) := by
        dsimp only [h_circ, f_circ]
        rw [← QuotientAddGroup.mk_add, hf_per.lift_coe]
      rw [h1, h2]
    have hmp : MeasurePreserving (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi))
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) volume := by
      simpa only [zero_add] using AddCircle.measurePreserving_mk (2 * Real.pi) 0
    have hg_aesm : AEStronglyMeasurable (fun ψ : ℝ ↦ f (ψ - φ))
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
      have h0 : AEStronglyMeasurable (fun ψ : ℝ ↦ g_circ (ψ : AddCircle (2 * Real.pi)))
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
        hg_haar.of_haarAddCircle.aestronglyMeasurable.comp_quasiMeasurePreserving
          hmp.quasiMeasurePreserving
      have hfun : (fun ψ : ℝ ↦ g_circ (ψ : AddCircle (2 * Real.pi))) = fun ψ : ℝ ↦ f (ψ - φ) := by
        ext ψ
        dsimp only [g_circ, f_circ]
        rw [← QuotientAddGroup.mk_add, hf_per.lift_coe, ← sub_eq_add_neg]
      rwa [hfun] at h0
    have hh_aesm : AEStronglyMeasurable (fun ψ : ℝ ↦ f (ψ + φ))
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
      have h0 : AEStronglyMeasurable (fun ψ : ℝ ↦ h_circ (ψ : AddCircle (2 * Real.pi)))
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
        hh_haar.of_haarAddCircle.aestronglyMeasurable.comp_quasiMeasurePreserving
          hmp.quasiMeasurePreserving
      have hfun : (fun ψ : ℝ ↦ h_circ (ψ : AddCircle (2 * Real.pi))) = fun ψ : ℝ ↦ f (ψ + φ) := by
        ext ψ
        dsimp only [h_circ, f_circ]
        rw [← QuotientAddGroup.mk_add, hf_per.lift_coe]
      rwa [hfun] at h0
    have hprod_aesm : AEStronglyMeasurable
        (fun ψ : ℝ ↦ (starRingEnd ℂ) (f (ψ - φ)) * f (ψ + φ))
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable hg_aesm).mul hh_aesm
    have hint_prod : IntervalIntegrable
        (fun ψ : ℝ ↦ (starRingEnd ℂ) (f (ψ - φ)) * f (ψ + φ)) volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
      refine (integrableOn_const (C := (1 : ℝ)) (μ := volume)
        (hs := measure_Ioc_lt_top.ne)).mono' hprod_aesm ?_
      refine Eventually.of_forall fun ψ ↦ ?_
      rw [norm_mul, Complex.norm_conj, hf_norm, hf_norm, mul_one]
    have hre_int : IntervalIntegrable
        (fun ψ : ℝ ↦ ((starRingEnd ℂ) (f (ψ - φ)) * f (ψ + φ)).re) volume 0 (2 * Real.pi) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
        (Complex.reCLM.integrable_comp
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hint_prod))
    have hsin_int : IntervalIntegrable
        (fun ψ : ℝ ↦ (Real.sin ((θ (ψ + φ) - θ (ψ - φ)) / 2)) ^ 2) volume 0 (2 * Real.pi) := by
      have hhalf_int : IntervalIntegrable
          (fun ψ : ℝ ↦ (1 - ((starRingEnd ℂ) (f (ψ - φ)) * f (ψ + φ)).re) / 2)
          volume 0 (2 * Real.pi) :=
        (intervalIntegrable_const.sub hre_int).div_const 2
      refine hhalf_int.congr_ae ?_
      rw [Set.uIoc_of_le Real.two_pi_pos.le]
      change ∀ᵐ ψ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)),
        (1 - ((starRingEnd ℂ) (f (ψ - φ)) * f (ψ + φ)).re) / 2 =
          (Real.sin ((θ (ψ + φ) - θ (ψ - φ)) / 2)) ^ 2
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_shift_of_ae hθ_ae (-φ), ae_shift_of_ae hθ_ae φ] with ψ h1 h2 _
      have h1' : Complex.unitCircleParam (θ (ψ - φ)) = f (ψ - φ) := by
        simpa only [sub_eq_add_neg] using h1
      rw [← h1', ← h2, unitCircleParam_conj_mul_re]
      ring
    have hint_re_eq :
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), ((starRingEnd ℂ) (f (ψ - φ)) * f (ψ + φ)).re =
          ∫ ψ in (0 : ℝ)..(2 * Real.pi),
            (1 - 2 * (Real.sin ((θ (ψ + φ) - θ (ψ - φ)) / 2)) ^ 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_shift_of_ae hθ_ae (-φ), ae_shift_of_ae hθ_ae φ] with ψ h1 h2 _
      have h1' : Complex.unitCircleParam (θ (ψ - φ)) = f (ψ - φ) := by
        simpa only [sub_eq_add_neg] using h1
      rw [← h1', ← h2, unitCircleParam_conj_mul_re]
    rw [h_l2, Complex.real_smul, Complex.ofReal_inv]
    change Complex.reCLM (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ) (f (ψ - φ)) * f (ψ + φ)) =
      1 - 2 * hallJ θ φ
    rw [← Complex.ofReal_inv, Complex.reCLM_apply, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm hint_prod]
    change (2 * Real.pi)⁻¹ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), ((starRingEnd ℂ) (f (ψ - φ)) * f (ψ + φ)).re =
      1 - 2 * hallJ θ φ
    rw [hint_re_eq, intervalIntegral.integral_sub intervalIntegrable_const (hsin_int.const_mul 2),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_const_mul, hallJ_apply]
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [h2pi_ne]
  have hre := Complex.reCLM.hasSum hsum_inner
  rw [Complex.reCLM_apply, hinner_eq] at hre
  refine hre.congr_fun fun n ↦ ?_
  rw [hterm n]
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  have hexp_re : (Complex.exp (Complex.I * (2 * (n : ℂ) * φ))).re =
      Real.cos (2 * (n : ℝ) * φ) := by
    rw [show Complex.I * (2 * (n : ℂ) * (φ : ℂ)) = ((2 * (n : ℝ) * φ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    ring
  rw [hexp_re]
  ring

private lemma hasSum_nat_fold_int {f : ℤ → ℝ} {L : ℝ} (hf : HasSum f L) :
    HasSum (fun k : ℕ ↦ if k = 0 then f 0 else f (k : ℤ) + f (-(k : ℤ))) L := by
  let G : ℕ × Bool → ℝ := fun p ↦
    if p.1 = 0 then (if p.2 then f 0 else 0)
    else if p.2 then f (-(p.1 : ℤ)) else f (p.1 : ℤ)
  let φ : ℤ → ℕ × Bool := fun n ↦
    if n = 0 then (0, true) else (n.natAbs, decide (n < 0))
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    dsimp only [φ] at hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exact ha.trans hb.symm
    · simp only [ha, ↓reduceIte, hb, Prod.mk.injEq] at hab
      omega
    · simp only [ha, ↓reduceIte, hb, Prod.mk.injEq] at hab
      omega
    · simp only [ha, ↓reduceIte, hb, Prod.mk.injEq, decide_eq_decide] at hab
      omega
  have hG_out : ∀ p ∉ Set.range φ, G p = 0 := by
    intro p hp
    rcases p with ⟨k, b⟩
    by_cases hk : k = 0
    · by_cases hb : b
      · exact False.elim (hp ⟨0, by simp [φ, hk, hb]⟩)
      · simp [G, hk, hb]
    · exfalso
      apply hp
      cases b
      · refine ⟨(k : ℤ), ?_⟩
        have hne : (k : ℤ) ≠ 0 := by omega
        have hnot : ¬ ((k : ℤ) < 0) := by omega
        dsimp only [φ]
        rw [ite_eq_right hne, decide_eq_false hnot, Int.natAbs_natCast]
      · refine ⟨-(k : ℤ), ?_⟩
        have hne : -(k : ℤ) ≠ 0 := by omega
        have hlt : -(k : ℤ) < 0 := by omega
        dsimp only [φ]
        rw [ite_eq_right hne, decide_eq_true hlt, Int.natAbs_neg, Int.natAbs_natCast]
  have hG_comp : G ∘ φ = f := by
    ext n
    by_cases hn : n = 0
    · simp [G, φ, hn]
    · dsimp only [Function.comp_apply, φ]
      rw [ite_eq_right hn]
      by_cases hlt : n < 0
      · have hna : n.natAbs ≠ 0 := by omega
        have hcast : -((n.natAbs : ℕ) : ℤ) = n := by omega
        simp only [G, hna, ↓reduceIte, hlt, decide_true, hcast]
      · have hna : n.natAbs ≠ 0 := by omega
        have hcast : ((n.natAbs : ℕ) : ℤ) = n := Int.natAbs_of_nonneg (not_lt.mp hlt)
        simp only [G, hna, ↓reduceIte, hlt, decide_false, Bool.false_eq_true, hcast]
  have hG_sum : HasSum G L :=
    (Function.Injective.hasSum_iff hφ_inj hG_out).mp (hG_comp ▸ hf)
  have hsig : HasSum (fun p : Σ _ : ℕ, Bool ↦ G (p.1, p.2)) L :=
    ((Equiv.sigmaEquivProd ℕ Bool).hasSum_iff).mpr hG_sum
  have hnat := hsig.sigma (g := fun k : ℕ ↦ G (k, false) + G (k, true)) fun k ↦ by
    have hfin := hasSum_fintype (fun b : Bool ↦ G (k, b))
    simpa [add_comm] using hfin
  refine hnat.congr_fun fun k ↦ ?_
  by_cases hk : k = 0 <;> simp [G, hk]

/-- **Fourier--Hall series identity `(2.3)`**: for any $2\pi$-periodic unimodular $L^2$ boundary
map `f` with `Complex.unitCircleParam (θ x) = f x` almost everywhere and Fourier coefficients
`d n = fourierCoeffOn Real.two_pi_pos f n`,
$\sum_{m=1}^\infty \frac{3\sqrt{3}}{\pi(9m^2 - 1)} (|d_{3m}|^2 + |d_{-3m}|^2) =
|d_1|^2 + \frac{3\sqrt{3}}{\pi}|d_0|^2 + |d_{-1}|^2 -
\frac{8}{\pi}\int_0^{\pi/2} M(\varphi)(1 - 2 J(\varphi))\,d\varphi$. -/
theorem hallM_parseval_tsum_eq {f : ℝ → ℂ} {θ : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_norm : ∀ x : ℝ, ‖f x‖ = 1)
    (hf_memLp : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hθ_ae : ∀ᵐ x : ℝ, Complex.unitCircleParam (θ x) = f x) :
    let d : ℤ → ℂ := fourierCoeffOn Real.two_pi_pos f
    HasSum
      (fun m : ℕ ↦
        (3 * Real.sqrt 3 / (Real.pi * (9 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1))) *
          (‖d (3 * ((m + 1 : ℕ) : ℤ))‖ ^ 2 + ‖d (-(3 * ((m + 1 : ℕ) : ℤ)))‖ ^ 2))
      ((‖d 1‖ ^ 2 + (3 * Real.sqrt 3 / Real.pi) * ‖d 0‖ ^ 2 + ‖d (-1)‖ ^ 2) -
        (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * (1 - 2 * hallJ θ φ)) := by
  intro d
  have hsum_zero : HasSum (fun n : ℤ ↦ ‖d n‖ ^ 2) 1 := by
    have h0 := parseval_shift_hallJ_eq hf_per hf_norm hf_memLp hθ_ae 0
    simpa [hallJ_zero] using h0
  have hsumm_d : Summable (fun n : ℤ ↦ ‖d n‖ ^ 2) := hsum_zero.summable
  have hM_int : IntervalIntegrable hallM volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by positivity)]
    exact continuousOn_hallM_Icc
  let F : ℤ → ℝ → ℝ := fun n φ ↦ hallM φ * (‖d n‖ ^ 2 * Real.cos (2 * (n : ℝ) * φ))
  let bound : ℤ → ℝ → ℝ := fun n φ ↦ ‖d n‖ ^ 2 * |hallM φ|
  have hF_meas : ∀ n : ℤ, AEStronglyMeasurable (F n) (volume.restrict (Ι 0 (Real.pi / 2))) := by
    intro n
    have hcont : ContinuousOn (F n) (Set.Icc 0 (Real.pi / 2)) :=
      continuousOn_hallM_Icc.mul (Continuous.continuousOn
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
    rw [Set.uIoc_of_le (by positivity)]
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ n : ℤ, ∀ᵐ φ ∂volume, φ ∈ Ι (0 : ℝ) (Real.pi / 2) → ‖F n φ‖ ≤ bound n φ :=
    fun n ↦ Eventually.of_forall fun φ _ ↦ by
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖d n‖)]
      calc |hallM φ| * (‖d n‖ ^ 2 * |Real.cos (2 * (n : ℝ) * φ)|)
          ≤ |hallM φ| * (‖d n‖ ^ 2 * 1) := by
            gcongr
            exact Real.abs_cos_le_one _
        _ = ‖d n‖ ^ 2 * |hallM φ| := by ring
  have bound_summable : ∀ᵐ φ ∂volume, φ ∈ Ι (0 : ℝ) (Real.pi / 2) →
      Summable fun n : ℤ ↦ bound n φ :=
    Eventually.of_forall fun φ _ ↦ hsumm_d.mul_right |hallM φ|
  have bound_integrable : IntervalIntegrable (fun φ ↦ ∑' n : ℤ, bound n φ)
      volume 0 (Real.pi / 2) := by
    have heq : (fun φ : ℝ ↦ ∑' n : ℤ, bound n φ) =
        fun φ : ℝ ↦ (∑' n : ℤ, ‖d n‖ ^ 2) * |hallM φ| := by
      ext φ
      exact tsum_mul_right
    rw [heq]
    exact hM_int.abs.const_mul _
  have h_lim : ∀ᵐ φ ∂volume, φ ∈ Ι (0 : ℝ) (Real.pi / 2) →
      HasSum (fun n : ℤ ↦ F n φ) (hallM φ * (1 - 2 * hallJ θ φ)) :=
    Eventually.of_forall fun φ _ ↦
      (parseval_shift_hallJ_eq hf_per hf_norm hf_memLp hθ_ae φ).mul_left (hallM φ)
  have hsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence
    bound hF_meas h_bound bound_summable bound_integrable h_lim
  have hsum_scaled := hsum_int.mul_left (8 / Real.pi)
  have hfold := hasSum_nat_fold_int hsum_scaled
  have hpull (n : ℤ) :
      (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), F n φ =
        ‖d n‖ ^ 2 * ((8 / Real.pi) *
          ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * Real.cos (2 * (n.natAbs : ℝ) * φ)) := by
    have hcos_abs (φ : ℝ) : Real.cos (2 * (n : ℝ) * φ) = Real.cos (2 * (n.natAbs : ℝ) * φ) := by
      rcases Int.natAbs_eq n with hpos | hneg
      · conv_lhs => rw [hpos]
        simp
      · conv_lhs => rw [hneg]
        simp [Real.cos_neg]
    have hfun : (fun φ : ℝ ↦ F n φ) =
        fun φ : ℝ ↦ ‖d n‖ ^ 2 * (hallM φ * Real.cos (2 * (n.natAbs : ℝ) * φ)) := by
      ext φ
      dsimp only [F]
      rw [hcos_abs φ]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    ring
  let G : ℕ → ℝ := fun k ↦
    (if k = 0 then ‖d 0‖ ^ 2 else ‖d (k : ℤ)‖ ^ 2 + ‖d (-(k : ℤ))‖ ^ 2) *
      ((8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * Real.cos (2 * (k : ℝ) * φ))
  have hG_sum : HasSum G ((8 / Real.pi) *
      ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * (1 - 2 * hallJ θ φ)) := by
    refine hfold.congr_fun fun k ↦ ?_
    dsimp only [G]
    by_cases hk : k = 0
    · subst hk
      simp [hpull 0]
    · simp only [hk, ↓reduceIte]
      rw [hpull (k : ℤ), hpull (-(k : ℤ))]
      simp only [Int.natAbs_natCast, Int.natAbs_neg]
      ring
  have hG0 : G 0 = (3 * Real.sqrt 3 / Real.pi) * ‖d 0‖ ^ 2 := by
    simp only [G, ↓reduceIte, hallM_cos_integral_zero]
    ring
  have hG1 : G 1 = ‖d 1‖ ^ 2 + ‖d (-1)‖ ^ 2 := by
    simp only [G, one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one, hallM_cos_integral_one]
  have hshift : HasSum (fun b ↦ -G (b + 2))
      ((‖d 1‖ ^ 2 + (3 * Real.sqrt 3 / Real.pi) * ‖d 0‖ ^ 2 + ‖d (-1)‖ ^ 2) -
        (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * (1 - 2 * hallJ θ φ)) := by
    have h0 := ((hasSum_nat_add_iff' 2 (f := G)).mpr hG_sum).neg
    rw [Finset.sum_range_succ, Finset.sum_range_one, hG0, hG1] at h0
    convert h0 using 1
    ring
  let g : ℕ → ℕ := fun m ↦ 3 * m + 1
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    dsimp only [g] at hab
    omega
  have hg_out : ∀ j ∉ Set.range g, -G (j + 2) = 0 := by
    intro j hj
    have hndvd : ¬ 3 ∣ (j + 2) := by
      intro hdvd
      obtain ⟨q, hq⟩ := hdvd
      rcases q with _ | m
      · omega
      · exact hj ⟨m, by dsimp [g]; omega⟩
    dsimp only [G]
    have hne0 : j + 2 ≠ 0 := by omega
    rw [ite_eq_right hne0, hallM_cos_integral_of_not_dvd (by omega) hndvd, mul_zero, neg_zero]
  have hcomp := (Function.Injective.hasSum_iff hg_inj hg_out).mpr hshift
  refine hcomp.congr_fun fun m ↦ ?_
  dsimp only [Function.comp_apply, g, G]
  have hne0 : 3 * m + 1 + 2 ≠ 0 := by omega
  have h3m : 3 * m + 1 + 2 = 3 * (m + 1) := by ring
  rw [ite_eq_right hne0, h3m, hallM_cos_integral_three_mul (by omega)]
  have hcast : ((3 * (m + 1) : ℕ) : ℤ) = 3 * ((m + 1 : ℕ) : ℤ) := by
    push_cast; ring
  rw [hcast]
  ring

/-- **Upper bound from the Fourier--Hall identity `(2.3)`**:
$\frac{8}{\pi} \int_0^{\pi/2} M(\varphi)(1 - 2J(\varphi))\,d\varphi \le
|d_1|^2 + \frac{3\sqrt{3}}{\pi}|d_0|^2 + |d_{-1}|^2$. -/
theorem hallM_parseval_upper_bound {f : ℝ → ℂ} {θ : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_norm : ∀ x : ℝ, ‖f x‖ = 1)
    (hf_memLp : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hθ_ae : ∀ᵐ x : ℝ, Complex.unitCircleParam (θ x) = f x) :
    let d : ℤ → ℂ := fourierCoeffOn Real.two_pi_pos f
    (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * (1 - 2 * hallJ θ φ) ≤
      ‖d 1‖ ^ 2 + (3 * Real.sqrt 3 / Real.pi) * ‖d 0‖ ^ 2 + ‖d (-1)‖ ^ 2 := by
  intro d
  have hsum := hallM_parseval_tsum_eq hf_per hf_norm hf_memLp hθ_ae
  have hnonneg : 0 ≤ (‖d 1‖ ^ 2 + (3 * Real.sqrt 3 / Real.pi) * ‖d 0‖ ^ 2 + ‖d (-1)‖ ^ 2) -
      (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * (1 - 2 * hallJ θ φ) := by
    refine hsum.nonneg fun m ↦ ?_
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
    have hden : 0 < Real.pi * (9 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1) := by
      have h9 : 0 < 9 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
      exact mul_pos Real.pi_pos h9
    exact mul_nonneg (div_nonneg (by positivity) hden.le) (by positivity)
  linarith

private lemma intervalIntegrable_hallM_mul_hallJ_of_monotone {θ : ℝ → ℝ} (hθ : Monotone θ) :
    IntervalIntegrable (fun φ ↦ hallM φ * hallJ θ φ) volume 0 (Real.pi / 2) := by
  have hM_int : IntervalIntegrable hallM volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by positivity)]
    exact continuousOn_hallM_Icc
  have hmeas : AEStronglyMeasurable (fun φ ↦ hallM φ * hallJ θ φ)
      (volume.restrict (Ι 0 (Real.pi / 2))) := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
        (f := fun n φ ↦ hallM φ * hallJ (steklov θ n) φ) (fun n ↦ ?_) ?_
    · have hcont : ContinuousOn (fun φ ↦ hallM φ * hallJ (steklov θ n) φ)
          (Set.Icc 0 (Real.pi / 2)) :=
        continuousOn_hallM_Icc.mul (continuous_hallJ (continuous_steklov hθ n)).continuousOn
      rw [Set.uIoc_of_le (by positivity)]
      exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · exact Eventually.of_forall fun φ ↦
        tendsto_const_nhds.mul (tendsto_hallJ_steklov hθ φ)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at hM_int ⊢
  rw [Set.uIoc_of_le (by positivity)] at hmeas
  refine hM_int.mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun φ hφ ↦ ?_
  have hM_nn : 0 ≤ hallM φ := hallM_nonneg_on_Icc (Set.Ioc_subset_Icc_self hφ)
  have hJ_nn : 0 ≤ hallJ θ φ := hallJ_nonneg θ φ
  have hJ_le : hallJ θ φ ≤ 1 := hallJ_le_one (measurable_of_monotone hθ) φ
  rw [Real.norm_of_nonneg (mul_nonneg hM_nn hJ_nn)]
  exact mul_le_of_le_one_right hM_nn hJ_le

/-- **Heinz coefficient lower bound `(1.7)`** from a monotone or antitone boundary lift `θ` and
periodic unimodular `L²` boundary map `f` satisfying `Complex.unitCircleParam (θ x) = f x` a.e.
and the coefficient formulas `(2.7)`--`(2.8)`. -/
theorem heinz_coeff_lower_bound_of_monotone_or_antitone {α : ℝ} (hα : -1 < α)
    {c : ℤ → ℂ} {f : ℝ → ℂ} {θ : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_norm : ∀ x : ℝ, ‖f x‖ = 1)
    (hf_memLp : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hc_pos : ∀ k : ℕ, c (k : ℤ) = (2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * φ) * f φ)
    (hc_neg : ∀ k : ℕ, 1 ≤ k → c (-(k : ℤ)) = (2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (kernelP α k 1 : ℂ)⁻¹ * Complex.exp (Complex.I * (k : ℂ) * φ) * f φ)
    (hθ_ord : (Monotone θ ∧ ∀ x : ℝ, θ (x + 2 * Real.pi) = θ x + 2 * Real.pi) ∨
      (Antitone θ ∧ ∀ x : ℝ, θ (x + 2 * Real.pi) = θ x - 2 * Real.pi))
    (hθ_ae : ∀ᵐ x : ℝ, Complex.unitCircleParam (θ x) = f x) :
    27 / (4 * Real.pi ^ 2) ≤
      ‖c 1‖ ^ 2 + (3 * Real.sqrt 3 / Real.pi) * ‖c 0‖ ^ 2 + (α + 1)⁻¹ ^ 2 * ‖c (-1)‖ ^ 2 := by
  let d : ℤ → ℂ := fourierCoeffOn Real.two_pi_pos f
  have hd0 : d 0 = c 0 := by
    have hc0 : c 0 = (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (0 : ℤ) * φ) * f φ := by
      simpa using hc_pos 0
    dsimp only [d]
    rw [fourierCoeffOn_two_pi_eq f 0, hc0]
  have hd1 : d 1 = c 1 := by
    have hc1 : c 1 = (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (1 : ℤ) * φ) * f φ := by
      simpa using hc_pos 1
    dsimp only [d]
    rw [fourierCoeffOn_two_pi_eq f 1, hc1]
  have hα_pos : 0 < α + 1 := by linarith
  have hd_neg1 : d (-1) = ((α + 1 : ℝ)⁻¹ : ℂ) * c (-1) := by
    have hP : kernelP α 1 1 = (α + 1)⁻¹ := kernelP_one_eq_inv hα
    have hc1 : c (-1) = (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (kernelP α 1 1 : ℂ)⁻¹ * Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * φ) * f φ := by
      simpa using hc_neg 1 le_rfl
    have hα1 : ((α + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
    rw [hP] at hc1
    dsimp only [d]
    rw [fourierCoeffOn_two_pi_eq f (-1), hc1]
    have hpull : ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (((α + 1)⁻¹ : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * φ) * f φ =
        ((α + 1 : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * ((-1 : ℤ) : ℂ) * φ) * f φ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [← Complex.ofReal_inv, inv_inv]
      simp only [Nat.cast_one, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_neg]
      ring
    rw [hpull]
    have hlhs : ((α + 1 : ℝ) : ℂ)⁻¹ *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (((α + 1 : ℝ) : ℂ) *
              ∫ φ in (0 : ℝ)..(2 * Real.pi),
                Complex.exp (-Complex.I * ((-1 : ℤ) : ℂ) * φ) * f φ)) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * ((-1 : ℤ) : ℂ) * φ) * f φ := by
      field_simp [hα1]
    simpa [Complex.ofReal_inv] using hlhs.symm
  have hd_neg1_norm : ‖d (-1)‖ ^ 2 = (α + 1)⁻¹ ^ 2 * ‖c (-1)‖ ^ 2 := by
    rw [hd_neg1, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le), mul_pow]
  have hM_int : IntervalIntegrable hallM volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by positivity)]
    exact continuousOn_hallM_Icc
  have hMJ_int : IntervalIntegrable (fun φ ↦ hallM φ * hallJ θ φ) volume 0 (Real.pi / 2) := by
    rcases hθ_ord with ⟨hmono, _⟩ | ⟨hanti, _⟩
    · exact intervalIntegrable_hallM_mul_hallJ_of_monotone hmono
    · have heq : (fun φ ↦ hallM φ * hallJ θ φ) = fun φ ↦ hallM φ * hallJ (fun x ↦ -θ x) φ := by
        ext φ; rw [hallJ_neg_fun]
      rw [heq]
      exact intervalIntegrable_hallM_mul_hallJ_of_monotone hanti.neg
  have h_hall_ineq : (16 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * hallJ θ φ ≤
      3 * Real.sqrt 3 / Real.pi - 27 / (4 * Real.pi ^ 2) := by
    rcases hθ_ord with ⟨hmono, hper⟩ | ⟨hanti, hper⟩
    · exact hall_integral_ineq_of_monotone' hmono hper
    · exact hall_integral_ineq_of_antitone' hanti hper
  have hsplit :
      (8 / Real.pi) * (∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * (1 - 2 * hallJ θ φ)) =
        (8 / Real.pi) * (∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ) -
          (16 / Real.pi) * (∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * hallJ θ φ) := by
    have hfun : (fun φ ↦ hallM φ * (1 - 2 * hallJ θ φ)) =
        fun φ ↦ hallM φ - 2 * (hallM φ * hallJ θ φ) := by
      ext φ; ring
    rw [hfun, intervalIntegral.integral_sub hM_int (hMJ_int.const_mul 2),
      intervalIntegral.integral_const_mul]
    ring
  have hlow : 27 / (4 * Real.pi ^ 2) ≤
      (8 / Real.pi) * (∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * (1 - 2 * hallJ θ φ)) := by
    have hM := hallM_integral_eq
    linarith [h_hall_ineq, hsplit, hM]
  have hup := hallM_parseval_upper_bound hf_per hf_norm hf_memLp hθ_ae
  dsimp only at hup
  dsimp only [d] at hd0 hd1 hd_neg1_norm
  rw [hd0, hd1, hd_neg1_norm] at hup
  exact hlow.trans hup

end Papers.arxiv_2401_10434
