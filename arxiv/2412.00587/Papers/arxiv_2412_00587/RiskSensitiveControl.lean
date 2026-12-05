module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stettner, "Stability of long run
   functionals with respect to stationary Markov controls", arXiv:2412.00587,
   https://arxiv.org/abs/2412.00587. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00587.Defs
public import Papers.arxiv_2412_00587.RiskSensitiveBellman
public import Papers.arxiv_2412_00587.RiskSensitiveExpSum
public import Papers.arxiv_2412_00587.RiskSensitiveSolution

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.Instances.Real.Lemmas
import Papers.arxiv_2412_00587.TotalVariation

/-!
# Continuity of Risk-Sensitive Occupation and Cost Functionals (Theorem 3)

Formalizes Theorem 3 from Section 3 of Lukasz Stettner,
*Stability of long run functionals with respect to stationary Markov controls* (`arXiv:2412.00587`),
combining Corollaries 1–2 and Proposition 3 to prove uniform-in-`B` continuity of the
risk-sensitive empirical occupation functional `λ_x^{u, α}(B)` and continuity of the
risk-sensitive cost rate `I_x^α(u)` under `(UE)`, `(ME)`, and `(m1)`.

## Main declarations

* `Papers.arxiv_2412_00587.tendsto_iSup_riskSensitiveEventRate`: Theorem 3, part 1.
* `Papers.arxiv_2412_00587.tendsto_riskSensitiveCostRate`: Theorem 3, part 2.
* `Papers.arxiv_2412_00587.binaryRiskKernel`,
  `Papers.arxiv_2412_00587.riskSensitiveControl_nonvacuous_bool`: joint non-vacuity witness for
  `(UE)`, `(ME)`, and `(m1)` on `Bool × [0, 1]`.

## Source correspondence

`main.tex` (`arXiv:2412.00587`), Section 3:
* Theorem 3 (lines 355–367): `tendsto_iSup_riskSensitiveEventRate`,
  `tendsto_riskSensitiveCostRate`, `riskSensitiveControl_nonvacuous_bool`.

## Formalization Notes

None in this module (Theorem 3 holds unconditionally from Corollaries 1–2 and Proposition 3).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Theorem 3: Continuity of Risk-Sensitive Occupation and Cost Functionals -/

section TheoremThree

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

/-- **Theorem 3 (Part 1, Uniform Continuity of Risk-Sensitive Occupation Functional):**
Under `(UE)`, `(ME)`, and `(m1)` (`ControlKernelConverges`), for any `α ≠ 0` and `x : E`,
`sup_{B ∈ ℰ} |λ_x^{u_n, α}(B) - λ_x^{u, α}(B)| → 0` as `n → ∞`. -/
theorem tendsto_iSup_riskSensitiveEventRate
    [MeasurableSpace.CountableOrCountablyGenerated E E]
    (P : Kernel (E × U) E) [IsMarkovKernel P] {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    {m : ℕ} {K : ℝ} (hME : MinorizationEquivKernel P m K)
    {u_n : ℕ → E → U} {hu_n : ∀ n, Measurable (u_n n)} {u : E → U} {hu : Measurable u}
    (hConv : ControlKernelConverges P u_n hu_n u hu) {α : ℝ} (hα : α ≠ 0) (x : E) :
    Tendsto
      (fun n ↦
        ⨆ (B : Set E) (_ : MeasurableSet B),
          |riskSensitiveEventRate P B α (u_n n) (hu_n n) x -
            riskSensitiveEventRate P B α u hu x|)
      atTop (𝓝 0) := by
  obtain ⟨_, hK, _⟩ := minorizationEquivKernel_iff.mp hME
  set B_sp := 2 * (m : ℝ) * 1 + Real.log K / |α|
  have hB_nonneg : 0 ≤ B_sp :=
    add_nonneg (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg m)) zero_le_one)
      (div_nonneg (Real.log_nonneg hK) (abs_nonneg α))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (4 * B_sp / ε)
  set k₁ := max k 1
  have hk₁_pos : 1 ≤ k₁ := le_max_right k 1
  have hk₁_real : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁_pos
  have htail : 2 * B_sp / (k₁ : ℝ) < ε / 2 := by
    rw [div_lt_div_iff₀ hk₁_real two_pos]
    have hk_le : (k : ℝ) ≤ (k₁ : ℝ) := Nat.cast_le.mpr (le_max_left k 1)
    have hmul := mul_lt_mul_of_pos_right hk_gt hε
    rw [div_mul_cancel₀ _ hε.ne'] at hmul
    nlinarith
  have hprop3 := (tendsto_iSup_log_event_exp_ratio P hConv hk₁_pos α x).const_mul
    (1 / ((k₁ : ℝ) * |α|))
  rw [mul_zero] at hprop3
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hprop3 (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hN_n := hN n hn
  rw [Real.dist_eq, sub_zero] at hN_n
  have hsup_bound : ∀ B : Set E, MeasurableSet B →
      0 ≤ |riskSensitiveEventRate P B α (u_n n) (hu_n n) x -
            riskSensitiveEventRate P B α u hu x| ∧
      |riskSensitiveEventRate P B α (u_n n) (hu_n n) x -
          riskSensitiveEventRate P B α u hu x| ≤
        (1 / ((k₁ : ℝ) * |α|)) *
          (⨆ (B' : Set E) (_ : MeasurableSet B'),
            |Real.log
              ((∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, B'.indicator (fun _ ↦ (1 : ℝ)) (ω i))
                  ∂(controlledChainLaw P (u_n n) (hu_n n) x)) /
                (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, B'.indicator (fun _ ↦ (1 : ℝ)) (ω i))
                  ∂(controlledChainLaw P u hu x)))|) +
          2 * B_sp / (k₁ : ℝ) := by
    intro B hB
    refine ⟨abs_nonneg _, ?_⟩
    let fB : E → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
    have hfB_meas : Measurable fB := measurable_const.indicator hB
    have hfB_bdd : ∀ y, |fB y| ≤ 1 := fun y ↦ by
      dsimp [fB]; by_cases hy : y ∈ B <;> simp [hy]
    obtain ⟨lam_n, w_n, hw_n_meas, ⟨Cw_n, hbw_n⟩, hsp_n, _, hsol_n⟩ :=
      exists_riskBellman_solution P hUE hME hfB_meas zero_le_one hfB_bdd hα (u_n n) (hu_n n)
    obtain ⟨lam, w, hw_meas, ⟨Cw, hbw⟩, hsp, _, hsol⟩ :=
      exists_riskBellman_solution P hUE hME hfB_meas zero_le_one hfB_bdd hα u hu
    have hrate_n : riskSensitiveEventRate P B α (u_n n) (hu_n n) x = lam_n := by
      rw [riskSensitiveEventRate_def]
      exact liminf_scaled_log_integral_exp_eq P hfB_meas hfB_bdd hα (u_n n) (hu_n n)
        hw_n_meas hbw_n hsp_n hsol_n x
    have hrate : riskSensitiveEventRate P B α u hu x = lam := by
      rw [riskSensitiveEventRate_def]
      exact liminf_scaled_log_integral_exp_eq P hfB_meas hfB_bdd hα u hu
        hw_meas hbw hsp hsol x
    rw [hrate_n, hrate]
    have hcor2 := abs_riskBellman_eigenvalue_sub_le P hfB_meas hfB_bdd hα
      (u_n n) (hu_n n) u hu hw_n_meas hw_meas
      (C_w := max Cw_n Cw) (fun y ↦ le_trans (hbw_n y) (le_max_left _ _))
      (fun y ↦ le_trans (hbw y) (le_max_right _ _)) hsp_n hsp hsol_n hsol k₁ x
    have hdiv := div_le_div_of_nonneg_right hcor2 hk₁_real.le
    rw [mul_div_cancel_left₀ _ hk₁_real.ne', add_div] at hdiv
    have hsum_meas : Measurable (fun ω : ℕ → E ↦ ∑ i ∈ Finset.range k₁, fB (ω i)) :=
      Finset.measurable_sum (Finset.range k₁) fun _ _ ↦ hfB_meas.comp (measurable_pi_apply _)
    have hsum_bdd : ∀ ω : ℕ → E, |∑ i ∈ Finset.range k₁, fB (ω i)| ≤ (k₁ : ℝ) * 1 :=
      abs_finset_sum_eval_le k₁ fun _ _ ↦ hfB_bdd
    have hpos1 := integral_exp_pos
      (integrable_exp_mul (controlledChainLaw P (u_n n) (hu_n n) x) α hsum_meas hsum_bdd)
    have hpos2 := integral_exp_pos
      (integrable_exp_mul (controlledChainLaw P u hu x) α hsum_meas hsum_bdd)
    have hlog_eq : |(1 / α) * Real.log (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, fB (ω i))
          ∂(controlledChainLaw P (u_n n) (hu_n n) x)) -
        (1 / α) * Real.log (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, fB (ω i))
          ∂(controlledChainLaw P u hu x))| / (k₁ : ℝ) =
        (1 / ((k₁ : ℝ) * |α|)) *
          |Real.log
            ((∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, fB (ω i))
                ∂(controlledChainLaw P (u_n n) (hu_n n) x)) /
              (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, fB (ω i))
                ∂(controlledChainLaw P u hu x)))| := by
      rw [← mul_sub, abs_mul, Real.log_div hpos1.ne' hpos2.ne', one_div, abs_inv]
      field_simp [hk₁_real.ne', abs_ne_zero.mpr hα]
    have hBDD : BddAbove (Set.range fun B' : Set E ↦
        ⨆ (_ : MeasurableSet B'),
          |Real.log
            ((∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, B'.indicator (fun _ ↦ (1 : ℝ)) (ω i))
                ∂(controlledChainLaw P (u_n n) (hu_n n) x)) /
              (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, B'.indicator (fun _ ↦ (1 : ℝ)) (ω i))
                ∂(controlledChainLaw P u hu x)))|) := by
      refine ⟨2 * ((k₁ : ℝ) * |α|), ?_⟩
      rintro _ ⟨B', rfl⟩
      by_cases hB' : MeasurableSet B'
      · simp only [ciSup_pos hB']
        let gB' : E → ℝ := B'.indicator (fun _ ↦ (1 : ℝ))
        have hgB'_meas : Measurable gB' := measurable_const.indicator hB'
        have hgB'_bdd : ∀ y, |gB' y| ≤ 1 := fun y ↦ by
          dsimp [gB']; by_cases hy : y ∈ B' <;> simp [hy]
        have hs_meas : Measurable (fun ω : ℕ → E ↦ ∑ i ∈ Finset.range k₁, gB' (ω i)) :=
          Finset.measurable_sum (Finset.range k₁) fun _ _ ↦ hgB'_meas.comp (measurable_pi_apply _)
        have hs_bdd : ∀ ω : ℕ → E, |∑ i ∈ Finset.range k₁, gB' (ω i)| ≤ (k₁ : ℝ) * 1 :=
          abs_finset_sum_eval_le k₁ fun _ _ ↦ hgB'_bdd
        have h1 := log_integral_exp_bounds
          (controlledChainLaw P (u_n n) (hu_n n) x) α hs_meas hs_bdd
        have h2 := log_integral_exp_bounds (controlledChainLaw P u hu x) α hs_meas hs_bdd
        have hp1 := integral_exp_pos
          (integrable_exp_mul (controlledChainLaw P (u_n n) (hu_n n) x) α hs_meas hs_bdd)
        have hp2 := integral_exp_pos
          (integrable_exp_mul (controlledChainLaw P u hu x) α hs_meas hs_bdd)
        rw [Real.log_div hp1.ne' hp2.ne', abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · simp only [ciSup_neg hB', Real.sSup_empty]
        exact mul_nonneg two_pos.le (mul_nonneg hk₁_real.le (abs_nonneg α))
    have hle_sup := le_ciSup hBDD B
    simp only [ciSup_pos hB] at hle_sup
    rw [hlog_eq] at hdiv
    exact le_trans hdiv (add_le_add
      (mul_le_mul_of_nonneg_left hle_sup
        (one_div_nonneg.mpr (mul_nonneg hk₁_real.le (abs_nonneg α))))
      le_rfl)
  have hN_nonneg : 0 ≤ (1 / ((k₁ : ℝ) * |α|)) *
      (⨆ (B' : Set E) (_ : MeasurableSet B'),
        |Real.log
          ((∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, B'.indicator (fun _ ↦ (1 : ℝ)) (ω i))
              ∂(controlledChainLaw P (u_n n) (hu_n n) x)) /
            (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, B'.indicator (fun _ ↦ (1 : ℝ)) (ω i))
              ∂(controlledChainLaw P u hu x)))|) :=
    mul_nonneg (one_div_nonneg.mpr (mul_nonneg hk₁_real.le (abs_nonneg α)))
      (Real.iSup_nonneg fun B' ↦ by
        by_cases hB' : MeasurableSet B'
        · simp only [ciSup_pos hB']; exact abs_nonneg _
        · simp only [ciSup_neg hB', Real.sSup_empty]; exact le_rfl)
  have hnonneg_sup := (ciSup_measurableSet_le
    (add_nonneg hN_nonneg (div_nonneg (mul_nonneg two_pos.le hB_nonneg) hk₁_real.le))
    hsup_bound).1
  have hle_total := (ciSup_measurableSet_le
    (add_nonneg hN_nonneg (div_nonneg (mul_nonneg two_pos.le hB_nonneg) hk₁_real.le))
    hsup_bound).2
  rw [abs_of_nonneg hnonneg_sup]
  rw [abs_of_nonneg hN_nonneg] at hN_n
  linarith

/-- **Theorem 3 (Part 2, Continuity of Risk-Sensitive Cost Functional):**
Under `(UE)`, `(ME)`, and `(m1)` with `u_n(y) → u(y)` for every `y ∈ E`, for any `α ≠ 0`, `x : E`,
and bounded measurable `c : E → U → ℝ` continuous in its second argument,
`I_x^α(u_n) → I_x^α(u)` as `n → ∞`. -/
theorem tendsto_riskSensitiveCostRate
    [MeasurableSpace.CountableOrCountablyGenerated E E] [TopologicalSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    {m : ℕ} {K : ℝ} (hME : MinorizationEquivKernel P m K)
    {u_n : ℕ → E → U} {hu_n : ∀ n, Measurable (u_n n)} {u : E → U} {hu : Measurable u}
    (hConv : ControlKernelConverges P u_n hu_n u hu)
    (hu_lim : ∀ y : E, Tendsto (fun n ↦ u_n n y) atTop (𝓝 (u y)))
    {c : E → U → ℝ} (hc_meas : Measurable (Function.uncurry c))
    {M_c : ℝ} (hc_bdd : ∀ y a, |c y a| ≤ M_c)
    (hc_cont : ∀ y : E, Continuous (fun a ↦ c y a))
    {α : ℝ} (hα : α ≠ 0) (x : E) :
    Tendsto (fun n ↦ riskSensitiveCostRate P c α (u_n n) (hu_n n) x)
      atTop (𝓝 (riskSensitiveCostRate P c α u hu x)) := by
  obtain ⟨_, hK, _⟩ := minorizationEquivKernel_iff.mp hME
  have hMc : 0 ≤ M_c := le_trans (abs_nonneg _) (hc_bdd x (u x))
  set B_sp := 2 * (m : ℝ) * M_c + Real.log K / |α|
  have hB_nonneg : 0 ≤ B_sp :=
    add_nonneg (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg m)) hMc)
      (div_nonneg (Real.log_nonneg hK) (abs_nonneg α))
  let fn : ℕ → E → ℝ := fun n y ↦ c y (u_n n y)
  let f : E → ℝ := fun y ↦ c y (u y)
  have hfn_meas : ∀ n, Measurable (fn n) := fun n ↦ hc_meas.comp (measurable_id.prodMk (hu_n n))
  have hf_meas : Measurable f := hc_meas.comp (measurable_id.prodMk hu)
  have hfn_bdd : ∀ n y, |fn n y| ≤ M_c := fun n y ↦ hc_bdd y (u_n n y)
  have hf_bdd : ∀ y, |f y| ≤ M_c := fun y ↦ hc_bdd y (u y)
  have hfn_lim : ∀ y, Tendsto (fun n ↦ fn n y) atTop (𝓝 (f y)) := fun y ↦
    ((hc_cont y).tendsto (u y)).comp (hu_lim y)
  obtain ⟨lam, w, hw_meas, ⟨Cw, hbw⟩, hsp, _, hsol⟩ :=
    exists_riskBellman_solution P hUE hME hf_meas hMc hf_bdd hα u hu
  have hrate_u : riskSensitiveCostRate P c α u hu x = α * lam := by
    rw [riskSensitiveCostRate_def]
    have heq : (fun k : ℕ ↦
        (1 / (k : ℝ)) * Real.log (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, c (ω i) (u (ω i)))
          ∂(controlledChainLaw P u hu x))) =
        fun k : ℕ ↦ α * ((1 / (α * (k : ℝ))) *
          Real.log (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i))
            ∂(controlledChainLaw P u hu x))) := by
      ext k; dsimp [f]; field_simp [hα]
    rw [heq]
    exact ((tendsto_scaled_log_integral_exp P hf_meas hf_bdd hα u hu
      hw_meas hbw hsp hsol x).const_mul α).liminf_eq
  rw [hrate_u, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (4 * |α| * B_sp / ε)
  set k₁ := max k 1
  have hk₁_pos : 1 ≤ k₁ := le_max_right k 1
  have hk₁_real : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁_pos
  have htail : 2 * |α| * B_sp / (k₁ : ℝ) < ε / 2 := by
    rw [div_lt_div_iff₀ hk₁_real two_pos]
    have hk_le : (k : ℝ) ≤ (k₁ : ℝ) := Nat.cast_le.mpr (le_max_left k 1)
    have hmul := mul_lt_mul_of_pos_right hk_gt hε
    rw [div_mul_cancel₀ _ hε.ne'] at hmul
    nlinarith
  have hsum_f_meas : Measurable (fun ω : ℕ → E ↦ ∑ i ∈ Finset.range k₁, f (ω i)) :=
    Finset.measurable_sum (Finset.range k₁) fun _ _ ↦ hf_meas.comp (measurable_pi_apply _)
  have hsum_f_bdd : ∀ ω : ℕ → E, |∑ i ∈ Finset.range k₁, f (ω i)| ≤ (k₁ : ℝ) * M_c :=
    abs_finset_sum_eval_le k₁ fun _ _ ↦ hf_bdd
  set Z_lim := ∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, f (ω i))
    ∂(controlledChainLaw P u hu x)
  have hZ_lim_pos : 0 < Z_lim :=
    integral_exp_pos (integrable_exp_mul (controlledChainLaw P u hu x) α hsum_f_meas hsum_f_bdd)
  have hZ_tendsto : Tendsto
      (fun n ↦ ∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, fn n (ω i))
        ∂(controlledChainLaw P (u_n n) (hu_n n) x)) atTop (𝓝 Z_lim) := by
    have h1 := tendsto_integral_exp_sum P hConv hk₁_pos (mul_nonneg (abs_nonneg α) hMc)
      (f_n := fun _ n y ↦ α * fn n y) (f := fun _ y ↦ α * f y)
      (fun _ n ↦ measurable_const.mul (hfn_meas n))
      (fun _ n y ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hfn_bdd n y) (abs_nonneg α))
      (fun _ y ↦ (hfn_lim y).const_mul α) x
    simpa only [Finset.mul_sum, Z_lim] using h1
  have hlog_tendsto : Tendsto
      (fun n ↦ (1 / (k₁ : ℝ)) *
        |Real.log (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, fn n (ω i))
            ∂(controlledChainLaw P (u_n n) (hu_n n) x)) - Real.log Z_lim|)
      atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun n ↦ Real.log (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, fn n (ω i))
          ∂(controlledChainLaw P (u_n n) (hu_n n) x)) - Real.log Z_lim) atTop (𝓝 0) := by
      have hlog := (Real.continuousAt_log hZ_lim_pos.ne').tendsto.comp hZ_tendsto
      simpa using hlog.sub (tendsto_const_nhds (x := Real.log Z_lim))
    simpa using (h1.norm.const_mul (1 / (k₁ : ℝ)))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlog_tendsto (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨lam_n, w_n, hw_n_meas, ⟨Cw_n, hbw_n⟩, hsp_n, _, hsol_n⟩ :=
    exists_riskBellman_solution P hUE hME (hfn_meas n) hMc (hfn_bdd n) hα (u_n n) (hu_n n)
  have hrate_n : riskSensitiveCostRate P c α (u_n n) (hu_n n) x = α * lam_n := by
    rw [riskSensitiveCostRate_def]
    have heq : (fun k : ℕ ↦
        (1 / (k : ℝ)) * Real.log (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, c (ω i) (u_n n (ω i)))
          ∂(controlledChainLaw P (u_n n) (hu_n n) x))) =
        fun k : ℕ ↦ α * ((1 / (α * (k : ℝ))) *
          Real.log (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, fn n (ω i))
            ∂(controlledChainLaw P (u_n n) (hu_n n) x))) := by
      ext k; dsimp [fn]; field_simp [hα]
    rw [heq]
    exact ((tendsto_scaled_log_integral_exp P (hfn_meas n) (hfn_bdd n) hα (u_n n) (hu_n n)
      hw_n_meas hbw_n hsp_n hsol_n x).const_mul α).liminf_eq
  rw [hrate_n, Real.dist_eq]
  have he_n := abs_eigenvalue_sub_finite_horizon_le P (hfn_meas n) (hfn_bdd n) hα
    (u_n n) (hu_n n) hw_n_meas hbw_n hsp_n hsol_n k₁ x
  have he := abs_eigenvalue_sub_finite_horizon_le P hf_meas hf_bdd hα
    u hu hw_meas hbw hsp hsol k₁ x
  set Ln := (1 / α) * Real.log (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, fn n (ω i))
    ∂(controlledChainLaw P (u_n n) (hu_n n) x))
  set L := (1 / α) * Real.log Z_lim
  have hk_diff : (k₁ : ℝ) * |lam_n - lam| ≤ |Ln - L| + 2 * B_sp := by
    have hmul : (k₁ : ℝ) * |lam_n - lam| = |(k₁ : ℝ) * lam_n - (k₁ : ℝ) * lam| := by
      rw [← mul_sub, abs_mul, Nat.abs_cast]
    rw [hmul]
    have htri : |(k₁ : ℝ) * lam_n - (k₁ : ℝ) * lam| ≤
        |(k₁ : ℝ) * lam_n - Ln| + |Ln - L| + |L - (k₁ : ℝ) * lam| := by
      calc |(k₁ : ℝ) * lam_n - (k₁ : ℝ) * lam|
          = |((k₁ : ℝ) * lam_n - Ln) + (Ln - L) + (L - (k₁ : ℝ) * lam)| := by ring_nf
        _ ≤ |((k₁ : ℝ) * lam_n - Ln) + (Ln - L)| + |L - (k₁ : ℝ) * lam| := abs_add_le _ _
        _ ≤ |(k₁ : ℝ) * lam_n - Ln| + |Ln - L| + |L - (k₁ : ℝ) * lam| :=
            add_le_add (abs_add_le _ _) le_rfl
    rw [abs_sub_comm L] at htri
    linarith
  have hLn_L : |α| * |Ln - L| =
      |Real.log (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, fn n (ω i))
          ∂(controlledChainLaw P (u_n n) (hu_n n) x)) - Real.log Z_lim| := by
    dsimp [Ln, L]
    rw [← mul_sub, abs_mul, one_div, abs_inv, ← mul_assoc,
      mul_inv_cancel₀ (abs_ne_zero.mpr hα), one_mul]
  have hmul_α := mul_le_mul_of_nonneg_left hk_diff (abs_nonneg α)
  have hdiv_k := div_le_div_of_nonneg_right hmul_α hk₁_real.le
  have hN_n := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hk₁_real.le)
    (abs_nonneg _))] at hN_n
  have halg1 : |α| * ((k₁ : ℝ) * |lam_n - lam|) / (k₁ : ℝ) = |α * lam_n - α * lam| := by
    rw [← mul_sub, abs_mul]; field_simp [hk₁_real.ne']
  have halg2 : |α| * (|Ln - L| + 2 * B_sp) / (k₁ : ℝ) =
      (1 / (k₁ : ℝ)) *
        |Real.log (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k₁, fn n (ω i))
            ∂(controlledChainLaw P (u_n n) (hu_n n) x)) - Real.log Z_lim| +
        2 * |α| * B_sp / (k₁ : ℝ) := by
    rw [mul_add, ← hLn_L]; field_simp [hk₁_real.ne']
  linarith

end TheoremThree

/-! ### Joint Non-Vacuity Witness on `Bool × [0, 1]` -/

section NonVacuity

private def binaryRiskWeight (x : Bool) (a : Set.Icc (0 : ℝ) 1) : ℝ :=
  (if x then 1 / 4 else 1 / 2) + a.1 / 4

private lemma binaryRiskWeight_bounds (x : Bool) (a : Set.Icc (0 : ℝ) 1) :
    1 / 4 ≤ binaryRiskWeight x a ∧ binaryRiskWeight x a ≤ 3 / 4 := by
  have ha0 : 0 ≤ a.1 := a.2.1
  have ha1 : a.1 ≤ 1 := a.2.2
  cases x <;> dsimp [binaryRiskWeight] <;> constructor <;> linarith

/-- Two-state controlled Markov kernel on `E = Bool`, `U = [0, 1]` with transition probability
`w(x, a) = (if x then 1/4 else 1/2) + a / 4` to `true` and `1 - w(x, a)` to `false`. -/
def binaryRiskKernel : Kernel (Bool × Set.Icc (0 : ℝ) 1) Bool where
  toFun p :=
    ENNReal.ofReal (1 - binaryRiskWeight p.1 p.2) • Measure.dirac false +
      ENNReal.ofReal (binaryRiskWeight p.1 p.2) • Measure.dirac true
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hw : Measurable (fun p : Bool × Set.Icc (0 : ℝ) 1 ↦ binaryRiskWeight p.1 p.2) := by
      have h1 : Measurable (fun x : Bool ↦ if x then (1 / 4 : ℝ) else 1 / 2) :=
        measurable_of_countable _
      exact (h1.comp measurable_fst).add
        ((continuous_subtype_val.measurable.comp measurable_snd).div_const 4)
    exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub hw)).mul measurable_const).add
      ((ENNReal.measurable_ofReal.comp hw).mul measurable_const)

theorem binaryRiskKernel_apply (x : Bool) (a : Set.Icc (0 : ℝ) 1) :
    binaryRiskKernel (x, a) =
      ENNReal.ofReal (1 - ((if x then 1 / 4 else 1 / 2) + a.1 / 4)) • Measure.dirac false +
        ENNReal.ofReal ((if x then 1 / 4 else 1 / 2) + a.1 / 4) • Measure.dirac true := by
  change ENNReal.ofReal (1 - binaryRiskWeight x a) • Measure.dirac false +
    ENNReal.ofReal (binaryRiskWeight x a) • Measure.dirac true = _
  rfl

private lemma binaryRiskKernel_real_apply (x : Bool) (a : Set.Icc (0 : ℝ) 1) (B : Set Bool) :
    (binaryRiskKernel (x, a)).real B =
      B.indicator (fun _ ↦ 1 - binaryRiskWeight x a) false +
        B.indicator (fun _ ↦ binaryRiskWeight x a) true := by
  obtain ⟨hw0, hw1⟩ := binaryRiskWeight_bounds x a
  have h1 : 0 ≤ 1 - binaryRiskWeight x a := by linarith
  have hw_nn : 0 ≤ binaryRiskWeight x a := by linarith
  change ((ENNReal.ofReal (1 - binaryRiskWeight x a) • Measure.dirac false +
      ENNReal.ofReal (binaryRiskWeight x a) • Measure.dirac true) B).toReal = _
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1,
    ENNReal.toReal_ofReal hw_nn, Measure.dirac_apply' _ (.of_discrete),
    Measure.dirac_apply' _ (.of_discrete)]
  by_cases hF : false ∈ B <;> by_cases hT : true ∈ B <;> simp [hF, hT]

instance instIsMarkovKernelBinaryRiskKernel : IsMarkovKernel binaryRiskKernel where
  isProbabilityMeasure p := ⟨by
    obtain ⟨hw0, hw1⟩ := binaryRiskWeight_bounds p.1 p.2
    have h1 : 0 ≤ 1 - binaryRiskWeight p.1 p.2 := by linarith
    have hw_nn : 0 ≤ binaryRiskWeight p.1 p.2 := by linarith
    change (ENNReal.ofReal (1 - binaryRiskWeight p.1 p.2) • Measure.dirac false +
        ENNReal.ofReal (binaryRiskWeight p.1 p.2) • Measure.dirac true) Set.univ = 1
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add h1 hw_nn]
    norm_num⟩

/-- `binaryRiskKernel` satisfies uniform ergodicity `(UE)` with `Δ = 1 / 2 < 1`. -/
theorem uniformErgodic_binaryRiskKernel :
    UniformErgodicKernel binaryRiskKernel (1 / 2) := by
  refine uniformErgodicKernel_iff.mpr ⟨by norm_num, by norm_num, fun x x' a a' B _ ↦ ?_⟩
  obtain ⟨hw0, hw1⟩ := binaryRiskWeight_bounds x a
  obtain ⟨hw0', hw1'⟩ := binaryRiskWeight_bounds x' a'
  simp only [constControlKernel_apply, binaryRiskKernel_real_apply]
  by_cases hF : false ∈ B <;> by_cases hT : true ∈ B <;> simp [hF, hT] <;> linarith

/-- `binaryRiskKernel` satisfies multiplicative minorization `(ME)` with `m = 1` and `K = 3`. -/
theorem minorizationEquiv_binaryRiskKernel :
    MinorizationEquivKernel binaryRiskKernel 1 3 := by
  refine minorizationEquivKernel_iff.mpr ⟨le_rfl, by norm_num, fun u hu x x' B _ ↦ ?_⟩
  obtain ⟨hw0, hw1⟩ := binaryRiskWeight_bounds x (u x)
  obtain ⟨hw0', hw1'⟩ := binaryRiskWeight_bounds x' (u x')
  rw [pow_one]
  simp only [controlledKernel_apply, binaryRiskKernel_real_apply]
  by_cases hF : false ∈ B <;> by_cases hT : true ∈ B <;> simp [hF, hT] <;> linarith

/-- Approximating controls `u_n(x) = 1 / (n + 2)` on `[0, 1]`. -/
def binaryRiskApproxControl (n : ℕ) (_ : Bool) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / ((n : ℝ) + 2), by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hn.le⟩⟩

theorem measurable_binaryRiskApproxControl (n : ℕ) : Measurable (binaryRiskApproxControl n) := by
  have heq : binaryRiskApproxControl n = fun _ ↦ binaryRiskApproxControl n false := rfl
  rw [heq]
  exact measurable_const

/-- Limit control `u(x) = 0` on `[0, 1]`. -/
def binaryRiskLimitControl (_ : Bool) : Set.Icc (0 : ℝ) 1 :=
  ⟨0, by norm_num⟩

theorem measurable_binaryRiskLimitControl : Measurable binaryRiskLimitControl := by
  have heq : binaryRiskLimitControl = fun _ ↦ binaryRiskLimitControl false := rfl
  rw [heq]
  exact measurable_const

theorem controlKernelConverges_binaryRiskKernel :
    ControlKernelConverges binaryRiskKernel binaryRiskApproxControl
      measurable_binaryRiskApproxControl binaryRiskLimitControl
      measurable_binaryRiskLimitControl := by
  refine controlKernelConverges_iff.mpr fun x ↦ ?_
  refine squeeze_zero (g := fun n : ℕ ↦ 1 / (4 * ((n : ℝ) + 2)))
    (fun _ ↦ div_nonneg tvDist_nonneg zero_le_two) (fun n ↦ ?_) ?_
  · rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
    refine ciSup_le fun B ↦ ?_
    simp only [controlledKernel_apply, binaryRiskKernel_real_apply]
    have hdiff : binaryRiskWeight x (binaryRiskApproxControl n x) -
        binaryRiskWeight x (binaryRiskLimitControl x) = 1 / (4 * ((n : ℝ) + 2)) := by
      dsimp [binaryRiskWeight, binaryRiskApproxControl, binaryRiskLimitControl]
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hn]
      ring
    by_cases hF : false ∈ B.1 <;> by_cases hT : true ∈ B.1
    · rw [Set.indicator_of_mem hF, Set.indicator_of_mem hF,
        Set.indicator_of_mem hT, Set.indicator_of_mem hT]
      ring_nf; norm_num; positivity
    · rw [Set.indicator_of_mem hF, Set.indicator_of_mem hF,
        Set.indicator_of_notMem hT, Set.indicator_of_notMem hT, add_zero, add_zero, abs_le]
      have hpos : (0 : ℝ) ≤ 1 / (4 * ((n : ℝ) + 2)) := by positivity
      constructor <;> linarith
    · rw [Set.indicator_of_notMem hF, Set.indicator_of_notMem hF,
        Set.indicator_of_mem hT, Set.indicator_of_mem hT, zero_add, zero_add, hdiff,
        abs_of_nonneg (by positivity)]
    · rw [Set.indicator_of_notMem hF, Set.indicator_of_notMem hF,
        Set.indicator_of_notMem hT, Set.indicator_of_notMem hT, add_zero, sub_self, abs_zero]
      positivity
  · have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa [one_div, mul_inv, mul_comm] using ht.const_mul (1 / 4 : ℝ)

/-- Joint non-vacuity witness for **Theorem 3** on `E = Bool`, `U = [0, 1]`, verifying `(UE)`
with `Δ = 1 / 2`, `(ME)` with `m = 1` and `K = 3`, nontrivial control convergence `(m1)` with
`u_n ≠ u`, and both conclusions of Theorem 3. -/
theorem riskSensitiveControl_nonvacuous_bool :
    Nontrivial Bool ∧
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧
    (∀ n x, binaryRiskApproxControl n x ≠ binaryRiskLimitControl x) ∧
    (∀ x, Tendsto (fun n ↦ binaryRiskApproxControl n x) atTop (𝓝 (binaryRiskLimitControl x))) ∧
    UniformErgodicKernel binaryRiskKernel (1 / 2) ∧
    MinorizationEquivKernel binaryRiskKernel 1 3 ∧
    ControlKernelConverges binaryRiskKernel binaryRiskApproxControl
      measurable_binaryRiskApproxControl binaryRiskLimitControl
      measurable_binaryRiskLimitControl ∧
    Tendsto
      (fun n ↦ ⨆ (B : Set Bool) (_ : MeasurableSet B),
        |riskSensitiveEventRate binaryRiskKernel B 1 (binaryRiskApproxControl n)
            (measurable_binaryRiskApproxControl n) false -
          riskSensitiveEventRate binaryRiskKernel B 1 binaryRiskLimitControl
            measurable_binaryRiskLimitControl false|)
      atTop (𝓝 0) ∧
    Tendsto
      (fun n ↦ riskSensitiveCostRate binaryRiskKernel
        (fun y a ↦ (if y then (1 : ℝ) else 0) + a.1) 1
        (binaryRiskApproxControl n) (measurable_binaryRiskApproxControl n) false)
      atTop
      (𝓝 (riskSensitiveCostRate binaryRiskKernel
        (fun y a ↦ (if y then (1 : ℝ) else 0) + a.1) 1
        binaryRiskLimitControl measurable_binaryRiskLimitControl false)) := by
  have hu_lim : ∀ x, Tendsto (fun n ↦ binaryRiskApproxControl n x) atTop
      (𝓝 (binaryRiskLimitControl x)) := by
    intro x
    rw [tendsto_subtype_rng]
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  let c : Bool → Set.Icc (0 : ℝ) 1 → ℝ := fun y a ↦ (if y then (1 : ℝ) else 0) + a.1
  have hc_meas : Measurable (Function.uncurry c) := by
    have h1 : Measurable (fun y : Bool ↦ if y then (1 : ℝ) else 0) := measurable_of_countable _
    exact (h1.comp measurable_fst).add (continuous_subtype_val.measurable.comp measurable_snd)
  have hc_bdd : ∀ y a, |c y a| ≤ 2 := fun y a ↦ by
    dsimp [c]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [a.2.1, a.2.2]
  have hc_cont : ∀ y : Bool, Continuous (fun a : Set.Icc (0 : ℝ) 1 ↦ c y a) := fun y ↦ by
    dsimp [c]; fun_prop
  refine ⟨⟨⟨false, true, by decide⟩⟩,
    ⟨⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, fun h ↦ by
      have := congrArg Subtype.val h; norm_num at this⟩⟩,
    fun n x h ↦ ?_, hu_lim, uniformErgodic_binaryRiskKernel, minorizationEquiv_binaryRiskKernel,
    controlKernelConverges_binaryRiskKernel,
    tendsto_iSup_riskSensitiveEventRate binaryRiskKernel uniformErgodic_binaryRiskKernel
      minorizationEquiv_binaryRiskKernel controlKernelConverges_binaryRiskKernel one_ne_zero false,
    tendsto_riskSensitiveCostRate binaryRiskKernel uniformErgodic_binaryRiskKernel
      minorizationEquiv_binaryRiskKernel controlKernelConverges_binaryRiskKernel hu_lim
      hc_meas hc_bdd hc_cont one_ne_zero false⟩
  have hval := congrArg Subtype.val h
  dsimp [binaryRiskApproxControl, binaryRiskLimitControl] at hval
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

end NonVacuity

end Papers.arxiv_2412_00587
