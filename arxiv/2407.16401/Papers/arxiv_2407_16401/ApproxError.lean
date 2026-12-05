module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "Some remarks on regularized Shannon sampling formulas", arXiv:2407.16401,
   https://arxiv.org/abs/2407.16401, DOI: https://doi.org/10.1007/s10543-025-01081-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16401.BandLimitedSinc
public import Papers.arxiv_2407_16401.TruncError

import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# Repaired Regularization Error Bounds via Poisson Summation (`Theorem:approxerror`)

Formalizes the Poisson-summation regularization identity and repaired uniform approximation
error bounds for Section 2 of Kircheis, Potts, and Tasche (*Some remarks on regularized Shannon
sampling formulas*, `arXiv:2407.16401`), both for admissible windows `IsWindowFunction φ` and for
window-dominated functions `|φ t| ≤ ψ t` (supporting sign-changing windows such as
`modGaussWindow`):

* `summable_norm_aliasingCoeff`, `tsum_norm_aliasingCoeff_le`.
* `poisson_sincPi_mul_of_dom`, `poisson_sincPi_mul_window`, `tsum_aliasingCoeff_eq_one_of_dom`,
  `tsum_aliasingCoeff_eq_one`.
* `regError_eq_fourier_sum_of_dom`, `regError_eq_fourier_sum`.
* `approxerror_repaired_of_bound_of_dom`, `approxerror_repaired_of_bound`,
  `approxerror_repaired_of_bound_le`, `approxerror_repaired`, `approxerror_repaired_le`,
  `approxerror_repaired_nonneg_fourier_of_dom`, `approxerror_repaired_nonneg_fourier`.
* `nonvacuity_standing_hypotheses`.

## Source correspondence

* `arxiv.tex`: Section 2 (`Theorem:approxerror`, steps (i)–(ii),
  `eq:E1`, `eq:e1`) and Section 3 (`Remark` `eq:modGaussfunction`).

## Formalization Notes

See `Counterexample.lean` and `README.md#formalization-notes` for the Case-1 disproof of the literal
`E_1 + E_2`
bound without `errorConstE1Alias`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_16401

open Filter MeasureTheory Set
open scoped Topology FourierTransform InnerProductSpace

/-! ### Aliasing coefficients and Poisson summation -/

private lemma norm_exp_I_mul_real (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_I_mul_real_int (a : ℝ) (k : ℤ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (k : ℂ))‖ = 1 := by
  simpa using norm_exp_I_mul_real a (k : ℝ)

private lemma lp_norm_sq_eq_integral_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

private lemma hasSum_interval_norm_bochnerFourier {φ : ℝ → ℝ}
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume) (ω : ℝ) :
    HasSum
      (fun n : ℤ ↦ ∫ τ in Set.Ioc (ω + 2 * Real.pi * (n : ℝ) - Real.pi)
        (ω + 2 * Real.pi * (n : ℝ) + Real.pi), ‖bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ‖)
      (∫ τ in ⋃ n : ℤ, Set.Ioc (ω + 2 * Real.pi * (n : ℝ) - Real.pi)
        (ω + 2 * Real.pi * (n : ℝ) + Real.pi),
        ‖bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ‖) := by
  refine MeasureTheory.hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) ?_
    hφ_hat_int.norm.integrableOn
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    exact Set.Ioc_disjoint_Ioc_of_le (by nlinarith [Real.pi_pos])
  · have hle : (n : ℝ) + 1 ≤ m := by exact_mod_cast hgt
    exact (Set.Ioc_disjoint_Ioc_of_le (by nlinarith [Real.pi_pos])).symm

/-- Disjoint interval integrability of `aliasingCoeff φ ω`. -/
theorem summable_norm_aliasingCoeff {φ : ℝ → ℝ}
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume) (ω : ℝ) :
    Summable fun n : ℤ ↦ ‖aliasingCoeff φ ω n‖ := by
  have hhas := hasSum_interval_norm_bochnerFourier hφ_hat_int ω
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (hhas.summable.mul_left ((2 * Real.pi) ^ (-(1 : ℝ) / 2)))
  rw [aliasingCoeff_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  exact norm_integral_le_integral_norm _

/-- Uniform bound on `∑' n : ℤ, ‖aliasingCoeff φ ω n‖` in terms of `‖φ̂‖_{L¹}`. -/
theorem tsum_norm_aliasingCoeff_le {φ : ℝ → ℝ}
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume) (ω : ℝ) :
    ∑' n : ℤ, ‖aliasingCoeff φ ω n‖ ≤
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
        ∫ τ : ℝ, ‖bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ‖ := by
  have hhas := hasSum_interval_norm_bochnerFourier hφ_hat_int ω
  have hle_sum :
      ∑' n : ℤ, ‖aliasingCoeff φ ω n‖ ≤
        ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
          ∑' n : ℤ, ∫ τ in Set.Ioc (ω + 2 * Real.pi * (n : ℝ) - Real.pi)
            (ω + 2 * Real.pi * (n : ℝ) + Real.pi),
            ‖bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ‖ := by
    rw [← tsum_mul_left]
    refine (summable_norm_aliasingCoeff hφ_hat_int ω).tsum_le_tsum (fun n ↦ ?_)
      (hhas.summable.mul_left _)
    rw [aliasingCoeff_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact norm_integral_le_integral_norm _
  refine hle_sum.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _))
  rw [hhas.tsum_eq]
  exact setIntegral_le_integral hφ_hat_int.norm (.of_forall fun _ ↦ norm_nonneg _)

private lemma tsum_int_eq_zero_add_ne_zero {α : Type*} [AddCommGroup α] [TopologicalSpace α]
    [IsTopologicalAddGroup α] [T2Space α] {f : ℤ → α} (hf : Summable f) :
    ∑' n : ℤ, f n = f 0 + ∑' n : {n : ℤ // n ≠ 0}, f n.1 := by
  have hs := hf.sum_add_tsum_compl (s := ({0} : Finset ℤ))
  rw [Finset.sum_singleton] at hs
  let e : ↑(({0} : Finset ℤ) : Set ℤ)ᶜ ≃ {n : ℤ // n ≠ 0} :=
    { toFun := fun n ↦ ⟨n.1, by simpa using n.2⟩
      invFun := fun n ↦ ⟨n.1, by simpa using n.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc ∑' n : ℤ, f n
      = f 0 + ∑' n : ↑(({0} : Finset ℤ) : Set ℤ)ᶜ, f n.1 := hs.symm
    _ = f 0 + ∑' n : {n : ℤ // n ≠ 0}, f n.1 := by
        congr 1; exact e.tsum_eq (fun n : {n : ℤ // n ≠ 0} ↦ f n.1)

private lemma summable_abs_sincPi_mul_shift_of_dom {φ ψ : ℝ → ℝ} (hψ : IsWindowFunction ψ)
    (hψ_int : Integrable (fun t : ℝ ↦ (ψ t : ℂ)) volume) (hle : ∀ t : ℝ, |φ t| ≤ ψ t)
    (t : ℝ) :
    Summable fun k : ℤ ↦ |Real.sincPi (t - k) * φ (t - k)| := by
  have hwind : Summable fun k : ℤ ↦ ψ (t - k) :=
    summable_antitone_even_shift hψ.nonneg hψ.even hψ.antitoneOn_nonneg
      (by simpa [RCLike.re] using hψ_int.re) t
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hwind
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sincPi_le_one _)).trans (hle _)

private lemma conj_bochnerFourier_even_real {φ : ℝ → ℝ} (hφ_even : Function.Even φ) (τ : ℝ) :
    (starRingEnd ℂ) (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ) =
      bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ := by
  rw [bochnerFourier_def, Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  have h1 : (fun t : ℝ ↦ (starRingEnd ℂ)
      (Complex.exp (-(⟪t, τ⟫_ℝ : ℂ) * Complex.I) • (φ t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (-(⟪-t, τ⟫_ℝ : ℂ) * Complex.I) • (φ (-t) : ℂ) := by
    ext t
    rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, hφ_even t, ← Complex.exp_conj]
    simp [RCLike.inner_apply]
  rw [h1]
  simpa using (Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Complex.exp (-(⟪t, τ⟫_ℝ : ℂ) * Complex.I) • (φ t : ℂ)) (-1))

private lemma bochnerFourierInv_indicator_Icc_shift {δ : ℝ} (hδ : 0 ≤ δ) (μ u : ℝ) :
    bochnerFourierInv (Set.indicator (Set.Icc (μ - δ) (μ + δ)) (fun _ ↦ (1 : ℂ))) u =
      Complex.exp (Complex.I * (μ : ℂ) * (u : ℂ)) *
        bochnerFourierInv (Set.indicator (Set.Icc (-δ) δ) (fun _ ↦ (1 : ℂ))) u := by
  have hint_eq : ∀ a b : ℝ, a ≤ b →
      bochnerFourierInv (Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℂ))) u =
        (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          ∫ τ in a..b, Complex.exp (((τ * u : ℝ) : ℂ) * Complex.I) := fun a b hab ↦ by
    rw [bochnerFourierInv_def, Module.finrank_self ℝ, Nat.cast_one, Complex.real_smul]
    have hfun : (fun τ : ℝ ↦ Complex.exp (((⟪τ, u⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℂ)) τ) =
        Set.indicator (Set.Icc a b) (fun τ ↦ Complex.exp (((τ * u : ℝ) : ℂ) * Complex.I)) := by
      ext τ; by_cases hτ : τ ∈ Set.Icc a b <;> simp [hτ, RCLike.inner_apply, mul_comm]
    rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
  rw [hint_eq (μ - δ) (μ + δ) (by linarith), hint_eq (-δ) δ (by linarith),
    show μ - δ = μ + (-δ) by ring,
    ← intervalIntegral.integral_comp_add_left
      (fun τ : ℝ ↦ Complex.exp (((τ * u : ℝ) : ℂ) * Complex.I)) μ]
  have hpull : (∫ σ in (-δ)..δ, Complex.exp ((((μ + σ) * u : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (Complex.I * (μ : ℂ) * (u : ℂ)) *
        ∫ σ in (-δ)..δ, Complex.exp (((σ * u : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hpull]; ring

private lemma integral_cexp_mul_sincPi_mul_of_dom {φ : ℝ → ℝ} (hφ_even : Function.Even φ)
    (hφ_mem : MemLp (fun t : ℝ ↦ (φ t : ℂ)) 2 volume)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume) (μ : ℝ) :
    (∫ u : ℝ, Complex.exp (Complex.I * (μ : ℂ) * (u : ℂ)) *
        (((Real.sincPi u * φ u : ℝ) : ℂ))) =
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ∫ τ in (μ - Real.pi)..(μ + Real.pi),
          bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ := by
  let c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  let G : ℝ → ℂ := Set.indicator (Set.Icc (μ - Real.pi) (μ + Real.pi)) (fun _ ↦ (c : ℂ))
  have hfin : volume (Set.Icc (μ - Real.pi) (μ + Real.pi)) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hG_int : Integrable G volume :=
    (integrableOn_const (hs := hfin) (C := (c : ℂ))).integrable_indicator measurableSet_Icc
  have hG_mem : MemLp G 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hG_int.aestronglyMeasurable).mpr ?_
    refine ((integrableOn_const (hs := hfin) (C := ‖(c : ℂ)‖ ^ 2)).integrable_indicator
      measurableSet_Icc).congr (.of_forall fun τ ↦ ?_)
    by_cases hτ : τ ∈ Set.Icc (μ - Real.pi) (μ + Real.pi) <;> simp [G, hτ]
  have hG_inv : ∀ u : ℝ, bochnerFourierInv G u =
      Complex.exp (Complex.I * (μ : ℂ) * (u : ℂ)) * (Real.sincPi u : ℂ) := fun u ↦ by
    have hsm : G = fun τ ↦ (c : ℂ) *
        Set.indicator (Set.Icc (μ - Real.pi) (μ + Real.pi)) (fun _ ↦ (1 : ℂ)) τ := by
      ext τ; by_cases hτ : τ ∈ Set.Icc (μ - Real.pi) (μ + Real.pi) <;> simp [G, hτ]
    have hpul : bochnerFourierInv G u = (c : ℂ) * bochnerFourierInv
        (Set.indicator (Set.Icc (μ - Real.pi) (μ + Real.pi)) (fun _ ↦ (1 : ℂ))) u := by
      rw [bochnerFourierInv_def, bochnerFourierInv_def, Module.finrank_self ℝ, Nat.cast_one,
        Complex.real_smul, Complex.real_smul, hsm]
      have hint_mul :
          (∫ τ : ℝ, Complex.exp (((⟪τ, u⟫_ℝ : ℝ) : ℂ) * Complex.I) •
            ((c : ℂ) *
              Set.indicator (Set.Icc (μ - Real.pi) (μ + Real.pi)) (fun _ ↦ (1 : ℂ)) τ)) =
          (c : ℂ) * ∫ τ : ℝ, Complex.exp (((⟪τ, u⟫_ℝ : ℝ) : ℂ) * Complex.I) •
            Set.indicator (Set.Icc (μ - Real.pi) (μ + Real.pi)) (fun _ ↦ (1 : ℂ)) τ := by
        rw [← integral_const_mul]
        congr 1; ext τ; simp [smul_eq_mul]; ring
      rw [hint_mul]
    rw [hpul, bochnerFourierInv_indicator_Icc_shift Real.pi_pos.le μ u,
      bochnerFourierInv_indicator_Icc Real.pi_pos.le u]
    have hcoeff : c * (Real.sqrt (2 / Real.pi) * Real.pi) = 1 := by
      rw [show c = (Real.sqrt (2 * Real.pi))⁻¹ from two_pi_rpow_neg_half_eq_inv_sqrt,
        Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
      have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; nlinarith
    rw [mul_left_comm, ← Complex.ofReal_mul, ← Real.sincPi_def u,
      show c * (Real.sqrt (2 / Real.pi) * Real.pi * Real.sincPi u) =
        (c * (Real.sqrt (2 / Real.pi) * Real.pi)) * Real.sincPi u by ring, hcoeff, one_mul]
  let φLp := hφ_mem.toLp (fun t : ℝ ↦ (φ t : ℂ))
  let GLp := hG_mem.toLp G
  let ψLp := (Lp.bochnerPlancherelEquiv ℝ ℂ).symm GLp
  have hparseval : ⟪Lp.bochnerPlancherelEquiv ℝ ℂ φLp, Lp.bochnerPlancherelEquiv ℝ ℂ ψLp⟫_ℂ =
      ⟪φLp, ψLp⟫_ℂ := Lp.inner_bochnerPlancherelEquiv φLp ψLp
  rw [(Lp.bochnerPlancherelEquiv ℝ ℂ).apply_symm_apply GLp, L2.inner_def, L2.inner_def] at hparseval
  have hLHS : (∫ τ : ℝ, ⟪(Lp.bochnerPlancherelEquiv ℝ ℂ φLp) τ, GLp τ⟫_ℂ) =
      ((c : ℝ) : ℂ) * ∫ τ in (μ - Real.pi)..(μ + Real.pi),
        bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ := by
    have hae : (fun τ : ℝ ↦ ⟪(Lp.bochnerPlancherelEquiv ℝ ℂ φLp) τ, GLp τ⟫_ℂ) =ᵐ[volume]
        Set.indicator (Set.Icc (μ - Real.pi) (μ + Real.pi))
          (fun τ ↦ (c : ℂ) * bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ) := by
      filter_upwards [hφ_int.coeFn_bochnerPlancherelEquiv_toLp hφ_mem,
        hG_mem.coeFn_toLp] with τ hτ1 hτ2
      rw [hτ1, hτ2, RCLike.inner_apply, conj_bochnerFourier_even_real hφ_even τ]
      by_cases hτ : τ ∈ Set.Icc (μ - Real.pi) (μ + Real.pi)
      · simp [G, Set.indicator_of_mem hτ, mul_comm]
      · simp [G, Set.indicator_of_notMem hτ]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_const_mul]
  have hRHS : (∫ u : ℝ, ⟪φLp u, ψLp u⟫_ℂ) =
      ∫ u : ℝ, Complex.exp (Complex.I * (μ : ℂ) * (u : ℂ)) *
        (((Real.sincPi u * φ u : ℝ) : ℂ)) := by
    refine integral_congr_ae ?_
    filter_upwards [hφ_mem.coeFn_toLp,
      hG_int.coeFn_bochnerPlancherelEquiv_symm_toLp hG_mem] with u hu1 hu2
    rw [hu1, hu2, hG_inv u, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast; ring
  rw [← hRHS, ← hparseval, hLHS]

/-- Poisson summation identity for `k ↦ exp (i ω k) * sincPi (t - k) * φ (t - k)` when `φ` is
even, continuous, `L¹ ∩ L²`, has `L¹` Fourier transform, and is dominated by an admissible
window `ψ`. -/
theorem poisson_sincPi_mul_of_dom {φ ψ : ℝ → ℝ} (hφ_even : Function.Even φ)
    (hφ_cont : Continuous φ) (hφ_mem : MemLp (fun t : ℝ ↦ (φ t : ℂ)) 2 volume)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume)
    (hψ : IsWindowFunction ψ) (hψ_int : Integrable (fun t : ℝ ↦ (ψ t : ℂ)) volume)
    (hle : ∀ t : ℝ, |φ t| ≤ ψ t) (ω t : ℝ) :
    ∑' k : ℤ, Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ)) *
        (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ)) =
      ∑' n : ℤ, aliasingCoeff φ ω n *
        Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
  let h : ℝ → ℂ := fun u ↦
    Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) * (((Real.sincPi u * φ u : ℝ) : ℂ))
  let hC : C(ℝ, ℂ) := ⟨h, (Complex.continuous_exp.comp (by fun_prop)).mul
    (Complex.continuous_ofReal.comp (Real.continuous_sincPi.mul hφ_cont))⟩
  have hnat := summable_antitone_even_nat hψ.nonneg hψ.antitoneOn_nonneg
    (by simpa [RCLike.re] using hψ_int.re)
  have h_norm : ∀ K : TopologicalSpace.Compacts ℝ,
      Summable fun n : ℤ ↦ ‖(hC.comp (ContinuousMap.addRight n)).restrict K‖ := fun K ↦ by
    obtain ⟨r, hr⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let N : ℕ := ⌈max r 0⌉₊
    have hNr : r ≤ (N : ℝ) := (le_max_left r 0).trans (Nat.le_ceil _)
    let g : ℕ → ℝ := fun k ↦ if k ≤ N then 1 else ψ ((k - N : ℕ) : ℝ)
    have hg_sum : Summable g := by
      refine (summable_nat_add_iff (N + 1)).mp
        (((summable_nat_add_iff 1).mpr hnat).congr fun j ↦ ?_)
      dsimp [g]
      have hnot : ¬ j + (N + 1) ≤ N := by omega
      rw [ite_eq_right_iff.mpr fun hle_n ↦ False.elim (hnot hle_n)]; congr 2; omega
    have hbound_sum : Summable fun n : ℤ ↦ g n.natAbs :=
      summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hg_sum, by simpa using hg_sum⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbound_sum
    rw [ContinuousMap.norm_le _ (by dsimp [g]; split_ifs <;> simp [hψ.nonneg])]
    rintro ⟨x, hx⟩
    have hxr : |x| ≤ (N : ℝ) := by
      have hb := hr hx; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb; exact hb.trans hNr
    change ‖h (x + (n : ℝ))‖ ≤ g n.natAbs
    have hle1 : ‖h (x + (n : ℝ))‖ ≤ ψ (x + n) := by
      dsimp only [h]
      rw [norm_mul, norm_exp_I_mul_real, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sincPi_le_one _)).trans (hle _)
    dsimp [g]
    split_ifs with hn
    · exact hle1.trans (hψ.le_one _)
    · refine hle1.trans (hψ.le_of_abs_le ?_)
      have hnat_abs : (n.natAbs : ℝ) = |(n : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have hcast : ((n.natAbs - N : ℕ) : ℝ) = |(n : ℝ)| - (N : ℝ) := by
        rw [Nat.cast_sub (lt_of_not_ge hn).le, hnat_abs]
      have htri : |(n : ℝ)| - |x| ≤ |x + (n : ℝ)| := by
        simpa [abs_neg, show (n : ℝ) - -x = x + n by ring] using
          abs_sub_abs_le_abs_sub (n : ℝ) (-x)
      rw [abs_of_nonneg (Nat.cast_nonneg _), hcast]
      linarith [htri, hxr]
  have h_four : ∀ m : ℤ, 𝓕 (hC : ℝ → ℂ) (m : ℝ) = aliasingCoeff φ ω (-m) := fun m ↦ by
    rw [Real.fourier_eq']
    have heq : (fun v : ℝ ↦ Complex.exp (((-2 * Real.pi * ⟪v, (m : ℝ)⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        h v) = fun u : ℝ ↦ Complex.exp (Complex.I * ((ω - 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) *
          (u : ℂ)) * (((Real.sincPi u * φ u : ℝ) : ℂ)) := by
      ext u; simp only [h, smul_eq_mul, RCLike.inner_apply, conj_trivial, ← mul_assoc,
        ← Complex.exp_add]; congr 2; push_cast; ring
    rw [show (hC : ℝ → ℂ) = h from rfl, heq,
      integral_cexp_mul_sincPi_mul_of_dom hφ_even hφ_mem hφ_int (ω - 2 * Real.pi * (m : ℝ)),
      aliasingCoeff_def]
    congr 2 <;> [push_cast; push_cast] <;> ring
  have h_sum : Summable fun m : ℤ ↦ 𝓕 (hC : ℝ → ℂ) (m : ℝ) :=
    ((Equiv.neg ℤ).summable_iff.mpr
      ((summable_norm_aliasingCoeff hφ_hat_int ω).of_norm)).congr fun m ↦ (h_four m).symm
  have hps := congrArg (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ·)
    (Real.tsum_eq_tsum_fourier h_norm h_sum (-t))
  have hL : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ∑' k : ℤ, hC (-t + k) =
      ∑' k : ℤ, Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ)) *
        (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [hC, ContinuousMap.coe_mk, h, ← mul_assoc, ← Complex.exp_add]
    have hsp : Real.sincPi (-t + k) * φ (-t + k) = Real.sincPi (t - k) * φ (t - k) := by
      rw [show (-t + (k : ℝ)) = -(t - k) by ring, Real.sincPi_neg, hφ_even]
    rw [hsp]; congr 2; push_cast; ring
  have hR : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
      ∑' m : ℤ, 𝓕 (hC : ℝ → ℂ) (m : ℝ) * fourier m ((-t : ℝ) : UnitAddCircle) =
      ∑' n : ℤ, aliasingCoeff φ ω n *
        Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
    rw [← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    change Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (𝓕 (hC : ℝ → ℂ) (-n : ℤ) * fourier (-n) ((-t : ℝ) : UnitAddCircle)) = _
    rw [h_four (-n), neg_neg, fourier_coe_apply]
    simp only [Int.cast_neg, Complex.ofReal_neg, Complex.ofReal_one, div_one]
    calc Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          (aliasingCoeff φ ω n * Complex.exp (2 * Real.pi * Complex.I * (-n : ℂ) * (-t : ℂ)))
        = aliasingCoeff φ ω n * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (-n : ℂ) * (-t : ℂ))) := by ring
      _ = aliasingCoeff φ ω n *
            Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  rw [← hL, ← hR, hps]

/-- Poisson summation identity for `IsWindowFunction φ`. -/
theorem poisson_sincPi_mul_window {φ : ℝ → ℝ} (hφ : IsWindowFunction φ)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume) (ω t : ℝ) :
    ∑' k : ℤ, Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ)) *
        (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ)) =
      ∑' n : ℤ, aliasingCoeff φ ω n *
        Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) :=
  poisson_sincPi_mul_of_dom hφ.even hφ.continuous hφ.memLp_two_ofReal hφ_int hφ_hat_int hφ hφ_int
    (fun t ↦ by rw [abs_of_nonneg (hφ.nonneg t)]) ω t

/-- Partition-of-unity sum for aliasing coefficients under window domination. -/
theorem tsum_aliasingCoeff_eq_one_of_dom {φ ψ : ℝ → ℝ} (hφ_even : Function.Even φ)
    (hφ_cont : Continuous φ) (hφ0 : φ 0 = 1) (hφ_mem : MemLp (fun t : ℝ ↦ (φ t : ℂ)) 2 volume)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume)
    (hψ : IsWindowFunction ψ) (hψ_int : Integrable (fun t : ℝ ↦ (ψ t : ℂ)) volume)
    (hle : ∀ t : ℝ, |φ t| ≤ ψ t) (ω : ℝ) :
    ∑' n : ℤ, aliasingCoeff φ ω n = 1 := by
  have h := poisson_sincPi_mul_of_dom hφ_even hφ_cont hφ_mem hφ_int hφ_hat_int hψ hψ_int hle ω 0
  have hL : (∑' k : ℤ, Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ)) *
      (((Real.sincPi ((0 : ℝ) - k) * φ ((0 : ℝ) - k) : ℝ) : ℂ))) = 1 := by
    rw [tsum_eq_single 0]
    · simp [Real.sincPi_zero, hφ0]
    · intro k hk
      have hs : Real.sincPi ((0 : ℝ) - k) = 0 := by
        rw [show (0 : ℝ) - k = (((-k : ℤ) : ℝ)) by push_cast; ring]
        exact Real.sincPi_intCast_of_ne_zero (neg_ne_zero.mpr hk)
      rw [hs, zero_mul, Complex.ofReal_zero, mul_zero]
  have hR : (∑' n : ℤ, aliasingCoeff φ ω n *
      Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ))) =
      ∑' n : ℤ, aliasingCoeff φ ω n := tsum_congr fun n ↦ by simp
  rw [hL, hR] at h; exact h.symm

/-- Partition-of-unity sum for aliasing coefficients: `∑_{n ∈ ℤ} c_n(ω) = 1`. -/
theorem tsum_aliasingCoeff_eq_one {φ : ℝ → ℝ} (hφ : IsWindowFunction φ)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume) (ω : ℝ) :
    ∑' n : ℤ, aliasingCoeff φ ω n = 1 :=
  tsum_aliasingCoeff_eq_one_of_dom hφ.even hφ.continuous hφ.map_zero hφ.memLp_two_ofReal hφ_int
    hφ_hat_int hφ hφ_int (fun t ↦ by rw [abs_of_nonneg (hφ.nonneg t)]) ω

/-! ### Repaired uniform error bounds (`Theorem:approxerror` repaired) -/

private lemma setIntegral_norm_bochnerPlancherel_le {δ : ℝ} (hδ : 0 ≤ δ)
    (fLp : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ ω in Set.Icc (-δ) δ, ‖(Lp.bochnerPlancherelEquiv ℝ ℂ fLp : ℝ → ℂ) ω‖ ≤
      Real.sqrt (2 * δ) * ‖fLp‖ := by
  let fHat := Lp.bochnerPlancherelEquiv ℝ ℂ fLp
  have hnorm_eq : ‖fHat‖ = ‖fLp‖ := Lp.norm_bochnerPlancherelEquiv fLp
  by_cases hzero : ‖fLp‖ = 0 ∨ δ = 0
  · rcases hzero with h0 | rfl
    · have hf0 : fHat = 0 := norm_eq_zero.mp (hnorm_eq.trans h0)
      have hae : (fun ω : ℝ ↦ ‖fHat ω‖) =ᵐ[volume.restrict (Set.Icc (-δ) δ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))] with ω hω
        rw [hf0, hω, Pi.zero_apply, norm_zero]
      rw [integral_congr_ae hae, integral_zero, h0, mul_zero]
    · simp
  · push Not at hzero
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ hzero.2.symm
    have hf_pos : 0 < ‖fLp‖ := lt_of_le_of_ne (norm_nonneg _) hzero.1.symm
    let t : ℝ := Real.sqrt (‖fLp‖ / Real.sqrt (2 * δ))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have hpt : ∀ ω : ℝ, 2 * ‖fHat ω‖ ≤ t ^ 2 + (t ^ 2)⁻¹ * ‖fHat ω‖ ^ 2 := fun ω ↦ by
      have hsq : 0 ≤ (t - t⁻¹ * ‖fHat ω‖) ^ 2 := sq_nonneg _
      have hprod : 2 * t * (t⁻¹ * ‖fHat ω‖) = 2 * ‖fHat ω‖ := by
        rw [mul_assoc, ← mul_assoc t, mul_inv_cancel₀ ht_pos.ne', one_mul]
      have hpow : (t⁻¹ * ‖fHat ω‖) ^ 2 = (t ^ 2)⁻¹ * ‖fHat ω‖ ^ 2 := by rw [mul_pow, inv_pow]
      have hsub_eq : (t - t⁻¹ * ‖fHat ω‖) ^ 2 =
          t ^ 2 - 2 * ‖fHat ω‖ + (t ^ 2)⁻¹ * ‖fHat ω‖ ^ 2 := by
        rw [sub_sq, hpow]; linear_combination -hprod
      linarith
    have hfin : Fact (volume (Set.Icc (-δ) δ) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    have hint1 : IntegrableOn (fun ω : ℝ ↦ ‖fHat ω‖) (Set.Icc (-δ) δ) volume :=
      ((Lp.memLp fHat).norm.restrict (Set.Icc (-δ) δ)).integrable one_le_two
    have hint_sq : IntegrableOn (fun ω : ℝ ↦ ‖fHat ω‖ ^ 2) (Set.Icc (-δ) δ) volume :=
      (Lp.memLp fHat).norm.integrable_sq.integrableOn
    have hmono := setIntegral_mono_on (hint1.const_mul 2)
      ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).add (hint_sq.const_mul _))
      measurableSet_Icc (fun ω _ ↦ hpt ω)
    simp only [Pi.add_apply] at hmono
    rw [integral_const_mul,
      integral_add (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        (hint_sq.const_mul _),
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
      show δ - -δ = 2 * δ by ring, integral_const_mul] at hmono
    have hsq_le : ∫ ω in Set.Icc (-δ) δ, ‖fHat ω‖ ^ 2 ≤ ‖fLp‖ ^ 2 := by
      rw [← hnorm_eq, lp_norm_sq_eq_integral_norm_sq fHat]
      exact setIntegral_le_integral (Lp.memLp fHat).norm.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)
    have hcalc : (2 * δ) * t ^ 2 + (t ^ 2)⁻¹ * ‖fLp‖ ^ 2 = 2 * (Real.sqrt (2 * δ) * ‖fLp‖) := by
      rw [show t ^ 2 = ‖fLp‖ / Real.sqrt (2 * δ) from Real.sq_sqrt (by positivity)]
      field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * δ)).ne', hf_pos.ne']
      rw [Real.sq_sqrt (by positivity)]; ring
    have hbound : 2 * ∫ ω in Set.Icc (-δ) δ, ‖fHat ω‖ ≤ 2 * (Real.sqrt (2 * δ) * ‖fLp‖) :=
      hmono.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq_le
        (inv_nonneg.mpr (sq_nonneg t)))).trans_eq hcalc)
    linarith

private lemma regErrorKernel_eq_and_continuous_of_dom {φ ψ : ℝ → ℝ} (hφ_even : Function.Even φ)
    (hφ_cont : Continuous φ) (hφ_mem : MemLp (fun t : ℝ ↦ (φ t : ℂ)) 2 volume)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume)
    (hψ : IsWindowFunction ψ) (hψ_int : Integrable (fun t : ℝ ↦ (ψ t : ℂ)) volume)
    (hle : ∀ t : ℝ, |φ t| ≤ ψ t) (t : ℝ) :
    (∀ ω : ℝ,
      (1 - aliasingCoeff φ ω 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
        ∑' n : {n : ℤ // n ≠ 0}, aliasingCoeff φ ω n.1 *
          Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n.1 : ℝ) : ℝ) : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
        ∑' k : ℤ, Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ)) *
          (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ))) ∧
    Continuous (fun ω : ℝ ↦
      (1 - aliasingCoeff φ ω 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
        ∑' n : {n : ℤ // n ≠ 0}, aliasingCoeff φ ω n.1 *
          Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n.1 : ℝ) : ℝ) : ℂ) * (t : ℂ))) := by
  have heq : ∀ ω : ℝ,
      (1 - aliasingCoeff φ ω 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
        ∑' n : {n : ℤ // n ≠ 0}, aliasingCoeff φ ω n.1 *
          Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n.1 : ℝ) : ℝ) : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
        ∑' k : ℤ, Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ)) *
          (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ)) := fun ω ↦ by
    have hsum_ali : Summable fun n : ℤ ↦ aliasingCoeff φ ω n *
        Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) :=
      Summable.of_norm ((summable_norm_aliasingCoeff hφ_hat_int ω).congr fun n ↦ by
        rw [norm_mul, norm_exp_I_mul_real, mul_one])
    rw [poisson_sincPi_mul_of_dom hφ_even hφ_cont hφ_mem hφ_int hφ_hat_int hψ hψ_int hle ω t,
      tsum_int_eq_zero_add_ne_zero hsum_ali]
    simp only [Int.cast_zero, mul_zero, add_zero]; ring
  refine ⟨heq, ?_⟩
  rw [funext heq]
  refine (Complex.continuous_exp.comp (by fun_prop)).sub (continuous_tsum
    (fun k ↦ (Complex.continuous_exp.comp (by fun_prop)).mul continuous_const)
    (summable_abs_sincPi_mul_shift_of_dom hψ hψ_int hle t) fun k ω ↦ ?_)
  rw [norm_mul, norm_exp_I_mul_real_int, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Exact Fourier representation of `f(t) - ∑_{k ∈ ℤ} f(k) sinc(t-k) φ(t-k)` for dominated
window-like functions `φ`. -/
theorem regError_eq_fourier_sum_of_dom {φ ψ : ℝ → ℝ} (hφ_even : Function.Even φ)
    (hφ_cont : Continuous φ) (hφ_mem : MemLp (fun t : ℝ ↦ (φ t : ℂ)) 2 volume)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume)
    (hψ : IsWindowFunction ψ) (hψ_int : Integrable (fun t : ℝ ↦ (ψ t : ℂ)) volume)
    (hle : ∀ t : ℝ, |φ t| ≤ ψ t)
    {δ : ℝ} (_hδ0 : 0 < δ) (_hδpi : δ < Real.pi)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f) (t : ℝ) :
    f t - ∑' k : ℤ, f k * (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ)) =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        ∫ ω in Set.Icc (-δ) δ,
          (Lp.bochnerPlancherelEquiv ℝ ℂ (hf_bl.memLp_two.toLp f) : ℝ → ℂ) ω *
            ((1 - aliasingCoeff φ ω 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
              ∑' n : {n : ℤ // n ≠ 0},
                aliasingCoeff φ ω n.1 *
                  Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n.1 : ℝ) : ℝ) : ℂ) * (t : ℂ))) := by
  let c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  let fHat := (Lp.bochnerPlancherelEquiv ℝ ℂ (hf_bl.memLp_two.toLp f) : ℝ → ℂ)
  have hf_rep : ∀ x : ℝ, f x =
      (c : ℂ) * ∫ ω in Set.Icc (-δ) δ, fHat ω * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by
    intro x
    rw [hf_bl.eq_bandLimitedContRep_of_continuous hf_cont x, bandLimitedContRep_apply,
      Complex.real_smul]
    congr 1
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [fHat]; push_cast; ring_nf
  let w : ℤ → ℝ → ℂ := fun k ω ↦ (c : ℂ) * fHat ω *
    Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ)) * (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ))
  have hfin : Fact (volume (Set.Icc (-δ) δ) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hfHat_int : IntegrableOn fHat (Set.Icc (-δ) δ) volume :=
    ((Lp.memLp (Lp.bochnerPlancherelEquiv ℝ ℂ (hf_bl.memLp_two.toLp f))).restrict
      (Set.Icc (-δ) δ)).integrable one_le_two
  have hw_norm : ∀ (k : ℤ) (ω : ℝ),
      ‖w k ω‖ = (c * |Real.sincPi (t - k) * φ (t - k)|) * ‖fHat ω‖ := fun k ω ↦ by
    dsimp only [w]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      norm_exp_I_mul_real_int, mul_one]; ring
  have hw_int : ∀ k : ℤ, IntegrableOn (w k) (Set.Icc (-δ) δ) volume := fun k ↦
    (hfHat_int.norm.const_mul _).mono'
      (((hfHat_int.1.const_mul (c : ℂ)).mul
        ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable)).mul
        aestronglyMeasurable_const) (.of_forall fun ω ↦ (hw_norm k ω).le)
  have hw_sum : Summable fun k : ℤ ↦ ∫ ω in Set.Icc (-δ) δ, ‖w k ω‖ := by
    have heq : (fun k : ℤ ↦ ∫ ω in Set.Icc (-δ) δ, ‖w k ω‖) =
        fun k : ℤ ↦ (c * ∫ ω in Set.Icc (-δ) δ, ‖fHat ω‖) * |Real.sincPi (t - k) * φ (t - k)| := by
      ext k; simp_rw [hw_norm k, integral_const_mul]; ring
    rw [heq]; exact (summable_abs_sincPi_mul_shift_of_dom hψ hψ_int hle t).mul_left _
  have htsum_int :
      (∑' k : ℤ, f k * (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ))) =
        ∫ ω in Set.Icc (-δ) δ, ∑' k : ℤ, w k ω := by
    have hterm : ∀ k : ℤ, f k * (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ)) =
        ∫ ω in Set.Icc (-δ) δ, w k ω := fun k ↦ by
      rw [hf_rep k, ← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_); dsimp only [w]; push_cast; ring
    simp_rw [hterm]
    exact MeasureTheory.integral_tsum_of_summable_integral_norm hw_int hw_sum
  obtain ⟨hK_eq, _⟩ := regErrorKernel_eq_and_continuous_of_dom hφ_even hφ_cont hφ_mem hφ_int
    hφ_hat_int hψ hψ_int hle t
  let T : ℝ → ℂ := fun ω ↦ ∑' k : ℤ, Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ)) *
    (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ))
  have hT_cont : Continuous T := by
    refine continuous_tsum
      (fun k ↦ (Complex.continuous_exp.comp (by fun_prop)).mul continuous_const)
      (summable_abs_sincPi_mul_shift_of_dom hψ hψ_int hle t) fun k ω ↦ ?_
    rw [norm_mul, norm_exp_I_mul_real_int, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hT_eq : ∀ ω : ℝ, ∑' k : ℤ, w k ω = (c : ℂ) * (fHat ω * T ω) := fun ω ↦ by
    have hmul : (fun k : ℤ ↦ w k ω) = fun k : ℤ ↦ ((c : ℂ) * fHat ω) *
        (Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ)) *
          (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ))) := funext fun k ↦ by dsimp [w]; ring
    rw [hmul, tsum_mul_left]; dsimp [T]; ring
  have hT_int : IntegrableOn (fun ω : ℝ ↦ fHat ω * T ω) (Set.Icc (-δ) δ) volume := by
    have hT_bd : ∀ ω : ℝ, ‖T ω‖ ≤ ∑' k : ℤ, |Real.sincPi (t - k) * φ (t - k)| := fun ω ↦ by
      refine (norm_tsum_le_tsum_norm ((summable_abs_sincPi_mul_shift_of_dom hψ hψ_int hle t).congr
        fun k ↦ by rw [norm_mul, norm_exp_I_mul_real_int, one_mul, Complex.norm_real,
          Real.norm_eq_abs])).trans_eq (tsum_congr fun k ↦ ?_)
      rw [norm_mul, norm_exp_I_mul_real_int, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (hfHat_int.norm.const_mul (∑' k : ℤ, |Real.sincPi (t - k) * φ (t - k)|)).mono'
      (hfHat_int.1.mul hT_cont.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    rw [norm_mul, mul_comm (∑' k : ℤ, |Real.sincPi (t - k) * φ (t - k)|) ‖fHat ω‖]
    exact mul_le_mul_of_nonneg_left (hT_bd ω) (norm_nonneg (fHat ω))
  have hf_int : IntegrableOn
      (fun ω : ℝ ↦ fHat ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
      (Set.Icc (-δ) δ) volume :=
    hfHat_int.norm.mono'
      (hfHat_int.1.mul (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable)
      (.of_forall fun ω ↦ by rw [norm_mul, norm_exp_I_mul_real, mul_one])
  rw [htsum_int, show (fun ω ↦ ∑' k : ℤ, w k ω) = fun ω ↦ (c : ℂ) * (fHat ω * T ω) from
      funext hT_eq,
    integral_const_mul, hf_rep t, ← mul_sub, ← integral_sub hf_int hT_int, Complex.real_smul]
  congr 1
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [← mul_sub, hK_eq ω]

/-- Exact Fourier representation of the regularization error for `IsWindowFunction φ`. -/
theorem regError_eq_fourier_sum {φ : ℝ → ℝ} (hφ : IsWindowFunction φ)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume)
    {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f) (t : ℝ) :
    f t - ∑' k : ℤ, f k * (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ)) =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        ∫ ω in Set.Icc (-δ) δ,
          (Lp.bochnerPlancherelEquiv ℝ ℂ (hf_bl.memLp_two.toLp f) : ℝ → ℂ) ω *
            ((1 - aliasingCoeff φ ω 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
              ∑' n : {n : ℤ // n ≠ 0},
                aliasingCoeff φ ω n.1 *
                  Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n.1 : ℝ) : ℝ) : ℂ) * (t : ℂ))) :=
  regError_eq_fourier_sum_of_dom hφ.even hφ.continuous hφ.memLp_two_ofReal hφ_int hφ_hat_int hφ
    hφ_int (fun t ↦ by rw [abs_of_nonneg (hφ.nonneg t)]) hδ0 hδpi hf_cont hf_bl t

/-- Pointwise-envelope repaired uniform approximation error bound under window domination. -/
theorem approxerror_repaired_of_bound_of_dom {φ ψ : ℝ → ℝ} (hφ_even : Function.Even φ)
    (hφ_cont : Continuous φ) (hφ0 : φ 0 = 1) (hφ_mem : MemLp (fun t : ℝ ↦ (φ t : ℂ)) 2 volume)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume)
    (hψ : IsWindowFunction ψ) (hψ_int : Integrable (fun t : ℝ ↦ (ψ t : ℂ)) volume)
    (hle : ∀ t : ℝ, |φ t| ≤ ψ t)
    {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f)
    {m : ℕ} (hm : 1 ≤ m) {C : ℝ}
    (hC : ∀ ω ∈ Set.Icc (-δ) δ,
      ‖1 - aliasingCoeff φ ω 0‖ + ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff φ ω n.1‖ ≤ C) :
    ‖approxErrorC0 φ hφ_cont hm f hf_cont hf_bl‖ ≤
      (Real.sqrt (δ / Real.pi) * C + errorConstE2 ψ m) * ‖hf_bl.memLp_two.toLp f‖ := by
  have hC0 : 0 ≤ C := (add_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)).trans
    (hC 0 ⟨by linarith, by linarith⟩)
  refine norm_approxErrorC0_le hφ_cont hm hf_cont hf_bl
    (mul_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC0) (errorConstE2_nonneg ψ m))
      (norm_nonneg _)) fun t ↦ ?_
  have hsplit : f t - regShannon φ m f t =
      (f t - ∑' k : ℤ, f k * (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ))) +
        ((∑' k : ℤ, f k * (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ))) - regShannon φ m f t) := by
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have htrunc := truncError_norm_le_E2_of_dom hφ0 hψ hle hm hδpi.le hf_cont hf_bl t
  have hreg : ‖f t - ∑' k : ℤ, f k * (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ))‖ ≤
      Real.sqrt (δ / Real.pi) * C * ‖hf_bl.memLp_two.toLp f‖ := by
    rw [regError_eq_fourier_sum_of_dom hφ_even hφ_cont hφ_mem hφ_int hφ_hat_int hψ hψ_int hle
        hδ0 hδpi hf_cont hf_bl t,
      norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    let fHat := (Lp.bochnerPlancherelEquiv ℝ ℂ (hf_bl.memLp_two.toLp f) : ℝ → ℂ)
    have hfin : Fact (volume (Set.Icc (-δ) δ) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    have hfHat_int : IntegrableOn fHat (Set.Icc (-δ) δ) volume :=
      ((Lp.memLp (Lp.bochnerPlancherelEquiv ℝ ℂ (hf_bl.memLp_two.toLp f))).restrict
        (Set.Icc (-δ) δ)).integrable one_le_two
    obtain ⟨_, hK_cont⟩ := regErrorKernel_eq_and_continuous_of_dom hφ_even hφ_cont hφ_mem hφ_int
      hφ_hat_int hψ hψ_int hle t
    have hpt_bd : ∀ᵐ ω ∂(volume.restrict (Set.Icc (-δ) δ)),
        ‖fHat ω * ((1 - aliasingCoeff φ ω 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
          ∑' n : {n : ℤ // n ≠ 0}, aliasingCoeff φ ω n.1 *
            Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n.1 : ℝ) : ℝ) : ℂ) * (t : ℂ)))‖ ≤
          C * ‖fHat ω‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
      have hsum_ali : Summable fun n : {n : ℤ // n ≠ 0} ↦
          ‖aliasingCoeff φ ω n.1 *
            Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n.1 : ℝ) : ℝ) : ℂ) * (t : ℂ))‖ :=
        ((summable_norm_aliasingCoeff hφ_hat_int ω).comp_injective
          Subtype.coe_injective).congr fun n ↦ by
          dsimp only [Function.comp_apply]; rw [norm_mul, norm_exp_I_mul_real, mul_one]
      have htsum_norm :
          ‖∑' n : {n : ℤ // n ≠ 0}, aliasingCoeff φ ω n.1 *
              Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n.1 : ℝ) : ℝ) : ℂ) * (t : ℂ))‖ ≤
            ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff φ ω n.1‖ :=
        (norm_tsum_le_tsum_norm hsum_ali).trans_eq
          (tsum_congr fun n ↦ by rw [norm_mul, norm_exp_I_mul_real, mul_one])
      have h1 : ‖(1 - aliasingCoeff φ ω 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
          ∑' n : {n : ℤ // n ≠ 0}, aliasingCoeff φ ω n.1 *
            Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n.1 : ℝ) : ℝ) : ℂ) * (t : ℂ))‖ ≤ C := by
        calc ‖(1 - aliasingCoeff φ ω 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - _‖
            ≤ ‖(1 - aliasingCoeff φ ω 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ +
                ‖∑' n : {n : ℤ // n ≠ 0}, aliasingCoeff φ ω n.1 *
                  Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n.1 : ℝ) : ℝ) : ℂ) *
                    (t : ℂ))‖ := norm_sub_le _ _
          _ ≤ ‖1 - aliasingCoeff φ ω 0‖ + ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff φ ω n.1‖ := by
              rw [norm_mul, norm_exp_I_mul_real, mul_one]; exact add_le_add le_rfl htsum_norm
          _ ≤ C := hC ω hω
      rw [norm_mul, mul_comm C ‖fHat ω‖]; exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    have hpt_int :
        ‖∫ ω in Set.Icc (-δ) δ,
            fHat ω * ((1 - aliasingCoeff φ ω 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
              ∑' n : {n : ℤ // n ≠ 0}, aliasingCoeff φ ω n.1 *
                Complex.exp (Complex.I * ((ω + 2 * Real.pi * (n.1 : ℝ) : ℝ) : ℂ) * (t : ℂ)))‖ ≤
          C * ∫ ω in Set.Icc (-δ) δ, ‖fHat ω‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono_ae ?_ (hfHat_int.norm.const_mul C) hpt_bd
      refine (hfHat_int.norm.const_mul C).mono'
        (hfHat_int.1.mul hK_cont.aestronglyMeasurable).norm ?_
      filter_upwards [hpt_bd] with ω hω; rwa [Real.norm_of_nonneg (norm_nonneg _)]
    have hfac_sqrt : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.sqrt (2 * δ) =
        Real.sqrt (δ / Real.pi) := by
      rw [two_pi_rpow_neg_half_eq_inv_sqrt, inv_mul_eq_div, ← Real.sqrt_div (by positivity),
        show (2 * δ) / (2 * Real.pi) = δ / Real.pi by field_simp]
    calc ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ‖∫ ω in Set.Icc (-δ) δ, _‖
        ≤ ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * (C * ∫ ω in Set.Icc (-δ) δ, ‖fHat ω‖) :=
          mul_le_mul_of_nonneg_left hpt_int (Real.rpow_nonneg (by positivity) _)
      _ ≤ ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
            (C * (Real.sqrt (2 * δ) * ‖hf_bl.memLp_two.toLp f‖)) := by
          gcongr; exact setIntegral_norm_bochnerPlancherel_le hδ0.le _
      _ = Real.sqrt (δ / Real.pi) * C * ‖hf_bl.memLp_two.toLp f‖ := by rw [← hfac_sqrt]; ring
  linarith

/-- Pointwise-envelope repaired uniform approximation error bound for `regShannon`. -/
theorem approxerror_repaired_of_bound {φ : ℝ → ℝ} (hφ : IsWindowFunction φ)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume)
    {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f)
    {m : ℕ} (hm : 1 ≤ m) {C : ℝ}
    (hC : ∀ ω ∈ Set.Icc (-δ) δ,
      ‖1 - aliasingCoeff φ ω 0‖ + ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff φ ω n.1‖ ≤ C) :
    ‖approxErrorC0 φ hφ.continuous hm f hf_cont hf_bl‖ ≤
      (Real.sqrt (δ / Real.pi) * C + errorConstE2 φ m) * ‖hf_bl.memLp_two.toLp f‖ :=
  approxerror_repaired_of_bound_of_dom hφ.even hφ.continuous hφ.map_zero hφ.memLp_two_ofReal
    hφ_int hφ_hat_int hφ hφ_int (fun t ↦ by rw [abs_of_nonneg (hφ.nonneg t)])
    hδ0 hδpi hf_cont hf_bl hm hC

/-- Corollary of `approxerror_repaired_of_bound` dropping the `√(δ / π) < 1` factor. -/
theorem approxerror_repaired_of_bound_le {φ : ℝ → ℝ} (hφ : IsWindowFunction φ)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume)
    {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f)
    {m : ℕ} (hm : 1 ≤ m) {C : ℝ}
    (hC : ∀ ω ∈ Set.Icc (-δ) δ,
      ‖1 - aliasingCoeff φ ω 0‖ + ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff φ ω n.1‖ ≤ C) :
    ‖approxErrorC0 φ hφ.continuous hm f hf_cont hf_bl‖ ≤
      (C + errorConstE2 φ m) * ‖hf_bl.memLp_two.toLp f‖ := by
  have hC0 : 0 ≤ C := (add_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)).trans
    (hC 0 ⟨by linarith, by linarith⟩)
  have hsqrt : Real.sqrt (δ / Real.pi) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((div_le_one Real.pi_pos).mpr hδpi.le)
  refine (approxerror_repaired_of_bound hφ hφ_int hφ_hat_int hδ0 hδpi hf_cont hf_bl hm hC).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact add_le_add (mul_le_of_le_one_left hC0 hsqrt) le_rfl

private lemma norm_one_sub_aliasingCoeff_add_tsum_le {φ : ℝ → ℝ}
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume)
    {δ ω : ℝ} (hω : ω ∈ Set.Icc (-δ) δ) :
    ‖1 - aliasingCoeff φ ω 0‖ + ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff φ ω n.1‖ ≤
      errorConstE1 φ δ + errorConstE1Alias φ δ := by
  have hbdd1 : BddAbove ((fun u : ℝ ↦
      ‖(1 : ℂ) - (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ∫ τ in (u - Real.pi)..(u + Real.pi),
          bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ‖) '' Set.Icc (-δ) δ) := by
    refine ⟨1 + ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
      ∫ τ : ℝ, ‖bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ‖, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    have h0 : ‖aliasingCoeff φ u 0‖ ≤ ∑' n : ℤ, ‖aliasingCoeff φ u n‖ :=
      (summable_norm_aliasingCoeff hφ_hat_int u).le_tsum 0 (fun _ _ ↦ norm_nonneg _)
    have heq : aliasingCoeff φ u 0 = (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ∫ τ in (u - Real.pi)..(u + Real.pi), bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ := by
      simp [aliasingCoeff_def]
    have hbd := heq ▸ h0.trans (tsum_norm_aliasingCoeff_le hφ_hat_int u)
    linarith [norm_sub_le (1 : ℂ) ((((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      ∫ τ in (u - Real.pi)..(u + Real.pi), bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ),
      norm_one (α := ℂ)]
  have hbdd2 : BddAbove ((fun u : ℝ ↦ ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff φ u n.1‖) ''
      Set.Icc (-δ) δ) := by
    refine ⟨((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
      ∫ τ : ℝ, ‖bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ‖, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    have hle : ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff φ u n.1‖ ≤
        ∑' n : ℤ, ‖aliasingCoeff φ u n‖ := by
      rw [tsum_int_eq_zero_add_ne_zero (summable_norm_aliasingCoeff hφ_hat_int u)]
      linarith [norm_nonneg (aliasingCoeff φ u 0)]
    exact hle.trans (tsum_norm_aliasingCoeff_le hφ_hat_int u)
  have h1 : ‖1 - aliasingCoeff φ ω 0‖ ≤ errorConstE1 φ δ := by
    rw [errorConstE1_def]
    have heq : aliasingCoeff φ ω 0 = (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ∫ τ in (ω - Real.pi)..(ω + Real.pi), bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ := by
      simp [aliasingCoeff_def]
    rw [heq]; exact le_csSup hbdd1 ⟨ω, hω, rfl⟩
  have h2 : ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff φ ω n.1‖ ≤ errorConstE1Alias φ δ := by
    rw [errorConstE1Alias_def]; exact le_csSup hbdd2 ⟨ω, hω, rfl⟩
  exact add_le_add h1 h2

/-- **Repaired approximation error estimate (`Theorem:approxerror` repaired)**:
`‖f - R_{φ,m} f‖_{C₀(ℝ)} ≤ (√(δ/π) * (E₁(φ, δ) + E₁,alias(φ, δ)) + E₂(φ, m)) * ‖f‖_{L²}`. -/
theorem approxerror_repaired {φ : ℝ → ℝ} (hφ : IsWindowFunction φ)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume)
    {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖approxErrorC0 φ hφ.continuous hm f hf_cont hf_bl‖ ≤
      (Real.sqrt (δ / Real.pi) * (errorConstE1 φ δ + errorConstE1Alias φ δ) +
        errorConstE2 φ m) * ‖hf_bl.memLp_two.toLp f‖ :=
  approxerror_repaired_of_bound hφ hφ_int hφ_hat_int hδ0 hδpi hf_cont hf_bl hm
    (fun _ hω ↦ norm_one_sub_aliasingCoeff_add_tsum_le hφ_hat_int hω)

/-- Repaired approximation error bound without the `√(δ / π)` factor. -/
theorem approxerror_repaired_le {φ : ℝ → ℝ} (hφ : IsWindowFunction φ)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume)
    {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖approxErrorC0 φ hφ.continuous hm f hf_cont hf_bl‖ ≤
      (errorConstE1 φ δ + errorConstE1Alias φ δ + errorConstE2 φ m) *
        ‖hf_bl.memLp_two.toLp f‖ :=
  approxerror_repaired_of_bound_le hφ hφ_int hφ_hat_int hδ0 hδpi hf_cont hf_bl hm
    (fun _ hω ↦ norm_one_sub_aliasingCoeff_add_tsum_le hφ_hat_int hω)

/-- Under window domination, nonnegative real Bochner–Fourier transform forces
`errorConstE1Alias φ δ = errorConstE1 φ δ`. -/
theorem errorConstE1Alias_eq_errorConstE1_of_nonneg_fourier_of_dom {φ ψ : ℝ → ℝ}
    (hφ_even : Function.Even φ) (hφ_cont : Continuous φ) (hφ0 : φ 0 = 1)
    (hφ_mem : MemLp (fun t : ℝ ↦ (φ t : ℂ)) 2 volume)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume)
    (hψ : IsWindowFunction ψ) (hψ_int : Integrable (fun t : ℝ ↦ (ψ t : ℂ)) volume)
    (hle : ∀ t : ℝ, |φ t| ≤ ψ t)
    (hnn : ∀ τ : ℝ, 0 ≤ (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ).re ∧
      (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ).im = 0)
    (δ : ℝ) :
    errorConstE1Alias φ δ = errorConstE1 φ δ := by
  rw [errorConstE1Alias_def, errorConstE1_def]
  congr 1
  refine Set.image_congr fun ω _ ↦ ?_
  have hcoeff_real : ∀ n : ℤ,
      aliasingCoeff φ ω n = ((‖aliasingCoeff φ ω n‖ : ℝ) : ℂ) := fun n ↦ by
    have hint_real :
        (∫ τ in (ω + 2 * Real.pi * (n : ℝ) - Real.pi)..(ω + 2 * Real.pi * (n : ℝ) + Real.pi),
          bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ) =
        ((∫ τ in (ω + 2 * Real.pi * (n : ℝ) - Real.pi)..(ω + 2 * Real.pi * (n : ℝ) + Real.pi),
          (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ).re : ℝ) : ℂ) := by
      have heq : (fun τ : ℝ ↦ bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ) =
          fun τ : ℝ ↦ ((bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ).re : ℂ) :=
        funext fun τ ↦ Complex.ext rfl (hnn τ).2
      rw [heq, intervalIntegral.integral_ofReal]
    have hint_nn : 0 ≤
        ∫ τ in (ω + 2 * Real.pi * (n : ℝ) - Real.pi)..(ω + 2 * Real.pi * (n : ℝ) + Real.pi),
          (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ).re :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun τ _ ↦ (hnn τ).1
    rw [aliasingCoeff_def, hint_real, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hint_nn)]
  have hsum_ali : Summable (aliasingCoeff φ ω) := (summable_norm_aliasingCoeff hφ_hat_int ω).of_norm
  have hsum_ne : 1 - aliasingCoeff φ ω 0 =
      ∑' n : {n : ℤ // n ≠ 0}, aliasingCoeff φ ω n.1 := by
    have h1 := tsum_aliasingCoeff_eq_one_of_dom hφ_even hφ_cont hφ0 hφ_mem hφ_int hφ_hat_int
      hψ hψ_int hle ω
    rw [tsum_int_eq_zero_add_ne_zero hsum_ali] at h1
    exact (eq_sub_of_add_eq' h1).symm
  have hsum_norm : Summable fun n : {n : ℤ // n ≠ 0} ↦ ‖aliasingCoeff φ ω n.1‖ :=
    (summable_norm_aliasingCoeff hφ_hat_int ω).comp_injective Subtype.coe_injective
  have htsum_real :
      (∑' n : {n : ℤ // n ≠ 0}, aliasingCoeff φ ω n.1) =
        ((∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff φ ω n.1‖ : ℝ) : ℂ) := by
    rw [show (fun n : {n : ℤ // n ≠ 0} ↦ aliasingCoeff φ ω n.1) =
        fun n ↦ ((‖aliasingCoeff φ ω n.1‖ : ℝ) : ℂ) from funext fun n ↦ hcoeff_real n.1]
    simpa [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasSum hsum_norm.hasSum).tsum_eq
  have heq0 : aliasingCoeff φ ω 0 = (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      ∫ τ in (ω - Real.pi)..(ω + Real.pi), bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ := by
    simp [aliasingCoeff_def]
  rw [← heq0, hsum_ne, htsum_real, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]

/-- When `φ` has a nonnegative real Bochner–Fourier transform `φ̂ ≥ 0`, the aliasing constant
`errorConstE1Alias φ δ` equals `errorConstE1 φ δ`. -/
theorem errorConstE1Alias_eq_errorConstE1_of_nonneg_fourier {φ : ℝ → ℝ} (hφ : IsWindowFunction φ)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume)
    (hnn : ∀ τ : ℝ, 0 ≤ (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ).re ∧
      (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ).im = 0)
    (δ : ℝ) :
    errorConstE1Alias φ δ = errorConstE1 φ δ :=
  errorConstE1Alias_eq_errorConstE1_of_nonneg_fourier_of_dom hφ.even hφ.continuous hφ.map_zero
    hφ.memLp_two_ofReal hφ_int hφ_hat_int hφ hφ_int
    (fun t ↦ by rw [abs_of_nonneg (hφ.nonneg t)]) hnn δ

/-- **Repaired bound under window domination and nonnegative Fourier transform**:
`‖f - R_{φ,m} f‖_{C₀(ℝ)} ≤ (√(δ/π) * 2 E₁(φ, δ) + E₂(ψ, m)) * ‖f‖_{L²}`. -/
theorem approxerror_repaired_nonneg_fourier_of_dom {φ ψ : ℝ → ℝ}
    (hφ_even : Function.Even φ) (hφ_cont : Continuous φ) (hφ0 : φ 0 = 1)
    (hφ_mem : MemLp (fun t : ℝ ↦ (φ t : ℂ)) 2 volume)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume)
    (hψ : IsWindowFunction ψ) (hψ_int : Integrable (fun t : ℝ ↦ (ψ t : ℂ)) volume)
    (hle : ∀ t : ℝ, |φ t| ≤ ψ t)
    (hnn : ∀ τ : ℝ, 0 ≤ (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ).re ∧
      (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ).im = 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖approxErrorC0 φ hφ_cont hm f hf_cont hf_bl‖ ≤
      (Real.sqrt (δ / Real.pi) * (2 * errorConstE1 φ δ) + errorConstE2 ψ m) *
        ‖hf_bl.memLp_two.toLp f‖ := by
  have h := approxerror_repaired_of_bound_of_dom hφ_even hφ_cont hφ0 hφ_mem hφ_int hφ_hat_int
    hψ hψ_int hle hδ0 hδpi hf_cont hf_bl hm
    (fun _ hω ↦ norm_one_sub_aliasingCoeff_add_tsum_le hφ_hat_int hω)
  rwa [errorConstE1Alias_eq_errorConstE1_of_nonneg_fourier_of_dom hφ_even hφ_cont hφ0 hφ_mem
    hφ_int hφ_hat_int hψ hψ_int hle hnn δ, ← two_mul] at h

/-- **Repaired bound for nonnegative-Fourier windows**: whenever `φ̂ ≥ 0`,
`‖f - R_{φ,m} f‖_{C₀(ℝ)} ≤ (√(δ/π) * 2 E₁(φ, δ) + E₂(φ, m)) * ‖f‖_{L²}`. -/
theorem approxerror_repaired_nonneg_fourier {φ : ℝ → ℝ} (hφ : IsWindowFunction φ)
    (hφ_int : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume)
    (hφ_hat_int : Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume)
    (hnn : ∀ τ : ℝ, 0 ≤ (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ).re ∧
      (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ).im = 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖approxErrorC0 φ hφ.continuous hm f hf_cont hf_bl‖ ≤
      (Real.sqrt (δ / Real.pi) * (2 * errorConstE1 φ δ) + errorConstE2 φ m) *
        ‖hf_bl.memLp_two.toLp f‖ :=
  approxerror_repaired_nonneg_fourier_of_dom hφ.even hφ.continuous hφ.map_zero hφ.memLp_two_ofReal
    hφ_int hφ_hat_int hφ hφ_int (fun t ↦ by rw [abs_of_nonneg (hφ.nonneg t)])
    hnn hδ0 hδpi hf_cont hf_bl hm

/-- Joint non-vacuity check: all standing Section 2 hypotheses hold simultaneously on the
nonzero bandlimited function `sincShift (π / 2) 0` with Gaussian window `gaussWindow 1`. -/
theorem nonvacuity_standing_hypotheses :
    ∃ (δ : ℝ) (f : ℝ → ℂ) (φ : ℝ → ℝ) (m : ℕ),
      0 < δ ∧ δ < Real.pi ∧ Continuous f ∧ IsBandLimited δ f ∧ f ≠ 0 ∧
        IsWindowFunction φ ∧ Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume ∧
        Integrable (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))) volume ∧
        (∀ τ : ℝ, 0 ≤ (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ).re ∧
          (bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ).im = 0) ∧
        2 ≤ m := by
  have hδ0 : 0 < Real.pi / 2 := Real.pi_div_two_pos
  have hgauss_int : Integrable (fun t : ℝ ↦ (gaussWindow 1 t : ℂ)) volume := by
    have heq : (fun t : ℝ ↦ (gaussWindow 1 t : ℂ)) =
        fun t : ℝ ↦ ((Real.exp (-(1 / 2 : ℝ) * t ^ 2) : ℝ) : ℂ) := by
      ext t; simp [gaussWindow_apply]; ring_nf
    rw [heq]
    exact Complex.ofRealCLM.integrable_comp (integrable_exp_neg_mul_sq (by norm_num))
  have hfour : ∀ τ : ℝ,
      bochnerFourier (fun t : ℝ ↦ (gaussWindow 1 t : ℂ)) τ = (Real.exp (-(τ ^ 2) / 2) : ℂ) := by
    intro τ
    have heq : (fun t : ℝ ↦ (gaussWindow 1 t : ℂ)) =
        fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2) • (1 : ℂ) := by
      ext t; simp [gaussWindow_apply, Complex.real_smul]
    rw [heq, MeasureTheory.bochnerFourier_gaussian_real (1 : ℂ) τ, Complex.real_smul, mul_one]
  refine ⟨Real.pi / 2, sincShift (Real.pi / 2) 0, gaussWindow 1, 2, hδ0,
    by linarith [Real.pi_pos], continuous_sincShift _ _, isBandLimited_sincShift hδ0 _, ?_,
    isWindowFunction_gaussWindow one_pos, hgauss_int, ?_, ?_, le_rfl⟩
  · intro hzero
    have hz : sincShift (Real.pi / 2) 0 0 = 0 := congrFun hzero 0
    simp only [sincShift_apply, sub_zero, mul_zero, Real.sincPi_zero, mul_one,
      Complex.ofReal_eq_zero] at hz
    have hpos : 0 < Real.sqrt (Real.pi / 2 / Real.pi) :=
      Real.sqrt_pos.mpr (div_pos hδ0 Real.pi_pos)
    linarith
  · simp_rw [funext hfour]
    have heq : (fun τ : ℝ ↦ (Real.exp (-(τ ^ 2) / 2) : ℂ)) =
        fun τ : ℝ ↦ ((Real.exp (-(1 / 2 : ℝ) * τ ^ 2) : ℝ) : ℂ) := by
      ext τ; congr 2; ring
    rw [heq]
    exact Complex.ofRealCLM.integrable_comp (integrable_exp_neg_mul_sq (by norm_num))
  · intro τ
    rw [hfour τ]
    exact ⟨(Real.exp_pos _).le, rfl⟩

end Papers.arxiv_2407_16401
