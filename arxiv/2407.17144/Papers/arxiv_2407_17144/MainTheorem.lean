module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Benson, Justin T. Webster, "Resonance
   and Periodic Solutions for Harmonic Oscillators with General Forcing", arXiv:2407.17144 (v1),
   https://arxiv.org/abs/2407.17144v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17144.PeriodicCalculus
public import Papers.arxiv_2407_17144.VariationOfParameters

import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Theorem: Periodicity, Boundedness, and Resonance for General Periodic Forcing

Formalization of the four-case classification of the undamped harmonic oscillator
`x''(t) + ω₀^2 x(t) = f(t)`, `x(0) = x'(0) = 0`, driven by a periodic, piecewise-continuous
forcing function `f : [0, ∞) → ℝ` with natural period `T₁ = 2π / ω₀`, forcing period `T₂ > 0`,
and frequency ratio `α = T₂ / T₁`, proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_17144`:

* **Shift identity, Wronskian criterion, period pullback, and Dirichlet rotation**:
  `duhamelParticular_add_period_sub`, `integrals_eq_zero_of_duhamelParticular_period_zero`,
  `isPeriodicOnIci_duhamelParticular_iff_integrals_zero`,
  `isAePeriodicOnIci_of_isPeriodicOnIci_duhamelParticular`, `integral_cos_nat_mul_eq`,
  `integral_sin_nat_mul_eq`, `integrals_nat_mul_eq_zero_iff`
* **Case 1 (`α` irrational)**: `mainTheorem_case1_bound`, `mainTheorem_case1_bdd`,
  `mainTheorem_case1_isPosPeriodicOnIci_iff`, `mainTheorem_case1_not_isPosPeriodicOnIci`,
  `mainTheorem_case1_hasMinimalPeriodOnIci_of_orth`, `case1CounterexampleForcing`,
  `continuous_case1CounterexampleForcing`, `hasMinimalPeriod_case1CounterexampleForcing`,
  `duhamelParticular_case1CounterexampleForcing`, `counterexample_mainTheorem_case1`
* **Case 2 (`α = m / n ∈ ℚ₊ \ ℕ` in lowest terms)**: `mainTheorem_case2`,
  `mainTheorem_case2_hasMinimalPeriodOnIci_T3`, `mainTheorem_case2_hasMinimalPeriodOnIci_T2`,
  `case2CounterexampleForcing`, `continuous_case2CounterexampleForcing`,
  `hasMinimalPeriod_case2CounterexampleForcing`, `duhamelParticular_case2CounterexampleForcing`,
  `counterexample_mainTheorem_case2_minimality`
* **Case 3 (`α = m ∈ ℕ₊`, orthogonal to `cos(ω₀ ·)` and `sin(ω₀ ·)`)**: `mainTheorem_case3`
* **Case 4 (`α = m ∈ ℕ₊`, non-orthogonal / resonant)**: `mainTheorem_case4`
* **Piecewise-right-continuous specializations**: `mainTheorem_case1_of_rightContinuous`,
  `mainTheorem_case2_hasMinimalPeriodOnIci_of_rightContinuous`,
  `mainTheorem_case3_of_rightContinuous`, `mainTheorem_case4_of_rightContinuous`

## Source correspondence

Correspondence with Isaac Benson and Justin T. Webster, *Resonance and Periodic Solutions for
Harmonic Oscillators with General Forcing*, `arXiv:2407.17144 (v1)`:

* Section 3.2, Section 5.2 (Proof of (1.)):
  `duhamelParticular_add_period_sub`, `integrals_eq_zero_of_duhamelParticular_period_zero`,
  `isPeriodicOnIci_duhamelParticular_iff_integrals_zero`,
  `isAePeriodicOnIci_of_isPeriodicOnIci_duhamelParticular`, `integrals_nat_mul_eq_zero_iff`,
  `mainTheorem_case1_bound`, `mainTheorem_case1_bdd`, `mainTheorem_case1_isPosPeriodicOnIci_iff`,
  `mainTheorem_case1_not_isPosPeriodicOnIci`, `mainTheorem_case1_hasMinimalPeriodOnIci_of_orth`.
* Section 3.2, Section 5.3 (Proof of (2.)): `mainTheorem_case2`,
  `mainTheorem_case2_hasMinimalPeriodOnIci_T3`, `mainTheorem_case2_hasMinimalPeriodOnIci_T2`.
* Section 3.2, Section 5.4 (Proof of (3.)): `mainTheorem_case3`.
* Section 3.2, Section 5.5 (Proof of (4.)): `mainTheorem_case4`.

## Formalization Notes

Two statements in `arXiv:2407.17144 (v1)` require the additional hypothesis that at least one of
the single-period harmonic projections `∫ τ in 0..T₂, f τ * cos (ω₀ * τ)` or
`∫ τ in 0..T₂, f τ * sin (ω₀ * τ)` is nonzero:

1. **Non-periodicity in Case 1** (Theorem 3.1(1), Section 5.2, lines 748–752): in the substitution
   step splitting `∫_0^t f(τ) sin(ω₀(t + n T₂ - τ)) dτ` into `[0, n T₂]` and `[n T₂, t]`, setting
   `u = τ - n T₂` transforms `t + n T₂ - τ` into `t - u`, whereas the upper limit `t - n T₂`
   corresponds to `ω₀ x(t - n T₂)` only if the integrand argument were `t - n T₂ - u`. Because of
   this `n T₂` phase shift, an irrational-ratio forcing orthogonal to both `cos(ω₀ ·)` and
   `sin(ω₀ ·)` on `[0, T₂]` produces a `T₂`-periodic solution. `counterexample_mainTheorem_case1`
   exhibits the smooth `2`-periodic forcing
   `f(t) = (1 - π²) cos(π t) + (4π² - 1) cos(2π t)` with `ω₀ = 1` (`α = 1 / π ∉ ℚ`), whose
   zero-data solution `x(t) = cos(π t) - cos(2π t)` has minimal period `2`.
2. **Minimality of `T₃ = n T₂` in Case 2** (Section 5.3, line 900): the minimality proof invokes
   the same substitution from Section 5.2 with `T = (n / k) T₂`. When both projections of `f` on
   `[0, T₂]` vanish, `x` already has minimal period `T₂ < T₃`.
   `counterexample_mainTheorem_case2_minimality` exhibits the smooth `π`-periodic forcing
   `f(t) = -3 cos(2t) + 15 cos(4t)` with `ω₀ = 1` (`α = 1 / 2`, `T₃ = 2π`), whose zero-data
   solution `x(t) = cos(2t) - cos(4t)` has minimal period `π` rather than `2π`.

When at least one single-period harmonic projection is nonzero, both conclusions hold via the
Dirichlet-sum rotation criterion (`integrals_nat_mul_eq_zero_iff`).
-/

namespace Papers.arxiv_2407_17144
public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 1: Shift identity, Wronskian criterion, period pullback, and Dirichlet rotation -/

private lemma mul_cos_int (ω₀ : ℝ) {f : ℝ → ℝ}
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun τ ↦ f τ * Real.cos (ω₀ * τ)) volume a b :=
  ((hloc a ha).symm.trans (hloc b hb)).mul_continuousOn
    (by fun_prop : Continuous fun τ ↦ Real.cos (ω₀ * τ)).continuousOn

private lemma mul_sin_int (ω₀ : ℝ) {f : ℝ → ℝ}
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun τ ↦ f τ * Real.sin (ω₀ * τ)) volume a b :=
  ((hloc a ha).symm.trans (hloc b hb)).mul_continuousOn
    (by fun_prop : Continuous fun τ ↦ Real.sin (ω₀ * τ)).continuousOn

private lemma isAePeriodicOnIci_nat_mul {α : Type*} {f : ℝ → α} {T : ℝ} (hT : 0 ≤ T)
    (hper : IsAePeriodicOnIci f T) (k : ℕ) : IsAePeriodicOnIci f ((k : ℝ) * T) := by
  induction k with
  | zero => rw [isAePeriodicOnIci_iff]; exact Eventually.of_forall fun _ ↦ by simp
  | succ k ih =>
    rw [isAePeriodicOnIci_iff, ae_restrict_iff' measurableSet_Ici] at hper ih ⊢
    filter_upwards [ih,
      (measurePreserving_add_right volume ((k : ℝ) * T)).quasiMeasurePreserving.ae hper]
      with t ht₁ ht₂ ht0
    have htk : 0 ≤ t + (k : ℝ) * T := add_nonneg ht0 (mul_nonneg (Nat.cast_nonneg k) hT)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, ht₂ htk, ht₁ ht0]

private lemma integral_cos_comm (ω₀ : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    (∫ τ in a..b, Real.cos (ω₀ * τ) * f τ) = ∫ τ in a..b, f τ * Real.cos (ω₀ * τ) :=
  intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

private lemma integral_sin_comm (ω₀ : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    (∫ τ in a..b, Real.sin (ω₀ * τ) * f τ) = ∫ τ in a..b, f τ * Real.sin (ω₀ * τ) :=
  intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

/-- **Exact period-shift identity for `duhamelParticular`**: for an a.e. `T`-periodic locally
integrable forcing `f` on `[0, ∞)` (`ω₀ ≠ 0`, `T > 0`), the difference
`duhamelParticular ω₀ f (t + T) - duhamelParticular ω₀ f t` equals the homogeneous oscillation
determined by the single-period cosine and sine projections of `f` on `[0, T]`. -/
theorem duhamelParticular_add_period_sub {ω₀ T t : ℝ} {f : ℝ → ℝ} (hω₀ : ω₀ ≠ 0) (hT : 0 < T)
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b) (hper : IsAePeriodicOnIci f T)
    (ht : 0 ≤ t) :
    duhamelParticular ω₀ f (t + T) - duhamelParticular ω₀ f t =
      Real.sin (ω₀ * (t + T)) / ω₀ * (∫ τ in (0 : ℝ)..T, f τ * Real.cos (ω₀ * τ)) -
        Real.cos (ω₀ * (t + T)) / ω₀ * (∫ τ in (0 : ℝ)..T, f τ * Real.sin (ω₀ * τ)) := by
  have htT : 0 ≤ t + T := add_nonneg ht hT.le
  rw [duhamelParticular_eq_convolution ω₀ (hloc (t + T) htT),
    duhamelParticular_eq_convolution ω₀ (hloc t ht)]
  have hker (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      IntervalIntegrable (fun τ ↦ f τ * Real.sin (ω₀ * (t + T - τ))) volume a b :=
    ((hloc a ha).symm.trans (hloc b hb)).mul_continuousOn
      (by fun_prop : Continuous fun τ ↦ Real.sin (ω₀ * (t + T - τ))).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hker 0 T le_rfl hT.le)
    (hker T (t + T) hT.le htT)]
  have htail : (∫ τ in T..(t + T), f τ * Real.sin (ω₀ * (t + T - τ))) =
      ∫ u in (0 : ℝ)..t, f u * Real.sin (ω₀ * (t - u)) := by
    have hshift : (∫ τ in (0 + T)..(t + T), f τ * Real.sin (ω₀ * (t + T - τ))) =
        ∫ u in (0 : ℝ)..t, f (u + T) * Real.sin (ω₀ * (t + T - (u + T))) :=
      (intervalIntegral.integral_comp_add_right
        (fun τ ↦ f τ * Real.sin (ω₀ * (t + T - τ))) T).symm
    rw [zero_add] at hshift; rw [hshift]
    rw [isAePeriodicOnIci_iff, ae_restrict_iff' measurableSet_Ici] at hper
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hper] with u hu hmem
    rw [uIoc_of_le ht] at hmem; rw [hu hmem.1.le, show t + T - (u + T) = t - u by ring]
  have hhead : (∫ τ in (0 : ℝ)..T, f τ * Real.sin (ω₀ * (t + T - τ))) =
      Real.sin (ω₀ * (t + T)) * (∫ τ in (0 : ℝ)..T, f τ * Real.cos (ω₀ * τ)) -
        Real.cos (ω₀ * (t + T)) * (∫ τ in (0 : ℝ)..T, f τ * Real.sin (ω₀ * τ)) := by
    simp_rw [show ∀ τ : ℝ, f τ * Real.sin (ω₀ * (t + T - τ)) =
      Real.sin (ω₀ * (t + T)) * (f τ * Real.cos (ω₀ * τ)) -
        Real.cos (ω₀ * (t + T)) * (f τ * Real.sin (ω₀ * τ)) from
      fun τ ↦ by rw [mul_sub, Real.sin_sub]; ring]
    rw [intervalIntegral.integral_sub ((mul_cos_int ω₀ hloc le_rfl hT.le).const_mul _)
        ((mul_sin_int ω₀ hloc le_rfl hT.le).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [htail, hhead]; field_simp [hω₀]; ring

/-- **Wronskian vanishing criterion**: if `duhamelParticular ω₀ f T = 0` and
`duhamelParticularVelocity ω₀ f T = 0` (`ω₀ ≠ 0`), then both harmonic projections of `f` on
`[0, T]` vanish. -/
theorem integrals_eq_zero_of_duhamelParticular_period_zero {ω₀ T : ℝ} {f : ℝ → ℝ} (hω₀ : ω₀ ≠ 0)
    (hx : duhamelParticular ω₀ f T = 0) (hv : duhamelParticularVelocity ω₀ f T = 0) :
    (∫ τ in (0 : ℝ)..T, f τ * Real.cos (ω₀ * τ)) = 0 ∧
      (∫ τ in (0 : ℝ)..T, f τ * Real.sin (ω₀ * τ)) = 0 := by
  rw [duhamelParticular_def, integral_cos_comm, integral_sin_comm] at hx
  rw [duhamelParticularVelocity_def, integral_cos_comm, integral_sin_comm] at hv
  set C := ∫ τ in (0 : ℝ)..T, f τ * Real.cos (ω₀ * τ)
  set S := ∫ τ in (0 : ℝ)..T, f τ * Real.sin (ω₀ * τ)
  have hx' : Real.sin (ω₀ * T) * C - Real.cos (ω₀ * T) * S = 0 := by
    have hmul := congrArg (ω₀ * ·) hx; field_simp [hω₀] at hmul; linarith
  have htrig := Real.sin_sq_add_cos_sq (ω₀ * T)
  exact ⟨by linear_combination Real.sin (ω₀ * T) * hx' + Real.cos (ω₀ * T) * hv - C * htrig,
    by linear_combination -Real.cos (ω₀ * T) * hx' + Real.sin (ω₀ * T) * hv - S * htrig⟩

/-- **Exact periodicity criterion for `duhamelParticular`**: for `ω₀ > 0`, `T > 0`, and a locally
integrable a.e. `T`-periodic forcing `f` on `[0, ∞)`, `duhamelParticular ω₀ f` is `T`-periodic on
`[0, ∞)` if and only if both harmonic projections of `f` on `[0, T]` vanish. -/
theorem isPeriodicOnIci_duhamelParticular_iff_integrals_zero {ω₀ T : ℝ} {f : ℝ → ℝ}
    (hω₀ : 0 < ω₀) (hT : 0 < T) (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b)
    (hper : IsAePeriodicOnIci f T) :
    IsPeriodicOnIci (duhamelParticular ω₀ f) T ↔
      (∫ τ in (0 : ℝ)..T, f τ * Real.cos (ω₀ * τ)) = 0 ∧
        (∫ τ in (0 : ℝ)..T, f τ * Real.sin (ω₀ * τ)) = 0 := by
  constructor
  · intro hperx
    have hxT : duhamelParticular ω₀ f T = 0 := by
      simpa using isPeriodicOnIci_iff.mp hperx 0 le_rfl
    have hvper := hperx.derivWithin_Ici hT
      ((contDiffOn_one_duhamelParticular_Ici hω₀.ne' hloc).differentiableOn one_ne_zero)
    have hvT : duhamelParticularVelocity ω₀ f T = 0 := by
      have h0 := isPeriodicOnIci_iff.mp hvper 0 le_rfl
      rwa [zero_add, derivWithin_duhamelParticular_Ici hω₀.ne' hloc hT.le,
        derivWithin_duhamelParticular_Ici hω₀.ne' hloc le_rfl,
        duhamelParticularVelocity_zero] at h0
    exact integrals_eq_zero_of_duhamelParticular_period_zero hω₀.ne' hxT hvT
  · rintro ⟨hC, hS⟩
    refine isPeriodicOnIci_iff.mpr fun t ht ↦ sub_eq_zero.mp ?_
    rw [duhamelParticular_add_period_sub hω₀.ne' hT hloc hper ht, hC, hS]; ring

private lemma iUnion_Ioo_nat_succ_aux : (⋃ n : ℕ, Ioo (0 : ℝ) ((n : ℝ) + 1)) = Ioi (0 : ℝ) := by
  ext x; simp only [mem_iUnion, mem_Ioo, mem_Ioi]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt x; ⟨n, hx, by linarith⟩⟩

/-- **Period pullback from solution to forcing**: if `f` is piecewise continuous on `[0, ∞)` and
`duhamelParticular ω₀ f` is `T`-periodic on `[0, ∞)` (`ω₀ > 0`, `T > 0`), then `f` is a.e.
`T`-periodic on `[0, ∞)`. -/
theorem isAePeriodicOnIci_of_isPeriodicOnIci_duhamelParticular {ω₀ T : ℝ} {f : ℝ → ℝ}
    (hω₀ : 0 < ω₀) (hT : 0 < T) (hf : IsPiecewiseContinuousOnIci f)
    (hx : IsPeriodicOnIci (duhamelParticular ω₀ f) T) :
    IsAePeriodicOnIci f T := by
  have hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b :=
    fun b hb ↦ hf.intervalIntegrable b hb
  have h_seg (n : ℕ) : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) ((n : ℝ) + 1))), f (t + T) = f t := by
    obtain ⟨B, -, hB_cont⟩ :=
      (isPiecewiseContinuousOnIci_iff.mp hf).1 ((n : ℝ) + 1 + T) (by positivity)
    have hE_zero : volume ((B : Set ℝ) ∪ ((fun u ↦ u - T) '' (B : Set ℝ))) = 0 :=
      (B.finite_toSet.union (B.finite_toSet.image _)).measure_zero volume
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [compl_mem_ae_iff.mpr hE_zero] with t htE ht_mem
    have hcont_t : ContinuousAt f t :=
      hB_cont t ⟨ht_mem.1, by linarith [ht_mem.2]⟩ fun hB ↦ htE (Or.inl hB)
    have hcont_tT : ContinuousAt f (t + T) :=
      hB_cont (t + T) ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩ fun hB ↦
        htE (Or.inr ⟨t + T, hB, add_sub_cancel_right t T⟩)
    have hx_ev : (fun u ↦ duhamelParticular ω₀ f (u + T)) =ᶠ[𝓝 t] duhamelParticular ω₀ f := by
      filter_upwards [Ioi_mem_nhds ht_mem.1] with u hu using isPeriodicOnIci_iff.mp hx u hu.le
    have hd1_ev : (fun u ↦ deriv (duhamelParticular ω₀ f) (u + T)) =ᶠ[𝓝 t]
        deriv (duhamelParticular ω₀ f) := by
      filter_upwards [hx_ev.deriv] with u hu; simpa only [deriv_comp_add_const] using hu
    have hd2_eq : deriv (deriv (duhamelParticular ω₀ f)) (t + T) =
        deriv (deriv (duhamelParticular ω₀ f)) t := by
      simpa only [deriv_comp_add_const] using hd1_ev.deriv.eq_of_nhds
    rw [← duhamelParticular_ode_of_continuousAt hω₀.ne' hloc (by linarith [ht_mem.1]) hcont_tT,
      ← duhamelParticular_ode_of_continuousAt hω₀.ne' hloc ht_mem.1 hcont_t,
      hd2_eq, isPeriodicOnIci_iff.mp hx t ht_mem.1.le]
  have h_ioi : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), f (t + T) = f t := by
    rw [← iUnion_Ioo_nat_succ_aux, ae_restrict_iUnion_iff]; exact h_seg
  rw [isAePeriodicOnIci_iff]; rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici] at h_ioi

private lemma omega_mul_nat_mul_period {ω₀ T₂ : ℝ} (hω₀ : 0 < ω₀) (k : ℕ) :
    ω₀ * ((k : ℝ) * T₂) = 2 * Real.pi * (k : ℝ) * (T₂ / (2 * Real.pi / ω₀)) := by
  field_simp [hω₀.ne', Real.pi_ne_zero]

/-- **Multi-period cosine projection via Dirichlet rotation**: for an a.e. `T₂`-periodic locally
integrable forcing `f` on `[0, ∞)` (`ω₀ > 0`, `T₂ > 0`) and `j : ℕ`, the cosine projection over
`[0, j * T₂]` is a Dirichlet-sum rotation of the single-period projections over `[0, T₂]`. -/
theorem integral_cos_nat_mul_eq {ω₀ T₂ : ℝ} {f : ℝ → ℝ} (hω₀ : 0 < ω₀) (hT₂ : 0 < T₂)
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b) (hper : IsAePeriodicOnIci f T₂)
    (j : ℕ) :
    (∫ τ in (0 : ℝ)..((j : ℝ) * T₂), f τ * Real.cos (ω₀ * τ)) =
      (∑ k ∈ Finset.range j,
          Real.cos (2 * Real.pi * (k : ℝ) * (T₂ / (2 * Real.pi / ω₀)))) *
        (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) -
      (∑ k ∈ Finset.range j,
          Real.sin (2 * Real.pi * (k : ℝ) * (T₂ / (2 * Real.pi / ω₀)))) *
        (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : 0 ≤ (j : ℝ) * T₂ := mul_nonneg (Nat.cast_nonneg j) hT₂.le
    have hj1 : 0 ≤ ((j + 1 : ℕ) : ℝ) * T₂ := mul_nonneg (Nat.cast_nonneg _) hT₂.le
    have hstep : (∫ τ in ((j : ℝ) * T₂)..(((j + 1 : ℕ) : ℝ) * T₂), f τ * Real.cos (ω₀ * τ)) =
        Real.cos (2 * Real.pi * (j : ℝ) * (T₂ / (2 * Real.pi / ω₀))) *
            (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) -
          Real.sin (2 * Real.pi * (j : ℝ) * (T₂ / (2 * Real.pi / ω₀))) *
            (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) := by
      have hsh := (intervalIntegral.integral_comp_add_right
        (fun τ ↦ f τ * Real.cos (ω₀ * τ)) ((j : ℝ) * T₂) (a := 0) (b := T₂)).symm
      rw [zero_add, show T₂ + (j : ℝ) * T₂ = ((j + 1 : ℕ) : ℝ) * T₂ by push_cast; ring] at hsh
      rw [hsh]
      have hperj := isAePeriodicOnIci_nat_mul hT₂.le hper j
      rw [isAePeriodicOnIci_iff, ae_restrict_iff' measurableSet_Ici] at hperj
      have hcongr :
          (∫ u in (0 : ℝ)..T₂, f (u + (j : ℝ) * T₂) * Real.cos (ω₀ * (u + (j : ℝ) * T₂))) =
          ∫ u in (0 : ℝ)..T₂,
            (Real.cos (2 * Real.pi * (j : ℝ) * (T₂ / (2 * Real.pi / ω₀))) *
                (f u * Real.cos (ω₀ * u)) -
              Real.sin (2 * Real.pi * (j : ℝ) * (T₂ / (2 * Real.pi / ω₀))) *
                (f u * Real.sin (ω₀ * u))) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hperj] with u hu hmem
        rw [uIoc_of_le hT₂.le] at hmem
        rw [hu hmem.1.le, mul_add, omega_mul_nat_mul_period hω₀ j, Real.cos_add]; ring
      rw [hcongr, intervalIntegral.integral_sub ((mul_cos_int ω₀ hloc le_rfl hT₂.le).const_mul _)
          ((mul_sin_int ω₀ hloc le_rfl hT₂.le).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (mul_cos_int ω₀ hloc le_rfl hj) (mul_cos_int ω₀ hloc hj hj1),
      ih, hstep, Finset.sum_range_succ, Finset.sum_range_succ]; ring

/-- **Multi-period sine projection via Dirichlet rotation**: for an a.e. `T₂`-periodic locally
integrable forcing `f` on `[0, ∞)` (`ω₀ > 0`, `T₂ > 0`) and `j : ℕ`, the sine projection over
`[0, j * T₂]` is a Dirichlet-sum rotation of the single-period projections over `[0, T₂]`. -/
theorem integral_sin_nat_mul_eq {ω₀ T₂ : ℝ} {f : ℝ → ℝ} (hω₀ : 0 < ω₀) (hT₂ : 0 < T₂)
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b) (hper : IsAePeriodicOnIci f T₂)
    (j : ℕ) :
    (∫ τ in (0 : ℝ)..((j : ℝ) * T₂), f τ * Real.sin (ω₀ * τ)) =
      (∑ k ∈ Finset.range j,
          Real.sin (2 * Real.pi * (k : ℝ) * (T₂ / (2 * Real.pi / ω₀)))) *
        (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) +
      (∑ k ∈ Finset.range j,
          Real.cos (2 * Real.pi * (k : ℝ) * (T₂ / (2 * Real.pi / ω₀)))) *
        (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : 0 ≤ (j : ℝ) * T₂ := mul_nonneg (Nat.cast_nonneg j) hT₂.le
    have hj1 : 0 ≤ ((j + 1 : ℕ) : ℝ) * T₂ := mul_nonneg (Nat.cast_nonneg _) hT₂.le
    have hstep : (∫ τ in ((j : ℝ) * T₂)..(((j + 1 : ℕ) : ℝ) * T₂), f τ * Real.sin (ω₀ * τ)) =
        Real.sin (2 * Real.pi * (j : ℝ) * (T₂ / (2 * Real.pi / ω₀))) *
            (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) +
          Real.cos (2 * Real.pi * (j : ℝ) * (T₂ / (2 * Real.pi / ω₀))) *
            (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) := by
      have hsh := (intervalIntegral.integral_comp_add_right
        (fun τ ↦ f τ * Real.sin (ω₀ * τ)) ((j : ℝ) * T₂) (a := 0) (b := T₂)).symm
      rw [zero_add, show T₂ + (j : ℝ) * T₂ = ((j + 1 : ℕ) : ℝ) * T₂ by push_cast; ring] at hsh
      rw [hsh]
      have hperj := isAePeriodicOnIci_nat_mul hT₂.le hper j
      rw [isAePeriodicOnIci_iff, ae_restrict_iff' measurableSet_Ici] at hperj
      have hcongr :
          (∫ u in (0 : ℝ)..T₂, f (u + (j : ℝ) * T₂) * Real.sin (ω₀ * (u + (j : ℝ) * T₂))) =
          ∫ u in (0 : ℝ)..T₂,
            (Real.sin (2 * Real.pi * (j : ℝ) * (T₂ / (2 * Real.pi / ω₀))) *
                (f u * Real.cos (ω₀ * u)) +
              Real.cos (2 * Real.pi * (j : ℝ) * (T₂ / (2 * Real.pi / ω₀))) *
                (f u * Real.sin (ω₀ * u))) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hperj] with u hu hmem
        rw [uIoc_of_le hT₂.le] at hmem
        rw [hu hmem.1.le, mul_add, omega_mul_nat_mul_period hω₀ j, Real.sin_add]; ring
      rw [hcongr, intervalIntegral.integral_add ((mul_cos_int ω₀ hloc le_rfl hT₂.le).const_mul _)
          ((mul_sin_int ω₀ hloc le_rfl hT₂.le).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (mul_sin_int ω₀ hloc le_rfl hj) (mul_sin_int ω₀ hloc hj hj1),
      ih, hstep, Finset.sum_range_succ, Finset.sum_range_succ]; ring

/-- **Invertibility of multi-period Dirichlet rotation**: for `ω₀ > 0`, `T₂ > 0`, `j > 0`, and
`α = T₂ / (2π / ω₀)`, whenever `j * α ∉ ℤ`, both harmonic projections of `f` vanish on
`[0, j * T₂]` if and only if both harmonic projections vanish on `[0, T₂]`. -/
theorem integrals_nat_mul_eq_zero_iff {ω₀ T₂ : ℝ} {f : ℝ → ℝ} (hω₀ : 0 < ω₀) (hT₂ : 0 < T₂)
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b) (hper : IsAePeriodicOnIci f T₂)
    {j : ℕ} (hj : 0 < j) (hα : ∀ k : ℤ, (j : ℝ) * (T₂ / (2 * Real.pi / ω₀)) ≠ k) :
    ((∫ τ in (0 : ℝ)..((j : ℝ) * T₂), f τ * Real.cos (ω₀ * τ)) = 0 ∧
        (∫ τ in (0 : ℝ)..((j : ℝ) * T₂), f τ * Real.sin (ω₀ * τ)) = 0) ↔
      ((∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) = 0 ∧
        (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) = 0) := by
  rw [integral_cos_nat_mul_eq hω₀ hT₂ hloc hper j, integral_sin_nat_mul_eq hω₀ hT₂ hloc hper j]
  set α : ℝ := T₂ / (2 * Real.pi / ω₀)
  set A : ℝ := ∑ k ∈ Finset.range j, Real.cos (2 * Real.pi * (k : ℝ) * α)
  set B : ℝ := ∑ k ∈ Finset.range j, Real.sin (2 * Real.pi * (k : ℝ) * α)
  set C : ℝ := ∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)
  set S : ℝ := ∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hC, hS⟩ ↦ by simp [hC, hS]⟩
  have hα_not_int : ∀ k : ℤ, α ≠ k := fun k hk ↦ hα ((j : ℤ) * k) (by rw [hk]; push_cast; rfl)
  have hw : ∀ k : ℤ, 2 * Real.pi * α ≠ 2 * Real.pi * k := fun k hk ↦
    hα_not_int k (mul_left_cancel₀ Real.two_pi_pos.ne' hk)
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, j = r + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  set θ : ℝ := 2 * Real.pi * α * (r : ℝ) / 2
  set u : ℝ := Real.sin (Real.pi * (((r + 1 : ℕ) : ℝ) * α)) / Real.sin (Real.pi * α)
  have hA_eq : A = Real.cos θ * u := by
    rw [show A = ∑ k ∈ Finset.range (r + 1), Real.cos ((k : ℝ) * (2 * Real.pi * α)) from
        Finset.sum_congr rfl fun k _ ↦ by ring_nf,
      sum_range_cos_mul r hw, mul_div_assoc]
    congr 2; · congr 1; push_cast; ring
    · congr 1; ring
  have hB_eq : B = Real.sin θ * u := by
    rw [show B = ∑ k ∈ Finset.range (r + 1), Real.sin ((k : ℝ) * (2 * Real.pi * α)) from
        Finset.sum_congr rfl fun k _ ↦ by ring_nf,
      sum_range_sin_mul r hw, mul_div_assoc]
    congr 2; · congr 1; push_cast; ring
    · congr 1; ring
  have hsin_den : Real.sin (Real.pi * α) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
    exact hα_not_int k (mul_left_cancel₀ Real.pi_ne_zero (by linarith))
  have hsin_num : Real.sin (Real.pi * (((r + 1 : ℕ) : ℝ) * α)) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
    exact hα k (mul_left_cancel₀ Real.pi_ne_zero (by linarith))
  have hdet : A ^ 2 + B ^ 2 ≠ 0 := by
    rw [hA_eq, hB_eq,
      show (Real.cos θ * u) ^ 2 + (Real.sin θ * u) ^ 2 = u ^ 2 by
        linear_combination u ^ 2 * Real.sin_sq_add_cos_sq θ]
    exact pow_ne_zero 2 (div_ne_zero hsin_num hsin_den)
  exact ⟨(mul_eq_zero.mp (by linear_combination A * h1 + B * h2 : (A ^ 2 + B ^ 2) * C = 0)
      ).resolve_left hdet,
    (mul_eq_zero.mp (by linear_combination -B * h1 + A * h2 : (A ^ 2 + B ^ 2) * S = 0)
      ).resolve_left hdet⟩

/-! ### Section 2: Case 1 (irrational period ratio `α = T₂ / T₁ ∉ ℚ`) -/

private lemma abs_integral_mul_le {f g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hbd : ∀ τ ∈ Icc a b, |f τ| ≤ M) (hg : ∀ τ ∈ Icc a b, |g τ| ≤ 1) :
    |∫ τ in a..b, f τ * g τ| ≤ M * (b - a) := by
  have hbound : ∀ τ ∈ uIoc a b, ‖f τ * g τ‖ ≤ M := fun τ hτ ↦ by
    rw [uIoc_of_le hab] at hτ
    rw [Real.norm_eq_abs, abs_mul]
    simpa only [mul_one] using mul_le_mul (hbd τ ⟨hτ.1.le, hτ.2⟩) (hg τ ⟨hτ.1.le, hτ.2⟩)
      (abs_nonneg _) hM
  calc |∫ τ in a..b, f τ * g τ|
      = ‖∫ τ in a..b, f τ * g τ‖ := (Real.norm_eq_abs _).symm
    _ ≤ M * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = M * (b - a) := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]

/-- **Explicit uniform bound for irrational period ratios**: when `α = T₂ / (2π / ω₀)` is
irrational and `f` is a.e. `T₂`-periodic, locally integrable, and bounded by `M ≥ 0` on `[0, ∞)`,
`duhamelParticular ω₀ f` satisfies
`|duhamelParticular ω₀ f t| ≤ (2 * T₂ / ω₀) * M * (2 / |sin (π * α)| + 1)` for all `t ≥ 0`. -/
theorem mainTheorem_case1_bound {ω₀ T₂ M t : ℝ} {f : ℝ → ℝ} (hω₀ : 0 < ω₀) (hT₂ : 0 < T₂)
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b) (hper : IsAePeriodicOnIci f T₂)
    (hM : 0 ≤ M) (hbd : ∀ s : ℝ, 0 ≤ s → |f s| ≤ M)
    (hirr : Irrational (T₂ / (2 * Real.pi / ω₀))) (ht : 0 ≤ t) :
    |duhamelParticular ω₀ f t| ≤
      (2 * T₂ / ω₀) * M * (2 / |Real.sin (Real.pi * (T₂ / (2 * Real.pi / ω₀)))| + 1) := by
  set α : ℝ := T₂ / (2 * Real.pi / ω₀)
  have hα_not_int : ∀ k : ℤ, α ≠ k := fun k hk ↦ hirr ⟨k, by simpa using hk.symm⟩
  let n₂ : ℕ := ⌊t / T₂⌋₊
  have hn₂T : 0 ≤ (n₂ : ℝ) * T₂ := mul_nonneg (Nat.cast_nonneg n₂) hT₂.le
  have hle : (n₂ : ℝ) * T₂ ≤ t := by
    have := (le_div_iff₀ hT₂).mp (Nat.floor_le (div_nonneg ht hT₂.le)); linarith
  have hrem_lt : t - (n₂ : ℝ) * T₂ < T₂ := by
    have := (div_lt_iff₀ hT₂).mp (Nat.lt_floor_add_one (t / T₂)); linarith
  have hC_bd : |∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)| ≤ M * T₂ := by
    simpa only [sub_zero] using abs_integral_mul_le hT₂.le hM
      (fun τ hτ ↦ hbd τ hτ.1) (fun τ _ ↦ Real.abs_cos_le_one _)
  have hS_bd : |∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)| ≤ M * T₂ := by
    simpa only [sub_zero] using abs_integral_mul_le hT₂.le hM
      (fun τ hτ ↦ hbd τ hτ.1) (fun τ _ ↦ Real.abs_sin_le_one _)
  have hA_bd := abs_sum_range_cos_two_pi_mul_le n₂ hα_not_int
  have hB_bd := abs_sum_range_sin_two_pi_mul_le n₂ hα_not_int
  have hcomb {p q x y : ℝ} (hp : |p| ≤ 1 / |Real.sin (Real.pi * α)|)
      (hq : |q| ≤ 1 / |Real.sin (Real.pi * α)|) (hx : |x| ≤ M * T₂) (hy : |y| ≤ M * T₂) :
      |p * x| + |q * y| ≤ (2 / |Real.sin (Real.pi * α)|) * (M * T₂) := by
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hp hx (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hq hy (abs_nonneg _) (by positivity)
    calc _ ≤ 1 / |Real.sin (Real.pi * α)| * (M * T₂) +
          1 / |Real.sin (Real.pi * α)| * (M * T₂) := by linarith
      _ = 2 / |Real.sin (Real.pi * α)| * (M * T₂) := by ring
  have hcos_t : |∫ τ in (0 : ℝ)..t, f τ * Real.cos (ω₀ * τ)| ≤
      M * T₂ * (2 / |Real.sin (Real.pi * α)| + 1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (mul_cos_int ω₀ hloc le_rfl hn₂T) (mul_cos_int ω₀ hloc hn₂T ht)]
    have hfull : |∫ τ in (0 : ℝ)..((n₂ : ℝ) * T₂), f τ * Real.cos (ω₀ * τ)| ≤
        (2 / |Real.sin (Real.pi * α)|) * (M * T₂) := by
      rw [integral_cos_nat_mul_eq hω₀ hT₂ hloc hper n₂]
      exact (abs_sub _ _).trans (hcomb hA_bd hB_bd hC_bd hS_bd)
    have hrem : |∫ τ in ((n₂ : ℝ) * T₂)..t, f τ * Real.cos (ω₀ * τ)| ≤ M * T₂ :=
      (abs_integral_mul_le hle hM (fun τ hτ ↦ hbd τ (hn₂T.trans hτ.1))
        (fun τ _ ↦ Real.abs_cos_le_one _)).trans (mul_le_mul_of_nonneg_left hrem_lt.le hM)
    linarith [abs_add_le (∫ τ in (0 : ℝ)..((n₂ : ℝ) * T₂), f τ * Real.cos (ω₀ * τ))
      (∫ τ in ((n₂ : ℝ) * T₂)..t, f τ * Real.cos (ω₀ * τ))]
  have hsin_t : |∫ τ in (0 : ℝ)..t, f τ * Real.sin (ω₀ * τ)| ≤
      M * T₂ * (2 / |Real.sin (Real.pi * α)| + 1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (mul_sin_int ω₀ hloc le_rfl hn₂T) (mul_sin_int ω₀ hloc hn₂T ht)]
    have hfull : |∫ τ in (0 : ℝ)..((n₂ : ℝ) * T₂), f τ * Real.sin (ω₀ * τ)| ≤
        (2 / |Real.sin (Real.pi * α)|) * (M * T₂) := by
      rw [integral_sin_nat_mul_eq hω₀ hT₂ hloc hper n₂]
      exact (abs_add_le _ _).trans (hcomb hB_bd hA_bd hC_bd hS_bd)
    have hrem : |∫ τ in ((n₂ : ℝ) * T₂)..t, f τ * Real.sin (ω₀ * τ)| ≤ M * T₂ :=
      (abs_integral_mul_le hle hM (fun τ hτ ↦ hbd τ (hn₂T.trans hτ.1))
        (fun τ _ ↦ Real.abs_sin_le_one _)).trans (mul_le_mul_of_nonneg_left hrem_lt.le hM)
    linarith [abs_add_le (∫ τ in (0 : ℝ)..((n₂ : ℝ) * T₂), f τ * Real.sin (ω₀ * τ))
      (∫ τ in ((n₂ : ℝ) * T₂)..t, f τ * Real.sin (ω₀ * τ))]
  rw [duhamelParticular_def, integral_cos_comm, integral_sin_comm]
  have htri := abs_sub
    (Real.sin (ω₀ * t) / ω₀ * (∫ τ in (0 : ℝ)..t, f τ * Real.cos (ω₀ * τ)))
    (Real.cos (ω₀ * t) / ω₀ * (∫ τ in (0 : ℝ)..t, f τ * Real.sin (ω₀ * τ)))
  rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hω₀] at htri
  have hterm1 := mul_le_mul (div_le_div_of_nonneg_right (Real.abs_sin_le_one (ω₀ * t)) hω₀.le)
    hcos_t (abs_nonneg _) (by positivity)
  have hterm2 := mul_le_mul (div_le_div_of_nonneg_right (Real.abs_cos_le_one (ω₀ * t)) hω₀.le)
    hsin_t (abs_nonneg _) (by positivity)
  calc _ ≤ (1 / ω₀) * (M * T₂ * (2 / |Real.sin (Real.pi * α)| + 1)) +
          (1 / ω₀) * (M * T₂ * (2 / |Real.sin (Real.pi * α)| + 1)) := by linarith
    _ = (2 * T₂ / ω₀) * M * (2 / |Real.sin (Real.pi * α)| + 1) := by ring

/-- **Boundedness and non-resonance for irrational period ratios**: when `α = T₂ / (2π / ω₀)`
is irrational and `f` is a.e. `T₂`-periodic, locally integrable, and bounded on `[0, ∞)`,
`duhamelParticular ω₀ f` is uniformly bounded on `[0, ∞)` and therefore not resonant. -/
theorem mainTheorem_case1_bdd {ω₀ T₂ : ℝ} {f : ℝ → ℝ} (hω₀ : 0 < ω₀) (hT₂ : 0 < T₂)
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b) (hper : IsAePeriodicOnIci f T₂)
    (hbd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |f t| ≤ M)
    (hirr : Irrational (T₂ / (2 * Real.pi / ω₀))) :
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → |duhamelParticular ω₀ f t| ≤ B) ∧
      ¬ IsResonantOnIci (duhamelParticular ω₀ f) := by
  obtain ⟨M, hM⟩ := hbd
  have hB : ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → |duhamelParticular ω₀ f t| ≤ B :=
    ⟨(2 * T₂ / ω₀) * M * (2 / |Real.sin (Real.pi * (T₂ / (2 * Real.pi / ω₀)))| + 1),
      fun t ht ↦ mainTheorem_case1_bound hω₀ hT₂ hloc hper
        ((abs_nonneg (f 0)).trans (hM 0 le_rfl)) hM hirr ht⟩
  exact ⟨hB, fun hres ↦ isResonantOnIci_iff_not_bdd.mp hres hB⟩

/-- **Exact periodicity dichotomy for irrational period ratios**: when `α = T₂ / (2π / ω₀)` is
irrational and `f` is piecewise continuous with a.e. minimal period `T₂`, `duhamelParticular ω₀ f`
is positively periodic on `[0, ∞)` if and only if both harmonic projections of `f` on `[0, T₂]`
vanish. -/
theorem mainTheorem_case1_isPosPeriodicOnIci_iff {ω₀ T₂ : ℝ} {f : ℝ → ℝ} (hω₀ : 0 < ω₀)
    (hf : IsPiecewiseContinuousOnIci f) (hmin : HasAeMinimalPeriodOnIci f T₂)
    (hirr : Irrational (T₂ / (2 * Real.pi / ω₀))) :
    IsPosPeriodicOnIci (duhamelParticular ω₀ f) ↔
      (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) = 0 ∧
        (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) = 0 := by
  obtain ⟨hT₂, hper_pt, -⟩ := hasAeMinimalPeriodOnIci_iff.mp hmin
  have hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b :=
    fun b hb ↦ hf.intervalIntegrable b hb
  have hper := hper_pt.isAePeriodicOnIci
  rw [isPosPeriodicOnIci_iff]
  refine ⟨fun ⟨T, hT, hperx⟩ ↦ ?_, fun horth ↦ ⟨T₂, hT₂,
    (isPeriodicOnIci_duhamelParticular_iff_integrals_zero hω₀ hT₂ hloc hper).mpr horth⟩⟩
  obtain ⟨j, hj, rfl⟩ := hmin.exists_pos_nat_mul_eq hT
    (isAePeriodicOnIci_of_isPeriodicOnIci_duhamelParticular hω₀ hT hf hperx)
  have hzero_j := (isPeriodicOnIci_duhamelParticular_iff_integrals_zero hω₀ hT hloc
    (isAePeriodicOnIci_nat_mul hT₂.le hper j)).mp hperx
  have hjα : ∀ k : ℤ, (j : ℝ) * (T₂ / (2 * Real.pi / ω₀)) ≠ k := fun k hk ↦ hirr ⟨(k : ℚ) / j, by
    have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
    push_cast; rw [div_eq_iff hjR]; linarith⟩
  exact (integrals_nat_mul_eq_zero_iff hω₀ hT₂ hloc hper hj hjα).mp hzero_j

/-- **Non-periodicity for non-orthogonal irrational-ratio forcing**: when `α = T₂ / (2π / ω₀)`
is irrational, `f` is piecewise continuous with a.e. minimal period `T₂`, and at least one
harmonic projection of `f` on `[0, T₂]` is nonzero, `duhamelParticular ω₀ f` is bounded on
`[0, ∞)` and not positively periodic on `[0, ∞)`. -/
theorem mainTheorem_case1_not_isPosPeriodicOnIci {ω₀ T₂ : ℝ} {f : ℝ → ℝ} (hω₀ : 0 < ω₀)
    (hf : IsPiecewiseContinuousOnIci f) (hmin : HasAeMinimalPeriodOnIci f T₂)
    (hirr : Irrational (T₂ / (2 * Real.pi / ω₀)))
    (hne : (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) ≠ 0 ∨
      (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) ≠ 0) :
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → |duhamelParticular ω₀ f t| ≤ B) ∧
      ¬ IsPosPeriodicOnIci (duhamelParticular ω₀ f) := by
  obtain ⟨hT₂, hper_pt, -⟩ := hasAeMinimalPeriodOnIci_iff.mp hmin
  obtain ⟨M, -, hM⟩ := hf.bounded_on_Ici_of_isPeriodicOnIci hT₂ hper_pt
  refine ⟨(mainTheorem_case1_bdd hω₀ hT₂ (fun b hb ↦ hf.intervalIntegrable b hb)
      hper_pt.isAePeriodicOnIci ⟨M, hM⟩ hirr).1, ?_⟩
  rw [mainTheorem_case1_isPosPeriodicOnIci_iff hω₀ hf hmin hirr]
  rintro ⟨hC, hS⟩; exact hne.elim (fun h ↦ h hC) (fun h ↦ h hS)

private lemma hasMinimalPeriodOnIci_duhamelParticular_of_orth {ω₀ T₂ : ℝ} {f : ℝ → ℝ}
    (hω₀ : 0 < ω₀) (hf : IsPiecewiseContinuousOnIci f) (hmin : HasAeMinimalPeriodOnIci f T₂)
    (hcos : (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) = 0)
    (hsin : (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) = 0) :
    HasMinimalPeriodOnIci (duhamelParticular ω₀ f) T₂ := by
  obtain ⟨hT₂, hper_pt, hlt⟩ := hasAeMinimalPeriodOnIci_iff.mp hmin
  have hperx := (isPeriodicOnIci_duhamelParticular_iff_integrals_zero hω₀ hT₂
    (fun b hb ↦ hf.intervalIntegrable b hb) hper_pt.isAePeriodicOnIci).mpr ⟨hcos, hsin⟩
  exact hasMinimalPeriodOnIci_iff.mpr ⟨hT₂, hperx, fun S hS₀ hST hperS ↦
    hlt S hS₀ hST (isAePeriodicOnIci_of_isPeriodicOnIci_duhamelParticular hω₀ hS₀ hf hperS)⟩

/-- **Orthogonal periodicity with minimal period `T₂`**: when `f` is piecewise continuous with
a.e. minimal period `T₂` and both harmonic projections of `f` on `[0, T₂]` vanish,
`duhamelParticular ω₀ f` has minimal period `T₂` on `[0, ∞)` (regardless of whether `α` is
irrational). -/
theorem mainTheorem_case1_hasMinimalPeriodOnIci_of_orth {ω₀ T₂ : ℝ} {f : ℝ → ℝ} (hω₀ : 0 < ω₀)
    (hf : IsPiecewiseContinuousOnIci f) (hmin : HasAeMinimalPeriodOnIci f T₂)
    (hcos : (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) = 0)
    (hsin : (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) = 0) :
    HasMinimalPeriodOnIci (duhamelParticular ω₀ f) T₂ :=
  hasMinimalPeriodOnIci_duhamelParticular_of_orth hω₀ hf hmin hcos hsin

private lemma hasMinimalPeriod_two_cos_comb {a c₁ c₂ : ℝ} (ha : 0 < a) (hc₁ : c₁ < 0)
    (hc₂ : 0 < c₂) :
    HasMinimalPeriod (fun t : ℝ ↦ c₁ * Real.cos (a * t) + c₂ * Real.cos (2 * a * t))
      (2 * Real.pi / a) := by
  refine hasMinimalPeriod_iff.mpr
    ⟨div_pos Real.two_pi_pos ha, fun t ↦ ?_, fun S hS₀ hST hper ↦ ?_⟩
  · dsimp only
    rw [show a * (t + 2 * Real.pi / a) = a * t + 2 * Real.pi by field_simp [ha.ne'],
      show 2 * a * (t + 2 * Real.pi / a) = 2 * a * t + (2 : ℕ) * (2 * Real.pi) by
        push_cast; field_simp [ha.ne'],
      Real.cos_add_two_pi, Real.cos_add_nat_mul_two_pi]
  · have hev := hper (Real.pi / a); dsimp only at hev
    rw [mul_div_cancel₀ _ ha.ne', show 2 * a * (Real.pi / a) = 2 * Real.pi by field_simp [ha.ne'],
      Real.cos_pi, Real.cos_two_pi] at hev
    have hb1 : c₁ * Real.cos (a * (Real.pi / a + S)) ≤ -c₁ := by
      nlinarith [Real.neg_one_le_cos (a * (Real.pi / a + S))]
    have hb2 : c₂ * Real.cos (2 * a * (Real.pi / a + S)) ≤ c₂ := by
      nlinarith [Real.cos_le_one (2 * a * (Real.pi / a + S))]
    have hcos_neg : Real.cos (a * (Real.pi / a + S)) = -1 := by nlinarith
    rw [show a * (Real.pi / a + S) = a * S + Real.pi by field_simp [ha.ne']; ring,
      Real.cos_add_pi] at hcos_neg
    have haS_lt : a * S < 2 * Real.pi := (lt_div_iff₀' ha).mp hST
    have haS_pos : 0 < a * S := mul_pos ha hS₀
    have haS0 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_pi_pos]) haS_lt).mp
      (by linarith : Real.cos (a * S) = 1)
    linarith

private lemma hasMinimalPeriod_cos_sub_cos_two {a : ℝ} (ha : 0 < a) :
    HasMinimalPeriod (fun t : ℝ ↦ Real.cos (a * t) - Real.cos (2 * a * t)) (2 * Real.pi / a) := by
  obtain ⟨hT, hper, hmin⟩ := hasMinimalPeriod_iff.mp
    (hasMinimalPeriod_two_cos_comb ha (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
  refine hasMinimalPeriod_iff.mpr ⟨hT, fun t ↦ by linarith [hper t], fun S hS₀ hST hperS ↦ ?_⟩
  exact hmin S hS₀ hST fun t ↦ by dsimp only; linarith [hperS t]

private lemma duhamelParticular_two_cos_forcing (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    duhamelParticular 1
        (fun τ : ℝ ↦ (1 - a ^ 2) * Real.cos (a * τ) + (4 * a ^ 2 - 1) * Real.cos (2 * a * τ)) t =
      Real.cos (a * t) - Real.cos (2 * a * t) := by
  let f : ℝ → ℝ :=
    fun τ ↦ (1 - a ^ 2) * Real.cos (a * τ) + (4 * a ^ 2 - 1) * Real.cos (2 * a * τ)
  let y : ℝ → ℝ := fun τ ↦ Real.cos (a * τ) - Real.cos (2 * a * τ)
  let v : ℝ → ℝ := fun τ ↦ -a * Real.sin (a * τ) + 2 * a * Real.sin (2 * a * τ)
  have hy0 : y 0 = 0 := by simp [y]
  have hd1 (s : ℝ) : HasDerivAt y (v s) s := by
    convert ((hasDerivAt_const_mul a (x := s)).cos).fun_sub
      ((hasDerivAt_const_mul (2 * a) (x := s)).cos) using 1; dsimp only [v]; ring
  have hd2 (s : ℝ) : HasDerivAt v (f s - 1 ^ 2 * y s) s := by
    convert (((hasDerivAt_const_mul a (x := s)).sin).const_mul (-a)).fun_add
      (((hasDerivAt_const_mul (2 * a) (x := s)).sin).const_mul (2 * a)) using 1
    dsimp only [f, y]; ring
  have hy_ode (s : ℝ) (hs : 0 ≤ s) :
      derivWithin y (Ici 0) s = 0 + ∫ τ in (0 : ℝ)..s, (f τ - 1 ^ 2 * y τ) := by
    rw [(hd1 s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s hs), zero_add,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd2 τ)
        ((by fun_prop : Continuous fun τ ↦ f τ - 1 ^ 2 * y τ).intervalIntegrable _ _)]
    simp [v]
  have heq := eq_duhamelOscillator_of_mild_ode one_ne_zero
    (fun s _ ↦ (by fun_prop : Continuous f).intervalIntegrable 0 s)
    (by fun_prop : ContDiff ℝ 1 y).contDiffOn hy0 hy_ode ht
  rwa [duhamelOscillator_zero_ic, eq_comm] at heq

private lemma hasMinimalPeriodOnIci_congr {f g : ℝ → ℝ} {T : ℝ}
    (hfg : ∀ t : ℝ, 0 ≤ t → f t = g t) (hf : HasMinimalPeriodOnIci f T) :
    HasMinimalPeriodOnIci g T := by
  obtain ⟨hT, hper, hmin⟩ := hasMinimalPeriodOnIci_iff.mp hf
  exact hasMinimalPeriodOnIci_iff.mpr ⟨hT, hper.congr hT.le hfg, fun S hS₀ hST hperS ↦
    hmin S hS₀ hST (hperS.congr hS₀.le fun t ht ↦ (hfg t ht).symm)⟩

/-- Smooth `2`-periodic counterexample forcing `f(t) = (1 - π²) cos(π t) + (4π² - 1) cos(2π t)`
with irrational period ratio `α = 1 / π` for `ω₀ = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def case1CounterexampleForcing (t : ℝ) : ℝ :=
  (1 - Real.pi ^ 2) * Real.cos (Real.pi * t) + (4 * Real.pi ^ 2 - 1) * Real.cos (2 * Real.pi * t)

/-- Definitional unfolding lemma for `case1CounterexampleForcing`. -/
lemma case1CounterexampleForcing_def (t : ℝ) :
    case1CounterexampleForcing t =
      (1 - Real.pi ^ 2) * Real.cos (Real.pi * t) +
        (4 * Real.pi ^ 2 - 1) * Real.cos (2 * Real.pi * t) := by
  unfold case1CounterexampleForcing; rfl

/-- `case1CounterexampleForcing` is globally continuous on `ℝ`. -/
theorem continuous_case1CounterexampleForcing : Continuous case1CounterexampleForcing := by
  rw [funext case1CounterexampleForcing_def]; fun_prop

/-- `case1CounterexampleForcing` has minimal positive period `2` on `ℝ`. -/
theorem hasMinimalPeriod_case1CounterexampleForcing :
    HasMinimalPeriod case1CounterexampleForcing 2 := by
  rw [funext case1CounterexampleForcing_def]
  have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  simpa [div_self Real.pi_ne_zero] using
    hasMinimalPeriod_two_cos_comb Real.pi_pos (by nlinarith) (by nlinarith)

/-- Exact closed-form solution `x(t) = cos(π t) - cos(2π t)` for `case1CounterexampleForcing` with
`ω₀ = 1` and zero initial data. -/
theorem duhamelParticular_case1CounterexampleForcing {t : ℝ} (ht : 0 ≤ t) :
    duhamelParticular 1 case1CounterexampleForcing t =
      Real.cos (Real.pi * t) - Real.cos (2 * Real.pi * t) := by
  rw [funext case1CounterexampleForcing_def]
  exact duhamelParticular_two_cos_forcing Real.pi ht

/-- **Counterexample to unguarded non-periodicity under irrational period ratio**:
`case1CounterexampleForcing` satisfies all standing hypotheses (piecewise right-continuous,
bounded on `[0, ∞)`, minimal period `2`, irrational period ratio `2 / (2π / 1) = 1 / π`), yet
`duhamelParticular 1 case1CounterexampleForcing` has minimal period `2` on `[0, ∞)` and is
therefore positively periodic on `[0, ∞)`. -/
theorem counterexample_mainTheorem_case1 :
    IsPiecewiseRightContinuousOnIci case1CounterexampleForcing ∧
      (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |case1CounterexampleForcing t| ≤ M) ∧
      HasMinimalPeriodOnIci case1CounterexampleForcing 2 ∧
      Irrational (2 / (2 * Real.pi / 1)) ∧
      HasMinimalPeriodOnIci (duhamelParticular 1 case1CounterexampleForcing) 2 ∧
      IsPosPeriodicOnIci (duhamelParticular 1 case1CounterexampleForcing) := by
  have hrc := isPiecewiseRightContinuousOnIci_of_continuous continuous_case1CounterexampleForcing
  have hmin_f := hasMinimalPeriod_case1CounterexampleForcing.hasMinimalPeriodOnIci
  obtain ⟨M, -, hM⟩ := hrc.isPiecewiseContinuousOnIci.bounded_on_Ici_of_isPeriodicOnIci
    hmin_f.pos hmin_f.isPeriodicOnIci
  have hirr : Irrational (2 / (2 * Real.pi / 1)) := by
    rw [show (2 : ℝ) / (2 * Real.pi / 1) = Real.pi⁻¹ by field_simp [Real.pi_ne_zero]]
    exact irrational_pi.inv
  have hmin_x : HasMinimalPeriodOnIci (duhamelParticular 1 case1CounterexampleForcing) 2 :=
    hasMinimalPeriodOnIci_congr
      (fun t ht ↦ (duhamelParticular_case1CounterexampleForcing ht).symm)
      (by simpa [div_self Real.pi_ne_zero] using
        (hasMinimalPeriod_cos_sub_cos_two Real.pi_pos).hasMinimalPeriodOnIci)
  exact ⟨hrc, ⟨M, hM⟩, hmin_f, hirr, hmin_x,
    hmin_x.isPeriodicOnIci.isPosPeriodicOnIci hmin_x.pos⟩

/-! ### Section 3: Case 2 (rational non-integer period ratio `α = m / n ∈ ℚ₊ \ ℕ`) -/

private lemma period_pos_of_rat_ratio {ω₀ T₂ : ℝ} {m n : ℕ} (hω₀ : 0 < ω₀) (hm : 0 < m)
    (hn : 0 < n) (hα : T₂ / (2 * Real.pi / ω₀) = (m : ℝ) / (n : ℝ)) : 0 < T₂ := by
  have hT₁ : 0 < 2 * Real.pi / ω₀ := div_pos Real.two_pi_pos hω₀
  rw [(div_eq_iff hT₁.ne').mp hα]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

/-- **Boundedness and `n * T₂`-periodicity for rational non-integer period ratio**: when
`α = m / n ∈ ℚ₊ \ ℕ` in lowest terms (`m > 0`, `n ≥ 2`, `Nat.Coprime m n`) and `f` is piecewise
continuous and a.e. `T₂`-periodic on `[0, ∞)`, `duhamelParticular ω₀ f` is uniformly bounded and
`n * T₂`-periodic on `[0, ∞)`. -/
theorem mainTheorem_case2 {ω₀ T₂ : ℝ} {f : ℝ → ℝ} {m n : ℕ} (hω₀ : 0 < ω₀)
    (hf : IsPiecewiseContinuousOnIci f) (hper : IsAePeriodicOnIci f T₂)
    (hm : 0 < m) (hn : 2 ≤ n) (hcop : Nat.Coprime m n)
    (hα : T₂ / (2 * Real.pi / ω₀) = (m : ℝ) / (n : ℝ)) :
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → |duhamelParticular ω₀ f t| ≤ B) ∧
      IsPeriodicOnIci (duhamelParticular ω₀ f) ((n : ℝ) * T₂) := by
  have hn_pos : 0 < n := by omega
  have hT₂ : 0 < T₂ := period_pos_of_rat_ratio hω₀ hm hn_pos hα
  have hT₃ : 0 < (n : ℝ) * T₂ := mul_pos (by exact_mod_cast hn_pos) hT₂
  have hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b :=
    fun b hb ↦ hf.intervalIntegrable b hb
  have hsum_cos :
      (∑ k ∈ Finset.range n,
        Real.cos (2 * Real.pi * (k : ℝ) * (T₂ / (2 * Real.pi / ω₀)))) = 0 := by
    rw [hα, show (∑ k ∈ Finset.range n, Real.cos (2 * Real.pi * (k : ℝ) * ((m : ℝ) / (n : ℝ)))) =
      ∑ k ∈ Finset.range n, Real.cos (2 * Real.pi * ((m : ℝ) / (n : ℝ)) * (k : ℝ)) from
        Finset.sum_congr rfl fun k _ ↦ by ring_nf]
    exact sum_range_cos_two_pi_div_mul_eq_zero_of_coprime hn hcop
  have hsum_sin :
      (∑ k ∈ Finset.range n,
        Real.sin (2 * Real.pi * (k : ℝ) * (T₂ / (2 * Real.pi / ω₀)))) = 0 := by
    rw [hα, show (∑ k ∈ Finset.range n, Real.sin (2 * Real.pi * (k : ℝ) * ((m : ℝ) / (n : ℝ)))) =
      ∑ k ∈ Finset.range n, Real.sin (2 * Real.pi * ((m : ℝ) / (n : ℝ)) * (k : ℝ)) from
        Finset.sum_congr rfl fun k _ ↦ by ring_nf]
    exact sum_range_sin_two_pi_div_mul_eq_zero_of_coprime hn hcop
  have hperx : IsPeriodicOnIci (duhamelParticular ω₀ f) ((n : ℝ) * T₂) :=
    (isPeriodicOnIci_duhamelParticular_iff_integrals_zero hω₀ hT₃ hloc
      (isAePeriodicOnIci_nat_mul hT₂.le hper n)).mpr
      ⟨by rw [integral_cos_nat_mul_eq hω₀ hT₂ hloc hper n, hsum_cos, hsum_sin]; ring,
        by rw [integral_sin_nat_mul_eq hω₀ hT₂ hloc hper n, hsum_cos, hsum_sin]; ring⟩
  obtain ⟨B, -, hB⟩ :=
    (isPiecewiseRightContinuousOnIci_of_continuousOn
      (contDiffOn_one_duhamelParticular_Ici hω₀.ne' hloc).continuousOn).isPiecewiseContinuousOnIci
      |>.bounded_on_Ici_of_isPeriodicOnIci hT₃ hperx
  exact ⟨⟨B, hB⟩, hperx⟩

/-- **Sharp minimality of `T₃ = n * T₂` for rational non-integer period ratio**: when
`α = m / n ∈ ℚ₊ \ ℕ` in lowest terms, `f` has a.e. minimal period `T₂`, and at least one
harmonic projection of `f` on `[0, T₂]` is nonzero, `duhamelParticular ω₀ f` has minimal period
`n * T₂` on `[0, ∞)`. -/
theorem mainTheorem_case2_hasMinimalPeriodOnIci_T3 {ω₀ T₂ : ℝ} {f : ℝ → ℝ} {m n : ℕ}
    (hω₀ : 0 < ω₀) (hf : IsPiecewiseContinuousOnIci f) (hmin : HasAeMinimalPeriodOnIci f T₂)
    (hm : 0 < m) (hn : 2 ≤ n) (hcop : Nat.Coprime m n)
    (hα : T₂ / (2 * Real.pi / ω₀) = (m : ℝ) / (n : ℝ))
    (hne : (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) ≠ 0 ∨
      (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) ≠ 0) :
    HasMinimalPeriodOnIci (duhamelParticular ω₀ f) ((n : ℝ) * T₂) := by
  have hn_pos : 0 < n := by omega
  have hT₂ : 0 < T₂ := period_pos_of_rat_ratio hω₀ hm hn_pos hα
  have hT₃ : 0 < (n : ℝ) * T₂ := mul_pos (by exact_mod_cast hn_pos) hT₂
  obtain ⟨-, hper_pt, -⟩ := hasAeMinimalPeriodOnIci_iff.mp hmin
  have hper := hper_pt.isAePeriodicOnIci
  have hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b :=
    fun b hb ↦ hf.intervalIntegrable b hb
  refine hasMinimalPeriodOnIci_iff.mpr ⟨hT₃, (mainTheorem_case2 hω₀ hf hper hm hn hcop hα).2,
    fun S hS₀ hST hperS ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := hmin.exists_pos_nat_mul_eq hS₀
    (isAePeriodicOnIci_of_isPeriodicOnIci_duhamelParticular hω₀ hS₀ hf hperS)
  have hj_lt_n : j < n := by exact_mod_cast lt_of_mul_lt_mul_right hST hT₂.le
  have hjα : ∀ k : ℤ, (j : ℝ) * (T₂ / (2 * Real.pi / ω₀)) ≠ k := fun k hk ↦ by
    rw [hα] at hk
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hjm : (j : ℝ) * (m : ℝ) = (k : ℝ) * (n : ℝ) := (div_eq_iff hnR.ne').mp
      (by linarith [mul_div_assoc (j : ℝ) (m : ℝ) (n : ℝ)])
    have hk_nn : 0 ≤ k := by
      exact_mod_cast nonneg_of_mul_nonneg_left (hjm ▸ by positivity : (0 : ℝ) ≤ (k : ℝ) * n) hnR
    lift k to ℕ using hk_nn
    have hnat : j * m = n * k := by exact_mod_cast (hjm.trans (mul_comm _ _))
    exact absurd (Nat.le_of_dvd hj (hcop.symm.dvd_of_dvd_mul_right ⟨k, hnat⟩)) (by omega)
  have hzero_j := (isPeriodicOnIci_duhamelParticular_iff_integrals_zero hω₀ hS₀ hloc
    (isAePeriodicOnIci_nat_mul hT₂.le hper j)).mp hperS
  obtain ⟨hC, hS⟩ := (integrals_nat_mul_eq_zero_iff hω₀ hT₂ hloc hper hj hjα).mp hzero_j
  exact hne.elim (fun h ↦ h hC) (fun h ↦ h hS)

/-- **Minimal period `T₂ < n * T₂` for orthogonal forcing**: when `f` is piecewise continuous with
a.e. minimal period `T₂`, `n ≥ 2`, and both harmonic projections of `f` on `[0, T₂]` vanish,
`duhamelParticular ω₀ f` has minimal period `T₂` rather than `n * T₂`. -/
theorem mainTheorem_case2_hasMinimalPeriodOnIci_T2 {ω₀ T₂ : ℝ} {f : ℝ → ℝ} {n : ℕ}
    (hω₀ : 0 < ω₀) (hf : IsPiecewiseContinuousOnIci f) (hmin : HasAeMinimalPeriodOnIci f T₂)
    (hn : 2 ≤ n) (hcos : (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) = 0)
    (hsin : (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) = 0) :
    HasMinimalPeriodOnIci (duhamelParticular ω₀ f) T₂ ∧
      ¬ HasMinimalPeriodOnIci (duhamelParticular ω₀ f) ((n : ℝ) * T₂) := by
  have hmin_x := hasMinimalPeriodOnIci_duhamelParticular_of_orth hω₀ hf hmin hcos hsin
  refine ⟨hmin_x, fun hmin_n ↦ ?_⟩
  have hEq := hmin_x.unique hmin_n
  have hn1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [hmin_x.pos]

/-- Smooth `π`-periodic counterexample forcing `f(t) = -3 cos(2t) + 15 cos(4t)` with rational
period ratio `α = 1 / 2` for `ω₀ = 1` (`T₃ = 2π`). -/
@[nolint defsWithUnderscore]
noncomputable def case2CounterexampleForcing (t : ℝ) : ℝ :=
  -3 * Real.cos (2 * t) + 15 * Real.cos (4 * t)

/-- Definitional unfolding lemma for `case2CounterexampleForcing`. -/
lemma case2CounterexampleForcing_def (t : ℝ) :
    case2CounterexampleForcing t = -3 * Real.cos (2 * t) + 15 * Real.cos (4 * t) := by
  unfold case2CounterexampleForcing; rfl

/-- `case2CounterexampleForcing` is globally continuous on `ℝ`. -/
theorem continuous_case2CounterexampleForcing : Continuous case2CounterexampleForcing := by
  rw [funext case2CounterexampleForcing_def]; fun_prop

/-- `case2CounterexampleForcing` has minimal positive period `π` on `ℝ`. -/
theorem hasMinimalPeriod_case2CounterexampleForcing :
    HasMinimalPeriod case2CounterexampleForcing Real.pi := by
  have heq : case2CounterexampleForcing =
      fun t ↦ (-3 : ℝ) * Real.cos (2 * t) + 15 * Real.cos (2 * 2 * t) :=
    funext fun t ↦ by rw [case2CounterexampleForcing_def]; ring_nf
  rw [heq]
  simpa using hasMinimalPeriod_two_cos_comb (c₁ := -3) (c₂ := 15)
    (by norm_num : (0 : ℝ) < 2) (by norm_num) (by norm_num)

/-- Exact closed-form solution `x(t) = cos(2t) - cos(4t)` for `case2CounterexampleForcing` with
`ω₀ = 1` and zero initial data. -/
theorem duhamelParticular_case2CounterexampleForcing {t : ℝ} (ht : 0 ≤ t) :
    duhamelParticular 1 case2CounterexampleForcing t = Real.cos (2 * t) - Real.cos (4 * t) := by
  have heq : case2CounterexampleForcing =
      fun τ ↦ (1 - (2 : ℝ) ^ 2) * Real.cos (2 * τ) +
        (4 * (2 : ℝ) ^ 2 - 1) * Real.cos (2 * 2 * τ) :=
    funext fun τ ↦ by rw [case2CounterexampleForcing_def]; norm_num
  rw [heq]
  simpa [show (2 : ℝ) * 2 * t = 4 * t by ring] using duhamelParticular_two_cos_forcing 2 ht

/-- **Counterexample to unguarded minimality of `n * T₂` for rational non-integer period
ratio**: `case2CounterexampleForcing` satisfies all standing hypotheses (piecewise
right-continuous, bounded on `[0, ∞)`, minimal period `T₂ = π`, ratio `π / (2π / 1) = 1 / 2`),
yet `duhamelParticular 1 case2CounterexampleForcing` has minimal period `π` rather than `2π`. -/
theorem counterexample_mainTheorem_case2_minimality :
    IsPiecewiseRightContinuousOnIci case2CounterexampleForcing ∧
      (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |case2CounterexampleForcing t| ≤ M) ∧
      HasMinimalPeriodOnIci case2CounterexampleForcing Real.pi ∧
      Real.pi / (2 * Real.pi / 1) = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ∧
      HasMinimalPeriodOnIci (duhamelParticular 1 case2CounterexampleForcing) Real.pi ∧
      ¬ HasMinimalPeriodOnIci (duhamelParticular 1 case2CounterexampleForcing) (2 * Real.pi) := by
  have hrc := isPiecewiseRightContinuousOnIci_of_continuous continuous_case2CounterexampleForcing
  have hmin_f := hasMinimalPeriod_case2CounterexampleForcing.hasMinimalPeriodOnIci
  obtain ⟨M, -, hM⟩ := hrc.isPiecewiseContinuousOnIci.bounded_on_Ici_of_isPeriodicOnIci
    hmin_f.pos hmin_f.isPeriodicOnIci
  have hα : Real.pi / (2 * Real.pi / 1) = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by
    push_cast; field_simp [Real.pi_ne_zero]
  have hmin_x : HasMinimalPeriodOnIci (duhamelParticular 1 case2CounterexampleForcing) Real.pi :=
    hasMinimalPeriodOnIci_congr
      (fun t ht ↦ (duhamelParticular_case2CounterexampleForcing ht).symm)
      (by
        have h :=
          (hasMinimalPeriod_cos_sub_cos_two (by norm_num : (0 : ℝ) < 2)).hasMinimalPeriodOnIci
        simpa [show ∀ t : ℝ, (2 : ℝ) * 2 * t = 4 * t from fun t ↦ by ring] using h)
  refine ⟨hrc, ⟨M, hM⟩, hmin_f, hα, hmin_x, fun hmin2 ↦ ?_⟩
  linarith [hmin_x.unique hmin2, Real.pi_pos]

/-! ### Section 4: Case 3 (integer period ratio `α = m ∈ ℕ₊`, orthogonal projections) -/

/-- **Boundedness and minimal `T₂`-periodicity for orthogonal integer-ratio forcing**: when
`α = T₂ / (2π / ω₀) = m ∈ ℕ₊`, `f` is piecewise continuous with a.e. minimal period `T₂`, and both
harmonic projections of `f` on `[0, T₂]` vanish, `duhamelParticular ω₀ f` is uniformly bounded and
has minimal period `T₂` on `[0, ∞)`. -/
theorem mainTheorem_case3 {ω₀ T₂ : ℝ} {f : ℝ → ℝ} {m : ℕ} (hω₀ : 0 < ω₀)
    (hf : IsPiecewiseContinuousOnIci f) (hmin : HasAeMinimalPeriodOnIci f T₂)
    (hm : 0 < m) (hα : T₂ / (2 * Real.pi / ω₀) = (m : ℝ))
    (hcos : (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) = 0)
    (hsin : (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) = 0) :
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → |duhamelParticular ω₀ f t| ≤ B) ∧
      HasMinimalPeriodOnIci (duhamelParticular ω₀ f) T₂ := by
  have hT₁ : 0 < 2 * Real.pi / ω₀ := div_pos Real.two_pi_pos hω₀
  have hT₂_eq : T₂ = (m : ℝ) * (2 * Real.pi / ω₀) := (div_eq_iff hT₁.ne').mp hα
  have hT₂ : 0 < T₂ := hT₂_eq ▸ mul_pos (Nat.cast_pos.mpr hm) hT₁
  obtain ⟨-, hper_pt, hlt⟩ := hasAeMinimalPeriodOnIci_iff.mp hmin
  have hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b :=
    fun b hb ↦ hf.intervalIntegrable b hb
  have hωT₂ : ω₀ * T₂ = (m : ℕ) * (2 * Real.pi) := by rw [hT₂_eq]; field_simp [hω₀.ne']
  have hcos_per : IsPeriodicOnIci (fun τ ↦ f τ * Real.cos (ω₀ * τ)) T₂ :=
    hper_pt.mul (isPeriodicOnIci_iff.mpr fun t _ ↦ by
      rw [mul_add, hωT₂, Real.cos_add_nat_mul_two_pi])
  have hsin_per : IsPeriodicOnIci (fun τ ↦ f τ * Real.sin (ω₀ * τ)) T₂ :=
    hper_pt.mul (isPeriodicOnIci_iff.mpr fun t _ ↦ by
      rw [mul_add, hωT₂, Real.sin_add_nat_mul_two_pi])
  have hperx : IsPeriodicOnIci (duhamelParticular ω₀ f) T₂ :=
    isPeriodicOnIci_iff.mpr fun t ht ↦ by
      rw [duhamelParticular_def, duhamelParticular_def, integral_cos_comm, integral_sin_comm,
        integral_cos_comm, integral_sin_comm, mul_add, hωT₂, Real.sin_add_nat_mul_two_pi,
        Real.cos_add_nat_mul_two_pi,
        ← intervalIntegral.integral_add_adjacent_intervals
          (mul_cos_int ω₀ hloc le_rfl ht) (mul_cos_int ω₀ hloc ht (add_nonneg ht hT₂.le)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (mul_sin_int ω₀ hloc le_rfl ht) (mul_sin_int ω₀ hloc ht (add_nonneg ht hT₂.le)),
        hcos_per.intervalIntegral_add_eq hT₂.le (fun b hb ↦ mul_cos_int ω₀ hloc le_rfl hb) ht,
        hsin_per.intervalIntegral_add_eq hT₂.le (fun b hb ↦ mul_sin_int ω₀ hloc le_rfl hb) ht,
        hcos, hsin, add_zero, add_zero]
  obtain ⟨B, -, hB⟩ :=
    (isPiecewiseRightContinuousOnIci_of_continuousOn
      (contDiffOn_one_duhamelParticular_Ici hω₀.ne' hloc).continuousOn).isPiecewiseContinuousOnIci
      |>.bounded_on_Ici_of_isPeriodicOnIci hT₂ hperx
  exact ⟨⟨B, hB⟩, hasMinimalPeriodOnIci_iff.mpr ⟨hT₂, hperx, fun S hS₀ hST hperS ↦
    hlt S hS₀ hST (isAePeriodicOnIci_of_isPeriodicOnIci_duhamelParticular hω₀ hS₀ hf hperS)⟩⟩

/-! ### Section 5: Case 4 (integer period ratio `α = m ∈ ℕ₊`, resonant forcing) -/

/-- **Resonance and non-periodicity for non-orthogonal integer-ratio forcing**: when
`α = T₂ / (2π / ω₀) = m ∈ ℕ₊`, `f` is locally integrable and a.e. `T₂`-periodic on `[0, ∞)`, and
at least one harmonic projection of `f` on `[0, T₂]` is nonzero, `duhamelParticular ω₀ f` is
resonant and not positively periodic on `[0, ∞)`. -/
theorem mainTheorem_case4 {ω₀ T₂ : ℝ} {f : ℝ → ℝ} {m : ℕ} (hω₀ : 0 < ω₀)
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b) (hper : IsAePeriodicOnIci f T₂)
    (hm : 0 < m) (hα : T₂ / (2 * Real.pi / ω₀) = (m : ℝ))
    (hne : (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) ≠ 0 ∨
      (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) ≠ 0) :
    IsResonantOnIci (duhamelParticular ω₀ f) ∧ ¬ IsPosPeriodicOnIci (duhamelParticular ω₀ f) := by
  have hT₁ : 0 < 2 * Real.pi / ω₀ := div_pos Real.two_pi_pos hω₀
  have hT₂_eq : T₂ = (m : ℝ) * (2 * Real.pi / ω₀) := (div_eq_iff hT₁.ne').mp hα
  have hT₂ : 0 < T₂ := hT₂_eq ▸ mul_pos (Nat.cast_pos.mpr hm) hT₁
  have hsumC (k : ℕ) :
      (∑ r ∈ Finset.range k, Real.cos (2 * Real.pi * (r : ℝ) * (m : ℝ))) = (k : ℝ) := by
    rw [show (∑ r ∈ Finset.range k, Real.cos (2 * Real.pi * (r : ℝ) * (m : ℝ))) =
      ∑ _r ∈ Finset.range k, (1 : ℝ) from Finset.sum_congr rfl fun r _ ↦ by
        rw [show 2 * Real.pi * (r : ℝ) * (m : ℝ) = ((r * m : ℕ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.cos_nat_mul_two_pi]]; simp
  have hsumS (k : ℕ) :
      (∑ r ∈ Finset.range k, Real.sin (2 * Real.pi * (r : ℝ) * (m : ℝ))) = 0 := by
    rw [show (∑ r ∈ Finset.range k, Real.sin (2 * Real.pi * (r : ℝ) * (m : ℝ))) =
      ∑ _r ∈ Finset.range k, (0 : ℝ) from Finset.sum_congr rfl fun r _ ↦ by
        rw [show 2 * Real.pi * (r : ℝ) * (m : ℝ) = ((2 * (r * m) : ℕ) : ℝ) * Real.pi by
          push_cast; ring, Real.sin_nat_mul_pi]]; simp
  have hcos_nat (k : ℕ) :
      (∫ τ in (0 : ℝ)..((k : ℝ) * T₂), f τ * Real.cos (ω₀ * τ)) =
        (k : ℝ) * (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) := by
    rw [integral_cos_nat_mul_eq hω₀ hT₂ hloc hper k, hα, hsumC k, hsumS k, zero_mul, sub_zero]
  have hsin_nat (k : ℕ) :
      (∫ τ in (0 : ℝ)..((k : ℝ) * T₂), f τ * Real.sin (ω₀ * τ)) =
        (k : ℝ) * (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) := by
    rw [integral_sin_nat_mul_eq hω₀ hT₂ hloc hper k, hα, hsumC k, hsumS k, zero_mul, zero_add]
  have hres : IsResonantOnIci (duhamelParticular ω₀ f) := isResonantOnIci_iff.mpr fun L ↦ by
    set L' : ℝ := max L 1
    have hLL' : L ≤ L' := le_max_left L 1
    rcases hne with hQ₂ | hQ₁
    · set Q₂ : ℝ := ∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)
      set T₁ : ℝ := 2 * Real.pi / ω₀
      set a : ℝ := ∫ τ in (0 : ℝ)..(T₁ / 4), f τ * Real.cos (ω₀ * τ)
      let N : ℕ := ⌈(ω₀ * L' + |a|) / |Q₂|⌉₊ + 1
      let t₁ : ℝ := (N : ℝ) * T₂ + T₁ / 4
      have hNT₂_nn : 0 ≤ (N : ℝ) * T₂ := mul_nonneg (Nat.cast_nonneg N) hT₂.le
      have hT₁4_nn : 0 ≤ T₁ / 4 := by dsimp [T₁]; positivity
      have ht₁_nn : 0 ≤ t₁ := add_nonneg hNT₂_nn hT₁4_nn
      have hωt₁ : ω₀ * t₁ = Real.pi / 2 + ((N * m : ℕ) : ℝ) * (2 * Real.pi) := by
        dsimp [t₁]; rw [hT₂_eq]; dsimp only [T₁]; push_cast; field_simp [hω₀.ne']; ring
      have htail : (∫ τ in ((N : ℝ) * T₂)..t₁, f τ * Real.cos (ω₀ * τ)) = a := by
        have hshift := (intervalIntegral.integral_comp_add_right
          (fun τ ↦ f τ * Real.cos (ω₀ * τ)) ((N : ℝ) * T₂) (a := 0) (b := T₁ / 4)).symm
        rw [zero_add, add_comm (T₁ / 4) ((N : ℝ) * T₂)] at hshift
        change (∫ τ in ((N : ℝ) * T₂)..((N : ℝ) * T₂ + T₁ / 4), f τ * Real.cos (ω₀ * τ)) = a
        rw [hshift]
        have hperN := isAePeriodicOnIci_nat_mul hT₂.le hper N
        rw [isAePeriodicOnIci_iff, ae_restrict_iff' measurableSet_Ici] at hperN
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hperN] with u hu hmem
        rw [uIoc_of_le hT₁4_nn] at hmem
        rw [hu hmem.1.le,
          show ω₀ * (u + (N : ℝ) * T₂) = ω₀ * u + ((N * m : ℕ) : ℝ) * (2 * Real.pi) by
            rw [hT₂_eq]; dsimp only [T₁]; push_cast; field_simp [hω₀.ne'],
          Real.cos_add_nat_mul_two_pi]
      have hx_t₁ : duhamelParticular ω₀ f t₁ = ((N : ℝ) * Q₂ + a) / ω₀ := by
        rw [duhamelParticular_def, integral_cos_comm, integral_sin_comm, hωt₁,
          Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, Real.cos_add_nat_mul_two_pi,
          Real.cos_pi_div_two, zero_div, zero_mul, sub_zero,
          ← intervalIntegral.integral_add_adjacent_intervals
            (mul_cos_int ω₀ hloc le_rfl hNT₂_nn) (mul_cos_int ω₀ hloc hNT₂_nn ht₁_nn),
          hcos_nat N, htail]; ring
      refine ⟨t₁, ht₁_nn, ?_⟩
      rw [hx_t₁, abs_div, abs_of_pos hω₀]
      have hceil : (ω₀ * L' + |a|) / |Q₂| < (N : ℝ) := by
        have hle := Nat.le_ceil ((ω₀ * L' + |a|) / |Q₂|); dsimp [N]; push_cast; linarith
      have hmul : ω₀ * L' + |a| < (N : ℝ) * |Q₂| := (div_lt_iff₀ (abs_pos.mpr hQ₂)).mp hceil
      have htri : (N : ℝ) * |Q₂| - |a| ≤ |(N : ℝ) * Q₂ + a| := by
        have h1 := abs_sub_abs_le_abs_sub ((N : ℝ) * Q₂) (-a)
        rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg N), abs_neg, sub_neg_eq_add] at h1
      linarith [(lt_div_iff₀' hω₀).mpr (by linarith : ω₀ * L' < |(N : ℝ) * Q₂ + a|)]
    · set Q₁ : ℝ := ∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)
      let N : ℕ := ⌊ω₀ * L' / |Q₁|⌋₊ + 2
      let t₁ : ℝ := (N : ℝ) * T₂
      have ht₁_nn : 0 ≤ t₁ := mul_nonneg (Nat.cast_nonneg N) hT₂.le
      have hωt₁ : ω₀ * t₁ = ((N * m : ℕ) : ℝ) * (2 * Real.pi) := by
        dsimp [t₁]; rw [hT₂_eq]; push_cast; field_simp [hω₀.ne']
      have hx_t₁ : duhamelParticular ω₀ f t₁ = -((N : ℝ) * Q₁ / ω₀) := by
        rw [duhamelParticular_def, integral_cos_comm, integral_sin_comm, hωt₁,
          show ((N * m : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (N * m) : ℕ) : ℝ) * Real.pi by
            push_cast; ring, Real.sin_nat_mul_pi,
          show ((2 * (N * m) : ℕ) : ℝ) * Real.pi = ((N * m : ℕ) : ℝ) * (2 * Real.pi) by
            push_cast; ring, Real.cos_nat_mul_two_pi, zero_div, zero_mul, zero_sub, hsin_nat N]
        ring
      refine ⟨t₁, ht₁_nn, ?_⟩
      rw [hx_t₁, abs_neg, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg N), abs_of_pos hω₀]
      have hfloor : ω₀ * L' / |Q₁| < (N : ℝ) := by
        have hlt := Nat.lt_floor_add_one (ω₀ * L' / |Q₁|); dsimp [N]; push_cast; linarith
      have hmul : ω₀ * L' < (N : ℝ) * |Q₁| := (div_lt_iff₀ (abs_pos.mpr hQ₁)).mp hfloor
      linarith [(lt_div_iff₀' hω₀).mpr hmul]
  exact ⟨hres,
    hres.not_isPosPeriodicOnIci (contDiffOn_one_duhamelParticular_Ici hω₀.ne' hloc).continuousOn⟩

/-! ### Section 6: Piecewise-right-continuous specializations -/

/-- **Piecewise-right-continuous classification for irrational period ratio**: for piecewise
right-continuous forcing `f` with minimal period `T₂` and irrational ratio `α = T₂ / (2π / ω₀)`,
`duhamelParticular ω₀ f` is uniformly bounded on `[0, ∞)`, is positively periodic if and only if
both single-period harmonic projections vanish, and has minimal period `T₂` when both vanish. -/
theorem mainTheorem_case1_of_rightContinuous {ω₀ T₂ : ℝ} {f : ℝ → ℝ} (hω₀ : 0 < ω₀)
    (hf : IsPiecewiseRightContinuousOnIci f) (hmin : HasMinimalPeriodOnIci f T₂)
    (hirr : Irrational (T₂ / (2 * Real.pi / ω₀))) :
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → |duhamelParticular ω₀ f t| ≤ B) ∧
      (IsPosPeriodicOnIci (duhamelParticular ω₀ f) ↔
        (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) = 0 ∧
          (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) = 0) ∧
      ((∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) = 0 →
        (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) = 0 →
        HasMinimalPeriodOnIci (duhamelParticular ω₀ f) T₂) := by
  have hpc := hf.isPiecewiseContinuousOnIci
  have hrc := (isPiecewiseRightContinuousOnIci_iff.mp hf).2.1
  have haemin := hmin.hasAeMinimalPeriodOnIci_of_rightContinuous hrc
  obtain ⟨M, -, hM⟩ := hpc.bounded_on_Ici_of_isPeriodicOnIci hmin.pos hmin.isPeriodicOnIci
  exact ⟨(mainTheorem_case1_bdd hω₀ hmin.pos (fun b hb ↦ hpc.intervalIntegrable b hb)
      hmin.isPeriodicOnIci.isAePeriodicOnIci ⟨M, hM⟩ hirr).1,
    mainTheorem_case1_isPosPeriodicOnIci_iff hω₀ hpc haemin hirr,
    fun hC hS ↦ mainTheorem_case1_hasMinimalPeriodOnIci_of_orth hω₀ hpc haemin hC hS⟩

/-- **Piecewise-right-continuous classification for rational non-integer period ratio**: for
piecewise right-continuous forcing `f` with minimal period `T₂` and rational non-integer ratio
`α = m / n` in lowest terms (`m > 0`, `n ≥ 2`), `duhamelParticular ω₀ f` is bounded and
`n * T₂`-periodic, has minimal period `n * T₂` when at least one harmonic projection on `[0, T₂]`
is nonzero, and has minimal period `T₂` when both vanish. -/
theorem mainTheorem_case2_hasMinimalPeriodOnIci_of_rightContinuous {ω₀ T₂ : ℝ} {f : ℝ → ℝ}
    {m n : ℕ} (hω₀ : 0 < ω₀) (hf : IsPiecewiseRightContinuousOnIci f)
    (hmin : HasMinimalPeriodOnIci f T₂) (hm : 0 < m) (hn : 2 ≤ n) (hcop : Nat.Coprime m n)
    (hα : T₂ / (2 * Real.pi / ω₀) = (m : ℝ) / (n : ℝ)) :
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → |duhamelParticular ω₀ f t| ≤ B) ∧
      IsPeriodicOnIci (duhamelParticular ω₀ f) ((n : ℝ) * T₂) ∧
      (((∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) ≠ 0 ∨
          (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) ≠ 0) →
        HasMinimalPeriodOnIci (duhamelParticular ω₀ f) ((n : ℝ) * T₂)) ∧
      ((∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) = 0 →
        (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) = 0 →
        HasMinimalPeriodOnIci (duhamelParticular ω₀ f) T₂) := by
  have hpc := hf.isPiecewiseContinuousOnIci
  have hrc := (isPiecewiseRightContinuousOnIci_iff.mp hf).2.1
  have haemin := hmin.hasAeMinimalPeriodOnIci_of_rightContinuous hrc
  have h2 := mainTheorem_case2 hω₀ hpc hmin.isPeriodicOnIci.isAePeriodicOnIci hm hn hcop hα
  exact ⟨h2.1, h2.2,
    fun hne ↦ mainTheorem_case2_hasMinimalPeriodOnIci_T3 hω₀ hpc haemin hm hn hcop hα hne,
    fun hC hS ↦ (mainTheorem_case2_hasMinimalPeriodOnIci_T2 hω₀ hpc haemin hn hC hS).1⟩

/-- **Piecewise-right-continuous specialization for orthogonal integer-ratio forcing**: for
piecewise right-continuous forcing `f` with minimal period `T₂`, integer ratio `α = m ∈ ℕ₊`, and
vanishing harmonic projections on `[0, T₂]`, `duhamelParticular ω₀ f` is bounded and has minimal
period `T₂` on `[0, ∞)`. -/
theorem mainTheorem_case3_of_rightContinuous {ω₀ T₂ : ℝ} {f : ℝ → ℝ} {m : ℕ} (hω₀ : 0 < ω₀)
    (hf : IsPiecewiseRightContinuousOnIci f) (hmin : HasMinimalPeriodOnIci f T₂)
    (hm : 0 < m) (hα : T₂ / (2 * Real.pi / ω₀) = (m : ℝ))
    (hcos : (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) = 0)
    (hsin : (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) = 0) :
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → |duhamelParticular ω₀ f t| ≤ B) ∧
      HasMinimalPeriodOnIci (duhamelParticular ω₀ f) T₂ :=
  mainTheorem_case3 hω₀ hf.isPiecewiseContinuousOnIci
    (hmin.hasAeMinimalPeriodOnIci_of_rightContinuous
      (isPiecewiseRightContinuousOnIci_iff.mp hf).2.1) hm hα hcos hsin

/-- **Piecewise-right-continuous specialization for resonant integer-ratio forcing**: for
piecewise right-continuous forcing `f` with minimal period `T₂`, integer ratio `α = m ∈ ℕ₊`, and
at least one nonzero harmonic projection on `[0, T₂]`, `duhamelParticular ω₀ f` is resonant and
not positively periodic on `[0, ∞)`. -/
theorem mainTheorem_case4_of_rightContinuous {ω₀ T₂ : ℝ} {f : ℝ → ℝ} {m : ℕ} (hω₀ : 0 < ω₀)
    (hf : IsPiecewiseRightContinuousOnIci f) (hmin : HasMinimalPeriodOnIci f T₂)
    (hm : 0 < m) (hα : T₂ / (2 * Real.pi / ω₀) = (m : ℝ))
    (hne : (∫ τ in (0 : ℝ)..T₂, f τ * Real.cos (ω₀ * τ)) ≠ 0 ∨
      (∫ τ in (0 : ℝ)..T₂, f τ * Real.sin (ω₀ * τ)) ≠ 0) :
    IsResonantOnIci (duhamelParticular ω₀ f) ∧ ¬ IsPosPeriodicOnIci (duhamelParticular ω₀ f) :=
  mainTheorem_case4 hω₀ (fun b hb ↦ hf.isPiecewiseContinuousOnIci.intervalIntegrable b hb)
    hmin.isPeriodicOnIci.isAePeriodicOnIci hm hα hne

end
end Papers.arxiv_2407_17144
