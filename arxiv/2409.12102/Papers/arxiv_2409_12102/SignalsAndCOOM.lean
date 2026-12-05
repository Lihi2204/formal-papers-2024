module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic and Cyclic Signals and the Chain of Offsets Model

This module formalizes deterministic signal-analysis foundations from Chapter 1 of
Vivek Kaushik, *Cyclicity Analysis of the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`).

## Main declarations

* `periodicCrossCorr`, `periodicCrossCorr_sin_cos`, `isMaxOn_periodicCrossCorr_sin_cos_iff`:
  periodic cross-correlation over `[0, P]`, periodicity in the displacement variable, and the
  explicit sine-cosine cross-correlation maximum characterization.
* `realCrossCorr`, `not_periodic_of_hasCompactSupport`, `realCrossCorr_shift_eq`,
  `realCrossCorr_shift_le`, `realCrossCorr_shift_eq_self_iff`: full-line cross-correlation on `ℝ`,
  aperiodicity of nonzero compactly supported signals, the `L²` difference identity under a
  time-shifted signal, and unique attainment of the upper bound at the true lag `τ₀`.
* `cubicIntervalReparam`, `IsCyclicSignal`, `isCyclicSignal_sin_two_pi_cube`,
  `not_periodic_sin_two_pi_cube`: strictly increasing homeomorphism `t ↦ (t ^ 3 + 6) / 7` of
  `[-3, 2]` onto itself, alongside cyclicity and non-periodicity of `t ↦ sin (2π t ^ 3)`.
* `IsPeriodicChainOfOffsets`, `IsCyclicChainOfOffsets`,
  `isCyclicChainOfOffsets_iff_periodic_comp_symm`, `isPeriodicChainOfOffsets_sinusoidal`,
  `modOffset`, `IsGreedyCyclicOrderPerm`, `greedyCyclicOrderPerm`,
  `exists_isGreedyCyclicOrderPerm`, `isGreedyCyclicOrderPerm_unique_up_to_shift`: periodic and
  cyclic Chain of Offsets models, reduction via `r.symm`, sinusoidal specialization, and existence
  and uniqueness up to cyclic shifts of greedy cyclic-order permutations.
-/

public section

namespace Papers.arxiv_2409_12102

open MeasureTheory

/-! ### 1. Periodic and Non-Periodic Cross-Correlation -/

/-- Periodic cross-correlation `(f ⋆ g)(τ) = ∫ t in 0..P, f (t - τ) * g t` of two real-valued
signals over `[0, P]`. -/
noncomputable def periodicCrossCorr (P : ℝ) (f g : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..P, f (t - τ) * g t

/-- Explicit integral formula for `periodicCrossCorr`. -/
theorem periodicCrossCorr_def (P : ℝ) (f g : ℝ → ℝ) (τ : ℝ) :
    periodicCrossCorr P f g τ = ∫ t in (0 : ℝ)..P, f (t - τ) * g t := by rfl

@[simp, grind =]
theorem periodicCrossCorr_zero_period (f g : ℝ → ℝ) (τ : ℝ) :
    periodicCrossCorr 0 f g τ = 0 := by
  simp [periodicCrossCorr]

/-- When `f` is `P`-periodic, the periodic cross-correlation `periodicCrossCorr P f g` is also
`P`-periodic. -/
theorem periodic_periodicCrossCorr {P : ℝ} {f : ℝ → ℝ} (hf : Function.Periodic f P) (g : ℝ → ℝ) :
    Function.Periodic (periodicCrossCorr P f g) P := by
  intro τ
  simp only [periodicCrossCorr]
  congr 1 with t
  rw [← sub_sub, hf.sub_eq]

/-- Periodic cross-correlation over `[0, 1]` of `t ↦ sin (2π t)` and `t ↦ cos (2π t)` equals
`-sin (2π τ) / 2`. -/
theorem periodicCrossCorr_sin_cos (τ : ℝ) :
    periodicCrossCorr 1 (fun t ↦ Real.sin (2 * Real.pi * t))
      (fun t ↦ Real.cos (2 * Real.pi * t)) τ = -Real.sin (2 * Real.pi * τ) / 2 := by
  rw [periodicCrossCorr]
  let F : ℝ → ℝ := fun t ↦
    -Real.cos (4 * Real.pi * t - 2 * Real.pi * τ) / (8 * Real.pi) -
      Real.sin (2 * Real.pi * τ) / 2 * t
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.sin (2 * Real.pi * (t - τ)) * Real.cos (2 * Real.pi * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * s - 2 * Real.pi * τ) (4 * Real.pi) t := by
      simpa using ((hasDerivAt_id t).const_mul (4 * Real.pi)).sub_const (2 * Real.pi * τ)
    have h2 : HasDerivAt (fun s ↦ -Real.cos (4 * Real.pi * s - 2 * Real.pi * τ) / (8 * Real.pi))
        (Real.sin (4 * Real.pi * t - 2 * Real.pi * τ) / 2) t := by
      have hneg := h1.cos.neg.div_const (8 * Real.pi)
      have hval : -(-Real.sin (4 * Real.pi * t - 2 * Real.pi * τ) * (4 * Real.pi)) /
          (8 * Real.pi) = Real.sin (4 * Real.pi * t - 2 * Real.pi * τ) / 2 := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
        ring
      rwa [hval] at hneg
    have h3 : HasDerivAt (fun s ↦ Real.sin (2 * Real.pi * τ) / 2 * s)
        (Real.sin (2 * Real.pi * τ) / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sin (2 * Real.pi * τ) / 2)
    have hsub := h2.sub h3
    have hprod : Real.sin (4 * Real.pi * t - 2 * Real.pi * τ) / 2 -
        Real.sin (2 * Real.pi * τ) / 2 =
        Real.sin (2 * Real.pi * (t - τ)) * Real.cos (2 * Real.pi * t) := by
      have ha : 4 * Real.pi * t - 2 * Real.pi * τ =
          2 * Real.pi * (t - τ) + 2 * Real.pi * t := by ring
      have hb : 2 * Real.pi * τ = 2 * Real.pi * t - 2 * Real.pi * (t - τ) := by ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    rwa [hprod] at hsub
  have hint : IntervalIntegrable
      (fun t ↦ Real.sin (2 * Real.pi * (t - τ)) * Real.cos (2 * Real.pi * t)) volume 0 1 :=
    ((Real.continuous_sin.comp (by fun_prop)).mul
      (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, zero_sub, mul_one]
  have hper : Real.cos (4 * Real.pi - 2 * Real.pi * τ) = Real.cos (-(2 * Real.pi * τ)) := by
    have h4 : 4 * Real.pi - 2 * Real.pi * τ = -(2 * Real.pi * τ) + (2 : ℕ) * (2 * Real.pi) := by
      push_cast; ring
    rw [h4, Real.cos_add_nat_mul_two_pi]
  rw [hper]
  ring

/-- A displacement `τ` maximizes the periodic cross-correlation of `sin (2π ·)` and `cos (2π ·)`
over `ℝ` if and only if `τ = 3 / 4 + k` for some integer `k`. -/
theorem isMaxOn_periodicCrossCorr_sin_cos_iff (τ : ℝ) :
    IsMaxOn (periodicCrossCorr 1 (fun t ↦ Real.sin (2 * Real.pi * t))
      (fun t ↦ Real.cos (2 * Real.pi * t))) Set.univ τ ↔
      ∃ k : ℤ, τ = 3 / 4 + (k : ℝ) := by
  rw [isMaxOn_univ_iff]
  simp_rw [periodicCrossCorr_sin_cos]
  constructor
  · intro hmax
    have h34 : -Real.sin (2 * Real.pi * (3 / 4 : ℝ)) / 2 = 1 / 2 := by
      rw [show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]; ring
    have hge : 1 / 2 ≤ -Real.sin (2 * Real.pi * τ) / 2 := h34 ▸ hmax (3 / 4)
    have hsin : Real.sin (2 * Real.pi * τ) = -1 := by
      linarith [Real.neg_one_le_sin (2 * Real.pi * τ)]
    have hsin' : Real.sin (-(2 * Real.pi * τ)) = 1 := by rw [Real.sin_neg, hsin, neg_neg]
    rcases Real.sin_eq_one_iff.mp hsin' with ⟨m, hm⟩
    refine ⟨-(m + 1), ?_⟩
    push_cast
    have hmul : 2 * Real.pi * τ = 2 * Real.pi * (3 / 4 + (-(m : ℝ) - 1)) := by linarith
    linarith [mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmul]
  · rintro ⟨k, rfl⟩ σ
    rw [show 2 * Real.pi * (3 / 4 + (k : ℝ)) = (Real.pi / 2 + Real.pi) + k * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    linarith [Real.neg_one_le_sin (2 * Real.pi * σ)]

/-- Full-line cross-correlation `(f ⋆ g)(τ) = ∫ t : ℝ, f (t - τ) * g t` of two signals on `ℝ`. -/
noncomputable def realCrossCorr (f g : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ t : ℝ, f (t - τ) * g t

/-- Explicit Bochner-integral formula for `realCrossCorr`. -/
theorem realCrossCorr_def (f g : ℝ → ℝ) (τ : ℝ) :
    realCrossCorr f g τ = ∫ t : ℝ, f (t - τ) * g t := by rfl

/-- A compactly supported real signal that is not identically zero is not `P`-periodic for any
`P > 0`. -/
theorem not_periodic_of_hasCompactSupport {f : ℝ → ℝ} (hf_supp : HasCompactSupport f)
    (hf_ne : ∃ t, f t ≠ 0) {P : ℝ} (hP : 0 < P) : ¬ Function.Periodic f P := by
  intro hper
  rcases hf_ne with ⟨t₀, ht₀⟩
  obtain ⟨R, hR⟩ := hf_supp.isBounded.exists_norm_le
  obtain ⟨k, hk⟩ := exists_nat_gt ((R - t₀) / P)
  have hfk : f (t₀ + (k : ℝ) * P) = f t₀ := by
    simpa [add_comm, mul_comm] using hper.nat_mul k t₀
  have hmem : t₀ + (k : ℝ) * P ∈ tsupport f :=
    subset_tsupport f (Function.mem_support.mpr (hfk.symm ▸ ht₀))
  have hbound : t₀ + (k : ℝ) * P ≤ R :=
    (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hR _ hmem)
  have hgt : R < t₀ + (k : ℝ) * P := by
    have := (div_lt_iff₀ hP).mp hk
    linarith
  linarith

private lemma integrable_shift_sq {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (c : ℝ) :
    Integrable (fun t ↦ f (t - c) ^ 2) volume := by
  have hi : Integrable (f * f) volume :=
    (hf_cont.mul hf_cont).integrable_of_hasCompactSupport hf_supp.mul_right
  simpa only [Pi.mul_apply, sq] using hi.comp_sub_right c

private lemma integrable_shift_diff_sq_div_two {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (τ₀ τ : ℝ) :
    Integrable (fun t ↦ (f (t - τ) - f (t - τ₀)) ^ 2 / 2) volume := by
  have hi_τ : Integrable (fun t ↦ f (t - τ) ^ 2) volume :=
    integrable_shift_sq hf_cont hf_supp τ
  have hi_τ₀ : Integrable (fun t ↦ f (t - τ₀) ^ 2) volume :=
    integrable_shift_sq hf_cont hf_supp τ₀
  have hi_prod : Integrable (fun t ↦ f (t - τ) * f (t - τ₀)) volume := by
    have hs : HasCompactSupport (fun t ↦ f (t - τ)) :=
      hf_supp.comp_homeomorph (Homeomorph.subRight τ)
    exact ((hf_cont.comp (by fun_prop)).mul
      (hf_cont.comp (by fun_prop))).integrable_of_hasCompactSupport hs.mul_right
  have h_eq : (fun t ↦ (f (t - τ) - f (t - τ₀)) ^ 2 / 2) =
      fun t ↦ (f (t - τ) ^ 2 + f (t - τ₀) ^ 2) / 2 - f (t - τ) * f (t - τ₀) := by
    ext t; ring
  rw [h_eq]
  exact ((hi_τ.add hi_τ₀).div_const 2).sub hi_prod

/-- Under the time-shifted relation `g t = f (t - τ₀)` for continuous compactly supported `f`,
`(f ⋆ g)(τ) = (f ⋆ f)(0) - ∫ t, (f (t - τ) - f (t - τ₀)) ^ 2 / 2`. -/
theorem realCrossCorr_shift_eq {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (τ₀ τ : ℝ) :
    realCrossCorr f (fun t ↦ f (t - τ₀)) τ =
      realCrossCorr f f 0 - ∫ t : ℝ, (f (t - τ) - f (t - τ₀)) ^ 2 / 2 := by
  have hi_τ : Integrable (fun t ↦ f (t - τ) ^ 2 / 2) volume :=
    (integrable_shift_sq hf_cont hf_supp τ).div_const 2
  have hi_τ₀ : Integrable (fun t ↦ f (t - τ₀) ^ 2 / 2) volume :=
    (integrable_shift_sq hf_cont hf_supp τ₀).div_const 2
  have hi_sum : Integrable (fun t ↦ f (t - τ) ^ 2 / 2 + f (t - τ₀) ^ 2 / 2) volume :=
    hi_τ.add hi_τ₀
  have hi_diff : Integrable (fun t ↦ (f (t - τ) - f (t - τ₀)) ^ 2 / 2) volume :=
    integrable_shift_diff_sq_div_two hf_cont hf_supp τ₀ τ
  have hpoint : (fun t ↦ f (t - τ) * f (t - τ₀)) =
      fun t ↦ (f (t - τ) ^ 2 / 2 + f (t - τ₀) ^ 2 / 2) - (f (t - τ) - f (t - τ₀)) ^ 2 / 2 := by
    ext t; ring
  have hsub := integral_sub hi_sum hi_diff
  have hadd := integral_add hi_τ hi_τ₀
  rw [realCrossCorr, hpoint]
  change ∫ t : ℝ, (f (t - τ) ^ 2 / 2 + f (t - τ₀) ^ 2 / 2) - (f (t - τ) - f (t - τ₀)) ^ 2 / 2 = _
  rw [hsub]
  change (∫ t : ℝ, f (t - τ) ^ 2 / 2 + f (t - τ₀) ^ 2 / 2) -
    (∫ t : ℝ, (f (t - τ) - f (t - τ₀)) ^ 2 / 2) = _
  rw [hadd, integral_div, integral_div,
    integral_sub_right_eq_self (fun t ↦ f t ^ 2) τ,
    integral_sub_right_eq_self (fun t ↦ f t ^ 2) τ₀]
  have h0 : realCrossCorr f f 0 = ∫ t : ℝ, f t ^ 2 := by simp [realCrossCorr, sq]
  rw [h0]; ring

/-- Upper bound `(f ⋆ g)(τ) ≤ (f ⋆ f)(0)` for a continuous compactly supported signal `f` and its
time shift `g t = f (t - τ₀)`. -/
theorem realCrossCorr_shift_le {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (τ₀ τ : ℝ) :
    realCrossCorr f (fun t ↦ f (t - τ₀)) τ ≤ realCrossCorr f f 0 := by
  rw [realCrossCorr_shift_eq hf_cont hf_supp τ₀ τ]
  have hnn : 0 ≤ ∫ t : ℝ, (f (t - τ) - f (t - τ₀)) ^ 2 / 2 :=
    integral_nonneg fun t ↦ by positivity
  linarith

/-- For a continuous compactly supported nonzero signal `f` and `g t = f (t - τ₀)`, the
cross-correlation attains its upper bound `(f ⋆ f)(0)` at `τ` if and only if `τ = τ₀`. -/
theorem realCrossCorr_shift_eq_self_iff {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hf_ne : ∃ t, f t ≠ 0) (τ₀ τ : ℝ) :
    realCrossCorr f (fun t ↦ f (t - τ₀)) τ = realCrossCorr f f 0 ↔ τ = τ₀ := by
  rw [realCrossCorr_shift_eq hf_cont hf_supp τ₀ τ]
  constructor
  · intro heq
    have hint_zero : (∫ t : ℝ, (f (t - τ) - f (t - τ₀)) ^ 2 / 2) = 0 := by linarith
    let h : ℝ → ℝ := fun t ↦ (f (t - τ) - f (t - τ₀)) ^ 2 / 2
    have hh_cont : Continuous h := by dsimp [h]; fun_prop
    have hh_int : Integrable h volume := integrable_shift_diff_sq_div_two hf_cont hf_supp τ₀ τ
    have hh_nn : ∀ t, 0 ≤ h t := fun t ↦ by dsimp [h]; positivity
    have hae : h =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun t ↦ hh_nn t) hh_int).mp hint_zero
    have heq_fn : h = 0 := (hh_cont.ae_eq_iff_eq volume continuous_zero).mp hae
    have hzero : ∀ t, h t = 0 := fun t ↦ congrFun heq_fn t
    have hfeq : ∀ s, f (s + (τ₀ - τ)) = f s := by
      intro s
      have hs := hzero (s + τ₀)
      dsimp [h] at hs
      have hsq : (f (s + τ₀ - τ) - f (s + τ₀ - τ₀)) ^ 2 = 0 := by linarith
      have hsub : f (s + τ₀ - τ) - f (s + τ₀ - τ₀) = 0 := sq_eq_zero_iff.mp hsq
      have : s + τ₀ - τ = s + (τ₀ - τ) := by ring
      rw [← this, add_sub_cancel_right] at *
      linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_periodic_of_hasCompactSupport hf_supp hf_ne (sub_pos.mpr hlt) hfeq
    · have hper' : Function.Periodic f (τ - τ₀) := by
        intro s
        have := hfeq (s + (τ - τ₀))
        have hring : s + (τ - τ₀) + (τ₀ - τ) = s := by ring
        rw [hring] at this
        exact this.symm
      exact not_periodic_of_hasCompactSupport hf_supp hf_ne (sub_pos.mpr hgt) hper'
  · rintro rfl
    simp

/-! ### 2. Time Reparameterizations, Cyclic Signals, and Chain of Offsets Model -/

private lemma strictMono_cube : StrictMono (fun t : ℝ ↦ t ^ 3) :=
  (by decide : Odd 3).strictMono_pow

private lemma surjective_cube : Function.Surjective (fun t : ℝ ↦ t ^ 3) := by
  intro y
  let a : ℝ := min y (-1)
  let b : ℝ := max y 1
  have ha_le_neg : a ≤ -1 := min_le_right y (-1)
  have ha_le_y : a ≤ y := min_le_left y (-1)
  have hb_ge_one : 1 ≤ b := le_max_right y 1
  have hy_le_b : y ≤ b := le_max_left y 1
  have ha3 : a ^ 3 ≤ y := by have : 1 ≤ a ^ 2 := by nlinarith
                             nlinarith
  have hb3 : y ≤ b ^ 3 := by have : 1 ≤ b ^ 2 := by nlinarith
                             nlinarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : a ≤ b)
    (continuous_pow 3).continuousOn ⟨ha3, hb3⟩
  exact ⟨t, ht⟩

private noncomputable def cubeOrderIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun t : ℝ ↦ t ^ 3) strictMono_cube surjective_cube

private noncomputable def cubicIntervalMap (t : Set.Icc (-3 : ℝ) 2) : Set.Icc (-3 : ℝ) 2 :=
  ⟨((t : ℝ) ^ 3 + 6) / 7, by
    rcases t with ⟨x, hx1, hx2⟩
    have h1 := strictMono_cube.monotone hx1
    have h2 := strictMono_cube.monotone hx2
    constructor <;> linarith⟩

private lemma strictMono_cubicIntervalMap : StrictMono cubicIntervalMap := fun x y hxy ↦ by
  rw [← Subtype.coe_lt_coe]; dsimp [cubicIntervalMap]
  linarith [strictMono_cube hxy]

private lemma surjective_cubicIntervalMap : Function.Surjective cubicIntervalMap := by
  rintro ⟨y, hy1, hy2⟩
  have hcont : ContinuousOn (fun x : ℝ ↦ (x ^ 3 + 6) / 7) (Set.Icc (-3) 2) := by fun_prop
  have hmem : y ∈ Set.Icc (((-3 : ℝ) ^ 3 + 6) / 7) (((2 : ℝ) ^ 3 + 6) / 7) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ 2) hcont hmem
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- Strictly increasing homeomorphism of `[-3, 2]` onto itself given by `t ↦ (t ^ 3 + 6) / 7`. -/
noncomputable def cubicIntervalReparam : Set.Icc (-3 : ℝ) 2 ≃ₜ Set.Icc (-3 : ℝ) 2 :=
  (StrictMono.orderIsoOfSurjective cubicIntervalMap
    strictMono_cubicIntervalMap surjective_cubicIntervalMap).toHomeomorph

@[simp, grind =]
theorem cubicIntervalReparam_coe_apply (t : Set.Icc (-3 : ℝ) 2) :
    (cubicIntervalReparam t : ℝ) = ((t : ℝ) ^ 3 + 6) / 7 := by rfl

/-- The map `cubicIntervalReparam` on `[-3, 2]` is strictly increasing. -/
theorem strictMono_cubicIntervalReparam : StrictMono cubicIntervalReparam :=
  strictMono_cubicIntervalMap

/-- A signal `x : ℝ → E` is cyclic if `x ∘ r` is `P`-periodic for some period `P > 0` and some
strictly increasing homeomorphism `r : ℝ ≃ₜ ℝ`. -/
def IsCyclicSignal {E : Type*} (x : ℝ → E) : Prop :=
  ∃ P > 0, ∃ r : ℝ ≃ₜ ℝ, StrictMono r ∧ Function.Periodic (x ∘ r) P

/-- Characterization of `IsCyclicSignal`. -/
theorem isCyclicSignal_iff {E : Type*} (x : ℝ → E) :
    IsCyclicSignal x ↔ ∃ P > 0, ∃ r : ℝ ≃ₜ ℝ, StrictMono r ∧ Function.Periodic (x ∘ r) P :=
  Iff.rfl

/-- The signal `t ↦ sin (2π t ^ 3)` admits a strictly increasing homeomorphism `r : ℝ ≃ₜ ℝ` making
`g ∘ r` periodic of period `1`. -/
theorem exists_reparam_periodic_sin_two_pi_cube :
    ∃ r : ℝ ≃ₜ ℝ, StrictMono r ∧
      Function.Periodic ((fun t : ℝ ↦ Real.sin (2 * Real.pi * t ^ 3)) ∘ r) 1 := by
  refine ⟨cubeOrderIso.symm.toHomeomorph, cubeOrderIso.symm.strictMono, ?_⟩
  intro y
  have hcube : ∀ s : ℝ, (cubeOrderIso.symm s) ^ 3 = s := fun s ↦
    cubeOrderIso.apply_symm_apply s
  simp only [Function.comp_apply, OrderIso.coe_toHomeomorph]
  rw [hcube, hcube]
  have harg : 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi := by ring
  rw [harg, Real.sin_add_two_pi]

/-- The signal `t ↦ sin (2π t ^ 3)` is cyclic. -/
theorem isCyclicSignal_sin_two_pi_cube :
    IsCyclicSignal (fun t : ℝ ↦ Real.sin (2 * Real.pi * t ^ 3)) := by
  obtain ⟨r, hr_mono, hr_per⟩ := exists_reparam_periodic_sin_two_pi_cube
  exact ⟨1, zero_lt_one, r, hr_mono, hr_per⟩

/-- The cyclic signal `t ↦ sin (2π t ^ 3)` is not `P`-periodic for any `P > 0`. -/
theorem not_periodic_sin_two_pi_cube {P : ℝ} (hP : 0 < P) :
    ¬ Function.Periodic (fun t : ℝ ↦ Real.sin (2 * Real.pi * t ^ 3)) P := by
  intro hper
  let g : ℝ → ℝ := fun t ↦ Real.sin (2 * Real.pi * t ^ 3)
  have hg_deriv : ∀ t : ℝ,
      deriv g t = Real.cos (2 * Real.pi * t ^ 3) * (6 * Real.pi * t ^ 2) := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s ^ 3) (6 * Real.pi * t ^ 2) t := by
      have hp := (hasDerivAt_pow 3 t).const_mul (2 * Real.pi)
      have hval : 2 * Real.pi * (↑(3 : ℕ) * t ^ (3 - 1)) = 6 * Real.pi * t ^ 2 := by
        push_cast; ring
      rwa [hval] at hp
    exact ((Real.hasDerivAt_sin _).comp t h1).deriv
  have hd_per : Function.Periodic (deriv g) P := by
    intro t
    have hshift : (fun s ↦ g (s + P)) = g := funext fun s ↦ hper s
    calc
      deriv g (t + P) = deriv (fun s ↦ g (s + P)) t := (deriv_comp_add_const g P t).symm
      _ = deriv g t := by rw [hshift]
  have hd_cont : Continuous (deriv g) := by
    rw [funext hg_deriv]; fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 P) hd_cont.continuousOn
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (C / (6 * Real.pi) + 1))
  have hm1 : (1 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hmC : C / (6 * Real.pi) + 1 < m := lt_of_le_of_lt (le_max_right _ _) hm
  let u := toIcoMod hP 0 (m : ℝ)
  have hu_mem : u ∈ Set.Icc 0 P := Set.Ico_subset_Icc_self (toIcoMod_mem_Ico' hP (m : ℝ))
  have hval_eq : deriv g (m : ℝ) = deriv g u := by
    have hper_int : deriv g (u + (toIcoDiv hP 0 (m : ℝ) : ℝ) * P) = deriv g u :=
      hd_per.int_mul (toIcoDiv hP 0 (m : ℝ)) u
    have hmod := toIcoMod_add_toIcoDiv_zsmul hP 0 (m : ℝ)
    rw [zsmul_eq_mul] at hmod
    rwa [hmod] at hper_int
  have hcos : Real.cos (2 * Real.pi * (m : ℝ) ^ 3) = 1 := by
    have harg : 2 * Real.pi * (m : ℝ) ^ 3 = 0 + (m ^ 3 : ℕ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  have hdm : deriv g (m : ℝ) = 6 * Real.pi * (m : ℝ) ^ 2 := by
    rw [hg_deriv, hcos, one_mul]
  have hbound : deriv g (m : ℝ) ≤ C := by
    rw [hval_eq]
    exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hC u hu_mem)
  have hpi_pos : 0 < 6 * Real.pi := by positivity
  have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hgt : C < 6 * Real.pi * (m : ℝ) ^ 2 := by
    have := (div_lt_iff₀ hpi_pos).mp (by linarith : C / (6 * Real.pi) < (m : ℝ))
    nlinarith
  linarith

/-- A signal `x : ℝ → Fin N → ℝ` obeys the `P`-periodic Chain of Offsets Model (COOM) with
template `φ`, scaling constants `c`, and offsets `α` if `0 < P`, `φ` is `P`-periodic, `c n > 0`
for all `n`, and `x t n = c n * φ (t - α n)`. -/
def IsPeriodicChainOfOffsets {N : ℕ} (P : ℝ) (φ : ℝ → ℝ) (c α : Fin N → ℝ)
    (x : ℝ → Fin N → ℝ) : Prop :=
  0 < P ∧ Function.Periodic φ P ∧ (∀ n, 0 < c n) ∧ ∀ t n, x t n = c n * φ (t - α n)

@[simp, grind =]
theorem isPeriodicChainOfOffsets_iff {N : ℕ} (P : ℝ) (φ : ℝ → ℝ) (c α : Fin N → ℝ)
    (x : ℝ → Fin N → ℝ) :
    IsPeriodicChainOfOffsets P φ c α x ↔
      0 < P ∧ Function.Periodic φ P ∧ (∀ n, 0 < c n) ∧ ∀ t n, x t n = c n * φ (t - α n) := Iff.rfl

/-- A signal `x : ℝ → Fin N → ℝ` obeys the cyclic Chain of Offsets Model (COOM) with period `P`,
template `φ`, scaling constants `c`, offsets `α`, and time reparameterization `r : ℝ ≃ₜ ℝ` if
`0 < P`, `φ` is `P`-periodic, `c n > 0` for all `n`, `r` is strictly increasing, and
`x t n = c n * φ (r t - α n)`. -/
def IsCyclicChainOfOffsets {N : ℕ} (P : ℝ) (φ : ℝ → ℝ) (c α : Fin N → ℝ) (r : ℝ ≃ₜ ℝ)
    (x : ℝ → Fin N → ℝ) : Prop :=
  0 < P ∧ Function.Periodic φ P ∧ (∀ n, 0 < c n) ∧ StrictMono r ∧
    ∀ t n, x t n = c n * φ (r t - α n)

@[simp, grind =]
theorem isCyclicChainOfOffsets_iff {N : ℕ} (P : ℝ) (φ : ℝ → ℝ) (c α : Fin N → ℝ) (r : ℝ ≃ₜ ℝ)
    (x : ℝ → Fin N → ℝ) :
    IsCyclicChainOfOffsets P φ c α r x ↔
      0 < P ∧ Function.Periodic φ P ∧ (∀ n, 0 < c n) ∧ StrictMono r ∧
        ∀ t n, x t n = c n * φ (r t - α n) := Iff.rfl

/-- Precomposing with `r.symm` reduces `IsCyclicChainOfOffsets` to `IsPeriodicChainOfOffsets`. -/
theorem isCyclicChainOfOffsets_iff_periodic_comp_symm {N : ℕ} (P : ℝ) (φ : ℝ → ℝ)
    (c α : Fin N → ℝ) (r : ℝ ≃ₜ ℝ) (x : ℝ → Fin N → ℝ) :
    IsCyclicChainOfOffsets P φ c α r x ↔
      StrictMono r ∧ IsPeriodicChainOfOffsets P φ c α (x ∘ r.symm) := by
  simp only [isCyclicChainOfOffsets_iff, isPeriodicChainOfOffsets_iff, Function.comp_apply]
  constructor
  · rintro ⟨hP, hper, hc, hmono, hx⟩
    refine ⟨hmono, hP, hper, hc, fun s n ↦ ?_⟩
    rw [hx (r.symm s) n, r.apply_symm_apply]
  · rintro ⟨hmono, hP, hper, hc, hx⟩
    refine ⟨hP, hper, hc, hmono, fun t n ↦ ?_⟩
    have h := hx (r t) n
    rwa [r.symm_apply_apply] at h

/-- Every signal satisfying `IsCyclicChainOfOffsets` is cyclic. -/
theorem IsCyclicChainOfOffsets.isCyclicSignal {N : ℕ} {P : ℝ} {φ : ℝ → ℝ}
    {c α : Fin N → ℝ} {r : ℝ ≃ₜ ℝ} {x : ℝ → Fin N → ℝ}
    (h : IsCyclicChainOfOffsets P φ c α r x) : IsCyclicSignal x := by
  rcases h with ⟨hP, hper, -, hmono, hx⟩
  have hsymm_mono : StrictMono r.symm := by
    intro a b hab
    by_contra hle
    have := hmono (lt_of_le_of_ne (le_of_not_gt hle) fun heq ↦ hab.ne' (by
      have := congrArg r heq; simpa using this))
    simp only [Homeomorph.apply_symm_apply] at this
    exact not_lt_of_gt hab this
  refine ⟨P, hP, r.symm, hsymm_mono, fun s ↦ funext fun n ↦ ?_⟩
  simp only [Function.comp_apply, hx, r.apply_symm_apply]
  rw [show s + P - α n = (s - α n) + P by ring, hper (s - α n)]

/-- The `N`-component sinusoidal signal `x t n = sin (2π (t - n / N))` obeys the `1`-periodic Chain
of Offsets Model with template `sin (2π ·)`, unit scaling constants, and offsets `n / N`. -/
theorem isPeriodicChainOfOffsets_sinusoidal (N : ℕ) :
    IsPeriodicChainOfOffsets 1 (fun t ↦ Real.sin (2 * Real.pi * t))
      (fun _ : Fin N ↦ 1) (fun n : Fin N ↦ (n : ℝ) / N)
      (fun t (n : Fin N) ↦ Real.sin (2 * Real.pi * (t - (n : ℝ) / N))) := by
  refine ⟨zero_lt_one, ?_, fun _ ↦ zero_lt_one, fun t n ↦ by simp⟩
  intro t
  dsimp only
  have harg : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  rw [harg, Real.sin_add_two_pi]

/-- Modular offset `τ_{m,n} = (α n - α m) mod P ∈ [0, P)` between offsets `α m` and `α n`. -/
noncomputable def modOffset {N : ℕ} (P : ℝ) (hP : 0 < P) (α : Fin N → ℝ) (m n : Fin N) : ℝ :=
  toIcoMod hP 0 (α n - α m)

/-- Unfolding formula for `modOffset`. -/
theorem modOffset_def {N : ℕ} (P : ℝ) (hP : 0 < P) (α : Fin N → ℝ) (m n : Fin N) :
    modOffset P hP α m n = toIcoMod hP 0 (α n - α m) := by rfl

/-- Every modular offset lies in `[0, P)`. -/
theorem modOffset_mem_Ico {N : ℕ} (P : ℝ) (hP : 0 < P) (α : Fin N → ℝ) (m n : Fin N) :
    modOffset P hP α m n ∈ Set.Ico 0 P :=
  toIcoMod_mem_Ico' hP (α n - α m)

@[simp, grind =]
theorem modOffset_self {N : ℕ} (P : ℝ) (hP : 0 < P) (α : Fin N → ℝ) (m : Fin N) :
    modOffset P hP α m m = 0 := by
  simp [modOffset, toIcoMod_apply_left]

private lemma modOffset_eq_ite {N : ℕ} {P : ℝ} (hP : 0 < P) (α : Fin N → ℝ) (m n : Fin N) :
    modOffset P hP α m n =
      if toIcoMod hP 0 (α m) ≤ toIcoMod hP 0 (α n) then
        toIcoMod hP 0 (α n) - toIcoMod hP 0 (α m)
      else
        P + toIcoMod hP 0 (α n) - toIcoMod hP 0 (α m) := by
  rw [modOffset, toIcoMod_eq_iff hP]
  have hm_mem := toIcoMod_mem_Ico' hP (α m)
  have hn_mem := toIcoMod_mem_Ico' hP (α n)
  have hm_eq := (toIcoMod_add_toIcoDiv_zsmul hP 0 (α m)).symm
  have hn_eq := (toIcoMod_add_toIcoDiv_zsmul hP 0 (α n)).symm
  rcases hm_mem with ⟨hm0, hmP⟩
  rcases hn_mem with ⟨hn0, hnP⟩
  split_ifs with hle
  · refine ⟨⟨by linarith, by linarith⟩, toIcoDiv hP 0 (α n) - toIcoDiv hP 0 (α m), ?_⟩
    rw [sub_zsmul]
    simp only [zsmul_eq_mul] at hm_eq hn_eq ⊢
    linarith
  · refine ⟨⟨by linarith, by linarith⟩, toIcoDiv hP 0 (α n) - toIcoDiv hP 0 (α m) - 1, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_one] at hm_eq hn_eq ⊢
    linarith

/-- A permutation `σ : Equiv.Perm (Fin N)` is a greedy nearest-counterclockwise cyclic-order
permutation for `P`-periodic offsets `α` if at each step `k + 1 < N`, `σ ⟨k + 1, _⟩` minimizes
`modOffset P hP α (σ ⟨k, _⟩) m` among all unvisited indices `m ∉ {σ 0, …, σ k}`, breaking ties by
smallest index. -/
def IsGreedyCyclicOrderPerm {N : ℕ} (P : ℝ) (hP : 0 < P) (α : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < N) (m : Fin N),
    (∀ j : Fin N, j.val ≤ k → m ≠ σ j) →
      modOffset P hP α (σ ⟨k, Nat.lt_of_succ_lt hk⟩) (σ ⟨k + 1, hk⟩) ≤
        modOffset P hP α (σ ⟨k, Nat.lt_of_succ_lt hk⟩) m ∧
        (modOffset P hP α (σ ⟨k, Nat.lt_of_succ_lt hk⟩) m ≤
          modOffset P hP α (σ ⟨k, Nat.lt_of_succ_lt hk⟩) (σ ⟨k + 1, hk⟩) →
            σ ⟨k + 1, hk⟩ ≤ m)

@[simp, grind =]
theorem isGreedyCyclicOrderPerm_iff {N : ℕ} (P : ℝ) (hP : 0 < P) (α : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    IsGreedyCyclicOrderPerm P hP α σ ↔
      ∀ (k : ℕ) (hk : k + 1 < N) (m : Fin N),
        (∀ j : Fin N, j.val ≤ k → m ≠ σ j) →
          modOffset P hP α (σ ⟨k, Nat.lt_of_succ_lt hk⟩) (σ ⟨k + 1, hk⟩) ≤
            modOffset P hP α (σ ⟨k, Nat.lt_of_succ_lt hk⟩) m ∧
            (modOffset P hP α (σ ⟨k, Nat.lt_of_succ_lt hk⟩) m ≤
              modOffset P hP α (σ ⟨k, Nat.lt_of_succ_lt hk⟩) (σ ⟨k + 1, hk⟩) →
                σ ⟨k + 1, hk⟩ ≤ m) := Iff.rfl

/-- Canonical greedy cyclic-order permutation sorting `(toIcoMod hP 0 (α m), m)`
lexicographically. -/
noncomputable def greedyCyclicOrderPerm {N : ℕ} (P : ℝ) (hP : 0 < P) (α : Fin N → ℝ) :
    Equiv.Perm (Fin N) :=
  Tuple.sort (fun m : Fin N ↦ toIcoMod hP 0 (α m))

/-- Unfolding formula for `greedyCyclicOrderPerm`. -/
theorem greedyCyclicOrderPerm_def {N : ℕ} (P : ℝ) (hP : 0 < P) (α : Fin N → ℝ) :
    greedyCyclicOrderPerm P hP α = Tuple.sort (fun m : Fin N ↦ toIcoMod hP 0 (α m)) := by rfl

/-- `greedyCyclicOrderPerm` satisfies `IsGreedyCyclicOrderPerm` for all `N` and `α`. -/
theorem isGreedyCyclicOrderPerm_greedyCyclicOrderPerm {N : ℕ} (P : ℝ) (hP : 0 < P)
    (α : Fin N → ℝ) :
    IsGreedyCyclicOrderPerm P hP α (greedyCyclicOrderPerm P hP α) := by
  intro k hk m hunvis
  set f : Fin N → ℝ := fun n ↦ toIcoMod hP 0 (α n)
  set π := Tuple.sort f
  change modOffset P hP α (π ⟨k, Nat.lt_of_succ_lt hk⟩) (π ⟨k + 1, hk⟩) ≤
      modOffset P hP α (π ⟨k, Nat.lt_of_succ_lt hk⟩) m ∧
      (modOffset P hP α (π ⟨k, Nat.lt_of_succ_lt hk⟩) m ≤
        modOffset P hP α (π ⟨k, Nat.lt_of_succ_lt hk⟩) (π ⟨k + 1, hk⟩) →
          π ⟨k + 1, hk⟩ ≤ m)
  let r : Fin N := π.symm m
  have hm_eq : m = π r := (π.apply_symm_apply m).symm
  have hr_gt : k < r.val := by
    by_contra hle
    push Not at hle
    exact hunvis r hle hm_eq
  have hk_le_succ : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N) ≤ ⟨k + 1, hk⟩ := by
    simp [Fin.le_def]
  have hsucc_le_r : (⟨k + 1, hk⟩ : Fin N) ≤ r := by
    simp [Fin.le_def]; omega
  have hmono : Monotone (f ∘ π) := Tuple.monotone_sort f
  have hf1 : toIcoMod hP 0 (α (π ⟨k, Nat.lt_of_succ_lt hk⟩)) ≤
      toIcoMod hP 0 (α (π ⟨k + 1, hk⟩)) := hmono hk_le_succ
  have hf2 : toIcoMod hP 0 (α (π ⟨k + 1, hk⟩)) ≤ toIcoMod hP 0 (α (π r)) := hmono hsucc_le_r
  have hf12 : toIcoMod hP 0 (α (π ⟨k, Nat.lt_of_succ_lt hk⟩)) ≤
      toIcoMod hP 0 (α (π r)) := hf1.trans hf2
  rw [hm_eq, modOffset_eq_ite hP α, modOffset_eq_ite hP α]
  simp only [hf1, hf12, ↓reduceIte]
  refine ⟨by linarith, fun hle ↦ ?_⟩
  have hfeq : f (π ⟨k + 1, hk⟩) = f (π r) := by dsimp [f]; linarith
  have hlex : (Tuple.graphEquiv₂ f ⟨k + 1, hk⟩ : ℝ ×ₗ Fin N) ≤
      (Tuple.graphEquiv₂ f r : ℝ ×ₗ Fin N) :=
    (Tuple.graphEquiv₂ f).monotone hsucc_le_r
  rw [Tuple.graphEquiv₂_apply, Tuple.graphEquiv₂_apply] at hlex
  rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨_, hidx⟩
  · have hlt' : f (π ⟨k + 1, hk⟩) < f (π r) := hlt
    exact absurd hlt' (hfeq ▸ lt_irrefl _)
  · exact hidx

/-- Existence of a greedy cyclic-order permutation for any `N : ℕ` and `P`-periodic offsets `α`. -/
theorem exists_isGreedyCyclicOrderPerm {N : ℕ} (P : ℝ) (hP : 0 < P) (α : Fin N → ℝ) :
    ∃ σ : Equiv.Perm (Fin N), IsGreedyCyclicOrderPerm P hP α σ :=
  ⟨greedyCyclicOrderPerm P hP α, isGreedyCyclicOrderPerm_greedyCyclicOrderPerm P hP α⟩

private lemma injective_toIcoMod_of_injective_addCircle {N : ℕ} {P : ℝ} (hP : 0 < P)
    {α : Fin N → ℝ} (hinj : Function.Injective fun n : Fin N ↦ (α n : AddCircle P)) :
    Function.Injective (fun n : Fin N ↦ toIcoMod hP 0 (α n)) := by
  intro m n heq
  dsimp only at heq
  apply hinj
  dsimp only
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨toIcoDiv hP 0 (α m) - toIcoDiv hP 0 (α n), ?_⟩
  have hm := toIcoMod_add_toIcoDiv_zsmul hP 0 (α m)
  have hn := toIcoMod_add_toIcoDiv_zsmul hP 0 (α n)
  rw [sub_zsmul]; linarith

private lemma strictMono_circle_modOffset {N : ℕ} {P : ℝ} (hP : 0 < P)
    {α : Fin N → ℝ} (hinj : Function.Injective fun n : Fin N ↦ (α n : AddCircle P))
    (i : Fin N) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ < k₂) (hk₂ : k₂ < N) :
    modOffset P hP α (greedyCyclicOrderPerm P hP α i)
      (greedyCyclicOrderPerm P hP α (i + ⟨k₁, lt_trans hk₁₂ hk₂⟩)) <
      modOffset P hP α (greedyCyclicOrderPerm P hP α i)
        (greedyCyclicOrderPerm P hP α (i + ⟨k₂, hk₂⟩)) := by
  set π := greedyCyclicOrderPerm P hP α
  let f : Fin N → ℝ := fun n ↦ toIcoMod hP 0 (α n)
  have hb_strict : StrictMono (f ∘ π) :=
    (Tuple.monotone_sort f).strictMono_of_injective
      ((injective_toIcoMod_of_injective_addCircle hP hinj).comp π.injective)
  let j₁ : Fin N := i + ⟨k₁, lt_trans hk₁₂ hk₂⟩
  let j₂ : Fin N := i + ⟨k₂, hk₂⟩
  have hj₁_val : j₁.val = (i.val + k₁) % N := Fin.val_add i ⟨k₁, lt_trans hk₁₂ hk₂⟩
  have hj₂_val : j₂.val = (i.val + k₂) % N := Fin.val_add i ⟨k₂, hk₂⟩
  have hi_lt : i.val < N := i.isLt
  have hmem_j₁ := toIcoMod_mem_Ico' hP (α (π j₁))
  have hmem_j₂ := toIcoMod_mem_Ico' hP (α (π j₂))
  rw [modOffset_eq_ite hP α, modOffset_eq_ite hP α]
  by_cases h2 : i.val + k₂ < N
  · have h1 : i.val + k₁ < N := by omega
    rw [Nat.mod_eq_of_lt h1] at hj₁_val
    rw [Nat.mod_eq_of_lt h2] at hj₂_val
    have hij₁ : i < j₁ := by rw [Fin.lt_def, hj₁_val]; omega
    have hj₁₂ : j₁ < j₂ := by rw [Fin.lt_def, hj₁_val, hj₂_val]; omega
    have hbi₁ : f (π i) < f (π j₁) := hb_strict hij₁
    have hbj₁₂ : f (π j₁) < f (π j₂) := hb_strict hj₁₂
    dsimp only [f] at hbi₁ hbj₁₂
    split_ifs <;> linarith
  · have hmod2 : (i.val + k₂) % N = i.val + k₂ - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod2] at hj₂_val
    by_cases h1 : i.val + k₁ < N
    · rw [Nat.mod_eq_of_lt h1] at hj₁_val
      have hij₁ : i < j₁ := by rw [Fin.lt_def, hj₁_val]; omega
      have hj₂i : j₂ < i := by rw [Fin.lt_def, hj₂_val]; omega
      have hbi₁ : f (π i) < f (π j₁) := hb_strict hij₁
      have hbj₂i : f (π j₂) < f (π i) := hb_strict hj₂i
      dsimp only [f] at hbi₁ hbj₂i
      split_ifs <;> linarith [hmem_j₁.2, hmem_j₂.1]
    · have hmod1 : (i.val + k₁) % N = i.val + k₁ - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod1] at hj₁_val
      have hj₁₂ : j₁ < j₂ := by rw [Fin.lt_def, hj₁_val, hj₂_val]; omega
      have hj₂i : j₂ < i := by rw [Fin.lt_def, hj₂_val]; omega
      have hbj₁₂ : f (π j₁) < f (π j₂) := hb_strict hj₁₂
      have hbj₂i : f (π j₂) < f (π i) := hb_strict hj₂i
      dsimp only [f] at hbj₁₂ hbj₂i
      split_ifs <;> linarith

private lemma eq_shift_greedyCyclicOrderPerm {N : ℕ} [NeZero N] {P : ℝ} (hP : 0 < P)
    {α : Fin N → ℝ} (hinj : Function.Injective fun n : Fin N ↦ (α n : AddCircle P))
    {σ : Equiv.Perm (Fin N)} (hσ : IsGreedyCyclicOrderPerm P hP α σ) :
    ∀ n : Fin N,
      σ n = greedyCyclicOrderPerm P hP α ((greedyCyclicOrderPerm P hP α).symm (σ 0) + n) := by
  set π := greedyCyclicOrderPerm P hP α
  set d₀ : Fin N := π.symm (σ 0)
  suffices h : ∀ k : ℕ, ∀ hk : k < N, σ ⟨k, hk⟩ = π (d₀ + ⟨k, hk⟩) from fun n ↦ h n.val n.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases k with _ | k'
    · change σ 0 = π (d₀ + 0)
      rw [add_zero, Equiv.apply_symm_apply]
    · have hk' : k' < N := Nat.lt_of_succ_lt hk
      have hprev : σ ⟨k', hk'⟩ = π (d₀ + ⟨k', hk'⟩) := ih k' (Nat.lt_succ_self k') hk'
      let r_fin : Fin N := π.symm (σ ⟨k' + 1, hk⟩) - d₀
      have hr_lt : r_fin.val < N := r_fin.isLt
      have hm_eq : σ ⟨k' + 1, hk⟩ = π (d₀ + r_fin) := by simp [r_fin, add_sub_cancel]
      have hr_gt : k' < r_fin.val := by
        by_contra hle; push Not at hle
        have hprev_r := ih r_fin.val (lt_of_le_of_lt hle (Nat.lt_succ_self k')) hr_lt
        change σ r_fin = π (d₀ + r_fin) at hprev_r
        rw [← hm_eq] at hprev_r
        have : r_fin.val = k' + 1 := congrArg Fin.val (σ.injective hprev_r)
        omega
      let cand : Fin N := π (d₀ + ⟨k' + 1, hk⟩)
      have hcand_unvis : ∀ j : Fin N, j.val ≤ k' → cand ≠ σ j := by
        intro j hj hcand_eq
        have hj_eq := ih j.val (lt_of_le_of_lt hj (Nat.lt_succ_self k')) j.isLt
        change σ j = π (d₀ + j) at hj_eq
        rw [hj_eq] at hcand_eq
        have : k' + 1 = j.val := congrArg Fin.val (add_left_cancel (π.injective hcand_eq))
        omega
      have hmin := (hσ k' hk cand hcand_unvis).1
      by_contra hne
      have hr_ne : r_fin.val ≠ k' + 1 := fun hr_val ↦
        hne (hm_eq.trans (congrArg (fun x ↦ π (d₀ + x)) (Fin.ext hr_val)))
      have hr_gt1 : 1 < r_fin.val - k' := by omega
      have hr_sub_lt : r_fin.val - k' < N := by omega
      have hcand_step : d₀ + ⟨k' + 1, hk⟩ =
          (d₀ + ⟨k', hk'⟩) + ⟨1, lt_trans hr_gt1 hr_sub_lt⟩ := by
        rw [add_assoc]; congr 1; apply Fin.ext; simp only [Fin.val_add]; rw [Nat.mod_eq_of_lt hk]
      have hm_step : d₀ + r_fin = (d₀ + ⟨k', hk'⟩) + ⟨r_fin.val - k', hr_sub_lt⟩ := by
        rw [add_assoc]; congr 1; apply Fin.ext; simp only [Fin.val_add]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hstrict := strictMono_circle_modOffset hP hinj (d₀ + ⟨k', hk'⟩) (le_refl 1)
        hr_gt1 hr_sub_lt
      rw [← hcand_step, ← hm_step, ← hm_eq, ← hprev] at hstrict
      linarith

/-- Uniqueness of greedy cyclic-order permutations up to cyclic shifts whenever the offsets are
pairwise distinct in `AddCircle P`. -/
theorem isGreedyCyclicOrderPerm_unique_up_to_shift {N : ℕ} [NeZero N] {P : ℝ} (hP : 0 < P)
    {α : Fin N → ℝ} (hinj : Function.Injective fun n : Fin N ↦ (α n : AddCircle P))
    {σ σ' : Equiv.Perm (Fin N)} (hσ : IsGreedyCyclicOrderPerm P hP α σ)
    (hσ' : IsGreedyCyclicOrderPerm P hP α σ') :
    ∃ d : Fin N, ∀ n : Fin N, σ' n = σ (d + n) := by
  set π := greedyCyclicOrderPerm P hP α
  have h1 := eq_shift_greedyCyclicOrderPerm hP hinj hσ
  have h2 := eq_shift_greedyCyclicOrderPerm hP hinj hσ'
  refine ⟨π.symm (σ' 0) - π.symm (σ 0), fun n ↦ ?_⟩
  rw [h2 n, h1 (π.symm (σ' 0) - π.symm (σ 0) + n)]
  congr 1; abel

end Papers.arxiv_2409_12102
