/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Bruna, Julià Cufí, Agustí Reventós,
   "On some relations between the Perimeter, the Area and the Visual Angle of a Convex Set",
   arXiv:2404.08349v1, https://arxiv.org/abs/2404.08349v1, DOI:
   https://doi.org/10.1515/advgeom-2024-0036. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2404_08349.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Rat.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2404_08349.FourierIsoptic
import Papers.arxiv_2404_08349.VisualAngle
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Isotopic Circles of Planar Convex Sets

This module formalizes Section 5 of J. Bruna, J. Cufí, and A. Reventós, *On some relations
between the Perimeter, the Area and the Visual Angle of a Convex Set* (`arXiv:2404.08349`):

* Green's periodicity and rational-angle classification theorem for non-circular convex curves
  admitting an isotopic circle, proved directly via Fourier coefficients of `arccos (h(φ) / R)`.
* The `α = π / 2` isotopic-circle characterization, its Fourier-coefficient criterion for `h²`,
  and the explicit non-disc, non-ellipse example
  `h(φ) = √(15 + 9 cos² φ + 4 sin² φ + cos(6φ))` with isotopic circle `C_{π/2}` of radius `√43`.
* Theorem 5.1: every convex set of constant width having an isotopic circle is a disc.
* Theorem 5.2 and exact identity (0403f): if `K` has an isotopic circle `C_α` of radius `R`, then
  `area(K) ≤ π R² sin²(α / 2)`.
* Theorem 5.3 and exact identity (0403e): if `K` has an isotopic circle `C_α` of radius `R`, then
  `perimeter(K) ≤ 2 π R sin(α / 2)`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Geometry MeasureTheory Metric Set
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2404_08349

/-! ### Private Helpers -/

private theorem two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private theorem fourier_coe_two_pi (n : ℤ) (φ : ℝ) :
    (fourier n (φ : AddCircle (2 * Real.pi - 0)) : ℂ) =
      Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) := by
  rw [fourier_coe_apply, sub_zero]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  congr 1; push_cast; field_simp [hpi]

private theorem fourierCoeffOn_shift {u : ℝ → ℂ} (hper : Function.Periodic u (2 * Real.pi))
    (c : ℝ) (k : ℤ) :
    fourierCoeffOn two_pi_pos (fun φ ↦ u (φ + c)) k =
      Complex.exp (Complex.I * (k : ℂ) * (c : ℂ)) * fourierCoeffOn two_pi_pos u k := by
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  simp only [sub_zero, Complex.real_smul, smul_eq_mul]
  let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (t : ℂ)) * u t
  have hg_per : Function.Periodic g (2 * Real.pi) := fun t ↦ by
    simp only [g, hper t]; congr 1
    rw [show Complex.I * ((-k : ℤ) : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * ((-k : ℤ) : ℂ) * (t : ℂ) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [show (fun φ : ℝ ↦ (fourier (-k) (φ : AddCircle (2 * Real.pi - 0)) : ℂ) * u (φ + c)) =
        fun φ ↦ Complex.exp (Complex.I * (k : ℂ) * (c : ℂ)) * g (φ + c) from
      funext fun φ ↦ by
        rw [fourier_coe_two_pi]; simp only [g, ← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right g c, zero_add,
    show ∫ x in c..(2 * Real.pi + c), g x = ∫ x in (0 : ℝ)..(2 * Real.pi), g x by
      simpa [add_comm c (2 * Real.pi)] using hg_per.intervalIntegral_add_eq c 0,
    show g = fun φ : ℝ ↦ (fourier (-k) (φ : AddCircle (2 * Real.pi - 0)) : ℂ) * u φ from
      funext fun φ ↦ by rw [fourier_coe_two_pi]]; ring

private theorem eq_of_fourierCoeffOn_eq_of_periodic {u v : ℝ → ℂ} (hu : Continuous u)
    (hv : Continuous v) (hpu : Function.Periodic u (2 * Real.pi))
    (hpv : Function.Periodic v (2 * Real.pi))
    (h : ∀ k : ℤ, fourierCoeffOn two_pi_pos u k = fourierCoeffOn two_pi_pos v k) (φ : ℝ) :
    u φ = v φ := by
  have heqOn := TauCeti.eqOn_Icc_of_fourierCoeffOn_eq two_pi_pos hu.continuousOn hv.continuousOn h
  let m : ℤ := ⌊φ / (2 * Real.pi)⌋
  set s : ℝ := φ - (m : ℝ) * (2 * Real.pi)
  have hs : s ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨by linarith [(le_div_iff₀ two_pi_pos).mp (Int.floor_le (φ / (2 * Real.pi)))],
     by linarith [(div_lt_iff₀ two_pi_pos).mp (Int.lt_floor_add_one (φ / (2 * Real.pi)))]⟩
  have hφ : φ = s + (m : ℝ) * (2 * Real.pi) := by dsimp [s]; ring
  rw [hφ, hpu.int_mul m s, hpv.int_mul m s]
  exact heqOn hs

private theorem exp_I_mul_eq_neg_one_iff (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = -1 ↔ ∃ j : ℤ, θ = (2 * (j : ℝ) + 1) * Real.pi := by
  have hneg : (-1 : ℂ) = Complex.exp (Complex.I * (Real.pi : ℂ)) := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  rw [hneg, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hC : (θ : ℂ) = ((2 * (j : ℝ) + 1) * Real.pi : ℂ) := by
      apply mul_left_cancel₀ hI
      push_cast; linear_combination hj
    exact_mod_cast hC
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    push_cast; ring

private theorem abs_h_lt_of_isIsotopicCircle_zero {γ : SupportConvexCurve} {α R : ℝ}
    (hiso : IsIsotopicCircle γ α 0 R) (φ : ℝ) : |γ.h φ| < R := by
  have hRpos := (isIsotopicCircle_iff.mp hiso).2.2.1
  have hlt := h_sq_add_deriv_sq_lt_of_isIsotopicCircle_zero γ hiso φ
  nlinarith [sq_nonneg (deriv γ.h φ), sq_abs (γ.h φ), abs_nonneg (γ.h φ)]

private theorem cos_arccos_h_div {γ : SupportConvexCurve} {α R : ℝ}
    (hiso : IsIsotopicCircle γ α 0 R) (φ : ℝ) :
    R * Real.cos (Real.arccos (γ.h φ / R)) = γ.h φ := by
  have hRpos := (isIsotopicCircle_iff.mp hiso).2.2.1
  have habs := abs_h_lt_of_isIsotopicCircle_zero hiso φ
  have h1 : -1 ≤ γ.h φ / R := by rw [le_div_iff₀ hRpos]; linarith [(abs_lt.mp habs).1]
  have h2 : γ.h φ / R ≤ 1 := by rw [div_le_iff₀ hRpos]; linarith [(abs_lt.mp habs).2]
  rw [Real.cos_arccos h1 h2, mul_div_cancel₀ _ hRpos.ne']

private theorem body_subset_ball_of_sq_lt {γ : SupportConvexCurve} {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ φ, γ.h φ ^ 2 + deriv γ.h φ ^ 2 < R ^ 2) : γ.body ⊆ Metric.ball 0 R := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero]; exact hRpos
  · let z : ℂ := toComplex x
    have hz_ne : z ≠ 0 := fun h0 ↦ by
      dsimp only [z] at h0
      exact hx0 (norm_eq_zero.mp (by rw [← norm_toComplex x, h0, norm_zero]))
    have hinner : ⟪x, unitOuterNormal (Complex.arg z)⟫ = ‖x‖ := by
      rw [inner_finTwo, unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one,
        Complex.cos_arg hz_ne, Complex.sin_arg, norm_toComplex, toComplex_re, toComplex_im]
      field_simp [(norm_pos_iff.mpr hx0).ne']
      nlinarith [norm_sq_finTwo x]
    have hle : ‖x‖ ≤ γ.h (Complex.arg z) :=
      hinner ▸ (SupportConvexCurve.mem_body.mp hx (Complex.arg z))
    have hlt := hR (Complex.arg z)
    nlinarith [sq_nonneg (deriv γ.h (Complex.arg z)), norm_nonneg x]

private theorem hasSum_reindex_mul {f : ℕ → ℝ} {S : ℝ} {n d : ℕ} (hn : d ≤ n) (hd0 : 0 < d)
    (hf : HasSum f S) (hzero : ∀ k : ℕ, ¬ n ∣ (k + d) → f k = 0) :
    HasSum (fun μ : ℕ ↦ f ((μ + 1) * n - d)) S := by
  have hn0 : 0 < n := lt_of_lt_of_le hd0 hn
  let ι : ℕ → ℕ := fun μ ↦ (μ + 1) * n - d
  have hge : ∀ μ : ℕ, d ≤ (μ + 1) * n := fun μ ↦ le_trans hn (Nat.le_mul_of_pos_left n (by omega))
  have hinj : Function.Injective ι := fun μ₁ μ₂ h ↦ by
    have h1 : (μ₁ + 1) * n = (μ₂ + 1) * n := by
      have := congrArg (· + d) h
      dsimp only [ι] at this
      rwa [Nat.sub_add_cancel (hge μ₁), Nat.sub_add_cancel (hge μ₂)] at this
    exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_right hn0 h1)
  refine (hinj.hasSum_iff (f := f) fun k hk ↦ ?_).mpr hf
  apply hzero k
  rintro ⟨q, hq⟩
  have hq0 : 0 < q := by
    by_contra h0
    have hq' : q = 0 := by omega
    rw [hq', mul_zero] at hq
    omega
  refine hk ⟨q - 1, ?_⟩
  dsimp only [ι]
  have hmul : (q - 1 + 1) * n = k + d := by rw [Nat.sub_add_cancel hq0, mul_comm, hq]
  omega

/-! ### 1. Green's Periodicity and Rational-Angle Classification Theorem -/

/-- If `γ` has an isotopic circle `C_α` centered at the origin, then `γ.h` is `2α`-periodic
(Green 1950). -/
theorem periodic_two_alpha_of_isIsotopicCircle_zero {γ : SupportConvexCurve} {α R : ℝ}
    (hiso : IsIsotopicCircle γ α 0 R) : Function.Periodic γ.h (2 * α) := by
  intro φ
  set β : ℝ := Real.pi - α
  let g : ℝ → ℝ := fun ψ ↦ Real.arccos (γ.h ψ / R)
  have hg_add : ∀ ψ, g ψ + g (ψ + β) = β := fun ψ ↦ by
    dsimp only [g, β]
    simpa [add_sub_assoc] using arccos_add_arccos_of_isIsotopicCircle_zero γ hiso ψ
  have hg_2β : ∀ ψ, g (ψ + 2 * β) = g ψ := fun ψ ↦ by
    have h1 := hg_add ψ
    have h2 := hg_add (ψ + β)
    rw [show ψ + β + β = ψ + 2 * β by ring] at h2
    linarith
  have hg_2pi : ∀ ψ, g (ψ + 2 * Real.pi) = g ψ := fun ψ ↦ by
    dsimp only [g]; rw [γ.periodic_h ψ]
  have hg_2α : g (φ + 2 * α) = g φ := by
    calc g (φ + 2 * α) = g ((φ + 2 * α) + 2 * β) := (hg_2β (φ + 2 * α)).symm
      _ = g (φ + 2 * Real.pi) := by congr 1; dsimp only [β]; ring
      _ = g φ := hg_2pi φ
  calc γ.h (φ + 2 * α) = R * Real.cos (g (φ + 2 * α)) := (cos_arccos_h_div hiso _).symm
    _ = R * Real.cos (g φ) := by rw [hg_2α]
    _ = γ.h φ := cos_arccos_h_div hiso φ

/-- Green's rational-angle classification theorem (1950): if a non-circular convex curve `γ` has
an isotopic circle `C_α` centered at the origin, then `α = π - (m / n) π` with `0 < m < n`,
`Nat.Coprime m n`, `Odd m`, and `γ.h` is `(2π / n)`-periodic. -/
theorem green_classification_of_isIsotopicCircle_zero {γ : SupportConvexCurve} {α R : ℝ}
    (hiso : IsIsotopicCircle γ α 0 R) (hnc : ¬ γ.IsCircle) :
    ∃ m n : ℕ, 0 < m ∧ m < n ∧ Nat.Coprime m n ∧ Odd m ∧
      α = Real.pi - (m : ℝ) / (n : ℝ) * Real.pi ∧
      Function.Periodic γ.h (2 * Real.pi / n) := by
  rcases isIsotopicCircle_iff.mp hiso with ⟨hα0, hαpi, hRpos, _⟩
  set β : ℝ := Real.pi - α
  have hβ0 : 0 < β := sub_pos.mpr hαpi
  have hβpi : β < Real.pi := sub_lt_self Real.pi hα0
  let g : ℝ → ℝ := fun φ ↦ Real.arccos (γ.h φ / R)
  let u : ℝ → ℂ := fun φ ↦ ((g φ - β / 2 : ℝ) : ℂ)
  have hu_cont : Continuous u := Complex.continuous_ofReal.comp
    ((Real.continuous_arccos.comp (γ.continuous_h.div_const R)).sub continuous_const)
  have hu_per : Function.Periodic u (2 * Real.pi) := fun φ ↦ by
    dsimp only [u, g]; rw [γ.periodic_h φ]
  have hu_neg : ∀ φ, u (φ + β) = -u φ := fun φ ↦ by
    have hadd : g φ + g (φ + β) = β := by
      dsimp only [g, β]
      simpa [add_sub_assoc] using arccos_add_arccos_of_isIsotopicCircle_zero γ hiso φ
    dsimp only [u]; rw [← Complex.ofReal_neg]; congr 1; linarith
  have hfc_eq : ∀ k : ℤ,
      (Complex.exp (Complex.I * (k : ℂ) * (β : ℂ)) + 1) * fourierCoeffOn two_pi_pos u k = 0 := by
    intro k
    have hsh := fourierCoeffOn_shift hu_per β k
    have hneg_fc : fourierCoeffOn two_pi_pos (fun φ ↦ u (φ + β)) k =
        -fourierCoeffOn two_pi_pos u k := by
      have hfun : (fun φ ↦ u (φ + β)) = fun φ ↦ (-1 : ℂ) * u φ := funext fun φ ↦ by
        rw [hu_neg φ, neg_one_mul]
      rw [hfun, fourierCoeffOn.const_mul]; ring
    linear_combination hsh.symm.trans hneg_fc
  have hex_k : ∃ k : ℤ, fourierCoeffOn two_pi_pos u k ≠ 0 := by
    by_contra hall; push Not at hall
    have hu0 : ∀ φ, u φ = 0 := fun φ ↦
      eq_of_fourierCoeffOn_eq_of_periodic hu_cont continuous_const hu_per
        (fun _ ↦ rfl) (fun k ↦ by
          rw [hall k, fourierCoeffOn_eq_integral]
          simp) φ
    have hcos_pos : 0 < Real.cos (β / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    apply hnc
    rw [SupportConvexCurve.isCircle_iff_exists_affine_trig]
    refine ⟨0, 0, R * Real.cos (β / 2), mul_pos hRpos hcos_pos, fun φ ↦ ?_⟩
    have hgφ : g φ = β / 2 := by
      have h0 := hu0 φ
      dsimp only [u] at h0
      have hr : g φ - β / 2 = 0 := by exact_mod_cast h0
      linarith
    have hh := cos_arccos_h_div hiso φ
    change R * Real.cos (g φ) = γ.h φ at hh
    rw [hgφ] at hh
    linarith
  have hk_odd_pi : ∀ k : ℤ, fourierCoeffOn two_pi_pos u k ≠ 0 →
      ∃ j : ℤ, (k : ℝ) * β = (2 * (j : ℝ) + 1) * Real.pi := by
    intro k hk
    have hexp : Complex.exp (Complex.I * (((k : ℝ) * β : ℝ) : ℂ)) = -1 := by
      have h0 := (mul_eq_zero.mp (hfc_eq k)).resolve_right hk
      rw [show Complex.I * (((k : ℝ) * β : ℝ) : ℂ) = Complex.I * (k : ℂ) * (β : ℂ) by
        push_cast; ring]
      exact eq_neg_of_add_eq_zero_left h0
    exact (exp_I_mul_eq_neg_one_iff ((k : ℝ) * β)).mp hexp
  obtain ⟨k₀, hk₀⟩ := hex_k
  obtain ⟨j₀, hj₀⟩ := hk_odd_pi k₀ hk₀
  have hk₀_ne : k₀ ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul] at hj₀
    have hne : (2 * (j₀ : ℝ) + 1) ≠ 0 := by
      intro h0
      have hZ : (2 * j₀ + 1 : ℤ) = 0 := by exact_mod_cast h0
      omega
    exact (mul_ne_zero hne Real.pi_ne_zero) hj₀.symm
  let q : ℚ := (2 * j₀ + 1 : ℚ) / (k₀ : ℚ)
  have hq_real : (q : ℝ) = β / Real.pi := by
    dsimp only [q]
    push_cast
    have hk₀R : (k₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk₀_ne
    field_simp [hk₀R, Real.pi_ne_zero]
    linarith [hj₀]
  have hq_pos : (0 : ℚ) < q := by
    have : (0 : ℝ) < (q : ℝ) := by rw [hq_real]; exact div_pos hβ0 Real.pi_pos
    exact_mod_cast this
  have hq_lt : q < 1 := by
    have : (q : ℝ) < 1 := by rw [hq_real, div_lt_one Real.pi_pos]; exact hβpi
    exact_mod_cast this
  let m : ℕ := q.num.toNat
  let n : ℕ := q.den
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hm_cast : (m : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := q.den_pos
  have hcop : Nat.Coprime m n := by
    have hred := q.reduced
    have habs : q.num.natAbs = m := by omega
    rwa [habs] at hred
  have hmn_real : (m : ℝ) / (n : ℝ) = β / Real.pi := by
    have hmR : (m : ℝ) = (q.num : ℝ) := by exact_mod_cast hm_cast
    rw [← hq_real, ← Rat.num_div_den q]
    push_cast; rw [hmR]
  have hβ_eq : β = (m : ℝ) / (n : ℝ) * Real.pi := by
    rw [hmn_real, div_mul_cancel₀ _ Real.pi_ne_zero]
  have hmn : m < n := by
    have h1 : (m : ℝ) / (n : ℝ) < 1 := by rw [hmn_real, div_lt_one Real.pi_pos]; exact hβpi
    have h2 : (m : ℝ) < (n : ℝ) := (div_lt_one (Nat.cast_pos.mpr hn_pos)).mp h1
    exact_mod_cast h2
  have hdvd_and_odd : ∀ k : ℤ, fourierCoeffOn two_pi_pos u k ≠ 0 →
      (n : ℤ) ∣ k ∧ Odd m := by
    intro k hk
    obtain ⟨j, hj⟩ := hk_odd_pi k hk
    rw [hβ_eq] at hj
    have hkm : (k : ℤ) * (m : ℤ) = (2 * j + 1) * (n : ℤ) := by
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hR : (k : ℝ) * (m : ℝ) = (2 * (j : ℝ) + 1) * (n : ℝ) := by
        have h1 : (k : ℝ) * (m : ℝ) / (n : ℝ) = 2 * (j : ℝ) + 1 :=
          mul_right_cancel₀ Real.pi_ne_zero (by linear_combination hj)
        exact (div_eq_iff hnR).mp h1
      exact_mod_cast hR
    have hdvd_km : (n : ℤ) ∣ k * (m : ℤ) := ⟨2 * j + 1, by linarith⟩
    have hcopZ : IsCoprime (n : ℤ) (m : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcop.symm)
    have hdvd_k : (n : ℤ) ∣ k := hcopZ.dvd_of_dvd_mul_right hdvd_km
    obtain ⟨r, hr⟩ := hdvd_k
    have hrm : r * (m : ℤ) = 2 * j + 1 := by
      have hnZ : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      apply mul_left_cancel₀ hnZ
      rw [hr] at hkm
      linarith
    have hmodd : Odd m := by
      rw [Nat.odd_iff]
      by_contra hne
      have hev : (m : ℤ) % 2 = 0 := by omega
      have h1 : (r * (m : ℤ)) % 2 = 0 := by rw [Int.mul_emod, hev, mul_zero, Int.zero_emod]
      omega
    exact ⟨⟨r, hr⟩, hmodd⟩
  have hmodd : Odd m := (hdvd_and_odd k₀ hk₀).2
  have hu_per_n : Function.Periodic u (2 * Real.pi / n) := by
    intro φ
    apply eq_of_fourierCoeffOn_eq_of_periodic (u := fun ψ ↦ u (ψ + 2 * Real.pi / n))
      (hu_cont.comp (continuous_id.add continuous_const)) hu_cont
      (fun ψ ↦ by
        change u (ψ + 2 * Real.pi + 2 * Real.pi / n) = u (ψ + 2 * Real.pi / n)
        rw [show ψ + 2 * Real.pi + 2 * Real.pi / n = (ψ + 2 * Real.pi / n) + 2 * Real.pi by ring,
          hu_per])
      hu_per
    intro k
    rw [fourierCoeffOn_shift hu_per (2 * Real.pi / n) k]
    by_cases hk : fourierCoeffOn two_pi_pos u k = 0
    · rw [hk, mul_zero]
    · obtain ⟨r, hr⟩ := (hdvd_and_odd k hk).1
      have hexp : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi / n : ℝ) : ℂ)) = 1 := by
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        rw [show Complex.I * (k : ℂ) * ((2 * Real.pi / n : ℝ) : ℂ) =
            (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          have hkC : (k : ℂ) = (n : ℂ) * (r : ℂ) := by exact_mod_cast hr
          rw [hkC]; push_cast; field_simp [hnC]]
        exact Complex.exp_int_mul_two_pi_mul_I r
      rw [hexp, one_mul]
  have hh_per_n : Function.Periodic γ.h (2 * Real.pi / n) := by
    intro φ
    have huφ := hu_per_n φ
    have hgφ : g (φ + 2 * Real.pi / n) = g φ := by
      dsimp only [u] at huφ
      have hr : g (φ + 2 * Real.pi / n) - β / 2 = g φ - β / 2 := by exact_mod_cast huφ
      linarith
    calc γ.h (φ + 2 * Real.pi / n) = R * Real.cos (g (φ + 2 * Real.pi / n)) :=
          (cos_arccos_h_div hiso _).symm
      _ = R * Real.cos (g φ) := by rw [hgφ]
      _ = γ.h φ := cos_arccos_h_div hiso φ
  exact ⟨m, n, hm_pos, hmn, hcop, hmodd, by dsimp only [β] at hβ_eq; linarith, hh_per_n⟩

/-! ### 2. Isotopic Circle `C_{π/2}` Characterization and Non-Ellipse Example -/

/-- For `R > 0`, `γ` has an isotopic circle `C_{π/2}` centered at `0` of radius `R` if and only if
`h(φ)² + h(φ + π/2)² = R²` for all `φ`. -/
theorem isIsotopicCircle_pi_div_two_iff {γ : SupportConvexCurve} {R : ℝ} (hRpos : 0 < R) :
    IsIsotopicCircle γ (Real.pi / 2) 0 R ↔
      ∀ φ, γ.h φ ^ 2 + γ.h (φ + Real.pi / 2) ^ 2 = R ^ 2 := by
  constructor
  · intro hiso φ
    have h := fundamental_sq_of_isIsotopicCircle_zero γ hiso φ
    rw [show φ + Real.pi - Real.pi / 2 = φ + Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two] at h
    linarith
  · intro hsq
    have hα : Real.pi / 2 ∈ Set.Ioo 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hper_pi : ∀ φ, γ.h (φ + Real.pi) = γ.h φ := fun φ ↦ by
      have h1 := hsq φ
      have h2 := hsq (φ + Real.pi / 2)
      rw [show φ + Real.pi / 2 + Real.pi / 2 = φ + Real.pi by ring] at h2
      have hsq_eq : (γ.h (φ + Real.pi) - γ.h φ) * (γ.h (φ + Real.pi) + γ.h φ) = 0 := by linarith
      have hw : 0 < γ.h φ + γ.h (φ + Real.pi) := by simpa [width_apply] using width_pos γ φ
      have hsub0 := (mul_eq_zero.mp hsq_eq).resolve_right (by linarith)
      linarith
    have hR : ∀ φ, γ.h φ ^ 2 + deriv γ.h φ ^ 2 < R ^ 2 := fun φ ↦ by
      have hr1 := rayLen1_pos γ hα φ
      rw [rayLen1_def, show φ + Real.pi - Real.pi / 2 = φ + Real.pi / 2 by ring,
        Real.cos_pi_div_two, Real.sin_pi_div_two] at hr1
      have hr2 := rayLen2_pos γ hα (φ - Real.pi / 2)
      rw [rayLen2_def, show φ - Real.pi / 2 + Real.pi - Real.pi / 2 = φ by ring,
        Real.cos_pi_div_two, Real.sin_pi_div_two] at hr2
      have hsh : γ.h (φ - Real.pi / 2) = γ.h (φ + Real.pi / 2) := by
        have := hper_pi (φ - Real.pi / 2)
        rw [show φ - Real.pi / 2 + Real.pi = φ + Real.pi / 2 by ring] at this
        exact this.symm
      rw [hsh] at hr2
      have hd_lt : deriv γ.h φ < γ.h (φ + Real.pi / 2) := by linarith
      have hd_gt : -γ.h (φ + Real.pi / 2) < deriv γ.h φ := by linarith
      nlinarith [hsq φ]
    have hsub : γ.body ⊆ Metric.ball 0 R := body_subset_ball_of_sq_lt hRpos hR
    have habs : ∀ ψ, |γ.h ψ| ≤ R := fun ψ ↦ by
      nlinarith [hR ψ, sq_nonneg (deriv γ.h ψ), sq_abs (γ.h ψ), abs_nonneg (γ.h ψ)]
    rw [isIsotopicCircle_iff]
    refine ⟨hα.1, hα.2, hRpos, ?_⟩
    ext P
    constructor
    · intro hP
      rw [isotopicSet_eq_range γ hα] at hP
      obtain ⟨φ, rfl⟩ := hP
      rw [Metric.mem_sphere, dist_zero_right]
      have hnorm := norm_isotopicPoint_sq γ hα φ
      rw [show φ + Real.pi - Real.pi / 2 = φ + Real.pi / 2 by ring,
        Real.cos_pi_div_two, Real.sin_pi_div_two] at hnorm
      have hsqP : ‖isotopicPoint γ φ (Real.pi / 2)‖ ^ 2 = R ^ 2 := by linarith [hsq φ]
      nlinarith [norm_nonneg (isotopicPoint γ φ (Real.pi / 2))]
    · intro hP
      rw [Metric.mem_sphere, dist_zero_right] at hP
      have hP_notMem : P ∉ γ.body := fun hmem ↦ by
        have hlt : ‖P‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hsub hmem
        linarith
      obtain ⟨⟨φ, α⟩, ⟨⟨_, hα'⟩, hPeq⟩, _⟩ := exists_unique_isotopicPoint_of_notMem_body γ hP_notMem
      have hQ_eq : ∀ {α₁ : ℝ}, α₁ ∈ Set.Ioo 0 Real.pi →
          ‖isotopicPoint γ φ α₁‖ = R → isotopicPoint γ φ α₁ = supportParamPoint γ R φ := by
        intro α₁ hα₁ hnorm
        set Q := isotopicPoint γ φ α₁
        have hu : ⟪Q, unitOuterNormal φ⟫ = γ.h φ := inner_isotopicPoint_unitOuterNormal γ hα₁ φ
        have htan_gt : deriv γ.h φ < ⟪Q, unitTangent φ⟫ := by
          have hray := isotopicPoint_eq_point_add_rayLen1 γ hα₁ φ
          have ht : ⟪Q, unitTangent φ⟫ = deriv γ.h φ + rayLen1 γ φ α₁ := by
            dsimp only [Q]
            rw [hray, SupportConvexCurve.point_apply, inner_add_left, inner_add_left,
              inner_smul_left, inner_smul_left, inner_smul_left,
              inner_unitOuterNormal_unitTangent, real_inner_self_eq_norm_sq, norm_unitTangent,
              conj_trivial, conj_trivial, conj_trivial]
            ring
          linarith [rayLen1_pos γ hα₁ φ]
        have hsq_t : ⟪Q, unitTangent φ⟫ ^ 2 = R ^ 2 - γ.h φ ^ 2 := by
          have hbasis : ‖Q‖ ^ 2 = ⟪Q, unitOuterNormal φ⟫ ^ 2 + ⟪Q, unitTangent φ⟫ ^ 2 := by
            rw [norm_sq_finTwo, inner_finTwo, inner_finTwo, unitOuterNormal_ofLp_zero,
              unitOuterNormal_ofLp_one, unitTangent_ofLp_zero, unitTangent_ofLp_one]
            linear_combination -(Q.ofLp 0 ^ 2 + Q.ofLp 1 ^ 2) * Real.cos_sq_add_sin_sq φ
          rw [hnorm, hu] at hbasis; linarith
        have hrt_nn : 0 ≤ R ^ 2 - γ.h φ ^ 2 := by nlinarith [hR φ, sq_nonneg (deriv γ.h φ)]
        have hrt_sq : Real.sqrt (R ^ 2 - γ.h φ ^ 2) ^ 2 = R ^ 2 - γ.h φ ^ 2 :=
          Real.sq_sqrt hrt_nn
        have ht_eq : ⟪Q, unitTangent φ⟫ = Real.sqrt (R ^ 2 - γ.h φ ^ 2) := by
          have hor : ⟪Q, unitTangent φ⟫ = Real.sqrt (R ^ 2 - γ.h φ ^ 2) ∨
              ⟪Q, unitTangent φ⟫ = -Real.sqrt (R ^ 2 - γ.h φ ^ 2) := by
            have h0 : (⟪Q, unitTangent φ⟫ - Real.sqrt (R ^ 2 - γ.h φ ^ 2)) *
                (⟪Q, unitTangent φ⟫ + Real.sqrt (R ^ 2 - γ.h φ ^ 2)) = 0 := by nlinarith
            rcases mul_eq_zero.mp h0 with h1 | h2
            · exact Or.inl (sub_eq_zero.mp h1)
            · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
          refine hor.resolve_right fun hneg ↦ ?_
          nlinarith [hR φ, htan_gt, Real.sqrt_nonneg (R ^ 2 - γ.h φ ^ 2)]
        rw [supportParamPoint_def]
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            unitOuterNormal_ofLp_zero, unitTangent_ofLp_zero]
          rw [← ht_eq, ← hu, inner_finTwo, inner_finTwo, unitOuterNormal_ofLp_zero,
            unitOuterNormal_ofLp_one, unitTangent_ofLp_zero, unitTangent_ofLp_one]
          linear_combination -Q.ofLp 0 * Real.cos_sq_add_sin_sq φ
        · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            unitOuterNormal_ofLp_one, unitTangent_ofLp_one]
          rw [← ht_eq, ← hu, inner_finTwo, inner_finTwo, unitOuterNormal_ofLp_zero,
            unitOuterNormal_ofLp_one, unitTangent_ofLp_zero, unitTangent_ofLp_one]
          linear_combination -Q.ofLp 1 * Real.cos_sq_add_sin_sq φ
      have hnorm2 : ‖isotopicPoint γ φ (Real.pi / 2)‖ = R := by
        have hn := norm_isotopicPoint_sq γ hα φ
        rw [show φ + Real.pi - Real.pi / 2 = φ + Real.pi / 2 by ring,
          Real.cos_pi_div_two, Real.sin_pi_div_two] at hn
        nlinarith [hsq φ, norm_nonneg (isotopicPoint γ φ (Real.pi / 2))]
      have hP_is : P = isotopicPoint γ φ (Real.pi / 2) := by
        rw [← hPeq, hQ_eq hα' (hPeq ▸ hP), ← hQ_eq hα hnorm2]
      rw [isotopicSet_eq_range γ hα]
      exact ⟨φ, hP_is.symm⟩

/-- Fourier characterization of constancy of `h(φ)² + h(φ + π/2)²`: it is constant if and only if
every nonzero complex Fourier coefficient `c_k` of `h²` with `k % 4 ≠ 2` vanishes. -/
theorem exists_h_sq_add_shift_eq_const_iff_fourierCoeffOn (γ : SupportConvexCurve)
    (h2pi : (0 : ℝ) < 2 * Real.pi) :
    (∃ C : ℝ, ∀ φ, γ.h φ ^ 2 + γ.h (φ + Real.pi / 2) ^ 2 = C) ↔
      ∀ k : ℤ, k ≠ 0 → k % 4 ≠ 2 →
        fourierCoeffOn h2pi (fun φ ↦ ((γ.h φ ^ 2 : ℝ) : ℂ)) k = 0 := by
  let f : ℝ → ℂ := fun φ ↦ ((γ.h φ ^ 2 : ℝ) : ℂ)
  let s : ℝ → ℂ := fun φ ↦ f φ + f (φ + Real.pi / 2)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (γ.continuous_h.pow 2)
  have hf_per : Function.Periodic f (2 * Real.pi) := fun φ ↦ by
    dsimp only [f]; rw [γ.periodic_h φ]
  have hs_cont : Continuous s := hf_cont.add (hf_cont.comp (continuous_id.add continuous_const))
  have hs_per : Function.Periodic s (2 * Real.pi) := fun φ ↦ by
    dsimp only [s]; rw [hf_per φ, show φ + 2 * Real.pi + Real.pi / 2 =
      (φ + Real.pi / 2) + 2 * Real.pi by ring, hf_per (φ + Real.pi / 2)]
  have hs_fc : ∀ k : ℤ, fourierCoeffOn h2pi s k =
      (1 + Complex.exp (Complex.I * (k : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))) *
        fourierCoeffOn h2pi f k := fun k ↦ by
    have hf_sh_cont : Continuous (fun φ ↦ f (φ + Real.pi / 2)) :=
      hf_cont.comp (continuous_id.add continuous_const)
    have h1 : fourierCoeffOn h2pi s k =
        fourierCoeffOn h2pi f k + fourierCoeffOn h2pi (fun φ ↦ f (φ + Real.pi / 2)) k :=
      TauCeti.fourierCoeffOn_add h2pi (hf_cont.intervalIntegrable _ _)
        (hf_sh_cont.intervalIntegrable _ _) k
    have h2 := fourierCoeffOn_shift hf_per (Real.pi / 2) k
    have h2' : fourierCoeffOn h2pi (fun φ ↦ f (φ + Real.pi / 2)) k =
        Complex.exp (Complex.I * (k : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
          fourierCoeffOn h2pi f k := h2
    rw [h1, h2']; ring
  have hfac_zero : ∀ k : ℤ,
      1 + Complex.exp (Complex.I * (k : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) = 0 ↔ k % 4 = 2 := by
    intro k
    rw [show 1 + Complex.exp (Complex.I * (k : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) = 0 ↔
        Complex.exp (Complex.I * (((k : ℝ) * (Real.pi / 2) : ℝ) : ℂ)) = -1 by
      rw [show Complex.I * (((k : ℝ) * (Real.pi / 2) : ℝ) : ℂ) =
        Complex.I * (k : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring]
      exact ⟨fun h ↦ eq_neg_of_add_eq_zero_right h, fun h ↦ by rw [h]; ring⟩,
      exp_I_mul_eq_neg_one_iff]
    constructor
    · rintro ⟨j, hj⟩
      have hZ : k = 4 * j + 2 := by
        have hR : (k : ℝ) = 4 * (j : ℝ) + 2 := by
          apply mul_right_cancel₀ Real.pi_ne_zero; linarith
        exact_mod_cast hR
      omega
    · intro hmod
      refine ⟨k / 4, ?_⟩
      have hZ : k = 4 * (k / 4) + 2 := by omega
      have hR : (k : ℝ) = 4 * ((k / 4 : ℤ) : ℝ) + 2 := by exact_mod_cast hZ
      rw [hR]; ring
  constructor
  · rintro ⟨C, hC⟩ k hk0 hmod
    have hs_const : s = fun _ ↦ (C : ℂ) := funext fun φ ↦ by
      dsimp only [s, f]; rw [← Complex.ofReal_add, hC φ]
    have hfc0 : fourierCoeffOn h2pi s k = 0 := by
      rw [hs_const, show (fun _ : ℝ ↦ (C : ℂ)) = fun φ : ℝ ↦ (C : ℂ) *
          fourier 0 (φ : AddCircle (2 * Real.pi - 0)) from funext fun _ ↦ by simp,
        fourierCoeffOn.const_mul, TauCeti.fourierCoeffOn_fourier]
      simp [hk0]
    rw [hs_fc k] at hfc0
    exact (mul_eq_zero.mp hfc0).resolve_left (mt (hfac_zero k).mp hmod)
  · intro hall
    let c₀ : ℝ := (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (γ.h φ ^ 2 + γ.h (φ + Real.pi / 2) ^ 2)
    have hs0 : fourierCoeffOn h2pi s 0 = (c₀ : ℂ) := by
      rw [fourierCoeffOn_eq_integral]
      simp only [neg_zero, fourier_zero, one_smul, sub_zero, Complex.real_smul, s, f,
        ← Complex.ofReal_add, intervalIntegral.integral_ofReal]
      dsimp only [c₀]; push_cast; rw [one_div]
    refine ⟨c₀, fun φ ↦ ?_⟩
    have hsc : s φ = (c₀ : ℂ) := by
      apply eq_of_fourierCoeffOn_eq_of_periodic hs_cont continuous_const hs_per (fun _ ↦ rfl)
      intro k
      have hconst_fc : fourierCoeffOn two_pi_pos (fun _ : ℝ ↦ (c₀ : ℂ)) k =
          (Pi.single (0 : ℤ) (c₀ : ℂ) : ℤ → ℂ) k := by
        rw [show (fun _ : ℝ ↦ (c₀ : ℂ)) = fun ψ : ℝ ↦ (c₀ : ℂ) *
            fourier 0 (ψ : AddCircle (2 * Real.pi - 0)) from funext fun _ ↦ by simp,
          fourierCoeffOn.const_mul, TauCeti.fourierCoeffOn_fourier]
        by_cases hk : k = 0 <;> simp [hk]
      rw [hconst_fc]
      by_cases hk0 : k = 0
      · subst hk0; simp [hs0]
      · simp only [Pi.single_eq_of_ne hk0]
        rw [hs_fc k]
        by_cases hmod : k % 4 = 2
        · rw [(hfac_zero k).mpr hmod, zero_mul]
        · rw [hall k hk0 hmod, mul_zero]
    dsimp only [s, f] at hsc
    rw [← Complex.ofReal_add] at hsc
    exact_mod_cast hsc

private def exG (φ : ℝ) : ℝ :=
  15 + 9 * Real.cos φ ^ 2 + 4 * Real.sin φ ^ 2 + Real.cos (6 * φ)

private theorem exG_eq (φ : ℝ) :
    exG φ = 43 / 2 + 5 / 2 * Real.cos (2 * φ) + Real.cos (6 * φ) := by
  dsimp only [exG]
  have h1 := Real.cos_sq_add_sin_sq φ
  have h2 := Real.cos_two_mul' φ
  linarith

private theorem exG_ge (φ : ℝ) : 18 ≤ exG φ := by
  rw [exG_eq]
  linarith [Real.neg_one_le_cos (2 * φ), Real.neg_one_le_cos (6 * φ)]

private theorem exG_le (φ : ℝ) : exG φ ≤ 25 := by
  rw [exG_eq]
  linarith [Real.cos_le_one (2 * φ), Real.cos_le_one (6 * φ)]

private theorem hasDerivAt_exG (φ : ℝ) :
    HasDerivAt exG (-5 * Real.sin (2 * φ) - 6 * Real.sin (6 * φ)) φ := by
  have heq : exG = fun ψ ↦ 43 / 2 + 5 / 2 * Real.cos (2 * ψ) + Real.cos (6 * ψ) :=
    funext exG_eq
  rw [heq]
  have h1 : HasDerivAt (fun ψ ↦ Real.cos (2 * ψ)) (-Real.sin (2 * φ) * 2) φ := by
    have := (Real.hasDerivAt_cos (2 * φ)).comp φ ((hasDerivAt_id φ).const_mul 2)
    simpa [Function.comp_def, mul_one] using this
  have h2 : HasDerivAt (fun ψ ↦ Real.cos (6 * ψ)) (-Real.sin (6 * φ) * 6) φ := by
    have := (Real.hasDerivAt_cos (6 * φ)).comp φ ((hasDerivAt_id φ).const_mul 6)
    simpa [Function.comp_def, mul_one] using this
  convert ((hasDerivAt_const φ (43 / 2 : ℝ)).add (h1.const_mul (5 / 2 : ℝ))).add h2 using 1
  ring

private theorem hasDerivAt_exG_deriv (φ : ℝ) :
    HasDerivAt (fun ψ ↦ -5 * Real.sin (2 * ψ) - 6 * Real.sin (6 * ψ))
      (-10 * Real.cos (2 * φ) - 36 * Real.cos (6 * φ)) φ := by
  have h1 : HasDerivAt (fun ψ ↦ Real.sin (2 * ψ)) (Real.cos (2 * φ) * 2) φ := by
    have := (Real.hasDerivAt_sin (2 * φ)).comp φ ((hasDerivAt_id φ).const_mul 2)
    simpa [Function.comp_def, mul_one] using this
  have h2 : HasDerivAt (fun ψ ↦ Real.sin (6 * ψ)) (Real.cos (6 * φ) * 6) φ := by
    have := (Real.hasDerivAt_sin (6 * φ)).comp φ ((hasDerivAt_id φ).const_mul 6)
    simpa [Function.comp_def, mul_one] using this
  convert (h1.const_mul (-5 : ℝ)).sub (h2.const_mul (6 : ℝ)) using 1
  ring

private theorem hasDerivAt_sqrt_exG (φ : ℝ) :
    HasDerivAt (fun ψ ↦ Real.sqrt (exG ψ))
      ((-5 * Real.sin (2 * φ) - 6 * Real.sin (6 * φ)) / (2 * Real.sqrt (exG φ))) φ := by
  have hgne : exG φ ≠ 0 := by linarith [exG_ge φ]
  exact (hasDerivAt_exG φ).sqrt hgne

/-- The non-disc, non-ellipse planar convex curve from Section 5 of Bruna–Cufí–Reventós with
support function `h(φ) = √(15 + 9 cos² φ + 4 sin² φ + cos(6φ))`. -/
def exampleNonEllipse : SupportConvexCurve where
  h := fun φ ↦ Real.sqrt (exG φ)
  contDiff_h := by
    have hcd : ContDiff ℝ 2 exG := by
      have heq : exG = fun ψ ↦ 43 / 2 + 5 / 2 * Real.cos (2 * ψ) + Real.cos (6 * ψ) :=
        funext exG_eq
      rw [heq]
      exact (contDiff_const.add
        (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).add
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    exact hcd.sqrt fun φ ↦ by linarith [exG_ge φ]
  periodic_h := fun φ ↦ by
    dsimp only
    rw [exG_eq, exG_eq,
      show 2 * (φ + 2 * Real.pi) = 2 * φ + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      show 6 * (φ + 2 * Real.pi) = 6 * φ + ((6 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
  radiusOfCurvature_pos := fun φ ↦ by
    have hd1 : deriv (fun ψ ↦ Real.sqrt (exG ψ)) =
        fun ψ ↦ (-5 * Real.sin (2 * ψ) - 6 * Real.sin (6 * ψ)) / (2 * Real.sqrt (exG ψ)) :=
      funext fun ψ ↦ (hasDerivAt_sqrt_exG ψ).deriv
    rw [hd1]
    set g := exG φ
    set gp := -5 * Real.sin (2 * φ) - 6 * Real.sin (6 * φ)
    set gpp := -10 * Real.cos (2 * φ) - 36 * Real.cos (6 * φ)
    have hg_pos : 0 < g := by linarith [exG_ge φ]
    have hrt_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg_pos
    have hden_ne : 2 * Real.sqrt g ≠ 0 := by positivity
    have hd2 : HasDerivAt
        (fun ψ ↦ (-5 * Real.sin (2 * ψ) - 6 * Real.sin (6 * ψ)) / (2 * Real.sqrt (exG ψ)))
        ((2 * g * gpp - gp ^ 2) / (4 * g * Real.sqrt g)) φ := by
      have hq := (hasDerivAt_exG_deriv φ).div ((hasDerivAt_sqrt_exG φ).const_mul 2) hden_ne
      convert hq using 1
      have hsq : Real.sqrt (exG φ) ^ 2 = exG φ := Real.sq_sqrt hg_pos.le
      dsimp only [g, gp, gpp] at hrt_pos hg_pos ⊢
      field_simp [hrt_pos.ne', hg_pos.ne']
      rw [hsq]
      ring
    rw [hd2.deriv]
    have hnum_pos : 0 < 2 * g * (2 * g + gpp) - gp ^ 2 := by
      have h1 : 18 ≤ g := exG_ge φ
      have h2 : 4 ≤ 2 * g + gpp := by
        dsimp only [g, gpp]; rw [exG_eq]
        linarith [Real.cos_le_one (2 * φ), Real.cos_le_one (6 * φ)]
      have h3 : gp ^ 2 ≤ 121 := by
        dsimp only [gp]
        have hs1 := Real.abs_sin_le_one (2 * φ)
        have hs2 := Real.abs_sin_le_one (6 * φ)
        nlinarith [(abs_le.mp hs1).1, (abs_le.mp hs1).2, (abs_le.mp hs2).1, (abs_le.mp hs2).2]
      nlinarith
    have hsum : Real.sqrt g + (2 * g * gpp - gp ^ 2) / (4 * g * Real.sqrt g) =
        (2 * g * (2 * g + gpp) - gp ^ 2) / (4 * g * Real.sqrt g) := by
      have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg_pos.le
      field_simp [hrt_pos.ne', hg_pos.ne']
      nlinarith [hsq]
    rw [hsum]
    exact div_pos hnum_pos (by positivity)

/-- Evaluation formula for the support function of `exampleNonEllipse`. -/
@[simp]
theorem exampleNonEllipse_h (φ : ℝ) :
    exampleNonEllipse.h φ =
      Real.sqrt (15 + 9 * Real.cos φ ^ 2 + 4 * Real.sin φ ^ 2 + Real.cos (6 * φ)) := by rfl

/-- `exampleNonEllipse` has the circle of radius `√43` centered at `0` as its `(π/2)`-isotopic
circle. -/
theorem exampleNonEllipse_isIsotopicCircle :
    IsIsotopicCircle exampleNonEllipse (Real.pi / 2) 0 (Real.sqrt 43) := by
  have hRpos : 0 < Real.sqrt 43 := Real.sqrt_pos.mpr (by norm_num)
  have hRsq : Real.sqrt 43 ^ 2 = 43 := Real.sq_sqrt (by norm_num)
  refine (isIsotopicCircle_pi_div_two_iff hRpos).mpr fun φ ↦ ?_
  have hg1 := Real.sq_sqrt (show 0 ≤ exG φ by linarith [exG_ge φ])
  have hg2 := Real.sq_sqrt (show 0 ≤ exG (φ + Real.pi / 2) by linarith [exG_ge (φ + Real.pi / 2)])
  change Real.sqrt (exG φ) ^ 2 + Real.sqrt (exG (φ + Real.pi / 2)) ^ 2 = Real.sqrt 43 ^ 2
  rw [hg1, hg2, hRsq, exG_eq, exG_eq,
    show 2 * (φ + Real.pi / 2) = 2 * φ + Real.pi by ring, Real.cos_add_pi,
    show 6 * (φ + Real.pi / 2) = 6 * φ + Real.pi + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_add_pi]
  ring

/-- Counterexample refuting the literal Fourier vanishing condition `c_k = 0` for all
`k ≠ 2 + 4m` (`arxiv-org.tex:608`, omitting `k ≠ 0`) on `exampleNonEllipse`: its `(π/2)`-isotopic
circle is centered at `0` of radius `√43`, yet its zeroth Fourier coefficient of `h²` is
`43 / 2 ≠ 0`. -/
theorem erratum_sec5_fourier_zero_counterexample (h2pi : (0 : ℝ) < 2 * Real.pi) :
    IsIsotopicCircle exampleNonEllipse (Real.pi / 2) 0 (Real.sqrt 43) ∧
      ¬ (∀ k : ℤ, (¬ ∃ m : ℤ, k = 2 + 4 * m) →
        fourierCoeffOn h2pi (fun φ ↦ ((exampleNonEllipse.h φ ^ 2 : ℝ) : ℂ)) k = 0) := by
  refine ⟨exampleNonEllipse_isIsotopicCircle, fun hall ↦ ?_⟩
  have hc0 : fourierCoeffOn h2pi (fun φ ↦ ((exampleNonEllipse.h φ ^ 2 : ℝ) : ℂ)) 0 = 0 :=
    hall 0 fun ⟨m, hm⟩ ↦ by omega
  have hval : fourierCoeffOn h2pi (fun φ ↦ ((exampleNonEllipse.h φ ^ 2 : ℝ) : ℂ)) 0 =
      ((43 / 2 : ℝ) : ℂ) := by
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, sub_zero, Complex.real_smul]
    have hfun : (fun φ : ℝ ↦ ((exampleNonEllipse.h φ ^ 2 : ℝ) : ℂ)) =
        fun φ : ℝ ↦ ((43 / 2 + 5 / 2 * Real.cos (2 * φ) + Real.cos (6 * φ) : ℝ) : ℂ) :=
      funext fun φ ↦ by
        congr 1
        have hg := Real.sq_sqrt (show 0 ≤ exG φ by linarith [exG_ge φ])
        change Real.sqrt (exG φ) ^ 2 = _
        rw [hg, exG_eq]
    rw [hfun, intervalIntegral.integral_ofReal]
    have hcos_int : ∀ n : ℕ, 0 < n →
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * φ) = 0 := fun n hn ↦ by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun φ ↦ Real.sin ((n : ℝ) * φ) / (n : ℝ)) (Real.cos ((n : ℝ) * x)) x :=
        fun x _ ↦ by
          have hd := ((Real.hasDerivAt_sin ((n : ℝ) * x)).comp x
            ((hasDerivAt_id x).const_mul (n : ℝ))).div_const (n : ℝ)
          refine hd.congr_deriv ?_
          have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp [hn']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
        show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
      simp
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (43 / 2 : ℝ)) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun φ : ℝ ↦ 5 / 2 * Real.cos (2 * φ)) volume 0 (2 * Real.pi) :=
      (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun φ : ℝ ↦ Real.cos (6 * φ)) volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      show (fun φ : ℝ ↦ Real.cos (2 * φ)) = fun φ ↦ Real.cos (((2 : ℕ) : ℝ) * φ) by simp,
      hcos_int 2 (by omega),
      show (fun φ : ℝ ↦ Real.cos (6 * φ)) = fun φ ↦ Real.cos (((6 : ℕ) : ℝ) * φ) by simp,
      hcos_int 6 (by omega)]
    simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
    push_cast; field_simp [Real.pi_ne_zero]
  rw [hval] at hc0
  have h43 : (43 / 2 : ℝ) = 0 := by exact_mod_cast hc0
  norm_num at h43

/-- `exampleNonEllipse` is not a circle. -/
theorem exampleNonEllipse_not_isCircle : ¬ exampleNonEllipse.IsCircle := by
  intro hc
  obtain ⟨a, b, r, _, haff⟩ :=
    (SupportConvexCurve.isCircle_iff_exists_affine_trig exampleNonEllipse).mp hc
  have h0 : exampleNonEllipse.h 0 = r + a := by simpa using haff 0
  have hpi : exampleNonEllipse.h Real.pi = r - a := by simpa [sub_eq_add_neg] using haff Real.pi
  have hp2 : exampleNonEllipse.h (Real.pi / 2) = r + b := by simpa using haff (Real.pi / 2)
  have h3p2 : exampleNonEllipse.h (3 * Real.pi / 2) = r - b := by
    have h := haff (3 * Real.pi / 2)
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring] at h ⊢
    rw [Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
    linarith
  have heq0 : exampleNonEllipse.h 0 = exampleNonEllipse.h Real.pi := by
    simp only [exampleNonEllipse_h, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi,
      mul_zero, show (6 : ℝ) * Real.pi = ((3 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_nat_mul_two_pi]
    norm_num
  have heq2 : exampleNonEllipse.h (Real.pi / 2) = exampleNonEllipse.h (3 * Real.pi / 2) := by
    simp only [exampleNonEllipse_h]
    congr 1
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
      show 6 * (Real.pi / 2 + Real.pi) =
        6 * (Real.pi / 2) + ((3 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi]
    ring
  have h0_eq_p2 : exampleNonEllipse.h 0 = exampleNonEllipse.h (Real.pi / 2) := by linarith
  have hsq : exampleNonEllipse.h 0 ^ 2 = exampleNonEllipse.h (Real.pi / 2) ^ 2 := by
    rw [h0_eq_p2]
  have hv0 : exampleNonEllipse.h 0 ^ 2 = 25 := by
    change Real.sqrt (exG 0) ^ 2 = 25
    rw [Real.sq_sqrt (by linarith [exG_ge 0]), exG_eq]; norm_num
  have hvp2 : exampleNonEllipse.h (Real.pi / 2) ^ 2 = 18 := by
    change Real.sqrt (exG (Real.pi / 2)) ^ 2 = 18
    rw [Real.sq_sqrt (by linarith [exG_ge (Real.pi / 2)]), exG_eq,
      show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi,
      show 6 * (Real.pi / 2) = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
    norm_num
  linarith

private theorem cos_add_thirds (x : ℝ) :
    Real.cos x + Real.cos (x + 2 * Real.pi / 3) + Real.cos (x + 4 * Real.pi / 3) = 0 := by
  have hc1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc2 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have hs2 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  rw [Real.cos_add, Real.cos_add, hc1, hs1, hc2, hs2]
  ring

/-- `exampleNonEllipse` is not an ellipse (with any center `c`, semi-axes `a, b`, and orientation
`θ₀`). -/
theorem exampleNonEllipse_not_ellipse :
    ¬ ∃ (c : EuclideanSpace ℝ (Fin 2)) (a b θ₀ : ℝ), ∀ φ,
      exampleNonEllipse.h φ =
        ⟪c, unitOuterNormal φ⟫ +
          Real.sqrt (a ^ 2 * Real.cos (φ - θ₀) ^ 2 + b ^ 2 * Real.sin (φ - θ₀) ^ 2) := by
  rintro ⟨c, a, b, θ₀, hell_raw⟩
  have hper_pi : ∀ φ : ℝ, exampleNonEllipse.h (φ + Real.pi) = exampleNonEllipse.h φ := fun φ ↦ by
    change Real.sqrt (exG (φ + Real.pi)) = Real.sqrt (exG φ)
    congr 1
    rw [exG_eq, exG_eq, show 2 * (φ + Real.pi) = 2 * φ + 2 * Real.pi by ring,
      Real.cos_add_two_pi,
      show 6 * (φ + Real.pi) = 6 * φ + ((3 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi]
  have hc0 : ∀ φ : ℝ, ⟪c, unitOuterNormal φ⟫ = 0 := fun φ ↦ by
    have h1 := hell_raw φ
    have h2 := hell_raw (φ + Real.pi)
    rw [hper_pi φ, show φ + Real.pi - θ₀ = (φ - θ₀) + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, neg_sq, neg_sq] at h2
    have hun : unitOuterNormal (φ + Real.pi) = -unitOuterNormal φ := by
      ext i; fin_cases i
      · simp [unitOuterNormal_ofLp_zero]
      · simp [unitOuterNormal_ofLp_one]
    rw [hun, inner_neg_right] at h2
    linarith
  have hell : ∀ φ : ℝ, exampleNonEllipse.h φ ^ 2 =
      a ^ 2 * Real.cos (φ - θ₀) ^ 2 + b ^ 2 * Real.sin (φ - θ₀) ^ 2 := fun φ ↦ by
    have h1 := hell_raw φ
    rw [hc0 φ, zero_add] at h1
    rw [h1, Real.sq_sqrt (by positivity)]
  have hsum_ell : ∀ ψ : ℝ,
      exampleNonEllipse.h ψ ^ 2 + exampleNonEllipse.h (ψ + Real.pi / 3) ^ 2 +
        exampleNonEllipse.h (ψ + 2 * Real.pi / 3) ^ 2 = 3 * (a ^ 2 + b ^ 2) / 2 := fun ψ ↦ by
    have hrew : ∀ φ : ℝ,
        a ^ 2 * Real.cos (φ - θ₀) ^ 2 + b ^ 2 * Real.sin (φ - θ₀) ^ 2 =
          (a ^ 2 + b ^ 2) / 2 + (a ^ 2 - b ^ 2) / 2 * Real.cos (2 * (φ - θ₀)) := fun φ ↦ by
      have h1 := Real.cos_sq_add_sin_sq (φ - θ₀)
      have h2 := Real.cos_two_mul' (φ - θ₀)
      nlinarith
    rw [hell ψ, hell (ψ + Real.pi / 3), hell (ψ + 2 * Real.pi / 3),
      hrew ψ, hrew (ψ + Real.pi / 3), hrew (ψ + 2 * Real.pi / 3),
      show 2 * (ψ + Real.pi / 3 - θ₀) = 2 * (ψ - θ₀) + 2 * Real.pi / 3 by ring,
      show 2 * (ψ + 2 * Real.pi / 3 - θ₀) = 2 * (ψ - θ₀) + 4 * Real.pi / 3 by ring]
    linear_combination ((a ^ 2 - b ^ 2) / 2) * cos_add_thirds (2 * (ψ - θ₀))
  have hsum_ex : ∀ ψ : ℝ,
      exampleNonEllipse.h ψ ^ 2 + exampleNonEllipse.h (ψ + Real.pi / 3) ^ 2 +
        exampleNonEllipse.h (ψ + 2 * Real.pi / 3) ^ 2 =
          129 / 2 + 3 * Real.cos (6 * ψ) := fun ψ ↦ by
    have hs : ∀ φ : ℝ, exampleNonEllipse.h φ ^ 2 = exG φ := fun φ ↦
      Real.sq_sqrt (by linarith [exG_ge φ])
    rw [hs ψ, hs (ψ + Real.pi / 3), hs (ψ + 2 * Real.pi / 3), exG_eq, exG_eq, exG_eq,
      show 2 * (ψ + Real.pi / 3) = 2 * ψ + 2 * Real.pi / 3 by ring,
      show 2 * (ψ + 2 * Real.pi / 3) = 2 * ψ + 4 * Real.pi / 3 by ring,
      show 6 * (ψ + Real.pi / 3) = 6 * ψ + 2 * Real.pi by ring,
      show 6 * (ψ + 2 * Real.pi / 3) = 6 * ψ + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_two_pi, Real.cos_add_nat_mul_two_pi]
    linear_combination (5 / 2 : ℝ) * cos_add_thirds (2 * ψ)
  have h0 := (hsum_ex 0).symm.trans (hsum_ell 0)
  have h1 := (hsum_ex (Real.pi / 6)).symm.trans (hsum_ell (Real.pi / 6))
  rw [mul_zero, Real.cos_zero] at h0
  rw [show 6 * (Real.pi / 6) = Real.pi by ring, Real.cos_pi] at h1
  linarith

/-! ### 3. Theorem 5.1: Constant Width with an Isotopic Circle Implies Disc -/

/-- Theorem 5.1 (`\label{0403}`): if a compact convex set of constant width `a` has an isotopic
circle `C_α` of center `c` and radius `R`, then it is a disc. -/
theorem isCircle_of_hasConstantWidth_of_isIsotopicCircle {γ : SupportConvexCurve} {a α R : ℝ}
    {c : EuclideanSpace ℝ (Fin 2)} (hw : HasConstantWidth γ a)
    (hc : IsIsotopicCircle γ α c R) : γ.IsCircle := by
  let γ₀ : SupportConvexCurve := translate γ (-c)
  have hw₀ : HasConstantWidth γ₀ a := (translate_hasConstantWidth_iff γ (-c) a).mpr hw
  have hc₀ : IsIsotopicCircle γ₀ α 0 R := by
    have := (isIsotopicCircle_translate_iff γ α c (-c) R).mpr hc
    simpa only [add_neg_cancel] using this
  rw [← translate_isCircle_iff γ (-c)]
  change γ₀.IsCircle
  rcases isIsotopicCircle_iff.mp hc₀ with ⟨hα0, hαpi, _, _⟩
  have ha_pos : 0 < a := hw₀.pos
  have hper2α : Function.Periodic γ₀.h (2 * α) :=
    periodic_two_alpha_of_isIsotopicCircle_zero hc₀
  have hsub2α : ∀ φ, γ₀.h (φ - 2 * α) = γ₀.h φ := fun φ ↦ by
    have := hper2α (φ - 2 * α); rw [sub_add_cancel] at this; exact this.symm
  have hEq : ∀ φ, (a - γ₀.h φ) ^ 2 + γ₀.h (φ - α) ^ 2 +
      2 * (a - γ₀.h φ) * γ₀.h (φ - α) * Real.cos α = R ^ 2 * Real.sin α ^ 2 := fun φ ↦ by
    have hf := fundamental_sq_of_isIsotopicCircle_zero γ₀ hc₀ (φ + Real.pi)
    have hshift : γ₀.h (φ + Real.pi + Real.pi - α) = γ₀.h (φ - α) := by
      rw [show φ + Real.pi + Real.pi - α = (φ - α) + 2 * Real.pi by ring]
      exact γ₀.periodic_h (φ - α)
    have hpi : γ₀.h (φ + Real.pi) = a - γ₀.h φ := by
      have := hasConstantWidth_iff.mp hw₀ φ
      rw [width_apply] at this; linarith
    rw [hshift, hpi] at hf
    exact hf
  have h1pcos : 0 < 1 + Real.cos α := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hα0.le le_rfl hαpi
    rw [Real.cos_pi] at this; linarith
  have h1mcos : 0 < 1 - Real.cos α := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hαpi.le hα0
    rw [Real.cos_zero] at this; linarith
  have hperα : ∀ φ, γ₀.h (φ - α) = γ₀.h φ := fun φ ↦ by
    have h1 := hEq φ
    have h2 := hEq (φ - α)
    rw [show φ - α - α = φ - 2 * α by ring, hsub2α φ] at h2
    have hdiff : 2 * a * (γ₀.h (φ - α) - γ₀.h φ) * (1 + Real.cos α) = 0 := by linarith
    have hne : 2 * a * (1 + Real.cos α) ≠ 0 := by positivity
    have hzero : γ₀.h (φ - α) - γ₀.h φ = 0 := by
      have : (2 * a * (1 + Real.cos α)) * (γ₀.h (φ - α) - γ₀.h φ) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hne
    linarith
  have hquad : ∀ φ, (2 * γ₀.h φ ^ 2 - 2 * a * γ₀.h φ) * (1 - Real.cos α) =
      R ^ 2 * Real.sin α ^ 2 - a ^ 2 := fun φ ↦ by
    have h1 := hEq φ
    rw [hperα φ] at h1
    linarith
  have htwo : ∀ φ, γ₀.h φ = γ₀.h 0 ∨ γ₀.h φ = a - γ₀.h 0 := fun φ ↦ by
    have h1 := hquad φ
    have h0 := hquad 0
    have hfac : 2 * (1 - Real.cos α) * ((γ₀.h φ - γ₀.h 0) * (γ₀.h φ - (a - γ₀.h 0))) = 0 := by
      linarith
    have hprod := (mul_eq_zero.mp hfac).resolve_left (by positivity)
    rcases mul_eq_zero.mp hprod with hA | hB
    · exact Or.inl (sub_eq_zero.mp hA)
    · exact Or.inr (sub_eq_zero.mp hB)
  have hconst : ∀ φ, γ₀.h φ = γ₀.h 0 := fun φ ↦ by
    by_contra hne
    have hval : γ₀.h φ = a - γ₀.h 0 := (htwo φ).resolve_left hne
    have hmem : a / 2 ∈ Set.uIcc (γ₀.h 0) (γ₀.h φ) := by
      rw [hval, Set.mem_uIcc]
      rcases le_total (γ₀.h 0) (a - γ₀.h 0) with h | h
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    obtain ⟨ψ, _, hψ⟩ := intermediate_value_uIcc (f := γ₀.h) (a := 0) (b := φ)
      γ₀.continuous_h.continuousOn hmem
    rcases htwo ψ with hA | hB <;> exact hne (by linarith)
  have hval0 : γ₀.h 0 = a / 2 := by
    have := hasConstantWidth_iff.mp hw₀ 0
    rw [width_apply, zero_add, hconst Real.pi] at this; linarith
  rw [SupportConvexCurve.isCircle_iff_exists_affine_trig]
  exact ⟨0, 0, a / 2, by positivity, fun φ ↦ by rw [hconst φ, hval0]; ring⟩

/-! ### 4. Theorem 5.2: Area Bound and Exact Identity (0403f) -/

/-- If `γ` has an isotopic circle `C_α` centered at `0` of radius `R`, then the area enclosed by
the `α`-isoptic curve equals `π R²`. -/
theorem isotopicArea_eq_pi_mul_sq_of_isIsotopicCircle_zero {γ : SupportConvexCurve} {α R : ℝ}
    (hiso : IsIsotopicCircle γ α 0 R) : isotopicArea γ α = Real.pi * R ^ 2 := by
  have hRpos := (isIsotopicCircle_iff.mp hiso).2.2.1
  have hR := h_sq_add_deriv_sq_lt_of_isIsotopicCircle_zero γ hiso
  have hsub := body_subset_ball_of_isIsotopicCircle_zero γ hiso
  have habs_lt : ∀ φ, |γ.h φ| < R := abs_h_lt_of_isIsotopicCircle_zero hiso
  have habs_le : ∀ φ, |γ.h φ| ≤ R := fun φ ↦ (habs_lt φ).le
  let θ : ℝ → ℝ := fun φ ↦ φ + Real.arccos (γ.h φ / R)
  let θ' : ℝ → ℝ := fun φ ↦
    1 + -(1 / Real.sqrt (1 - (γ.h φ / R) ^ 2)) * (deriv γ.h φ / R)
  have h1m_pos : ∀ φ, 0 < 1 - (γ.h φ / R) ^ 2 := fun φ ↦ by
    have hlt := habs_lt φ
    have hsq : (γ.h φ / R) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (by positivity)]
      nlinarith [sq_abs (γ.h φ), abs_nonneg (γ.h φ)]
    linarith
  have hdθ : ∀ φ, HasDerivAt θ (θ' φ) φ := fun φ ↦ by
    have hdh : HasDerivAt γ.h (deriv γ.h φ) φ :=
      ((γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
        one_ne_zero φ).hasDerivAt
    have hddiv : HasDerivAt (fun ψ ↦ γ.h ψ / R) (deriv γ.h φ / R) φ := hdh.div_const R
    have hne1 : γ.h φ / R ≠ -1 := by
      have := (abs_lt.mp (habs_lt φ)).1
      intro h; have : γ.h φ = -R := by rw [div_eq_iff hRpos.ne'] at h; linarith
      linarith
    have hne2 : γ.h φ / R ≠ 1 := by
      have := (abs_lt.mp (habs_lt φ)).2
      intro h; have : γ.h φ = R := by rw [div_eq_iff hRpos.ne'] at h; linarith
      linarith
    have harc : HasDerivAt (fun ψ ↦ Real.arccos (γ.h ψ / R))
        (-(1 / Real.sqrt (1 - (γ.h φ / R) ^ 2)) * (deriv γ.h φ / R)) φ :=
      HasDerivAt.comp (h₂ := Real.arccos) (h := fun ψ ↦ γ.h ψ / R) φ
        (Real.hasDerivAt_arccos hne1 hne2) hddiv
    exact (hasDerivAt_id φ).add harc
  have hθ'_cont : Continuous θ' := by
    refine continuous_const.add ((continuous_const.div ?_ fun φ ↦
      (Real.sqrt_pos.mpr (h1m_pos φ)).ne').neg.mul (γ.continuous_deriv_h.div_const R))
    exact Real.continuous_sqrt.comp (continuous_const.sub ((γ.continuous_h.div_const R).pow 2))
  let z : ℝ → ℂ := fun φ ↦ toComplex (isotopicPoint γ φ α)
  let z' : ℝ → ℂ := fun φ ↦
    (R : ℂ) * (Complex.exp ((θ φ : ℂ) * Complex.I) * ((θ' φ : ℂ) * Complex.I))
  have hz_eq : ∀ φ, z φ = (R : ℂ) * Complex.exp ((θ φ : ℂ) * Complex.I) := fun φ ↦ by
    have hp : isotopicPoint γ φ α = polarPoint R (θ φ) := by
      rw [← supportVisualAngle_of_isIsotopicCircle_zero γ hiso φ,
        ← supportParamPoint_eq_isotopicPoint γ hRpos hR hsub φ,
        supportParamPoint_eq_polarPoint γ habs_le hRpos φ]
    dsimp only [z]
    rw [hp, polarPoint_def, toComplex_smul, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    congr 1
    apply Complex.ext <;>
      simp [unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hdz : ∀ φ, HasDerivAt z (z' φ) φ := fun φ ↦ by
    have h1 : HasDerivAt (fun ψ ↦ (R : ℂ) * Complex.exp ((θ ψ : ℂ) * Complex.I)) (z' φ) φ :=
      (((hdθ φ).ofReal_comp.mul_const Complex.I).cexp).const_mul (R : ℂ)
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hz_eq)
  rw [isotopicArea_def,
    TauCeti.signedArea_eq_of_ae_hasDerivAt (Filter.Eventually.of_forall fun t _ ↦ hdz t)]
  have hpt : ∀ φ, (z φ).re * (z' φ).im - (z φ).im * (z' φ).re = R ^ 2 * θ' φ := fun φ ↦ by
    rw [hz_eq φ]
    dsimp only [z']
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination R ^ 2 * θ' φ * Real.cos_sq_add_sin_sq (θ φ)
  rw [intervalIntegral.integral_congr (fun φ _ ↦ hpt φ), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ ↦ hdθ φ)
      (hθ'_cont.intervalIntegrable 0 (2 * Real.pi))]
  have hθ_diff : θ (2 * Real.pi) - θ 0 = 2 * Real.pi := by
    dsimp only [θ]
    rw [show γ.h (2 * Real.pi) = γ.h 0 by simpa using γ.periodic_h 0]
    ring
  rw [hθ_diff]; ring

/-- Exact Fourier identity (Equation (0403f)) for the area deficit `π R² sin²(α/2) - area(γ)`
when `γ` has an isotopic circle `C_α` centered at `0` of radius `R` with rational angle
`α = π - (m / n) π`, `Odd m`, `0 < m < n`, and `(2π / n)`-periodic support function. -/
theorem isotopicCircle_area_identity {γ : SupportConvexCurve} {α R : ℝ} {m n : ℕ}
    (hiso : IsIsotopicCircle γ α 0 R) (hm0 : 0 < m) (hmn : m < n)
    (hmodd : Odd m) (hαeq : α = Real.pi - (m : ℝ) / (n : ℝ) * Real.pi)
    (hper : Function.Periodic γ.h (2 * Real.pi / n)) :
    HasSum
      (fun μ : ℕ ↦
        (Real.pi / (4 * Real.cos (α / 2) ^ 2)) *
          (2 * ((((μ + 1) * n : ℕ) : ℝ) ^ 2 - 1) * Real.cos (α / 2) ^ 2 +
            1 + (-1 : ℝ) ^ (μ + 1) * Real.cos α) *
          fourierAmpSq γ ((μ + 1) * n))
      (Real.pi * R ^ 2 * Real.sin (α / 2) ^ 2 - γ.area) := by
  have hα : α ∈ Set.Ioo 0 Real.pi :=
    ⟨(isIsotopicCircle_iff.mp hiso).1, (isIsotopicCircle_iff.mp hiso).2.1⟩
  have hbase := hasSum_isotopicArea_mul_sin_half_sq γ hα
  rw [isotopicArea_eq_pi_mul_sq_of_isIsotopicCircle_zero hiso] at hbase
  have hre := hasSum_reindex_mul (n := n) (d := 2) (by omega) (by omega) hbase fun k hndiv ↦ by
    rw [fourierAmpSq_eq_zero_of_periodic γ n (by omega) hper (k + 2) hndiv, mul_zero]
  refine hre.congr_fun fun μ ↦ ?_
  have hidx : (μ + 1) * n - 2 + 2 = (μ + 1) * n :=
    Nat.sub_add_cancel (le_trans (by omega : 2 ≤ n) (Nat.le_mul_of_pos_left n (by omega)))
  rw [hidx, hαeq, hurwitzG_mul_of_odd_rat m n (μ + 1) hmodd (by omega)]
  ring

private theorem circle_area_perimeter_of_isIsotopicCircle_zero {γ : SupportConvexCurve} {α R : ℝ}
    (hiso : IsIsotopicCircle γ α 0 R) (hcirc : γ.IsCircle) :
    γ.area = Real.pi * R ^ 2 * Real.sin (α / 2) ^ 2 ∧
      γ.perimeter = 2 * Real.pi * R * Real.sin (α / 2) := by
  rcases isIsotopicCircle_iff.mp hiso with ⟨hα0, hαpi, hRpos, _⟩
  have hα : α ∈ Set.Ioo 0 Real.pi := ⟨hα0, hαpi⟩
  obtain ⟨a, b, r, hr, haff⟩ := (SupportConvexCurve.isCircle_iff_exists_affine_trig γ).mp hcirc
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-a, -b]
  have htr : translate γ v = SupportConvexCurve.circle r hr := by
    cases h1 : translate γ v
    cases h2 : SupportConvexCurve.circle r hr
    congr 1; funext ψ
    have heq1 : (translate γ v).h ψ = r := by
      rw [translate_h, inner_finTwo, unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one, haff ψ]
      dsimp only [v]; simp; ring
    rw [h1] at heq1
    have heq2 : (SupportConvexCurve.circle r hr).h ψ = r := SupportConvexCurve.circle_h r hr ψ
    rw [h2] at heq2
    exact heq1.trans heq2.symm
  have harea_eq : γ.area = Real.pi * r ^ 2 := by
    rw [← translate_area γ v, htr, SupportConvexCurve.circle_area r hr]
  have hper_eq : γ.perimeter = 2 * Real.pi * r := by
    rw [← translate_perimeter γ v, htr, SupportConvexCurve.circle_perimeter r hr]
  have hiso_area : Real.pi * R ^ 2 = Real.pi * r ^ 2 / Real.sin (α / 2) ^ 2 := by
    rw [← isotopicArea_eq_pi_mul_sq_of_isIsotopicCircle_zero hiso,
      ← isotopicArea_translate γ v hα, htr, isotopicArea_circle r hr hα]
  have hsh : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hr_sq : r ^ 2 = (R * Real.sin (α / 2)) ^ 2 := by
    have h1 : Real.pi * R ^ 2 * Real.sin (α / 2) ^ 2 = Real.pi * r ^ 2 := by
      rw [hiso_area, div_mul_cancel₀ _ (pow_ne_zero 2 hsh.ne')]
    have h2 : R ^ 2 * Real.sin (α / 2) ^ 2 = r ^ 2 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    linarith
  have hr_eq : r = R * Real.sin (α / 2) := by
    have hRs : 0 < R * Real.sin (α / 2) := mul_pos hRpos hsh
    nlinarith
  exact ⟨by rw [harea_eq, hr_eq]; ring, by rw [hper_eq, hr_eq]; ring⟩

/-- Theorem 5.2 (`\label{0403b}`): if a compact convex set `γ` has an isotopic circle `C_α` of
center `c` and radius `R`, then `γ.area ≤ π R² sin²(α / 2)`. -/
theorem area_le_of_isIsotopicCircle {γ : SupportConvexCurve} {α R : ℝ}
    {c : EuclideanSpace ℝ (Fin 2)} (hiso : IsIsotopicCircle γ α c R) :
    γ.area ≤ Real.pi * R ^ 2 * Real.sin (α / 2) ^ 2 := by
  let γ₀ : SupportConvexCurve := translate γ (-c)
  have hiso₀ : IsIsotopicCircle γ₀ α 0 R := by
    have := (isIsotopicCircle_translate_iff γ α c (-c) R).mpr hiso
    simpa only [add_neg_cancel] using this
  rw [← translate_area γ (-c)]
  change γ₀.area ≤ Real.pi * R ^ 2 * Real.sin (α / 2) ^ 2
  by_cases hcirc : γ₀.IsCircle
  · exact (circle_area_perimeter_of_isIsotopicCircle_zero hiso₀ hcirc).1.le
  · obtain ⟨m, n, hm0, hmn, _, hmodd, hαeq, hper⟩ :=
      green_classification_of_isIsotopicCircle_zero hiso₀ hcirc
    have hsum := isotopicCircle_area_identity hiso₀ hm0 hmn hmodd hαeq hper
    have hnn : 0 ≤ Real.pi * R ^ 2 * Real.sin (α / 2) ^ 2 - γ₀.area := by
      refine hsum.nonneg fun μ ↦ ?_
      have h1 : 0 ≤ Real.pi / (4 * Real.cos (α / 2) ^ 2) := by positivity
      have h2 : (2 : ℝ) ≤ (((μ + 1) * n : ℕ) : ℝ) := by
        exact_mod_cast (le_trans (by omega : 2 ≤ n) (Nat.le_mul_of_pos_left n (by omega)))
      have h3 : 0 ≤ 2 * ((((μ + 1) * n : ℕ) : ℝ) ^ 2 - 1) * Real.cos (α / 2) ^ 2 :=
        mul_nonneg (by nlinarith) (sq_nonneg _)
      have h4 : 0 ≤ 1 + (-1 : ℝ) ^ (μ + 1) * Real.cos α := by
        rcases neg_one_pow_eq_or ℝ (μ + 1) with h | h <;> rw [h]
        · linarith [Real.neg_one_le_cos α]
        · linarith [Real.cos_le_one α]
      have h5 : 0 ≤ fourierAmpSq γ₀ ((μ + 1) * n) := fourierAmpSq_nonneg γ₀ _
      exact mul_nonneg (mul_nonneg h1 (by linarith)) h5
    linarith

/-! ### 5. Theorem 5.3: Perimeter Bound and Exact Identity (0403e) -/

/-- Fourier series identity (Section 5.3, line 800) relating perimeter and Fourier amplitudes of a
convex curve having an isotopic circle `C_α` centered at `0` of radius `R`. -/
theorem isotopicCircle_perimeter_fourier {γ : SupportConvexCurve} {α R : ℝ}
    (hiso : IsIsotopicCircle γ α 0 R) :
    HasSum
      (fun k : ℕ ↦
        4 * Real.pi ^ 2 *
          (1 + (-1 : ℝ) ^ (k + 1) * Real.cos α * Real.cos (((k + 1 : ℕ) : ℝ) * α)) *
          fourierAmpSq γ (k + 1))
      ((2 * Real.pi * R) ^ 2 * Real.sin α ^ 2 - 2 * γ.perimeter ^ 2 * (1 + Real.cos α)) := by
  have hint_eq : ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (γ.h φ ^ 2 + γ.h (φ + Real.pi - α) ^ 2 +
        2 * γ.h φ * γ.h (φ + Real.pi - α) * Real.cos α) =
      2 * Real.pi * (R ^ 2 * Real.sin α ^ 2) := by
    rw [intervalIntegral.integral_congr
        (fun φ _ ↦ fundamental_sq_of_isIsotopicCircle_zero γ hiso φ),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hshift : ∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h (φ + Real.pi - α) ^ 2 =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ ^ 2 := by
    have hfun : (fun φ ↦ γ.h (φ + Real.pi - α) ^ 2) = fun φ ↦ γ.h (φ + (Real.pi - α)) ^ 2 :=
      funext fun φ ↦ by rw [add_sub_assoc]
    rw [hfun, intervalIntegral.integral_comp_add_right (fun φ ↦ γ.h φ ^ 2) (Real.pi - α), zero_add]
    have hper : Function.Periodic (fun φ ↦ γ.h φ ^ 2) (2 * Real.pi) := fun φ ↦ by
      simp [γ.periodic_h φ]
    simpa [add_comm (Real.pi - α) (2 * Real.pi)] using
      hper.intervalIntegral_add_eq (Real.pi - α) 0
  have hi1 : IntervalIntegrable (fun φ ↦ γ.h φ ^ 2) volume 0 (2 * Real.pi) :=
    (γ.continuous_h.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun φ ↦ γ.h (φ + Real.pi - α) ^ 2) volume 0 (2 * Real.pi) :=
    ((γ.continuous_h.comp ((continuous_id.add continuous_const).sub continuous_const)).pow 2
      ).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun φ ↦ 2 * γ.h φ * γ.h (φ + Real.pi - α) * Real.cos α)
      volume 0 (2 * Real.pi) :=
    (((continuous_const.mul γ.continuous_h).mul
      (γ.continuous_h.comp ((continuous_id.add continuous_const).sub continuous_const))).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    hshift, show (fun φ ↦ 2 * γ.h φ * γ.h (φ + Real.pi - α) * Real.cos α) =
      fun φ ↦ (2 * Real.cos α) * (γ.h φ * γ.h (φ + Real.pi - α)) from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul] at hint_eq
  have hcomb := ((hasSum_integral_h_sq γ).mul_left (4 * Real.pi)).add
    ((hasSum_integral_h_mul_shift γ α).mul_left (4 * Real.pi * Real.cos α))
  have hrhs : 4 * Real.pi *
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ ^ 2) - γ.perimeter ^ 2 / (2 * Real.pi)) +
      4 * Real.pi * Real.cos α *
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ * γ.h (φ + Real.pi - α)) -
          γ.perimeter ^ 2 / (2 * Real.pi)) =
      (2 * Real.pi * R) ^ 2 * Real.sin α ^ 2 - 2 * γ.perimeter ^ 2 * (1 + Real.cos α) := by
    have h1 : 4 * Real.pi * (γ.perimeter ^ 2 / (2 * Real.pi)) = 2 * γ.perimeter ^ 2 := by
      field_simp [Real.pi_ne_zero]; ring
    have h2 : 4 * Real.pi * Real.cos α * (γ.perimeter ^ 2 / (2 * Real.pi)) =
        2 * γ.perimeter ^ 2 * Real.cos α := by
      field_simp [Real.pi_ne_zero]; ring
    rw [mul_sub, mul_sub, h1, h2]
    linear_combination (2 * Real.pi) * hint_eq
  rw [hrhs] at hcomb
  exact hcomb.congr_fun fun k ↦ by ring

private theorem cos_mul_nat_rat_pi (m n μ : ℕ) (hm : Odd m) (hn : 0 < n) :
    (-1 : ℝ) ^ (μ * n) *
      Real.cos (((μ * n : ℕ) : ℝ) * (Real.pi - (m : ℝ) / (n : ℝ) * Real.pi)) =
    (-1 : ℝ) ^ μ := by
  let z : ℤ := ((μ * n : ℕ) : ℤ) - ((μ * m : ℕ) : ℤ)
  have hka : ((μ * n : ℕ) : ℝ) * (Real.pi - (m : ℝ) / (n : ℝ) * Real.pi) = (z : ℝ) * Real.pi := by
    simp only [z, Nat.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have hcos_z : Real.cos ((z : ℝ) * Real.pi) = (-1 : ℝ) ^ z := by
    induction z using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih
      rw [show ((k + 1 : ℤ) : ℝ) * Real.pi = (k : ℝ) * Real.pi + Real.pi by push_cast; ring,
        Real.cos_add_pi, ih, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
    | pred k ih =>
      push_cast at ih
      rw [show ((-k - 1 : ℤ) : ℝ) * Real.pi = (-k : ℝ) * Real.pi - Real.pi by push_cast; ring,
        Real.cos_sub_pi, ih, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num
  have hz_pow : (-1 : ℝ) ^ z = (-1 : ℝ) ^ (μ * n) * (-1 : ℝ) ^ μ := by
    dsimp only [z]
    rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast, zpow_natCast, div_eq_mul_inv,
      ← inv_pow, inv_neg, inv_one]
    congr 1; rw [mul_comm μ m, pow_mul, hm.neg_one_pow]
  rw [hka, hcos_z, hz_pow, ← mul_assoc, ← mul_pow]
  norm_num

/-- Exact Fourier identity (Equation (0403e)) for the perimeter deficit
`(2πR)² sin²(α/2) - perimeter(γ)²` when `γ` has an isotopic circle `C_α` centered at `0` of
radius `R` with rational angle `α = π - (m / n) π`, `Odd m`, `0 < m < n`, and `(2π / n)`-periodic
support function. -/
theorem isotopicCircle_perimeter_identity {γ : SupportConvexCurve} {α R : ℝ} {m n : ℕ}
    (hiso : IsIsotopicCircle γ α 0 R) (hm0 : 0 < m) (hmn : m < n)
    (hmodd : Odd m) (hαeq : α = Real.pi - (m : ℝ) / (n : ℝ) * Real.pi)
    (hper : Function.Periodic γ.h (2 * Real.pi / n)) :
    HasSum
      (fun μ : ℕ ↦
        (if Even (μ + 1) then 2 * Real.pi ^ 2
          else 2 * Real.pi ^ 2 * Real.tan (α / 2) ^ 2) *
          fourierAmpSq γ ((μ + 1) * n))
      ((2 * Real.pi * R) ^ 2 * Real.sin (α / 2) ^ 2 - γ.perimeter ^ 2) := by
  rcases isIsotopicCircle_iff.mp hiso with ⟨hα0, hαpi, _, _⟩
  have h1p : 0 < 1 + Real.cos α := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hα0.le le_rfl hαpi
    rw [Real.cos_pi] at this; linarith
  have hch : Real.cos (α / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have hcos_p : 1 + Real.cos α = 2 * Real.cos (α / 2) ^ 2 := by
    conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul]
    ring
  have hcos_m : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hbase := (isotopicCircle_perimeter_fourier hiso).div_const (2 * (1 + Real.cos α))
  have hrhs : ((2 * Real.pi * R) ^ 2 * Real.sin α ^ 2 - 2 * γ.perimeter ^ 2 * (1 + Real.cos α)) /
      (2 * (1 + Real.cos α)) =
      (2 * Real.pi * R) ^ 2 * Real.sin (α / 2) ^ 2 - γ.perimeter ^ 2 := by
    have hsin_sq : Real.sin α ^ 2 = (1 - Real.cos α) * (1 + Real.cos α) := by
      nlinarith [Real.sin_sq_add_cos_sq α]
    rw [hsin_sq, hcos_m]
    field_simp [h1p.ne']
  rw [hrhs] at hbase
  have hre := hasSum_reindex_mul (n := n) (d := 1) (by omega) (by omega) hbase fun k hndiv ↦ by
    rw [fourierAmpSq_eq_zero_of_periodic γ n (by omega) hper (k + 1) hndiv, mul_zero, zero_div]
  refine hre.congr_fun fun μ ↦ ?_
  have hidx : (μ + 1) * n - 1 + 1 = (μ + 1) * n :=
    Nat.sub_add_cancel (le_trans (by omega : 1 ≤ n) (Nat.le_mul_of_pos_left n (by omega)))
  rw [hidx]
  have htrig : (-1 : ℝ) ^ ((μ + 1) * n) * Real.cos α *
      Real.cos ((((μ + 1) * n : ℕ) : ℝ) * α) = (-1 : ℝ) ^ (μ + 1) * Real.cos α := by
    rw [mul_right_comm, hαeq, cos_mul_nat_rat_pi m n (μ + 1) hmodd (by omega)]
  rw [htrig]
  split_ifs with hev
  · rw [hev.neg_one_pow, one_mul]
    field_simp [h1p.ne']; ring
  · have hodd : Odd (μ + 1) := Nat.not_even_iff_odd.mp hev
    rw [hodd.neg_one_pow, neg_one_mul, ← sub_eq_add_neg, Real.tan_eq_sin_div_cos, div_pow,
      hcos_m, hcos_p]
    field_simp [hch]; ring

/-- Theorem 5.3 (`\label{0403c}`): if a compact convex set `γ` has an isotopic circle `C_α` of
center `c` and radius `R`, then `γ.perimeter ≤ 2 π R sin(α / 2)`. -/
theorem perimeter_le_of_isIsotopicCircle {γ : SupportConvexCurve} {α R : ℝ}
    {c : EuclideanSpace ℝ (Fin 2)} (hiso : IsIsotopicCircle γ α c R) :
    γ.perimeter ≤ 2 * Real.pi * R * Real.sin (α / 2) := by
  let γ₀ : SupportConvexCurve := translate γ (-c)
  have hiso₀ : IsIsotopicCircle γ₀ α 0 R := by
    have := (isIsotopicCircle_translate_iff γ α c (-c) R).mpr hiso
    simpa only [add_neg_cancel] using this
  rw [← translate_perimeter γ (-c)]
  change γ₀.perimeter ≤ 2 * Real.pi * R * Real.sin (α / 2)
  by_cases hcirc : γ₀.IsCircle
  · exact (circle_area_perimeter_of_isIsotopicCircle_zero hiso₀ hcirc).2.le
  · obtain ⟨m, n, hm0, hmn, _, hmodd, hαeq, hper⟩ :=
      green_classification_of_isIsotopicCircle_zero hiso₀ hcirc
    have hsum := isotopicCircle_perimeter_identity hiso₀ hm0 hmn hmodd hαeq hper
    have hnn : 0 ≤ (2 * Real.pi * R) ^ 2 * Real.sin (α / 2) ^ 2 - γ₀.perimeter ^ 2 := by
      refine hsum.nonneg fun μ ↦ mul_nonneg ?_ (fourierAmpSq_nonneg γ₀ _)
      split_ifs <;> positivity
    rcases isIsotopicCircle_iff.mp hiso₀ with ⟨hα0, hαpi, hRpos, _⟩
    have hsh : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hrhs_pos : 0 < 2 * Real.pi * R * Real.sin (α / 2) := by positivity
    nlinarith [γ₀.perimeter_pos, hrhs_pos]

end Papers.arxiv_2404_08349

end
