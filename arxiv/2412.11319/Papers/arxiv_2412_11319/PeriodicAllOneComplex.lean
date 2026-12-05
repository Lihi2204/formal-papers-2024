module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11319.PeriodicDynamics

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2412_11319.CubicCyclotomic
import Papers.arxiv_2412_11319.PeriodicAllOneReal

/-!
# Complex-Root Branch for the Eventually-All-One Periodic Dichotomy

This module formalizes the negative-discriminant (`4 * a^3 - 27 * b^2 < 0`) branch of the
eventually-all-one case (`∀ n ≥ m, u n = 1`) in Theorem 6.5 of Miska,
Sobolewski, and Ulas (`arXiv:2412.11319v2`), isolating the complex polar, irrational-rotation, and
cyclotomic subcases.

## Main declarations

* `periodic_all_one_complex_roots`: `D < 0` branch yielding either period `1` or period `∈ {4, 6}`,
  a single projective limit, or a dense ratio set with Kepler set `Set.univ`.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`), Section 6
  `\label{sec:general}`, Theorem 6.5 (`\label{period}`, lines 518–533).

## Formalization notes

None.
-/

public section

open scoped OnePoint Topology

namespace Papers.arxiv_2412_11319

private lemma complex_polar_re_im (z : ℂ) :
    ‖z‖ * Real.cos z.arg = z.re ∧ ‖z‖ * Real.sin z.arg = z.im := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hre := congr_arg Complex.re h
  have him := congr_arg Complex.im h
  rw [Complex.exp_mul_I] at hre him
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.cos_ofReal_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add,
    Complex.add_im, Complex.cos_ofReal_im] at hre him
  exact ⟨hre, him⟩

private lemma complex_pow_polar (z : ℂ) (k : ℕ) :
    (z ^ k).re = ‖z‖ ^ k * Real.cos ((k : ℝ) * z.arg) ∧
      (z ^ k).im = ‖z‖ ^ k * Real.sin ((k : ℝ) * z.arg) := by
  have h1 := complex_polar_re_im z
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Complex.mul_re, Complex.mul_im, ih.1, ih.2, ← h1.1, ← h1.2]
    push_cast
    rw [add_mul, one_mul, Real.cos_add, Real.sin_add, pow_succ]
    constructor <;> ring

private lemma exists_real_and_complex_root_of_neg_disc {a b : ℝ} (hb : b ≠ 0)
    (hD : 4 * a ^ 3 - 27 * b ^ 2 < 0) :
    ∃ (ρ : ℝ) (w : ℂ),
      ρ ≠ 0 ∧ ρ ^ 3 - a * ρ - b = 0 ∧
      w.im > 0 ∧ w ^ 3 - (a : ℂ) * w - (b : ℂ) = 0 ∧
      w.re = -ρ / 2 ∧ ‖w‖ ^ 2 = ρ ^ 2 - a := by
  set P : ℝ → ℝ := fun x ↦ x ^ 3 - a * x - b
  have hP_cont : Continuous P := by fun_prop
  set M : ℝ := |a| + |b| + 2
  have hM_ge2 : 2 ≤ M := by dsimp only [M]; linarith [abs_nonneg a, abs_nonneg b]
  have hM2 : |a| + |b| + 1 < M ^ 2 := by
    dsimp only [M]
    nlinarith [abs_nonneg a, abs_nonneg b]
  have hP_M : 0 < P M := by
    have h1 : a * M ≤ |a| * M := mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith)
    have h2 : M ^ 3 = M * M ^ 2 := by ring
    dsimp only [P]
    nlinarith [h1, h2, hM2, hM_ge2, le_abs_self b, abs_nonneg b]
  have hP_nM : P (-M) < 0 := by
    have h1 : a * M ≤ |a| * M := mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith)
    have h2 : (-M) ^ 3 = -(M * M ^ 2) := by ring
    dsimp only [P]
    nlinarith [h1, h2, hM2, hM_ge2, neg_le_abs b, abs_nonneg b]
  obtain ⟨ρ, _, hρ⟩ :=
    intermediate_value_Icc (by dsimp only [M]; linarith [abs_nonneg a, abs_nonneg b] : -M ≤ M)
      hP_cont.continuousOn ⟨hP_nM.le, hP_M.le⟩
  have hρ_ne : ρ ≠ 0 := fun h ↦ hb (by linear_combination -hρ + (ρ ^ 2 - a) * h)
  have hdisc_neg : 4 * a - 3 * ρ ^ 2 < 0 := by
    have hb_eq : b = ρ * (ρ ^ 2 - a) := by linear_combination -hρ
    have hid : 4 * a ^ 3 - 27 * b ^ 2 = (a - 3 * ρ ^ 2) ^ 2 * (4 * a - 3 * ρ ^ 2) := by
      rw [hb_eq]; ring
    nlinarith [sq_nonneg (a - 3 * ρ ^ 2)]
  set s : ℝ := Real.sqrt (3 * ρ ^ 2 - 4 * a)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 3 * ρ ^ 2 - 4 * a := Real.sq_sqrt (by linarith)
  let w : ℂ := ⟨-ρ / 2, s / 2⟩
  have hw_quad : w ^ 2 + (ρ : ℂ) * w + ((ρ ^ 2 - a : ℝ) : ℂ) = 0 := by
    apply Complex.ext
    · simp only [w, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re]
      linarith [hs_sq]
    · simp only [w, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im]
      ring
  have hw_cubic : w ^ 3 - (a : ℂ) * w - (b : ℂ) = 0 := by
    have hρ_c : (ρ : ℂ) ^ 3 - (a : ℂ) * (ρ : ℂ) - (b : ℂ) = 0 := by exact_mod_cast hρ
    push_cast at hw_quad
    linear_combination (w - (ρ : ℂ)) * hw_quad + hρ_c
  have hnorm_sq : ‖w‖ ^ 2 = ρ ^ 2 - a := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [w]
    linarith [hs_sq]
  exact ⟨ρ, w, hρ_ne, hρ, by simp [w, hs_pos], hw_cubic, rfl, hnorm_sq⟩

/-- Negative-discriminant branch (`4 * a^3 - 27 * b^2 < 0`, `a ≠ 0`, `b ≠ 0`) of the
eventually-all-one case in Theorem 6.5. -/
theorem periodic_all_one_complex_roots {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    {u : ℕ → Fin 2} {m : ℕ} (h1 : ∀ n ≥ m, u n = 1)
    (hD : 4 * (a : ℝ) ^ 3 - 27 * (b : ℝ) ^ 2 < 0) :
    let f := metaFib a b u
    let t := periodPreperiod u m
    ((∀ n ≥ t, projRatioSeq f (n + 1) = projRatioSeq f n) ∨
      (∃ r ∈ ({3, 4, 6} : Finset ℕ), ∀ n ≥ t, projRatioSeq f (n + r) = projRatioSeq f n)) ∨
    (∃ p : OnePoint ℝ, Filter.Tendsto (fun k ↦ projRatioSeq f (t + k)) Filter.atTop (𝓝 p)) ∨
    (Dense (realSeqRatioSet f) ∧ keplerSet f = Set.univ) := by
  intro f t
  obtain ⟨ρ, w, hρ_ne, hρ, hw_im_pos, hw_cubic, hw_re, hnorm_sq⟩ :=
    exists_real_and_complex_root_of_neg_disc (Int.cast_ne_zero.mpr hb) hD
  set r : ℝ := ‖w‖
  set θ : ℝ := w.arg
  have hw_im_ne : w.im ≠ 0 := hw_im_pos.ne'
  have hr_pos : 0 < r := norm_pos_iff.mpr fun h ↦ hw_im_ne (by simp [h])
  have hr_ne : r ≠ 0 := hr_pos.ne'
  obtain ⟨hrcos, hrsin⟩ := complex_polar_re_im w
  have hρ_eq : ρ = -2 * r * Real.cos θ := by linarith
  have hsin_pos : 0 < Real.sin θ := by nlinarith
  have hcos_ne : Real.cos θ ≠ 0 := fun h ↦ hρ_ne (by rw [hρ_eq, h]; ring)
  have ha_eq : (a : ℝ) = r ^ 2 * (2 * Real.cos (2 * θ) + 1) := by
    rw [Real.cos_two_mul]
    linear_combination hnorm_sq + (ρ + (-2 * r * Real.cos θ)) * hρ_eq
  have hb_eq : (b : ℝ) = ρ * r ^ 2 := by
    linear_combination -hρ - ρ * hnorm_sq
  have hu_eq : (a : ℝ) / (b : ℝ) * ρ - 1 = 2 * Real.cos (2 * θ) := by
    have hb_r : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    rw [ha_eq, hb_eq]
    field_simp [hr_ne, hρ_ne]
    ring
  have hrec_trig : ∀ c₀ c₁ c₂ : ℝ, ∀ k : ℕ,
      let g := fun j : ℕ ↦ c₀ * ρ ^ j + r ^ j * (c₁ * Real.cos ((j : ℝ) * θ) +
        c₂ * Real.sin ((j : ℝ) * θ))
      g (k + 3) = (a : ℝ) * g (k + 1) + (b : ℝ) * g k := by
    intro c₀ c₁ c₂ k
    dsimp only
    have hw_rec : w ^ (k + 3) = (a : ℂ) * w ^ (k + 1) + (b : ℂ) * w ^ k := by
      linear_combination w ^ k * hw_cubic
    have hre := congr_arg Complex.re hw_rec
    have him := congr_arg Complex.im hw_rec
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero] at hre him
    rw [(complex_pow_polar w (k + 3)).1, (complex_pow_polar w (k + 1)).1,
      (complex_pow_polar w k).1] at hre
    rw [(complex_pow_polar w (k + 3)).2, (complex_pow_polar w (k + 1)).2,
      (complex_pow_polar w k).2] at him
    linear_combination c₀ * ρ ^ k * hρ + c₁ * hre + c₂ * him
  set y₀ : ℝ := (f t : ℝ)
  set y₁ : ℝ := (f (t + 1) : ℝ)
  set y₂ : ℝ := (f (t + 2) : ℝ)
  set x : ℝ := w.re
  set y : ℝ := w.im
  set Δ : ℝ := (ρ - x) ^ 2 + y ^ 2
  have hΔ_pos : 0 < Δ := by positivity
  set c₀ : ℝ := (y₂ - 2 * x * y₁ + (x ^ 2 + y ^ 2) * y₀) / Δ
  set c₁ : ℝ := y₀ - c₀
  set c₂ : ℝ := (y₁ - y₀ * x - c₀ * (ρ - x)) / y
  have hclosed : ∀ k : ℕ, (f (t + k) : ℝ) =
      c₀ * ρ ^ k + r ^ k * (c₁ * Real.cos ((k : ℝ) * θ) + c₂ * Real.sin ((k : ℝ) * θ)) := by
    refine rec3_unique (a := (a : ℝ)) (b := (b : ℝ))
      (fun k ↦ by exact_mod_cast metaFib_all_one_rec a b u m h1 k)
      (hrec_trig c₀ c₁ c₂) ?_ ?_ ?_
    · simp [y₀, c₁]
    · simp only [Nat.cast_one, one_mul, pow_one]
      have : r * (c₁ * Real.cos θ + c₂ * Real.sin θ) = c₁ * x + c₂ * y := by
        dsimp only [x, y]; linear_combination c₁ * hrcos + c₂ * hrsin
      rw [this]
      dsimp only [c₁, c₂]
      field_simp [hw_im_ne]
      ring
    · simp only [Nat.cast_ofNat]
      have h2c : r ^ 2 * Real.cos (2 * θ) = x ^ 2 - y ^ 2 := by
        rw [Real.cos_two_mul]
        have h1' : r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) = x ^ 2 + y ^ 2 := by
          dsimp only [x, y]; linear_combination (r * Real.cos θ + x) * hrcos +
            (r * Real.sin θ + y) * hrsin
        have hsc := Real.sin_sq_add_cos_sq θ
        have hcx : r ^ 2 * Real.cos θ ^ 2 = x ^ 2 := by
          dsimp only [x]; linear_combination (r * Real.cos θ + x) * hrcos
        linear_combination 2 * hcx - h1' + r ^ 2 * hsc
      have h2s : r ^ 2 * Real.sin (2 * θ) = 2 * x * y := by
        rw [Real.sin_two_mul]
        dsimp only [x, y]
        linear_combination 2 * (r * Real.sin θ) * hrcos + 2 * x * hrsin
      have hlin : r ^ 2 * (c₁ * Real.cos (2 * θ) + c₂ * Real.sin (2 * θ)) =
          c₁ * (x ^ 2 - y ^ 2) + c₂ * (2 * x * y) := by
        linear_combination c₁ * h2c + c₂ * h2s
      rw [hlin]
      dsimp only [c₁, c₂, c₀, Δ]
      field_simp [hw_im_ne, hΔ_pos.ne']
      ring
  by_cases hc12 : c₁ = 0 ∧ c₂ = 0
  · left; left
    exact periodic_one_of_geometric (γ := c₀) hρ_ne fun k ↦ by
      rw [hclosed k, hc12.1, hc12.2]; ring
  · let z : ℂ := ⟨c₁, -c₂⟩
    set A : ℝ := ‖z‖
    set φ : ℝ := z.arg
    have hz_ne : z ≠ 0 := by
      intro h0
      apply hc12
      have hre := congr_arg Complex.re h0
      have him := congr_arg Complex.im h0
      simp only [z, Complex.zero_re, Complex.zero_im, neg_eq_zero] at hre him
      exact ⟨hre, him⟩
    have hA_pos : 0 < A := norm_pos_iff.mpr hz_ne
    have hA_ne : A ≠ 0 := hA_pos.ne'
    obtain ⟨hAcos, hAsin⟩ := complex_polar_re_im z
    have hAcos' : A * Real.cos φ = c₁ := hAcos
    have hAsin' : A * Real.sin φ = -c₂ := hAsin
    have hphase : ∀ k : ℕ,
        (f (t + k) : ℝ) = c₀ * ρ ^ k + A * r ^ k * Real.cos ((k : ℝ) * θ + φ) := by
      intro k
      rw [hclosed k, Real.cos_add]
      linear_combination -r ^ k * Real.cos ((k : ℝ) * θ) * hAcos' +
        r ^ k * Real.sin ((k : ℝ) * θ) * hAsin'
    have hρ_ne_r : |ρ| ≠ r := by
      intro heq
      have hsq : ρ ^ 2 = r ^ 2 := by
        have := congr_arg (fun v : ℝ ↦ v ^ 2) heq
        simpa [sq_abs] using this
      have ha0 : (a : ℝ) = 0 := by linarith [hnorm_sq]
      exact ha (Int.cast_eq_zero.mp ha0)
    by_cases hdom : c₀ ≠ 0 ∧ r < |ρ|
    · right; left
      have hrat : |r / ρ| < 1 := by
        rw [abs_div, abs_of_pos hr_pos, div_lt_one (abs_pos.mpr hρ_ne)]
        exact hdom.2
      have hpow0 : Filter.Tendsto (fun k : ℕ ↦ |r / ρ| ^ k) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by simpa [abs_abs] using hrat)
      have hosc : ∀ ψ : ℝ, Filter.Tendsto
          (fun k : ℕ ↦ (r / ρ) ^ k * Real.cos ((k : ℝ) * θ + ψ)) Filter.atTop (𝓝 0) := by
        intro ψ
        refine squeeze_zero_norm (a := fun k : ℕ ↦ |r / ρ| ^ k) (fun k ↦ ?_) hpow0
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      refine ⟨(((c₀ * ρ / c₀ : ℝ) : OnePoint ℝ)), ?_⟩
      refine tendsto_tail_of_scaled hdom.1
        (scale := fun k ↦ ρ ^ k)
        (num := fun k ↦ c₀ * ρ + (A * r) * ((r / ρ) ^ k * Real.cos ((k : ℝ) * θ + (φ + θ))))
        (den := fun k ↦ c₀ + A * ((r / ρ) ^ k * Real.cos ((k : ℝ) * θ + φ)))
        (fun k ↦ pow_ne_zero k hρ_ne)
        (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_
      · rw [show t + k + 1 = t + (k + 1) by omega, hphase (k + 1), pow_succ, pow_succ, add_div,
          show c₀ * (ρ ^ k * ρ) / ρ ^ k = c₀ * ρ by field_simp [pow_ne_zero k hρ_ne],
          div_pow]
        have hang : ((k + 1 : ℕ) : ℝ) * θ + φ = (k : ℝ) * θ + (φ + θ) := by push_cast; ring
        rw [hang]
        ring
      · rw [hphase k, add_div, mul_div_cancel_right₀ _ (pow_ne_zero k hρ_ne), div_pow]
        ring
      · simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (hosc (φ + θ)))
      · simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (hosc φ))
    · have hsub : c₀ = 0 ∨ |ρ| < r := by
        rcases lt_or_gt_of_ne hρ_ne_r with hlt | hgt
        · exact Or.inr hlt
        · left; by_contra hc₀; exact hdom ⟨hc₀, hgt⟩
      by_cases hirr : Irrational (θ / Real.pi)
      · right; right
        have he1 : Filter.Tendsto (fun k : ℕ ↦ (c₀ / A) * (ρ / r) ^ k) Filter.atTop (𝓝 0) := by
          rcases hsub with hc₀ | hlt
          · simp [hc₀]
          · have hrat : |ρ / r| < 1 := by
              rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]; exact hlt
            simpa using tendsto_const_nhds.mul
              (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hrat)
        have he0 : Filter.Tendsto (fun k : ℕ ↦ (c₀ / A) * (ρ / r) ^ (k + 1))
            Filter.atTop (𝓝 0) := by
          simpa [pow_succ, mul_assoc] using he1.mul_const (ρ / r)
        have hdense : Dense (realSeqRatioSet f) :=
          dense_real_of_trig_ratio_perturb (φ₀ := φ + θ) (φ₁ := φ) hr_ne hirr
            (by simpa using hsin_pos.ne') he0 he1
            fun k hden ↦ by
              have hfk_eq : (f (t + k) : ℝ) =
                  A * r ^ k * (Real.cos ((k : ℝ) * θ + φ) + (c₀ / A) * (ρ / r) ^ k) := by
                rw [hphase k, div_pow]
                field_simp [hA_ne, pow_ne_zero k hr_ne]
                ring
              have hfk1_eq : (f (t + k + 1) : ℝ) =
                  A * r ^ (k + 1) * (Real.cos ((k : ℝ) * θ + (φ + θ)) +
                    (c₀ / A) * (ρ / r) ^ (k + 1)) := by
                have hang : ((k + 1 : ℕ) : ℝ) * θ + φ = (k : ℝ) * θ + (φ + θ) := by
                  push_cast; ring
                rw [show t + k + 1 = t + (k + 1) by omega, hphase (k + 1), hang, div_pow]
                field_simp [hA_ne, pow_ne_zero (k + 1) hr_ne]
                ring
              have hfk_ne : f (t + k) ≠ 0 := by
                intro h0
                have h0' : (f (t + k) : ℝ) = 0 := by exact_mod_cast h0
                rw [hfk_eq] at h0'
                exact mul_ne_zero (mul_ne_zero hA_ne (pow_ne_zero k hr_ne)) hden h0'
              refine ⟨t + k, hfk_ne, ?_⟩
              rw [hfk1_eq, hfk_eq, pow_succ]
              field_simp [hA_ne, pow_ne_zero k hr_ne, hden]
              ring
        exact ⟨hdense, keplerSet_eq_univ_of_dense hdense⟩
      · left; right
        have hrat : ∃ q : ℚ, θ / Real.pi = (q : ℝ) := by
          rw [Irrational, Set.mem_range, not_not] at hirr
          obtain ⟨q, hq⟩ := hirr
          exact ⟨q, hq.symm⟩
        obtain ⟨k, hk⟩ := cubic_two_cos_int_of_rat_angle ha hb hw_im_ne hρ hw_cubic hu_eq hrat
        have hcos_le : |Real.cos (2 * θ)| ≤ 1 := Real.abs_cos_le_one _
        have hk_lo : -2 ≤ k := by
          have : (-2 : ℝ) ≤ (k : ℝ) := by linarith only [hk, neg_le_of_abs_le hcos_le]
          exact_mod_cast this
        have hk_hi : k ≤ 2 := by
          have : (k : ℝ) ≤ 2 := by linarith only [hk, le_of_abs_le hcos_le]
          exact_mod_cast this
        have hk_ne2 : k ≠ 2 := by
          intro h2
          have hcos1 : Real.cos (2 * θ) = 1 := by rw [h2] at hk; push_cast at hk; linarith only [hk]
          have hsin0 : Real.sin θ ^ 2 = 0 := by
            nlinarith only [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ, hcos1]
          nlinarith only [hsin_pos, hsin0]
        have hk_ne_n2 : k ≠ -2 := by
          intro h2
          have hcosn1 : Real.cos (2 * θ) = -1 := by
            rw [h2] at hk; push_cast at hk; linarith only [hk]
          have hcos0 : Real.cos θ ^ 2 = 0 := by linarith only [Real.cos_two_mul θ, hcosn1]
          exact hcos_ne (sq_eq_zero_iff.mp hcos0)
        have hk_ne_n1 : k ≠ -1 := by
          intro h1'
          have ha0 : (a : ℝ) = 0 := by rw [ha_eq, hk, h1']; norm_num
          exact ha (Int.cast_eq_zero.mp ha0)
        have hk01 : k = 0 ∨ k = 1 := by omega
        have hρ_gt_r : r < |ρ| := by
          have hcos2_ge : (1 : ℝ) / 2 ≤ Real.cos θ ^ 2 := by
            have hk_ge : (0 : ℝ) ≤ (k : ℝ) := by
              rcases hk01 with rfl | rfl <;> norm_num
            linarith only [hk, hk_ge, Real.cos_two_mul θ]
          have hsq : r ^ 2 < ρ ^ 2 := by
            have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
            have hρ2 : ρ ^ 2 = 4 * r ^ 2 * Real.cos θ ^ 2 := by rw [hρ_eq]; ring
            nlinarith only [hcos2_ge, hr2, hρ2]
          have hsq' : |r| ^ 2 < |ρ| ^ 2 := by simpa [sq_abs] using hsq
          have hlt : |r| < |ρ| := lt_of_pow_lt_pow_left₀ 2 (abs_nonneg ρ) hsq'
          rwa [abs_of_pos hr_pos] at hlt
        have hc₀_zero : c₀ = 0 := hsub.resolve_right (not_lt.mpr hρ_gt_r.le)
        rcases hk01 with rfl | rfl
        · refine ⟨4, by decide, fun n hn ↦ ?_⟩
          have hcos2 : Real.cos (2 * θ) = 0 := by push_cast at hk; linarith only [hk]
          have hcos4 : Real.cos (4 * θ) = -1 := by
            rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, hcos2]; ring
          have hsin4 : Real.sin (4 * θ) = 0 := by
            rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul, hcos2]; ring
          have hstep : ∀ j ≥ t, (f (j + 4) : ℝ) = -(r ^ 4) * (f j : ℝ) := by
            intro j hj
            have h1' := hclosed (j - t)
            have h2' := hclosed (j - t + 4)
            rw [show t + (j - t) = j by omega] at h1'
            rw [show t + (j - t + 4) = j + 4 by omega] at h2'
            rw [h2', h1', hc₀_zero, zero_mul, zero_mul, zero_add, zero_add]
            have hca : Real.cos (((j - t + 4 : ℕ) : ℝ) * θ) =
                -Real.cos (((j - t : ℕ) : ℝ) * θ) := by
              rw [show ((j - t + 4 : ℕ) : ℝ) * θ = ((j - t : ℕ) : ℝ) * θ + 4 * θ by
                push_cast; ring, Real.cos_add, hcos4, hsin4]
              ring
            have hsa : Real.sin (((j - t + 4 : ℕ) : ℝ) * θ) =
                -Real.sin (((j - t : ℕ) : ℝ) * θ) := by
              rw [show ((j - t + 4 : ℕ) : ℝ) * θ = ((j - t : ℕ) : ℝ) * θ + 4 * θ by
                push_cast; ring, Real.sin_add, hcos4, hsin4]
              ring
            rw [hca, hsa, pow_add]
            ring
          exact projRatioSeq_eq_of_mul_real (neg_ne_zero.mpr (pow_ne_zero 4 hr_ne))
            (hstep n hn) (by simpa [Nat.add_assoc] using hstep (n + 1) (by omega))
        · refine ⟨6, by decide, fun n hn ↦ ?_⟩
          have hcos2 : Real.cos (2 * θ) = 1 / 2 := by push_cast at hk; linarith only [hk]
          have hcos6 : Real.cos (6 * θ) = -1 := by
            rw [show 6 * θ = 3 * (2 * θ) by ring, Real.cos_three_mul, hcos2]; norm_num
          have hsin6 : Real.sin (6 * θ) = 0 := by
            have hsq : Real.sin (6 * θ) ^ 2 = 0 := by
              nlinarith only [Real.sin_sq_add_cos_sq (6 * θ), hcos6]
            exact sq_eq_zero_iff.mp hsq
          have hstep : ∀ j ≥ t, (f (j + 6) : ℝ) = -(r ^ 6) * (f j : ℝ) := by
            intro j hj
            have h1' := hclosed (j - t)
            have h2' := hclosed (j - t + 6)
            rw [show t + (j - t) = j by omega] at h1'
            rw [show t + (j - t + 6) = j + 6 by omega] at h2'
            rw [h2', h1', hc₀_zero, zero_mul, zero_mul, zero_add, zero_add]
            have hca : Real.cos (((j - t + 6 : ℕ) : ℝ) * θ) =
                -Real.cos (((j - t : ℕ) : ℝ) * θ) := by
              rw [show ((j - t + 6 : ℕ) : ℝ) * θ = ((j - t : ℕ) : ℝ) * θ + 6 * θ by
                push_cast; ring, Real.cos_add, hcos6, hsin6]
              ring
            have hsa : Real.sin (((j - t + 6 : ℕ) : ℝ) * θ) =
                -Real.sin (((j - t : ℕ) : ℝ) * θ) := by
              rw [show ((j - t + 6 : ℕ) : ℝ) * θ = ((j - t : ℕ) : ℝ) * θ + 6 * θ by
                push_cast; ring, Real.sin_add, hcos6, hsin6]
              ring
            rw [hca, hsa, pow_add]
            ring
          exact projRatioSeq_eq_of_mul_real (neg_ne_zero.mpr (pow_ne_zero 6 hr_ne))
            (hstep n hn) (by simpa [Nat.add_assoc] using hstep (n + 1) (by omega))

end Papers.arxiv_2412_11319
