module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Blatt, Uta Freiberg, Vladimir
   Shikhman, "Mathematics of Family Planning in Talmud", arXiv:2408.09387 (v1),
   https://arxiv.org/abs/2408.09387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09387.Expectations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Beit Hillel `(1, 1, p)` and Beit Shammai `(2, 0, p)` Rules (`arXiv:2408.09387v1`, Section 1)

This module formalizes all series representations, explicit closed forms, equal-probability
values (`p = 1/2`), the Golden ratio characterization `F_H(p) = F_S(p) ↔ p = (-1 + √5)/2`,
and the constant gender ratios `r_H(p) = r_S(p) = p / (1 - p)` from Section 1 of the paper.
We also record the exact counterexamples at `p = 1/2` to the missing binomial factor `ℓ` in the
Section 1 display series for `F_S(p)` and `G_S(p)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2408_09387

section SeriesIdentities

/-- Summability of `(ℓ + 1)(ℓ + 2) r^ℓ` for `0 ≤ r < 1`. -/
theorem summable_succ_mul_add_two_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun ℓ : ℕ ↦ ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * r ^ ℓ)) := by
  have h1 := ((summable_succ_mul_choose_mul_pow 1 hr0 hr1).add
    (summable_succ_mul_choose_mul_pow 0 hr0 hr1)).mul_left 2
  refine h1.of_nonneg_of_le (fun ℓ ↦ by positivity) (fun ℓ ↦ ?_)
  have hch1 : ((ℓ.choose 1 : ℕ) : ℝ) = (ℓ : ℝ) := by simp
  have hch0 : ((ℓ.choose 0 : ℕ) : ℝ) = 1 := by simp
  rw [hch1, hch0]
  have hpoly : (ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) ≤ 2 * ((ℓ + 1 : ℝ) * (ℓ : ℝ) + (ℓ + 1 : ℝ) * 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  calc (ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * r ^ ℓ
      ≤ (2 * ((ℓ + 1 : ℝ) * (ℓ : ℝ) + (ℓ + 1 : ℝ) * 1)) * r ^ ℓ :=
        mul_le_mul_of_nonneg_right hpoly (pow_nonneg hr0 ℓ)
    _ = 2 * ((ℓ + 1 : ℝ) * (ℓ : ℝ) * r ^ ℓ + (ℓ + 1 : ℝ) * 1 * r ^ ℓ) := by ring

/-- `∑' ℓ : ℕ, (ℓ + 1)(ℓ + 2) r^ℓ = 2 / (1 - r)^3` for `0 ≤ r < 1`. -/
theorem tsum_succ_mul_add_two_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * r ^ ℓ)) = 2 / (1 - r) ^ 3 := by
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hs := summable_succ_mul_add_two_mul_pow hr0 hr1
  have hshift : (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * r ^ ℓ)) =
      2 + ∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * (ℓ + 3 : ℝ) * r ^ (ℓ + 1)) := by
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
    norm_num
    refine tsum_congr fun ℓ ↦ by ring
  have hsub_sum :
      (∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * (ℓ + 3 : ℝ) * r ^ (ℓ + 1))) -
        (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * r ^ (ℓ + 1))) =
      2 * ∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * r ^ (ℓ + 1)) := by
    have hs1 : Summable (fun ℓ : ℕ ↦ ((ℓ + 2 : ℝ) * (ℓ + 3 : ℝ) * r ^ (ℓ + 1))) :=
      ((summable_nat_add_iff 1).mpr hs).congr fun ℓ ↦ by push_cast; ring
    have hs2 : Summable (fun ℓ : ℕ ↦ ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * r ^ (ℓ + 1))) :=
      (hs.mul_left r).congr fun ℓ ↦ by rw [pow_succ]; ring
    rw [← hs1.tsum_sub hs2, ← tsum_mul_left]
    refine tsum_congr fun ℓ ↦ by ring
  have hgeom2 : 2 + 2 * ∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * r ^ (ℓ + 1)) =
      2 * ∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * r ^ ℓ) := by
    have hs_lin := summable_succ_mul_choose_mul_pow 0 hr0 hr1
    have hs_lin' : Summable (fun ℓ : ℕ ↦ ((ℓ + 1 : ℝ) * r ^ ℓ)) :=
      hs_lin.congr fun ℓ ↦ by simp
    rw [hs_lin'.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
    have hcongr : (∑' ℓ : ℕ, ((ℓ + 1 + 1 : ℝ) * r ^ (ℓ + 1))) =
        ∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * r ^ (ℓ + 1)) :=
      tsum_congr fun ℓ ↦ by ring
    rw [hcongr]
    ring
  have hmul_eq : (1 - r) * (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * r ^ ℓ)) =
      2 / (1 - r) ^ 2 := by
    have hmul_r : r * (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * r ^ ℓ)) =
        ∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * r ^ (ℓ + 1)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun ℓ ↦ by rw [pow_succ]; ring
    calc (1 - r) * (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * r ^ ℓ))
        = (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * r ^ ℓ)) -
            r * (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * r ^ ℓ)) := by ring
      _ = 2 + ((∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * (ℓ + 3 : ℝ) * r ^ (ℓ + 1))) -
            (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * r ^ (ℓ + 1)))) := by
          rw [hmul_r, hshift]; ring
      _ = 2 + 2 * ∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * r ^ (ℓ + 1)) := by rw [hsub_sum]
      _ = 2 * ∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * r ^ ℓ) := hgeom2
      _ = 2 * (1 / (1 - r) ^ 2) := by rw [tsum_succ_mul_pow_of_abs_lt_one hr_abs]
      _ = 2 / (1 - r) ^ 2 := by ring
  have h1r0 : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  rw [eq_div_iff (pow_ne_zero 3 h1r0)]
  calc (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * r ^ ℓ)) * (1 - r) ^ 3
      = ((1 - r) * (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * r ^ ℓ))) * (1 - r) ^ 2 := by ring
    _ = (2 / (1 - r) ^ 2) * (1 - r) ^ 2 := by rw [hmul_eq]
    _ = 2 := div_mul_cancel₀ 2 (pow_ne_zero 2 h1r0)

end SeriesIdentities

section BeitHillelAndShammai

/-- Series representation of `F_H(p)` in Section 1:
`F_H(p) = ∑_{ℓ=1}^∞ (ℓ + 1) p^ℓ (1 - p) + ∑_{ℓ=1}^∞ (ℓ + 1) p (1 - p)^ℓ`. -/
theorem IsBirthProcess.hillelFamilySize_eq_tsum
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    hillelFamilySize μ ξ =
      (∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * p ^ (ℓ + 1) * (1 - p))) +
      (∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * p * (1 - p) ^ (ℓ + 1))) := by
  rw [hillelFamilySize_def, h.expectedFamilySize_eq_tsum (Or.inl one_ne_zero)]
  have hshift : (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * stoppingTimePmf p 1 1 ℓ)) =
      (∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * stoppingTimePmf p 1 1 (ℓ + 1))) := by
    rw [Summable.tsum_eq_zero_add (summable_succ_mul_stoppingTimePmf h.pos h.lt_one 1 1)]
    have h0 : stoppingTimePmf p 1 1 0 = 0 := stoppingTimePmf_eq_zero_of_lt (by omega)
    simp only [Nat.cast_zero, zero_add, h0, mul_zero, Nat.cast_add, Nat.cast_one]
    refine tsum_congr fun ℓ ↦ by ring
  rw [hshift]
  have hs1 : Summable (fun ℓ : ℕ ↦ ((ℓ + 2 : ℝ) * p ^ (ℓ + 1) * (1 - p))) := by
    have h1 := (summable_succ_mul_choose_mul_pow 0 h.pos.le h.lt_one).mul_left (p * (1 - p))
    have h2 := (summable_choose_mul_pow 0 h.pos.le h.lt_one).mul_left (p * (1 - p))
    refine (h1.add h2).congr fun ℓ ↦ ?_
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_succ]
    ring
  have hs2 : Summable (fun ℓ : ℕ ↦ ((ℓ + 2 : ℝ) * p * (1 - p) ^ (ℓ + 1))) := by
    have h1p0 : 0 < 1 - p := sub_pos.mpr h.lt_one
    have h1p1 : 1 - p < 1 := sub_lt_self 1 h.pos
    have h1 := (summable_succ_mul_choose_mul_pow 0 h1p0.le h1p1).mul_left (p * (1 - p))
    have h2 := (summable_choose_mul_pow 0 h1p0.le h1p1).mul_left (p * (1 - p))
    refine (h1.add h2).congr fun ℓ ↦ ?_
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_succ]
    ring
  rw [← hs1.tsum_add hs2]
  refine tsum_congr fun ℓ ↦ ?_
  rw [stoppingTimePmf_def]
  simp only [le_refl, Nat.sub_self, zero_add, Nat.le_add_left, and_self, ↓reduceIte,
    Nat.choose_zero_right, Nat.cast_one, pow_one, Nat.add_sub_cancel, add_zero]
  ring

/-- Explicit formula `F_H(p) = (p^2 - p + 1) / (p - p^2)` in Section 1. -/
theorem IsBirthProcess.hillelFamilySize_eq
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    hillelFamilySize μ ξ = (p ^ 2 - p + 1) / (p - p ^ 2) := by
  rw [h.hillelFamilySize_eq_tsum]
  have hp_abs : |p| < 1 := abs_lt.mpr ⟨by linarith [h.pos], h.lt_one⟩
  have h1p_abs : |1 - p| < 1 := abs_lt.mpr ⟨by linarith [h.lt_one], by linarith [h.pos]⟩
  have hs1 : (∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * p ^ (ℓ + 1) * (1 - p))) =
      (1 - p) * ((∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * p ^ (ℓ + 1))) + (∑' ℓ : ℕ, p ^ (ℓ + 1))) := by
    have ha := (summable_succ_mul_choose_mul_pow 0 h.pos.le h.lt_one).mul_left p
    have hb := (summable_choose_mul_pow 0 h.pos.le h.lt_one).mul_left p
    have ha' : Summable (fun ℓ : ℕ ↦ ((ℓ + 1 : ℝ) * p ^ (ℓ + 1))) :=
      ha.congr fun ℓ ↦ by simp [pow_succ]; ring
    have hb' : Summable (fun ℓ : ℕ ↦ p ^ (ℓ + 1)) :=
      hb.congr fun ℓ ↦ by simp [pow_succ]; ring
    rw [← ha'.tsum_add hb', ← tsum_mul_left]
    refine tsum_congr fun ℓ ↦ by ring
  have hs2 : (∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * p * (1 - p) ^ (ℓ + 1))) =
      p * ((∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (1 - p) ^ (ℓ + 1))) +
        (∑' ℓ : ℕ, (1 - p) ^ (ℓ + 1))) := by
    have ha := (summable_succ_mul_choose_mul_pow 0 (sub_nonneg.mpr h.lt_one.le)
      (sub_lt_self 1 h.pos)).mul_left (1 - p)
    have hb := (summable_choose_mul_pow 0 (sub_nonneg.mpr h.lt_one.le)
      (sub_lt_self 1 h.pos)).mul_left (1 - p)
    have ha' : Summable (fun ℓ : ℕ ↦ ((ℓ + 1 : ℝ) * (1 - p) ^ (ℓ + 1))) :=
      ha.congr fun ℓ ↦ by simp [pow_succ]; ring
    have hb' : Summable (fun ℓ : ℕ ↦ (1 - p) ^ (ℓ + 1)) :=
      hb.congr fun ℓ ↦ by simp [pow_succ]; ring
    rw [← ha'.tsum_add hb', ← tsum_mul_left]
    refine tsum_congr fun ℓ ↦ by ring
  rw [hs1, hs2, tsum_succ_mul_pow_succ_of_abs_lt_one hp_abs, tsum_pow_succ_of_abs_lt_one hp_abs,
    tsum_succ_mul_pow_succ_of_abs_lt_one h1p_abs, tsum_pow_succ_of_abs_lt_one h1p_abs]
  have hp0 : p ≠ 0 := h.pos.ne'
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr h.lt_one).ne'
  have h11p : 1 - (1 - p) = p := by ring
  rw [h11p]
  field_simp [hp0, h1p0]
  ring

/-- Series representation of `F_S(p)` (with the exact binomial weight `ℓ = choose ℓ 1`):
`F_S(p) = ∑_{ℓ=1}^∞ ℓ (ℓ + 1) p^2 (1 - p)^{ℓ - 1}`. -/
theorem IsBirthProcess.shammaiFamilySize_eq_tsum
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    shammaiFamilySize μ ξ = ∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * p ^ 2 * (1 - p) ^ ℓ) := by
  rw [shammaiFamilySize_def, h.expectedFamilySize_eq_tsum (Or.inl two_ne_zero)]
  have hshift : (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * stoppingTimePmf p 2 0 ℓ)) =
      (∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * stoppingTimePmf p 2 0 (ℓ + 1))) := by
    rw [Summable.tsum_eq_zero_add (summable_succ_mul_stoppingTimePmf h.pos h.lt_one 2 0)]
    have h0 : stoppingTimePmf p 2 0 0 = 0 := stoppingTimePmf_eq_zero_of_lt (by omega)
    simp only [Nat.cast_zero, zero_add, h0, mul_zero, Nat.cast_add, Nat.cast_one]
    refine tsum_congr fun ℓ ↦ by ring
  rw [hshift]
  refine tsum_congr fun ℓ ↦ ?_
  rw [stoppingTimePmf_def]
  have hc1 : 1 ≤ 2 ∧ 2 - 1 + 0 ≤ ℓ + 1 := by omega
  have hc2 : ¬ (1 ≤ 0 ∧ 2 + (0 - 1) ≤ ℓ + 1) := by omega
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hc1 hnot),
    ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hc2), add_zero]
  have hch : ((ℓ + 1).choose (2 - 1) : ℝ) = (ℓ + 1 : ℝ) := by
    simp [Nat.choose_one_right]
  have hexp : ℓ + 1 + 1 - 2 = ℓ := by omega
  rw [hch, hexp]
  ring

/-- Explicit formula `F_S(p) = 2 / p` in Section 1. -/
theorem IsBirthProcess.shammaiFamilySize_eq
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    shammaiFamilySize μ ξ = 2 / p := by
  rw [h.shammaiFamilySize_eq_tsum]
  have hrew : (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * p ^ 2 * (1 - p) ^ ℓ)) =
      p ^ 2 * ∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * (1 - p) ^ ℓ) := by
    rw [← tsum_mul_left]; refine tsum_congr fun ℓ ↦ by ring
  rw [hrew, tsum_succ_mul_add_two_mul_pow (sub_nonneg.mpr h.lt_one.le) (sub_lt_self 1 h.pos)]
  have hp0 : p ≠ 0 := h.pos.ne'
  have h11p : 1 - (1 - p) = p := by ring
  rw [h11p]
  field_simp [hp0]

/-- `F_H(1/2) = 3` in Section 1. -/
theorem IsBirthProcess.hillelFamilySize_half
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess (1 / 2) ξ μ) :
    hillelFamilySize μ ξ = 3 := by
  rw [h.hillelFamilySize_eq]; norm_num

/-- `F_S(1/2) = 4` in Section 1. -/
theorem IsBirthProcess.shammaiFamilySize_half
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess (1 / 2) ξ μ) :
    shammaiFamilySize μ ξ = 4 := by
  rw [h.shammaiFamilySize_eq]; norm_num

/-- Counterexample at `p = 1/2` to the unweighted series `∑_{ℓ=1}^∞ (ℓ + 1) p^2 (1 - p)^{ℓ - 1}`
in Section 1 (`3/2 ≠ 4 = F_S(1/2)`). -/
theorem IsBirthProcess.erratum_shammaiFamilySize_unweighted_series_ne
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess (1 / 2) ξ μ) :
    (∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ ℓ)) = 3 / 2 ∧
      (∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ ℓ)) ≠
        shammaiFamilySize μ ξ := by
  have hrew : (∑' ℓ : ℕ, ((ℓ + 2 : ℝ) * (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ ℓ)) =
      (1 / 2 : ℝ) ^ 2 * ((∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (1 / 2 : ℝ) ^ ℓ)) +
        (∑' ℓ : ℕ, (1 / 2 : ℝ) ^ ℓ)) := by
    have ha := (summable_succ_mul_choose_mul_pow 0 (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    have hb := (summable_choose_mul_pow 0 (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    have ha' : Summable (fun ℓ : ℕ ↦ ((ℓ + 1 : ℝ) * (1 / 2 : ℝ) ^ ℓ)) :=
      ha.congr fun ℓ ↦ by simp
    have hb' : Summable (fun ℓ : ℕ ↦ (1 / 2 : ℝ) ^ ℓ) := hb.congr fun ℓ ↦ by simp
    rw [← ha'.tsum_add hb', ← tsum_mul_left]
    refine tsum_congr fun ℓ ↦ by norm_num; ring
  rw [hrew, tsum_succ_mul_pow_of_abs_lt_one (by norm_num),
    (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).tsum_eq,
    h.shammaiFamilySize_half]
  norm_num

/-- Golden ratio characterization in Section 1:
for `p ∈ (0, 1)`, `F_H(p) = F_S(p) ↔ p = (-1 + √5) / 2`. -/
theorem IsBirthProcess.hillelFamilySize_eq_shammaiFamilySize_iff
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    hillelFamilySize μ ξ = shammaiFamilySize μ ξ ↔ p = (-1 + Real.sqrt 5) / 2 := by
  rw [h.hillelFamilySize_eq, h.shammaiFamilySize_eq]
  have hp0 : p ≠ 0 := h.pos.ne'
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr h.lt_one).ne'
  have hden : p - p ^ 2 ≠ 0 := by
    have : p - p ^ 2 = p * (1 - p) := by ring
    rw [this]; exact mul_ne_zero hp0 h1p0
  have hsqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_eq_div_iff hden hp0]
  constructor
  · intro heq
    have hcub : p * (p ^ 2 + p - 1) = p * 0 := by linear_combination heq
    have hquad0 : p ^ 2 + p - 1 = 0 := mul_left_cancel₀ hp0 hcub
    have hquad : (2 * p + 1) ^ 2 = Real.sqrt 5 ^ 2 := by
      rw [hsqrt5]
      linear_combination 4 * hquad0
    have hor := sq_eq_sq_iff_eq_or_eq_neg.mp hquad
    rcases hor with hpos | hneg
    · linarith
    · linarith [h.pos]
  · intro hp
    have hquad : (2 * p + 1) ^ 2 = Real.sqrt 5 ^ 2 := by
      have : 2 * p + 1 = Real.sqrt 5 := by linarith
      rw [this]
    rw [hsqrt5] at hquad
    have hquad0 : p ^ 2 + p - 1 = 0 := by linear_combination (1 / 4 : ℝ) * hquad
    linear_combination p * hquad0

/-- Series representation of `G_H(p)` in Section 1:
`G_H(p) = ∑_{ℓ=1}^∞ p^ℓ (1 - p) + ∑_{ℓ=1}^∞ ℓ p (1 - p)^ℓ`. -/
theorem IsBirthProcess.hillelGirls_eq_tsum
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    hillelGirls μ ξ =
      (∑' ℓ : ℕ, (p ^ (ℓ + 1) * (1 - p))) +
      (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * p * (1 - p) ^ (ℓ + 1))) := by
  rw [hillelGirls_def, h.expectedGirls_eq_tsum (Or.inl one_ne_zero)]
  have hshift : (∑' ℓ : ℕ, girlsStepPmf p 1 1 ℓ) =
      (∑' ℓ : ℕ, girlsStepPmf p 1 1 (ℓ + 1)) := by
    rw [Summable.tsum_eq_zero_add (summable_girlsStepPmf h.pos h.lt_one 1 1)]
    have h0 : girlsStepPmf p 1 1 0 = 0 := by
      rw [girlsStepPmf_def]; simp
    rw [h0, zero_add]
  rw [hshift]
  have hs1 : Summable (fun ℓ : ℕ ↦ p ^ (ℓ + 1) * (1 - p)) := by
    refine ((summable_choose_mul_pow 0 h.pos.le h.lt_one).mul_left (p * (1 - p))).congr fun ℓ ↦ ?_
    simp [pow_succ]; ring
  have hs2 : Summable (fun ℓ : ℕ ↦ ((ℓ + 1 : ℝ) * p * (1 - p) ^ (ℓ + 1))) := by
    refine ((summable_succ_mul_choose_mul_pow 0 (sub_nonneg.mpr h.lt_one.le)
      (sub_lt_self 1 h.pos)).mul_left (p * (1 - p))).congr fun ℓ ↦ ?_
    simp [pow_succ]; ring
  rw [← hs1.tsum_add hs2]
  refine tsum_congr fun ℓ ↦ ?_
  rw [girlsStepPmf_def]
  simp only [le_refl, Nat.sub_self, zero_add, Nat.le_add_left, and_self, ↓reduceIte,
    Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one, Nat.add_sub_cancel, add_zero,
    Nat.cast_add]
  ring

/-- Explicit formula `G_H(p) = (p^2 - p + 1) / p` in Section 1. -/
theorem IsBirthProcess.hillelGirls_eq
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    hillelGirls μ ξ = (p ^ 2 - p + 1) / p := by
  rw [h.hillelGirls_eq_tsum]
  have hp_abs : |p| < 1 := abs_lt.mpr ⟨by linarith [h.pos], h.lt_one⟩
  have h1p_abs : |1 - p| < 1 := abs_lt.mpr ⟨by linarith [h.lt_one], by linarith [h.pos]⟩
  have hs1 : (∑' ℓ : ℕ, (p ^ (ℓ + 1) * (1 - p))) = (1 - p) * ∑' ℓ : ℕ, p ^ (ℓ + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun ℓ ↦ by ring
  have hs2 : (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * p * (1 - p) ^ (ℓ + 1))) =
      p * ∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (1 - p) ^ (ℓ + 1)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun ℓ ↦ by ring
  rw [hs1, hs2, tsum_pow_succ_of_abs_lt_one hp_abs,
    tsum_succ_mul_pow_succ_of_abs_lt_one h1p_abs]
  have hp0 : p ≠ 0 := h.pos.ne'
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr h.lt_one).ne'
  have h11p : 1 - (1 - p) = p := by ring
  rw [h11p]
  field_simp [hp0, h1p0]
  ring

/-- Series representation of `G_S(p)` (with the exact binomial weight `ℓ = choose ℓ 1`):
`G_S(p) = ∑_{ℓ=1}^∞ ℓ (ℓ - 1) p^2 (1 - p)^{ℓ - 1}`. -/
theorem IsBirthProcess.shammaiGirls_eq_tsum
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    shammaiGirls μ ξ = ∑' ℓ : ℕ, ((ℓ : ℝ) * (ℓ + 1 : ℝ) * p ^ 2 * (1 - p) ^ ℓ) := by
  rw [shammaiGirls_def, h.expectedGirls_eq_tsum (Or.inl two_ne_zero)]
  have hshift : (∑' ℓ : ℕ, girlsStepPmf p 2 0 ℓ) =
      (∑' ℓ : ℕ, girlsStepPmf p 2 0 (ℓ + 1)) := by
    rw [Summable.tsum_eq_zero_add (summable_girlsStepPmf h.pos h.lt_one 2 0)]
    have h0 : girlsStepPmf p 2 0 0 = 0 := by
      rw [girlsStepPmf_def]; simp
    rw [h0, zero_add]
  rw [hshift]
  refine tsum_congr fun ℓ ↦ ?_
  rw [girlsStepPmf_def]
  have hc1 : 1 ≤ 2 ∧ 2 - 1 + 0 ≤ ℓ + 1 := by omega
  have hc2 : ¬ (1 ≤ 0 ∧ 2 + (0 - 1) ≤ ℓ + 1) := by omega
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hc1 hnot),
    ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hc2), add_zero]
  have hch : ((ℓ + 1).choose (2 - 1) : ℝ) = (ℓ + 1 : ℝ) := by
    simp [Nat.choose_one_right]
  have hexp : ℓ + 1 + 1 - 2 = ℓ := by omega
  rw [hch, hexp]

/-- Explicit formula `G_S(p) = 2 (1 - p) / p` in Section 1. -/
theorem IsBirthProcess.shammaiGirls_eq
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    shammaiGirls μ ξ = 2 * (1 - p) / p := by
  rw [h.shammaiGirls_eq_tsum]
  have hshift : (∑' ℓ : ℕ, ((ℓ : ℝ) * (ℓ + 1 : ℝ) * p ^ 2 * (1 - p) ^ ℓ)) =
      p ^ 2 * (1 - p) * ∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * (ℓ + 2 : ℝ) * (1 - p) ^ ℓ) := by
    have hs := (summable_succ_mul_add_two_mul_pow
      (sub_nonneg.mpr h.lt_one.le) (sub_lt_self 1 h.pos)).mul_left (p ^ 2 * (1 - p))
    have hs' : Summable (fun ℓ : ℕ ↦ ((ℓ : ℝ) * (ℓ + 1 : ℝ) * p ^ 2 * (1 - p) ^ ℓ)) := by
      rw [← summable_nat_add_iff 1]
      refine hs.congr fun ℓ ↦ ?_
      push_cast
      rw [pow_succ]
      ring
    rw [hs'.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one, Nat.cast_add, Nat.cast_one, zero_add,
      ← tsum_mul_left]
    refine tsum_congr fun ℓ ↦ by rw [pow_succ]; ring
  rw [hshift, tsum_succ_mul_add_two_mul_pow (sub_nonneg.mpr h.lt_one.le) (sub_lt_self 1 h.pos)]
  have hp0 : p ≠ 0 := h.pos.ne'
  have h11p : 1 - (1 - p) = p := by ring
  rw [h11p]
  field_simp [hp0]

/-- Counterexample at `p = 1/2` to the unweighted series `∑_{ℓ=1}^∞ (ℓ - 1) p^2 (1 - p)^{ℓ - 1}`
in Section 1 (`1/2 ≠ 2 = G_S(1/2)`). -/
theorem IsBirthProcess.erratum_shammaiGirls_unweighted_series_ne
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess (1 / 2) ξ μ) :
    (∑' ℓ : ℕ, ((ℓ : ℝ) * (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ ℓ)) = 1 / 2 ∧
      (∑' ℓ : ℕ, ((ℓ : ℝ) * (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ ℓ)) ≠
        shammaiGirls μ ξ := by
  have hrew : (∑' ℓ : ℕ, ((ℓ : ℝ) * (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ ℓ)) =
      (1 / 2 : ℝ) ^ 2 * ∑' ℓ : ℕ, ((ℓ : ℝ) * (1 / 2 : ℝ) ^ ℓ) := by
    rw [← tsum_mul_left]; refine tsum_congr fun ℓ ↦ by norm_num; ring
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  rw [hrew, (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).tsum_eq,
    h.shammaiGirls_eq]
  norm_num

/-- `G_H(1/2) = 3/2` and `G_S(1/2) = 2` in Section 1. -/
theorem IsBirthProcess.hillelGirls_half
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess (1 / 2) ξ μ) :
    hillelGirls μ ξ = 3 / 2 := by
  rw [h.hillelGirls_eq]; norm_num

theorem IsBirthProcess.shammaiGirls_half
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess (1 / 2) ξ μ) :
    shammaiGirls μ ξ = 2 := by
  rw [h.shammaiGirls_eq]; norm_num

/-- Explicit formula `B_H(p) = (p^2 - p + 1) / (1 - p)` and `B_S(p) = 2` in Section 1. -/
theorem IsBirthProcess.hillelBoys_eq
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    hillelBoys μ ξ = (p ^ 2 - p + 1) / (1 - p) := by
  have htot := expectedFamilySize_eq_expectedBoys_add_expectedGirls
    (h.integrable_boysCount_stopped 1 1) (h.integrable_girlsCount_stopped 1 1)
  rw [← hillelFamilySize_def, ← hillelBoys_def, ← hillelGirls_def,
    h.hillelFamilySize_eq, h.hillelGirls_eq] at htot
  have hp0 : p ≠ 0 := h.pos.ne'
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr h.lt_one).ne'
  have hden : p - p ^ 2 ≠ 0 := by
    have : p - p ^ 2 = p * (1 - p) := by ring
    rw [this]; exact mul_ne_zero hp0 h1p0
  have hdiff : (p ^ 2 - p + 1) / (p - p ^ 2) - (p ^ 2 - p + 1) / p =
      (p ^ 2 - p + 1) / (1 - p) := by
    field_simp [hp0, h1p0, hden]; ring
  linarith

theorem IsBirthProcess.shammaiBoys_eq
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    shammaiBoys μ ξ = 2 := by
  have htot := expectedFamilySize_eq_expectedBoys_add_expectedGirls
    (h.integrable_boysCount_stopped 2 0) (h.integrable_girlsCount_stopped 2 0)
  rw [← shammaiFamilySize_def, ← shammaiBoys_def, ← shammaiGirls_def,
    h.shammaiFamilySize_eq, h.shammaiGirls_eq] at htot
  have hp0 : p ≠ 0 := h.pos.ne'
  have hdiff : 2 / p - 2 * (1 - p) / p = 2 := by field_simp [hp0]; ring
  linarith

theorem IsBirthProcess.hillelBoys_half
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess (1 / 2) ξ μ) :
    hillelBoys μ ξ = 3 / 2 := by
  rw [h.hillelBoys_eq]; norm_num

theorem IsBirthProcess.shammaiBoys_half
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess (1 / 2) ξ μ) :
    shammaiBoys μ ξ = 2 := by
  exact h.shammaiBoys_eq

/-- Gender ratios for Beit Hillel and Beit Shammai equal the birth odds `p / (1 - p)`. -/
theorem IsBirthProcess.hillelGenderRatio_eq
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    hillelGenderRatio μ ξ = p / (1 - p) := by
  rw [hillelGenderRatio_def, h.hillelBoys_eq, h.hillelGirls_eq]
  have hp0 : p ≠ 0 := h.pos.ne'
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr h.lt_one).ne'
  have hnum : p ^ 2 - p + 1 ≠ 0 := by nlinarith [h.pos, h.lt_one]
  field_simp [hp0, h1p0, hnum]
  refine div_self ?_
  intro h0
  apply hnum
  linear_combination h0

theorem IsBirthProcess.shammaiGenderRatio_eq
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    shammaiGenderRatio μ ξ = p / (1 - p) := by
  rw [shammaiGenderRatio_def, h.shammaiBoys_eq, h.shammaiGirls_eq]
  have hp0 : p ≠ 0 := h.pos.ne'
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr h.lt_one).ne'
  field_simp [hp0, h1p0]

end BeitHillelAndShammai

end Papers.arxiv_2408_09387
