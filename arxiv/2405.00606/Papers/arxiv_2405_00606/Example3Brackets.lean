module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Holden, "Some properties of Euler
   capital allocation", arXiv:2405.00606 (v1), https://arxiv.org/abs/2405.00606. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00606.Example3MixtureCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Example 3 (Part 4a): Computable Rational Brackets for the Continuous Mixture

This module provides rigorous computable `ℕ × ℕ` bisection (for `y ↦ (y / 2.1 + 1)^(-1/10)`) and
`N = 12` Riemann-sum brackets certifying VaR tail thresholds `t₀`, tail moments, and partial
survival derivatives `ex3ConvDeriv` for the continuous Bernoulli--Pareto mixture of Example 3
(`arXiv:2405.00606v1`, Section 5) at `u = 1 / 5`, `u = 1 / 2`, and `u = 17 / 20`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2405_00606

/-! ### Pareto Tail-Moment Antitonicity -/

section TailMomAntitone

/-- Antitonicity of `ex3ParetoTailMom b γ` on `[0, ∞)` for `b > 0` and `γ > 1`. -/
lemma ex3ParetoTailMom_antitone {b γ : ℝ} (hb : 0 < b) (hγ : 1 < γ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hle : c₁ ≤ c₂) :
    ex3ParetoTailMom b γ c₂ ≤ ex3ParetoTailMom b γ c₁ := by
  have hγ_pos : 0 < γ := by linarith
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure b γ) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hb hγ_pos
  have hc₂ : 0 ≤ c₂ := le_trans hc₁ hle
  rw [← integral_paretoMeasure_tail_moment hb hγ hc₁,
    ← integral_paretoMeasure_tail_moment hb hγ hc₂]
  have hid : Integrable (fun w : ℝ ↦ w - b) (ProbabilityTheory.paretoMeasure b γ) :=
    ((TauCeti.Probability.integrable_id_paretoMeasure_iff hb hγ_pos).mpr hγ).sub
      (integrable_const b)
  refine setIntegral_mono_set hid.integrableOn ?_ ?_
  · filter_upwards [ae_restrict_of_ae (TauCeti.Probability.ae_paretoMeasure_mem_Ici b γ)]
      with w hw
    exact sub_nonneg.mpr hw
  · exact Eventually.of_forall fun w hw ↦ lt_of_le_of_lt hle hw

end TailMomAntitone

/-! ### Pure `ℕ`-Fraction Arithmetic, Bisection, and Riemann-Sum Evaluators -/

section Brackets

private structure PFrac where
  num : ℕ
  den : ℕ

private noncomputable def PFrac.val (x : PFrac) : ℝ := (x.num : ℝ) / (x.den : ℝ)

private def PFrac.add (x y : PFrac) : PFrac :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den⟩

private def PFrac.mul (x y : PFrac) : PFrac :=
  ⟨x.num * y.num, x.den * y.den⟩

private def PFrac.div (x y : PFrac) : PFrac :=
  ⟨x.num * y.den, x.den * y.num⟩

private def PFrac.inv (x : PFrac) : PFrac :=
  ⟨x.den, x.num⟩

private def PFrac.sum (f : ℕ → PFrac) : ℕ → PFrac
  | 0 => ⟨0, 1⟩
  | n + 1 => (PFrac.sum f n).add (f n)

private lemma PFrac.val_nonneg (x : PFrac) : 0 ≤ x.val := by
  unfold PFrac.val; positivity

private lemma PFrac.add_den_pos {x y : PFrac} (hx : 0 < x.den) (hy : 0 < y.den) :
    0 < (x.add y).den :=
  Nat.mul_pos hx hy

private lemma PFrac.mul_den_pos {x y : PFrac} (hx : 0 < x.den) (hy : 0 < y.den) :
    0 < (x.mul y).den :=
  Nat.mul_pos hx hy

private lemma PFrac.div_den_pos {x y : PFrac} (hx : 0 < x.den) (hy : 0 < y.num) :
    0 < (x.div y).den :=
  Nat.mul_pos hx hy

private lemma PFrac.sum_den_pos {f : ℕ → PFrac} (hf : ∀ k, 0 < (f k).den) :
    ∀ n, 0 < (PFrac.sum f n).den
  | 0 => by simp [PFrac.sum]
  | n + 1 => Nat.mul_pos (PFrac.sum_den_pos hf n) (hf n)

private lemma PFrac.add_val {x y : PFrac} (hx : 0 < x.den) (hy : 0 < y.den) :
    (x.add y).val = x.val + y.val := by
  unfold PFrac.add PFrac.val
  have hx' : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy' : (y.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  push_cast
  field_simp

private lemma PFrac.mul_val (x y : PFrac) : (x.mul y).val = x.val * y.val := by
  unfold PFrac.mul PFrac.val
  push_cast
  ring

private lemma PFrac.div_val (x y : PFrac) : (x.div y).val = x.val / y.val := by
  unfold PFrac.div PFrac.val
  push_cast
  rw [div_div_div_eq, mul_comm (x.den : ℝ) (y.num : ℝ)]

private lemma PFrac.inv_val (x : PFrac) : x.inv.val = (x.val)⁻¹ := by
  unfold PFrac.inv PFrac.val
  rw [inv_div]

private lemma PFrac.sum_val {f : ℕ → PFrac} (hf : ∀ k, 0 < (f k).den) :
    ∀ n, (PFrac.sum f n).val = ∑ k ∈ Finset.range n, (f k).val
  | 0 => by simp [PFrac.sum, PFrac.val]
  | n + 1 => by
    rw [PFrac.sum, PFrac.add_val (PFrac.sum_den_pos hf n) (hf n), PFrac.sum_val hf n,
      Finset.sum_range_succ]

private lemma PFrac.val_lt {x y : PFrac} (hx : 0 < x.den) (hy : 0 < y.den)
    (hlt : x.num * y.den < y.num * x.den) : x.val < y.val := by
  unfold PFrac.val
  have hx' : (0 : ℝ) < x.den := Nat.cast_pos.mpr hx
  have hy' : (0 : ℝ) < y.den := Nat.cast_pos.mpr hy
  rw [div_lt_div_iff₀ hx' hy']
  exact_mod_cast hlt

private def bisectionRoot10 (num den : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi => (lo, hi)
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid ^ 10 * num ≤ 512 ^ 10 * den then
      bisectionRoot10 num den fuel mid hi
    else
      bisectionRoot10 num den fuel lo mid

private lemma bisectionRoot10_spec (num den : ℕ) :
    ∀ (fuel lo hi : ℕ), lo < hi → hi - lo ≤ 2 ^ fuel →
      lo ^ 10 * num ≤ 512 ^ 10 * den → 512 ^ 10 * den < hi ^ 10 * num →
      let r := bisectionRoot10 num den fuel lo hi
      r.1 < r.2 ∧ r.2 - r.1 ≤ 1 ∧
        r.1 ^ 10 * num ≤ 512 ^ 10 * den ∧ 512 ^ 10 * den < r.2 ^ 10 * num := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlt hdiff hlo hhi
    simp only [bisectionRoot10, pow_zero] at hdiff ⊢
    exact ⟨hlt, hdiff, hlo, hhi⟩
  | succ k ih =>
    intro lo hi hlt hdiff hlo hhi
    dsimp only [bisectionRoot10]
    set mid := (lo + hi) / 2
    have hmid_ge : lo ≤ mid := by omega
    have hmid_lt : mid < hi := by omega
    by_cases htest : mid ^ 10 * num ≤ 512 ^ 10 * den
    · simp only [htest, ↓reduceIte]
      have hdiff' : hi - mid ≤ 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      exact ih mid hi hmid_lt hdiff' htest hhi
    · simp only [htest, ↓reduceIte]
      have hmid_gt : lo < mid := by
        by_contra hle
        have : mid = lo := Nat.le_antisymm (Nat.not_lt.mp hle) hmid_ge
        exact htest (this ▸ hlo)
      have hdiff' : mid - lo ≤ 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      exact ih lo mid hmid_gt hdiff' hlo (Nat.lt_of_not_ge htest)

private def pareto2InvRoot10N (y : PFrac) : ℕ :=
  (bisectionRoot10 (10 * y.num + 21 * y.den) (21 * y.den) 10 0 513).1

private lemma pareto2InvRoot10N_bounds {y : PFrac} (hy : 0 < y.den) :
    let m := pareto2InvRoot10N y
    ((m : ℝ) / 512) ≤ ((y.val / (21 / 10) + 1)⁻¹) ^ (1 / 10 : ℝ) ∧
      ((y.val / (21 / 10) + 1)⁻¹) ^ (1 / 10 : ℝ) ≤ (((m : ℝ) + 1) / 512) := by
  dsimp only [pareto2InvRoot10N]
  set num : ℕ := 10 * y.num + 21 * y.den
  set den : ℕ := 21 * y.den
  have hden_pos : 0 < den := Nat.mul_pos (by norm_num) hy
  have hnum_pos : 0 < num := by dsimp [num]; omega
  have hden_le : den ≤ num := by dsimp [num, den]; omega
  have hlo0 : (0 : ℕ) ^ 10 * num ≤ 512 ^ 10 * den := by simp
  have hhi0 : 512 ^ 10 * den < (513 : ℕ) ^ 10 * num := by
    have h512 : 512 ^ 10 * den ≤ 512 ^ 10 * num := Nat.mul_le_mul_left _ hden_le
    have hpow : 512 ^ 10 < 513 ^ 10 := Nat.pow_lt_pow_left (by norm_num) (by norm_num)
    exact lt_of_le_of_lt h512 (Nat.mul_lt_mul_of_pos_right hpow hnum_pos)
  have hspec := bisectionRoot10_spec num den 10 0 513 (by norm_num) (by norm_num) hlo0 hhi0
  set r := bisectionRoot10 num den 10 0 513
  have hr2 : r.2 = r.1 + 1 := by omega
  have hlo_nat : r.1 ^ 10 * num ≤ 512 ^ 10 * den := hspec.2.2.1
  have hhi_nat : 512 ^ 10 * den ≤ (r.1 + 1) ^ 10 * num := by
    rw [← hr2]; exact hspec.2.2.2.le
  have hx_eq : y.val / (21 / 10) + 1 = (num : ℝ) / (den : ℝ) := by
    have hy_den : (y.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    dsimp [num, den, PFrac.val]
    push_cast
    field_simp
  have hx_pos : 0 < (num : ℝ) / (den : ℝ) :=
    div_pos (Nat.cast_pos.mpr hnum_pos) (Nat.cast_pos.mpr hden_pos)
  have hnum_r_pos : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr hnum_pos
  have hpow_lo : ((r.1 : ℝ) / 512) ^ 10 ≤ ((num : ℝ) / (den : ℝ))⁻¹ := by
    rw [div_pow, inv_div, div_le_div_iff₀ (by positivity) hnum_r_pos]
    have hcast : (r.1 : ℝ) ^ 10 * (num : ℝ) ≤ (512 : ℝ) ^ 10 * (den : ℝ) := by
      exact_mod_cast hlo_nat
    linarith
  have hpow_hi : ((num : ℝ) / (den : ℝ))⁻¹ ≤ (((r.1 : ℝ) + 1) / 512) ^ 10 := by
    rw [div_pow, inv_div, div_le_div_iff₀ hnum_r_pos (by positivity)]
    have hcast : (512 : ℝ) ^ 10 * (den : ℝ) ≤ ((r.1 : ℝ) + 1) ^ 10 * (num : ℝ) := by
      exact_mod_cast hhi_nat
    linarith
  have h10_lo := Real.rpow_le_rpow (by positivity) hpow_lo (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have h10_hi := Real.rpow_le_rpow (inv_pos.mpr hx_pos).le hpow_hi
    (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at h10_lo
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at h10_hi
  rw [hx_eq]
  exact ⟨h10_lo, h10_hi⟩

private def pareto1SurvF (y : PFrac) : PFrac :=
  ⟨(12 * y.den) ^ 5, (y.num + 12 * y.den) ^ 5⟩

private def pareto1DensF (y : PFrac) : PFrac :=
  ⟨5 * 12 ^ 5 * y.den ^ 6, (y.num + 12 * y.den) ^ 6⟩

private def pareto1TailMomF (c : PFrac) : PFrac :=
  ((⟨3, 1⟩ : PFrac).add ((⟨5, 4⟩ : PFrac).mul c)).mul (pareto1SurvF c)

private def pareto2SurvLoF (y : PFrac) : PFrac :=
  ⟨(pareto2InvRoot10N y) ^ 17, 512 ^ 17⟩

private def pareto2SurvHiF (y : PFrac) : PFrac :=
  ⟨(pareto2InvRoot10N y + 1) ^ 17, 512 ^ 17⟩

private def pareto2DensLoF (y : PFrac) : PFrac :=
  ⟨17 * (pareto2InvRoot10N y) ^ 27, 21 * 512 ^ 27⟩

private def pareto2DensHiF (y : PFrac) : PFrac :=
  ⟨17 * (pareto2InvRoot10N y + 1) ^ 27, 21 * 512 ^ 27⟩

private def pareto2TailMomLoF (c : PFrac) : PFrac :=
  ((⟨3, 1⟩ : PFrac).add ((⟨17, 7⟩ : PFrac).mul c)).mul (pareto2SurvLoF c)

private def pareto2TailMomHiF (c : PFrac) : PFrac :=
  ((⟨3, 1⟩ : PFrac).add ((⟨17, 7⟩ : PFrac).mul c)).mul (pareto2SurvHiF c)

private lemma pareto1SurvF_den_pos {y : PFrac} (hy : 0 < y.den) : 0 < (pareto1SurvF y).den :=
  pow_pos (by omega) 5

private lemma pareto1DensF_den_pos {y : PFrac} (hy : 0 < y.den) : 0 < (pareto1DensF y).den :=
  pow_pos (by omega) 6

private lemma pareto1TailMomF_den_pos {c : PFrac} (hc : 0 < c.den) :
    0 < (pareto1TailMomF c).den :=
  PFrac.mul_den_pos (PFrac.add_den_pos (by norm_num) (PFrac.mul_den_pos (by norm_num) hc))
    (pareto1SurvF_den_pos hc)

private lemma pareto2SurvLoF_den_pos (y : PFrac) : 0 < (pareto2SurvLoF y).den := by
  simp [pareto2SurvLoF]

private lemma pareto2SurvHiF_den_pos (y : PFrac) : 0 < (pareto2SurvHiF y).den := by
  simp [pareto2SurvHiF]

private lemma pareto2DensLoF_den_pos (y : PFrac) : 0 < (pareto2DensLoF y).den := by
  simp [pareto2DensLoF]

private lemma pareto2DensHiF_den_pos (y : PFrac) : 0 < (pareto2DensHiF y).den := by
  simp [pareto2DensHiF]

private lemma pareto2TailMomLoF_den_pos {c : PFrac} (hc : 0 < c.den) :
    0 < (pareto2TailMomLoF c).den :=
  PFrac.mul_den_pos (PFrac.add_den_pos (by norm_num) (PFrac.mul_den_pos (by norm_num) hc))
    (pareto2SurvLoF_den_pos c)

private lemma pareto2TailMomHiF_den_pos {c : PFrac} (hc : 0 < c.den) :
    0 < (pareto2TailMomHiF c).den :=
  PFrac.mul_den_pos (PFrac.add_den_pos (by norm_num) (PFrac.mul_den_pos (by norm_num) hc))
    (pareto2SurvHiF_den_pos c)

private lemma pareto1SurvF_eq {y : PFrac} (hy : 0 < y.den) :
    (pareto1SurvF y).val = ex3ParetoSurv 12 5 y.val := by
  have hy_nn := y.val_nonneg
  have hpos : (0 : ℝ) < y.val / 12 + 1 := by positivity
  have hden : (y.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  rw [ex3ParetoSurv_apply, Real.rpow_neg hpos.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  unfold pareto1SurvF PFrac.val
  push_cast
  have heq : (y.num : ℝ) / (y.den : ℝ) / 12 + 1 =
      ((y.num : ℝ) + 12 * (y.den : ℝ)) / (12 * (y.den : ℝ)) := by
    field_simp
  rw [heq, div_pow, inv_div]

private lemma pareto1DensF_eq {y : PFrac} (hy : 0 < y.den) :
    (pareto1DensF y).val = ex3ParetoDensity 12 5 y.val := by
  have hy_nn := y.val_nonneg
  have hpos : (0 : ℝ) < y.val / 12 + 1 := by positivity
  have hden : (y.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  rw [ex3ParetoDensity_apply, show (-5 - 1 : ℝ) = -((6 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hpos.le, Real.rpow_natCast]
  unfold pareto1DensF PFrac.val
  push_cast
  have heq : (y.num : ℝ) / (y.den : ℝ) / 12 + 1 =
      ((y.num : ℝ) + 12 * (y.den : ℝ)) / (12 * (y.den : ℝ)) := by
    field_simp
  rw [heq, div_pow]
  field_simp
  ring

private lemma pareto1TailMomF_eq {c : PFrac} (hc : 0 < c.den) :
    (pareto1TailMomF c).val = ex3ParetoTailMom 12 5 c.val := by
  rw [pareto1TailMomF, PFrac.mul_val,
    PFrac.add_val (by norm_num) (PFrac.mul_den_pos (by norm_num) hc),
    PFrac.mul_val, pareto1SurvF_eq hc, ex3ParetoTailMom_apply, ex3ParetoSurv_apply]
  simp only [PFrac.val, Nat.cast_ofNat]
  ring

private lemma pareto2SurvF_bounds {y : PFrac} (hy : 0 < y.den) :
    (pareto2SurvLoF y).val ≤ ex3ParetoSurv (21 / 10) (17 / 10) y.val ∧
      ex3ParetoSurv (21 / 10) (17 / 10) y.val ≤ (pareto2SurvHiF y).val := by
  have hy_nn := y.val_nonneg
  have hpos : (0 : ℝ) < y.val / (21 / 10) + 1 := by positivity
  have heq : ex3ParetoSurv (21 / 10) (17 / 10) y.val =
      (((y.val / (21 / 10) + 1)⁻¹) ^ (1 / 10 : ℝ)) ^ 17 := by
    rw [ex3ParetoSurv_apply, Real.inv_rpow hpos.le,
      ← Real.rpow_neg hpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    congr 1; norm_num
  have hb := pareto2InvRoot10N_bounds hy
  have hlo : (pareto2SurvLoF y).val = ((pareto2InvRoot10N y : ℝ) / 512) ^ 17 := by
    simp only [pareto2SurvLoF, PFrac.val, div_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hhi : (pareto2SurvHiF y).val = (((pareto2InvRoot10N y : ℝ) + 1) / 512) ^ 17 := by
    simp only [pareto2SurvHiF, PFrac.val, div_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
  rw [heq, hlo, hhi]
  exact ⟨pow_le_pow_left₀ (by positivity) hb.1 17, pow_le_pow_left₀ (by positivity) hb.2 17⟩

private lemma pareto2DensF_bounds {y : PFrac} (hy : 0 < y.den) :
    (pareto2DensLoF y).val ≤ ex3ParetoDensity (21 / 10) (17 / 10) y.val ∧
      ex3ParetoDensity (21 / 10) (17 / 10) y.val ≤ (pareto2DensHiF y).val := by
  have hy_nn := y.val_nonneg
  have hpos : (0 : ℝ) < y.val / (21 / 10) + 1 := by positivity
  have heq : ex3ParetoDensity (21 / 10) (17 / 10) y.val =
      (17 / 21 : ℝ) * (((y.val / (21 / 10) + 1)⁻¹) ^ (1 / 10 : ℝ)) ^ 27 := by
    rw [ex3ParetoDensity_apply, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    have hcoeff : (17 / 10 : ℝ) / (21 / 10) = 17 / 21 := by norm_num
    have hexp : -(17 / 10 : ℝ) - 1 = -(1 / 10 : ℝ) * (27 : ℕ) := by norm_num
    rw [hcoeff, hexp]
  have hb := pareto2InvRoot10N_bounds hy
  have hlo : (pareto2DensLoF y).val =
      (17 / 21 : ℝ) * ((pareto2InvRoot10N y : ℝ) / 512) ^ 27 := by
    simp only [pareto2DensLoF, PFrac.val, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow]
    ring
  have hhi : (pareto2DensHiF y).val =
      (17 / 21 : ℝ) * (((pareto2InvRoot10N y : ℝ) + 1) / 512) ^ 27 := by
    simp only [pareto2DensHiF, PFrac.val, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, div_pow]
    ring
  rw [heq, hlo, hhi]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb.1 27) (by norm_num),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb.2 27) (by norm_num)⟩

private lemma pareto2TailMomF_bounds {c : PFrac} (hc : 0 < c.den) :
    (pareto2TailMomLoF c).val ≤ ex3ParetoTailMom (21 / 10) (17 / 10) c.val ∧
      ex3ParetoTailMom (21 / 10) (17 / 10) c.val ≤ (pareto2TailMomHiF c).val := by
  have hc_nn := c.val_nonneg
  have heq : ex3ParetoTailMom (21 / 10) (17 / 10) c.val =
      (3 + (17 / 7 : ℝ) * c.val) * ex3ParetoSurv (21 / 10) (17 / 10) c.val := by
    rw [ex3ParetoTailMom_apply, ex3ParetoSurv_apply]
    have h1 : (21 / 10 : ℝ) / (17 / 10 - 1) = 3 := by norm_num
    have h2 : (17 / 10 : ℝ) / (17 / 10 - 1) = 17 / 7 := by norm_num
    rw [h1, h2]
  have hb := pareto2SurvF_bounds hc
  rw [heq, pareto2TailMomLoF, pareto2TailMomHiF, PFrac.mul_val, PFrac.mul_val,
    PFrac.add_val (by norm_num) (PFrac.mul_den_pos (by norm_num) hc), PFrac.mul_val]
  have h3 : (⟨3, 1⟩ : PFrac).val = 3 := by simp [PFrac.val]
  have h17 : (⟨17, 7⟩ : PFrac).val = 17 / 7 := by simp [PFrac.val]
  rw [h3, h17]
  have hnn : (0 : ℝ) ≤ 3 + (17 / 7 : ℝ) * c.val := by positivity
  exact ⟨mul_le_mul_of_nonneg_left hb.1 hnn, mul_le_mul_of_nonneg_left hb.2 hnn⟩

private lemma intervalIntegral_riemann_bounds {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (lo hi : ℕ → ℝ)
    (hbound : ∀ k ∈ Finset.range N, ∀ s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N),
      lo k ≤ g s ∧ g s ≤ hi k) :
    (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, lo k ≤ (∫ s in (0 : ℝ)..1, g s) ∧
      (∫ s in (0 : ℝ)..1, g s) ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, hi k := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpts : ∀ k ∈ Finset.range (N + 1),
      ((k : ℝ) / N) ∈ Icc (0 : ℝ) 1 := fun k hk ↦ by
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le,
      (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk_le)⟩
  have hint_all : IntervalIntegrable g volume 0 1 :=
    (hg.mono (Set.uIcc_of_le (zero_le_one' ℝ)).subset).intervalIntegrable
  have hint_sub : ∀ k ∈ Finset.range N,
      IntervalIntegrable g volume ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) := fun k hk ↦ by
    have hk_lt : k < N := Finset.mem_range.mp hk
    have ha := hpts k (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk_lt))
    have hb := hpts (k + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ hk_lt))
    exact hint_all.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc ha) (Set.Icc_subset_uIcc hb))
  have hsum_int : (∑ k ∈ Finset.range N,
      ∫ s in ((k : ℝ) / N)..(((k + 1 : ℕ) : ℝ) / N), g s) = ∫ s in (0 : ℝ)..1, g s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
      (a := fun k : ℕ ↦ (k : ℝ) / N) (n := N)
      (fun k hk ↦ hint_sub k (Finset.mem_range.mpr hk))
    simpa [div_self hN_pos.ne'] using h
  have hsub_bounds : ∀ k ∈ Finset.range N,
      lo k * (N : ℝ)⁻¹ ≤ (∫ s in ((k : ℝ) / N)..(((k + 1 : ℕ) : ℝ) / N), g s) ∧
        (∫ s in ((k : ℝ) / N)..(((k + 1 : ℕ) : ℝ) / N), g s) ≤ hi k * (N : ℝ)⁻¹ := by
    intro k hk
    have hle : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_pos.le
    have hlen : (((k + 1 : ℕ) : ℝ) / N) - ((k : ℝ) / N) = (N : ℝ)⁻¹ := by
      push_cast; ring
    have hint_g : IntervalIntegrable g volume ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) :=
      hint_sub k hk
    have hlo_int := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_g
      fun s hs ↦ (hbound k hk s (by simpa [Nat.cast_add, Nat.cast_one] using hs)).1
    have hhi_int := intervalIntegral.integral_mono_on hle hint_g intervalIntegrable_const
      fun s hs ↦ (hbound k hk s (by simpa [Nat.cast_add, Nat.cast_one] using hs)).2
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen, mul_comm (N : ℝ)⁻¹]
      at hlo_int hhi_int
    exact ⟨hlo_int, hhi_int⟩
  rw [← hsum_int, Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun k hk ↦ by rw [mul_comm]; exact (hsub_bounds k hk).1
  · exact Finset.sum_le_sum fun k hk ↦ by rw [mul_comm]; exact (hsub_bounds k hk).2

private lemma continuousOn_ex3ConvSurv_integrand {b₁ γ₁ b₂ γ₂ a bw : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (ha : 0 < a) (hbw : 0 < bw) :
    ContinuousOn
      (fun s ↦ ex3ParetoSurv b₂ γ₂ ((1 - s) / bw) * ex3ParetoDensity b₁ γ₁ (s / a) * a⁻¹)
      (Icc 0 1) := by
  refine (ContinuousOn.mul ?_ ?_).mul continuousOn_const
  · have hex : (fun s : ℝ ↦ ex3ParetoSurv b₂ γ₂ ((1 - s) / bw)) =
        fun s ↦ ((1 - s) / bw / b₂ + 1) ^ (-γ₂) := by
      ext s; exact ex3ParetoSurv_apply b₂ γ₂ _
    rw [hex]
    refine ContinuousOn.rpow_const
      ((((continuousOn_const.sub continuousOn_id).div_const bw).div_const b₂).add
        continuousOn_const) fun s hs ↦ Or.inl ?_
    have : 0 ≤ (1 - s) / bw / b₂ := div_nonneg (div_nonneg (sub_nonneg.mpr hs.2) hbw.le) hb₂.le
    linarith
  · have hex : (fun s : ℝ ↦ ex3ParetoDensity b₁ γ₁ (s / a)) =
        fun s ↦ (γ₁ / b₁) * (s / a / b₁ + 1) ^ (-γ₁ - 1) := by
      ext s; exact ex3ParetoDensity_apply b₁ γ₁ _
    rw [hex]
    refine continuousOn_const.mul (ContinuousOn.rpow_const
      ((continuousOn_id.div_const a |>.div_const b₁).add continuousOn_const)
      fun s hs ↦ Or.inl ?_)
    have : 0 ≤ s / a / b₁ := div_nonneg (div_nonneg hs.1 ha.le) hb₁.le
    linarith

private lemma continuousOn_ex3ConvDeriv_integrand {b₁ γ₁ b₂ γ₂ a bw : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (ha : 0 < a) (hbw : 0 < bw) :
    ContinuousOn
      (fun s ↦ ((1 - s) / bw ^ 2 * ex3ParetoDensity b₂ γ₂ ((1 - s) / bw)) *
        (ex3ParetoDensity b₁ γ₁ (s / a) * a⁻¹)) (Icc 0 1) := by
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.mul ((continuousOn_const.sub continuousOn_id).div_const (bw ^ 2)) ?_
    have hex : (fun s : ℝ ↦ ex3ParetoDensity b₂ γ₂ ((1 - s) / bw)) =
        fun s ↦ (γ₂ / b₂) * ((1 - s) / bw / b₂ + 1) ^ (-γ₂ - 1) := by
      ext s; exact ex3ParetoDensity_apply b₂ γ₂ _
    rw [hex]
    refine continuousOn_const.mul (ContinuousOn.rpow_const
      ((((continuousOn_const.sub continuousOn_id).div_const bw).div_const b₂).add
        continuousOn_const) fun s hs ↦ Or.inl ?_)
    have : 0 ≤ (1 - s) / bw / b₂ := div_nonneg (div_nonneg (sub_nonneg.mpr hs.2) hbw.le) hb₂.le
    linarith
  · refine ContinuousOn.mul ?_ continuousOn_const
    have hex : (fun s : ℝ ↦ ex3ParetoDensity b₁ γ₁ (s / a)) =
        fun s ↦ (γ₁ / b₁) * (s / a / b₁ + 1) ^ (-γ₁ - 1) := by
      ext s; exact ex3ParetoDensity_apply b₁ γ₁ _
    rw [hex]
    refine continuousOn_const.mul (ContinuousOn.rpow_const
      ((continuousOn_id.div_const a |>.div_const b₁).add continuousOn_const)
      fun s hs ↦ Or.inl ?_)
    have : 0 ≤ s / a / b₁ := div_nonneg (div_nonneg hs.1 ha.le) hb₁.le
    linarith

private def convSurvLoTermF (s₂Lo d₁Lo : PFrac → PFrac) (w₁ w₂ t : PFrac) (k : ℕ) : PFrac :=
  let a := w₁.div t
  let bw := w₂.div t
  ((s₂Lo ((⟨12 - k, 12⟩ : PFrac).div bw)).mul (d₁Lo ((⟨k + 1, 12⟩ : PFrac).div a))).div a

private def convSurvHiTermF (s₂Hi d₁Hi : PFrac → PFrac) (w₁ w₂ t : PFrac) (k : ℕ) : PFrac :=
  let a := w₁.div t
  let bw := w₂.div t
  ((s₂Hi ((⟨12 - (k + 1), 12⟩ : PFrac).div bw)).mul (d₁Hi ((⟨k, 12⟩ : PFrac).div a))).div a

private def convSurvLoF (s₁Lo s₂Lo d₁Lo : PFrac → PFrac) (w₁ w₂ t : PFrac) : PFrac :=
  let a := w₁.div t
  (s₁Lo a.inv).add ((⟨1, 12⟩ : PFrac).mul (PFrac.sum (convSurvLoTermF s₂Lo d₁Lo w₁ w₂ t) 12))

private def convSurvHiF (s₁Hi s₂Hi d₁Hi : PFrac → PFrac) (w₁ w₂ t : PFrac) : PFrac :=
  let a := w₁.div t
  (s₁Hi a.inv).add ((⟨1, 12⟩ : PFrac).mul (PFrac.sum (convSurvHiTermF s₂Hi d₁Hi w₁ w₂ t) 12))

private lemma convSurvLoF_den_pos {s₁Lo s₂Lo d₁Lo : PFrac → PFrac}
    (hs₁ : ∀ y, 0 < y.den → 0 < (s₁Lo y).den) (hs₂ : ∀ y, 0 < y.den → 0 < (s₂Lo y).den)
    (hd₁ : ∀ y, 0 < y.den → 0 < (d₁Lo y).den)
    {w₁ w₂ t : PFrac} (hw₁0 : 0 < w₁.num) (hw₂0 : 0 < w₂.num) (htd : 0 < t.den) :
    0 < (convSurvLoF s₁Lo s₂Lo d₁Lo w₁ w₂ t).den := by
  have ha := Nat.mul_pos hw₁0 htd
  have hden : ∀ k, 0 < (convSurvLoTermF s₂Lo d₁Lo w₁ w₂ t k).den := fun _ ↦
    PFrac.div_den_pos (PFrac.mul_den_pos (hs₂ _ (PFrac.div_den_pos (by norm_num)
      (Nat.mul_pos hw₂0 htd))) (hd₁ _ (PFrac.div_den_pos (by norm_num) ha))) ha
  exact PFrac.add_den_pos (hs₁ _ ha) (PFrac.mul_den_pos (by norm_num) (PFrac.sum_den_pos hden 12))

private lemma convSurvHiF_den_pos {s₁Hi s₂Hi d₁Hi : PFrac → PFrac}
    (hs₁ : ∀ y, 0 < y.den → 0 < (s₁Hi y).den) (hs₂ : ∀ y, 0 < y.den → 0 < (s₂Hi y).den)
    (hd₁ : ∀ y, 0 < y.den → 0 < (d₁Hi y).den)
    {w₁ w₂ t : PFrac} (hw₁0 : 0 < w₁.num) (hw₂0 : 0 < w₂.num) (htd : 0 < t.den) :
    0 < (convSurvHiF s₁Hi s₂Hi d₁Hi w₁ w₂ t).den := by
  have ha := Nat.mul_pos hw₁0 htd
  have hden : ∀ k, 0 < (convSurvHiTermF s₂Hi d₁Hi w₁ w₂ t k).den := fun _ ↦
    PFrac.div_den_pos (PFrac.mul_den_pos (hs₂ _ (PFrac.div_den_pos (by norm_num)
      (Nat.mul_pos hw₂0 htd))) (hd₁ _ (PFrac.div_den_pos (by norm_num) ha))) ha
  exact PFrac.add_den_pos (hs₁ _ ha) (PFrac.mul_den_pos (by norm_num) (PFrac.sum_den_pos hden 12))

private lemma convSurvF_bounds {b₁ γ₁ b₂ γ₂ : ℝ} (hb₁ : 0 < b₁) (hγ₁ : 0 < γ₁)
    (hb₂ : 0 < b₂) (hγ₂ : 0 < γ₂)
    {s₁Lo s₁Hi s₂Lo s₂Hi d₁Lo d₁Hi : PFrac → PFrac}
    (hs₁_den : (∀ y, 0 < y.den → 0 < (s₁Lo y).den) ∧ (∀ y, 0 < y.den → 0 < (s₁Hi y).den))
    (hs₂_den : (∀ y, 0 < y.den → 0 < (s₂Lo y).den) ∧ (∀ y, 0 < y.den → 0 < (s₂Hi y).den))
    (hd₁_den : (∀ y, 0 < y.den → 0 < (d₁Lo y).den) ∧ (∀ y, 0 < y.den → 0 < (d₁Hi y).den))
    (hs₁_b : ∀ y : PFrac, 0 < y.den →
      (s₁Lo y).val ≤ ex3ParetoSurv b₁ γ₁ y.val ∧ ex3ParetoSurv b₁ γ₁ y.val ≤ (s₁Hi y).val)
    (hs₂_b : ∀ y : PFrac, 0 < y.den →
      (s₂Lo y).val ≤ ex3ParetoSurv b₂ γ₂ y.val ∧ ex3ParetoSurv b₂ γ₂ y.val ≤ (s₂Hi y).val)
    (hd₁_b : ∀ y : PFrac, 0 < y.den →
      (d₁Lo y).val ≤ ex3ParetoDensity b₁ γ₁ y.val ∧ ex3ParetoDensity b₁ γ₁ y.val ≤ (d₁Hi y).val)
    {w₁ w₂ t : PFrac} (hw₁0 : 0 < w₁.num) (hw₁d : 0 < w₁.den)
    (hw₂0 : 0 < w₂.num) (hw₂d : 0 < w₂.den) (ht0 : 0 < t.num) (htd : 0 < t.den) :
    (convSurvLoF s₁Lo s₂Lo d₁Lo w₁ w₂ t).val ≤
        ex3ConvSurv b₁ γ₁ b₂ γ₂ (w₁.val / t.val) (w₂.val / t.val) ∧
      ex3ConvSurv b₁ γ₁ b₂ γ₂ (w₁.val / t.val) (w₂.val / t.val) ≤
        (convSurvHiF s₁Hi s₂Hi d₁Hi w₁ w₂ t).val := by
  have hw₁_pos : 0 < w₁.val := div_pos (Nat.cast_pos.mpr hw₁0) (Nat.cast_pos.mpr hw₁d)
  have hw₂_pos : 0 < w₂.val := div_pos (Nat.cast_pos.mpr hw₂0) (Nat.cast_pos.mpr hw₂d)
  have ht_pos : 0 < t.val := div_pos (Nat.cast_pos.mpr ht0) (Nat.cast_pos.mpr htd)
  have har : 0 < w₁.val / t.val := div_pos hw₁_pos ht_pos
  have hbr : 0 < w₂.val / t.val := div_pos hw₂_pos ht_pos
  have ha_num : 0 < (w₁.div t).num := Nat.mul_pos hw₁0 htd
  have hbw_num : 0 < (w₂.div t).num := Nat.mul_pos hw₂0 htd
  have hden_lo : ∀ k, 0 < (convSurvLoTermF s₂Lo d₁Lo w₁ w₂ t k).den := fun _ ↦
    PFrac.div_den_pos (PFrac.mul_den_pos (hs₂_den.1 _ (PFrac.div_den_pos (by norm_num) hbw_num))
      (hd₁_den.1 _ (PFrac.div_den_pos (by norm_num) ha_num))) ha_num
  have hden_hi : ∀ k, 0 < (convSurvHiTermF s₂Hi d₁Hi w₁ w₂ t k).den := fun _ ↦
    PFrac.div_den_pos (PFrac.mul_den_pos (hs₂_den.2 _ (PFrac.div_den_pos (by norm_num) hbw_num))
      (hd₁_den.2 _ (PFrac.div_den_pos (by norm_num) ha_num))) ha_num
  have hriem := intervalIntegral_riemann_bounds (N := 12) (by norm_num)
    (continuousOn_ex3ConvSurv_integrand hb₁ hb₂ har hbr)
    (fun k ↦ (convSurvLoTermF s₂Lo d₁Lo w₁ w₂ t k).val)
    (fun k ↦ (convSurvHiTermF s₂Hi d₁Hi w₁ w₂ t k).val)
    fun k hk s hs ↦ by
    have hk_le : k + 1 ≤ 12 := Finset.mem_range.mp hk
    have h1k1 : 0 ≤ 1 - ((k : ℝ) + 1) / 12 := by
      have : ((k : ℝ) + 1) / 12 ≤ 1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast hk_le)
      linarith
    have h1s1 : 1 - ((k : ℝ) + 1) / 12 ≤ 1 - s := by linarith [hs.2]
    have h1s2 : 1 - s ≤ 1 - (k : ℝ) / 12 := by linarith [hs.1]
    have h1s_nn : 0 ≤ 1 - s := le_trans h1k1 h1s1
    have hs_nn : 0 ≤ s := by linarith [hs.1, show (0 : ℝ) ≤ (k : ℝ) / 12 by positivity]
    have hS2_anti1 :
        ex3ParetoSurv b₂ γ₂ ((1 - (k : ℝ) / 12) / (w₂.val / t.val)) ≤
          ex3ParetoSurv b₂ γ₂ ((1 - s) / (w₂.val / t.val)) :=
      ex3ParetoSurv_antitone hb₂ hγ₂
        (div_nonneg h1s_nn hbr.le) (div_le_div_of_nonneg_right h1s2 hbr.le)
    have hS2_anti2 :
        ex3ParetoSurv b₂ γ₂ ((1 - s) / (w₂.val / t.val)) ≤
          ex3ParetoSurv b₂ γ₂ ((1 - ((k : ℝ) + 1) / 12) / (w₂.val / t.val)) :=
      ex3ParetoSurv_antitone hb₂ hγ₂ (div_nonneg h1k1 hbr.le)
        (div_le_div_of_nonneg_right h1s1 hbr.le)
    have hf1_anti1 : ex3ParetoDensity b₁ γ₁ ((((k : ℝ) + 1) / 12) / (w₁.val / t.val)) ≤
        ex3ParetoDensity b₁ γ₁ (s / (w₁.val / t.val)) :=
      ex3ParetoDensity_antitone hb₁ hγ₁
        (div_nonneg hs_nn har.le) (div_le_div_of_nonneg_right hs.2 har.le)
    have hf1_anti2 : ex3ParetoDensity b₁ γ₁ (s / (w₁.val / t.val)) ≤
        ex3ParetoDensity b₁ γ₁ (((k : ℝ) / 12) / (w₁.val / t.val)) :=
      ex3ParetoDensity_antitone hb₁ hγ₁
        (div_nonneg (by positivity) har.le) (div_le_div_of_nonneg_right hs.1 har.le)
    have hS2_q1 := hs₂_b ((⟨12 - k, 12⟩ : PFrac).div (w₂.div t))
      (PFrac.div_den_pos (by norm_num) hbw_num)
    have hS2_q2 := hs₂_b ((⟨12 - (k + 1), 12⟩ : PFrac).div (w₂.div t))
      (PFrac.div_den_pos (by norm_num) hbw_num)
    have hf1_q1 := hd₁_b ((⟨k + 1, 12⟩ : PFrac).div (w₁.div t))
      (PFrac.div_den_pos (by norm_num) ha_num)
    have hf1_q2 := hd₁_b ((⟨k, 12⟩ : PFrac).div (w₁.div t))
      (PFrac.div_den_pos (by norm_num) ha_num)
    have harg_12k : ((⟨12 - k, 12⟩ : PFrac).div (w₂.div t)).val =
        (1 - (k : ℝ) / 12) / (w₂.val / t.val) := by
      rw [PFrac.div_val, PFrac.div_val]; simp only [PFrac.val]
      rw [Nat.cast_sub (by omega : k ≤ 12)]; push_cast; ring
    have harg_11k : ((⟨12 - (k + 1), 12⟩ : PFrac).div (w₂.div t)).val =
        (1 - ((k : ℝ) + 1) / 12) / (w₂.val / t.val) := by
      rw [PFrac.div_val, PFrac.div_val]; simp only [PFrac.val]
      rw [Nat.cast_sub (by omega : k + 1 ≤ 12)]; push_cast; ring
    have harg_k1 : ((⟨k + 1, 12⟩ : PFrac).div (w₁.div t)).val =
        (((k : ℝ) + 1) / 12) / (w₁.val / t.val) := by
      rw [PFrac.div_val, PFrac.div_val]; simp only [PFrac.val]; push_cast; rfl
    have harg_k : ((⟨k, 12⟩ : PFrac).div (w₁.div t)).val =
        ((k : ℝ) / 12) / (w₁.val / t.val) := by
      rw [PFrac.div_val, PFrac.div_val]; simp only [PFrac.val]; push_cast; rfl
    rw [harg_12k] at hS2_q1; rw [harg_11k] at hS2_q2
    rw [harg_k1] at hf1_q1; rw [harg_k] at hf1_q2
    have hnn_a : 0 ≤ (w₁.val / t.val)⁻¹ := (inv_pos.mpr har).le
    have hf1_nn1 : 0 ≤ (d₁Lo ((⟨k + 1, 12⟩ : PFrac).div (w₁.div t))).val := PFrac.val_nonneg _
    have hf1_nn2 : 0 ≤ ex3ParetoDensity b₁ γ₁ (s / (w₁.val / t.val)) :=
      (ex3ParetoDensity_pos hb₁ hγ₁ (div_nonneg hs_nn har.le)).le
    have hS2_nn2 : 0 ≤ ex3ParetoSurv b₂ γ₂ ((1 - s) / (w₂.val / t.val)) :=
      (ex3ParetoSurv_pos hb₂ (div_nonneg h1s_nn hbr.le)).le
    constructor
    · dsimp only [convSurvLoTermF]
      rw [PFrac.div_val, PFrac.mul_val, PFrac.div_val, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ hnn_a
      exact mul_le_mul (hS2_q1.1.trans hS2_anti1) (hf1_q1.1.trans hf1_anti1) hf1_nn1 hS2_nn2
    · dsimp only [convSurvHiTermF]
      rw [PFrac.div_val, PFrac.mul_val, PFrac.div_val, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ hnn_a
      exact mul_le_mul (hS2_anti2.trans hS2_q2.2) (hf1_anti2.trans hf1_q2.2) hf1_nn2
        (hS2_nn2.trans (hS2_anti2.trans hS2_q2.2))
  have hS1_a := hs₁_b (w₁.div t).inv ha_num
  rw [PFrac.inv_val, PFrac.div_val] at hS1_a
  have hsum_lo := PFrac.sum_val hden_lo 12
  have hsum_hi := PFrac.sum_val hden_hi 12
  have hv_lo : (convSurvLoF s₁Lo s₂Lo d₁Lo w₁ w₂ t).val =
      (s₁Lo (w₁.div t).inv).val +
        (12 : ℝ)⁻¹ * ∑ k ∈ Finset.range 12, (convSurvLoTermF s₂Lo d₁Lo w₁ w₂ t k).val := by
    unfold convSurvLoF
    rw [PFrac.add_val (hs₁_den.1 _ ha_num)
        (PFrac.mul_den_pos (by norm_num) (PFrac.sum_den_pos hden_lo 12)),
      PFrac.mul_val, hsum_lo]
    simp only [PFrac.val, Nat.cast_one, Nat.cast_ofNat, one_div]
  have hv_hi : (convSurvHiF s₁Hi s₂Hi d₁Hi w₁ w₂ t).val =
      (s₁Hi (w₁.div t).inv).val +
        (12 : ℝ)⁻¹ * ∑ k ∈ Finset.range 12, (convSurvHiTermF s₂Hi d₁Hi w₁ w₂ t k).val := by
    unfold convSurvHiF
    rw [PFrac.add_val (hs₁_den.2 _ ha_num)
        (PFrac.mul_den_pos (by norm_num) (PFrac.sum_den_pos hden_hi 12)),
      PFrac.mul_val, hsum_hi]
    simp only [PFrac.val, Nat.cast_one, Nat.cast_ofNat, one_div]
  rw [show ((12 : ℕ) : ℝ)⁻¹ = 12⁻¹ by norm_num] at hriem
  rw [hv_lo, hv_hi, ex3ConvSurv_apply]
  exact ⟨by linarith [hS1_a.1, hriem.1], by linarith [hS1_a.2, hriem.2]⟩

private def mixSurvStdLoF (u t : PFrac) : PFrac :=
  let u' : PFrac := ⟨u.den - u.num, u.den⟩
  let t1 := (⟨9, 100⟩ : PFrac).mul (pareto1SurvF (t.div u))
  let t2 := (⟨9, 100⟩ : PFrac).mul (pareto2SurvLoF (t.div u'))
  let conv := convSurvLoF pareto1SurvF pareto2SurvLoF pareto1DensF u u' t
  (t1.add t2).add ((⟨1, 100⟩ : PFrac).mul conv)

private def mixSurvStdHiF (u t : PFrac) : PFrac :=
  let u' : PFrac := ⟨u.den - u.num, u.den⟩
  let t1 := (⟨9, 100⟩ : PFrac).mul (pareto1SurvF (t.div u))
  let t2 := (⟨9, 100⟩ : PFrac).mul (pareto2SurvHiF (t.div u'))
  let conv := convSurvHiF pareto1SurvF pareto2SurvHiF pareto1DensF u u' t
  (t1.add t2).add ((⟨1, 100⟩ : PFrac).mul conv)

private def mixSurvSymmLoF (u t : PFrac) : PFrac :=
  let u' : PFrac := ⟨u.den - u.num, u.den⟩
  let t1 := (⟨9, 100⟩ : PFrac).mul (pareto1SurvF (t.div u))
  let t2 := (⟨9, 100⟩ : PFrac).mul (pareto2SurvLoF (t.div u'))
  let conv := convSurvLoF pareto2SurvLoF pareto1SurvF pareto2DensLoF u' u t
  (t1.add t2).add ((⟨1, 100⟩ : PFrac).mul conv)

private def mixSurvSymmHiF (u t : PFrac) : PFrac :=
  let u' : PFrac := ⟨u.den - u.num, u.den⟩
  let t1 := (⟨9, 100⟩ : PFrac).mul (pareto1SurvF (t.div u))
  let t2 := (⟨9, 100⟩ : PFrac).mul (pareto2SurvHiF (t.div u'))
  let conv := convSurvHiF pareto2SurvHiF pareto1SurvF pareto2DensHiF u' u t
  (t1.add t2).add ((⟨1, 100⟩ : PFrac).mul conv)

private lemma mixSurvStdLoF_den_pos {u t : PFrac} (hu0 : 0 < u.num) (hu1 : u.num < u.den)
    (htd : 0 < t.den) : 0 < (mixSurvStdLoF u t).den :=
  PFrac.add_den_pos (PFrac.add_den_pos (PFrac.mul_den_pos (by norm_num)
    (pareto1SurvF_den_pos (PFrac.div_den_pos htd hu0)))
    (PFrac.mul_den_pos (by norm_num) (pareto2SurvLoF_den_pos _)))
    (PFrac.mul_den_pos (by norm_num) (convSurvLoF_den_pos (fun _ h ↦ pareto1SurvF_den_pos h)
      (fun _ _ ↦ pareto2SurvLoF_den_pos _) (fun _ h ↦ pareto1DensF_den_pos h)
      hu0 (Nat.sub_pos_of_lt hu1) htd))

private lemma mixSurvStdHiF_den_pos {u t : PFrac} (hu0 : 0 < u.num) (hu1 : u.num < u.den)
    (htd : 0 < t.den) : 0 < (mixSurvStdHiF u t).den :=
  PFrac.add_den_pos (PFrac.add_den_pos (PFrac.mul_den_pos (by norm_num)
    (pareto1SurvF_den_pos (PFrac.div_den_pos htd hu0)))
    (PFrac.mul_den_pos (by norm_num) (pareto2SurvHiF_den_pos _)))
    (PFrac.mul_den_pos (by norm_num) (convSurvHiF_den_pos (fun _ h ↦ pareto1SurvF_den_pos h)
      (fun _ _ ↦ pareto2SurvHiF_den_pos _) (fun _ h ↦ pareto1DensF_den_pos h)
      hu0 (Nat.sub_pos_of_lt hu1) htd))

private lemma mixSurvSymmLoF_den_pos {u t : PFrac} (hu0 : 0 < u.num) (hu1 : u.num < u.den)
    (htd : 0 < t.den) : 0 < (mixSurvSymmLoF u t).den :=
  PFrac.add_den_pos (PFrac.add_den_pos (PFrac.mul_den_pos (by norm_num)
    (pareto1SurvF_den_pos (PFrac.div_den_pos htd hu0)))
    (PFrac.mul_den_pos (by norm_num) (pareto2SurvLoF_den_pos _)))
    (PFrac.mul_den_pos (by norm_num) (convSurvLoF_den_pos (fun _ _ ↦ pareto2SurvLoF_den_pos _)
      (fun _ h ↦ pareto1SurvF_den_pos h) (fun _ _ ↦ pareto2DensLoF_den_pos _)
      (Nat.sub_pos_of_lt hu1) hu0 htd))

private lemma mixSurvSymmHiF_den_pos {u t : PFrac} (hu0 : 0 < u.num) (hu1 : u.num < u.den)
    (htd : 0 < t.den) : 0 < (mixSurvSymmHiF u t).den :=
  PFrac.add_den_pos (PFrac.add_den_pos (PFrac.mul_den_pos (by norm_num)
    (pareto1SurvF_den_pos (PFrac.div_den_pos htd hu0)))
    (PFrac.mul_den_pos (by norm_num) (pareto2SurvHiF_den_pos _)))
    (PFrac.mul_den_pos (by norm_num) (convSurvHiF_den_pos (fun _ _ ↦ pareto2SurvHiF_den_pos _)
      (fun _ h ↦ pareto1SurvF_den_pos h) (fun _ _ ↦ pareto2DensHiF_den_pos _)
      (Nat.sub_pos_of_lt hu1) hu0 htd))

private lemma complement_spec {u : PFrac} (hu0 : 0 < u.num) (hu1 : u.num < u.den) :
    0 < u.den ∧ 0 < (⟨u.den - u.num, u.den⟩ : PFrac).num ∧
      (⟨u.den - u.num, u.den⟩ : PFrac).val = 1 - u.val := by
  have hud : 0 < u.den := lt_trans hu0 hu1
  have hudr : (u.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hud.ne'
  refine ⟨hud, by dsimp; omega, ?_⟩
  dsimp [PFrac.val]; rw [Nat.cast_sub hu1.le]; field_simp

private lemma mixSurvStdF_bounds {u t : PFrac} (hu0 : 0 < u.num) (hu1 : u.num < u.den)
    (ht0 : 0 < t.num) (htd : 0 < t.den) :
    (mixSurvStdLoF u t).val ≤ ex3MixtureSurv ![u.val, 1 - u.val] t.val ∧
      ex3MixtureSurv ![u.val, 1 - u.val] t.val ≤ (mixSurvStdHiF u t).val := by
  let u' : PFrac := ⟨u.den - u.num, u.den⟩
  obtain ⟨hud, hu'0, hu'_val⟩ := complement_spec hu0 hu1
  have hS1_t := pareto1SurvF_eq (y := t.div u) (PFrac.div_den_pos htd hu0)
  have hS2_t := pareto2SurvF_bounds (y := t.div u') (PFrac.div_den_pos htd hu'0)
  rw [PFrac.div_val] at hS1_t hS2_t
  rw [hu'_val] at hS2_t
  have hconv := convSurvF_bounds (b₁ := 12) (γ₁ := 5) (b₂ := 21 / 10) (γ₂ := 17 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨fun _ h ↦ pareto1SurvF_den_pos h, fun _ h ↦ pareto1SurvF_den_pos h⟩
    ⟨fun _ _ ↦ pareto2SurvLoF_den_pos _, fun _ _ ↦ pareto2SurvHiF_den_pos _⟩
    ⟨fun _ h ↦ pareto1DensF_den_pos h, fun _ h ↦ pareto1DensF_den_pos h⟩
    (fun y hy ↦ ⟨(pareto1SurvF_eq hy).le, (pareto1SurvF_eq hy).symm.le⟩)
    (fun _ hy ↦ pareto2SurvF_bounds hy)
    (fun y hy ↦ ⟨(pareto1DensF_eq hy).le, (pareto1DensF_eq hy).symm.le⟩)
    hu0 hud hu'0 hud ht0 htd
  rw [hu'_val] at hconv
  have hd_t1 : 0 < ((⟨9, 100⟩ : PFrac).mul (pareto1SurvF (t.div u))).den :=
    PFrac.mul_den_pos (by norm_num) (pareto1SurvF_den_pos (PFrac.div_den_pos htd hu0))
  have hd_t2_lo : 0 < ((⟨9, 100⟩ : PFrac).mul (pareto2SurvLoF (t.div u'))).den :=
    PFrac.mul_den_pos (by norm_num) (pareto2SurvLoF_den_pos _)
  have hd_t2_hi : 0 < ((⟨9, 100⟩ : PFrac).mul (pareto2SurvHiF (t.div u'))).den :=
    PFrac.mul_den_pos (by norm_num) (pareto2SurvHiF_den_pos _)
  have hd_conv_lo := convSurvLoF_den_pos (s₁Lo := pareto1SurvF) (s₂Lo := pareto2SurvLoF)
    (d₁Lo := pareto1DensF) (fun _ h ↦ pareto1SurvF_den_pos h)
    (fun _ _ ↦ pareto2SurvLoF_den_pos _) (fun _ h ↦ pareto1DensF_den_pos h) hu0 hu'0 htd
  have hd_conv_hi := convSurvHiF_den_pos (s₁Hi := pareto1SurvF) (s₂Hi := pareto2SurvHiF)
    (d₁Hi := pareto1DensF) (fun _ h ↦ pareto1SurvF_den_pos h)
    (fun _ _ ↦ pareto2SurvHiF_den_pos _) (fun _ h ↦ pareto1DensF_den_pos h) hu0 hu'0 htd
  have hv_lo : (mixSurvStdLoF u t).val =
      (9 / 100 : ℝ) * ex3ParetoSurv 12 5 (t.val / u.val) +
        (9 / 100 : ℝ) * (pareto2SurvLoF (t.div u')).val +
        (1 / 100 : ℝ) * (convSurvLoF pareto1SurvF pareto2SurvLoF pareto1DensF u u' t).val := by
    unfold mixSurvStdLoF
    rw [PFrac.add_val (PFrac.add_den_pos hd_t1 hd_t2_lo)
        (PFrac.mul_den_pos (by norm_num) hd_conv_lo),
      PFrac.add_val hd_t1 hd_t2_lo, PFrac.mul_val, PFrac.mul_val, PFrac.mul_val, hS1_t]
    simp only [PFrac.val, Nat.cast_one, Nat.cast_ofNat, u']
  have hv_hi : (mixSurvStdHiF u t).val =
      (9 / 100 : ℝ) * ex3ParetoSurv 12 5 (t.val / u.val) +
        (9 / 100 : ℝ) * (pareto2SurvHiF (t.div u')).val +
        (1 / 100 : ℝ) * (convSurvHiF pareto1SurvF pareto2SurvHiF pareto1DensF u u' t).val := by
    unfold mixSurvStdHiF
    rw [PFrac.add_val (PFrac.add_den_pos hd_t1 hd_t2_hi)
        (PFrac.mul_den_pos (by norm_num) hd_conv_hi),
      PFrac.add_val hd_t1 hd_t2_hi, PFrac.mul_val, PFrac.mul_val, PFrac.mul_val, hS1_t]
    simp only [PFrac.val, Nat.cast_one, Nat.cast_ofNat, u']
  rw [hv_lo, hv_hi, ex3MixtureSurv_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨by linarith [hS2_t.1, hconv.1], by linarith [hS2_t.2, hconv.2]⟩

private lemma mixSurvSymmF_bounds {u t : PFrac} (hu0 : 0 < u.num) (hu1 : u.num < u.den)
    (ht0 : 0 < t.num) (htd : 0 < t.den) :
    (mixSurvSymmLoF u t).val ≤ ex3MixtureSurv ![u.val, 1 - u.val] t.val ∧
      ex3MixtureSurv ![u.val, 1 - u.val] t.val ≤ (mixSurvSymmHiF u t).val := by
  let u' : PFrac := ⟨u.den - u.num, u.den⟩
  obtain ⟨hud, hu'0, hu'_val⟩ := complement_spec hu0 hu1
  have hu_pos : 0 < u.val := div_pos (Nat.cast_pos.mpr hu0) (Nat.cast_pos.mpr hud)
  have hu1_pos : 0 < 1 - u.val := by
    rw [← hu'_val]; exact div_pos (Nat.cast_pos.mpr hu'0) (Nat.cast_pos.mpr hud)
  have ht_pos : 0 < t.val := div_pos (Nat.cast_pos.mpr ht0) (Nat.cast_pos.mpr htd)
  have har : 0 < u.val / t.val := div_pos hu_pos ht_pos
  have hbr : 0 < (1 - u.val) / t.val := div_pos hu1_pos ht_pos
  have hS1_t := pareto1SurvF_eq (y := t.div u) (PFrac.div_den_pos htd hu0)
  have hS2_t := pareto2SurvF_bounds (y := t.div u') (PFrac.div_den_pos htd hu'0)
  rw [PFrac.div_val] at hS1_t hS2_t
  rw [hu'_val] at hS2_t
  have hconv := convSurvF_bounds (b₁ := 21 / 10) (γ₁ := 17 / 10) (b₂ := 12) (γ₂ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨fun _ _ ↦ pareto2SurvLoF_den_pos _, fun _ _ ↦ pareto2SurvHiF_den_pos _⟩
    ⟨fun _ h ↦ pareto1SurvF_den_pos h, fun _ h ↦ pareto1SurvF_den_pos h⟩
    ⟨fun _ _ ↦ pareto2DensLoF_den_pos _, fun _ _ ↦ pareto2DensHiF_den_pos _⟩
    (fun _ hy ↦ pareto2SurvF_bounds hy)
    (fun y hy ↦ ⟨(pareto1SurvF_eq hy).le, (pareto1SurvF_eq hy).symm.le⟩)
    (fun _ hy ↦ pareto2DensF_bounds hy)
    hu'0 hud hu0 hud ht0 htd
  rw [hu'_val] at hconv
  have hd_t1 : 0 < ((⟨9, 100⟩ : PFrac).mul (pareto1SurvF (t.div u))).den :=
    PFrac.mul_den_pos (by norm_num) (pareto1SurvF_den_pos (PFrac.div_den_pos htd hu0))
  have hd_t2_lo : 0 < ((⟨9, 100⟩ : PFrac).mul (pareto2SurvLoF (t.div u'))).den :=
    PFrac.mul_den_pos (by norm_num) (pareto2SurvLoF_den_pos _)
  have hd_t2_hi : 0 < ((⟨9, 100⟩ : PFrac).mul (pareto2SurvHiF (t.div u'))).den :=
    PFrac.mul_den_pos (by norm_num) (pareto2SurvHiF_den_pos _)
  have hd_conv_lo := convSurvLoF_den_pos (s₁Lo := pareto2SurvLoF) (s₂Lo := pareto1SurvF)
    (d₁Lo := pareto2DensLoF) (fun _ _ ↦ pareto2SurvLoF_den_pos _)
    (fun _ h ↦ pareto1SurvF_den_pos h) (fun _ _ ↦ pareto2DensLoF_den_pos _) hu'0 hu0 htd
  have hd_conv_hi := convSurvHiF_den_pos (s₁Hi := pareto2SurvHiF) (s₂Hi := pareto1SurvF)
    (d₁Hi := pareto2DensHiF) (fun _ _ ↦ pareto2SurvHiF_den_pos _)
    (fun _ h ↦ pareto1SurvF_den_pos h) (fun _ _ ↦ pareto2DensHiF_den_pos _) hu'0 hu0 htd
  have hv_lo : (mixSurvSymmLoF u t).val =
      (9 / 100 : ℝ) * ex3ParetoSurv 12 5 (t.val / u.val) +
        (9 / 100 : ℝ) * (pareto2SurvLoF (t.div u')).val +
        (1 / 100 : ℝ) * (convSurvLoF pareto2SurvLoF pareto1SurvF pareto2DensLoF u' u t).val := by
    unfold mixSurvSymmLoF
    rw [PFrac.add_val (PFrac.add_den_pos hd_t1 hd_t2_lo)
        (PFrac.mul_den_pos (by norm_num) hd_conv_lo),
      PFrac.add_val hd_t1 hd_t2_lo, PFrac.mul_val, PFrac.mul_val, PFrac.mul_val, hS1_t]
    simp only [PFrac.val, Nat.cast_one, Nat.cast_ofNat, u']
  have hv_hi : (mixSurvSymmHiF u t).val =
      (9 / 100 : ℝ) * ex3ParetoSurv 12 5 (t.val / u.val) +
        (9 / 100 : ℝ) * (pareto2SurvHiF (t.div u')).val +
        (1 / 100 : ℝ) * (convSurvHiF pareto2SurvHiF pareto1SurvF pareto2DensHiF u' u t).val := by
    unfold mixSurvSymmHiF
    rw [PFrac.add_val (PFrac.add_den_pos hd_t1 hd_t2_hi)
        (PFrac.mul_den_pos (by norm_num) hd_conv_hi),
      PFrac.add_val hd_t1 hd_t2_hi, PFrac.mul_val, PFrac.mul_val, PFrac.mul_val, hS1_t]
    simp only [PFrac.val, Nat.cast_one, Nat.cast_ofNat, u']
  rw [hv_lo, hv_hi, ex3MixtureSurv_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← ex3H_def, ex3H_symm har hbr]
  exact ⟨by linarith [hS2_t.1, hconv.1], by linarith [hS2_t.2, hconv.2]⟩

private def convDerivLoTermF (dOutLo dInLo : PFrac → PFrac) (wOut wIn tLo tHi : PFrac)
    (k : ℕ) : PFrac :=
  let f1 := ((⟨12 - (k + 1), 12⟩ : PFrac).mul ((tLo.div wOut).mul (tLo.div wOut))).mul
    (dOutLo (((⟨12 - k, 12⟩ : PFrac).mul tHi).div wOut))
  let f2 := (dInLo (((⟨k + 1, 12⟩ : PFrac).mul tHi).div wIn)).mul (tLo.div wIn)
  f1.mul f2

private def convDerivHiTermF (dOutHi dInHi : PFrac → PFrac) (wOut wIn tLo tHi : PFrac)
    (k : ℕ) : PFrac :=
  let f1 := ((⟨12 - k, 12⟩ : PFrac).mul ((tHi.div wOut).mul (tHi.div wOut))).mul
    (dOutHi (((⟨12 - (k + 1), 12⟩ : PFrac).mul tLo).div wOut))
  let f2 := (dInHi (((⟨k, 12⟩ : PFrac).mul tLo).div wIn)).mul (tHi.div wIn)
  f1.mul f2

private def convDerivLoF (dOutLo dInLo : PFrac → PFrac) (wOut wIn tLo tHi : PFrac) : PFrac :=
  let h := ((⟨9, 100⟩ : PFrac).mul ((tLo.div wOut).mul (tLo.div wOut))).mul
    (dOutLo (tHi.div wOut))
  h.add ((⟨1, 1200⟩ : PFrac).mul (PFrac.sum (convDerivLoTermF dOutLo dInLo wOut wIn tLo tHi) 12))

private def convDerivHiF (dOutHi dInHi : PFrac → PFrac) (wOut wIn tLo tHi : PFrac) : PFrac :=
  let h := ((⟨9, 100⟩ : PFrac).mul ((tHi.div wOut).mul (tHi.div wOut))).mul
    (dOutHi (tLo.div wOut))
  h.add ((⟨1, 1200⟩ : PFrac).mul (PFrac.sum (convDerivHiTermF dOutHi dInHi wOut wIn tLo tHi) 12))

private lemma convDerivLoF_den_pos {dOutLo dInLo : PFrac → PFrac}
    (hdOut : ∀ y, 0 < y.den → 0 < (dOutLo y).den)
    (hdIn : ∀ y, 0 < y.den → 0 < (dInLo y).den)
    {wOut wIn tLo tHi : PFrac} (hOut0 : 0 < wOut.num) (hIn0 : 0 < wIn.num)
    (htLod : 0 < tLo.den) (htHid : 0 < tHi.den) :
    0 < (convDerivLoF dOutLo dInLo wOut wIn tLo tHi).den := by
  have hden : ∀ k, 0 < (convDerivLoTermF dOutLo dInLo wOut wIn tLo tHi k).den := fun k ↦
    PFrac.mul_den_pos
      (PFrac.mul_den_pos (PFrac.mul_den_pos (by norm_num)
        (PFrac.mul_den_pos (PFrac.div_den_pos htLod hOut0) (PFrac.div_den_pos htLod hOut0)))
        (hdOut _ (PFrac.div_den_pos (Nat.mul_pos (by norm_num) htHid) hOut0)))
      (PFrac.mul_den_pos (hdIn _ (PFrac.div_den_pos (Nat.mul_pos (by norm_num) htHid) hIn0))
        (PFrac.div_den_pos htLod hIn0))
  exact PFrac.add_den_pos (PFrac.mul_den_pos (PFrac.mul_den_pos (by norm_num)
      (PFrac.mul_den_pos (PFrac.div_den_pos htLod hOut0) (PFrac.div_den_pos htLod hOut0)))
      (hdOut _ (PFrac.div_den_pos htHid hOut0)))
    (PFrac.mul_den_pos (by norm_num) (PFrac.sum_den_pos hden 12))

private lemma convDerivHiF_den_pos {dOutHi dInHi : PFrac → PFrac}
    (hdOut : ∀ y, 0 < y.den → 0 < (dOutHi y).den)
    (hdIn : ∀ y, 0 < y.den → 0 < (dInHi y).den)
    {wOut wIn tLo tHi : PFrac} (hOut0 : 0 < wOut.num) (hIn0 : 0 < wIn.num)
    (htLod : 0 < tLo.den) (htHid : 0 < tHi.den) :
    0 < (convDerivHiF dOutHi dInHi wOut wIn tLo tHi).den := by
  have hden : ∀ k, 0 < (convDerivHiTermF dOutHi dInHi wOut wIn tLo tHi k).den := fun k ↦
    PFrac.mul_den_pos
      (PFrac.mul_den_pos (PFrac.mul_den_pos (by norm_num)
        (PFrac.mul_den_pos (PFrac.div_den_pos htHid hOut0) (PFrac.div_den_pos htHid hOut0)))
        (hdOut _ (PFrac.div_den_pos (Nat.mul_pos (by norm_num) htLod) hOut0)))
      (PFrac.mul_den_pos (hdIn _ (PFrac.div_den_pos (Nat.mul_pos (by norm_num) htLod) hIn0))
        (PFrac.div_den_pos htHid hIn0))
  exact PFrac.add_den_pos (PFrac.mul_den_pos (PFrac.mul_den_pos (by norm_num)
      (PFrac.mul_den_pos (PFrac.div_den_pos htHid hOut0) (PFrac.div_den_pos htHid hOut0)))
      (hdOut _ (PFrac.div_den_pos htLod hOut0)))
    (PFrac.mul_den_pos (by norm_num) (PFrac.sum_den_pos hden 12))

private lemma convDerivF_bounds {bOut γOut bIn γIn : ℝ}
    (hbOut : 0 < bOut) (hγOut : 0 < γOut) (hbIn : 0 < bIn) (hγIn : 0 < γIn)
    {dOutLo dOutHi dInLo dInHi : PFrac → PFrac}
    (hdOut_den : (∀ y, 0 < y.den → 0 < (dOutLo y).den) ∧ (∀ y, 0 < y.den → 0 < (dOutHi y).den))
    (hdIn_den : (∀ y, 0 < y.den → 0 < (dInLo y).den) ∧ (∀ y, 0 < y.den → 0 < (dInHi y).den))
    (hdOut_b : ∀ y : PFrac, 0 < y.den →
      (dOutLo y).val ≤ ex3ParetoDensity bOut γOut y.val ∧
        ex3ParetoDensity bOut γOut y.val ≤ (dOutHi y).val)
    (hdIn_b : ∀ y : PFrac, 0 < y.den →
      (dInLo y).val ≤ ex3ParetoDensity bIn γIn y.val ∧
        ex3ParetoDensity bIn γIn y.val ≤ (dInHi y).val)
    {wOut wIn tLo tHi : PFrac} (hOut0 : 0 < wOut.num) (hOutd : 0 < wOut.den)
    (hIn0 : 0 < wIn.num) (hInd : 0 < wIn.den)
    (htLo0 : 0 < tLo.num) (htLod : 0 < tLo.den) (htHid : 0 < tHi.den)
    {t : ℝ} (hlo : tLo.val ≤ t) (hhi : t ≤ tHi.val) :
    (convDerivLoF dOutLo dInLo wOut wIn tLo tHi).val ≤
        ex3ConvDeriv bIn γIn bOut γOut (wIn.val / t) (wOut.val / t) ∧
      ex3ConvDeriv bIn γIn bOut γOut (wIn.val / t) (wOut.val / t) ≤
        (convDerivHiF dOutHi dInHi wOut wIn tLo tHi).val := by
  have hOut_pos : 0 < wOut.val := div_pos (Nat.cast_pos.mpr hOut0) (Nat.cast_pos.mpr hOutd)
  have hIn_pos : 0 < wIn.val := div_pos (Nat.cast_pos.mpr hIn0) (Nat.cast_pos.mpr hInd)
  have htLo_pos : 0 < tLo.val := div_pos (Nat.cast_pos.mpr htLo0) (Nat.cast_pos.mpr htLod)
  have ht : 0 < t := lt_of_lt_of_le htLo_pos hlo
  have hbw : 0 < wOut.val / t := div_pos hOut_pos ht
  have ha : 0 < wIn.val / t := div_pos hIn_pos ht
  have ht_inv_Out : (wOut.val / t)⁻¹ = t / wOut.val := inv_div _ _
  have ht_inv_In : (wIn.val / t)⁻¹ = t / wIn.val := inv_div _ _
  have hden_lo : ∀ k, 0 < (convDerivLoTermF dOutLo dInLo wOut wIn tLo tHi k).den := fun k ↦
    PFrac.mul_den_pos
      (PFrac.mul_den_pos (PFrac.mul_den_pos (by norm_num)
        (PFrac.mul_den_pos (PFrac.div_den_pos htLod hOut0) (PFrac.div_den_pos htLod hOut0)))
        (hdOut_den.1 _ (PFrac.div_den_pos (Nat.mul_pos (by norm_num) htHid) hOut0)))
      (PFrac.mul_den_pos
        (hdIn_den.1 _ (PFrac.div_den_pos (Nat.mul_pos (by norm_num) htHid) hIn0))
        (PFrac.div_den_pos htLod hIn0))
  have hden_hi : ∀ k, 0 < (convDerivHiTermF dOutHi dInHi wOut wIn tLo tHi k).den := fun k ↦
    PFrac.mul_den_pos
      (PFrac.mul_den_pos (PFrac.mul_den_pos (by norm_num)
        (PFrac.mul_den_pos (PFrac.div_den_pos htHid hOut0) (PFrac.div_den_pos htHid hOut0)))
        (hdOut_den.2 _ (PFrac.div_den_pos (Nat.mul_pos (by norm_num) htLod) hOut0)))
      (PFrac.mul_den_pos
        (hdIn_den.2 _ (PFrac.div_den_pos (Nat.mul_pos (by norm_num) htLod) hIn0))
        (PFrac.div_den_pos htHid hIn0))
  have hriem := intervalIntegral_riemann_bounds (N := 12) (by norm_num)
    (continuousOn_ex3ConvDeriv_integrand hbIn hbOut ha hbw)
    (fun k ↦ (convDerivLoTermF dOutLo dInLo wOut wIn tLo tHi k).val)
    (fun k ↦ (convDerivHiTermF dOutHi dInHi wOut wIn tLo tHi k).val)
    fun k hk s hs ↦ by
    have hk_le : k + 1 ≤ 12 := Finset.mem_range.mp hk
    have h1k1 : 0 ≤ 1 - ((k : ℝ) + 1) / 12 := by
      have : ((k : ℝ) + 1) / 12 ≤ 1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast hk_le)
      linarith
    have h1s1 : 1 - ((k : ℝ) + 1) / 12 ≤ 1 - s := by linarith [hs.2]
    have h1s2 : 1 - s ≤ 1 - (k : ℝ) / 12 := by linarith [hs.1]
    have h1s_nn : 0 ≤ 1 - s := le_trans h1k1 h1s1
    have hs_nn : 0 ≤ s := by linarith [hs.1, show (0 : ℝ) ≤ (k : ℝ) / 12 by positivity]
    have hdiv_Out : tLo.val / wOut.val ≤ t / wOut.val ∧ t / wOut.val ≤ tHi.val / wOut.val :=
      ⟨div_le_div_of_nonneg_right hlo hOut_pos.le, div_le_div_of_nonneg_right hhi hOut_pos.le⟩
    have hdiv_In : tLo.val / wIn.val ≤ t / wIn.val ∧ t / wIn.val ≤ tHi.val / wIn.val :=
      ⟨div_le_div_of_nonneg_right hlo hIn_pos.le, div_le_div_of_nonneg_right hhi hIn_pos.le⟩
    have harg1_lo : (1 - ((k : ℝ) + 1) / 12) * tLo.val / wOut.val ≤ (1 - s) / (wOut.val / t) := by
      rw [show (1 - s) / (wOut.val / t) = (1 - s) * (t / wOut.val) by field_simp, mul_div_assoc]
      exact mul_le_mul h1s1 hdiv_Out.1 (div_nonneg htLo_pos.le hOut_pos.le) h1s_nn
    have harg1_hi : (1 - s) / (wOut.val / t) ≤ (1 - (k : ℝ) / 12) * tHi.val / wOut.val := by
      rw [show (1 - s) / (wOut.val / t) = (1 - s) * (t / wOut.val) by field_simp, mul_div_assoc]
      exact mul_le_mul h1s2 hdiv_Out.2 (div_nonneg ht.le hOut_pos.le) (by linarith)
    have harg2_lo : ((k : ℝ) / 12) * tLo.val / wIn.val ≤ s / (wIn.val / t) := by
      rw [show s / (wIn.val / t) = s * (t / wIn.val) by field_simp, mul_div_assoc]
      exact mul_le_mul hs.1 hdiv_In.1 (div_nonneg htLo_pos.le hIn_pos.le) hs_nn
    have harg2_hi : s / (wIn.val / t) ≤ (((k : ℝ) + 1) / 12) * tHi.val / wIn.val := by
      rw [show s / (wIn.val / t) = s * (t / wIn.val) by field_simp, mul_div_assoc]
      exact mul_le_mul hs.2 hdiv_In.2 (div_nonneg ht.le hIn_pos.le) (by positivity)
    have hf1_1 := ex3ParetoDensity_antitone hbOut hγOut (div_nonneg h1s_nn hbw.le) harg1_hi
    have hf1_2 := ex3ParetoDensity_antitone hbOut hγOut
      (div_nonneg (mul_nonneg h1k1 htLo_pos.le) hOut_pos.le) harg1_lo
    have hf2_1 := ex3ParetoDensity_antitone hbIn hγIn (div_nonneg hs_nn ha.le) harg2_hi
    have hf2_2 := ex3ParetoDensity_antitone hbIn hγIn
      (div_nonneg (mul_nonneg (by positivity) htLo_pos.le) hIn_pos.le) harg2_lo
    have hf1_q1 := hdOut_b (((⟨12 - k, 12⟩ : PFrac).mul tHi).div wOut)
      (PFrac.div_den_pos (Nat.mul_pos (by norm_num) htHid) hOut0)
    have hf1_q2 := hdOut_b (((⟨12 - (k + 1), 12⟩ : PFrac).mul tLo).div wOut)
      (PFrac.div_den_pos (Nat.mul_pos (by norm_num) htLod) hOut0)
    have hf2_q1 := hdIn_b (((⟨k + 1, 12⟩ : PFrac).mul tHi).div wIn)
      (PFrac.div_den_pos (Nat.mul_pos (by norm_num) htHid) hIn0)
    have hf2_q2 := hdIn_b (((⟨k, 12⟩ : PFrac).mul tLo).div wIn)
      (PFrac.div_den_pos (Nat.mul_pos (by norm_num) htLod) hIn0)
    have ha12 : (((⟨12 - k, 12⟩ : PFrac).mul tHi).div wOut).val =
        (1 - (k : ℝ) / 12) * tHi.val / wOut.val := by
      rw [PFrac.div_val, PFrac.mul_val]; simp only [PFrac.val]
      rw [Nat.cast_sub (by omega : k ≤ 12)]; push_cast; ring
    have ha11 : (((⟨12 - (k + 1), 12⟩ : PFrac).mul tLo).div wOut).val =
        (1 - ((k : ℝ) + 1) / 12) * tLo.val / wOut.val := by
      rw [PFrac.div_val, PFrac.mul_val]; simp only [PFrac.val]
      rw [Nat.cast_sub (by omega : k + 1 ≤ 12)]; push_cast; ring
    have hb1 : (((⟨k + 1, 12⟩ : PFrac).mul tHi).div wIn).val =
        (((k : ℝ) + 1) / 12) * tHi.val / wIn.val := by
      rw [PFrac.div_val, PFrac.mul_val]; simp only [PFrac.val]; push_cast; rfl
    have hb0 : (((⟨k, 12⟩ : PFrac).mul tLo).div wIn).val =
        ((k : ℝ) / 12) * tLo.val / wIn.val := by
      rw [PFrac.div_val, PFrac.mul_val]; simp only [PFrac.val]; push_cast; rfl
    rw [ha12] at hf1_q1; rw [ha11] at hf1_q2; rw [hb1] at hf2_q1; rw [hb0] at hf2_q2
    have hfac_lo : (1 - ((k : ℝ) + 1) / 12) * (tLo.val / wOut.val) ^ 2 ≤
        (1 - s) / (wOut.val / t) ^ 2 := by
      rw [show (1 - s) / (wOut.val / t) ^ 2 = (1 - s) * (t / wOut.val) ^ 2 by field_simp]
      exact mul_le_mul h1s1 (pow_le_pow_left₀ (by positivity) hdiv_Out.1 2) (sq_nonneg _) h1s_nn
    have hfac_hi : (1 - s) / (wOut.val / t) ^ 2 ≤
        (1 - (k : ℝ) / 12) * (tHi.val / wOut.val) ^ 2 := by
      rw [show (1 - s) / (wOut.val / t) ^ 2 = (1 - s) * (t / wOut.val) ^ 2 by field_simp]
      exact mul_le_mul h1s2 (pow_le_pow_left₀ (by positivity) hdiv_Out.2 2) (sq_nonneg _)
        (by linarith)
    have hf1_pos1 : 0 ≤ ex3ParetoDensity bOut γOut ((1 - s) / (wOut.val / t)) :=
      (ex3ParetoDensity_pos hbOut hγOut (div_nonneg h1s_nn hbw.le)).le
    have hf2_pos1 : 0 ≤ ex3ParetoDensity bIn γIn (s / (wIn.val / t)) :=
      (ex3ParetoDensity_pos hbIn hγIn (div_nonneg hs_nn ha.le)).le
    have hA_lo : ((⟨12 - (k + 1), 12⟩ : PFrac).mul ((tLo.div wOut).mul (tLo.div wOut))).val *
        (dOutLo (((⟨12 - k, 12⟩ : PFrac).mul tHi).div wOut)).val ≤
        (1 - s) / (wOut.val / t) ^ 2 * ex3ParetoDensity bOut γOut ((1 - s) / (wOut.val / t)) := by
      have h12k1 : (⟨12 - (k + 1), 12⟩ : PFrac).val = 1 - ((k : ℝ) + 1) / 12 := by
        simp only [PFrac.val]; rw [Nat.cast_sub (by omega : k + 1 ≤ 12)]; push_cast; ring
      rw [PFrac.mul_val, PFrac.mul_val, PFrac.div_val, ← sq, h12k1]
      exact mul_le_mul hfac_lo (hf1_q1.1.trans hf1_1) (PFrac.val_nonneg _)
        (div_nonneg h1s_nn (sq_nonneg _))
    have hA_hi : (1 - s) / (wOut.val / t) ^ 2 * ex3ParetoDensity bOut γOut
        ((1 - s) / (wOut.val / t)) ≤
        ((⟨12 - k, 12⟩ : PFrac).mul ((tHi.div wOut).mul (tHi.div wOut))).val *
          (dOutHi (((⟨12 - (k + 1), 12⟩ : PFrac).mul tLo).div wOut)).val := by
      have h12k : (⟨12 - k, 12⟩ : PFrac).val = 1 - (k : ℝ) / 12 := by
        simp only [PFrac.val]; rw [Nat.cast_sub (by omega : k ≤ 12)]; push_cast; ring
      rw [PFrac.mul_val, PFrac.mul_val, PFrac.div_val, ← sq, h12k]
      exact mul_le_mul hfac_hi (hf1_2.trans hf1_q2.2) hf1_pos1
        (mul_nonneg (by linarith) (sq_nonneg _))
    have hB_lo :
        (dInLo (((⟨k + 1, 12⟩ : PFrac).mul tHi).div wIn)).val * (tLo.div wIn).val ≤
          ex3ParetoDensity bIn γIn (s / (wIn.val / t)) * (wIn.val / t)⁻¹ := by
      rw [ht_inv_In, PFrac.div_val]
      exact mul_le_mul (hf2_q1.1.trans hf2_1) hdiv_In.1 (div_nonneg htLo_pos.le hIn_pos.le)
        hf2_pos1
    have hB_hi :
        ex3ParetoDensity bIn γIn (s / (wIn.val / t)) * (wIn.val / t)⁻¹ ≤
          (dInHi (((⟨k, 12⟩ : PFrac).mul tLo).div wIn)).val * (tHi.div wIn).val := by
      rw [ht_inv_In, PFrac.div_val]
      exact mul_le_mul (hf2_2.trans hf2_q2.2) hdiv_In.2 (div_nonneg ht.le hIn_pos.le)
        (hf2_pos1.trans (hf2_2.trans hf2_q2.2))
    constructor
    · dsimp only [convDerivLoTermF]; rw [PFrac.mul_val]
      refine mul_le_mul (by rw [PFrac.mul_val]; exact hA_lo)
        (by rw [PFrac.mul_val]; exact hB_lo)
        (PFrac.val_nonneg _) (mul_nonneg (div_nonneg h1s_nn (sq_nonneg _)) hf1_pos1)
    · dsimp only [convDerivHiTermF]; rw [PFrac.mul_val]
      refine mul_le_mul (by rw [PFrac.mul_val]; exact hA_hi)
        (by rw [PFrac.mul_val]; exact hB_hi)
        (mul_nonneg hf2_pos1 (inv_pos.mpr ha).le) (PFrac.val_nonneg _)
  have ht_q1 := hdOut_b (tHi.div wOut) (PFrac.div_den_pos htHid hOut0)
  have ht_q2 := hdOut_b (tLo.div wOut) (PFrac.div_den_pos htLod hOut0)
  rw [PFrac.div_val] at ht_q1 ht_q2
  have hhead_lo : (9 / 100 : ℝ) * (tLo.val / wOut.val) ^ 2 * (dOutLo (tHi.div wOut)).val ≤
      (9 / 100 : ℝ) * ((1 / (wOut.val / t) ^ 2) * ex3ParetoDensity bOut γOut (wOut.val / t)⁻¹) := by
    rw [ht_inv_Out, show (1 : ℝ) / (wOut.val / t) ^ 2 = (t / wOut.val) ^ 2 by field_simp,
      ← mul_assoc]
    have hsq : (tLo.val / wOut.val) ^ 2 ≤ (t / wOut.val) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hlo hOut_pos.le) 2
    have hd := ex3ParetoDensity_antitone hbOut hγOut (div_nonneg ht.le hOut_pos.le)
      (div_le_div_of_nonneg_right hhi hOut_pos.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) (ht_q1.1.trans hd)
      (PFrac.val_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hhead_hi :
      (9 / 100 : ℝ) * ((1 / (wOut.val / t) ^ 2) * ex3ParetoDensity bOut γOut (wOut.val / t)⁻¹) ≤
        (9 / 100 : ℝ) * (tHi.val / wOut.val) ^ 2 * (dOutHi (tLo.div wOut)).val := by
    rw [ht_inv_Out, show (1 : ℝ) / (wOut.val / t) ^ 2 = (t / wOut.val) ^ 2 by field_simp,
      ← mul_assoc]
    have hsq : (t / wOut.val) ^ 2 ≤ (tHi.val / wOut.val) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hhi hOut_pos.le) 2
    have hd := ex3ParetoDensity_antitone hbOut hγOut (div_nonneg htLo_pos.le hOut_pos.le)
      (div_le_div_of_nonneg_right hlo hOut_pos.le)
    have hpos_d : 0 ≤ ex3ParetoDensity bOut γOut (t / wOut.val) :=
      (ex3ParetoDensity_pos hbOut hγOut (by positivity)).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) (hd.trans ht_q2.2) hpos_d
      (mul_nonneg (by norm_num) (sq_nonneg _))
  have hsum_lo := PFrac.sum_val hden_lo 12
  have hsum_hi := PFrac.sum_val hden_hi 12
  have hhd_lo : 0 < (((⟨9, 100⟩ : PFrac).mul ((tLo.div wOut).mul (tLo.div wOut))).mul
      (dOutLo (tHi.div wOut))).den :=
    PFrac.mul_den_pos (PFrac.mul_den_pos (by norm_num)
      (PFrac.mul_den_pos (PFrac.div_den_pos htLod hOut0) (PFrac.div_den_pos htLod hOut0)))
      (hdOut_den.1 _ (PFrac.div_den_pos htHid hOut0))
  have hhd_hi : 0 < (((⟨9, 100⟩ : PFrac).mul ((tHi.div wOut).mul (tHi.div wOut))).mul
      (dOutHi (tLo.div wOut))).den :=
    PFrac.mul_den_pos (PFrac.mul_den_pos (by norm_num)
      (PFrac.mul_den_pos (PFrac.div_den_pos htHid hOut0) (PFrac.div_den_pos htHid hOut0)))
      (hdOut_den.2 _ (PFrac.div_den_pos htLod hOut0))
  have hv_lo : (convDerivLoF dOutLo dInLo wOut wIn tLo tHi).val =
      (9 / 100 : ℝ) * (tLo.val / wOut.val) ^ 2 * (dOutLo (tHi.div wOut)).val +
        (1 / 100 : ℝ) * ((12 : ℝ)⁻¹ *
          ∑ k ∈ Finset.range 12, (convDerivLoTermF dOutLo dInLo wOut wIn tLo tHi k).val) := by
    unfold convDerivLoF
    rw [PFrac.add_val hhd_lo (PFrac.mul_den_pos (by norm_num) (PFrac.sum_den_pos hden_lo 12)),
      PFrac.mul_val, PFrac.mul_val, PFrac.mul_val, PFrac.mul_val, PFrac.div_val, hsum_lo, ← sq]
    simp only [PFrac.val, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hv_hi : (convDerivHiF dOutHi dInHi wOut wIn tLo tHi).val =
      (9 / 100 : ℝ) * (tHi.val / wOut.val) ^ 2 * (dOutHi (tLo.div wOut)).val +
        (1 / 100 : ℝ) * ((12 : ℝ)⁻¹ *
          ∑ k ∈ Finset.range 12, (convDerivHiTermF dOutHi dInHi wOut wIn tLo tHi k).val) := by
    unfold convDerivHiF
    rw [PFrac.add_val hhd_hi (PFrac.mul_den_pos (by norm_num) (PFrac.sum_den_pos hden_hi 12)),
      PFrac.mul_val, PFrac.mul_val, PFrac.mul_val, PFrac.mul_val, PFrac.div_val, hsum_hi, ← sq]
    simp only [PFrac.val, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hriem1 := mul_le_mul_of_nonneg_left hriem.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
  have hriem2 := mul_le_mul_of_nonneg_left hriem.2 (by norm_num : (0 : ℝ) ≤ 1 / 100)
  rw [show ((12 : ℕ) : ℝ)⁻¹ = 12⁻¹ by norm_num] at hriem1 hriem2
  rw [hv_lo, hv_hi, ex3ConvDeriv_apply]
  exact ⟨by linarith, by linarith⟩

private def daLoF (u tLo tHi : PFrac) : PFrac :=
  convDerivLoF pareto1DensF pareto2DensLoF u ⟨u.den - u.num, u.den⟩ tLo tHi

private def daHiF (u tLo tHi : PFrac) : PFrac :=
  convDerivHiF pareto1DensF pareto2DensHiF u ⟨u.den - u.num, u.den⟩ tLo tHi

private def dbLoF (u tLo tHi : PFrac) : PFrac :=
  convDerivLoF pareto2DensLoF pareto1DensF ⟨u.den - u.num, u.den⟩ u tLo tHi

private def dbHiF (u tLo tHi : PFrac) : PFrac :=
  convDerivHiF pareto2DensHiF pareto1DensF ⟨u.den - u.num, u.den⟩ u tLo tHi

private lemma daLoF_den_pos {u tLo tHi : PFrac} (hu0 : 0 < u.num) (hu1 : u.num < u.den)
    (htLod : 0 < tLo.den) (htHid : 0 < tHi.den) : 0 < (daLoF u tLo tHi).den :=
  convDerivLoF_den_pos (fun _ h ↦ pareto1DensF_den_pos h) (fun _ _ ↦ pareto2DensLoF_den_pos _)
    hu0 (Nat.sub_pos_of_lt hu1) htLod htHid

private lemma daHiF_den_pos {u tLo tHi : PFrac} (hu0 : 0 < u.num) (hu1 : u.num < u.den)
    (htLod : 0 < tLo.den) (htHid : 0 < tHi.den) : 0 < (daHiF u tLo tHi).den :=
  convDerivHiF_den_pos (fun _ h ↦ pareto1DensF_den_pos h) (fun _ _ ↦ pareto2DensHiF_den_pos _)
    hu0 (Nat.sub_pos_of_lt hu1) htLod htHid

private lemma dbLoF_den_pos {u tLo tHi : PFrac} (hu0 : 0 < u.num) (hu1 : u.num < u.den)
    (htLod : 0 < tLo.den) (htHid : 0 < tHi.den) : 0 < (dbLoF u tLo tHi).den :=
  convDerivLoF_den_pos (fun _ _ ↦ pareto2DensLoF_den_pos _) (fun _ h ↦ pareto1DensF_den_pos h)
    (Nat.sub_pos_of_lt hu1) hu0 htLod htHid

private lemma dbHiF_den_pos {u tLo tHi : PFrac} (hu0 : 0 < u.num) (hu1 : u.num < u.den)
    (htLod : 0 < tLo.den) (htHid : 0 < tHi.den) : 0 < (dbHiF u tLo tHi).den :=
  convDerivHiF_den_pos (fun _ _ ↦ pareto2DensHiF_den_pos _) (fun _ h ↦ pareto1DensF_den_pos h)
    (Nat.sub_pos_of_lt hu1) hu0 htLod htHid

private lemma daF_bounds {u tLo tHi : PFrac} (hu0 : 0 < u.num) (hu1 : u.num < u.den)
    (htLo0 : 0 < tLo.num) (htLod : 0 < tLo.den) (htHid : 0 < tHi.den)
    {t : ℝ} (hlo : tLo.val ≤ t) (hhi : t ≤ tHi.val) :
    (daLoF u tLo tHi).val ≤
        ex3ConvDeriv (21 / 10) (17 / 10) 12 5 ((1 - u.val) / t) (u.val / t) ∧
      ex3ConvDeriv (21 / 10) (17 / 10) 12 5 ((1 - u.val) / t) (u.val / t) ≤
        (daHiF u tLo tHi).val := by
  let u' : PFrac := ⟨u.den - u.num, u.den⟩
  obtain ⟨hud, hu'0, hu'_val⟩ := complement_spec hu0 hu1
  have h := convDerivF_bounds (bOut := 12) (γOut := 5) (bIn := 21 / 10) (γIn := 17 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨fun _ h ↦ pareto1DensF_den_pos h, fun _ h ↦ pareto1DensF_den_pos h⟩
    ⟨fun _ _ ↦ pareto2DensLoF_den_pos _, fun _ _ ↦ pareto2DensHiF_den_pos _⟩
    (fun y hy ↦ ⟨(pareto1DensF_eq hy).le, (pareto1DensF_eq hy).symm.le⟩)
    (fun _ hy ↦ pareto2DensF_bounds hy)
    hu0 hud hu'0 hud htLo0 htLod htHid hlo hhi
  rwa [hu'_val] at h

private lemma dbF_bounds {u tLo tHi : PFrac} (hu0 : 0 < u.num) (hu1 : u.num < u.den)
    (htLo0 : 0 < tLo.num) (htLod : 0 < tLo.den) (htHid : 0 < tHi.den)
    {t : ℝ} (hlo : tLo.val ≤ t) (hhi : t ≤ tHi.val) :
    (dbLoF u tLo tHi).val ≤
        ex3ConvDeriv 12 5 (21 / 10) (17 / 10) (u.val / t) ((1 - u.val) / t) ∧
      ex3ConvDeriv 12 5 (21 / 10) (17 / 10) (u.val / t) ((1 - u.val) / t) ≤
        (dbHiF u tLo tHi).val := by
  let u' : PFrac := ⟨u.den - u.num, u.den⟩
  obtain ⟨hud, hu'0, hu'_val⟩ := complement_spec hu0 hu1
  have h := convDerivF_bounds (bOut := 21 / 10) (γOut := 17 / 10) (bIn := 12) (γIn := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨fun _ _ ↦ pareto2DensLoF_den_pos _, fun _ _ ↦ pareto2DensHiF_den_pos _⟩
    ⟨fun _ h ↦ pareto1DensF_den_pos h, fun _ h ↦ pareto1DensF_den_pos h⟩
    (fun _ hy ↦ pareto2DensF_bounds hy)
    (fun y hy ↦ ⟨(pareto1DensF_eq hy).le, (pareto1DensF_eq hy).symm.le⟩)
    hu'0 hud hu0 hud htLo0 htLod htHid hlo hhi
  rwa [hu'_val] at h

private lemma exists_ex3MixtureSurv_eq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    {tLo tHi : ℝ} (htLo : 0 < tLo) (hle : tLo ≤ tHi)
    (hGtLo : 1 / 100 < ex3MixtureSurv ![u, 1 - u] tLo)
    (hGtHi : ex3MixtureSurv ![u, 1 - u] tHi < 1 / 100) :
    ∃ t₀ ∈ Set.Icc tLo tHi, ex3MixtureSurv ![u, 1 - u] t₀ = 1 / 100 := by
  have hu0 : (0 : ℝ) < ![u, 1 - u] 0 := by simpa using hu.1
  have hu1 : (0 : ℝ) < ![u, 1 - u] 1 := by simpa using sub_pos.mpr hu.2
  have hcont : ContinuousOn (ex3MixtureSurv ![u, 1 - u]) (Icc tLo tHi) :=
    (ex3MixtureSurv_continuousOn_t hu0 hu1).mono fun t ht ↦ lt_of_lt_of_le htLo ht.1
  exact intermediate_value_Icc' hle hcont ⟨hGtHi.le, hGtLo.le⟩

end Brackets

/-! ### Certified Root Existence and Inequality Brackets -/

section CertifiedBounds

/-- Existence of the `α = 99 / 100` mixture survival threshold `t₀ ∈ [4.97, 5.21]`
at `u = 1 / 2`. -/
lemma ex3_u_half_root :
    ∃ t₀ ∈ Set.Icc (497 / 100 : ℝ) (521 / 100),
      ex3MixtureSurv ![1 / 2, 1 - 1 / 2] t₀ = 1 / 100 := by
  have hqLo : (⟨1, 100⟩ : PFrac).num * (mixSurvStdLoF ⟨1, 2⟩ ⟨497, 100⟩).den <
      (mixSurvStdLoF ⟨1, 2⟩ ⟨497, 100⟩).num * (⟨1, 100⟩ : PFrac).den := by decide
  have hqHi : (mixSurvStdHiF ⟨1, 2⟩ ⟨521, 100⟩).num * (⟨1, 100⟩ : PFrac).den <
      (⟨1, 100⟩ : PFrac).num * (mixSurvStdHiF ⟨1, 2⟩ ⟨521, 100⟩).den := by decide
  have hrLo := PFrac.val_lt (by norm_num)
    (mixSurvStdLoF_den_pos (by norm_num) (by norm_num) (by norm_num)) hqLo
  have hrHi := PFrac.val_lt
    (mixSurvStdHiF_den_pos (by norm_num) (by norm_num) (by norm_num)) (by norm_num) hqHi
  have hbLo := (mixSurvStdF_bounds (u := ⟨1, 2⟩) (t := ⟨497, 100⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hbHi := (mixSurvStdF_bounds (u := ⟨1, 2⟩) (t := ⟨521, 100⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  simp only [PFrac.val, Nat.cast_one, Nat.cast_ofNat] at hrLo hrHi hbLo hbHi
  exact exists_ex3MixtureSurv_eq ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (lt_of_lt_of_le hrLo hbLo) (lt_of_le_of_lt hbHi hrHi)

/-- Existence of the `α = 99 / 100` mixture survival threshold `t₀ ∈ [4.93, 5.17]`
at `u = 1 / 5`. -/
lemma ex3_u_fifth_root :
    ∃ t₀ ∈ Set.Icc (493 / 100 : ℝ) (517 / 100),
      ex3MixtureSurv ![1 / 5, 1 - 1 / 5] t₀ = 1 / 100 := by
  have hqLo : (⟨1, 100⟩ : PFrac).num * (mixSurvSymmLoF ⟨1, 5⟩ ⟨493, 100⟩).den <
      (mixSurvSymmLoF ⟨1, 5⟩ ⟨493, 100⟩).num * (⟨1, 100⟩ : PFrac).den := by decide
  have hqHi : (mixSurvSymmHiF ⟨1, 5⟩ ⟨517, 100⟩).num * (⟨1, 100⟩ : PFrac).den <
      (⟨1, 100⟩ : PFrac).num * (mixSurvSymmHiF ⟨1, 5⟩ ⟨517, 100⟩).den := by decide
  have hrLo := PFrac.val_lt (by norm_num)
    (mixSurvSymmLoF_den_pos (by norm_num) (by norm_num) (by norm_num)) hqLo
  have hrHi := PFrac.val_lt
    (mixSurvSymmHiF_den_pos (by norm_num) (by norm_num) (by norm_num)) (by norm_num) hqHi
  have hbLo := (mixSurvSymmF_bounds (u := ⟨1, 5⟩) (t := ⟨493, 100⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hbHi := (mixSurvSymmF_bounds (u := ⟨1, 5⟩) (t := ⟨517, 100⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  simp only [PFrac.val, Nat.cast_one, Nat.cast_ofNat] at hrLo hrHi hbLo hbHi
  exact exists_ex3MixtureSurv_eq ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (lt_of_lt_of_le hrLo hbLo) (lt_of_le_of_lt hbHi hrHi)

/-- Existence of the `α = 99 / 100` mixture survival threshold `t₀ ∈ [5.9, 6.5]`
at `u = 17 / 20`. -/
lemma ex3_u_85_root :
    ∃ t₀ ∈ Set.Icc (59 / 10 : ℝ) (65 / 10),
      ex3MixtureSurv ![17 / 20, 1 - 17 / 20] t₀ = 1 / 100 := by
  have hqLo : (⟨1, 100⟩ : PFrac).num * (mixSurvStdLoF ⟨17, 20⟩ ⟨59, 10⟩).den <
      (mixSurvStdLoF ⟨17, 20⟩ ⟨59, 10⟩).num * (⟨1, 100⟩ : PFrac).den := by decide
  have hqHi : (mixSurvStdHiF ⟨17, 20⟩ ⟨65, 10⟩).num * (⟨1, 100⟩ : PFrac).den <
      (⟨1, 100⟩ : PFrac).num * (mixSurvStdHiF ⟨17, 20⟩ ⟨65, 10⟩).den := by decide
  have hrLo := PFrac.val_lt (by norm_num)
    (mixSurvStdLoF_den_pos (by norm_num) (by norm_num) (by norm_num)) hqLo
  have hrHi := PFrac.val_lt
    (mixSurvStdHiF_den_pos (by norm_num) (by norm_num) (by norm_num)) (by norm_num) hqHi
  have hbLo := (mixSurvStdF_bounds (u := ⟨17, 20⟩) (t := ⟨59, 10⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hbHi := (mixSurvStdF_bounds (u := ⟨17, 20⟩) (t := ⟨65, 10⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  simp only [PFrac.val, Nat.cast_one, Nat.cast_ofNat] at hrLo hrHi hbLo hbHi
  exact exists_ex3MixtureSurv_eq ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (lt_of_lt_of_le hrLo hbLo) (lt_of_le_of_lt hbHi hrHi)

/-- Certified tail-moment positivity and separation for `t₀ ∈ [4.97, 5.21]` at `u = 1 / 2`. -/
lemma ex3_u_half_tailmom_bounds {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (497 / 100 : ℝ) (521 / 100)) :
    0 < -1 / 2 + 9 * ex3ParetoTailMom 12 5 (t₀ / (1 / 2)) ∧
      -1 / 2 + 9 * ex3ParetoTailMom 12 5 (t₀ / (1 / 2)) + 3 <
        -1 / 2 + 9 * ex3ParetoTailMom (21 / 10) (17 / 10) (t₀ / (1 - 1 / 2)) := by
  have hm1_lo_anti := ex3ParetoTailMom_antitone (b := 12) (γ := 5) (by norm_num) (by norm_num)
    (c₁ := t₀ / (1 / 2)) (c₂ := (521 / 100) / (1 / 2))
    (div_nonneg (by linarith [ht₀.1]) (by norm_num))
    (div_le_div_of_nonneg_right ht₀.2 (by norm_num))
  have hm1_hi_anti := ex3ParetoTailMom_antitone (b := 12) (γ := 5) (by norm_num) (by norm_num)
    (c₁ := (497 / 100) / (1 / 2)) (c₂ := t₀ / (1 / 2)) (by norm_num)
    (div_le_div_of_nonneg_right ht₀.1 (by norm_num))
  have hm2_lo_anti := ex3ParetoTailMom_antitone (b := 21 / 10) (γ := 17 / 10)
    (by norm_num) (by norm_num) (c₁ := t₀ / (1 - 1 / 2)) (c₂ := (521 / 100) / (1 - 1 / 2))
    (div_nonneg (by linarith [ht₀.1]) (by norm_num))
    (div_le_div_of_nonneg_right ht₀.2 (by norm_num))
  have hm1_lo_eq := pareto1TailMomF_eq (c := ⟨521, 50⟩) (by norm_num)
  have hm1_hi_eq := pareto1TailMomF_eq (c := ⟨497, 50⟩) (by norm_num)
  have hm2_lo := (pareto2TailMomF_bounds (c := ⟨521, 50⟩) (by norm_num)).1
  have hq_pos : (⟨1, 18⟩ : PFrac).num * (pareto1TailMomF ⟨521, 50⟩).den <
      (pareto1TailMomF ⟨521, 50⟩).num * (⟨1, 18⟩ : PFrac).den := by decide
  have hq_gap : ((pareto1TailMomF ⟨497, 50⟩).add ⟨1, 3⟩).num * (pareto2TailMomLoF ⟨521, 50⟩).den <
      (pareto2TailMomLoF ⟨521, 50⟩).num * ((pareto1TailMomF ⟨497, 50⟩).add ⟨1, 3⟩).den := by
    decide
  have hr_pos := PFrac.val_lt (by norm_num) (pareto1TailMomF_den_pos (by norm_num)) hq_pos
  have hr_gap := PFrac.val_lt (PFrac.add_den_pos (pareto1TailMomF_den_pos (by norm_num))
    (by norm_num)) (pareto2TailMomLoF_den_pos (by norm_num)) hq_gap
  rw [PFrac.add_val (pareto1TailMomF_den_pos (by norm_num)) (by norm_num)] at hr_gap
  rw [hm1_lo_eq] at hr_pos
  rw [hm1_hi_eq] at hr_gap
  rw [show (⟨521, 50⟩ : PFrac).val = (521 / 100 : ℝ) / (1 / 2) by simp [PFrac.val]; norm_num,
    show (⟨1, 18⟩ : PFrac).val = 1 / 18 by simp [PFrac.val]] at hr_pos
  rw [show (⟨497, 50⟩ : PFrac).val = (497 / 100 : ℝ) / (1 / 2) by simp [PFrac.val]; norm_num,
    show (⟨1, 3⟩ : PFrac).val = 1 / 3 by simp [PFrac.val]] at hr_gap
  rw [show (⟨521, 50⟩ : PFrac).val = (521 / 100 : ℝ) / (1 - 1 / 2) by
    simp [PFrac.val]; norm_num] at hm2_lo
  exact ⟨by linarith, by linarith⟩

/-- Certified tail-moment positivity and separation for `t₂ ∈ [5.9, 6.5]` at `u = 17 / 20`. -/
lemma ex3_u_85_tailmom_bounds {t₂ : ℝ} (ht₂ : t₂ ∈ Set.Icc (59 / 10 : ℝ) (65 / 10)) :
    0 < -1 / 2 + 9 * ex3ParetoTailMom (21 / 10) (17 / 10) (t₂ / (1 - 17 / 20)) ∧
      -1 / 2 + 9 * ex3ParetoTailMom (21 / 10) (17 / 10) (t₂ / (1 - 17 / 20)) + 3 <
        -1 / 2 + 9 * ex3ParetoTailMom 12 5 (t₂ / (17 / 20)) := by
  have hm2_lo_anti := ex3ParetoTailMom_antitone (b := 21 / 10) (γ := 17 / 10)
    (by norm_num) (by norm_num) (c₁ := t₂ / (1 - 17 / 20)) (c₂ := (65 / 10) / (1 - 17 / 20))
    (div_nonneg (by linarith [ht₂.1]) (by norm_num))
    (div_le_div_of_nonneg_right ht₂.2 (by norm_num))
  have hm2_hi_anti := ex3ParetoTailMom_antitone (b := 21 / 10) (γ := 17 / 10)
    (by norm_num) (by norm_num) (c₁ := (59 / 10) / (1 - 17 / 20)) (c₂ := t₂ / (1 - 17 / 20))
    (by norm_num) (div_le_div_of_nonneg_right ht₂.1 (by norm_num))
  have hm1_lo_anti := ex3ParetoTailMom_antitone (b := 12) (γ := 5) (by norm_num) (by norm_num)
    (c₁ := t₂ / (17 / 20)) (c₂ := (65 / 10) / (17 / 20))
    (div_nonneg (by linarith [ht₂.1]) (by norm_num))
    (div_le_div_of_nonneg_right ht₂.2 (by norm_num))
  have hm2_lo := (pareto2TailMomF_bounds (c := ⟨130, 3⟩) (by norm_num)).1
  have hm2_hi := (pareto2TailMomF_bounds (c := ⟨118, 3⟩) (by norm_num)).2
  have hm1_lo_eq := pareto1TailMomF_eq (c := ⟨130, 17⟩) (by norm_num)
  have hq_pos : (⟨1, 18⟩ : PFrac).num * (pareto2TailMomLoF ⟨130, 3⟩).den <
      (pareto2TailMomLoF ⟨130, 3⟩).num * (⟨1, 18⟩ : PFrac).den := by decide
  have hq_gap : ((pareto2TailMomHiF ⟨118, 3⟩).add ⟨1, 3⟩).num * (pareto1TailMomF ⟨130, 17⟩).den <
      (pareto1TailMomF ⟨130, 17⟩).num * ((pareto2TailMomHiF ⟨118, 3⟩).add ⟨1, 3⟩).den := by
    decide
  have hr_pos := PFrac.val_lt (by norm_num) (pareto2TailMomLoF_den_pos (by norm_num)) hq_pos
  have hr_gap := PFrac.val_lt (PFrac.add_den_pos (pareto2TailMomHiF_den_pos (by norm_num))
    (by norm_num)) (pareto1TailMomF_den_pos (by norm_num)) hq_gap
  rw [PFrac.add_val (pareto2TailMomHiF_den_pos (by norm_num)) (by norm_num)] at hr_gap
  rw [hm1_lo_eq] at hr_gap
  rw [show (⟨130, 3⟩ : PFrac).val = (65 / 10 : ℝ) / (1 - 17 / 20) by
    simp [PFrac.val]; norm_num] at hm2_lo
  rw [show (⟨118, 3⟩ : PFrac).val = (59 / 10 : ℝ) / (1 - 17 / 20) by
    simp [PFrac.val]; norm_num] at hm2_hi
  rw [show (⟨130, 17⟩ : PFrac).val = (65 / 10 : ℝ) / (17 / 20) by simp [PFrac.val]; norm_num,
    show (⟨1, 3⟩ : PFrac).val = 1 / 3 by simp [PFrac.val]] at hr_gap
  rw [show (⟨1, 18⟩ : PFrac).val = 1 / 18 by simp [PFrac.val]] at hr_pos
  exact ⟨by linarith, by linarith⟩

/-- Certified partial survival derivative inequalities for `t₀ ∈ [4.97, 5.21]` at `u = 1 / 2`. -/
lemma ex3_u_half_deriv_bounds {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (497 / 100 : ℝ) (521 / 100)) :
    ex3ConvDeriv 12 5 (21 / 10) (17 / 10) ((1 / 2 : ℝ) / t₀) ((1 - 1 / 2 : ℝ) / t₀) <
        ex3ConvDeriv (21 / 10) (17 / 10) 12 5 ((1 - 1 / 2 : ℝ) / t₀) ((1 / 2 : ℝ) / t₀) ∧
      ex3ConvDeriv (21 / 10) (17 / 10) 12 5 ((1 - 1 / 2 : ℝ) / t₀) ((1 / 2 : ℝ) / t₀) *
          (1 / 2 : ℝ) <
        ex3ConvDeriv 12 5 (21 / 10) (17 / 10) ((1 / 2 : ℝ) / t₀) ((1 - 1 / 2 : ℝ) / t₀) *
          (2 * t₀ - (1 - 1 / 2)) := by
  have ht₀_pos : 0 < t₀ := by linarith [ht₀.1]
  have hda := daF_bounds (u := ⟨1, 2⟩) (tLo := ⟨497, 100⟩) (tHi := ⟨521, 100⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa [PFrac.val] using ht₀.1) (by simpa [PFrac.val] using ht₀.2)
  have hdb := dbF_bounds (u := ⟨1, 2⟩) (tLo := ⟨497, 100⟩) (tHi := ⟨521, 100⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa [PFrac.val] using ht₀.1) (by simpa [PFrac.val] using ht₀.2)
  simp only [PFrac.val, Nat.cast_one, Nat.cast_ofNat] at hda hdb
  have hq_cmp : (dbHiF ⟨1, 2⟩ ⟨497, 100⟩ ⟨521, 100⟩).num *
        (daLoF ⟨1, 2⟩ ⟨497, 100⟩ ⟨521, 100⟩).den <
      (daLoF ⟨1, 2⟩ ⟨497, 100⟩ ⟨521, 100⟩).num *
        (dbHiF ⟨1, 2⟩ ⟨497, 100⟩ ⟨521, 100⟩).den := by decide
  have hq_v1 : ((daHiF ⟨1, 2⟩ ⟨497, 100⟩ ⟨521, 100⟩).mul ⟨1, 2⟩).num *
        ((dbLoF ⟨1, 2⟩ ⟨497, 100⟩ ⟨521, 100⟩).mul ⟨236, 25⟩).den <
      ((dbLoF ⟨1, 2⟩ ⟨497, 100⟩ ⟨521, 100⟩).mul ⟨236, 25⟩).num *
        ((daHiF ⟨1, 2⟩ ⟨497, 100⟩ ⟨521, 100⟩).mul ⟨1, 2⟩).den := by decide
  have hr_cmp := PFrac.val_lt
    (dbHiF_den_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (daLoF_den_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hq_cmp
  have hr_v1 := PFrac.val_lt
    (PFrac.mul_den_pos (daHiF_den_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num))
    (PFrac.mul_den_pos (dbLoF_den_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)) hq_v1
  rw [PFrac.mul_val, PFrac.mul_val] at hr_v1
  have h12 : (⟨1, 2⟩ : PFrac).val = 1 / 2 := by simp [PFrac.val]
  have h236 : (⟨236, 25⟩ : PFrac).val = 2 * (497 / 100) - (1 - 1 / 2) := by
    simp only [PFrac.val]; norm_num
  rw [h12, h236] at hr_v1
  have hdb_pos : 0 ≤ ex3ConvDeriv 12 5 (21 / 10) (17 / 10)
      ((1 / 2 : ℝ) / t₀) ((1 - 1 / 2 : ℝ) / t₀) :=
    (ex3ConvDeriv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (div_pos (by norm_num) ht₀_pos) (div_pos (by norm_num) ht₀_pos)).le
  constructor
  · exact lt_of_le_of_lt hdb.2 (lt_of_lt_of_le hr_cmp hda.1)
  · calc ex3ConvDeriv (21 / 10) (17 / 10) 12 5 ((1 - 1 / 2 : ℝ) / t₀) ((1 / 2 : ℝ) / t₀) *
          (1 / 2 : ℝ)
        ≤ (daHiF ⟨1, 2⟩ ⟨497, 100⟩ ⟨521, 100⟩).val * (1 / 2) :=
          mul_le_mul_of_nonneg_right hda.2 (by norm_num)
      _ < (dbLoF ⟨1, 2⟩ ⟨497, 100⟩ ⟨521, 100⟩).val * (2 * (497 / 100) - (1 - 1 / 2)) := hr_v1
      _ ≤ ex3ConvDeriv 12 5 (21 / 10) (17 / 10) ((1 / 2 : ℝ) / t₀) ((1 - 1 / 2 : ℝ) / t₀) *
            (2 * t₀ - (1 - 1 / 2)) :=
          mul_le_mul hdb.1 (by linarith [ht₀.1]) (by norm_num) hdb_pos

/-- Certified partial survival derivative inequalities for `t₁ ∈ [4.93, 5.17]` at `u = 1 / 5`. -/
lemma ex3_u_fifth_deriv_bounds {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc (493 / 100 : ℝ) (517 / 100)) :
    ex3ConvDeriv (21 / 10) (17 / 10) 12 5 ((1 - 1 / 5 : ℝ) / t₁) ((1 / 5 : ℝ) / t₁) <
        ex3ConvDeriv 12 5 (21 / 10) (17 / 10) ((1 / 5 : ℝ) / t₁) ((1 - 1 / 5 : ℝ) / t₁) ∧
      ex3ConvDeriv 12 5 (21 / 10) (17 / 10) ((1 / 5 : ℝ) / t₁) ((1 - 1 / 5 : ℝ) / t₁) *
          (1 - 1 / 5 : ℝ) <
        ex3ConvDeriv (21 / 10) (17 / 10) 12 5 ((1 - 1 / 5 : ℝ) / t₁) ((1 / 5 : ℝ) / t₁) *
          (2 * t₁ - 1 / 5) := by
  have ht₁_pos : 0 < t₁ := by linarith [ht₁.1]
  have hda := daF_bounds (u := ⟨1, 5⟩) (tLo := ⟨493, 100⟩) (tHi := ⟨517, 100⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa [PFrac.val] using ht₁.1) (by simpa [PFrac.val] using ht₁.2)
  have hdb := dbF_bounds (u := ⟨1, 5⟩) (tLo := ⟨493, 100⟩) (tHi := ⟨517, 100⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa [PFrac.val] using ht₁.1) (by simpa [PFrac.val] using ht₁.2)
  simp only [PFrac.val, Nat.cast_one, Nat.cast_ofNat] at hda hdb
  have hq_cmp : (daHiF ⟨1, 5⟩ ⟨493, 100⟩ ⟨517, 100⟩).num *
        (dbLoF ⟨1, 5⟩ ⟨493, 100⟩ ⟨517, 100⟩).den <
      (dbLoF ⟨1, 5⟩ ⟨493, 100⟩ ⟨517, 100⟩).num *
        (daHiF ⟨1, 5⟩ ⟨493, 100⟩ ⟨517, 100⟩).den := by decide
  have hq_v0 : ((dbHiF ⟨1, 5⟩ ⟨493, 100⟩ ⟨517, 100⟩).mul ⟨4, 5⟩).num *
        ((daLoF ⟨1, 5⟩ ⟨493, 100⟩ ⟨517, 100⟩).mul ⟨483, 50⟩).den <
      ((daLoF ⟨1, 5⟩ ⟨493, 100⟩ ⟨517, 100⟩).mul ⟨483, 50⟩).num *
        ((dbHiF ⟨1, 5⟩ ⟨493, 100⟩ ⟨517, 100⟩).mul ⟨4, 5⟩).den := by decide
  have hr_cmp := PFrac.val_lt
    (daHiF_den_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (dbLoF_den_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hq_cmp
  have hr_v0 := PFrac.val_lt
    (PFrac.mul_den_pos (dbHiF_den_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num))
    (PFrac.mul_den_pos (daLoF_den_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)) hq_v0
  rw [PFrac.mul_val, PFrac.mul_val] at hr_v0
  have h45 : (⟨4, 5⟩ : PFrac).val = 1 - 1 / 5 := by simp only [PFrac.val]; norm_num
  have h483 : (⟨483, 50⟩ : PFrac).val = 2 * (493 / 100) - 1 / 5 := by
    simp only [PFrac.val]; norm_num
  rw [h45, h483] at hr_v0
  have hda_pos :
      0 ≤ ex3ConvDeriv (21 / 10) (17 / 10) 12 5 ((1 - 1 / 5 : ℝ) / t₁) ((1 / 5 : ℝ) / t₁) :=
    (ex3ConvDeriv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (div_pos (by norm_num) ht₁_pos) (div_pos (by norm_num) ht₁_pos)).le
  constructor
  · exact lt_of_le_of_lt hda.2 (lt_of_lt_of_le hr_cmp hdb.1)
  · calc ex3ConvDeriv 12 5 (21 / 10) (17 / 10) ((1 / 5 : ℝ) / t₁) ((1 - 1 / 5 : ℝ) / t₁) *
          (1 - 1 / 5 : ℝ)
        ≤ (dbHiF ⟨1, 5⟩ ⟨493, 100⟩ ⟨517, 100⟩).val * (1 - 1 / 5) :=
          mul_le_mul_of_nonneg_right hdb.2 (by norm_num)
      _ < (daLoF ⟨1, 5⟩ ⟨493, 100⟩ ⟨517, 100⟩).val * (2 * (493 / 100) - 1 / 5) := hr_v0
      _ ≤ ex3ConvDeriv (21 / 10) (17 / 10) 12 5 ((1 - 1 / 5 : ℝ) / t₁) ((1 / 5 : ℝ) / t₁) *
            (2 * t₁ - 1 / 5) :=
          mul_le_mul hda.1 (by linarith [ht₁.1]) (by norm_num) hda_pos

end CertifiedBounds

end Papers.arxiv_2405_00606
