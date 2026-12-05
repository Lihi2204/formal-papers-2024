module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyang Xun, David Zuckerman, "Near-Optimal
   Averaging Samplers and Matrix Samplers", arXiv:2411.10870, https://arxiv.org/abs/2411.10870.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10870.AlmostLWise
import CslibFrontier.Probability.BitString.Rademacher.Tail
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.SmallBias.AlmostIndependent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marcinkiewicz–Zygmund Inequality and Scalar Almost `ℓ`-wise Concentration

This module proves the scalar moment, concentration, and almost `ℓ`-wise averaging sampler results
of `arXiv:2411.10870`:

- `marcinkiewicz_zygmund` (`prop:MZ_inequality`, Ren–Liang 2001): Marcinkiewicz–Zygmund moment
  inequality for all real `p ≥ 2` with explicit constant `(3 √2)^p * p^(p/2)`.
- `k_wise_concentration` (`lem:k_wise_concentration`): concentration of `γ`-almost `ℓ`-wise
  independent sequences for any `t` functions `f₁, ..., fₜ : {0,1}^m → [0, 1]`.
- `general_ell_wise_sampler_explicit` and `general_ell_wise_sampler`
  (`lem:general_ell_wise_sampler`): strong averaging sampler on `BitString m` from almost `ℓ`-wise
  independence for any `2 ≤ s < 1 / δ`.
-/

public section

namespace Papers.arxiv_2411_10870

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators

/-! ### Marcinkiewicz–Zygmund Inequality (`prop:MZ_inequality`) -/

/-- Finite-range layer-cake identity: for `y ∈ [0, M]` and `p ≥ 1`,
`y ^ p = ∫ t in 0..M, if t ≤ y then p * t ^ (p - 1) else 0`. -/
private lemma rpow_eq_intervalIntegral_indicator {y M p : ℝ} (hy0 : 0 ≤ y) (hyM : y ≤ M)
    (hp : 1 ≤ p) :
    y ^ p = ∫ t in (0 : ℝ)..M, if t ≤ y then p * t ^ (p - 1) else 0 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ => p * t ^ (p - 1)) (Set.uIcc 0 y) := by
    refine ContinuousOn.mul continuousOn_const ?_
    exact (Real.continuous_rpow_const hp1).continuousOn
  have hderiv : ∀ t ∈ Set.uIoo (0 : ℝ) y,
      HasDerivAt (fun x : ℝ => x ^ p) (p * t ^ (p - 1)) t := by
    intro t ht
    rw [Set.uIoo_of_le hy0] at ht
    simpa [mul_comm] using Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.1.ne')
  have hcontF : ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc 0 y) :=
    (Real.continuous_rpow_const hp0.le).continuousOn
  have hftc : ∫ t in (0 : ℝ)..y, p * t ^ (p - 1) = y ^ p - (0 : ℝ) ^ p :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy0 hcontF
      (fun t ht => hderiv t (by rwa [Set.uIoo_of_le hy0])) hcont.intervalIntegrable
  rw [Real.zero_rpow hp0.ne', sub_zero] at hftc
  have hsplit :
      (∫ t in (0 : ℝ)..M, if t ≤ y then p * t ^ (p - 1) else 0) =
        (∫ t in (0 : ℝ)..y, if t ≤ y then p * t ^ (p - 1) else 0) +
          (∫ t in y..M, if t ≤ y then p * t ^ (p - 1) else 0) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · refine (hcont.intervalIntegrable).congr_ae ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hy0] at ht
      simp [ht.2]
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hyM] at ht
      simp [not_le.mpr ht.1]
  rw [hsplit]
  have hleft :
      (∫ t in (0 : ℝ)..y, if t ≤ y then p * t ^ (p - 1) else 0) =
        ∫ t in (0 : ℝ)..y, p * t ^ (p - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le hy0] at ht
    simp [ht.2]
  have hright :
      (∫ t in y..M, if t ≤ y then p * t ^ (p - 1) else 0) = 0 := by
    rw [← intervalIntegral.integral_zero (a := y) (b := M)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le hyM] at ht
    simp [not_le.mpr ht.1]
  rw [hleft, hright, add_zero, hftc]

/-- Elementary exponential-power bound: for `c > 0`, `a ≥ 0`, and `u ≥ 0`,
`u ^ a * exp (-c * u) ≤ (a / (c * exp 1)) ^ a` (with `0 ^ 0 = 1`). -/
private lemma rpow_mul_exp_neg_le {a c u : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hu : 0 ≤ u) :
    u ^ a * Real.exp (-(c * u)) ≤ (a / (c * Real.exp 1)) ^ a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.rpow_zero, Real.rpow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le hu])
  · rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [Real.zero_rpow ha_pos.ne', zero_mul]; positivity
    · have hx : c * u / a ≤ Real.exp (c * u / a - 1) := by
        linarith [Real.add_one_le_exp (c * u / a - 1)]
      have hx_pow : (c * u / a) ^ a ≤ (Real.exp (c * u / a - 1)) ^ a :=
        Real.rpow_le_rpow (by positivity) hx ha
      rw [← Real.exp_mul, show (c * u / a - 1) * a = c * u - a by field_simp [ha_pos.ne']] at hx_pow
      rw [Real.exp_sub] at hx_pow
      have hmul : (c * u / a) ^ a * Real.exp a ≤ Real.exp (c * u) :=
        (le_div_iff₀ (Real.exp_pos a)).mp hx_pow
      have hlhs : u ^ a * Real.exp (-(c * u)) * ((c / a) ^ a * Real.exp a) ≤ 1 := by
        have hrew : u ^ a * Real.exp (-(c * u)) * ((c / a) ^ a * Real.exp a) =
            ((c * u / a) ^ a * Real.exp a) * Real.exp (-(c * u)) := by
          rw [show c * u / a = (c / a) * u by ring, Real.mul_rpow (by positivity) hu]
          ring
        rw [hrew, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact hmul
      have hpos_fac : 0 < (c / a) ^ a * Real.exp a := by positivity
      have hinv : ((c / a) ^ a * Real.exp a)⁻¹ = (a / (c * Real.exp 1)) ^ a := by
        rw [mul_inv, ← Real.rpow_neg (by positivity), ← Real.exp_neg,
          show Real.exp (-a) = (Real.exp 1) ^ (-a) by rw [← Real.exp_mul, one_mul],
          ← Real.mul_rpow (by positivity) (Real.exp_pos 1).le,
          Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
        congr 1; field_simp [ha_pos.ne', hc.ne']
      calc u ^ a * Real.exp (-(c * u))
          = (u ^ a * Real.exp (-(c * u)) * ((c / a) ^ a * Real.exp a)) *
              ((c / a) ^ a * Real.exp a)⁻¹ := by field_simp [hpos_fac.ne']
        _ ≤ 1 * ((c / a) ^ a * Real.exp a)⁻¹ :=
            mul_le_mul_of_nonneg_right hlhs (inv_nonneg.mpr hpos_fac.le)
        _ = (a / (c * Real.exp 1)) ^ a := by rw [one_mul, hinv]

/-- **Khintchine inequality for Rademacher sums (`p ≥ 2`)**: for any weights `a : Fin n → ℝ`
and `p ≥ 2`, `𝔼_ε [|∑ i, a i * signVal (ε i)| ^ p] ≤
  (3 / 2) ^ p * (√2) ^ p * p ^ (p / 2) * (∑ a_i^2)^(p/2)`. -/
private lemma khintchine_rademacher {n : ℕ} (a : Fin n → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    (∑ ε : BitString n, |∑ i : Fin n, a i * signVal (ε i)| ^ p) / (2 : ℝ) ^ n ≤
      (3 * Real.sqrt 2 / 2) ^ p * p ^ (p / 2) * (∑ i : Fin n, a i ^ 2) ^ (p / 2) := by
  set V : ℝ := ∑ i : Fin n, a i ^ 2
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hV_nonneg with hV0 | hVpos
  · have ha0 : ∀ i : Fin n, a i = 0 := fun i => by
      have hsq : a i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (a j)).mp hV0.symm i (mem_univ i)
      exact sq_eq_zero_iff.mp hsq
    have hp0 : p ≠ 0 := by linarith
    simp only [ha0, zero_mul, sum_const_zero, abs_zero, Real.zero_rpow hp0, zero_div]
    positivity
  · set M : ℝ := ∑ i : Fin n, |a i|
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hbd (ε : BitString n) : |∑ i : Fin n, a i * signVal (ε i)| ≤ M := by
      calc |∑ i : Fin n, a i * signVal (ε i)|
          ≤ ∑ i : Fin n, |a i * signVal (ε i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, |a i| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul]; cases ε i <;> simp [signVal]
    -- Use finite-range layer-cake identity on `[0, M]` and sum over `ε`.
    have hlayer (ε : BitString n) :
        |∑ i : Fin n, a i * signVal (ε i)| ^ p =
          ∫ t in (0 : ℝ)..M, if t ≤ |∑ i : Fin n, a i * signVal (ε i)| then
            p * t ^ (p - 1) else 0 :=
      rpow_eq_intervalIntegral_indicator (abs_nonneg _) (hbd ε) (by linarith)
    have hint_ε (ε : BitString n) :
        IntervalIntegrable (fun t : ℝ =>
          if t ≤ |∑ i : Fin n, a i * signVal (ε i)| then p * t ^ (p - 1) else 0)
          MeasureTheory.volume 0 M := by
      have hy0 := abs_nonneg (∑ i : Fin n, a i * signVal (ε i))
      have hyM := hbd ε
      refine IntervalIntegrable.trans (b := |∑ i : Fin n, a i * signVal (ε i)|) ?_ ?_
      · have hcont_p : ContinuousOn (fun t : ℝ => p * t ^ (p - 1))
            (Set.uIcc 0 |∑ i : Fin n, a i * signVal (ε i)|) :=
          ContinuousOn.mul continuousOn_const
            (Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).continuousOn
        refine hcont_p.intervalIntegrable.congr_ae ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
        rw [Set.uIoc_of_le hy0] at ht; simp [ht.2]
      · refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
        rw [Set.uIoc_of_le hyM] at ht; simp [not_le.mpr ht.1]
    have hint_sum (s : Finset (BitString n)) :
        (∑ ε ∈ s, ∫ t in (0 : ℝ)..M,
            if t ≤ |∑ i : Fin n, a i * signVal (ε i)| then p * t ^ (p - 1) else 0) =
          ∫ t in (0 : ℝ)..M, ∑ ε ∈ s,
            if t ≤ |∑ i : Fin n, a i * signVal (ε i)| then p * t ^ (p - 1) else 0 := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons ε s hεs ih =>
        rw [Finset.sum_cons, ih]
        have hs_int : IntervalIntegrable (fun t : ℝ => ∑ ε' ∈ s,
            if t ≤ |∑ i : Fin n, a i * signVal (ε' i)| then p * t ^ (p - 1) else 0)
            MeasureTheory.volume 0 M := by
          convert IntervalIntegrable.sum s fun ε' _ => hint_ε ε' using 1
          ext t; simp [Finset.sum_apply]
        rw [← intervalIntegral.integral_add (hint_ε ε) hs_int]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [Finset.sum_cons]
    have hsum_int :
        (∑ ε : BitString n, |∑ i : Fin n, a i * signVal (ε i)| ^ p) / (2 : ℝ) ^ n =
          ∫ t in (0 : ℝ)..M,
            p * t ^ (p - 1) *
              (dens ({ε : BitString n | t ≤
                |∑ i : Fin n, a i * signVal (ε i)|} : Finset _) : ℝ) := by
      simp_rw [hlayer]
      rw [hint_sum univ, ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun t _ => ?_
      classical
      have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
        rw [BitString.card]; push_cast; rfl
      rw [dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, hcard,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_int]
    set q : ℝ := (p - 2) / 2
    have hq_nonneg : 0 ≤ q := by dsimp only [q]; linarith
    have hp_pos : 0 < p := by linarith
    set K : ℝ := (q / ((1 / 2 : ℝ) * Real.exp 1)) ^ q
    have hK_nonneg : 0 ≤ K := by positivity
    set C : ℝ := 2 * p * (2 * V) ^ q * K
    have hint_upper :
        IntervalIntegrable (fun t : ℝ => C * (t * Real.exp (-(t ^ 2 / (4 * V)))))
          MeasureTheory.volume 0 M :=
      (Continuous.intervalIntegrable (by fun_prop) 0 M)
    have hint_lhs :
        IntervalIntegrable (fun t : ℝ =>
          p * t ^ (p - 1) *
            (dens ({ε : BitString n | t ≤ |∑ i : Fin n, a i * signVal (ε i)|} : Finset _) : ℝ))
          MeasureTheory.volume 0 M := by
      have hrew :
          (fun t : ℝ => p * t ^ (p - 1) *
            (dens ({ε : BitString n | t ≤ |∑ i : Fin n, a i * signVal (ε i)|} : Finset _) : ℝ)) =
          (fun t : ℝ => (∑ ε : BitString n,
            if t ≤ |∑ i : Fin n, a i * signVal (ε i)| then p * t ^ (p -
              1) else 0) / (2 : ℝ) ^ n) := by
        ext t
        classical
        have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
          rw [BitString.card]; push_cast; rfl
        rw [dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, hcard,
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hrew]
      convert (IntervalIntegrable.sum univ fun ε _ => hint_ε ε).div_const ((2 : ℝ) ^ n) using 1
      ext t; simp [Finset.sum_apply]
    have hle_int :
        (∫ t in (0 : ℝ)..M, p * t ^ (p - 1) *
          (dens ({ε : BitString n | t ≤ |∑ i : Fin n, a i * signVal (ε i)|} : Finset _) : ℝ)) ≤
        ∫ t in (0 : ℝ)..M, C * (t * Real.exp (-(t ^ 2 / (4 * V)))) := by
      refine intervalIntegral.integral_mono_on hM_nonneg hint_lhs hint_upper fun t ht => ?_
      have ht0 : 0 ≤ t := ht.1
      have htail := dens_abs_sum_mul_signVal_ge_le a hVpos le_rfl ht0
      have h1 :
          p * t ^ (p - 1) *
            (dens ({ε : BitString n | t ≤ |∑ i : Fin n, a i * signVal (ε i)|} : Finset _) : ℝ) ≤
          p * t ^ (p - 1) * (2 * Real.exp (-(t ^ 2) / (2 * V))) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      refine h1.trans ?_
      have hpow_t : t ^ (p - 1) = t * (t ^ 2) ^ q := by
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · have hp1_ne : p - 1 ≠ 0 := by linarith
          rw [Real.zero_rpow hp1_ne, zero_mul]
        · rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0,
            show (2 : ℕ) * q = p - 2 by dsimp only [q]; push_cast; ring,
            ← Real.rpow_one_add' ht0 (by linarith : (1 : ℝ) + (p - 2) ≠ 0)]
          congr 1; ring
      have hexp_split :
          Real.exp (-(t ^ 2) / (2 * V)) =
            Real.exp (-((1 / 2 : ℝ) * (t ^ 2 / (2 * V)))) * Real.exp (-(t ^ 2 / (4 * V))) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmain : (t ^ 2 / (2 * V)) ^ q * Real.exp (-((1 / 2 : ℝ) * (t ^ 2 / (2 * V)))) ≤ K :=
        rpow_mul_exp_neg_le hq_nonneg (by norm_num : (0 : ℝ) < 1 / 2)
          (show 0 ≤ t ^ 2 / (2 * V) by positivity)
      have hscale :
          (t ^ 2) ^ q * Real.exp (-((1 / 2 : ℝ) * (t ^ 2 / (2 * V)))) ≤ (2 * V) ^ q * K := by
        have hrew : (t ^ 2) ^ q = (2 * V) ^ q * (t ^ 2 / (2 * V)) ^ q := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; field_simp [hVpos.ne']
        rw [hrew, mul_assoc]
        exact mul_le_mul_of_nonneg_left hmain (by positivity)
      rw [hpow_t, hexp_split]
      have hlhs_rew :
          p * (t * (t ^ 2) ^ q) * (2 * (Real.exp (-((1 / 2 : ℝ) * (t ^ 2 / (2 * V)))) *
              Real.exp (-(t ^ 2 / (4 * V))))) =
            2 * p * ((t ^ 2) ^ q * Real.exp (-((1 / 2 : ℝ) * (t ^ 2 / (2 * V))))) *
              (t * Real.exp (-(t ^ 2 / (4 * V)))) := by ring
      rw [hlhs_rew]
      dsimp only [C]
      have hfac : 0 ≤ t * Real.exp (-(t ^ 2 / (4 * V))) := by positivity
      calc 2 * p * ((t ^ 2) ^ q * Real.exp (-((1 / 2 : ℝ) * (t ^ 2 / (2 * V))))) *
              (t * Real.exp (-(t ^ 2 / (4 * V))))
          ≤ 2 * p * ((2 * V) ^ q * K) * (t * Real.exp (-(t ^ 2 / (4 * V)))) := by gcongr
        _ = 2 * p * (2 * V) ^ q * K * (t * Real.exp (-(t ^ 2 / (4 * V)))) := by ring
    -- Evaluate `∫_0^M t * exp(-t^2 / (4 V)) dt ≤ 2 V`.
    have heval :
        ∫ t in (0 : ℝ)..M, t * Real.exp (-(t ^ 2 / (4 * V))) ≤ 2 * V := by
      have hftc :
          ∫ t in (0 : ℝ)..M, t * Real.exp (-(t ^ 2 / (4 * V))) =
            (-(2 * V) * Real.exp (-(M ^ 2 / (4 * V)))) -
              (-(2 * V) * Real.exp (-((0 : ℝ) ^ 2 / (4 * V)))) := by
        have hcont_ev : Continuous (fun t : ℝ => t * Real.exp (-(t ^ 2 / (4 * V)))) := by fun_prop
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => -(2 * V) * Real.exp (-(t ^ 2 / (4 * V))))
          (fun t _ => ?_) (hcont_ev.intervalIntegrable 0 M)
        have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / (4 * V))) (-(2 * t / (4 * V))) t := by
          have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
            simpa using hasDerivAt_pow 2 t
          exact (hsq.div_const (4 * V)).neg
        have h3 := h1.exp.const_mul (-(2 * V))
        convert h3 using 1
        field_simp [hVpos.ne']
        ring
      rw [hftc]
      simp only [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
      have hpos_e : 0 < Real.exp (-(M ^ 2 / (4 * V))) := Real.exp_pos _
      nlinarith
    have htotal :
        ∫ t in (0 : ℝ)..M, C * (t * Real.exp (-(t ^ 2 / (4 * V)))) ≤ C * (2 * V) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left heval (by positivity)
    -- Show `C * (2 * V) = 2 * p * (2 V)^(p/2) * K ≤ (3 √2 / 2)^p * p^(p/2) * V^(p/2)`!
    refine (hle_int.trans htotal).trans ?_
    have hVpow : (2 * V) ^ q * (2 * V) = (2 * V) ^ (p / 2) := by
      rw [← Real.rpow_add_one (by positivity)]; congr 1; dsimp only [q]; ring
    have hC2V : C * (2 * V) = 2 * p * (2 * V) ^ (p / 2) * K := by
      dsimp only [C]
      calc 2 * p * (2 * V) ^ q * K * (2 * V)
          = 2 * p * ((2 * V) ^ q * (2 * V)) * K := by ring
        _ = 2 * p * (2 * V) ^ (p / 2) * K := by rw [hVpow]
    have hK_le : K ≤ (p / Real.exp 1) ^ q := by
      dsimp only [K]
      refine Real.rpow_le_rpow (by positivity) ?_ hq_nonneg
      have hq2 : q / ((1 / 2 : ℝ) * Real.exp 1) = (p - 2) / Real.exp 1 := by
        dsimp only [q]; field_simp [(Real.exp_pos 1).ne']
      rw [hq2]
      exact div_le_div_of_nonneg_right (by linarith) (Real.exp_pos 1).le
    have hpe_split : (p / Real.exp 1) ^ q = p ^ q * (Real.exp 1)⁻¹ ^ q := by
      rw [div_eq_mul_inv, Real.mul_rpow hp_pos.le (inv_nonneg.mpr (Real.exp_pos 1).le)]
    have hp_mul_pq : p * p ^ q = p ^ (p / 2) := by
      rw [mul_comm, ← Real.rpow_add_one hp_pos.ne']; congr 1; dsimp only [q]; ring
    have h32 : (3 * Real.sqrt 2 / 2) ^ p = (9 / 2 : ℝ) ^ (p / 2) := by
      have hsq : (3 * Real.sqrt 2 / 2) ^ (2 : ℝ) = 9 / 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num [div_pow, mul_pow]
      rw [← hsq, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have h2e_le : (2 * (Real.exp 1)⁻¹) ^ q ≤ (9 / 2 : ℝ) ^ q := by
      refine Real.rpow_le_rpow (by positivity) ?_ hq_nonneg
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hinv : (Real.exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ he1
      linarith
    have h2pow : (2 : ℝ) ^ (p / 2) = 2 * (2 : ℝ) ^ q := by
      rw [mul_comm, ← Real.rpow_add_one two_pos.ne']; congr 1; dsimp only [q]; ring
    have h92pow : (9 / 2 : ℝ) ^ (p / 2) = (9 / 2 : ℝ) * (9 / 2 : ℝ) ^ q := by
      rw [mul_comm, ← Real.rpow_add_one (by norm_num)]; congr 1; dsimp only [q]; ring
    rw [hC2V, h32, Real.mul_rpow zero_le_two hVpos.le]
    calc 2 * p * ((2 : ℝ) ^ (p / 2) * V ^ (p / 2)) * K
        ≤ 2 * p * ((2 : ℝ) ^ (p / 2) * V ^ (p / 2)) * (p ^ q * (Real.exp 1)⁻¹ ^ q) := by
          rw [← hpe_split]; gcongr
      _ = (4 * (2 * (Real.exp 1)⁻¹) ^ q) * (p * p ^ q) * V ^ (p / 2) := by
          rw [h2pow, Real.mul_rpow zero_le_two (inv_nonneg.mpr (Real.exp_pos 1).le)]
          ring
      _ ≤ (9 / 2 : ℝ) * (9 / 2 : ℝ) ^ q * p ^ (p / 2) * V ^ (p / 2) := by
          rw [hp_mul_pq]
          have h4 : 4 * (2 * (Real.exp 1)⁻¹) ^ q ≤ (9 / 2 : ℝ) * (9 / 2 : ℝ) ^ q := by
            have : (0 : ℝ) ≤ (2 * (Real.exp 1)⁻¹) ^ q := by positivity
            linarith
          gcongr
      _ = (9 / 2 : ℝ) ^ (p / 2) * p ^ (p / 2) * V ^ (p / 2) := by rw [← h92pow]

/-- Power-mean / Hölder inequality: for `p ≥ 2` and `u : Fin n → ℝ`,
`(∑ i, u i ^ 2) ^ (p / 2) ≤ (n : ℝ) ^ (p / 2 - 1) * ∑ i, |u i| ^ p`. -/
private lemma sum_sq_rpow_le {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    (∑ i : Fin n, u i ^ 2) ^ (p / 2) ≤ (n : ℝ) ^ (p / 2 - 1) * ∑ i : Fin n, |u i| ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr : 1 ≤ p / 2 := by linarith
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ (p / 2)) :=
    convexOn_rpow hr
  have hjensen := hconv.map_sum_le (t := (univ : Finset (Fin n)))
    (w := fun _ => (n : ℝ)⁻¹) (p := fun i => u i ^ 2)
    (fun _ _ => by positivity)
    (by simp [hn_pos.ne'])
    (fun i _ => sq_nonneg (u i))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hterm (i : Fin n) : (u i ^ 2) ^ (p / 2) = |u i| ^ p := by
    rw [← sq_abs (u i), ← Real.rpow_natCast |u i| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  simp_rw [hterm] at hjensen
  rw [Real.mul_rpow (inv_nonneg.mpr hn_pos.le)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen (show 0 ≤ (n : ℝ) ^ (p / 2) by positivity)
  rw [← mul_assoc, ← Real.mul_rpow hn_pos.le (inv_nonneg.mpr hn_pos.le),
    mul_inv_cancel₀ hn_pos.ne', Real.one_rpow, one_mul] at hmul
  refine hmul.trans_eq ?_
  rw [← mul_assoc, mul_comm ((n : ℝ) ^ (p / 2)) (n : ℝ)⁻¹, ← div_eq_inv_mul,
    ← Real.rpow_sub_one hn_pos.ne']

/-- **Marcinkiewicz–Zygmund Inequality (`prop:MZ_inequality`, Ren–Liang 2001)**:
for independent mean-zero real random variables `X_i` on a finite product space `Fin n → α`
(with product probability measure `PMF.pi μ`) and any real `p ≥ 2`,
`𝔼 [|∑ i, X i (ω i)| ^ p] ≤ (3 √2) ^ p * p ^ (p / 2) * n ^ (p / 2 - 1) * ∑ i, 𝔼 [|X i| ^ p]`. -/
theorem marcinkiewicz_zygmund {n : ℕ} (hn : 1 ≤ n) {α : Type*} [Fintype α]
    (μ : Fin n → PMF α) (X : Fin n → α → ℝ)
    (hmean : ∀ i : Fin n, ∑ a : α, (μ i a).toReal * X i a = 0)
    {p : ℝ} (hp : 2 ≤ p) :
    ∑ ω : Fin n → α, (∏ i : Fin n, (μ i (ω i)).toReal) * |∑ i : Fin n, X i (ω i)| ^ p ≤
      (3 * Real.sqrt 2) ^ p * p ^ (p / 2) * (n : ℝ) ^ (p / 2 - 1) *
        ∑ i : Fin n, ∑ a : α, (μ i a).toReal * |X i a| ^ p := by
  have hp1 : 1 ≤ p := by linarith
  have hprod_nonneg (ω : Fin n → α) : 0 ≤ ∏ i : Fin n, (μ i (ω i)).toReal :=
    Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg
  have hprod_sum : ∑ ω : Fin n → α, ∏ i : Fin n, (μ i (ω i)).toReal = 1 := by
    rw [← Fintype.prod_sum (fun i a => (μ i a).toReal)]
    refine Finset.prod_eq_one fun i _ => ?_
    exact sum_toReal (μ i)
  -- Step 1 (Symmetrization via Jensen):
  -- For fixed `ω`, `∑_{ω'} w(ω') * (∑_i (X i (ω i) - X i (ω' i))) = ∑_i X i (ω i)`.
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => |x| ^ p) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have htri : |a * x + b * y| ≤ a * |x| + b * |y| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hmono : |a * x + b * y| ^ p ≤ (a * |x| + b * |y|) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) htri (by linarith)
    exact hmono.trans ((convexOn_rpow hp1).2 (abs_nonneg x) (abs_nonneg y) ha hb hab)
  have hsymm_jensen (ω : Fin n → α) :
      |∑ i : Fin n, X i (ω i)| ^ p ≤
        ∑ ω' : Fin n → α, (∏ i : Fin n, (μ i (ω' i)).toReal) *
          |∑ i : Fin n, (X i (ω i) - X i (ω' i))| ^ p := by
    have hcenter :
        ∑ ω' : Fin n → α, (∏ i : Fin n, (μ i (ω' i)).toReal) *
            (∑ i : Fin n, (X i (ω i) - X i (ω' i))) =
          ∑ i : Fin n, X i (ω i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprod_sum, one_mul]
      have hmarg :
          ∑ ω' : Fin n → α, (∏ j : Fin n, (μ j (ω' j)).toReal) * X i (ω' i) =
            ∑ a : α, (μ i a).toReal * X i a := by
        have hfac (ω' : Fin n → α) :
            (∏ j : Fin n, (μ j (ω' j)).toReal) * X i (ω' i) =
              ∏ j : Fin n, (if j = i then (μ j (ω' j)).toReal * X j (ω' j)
                else (μ j (ω' j)).toReal) := by
          conv_lhs => rw [← Finset.mul_prod_erase univ (fun j => (μ j (ω' j)).toReal) (mem_univ i)]
          conv_rhs => rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
          simp only [↓reduceIte]
          have hrest :
              ∏ j ∈ univ.erase i, (μ j (ω' j)).toReal =
                ∏ j ∈ univ.erase i, (if j = i then (μ j (ω' j)).toReal * X j (ω' j)
                  else (μ j (ω' j)).toReal) :=
            Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
          rw [hrest]; ring
        simp_rw [hfac]
        rw [← Fintype.prod_sum (fun j a => if j = i then (μ j a).toReal * X j a
          else (μ j a).toReal)]
        rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
        have hrest :
            ∏ j ∈ univ.erase i, ∑ a : α, (if j = i then (μ j a).toReal * X j a
              else (μ j a).toReal) = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
          exact sum_toReal (μ j)
        rw [hrest, mul_one]
        simp
      rw [hmarg, hmean i, sub_zero]
    rw [← hcenter]
    simpa [smul_eq_mul] using hconv.map_sum_le (t := (univ : Finset (Fin n → α)))
      (w := fun ω' => ∏ i : Fin n, (μ i (ω' i)).toReal)
      (p := fun ω' => ∑ i : Fin n, (X i (ω i) - X i (ω' i)))
      (fun ω' _ => hprod_nonneg ω') hprod_sum (fun _ _ => Set.mem_univ _)
  -- Step 2 (Rademacher sign symmetry): for each `ε : BitString n`, swapping coordinates with
  -- `ε i = true` preserves the product weight of `(ω, ω')` and negates `X i (ω i) - X i (ω' i)`.
  have hsign_eq (ε : BitString n) :
      ∑ ω : Fin n → α, ∑ ω' : Fin n → α,
          (∏ i : Fin n, (μ i (ω i)).toReal) * (∏ i : Fin n, (μ i (ω' i)).toReal) *
            |∑ i : Fin n, (X i (ω i) - X i (ω' i))| ^ p =
        ∑ ω : Fin n → α, ∑ ω' : Fin n → α,
          (∏ i : Fin n, (μ i (ω i)).toReal) * (∏ i : Fin n, (μ i (ω' i)).toReal) *
            |∑ i : Fin n, (X i (ω i) - X i (ω' i)) * signVal (ε i)| ^ p := by
    let sw : (Fin n → α) × (Fin n → α) ≃ (Fin n → α) × (Fin n → α) :=
      { toFun := fun q =>
          (fun i => if ε i then q.2 i else q.1 i,
           fun i => if ε i then q.1 i else q.2 i)
        invFun := fun q =>
          (fun i => if ε i then q.2 i else q.1 i,
           fun i => if ε i then q.1 i else q.2 i)
        left_inv := fun ⟨ω, ω'⟩ => by ext i <;> (dsimp only; cases ε i <;> rfl)
        right_inv := fun ⟨ω, ω'⟩ => by ext i <;> (dsimp only; cases ε i <;> rfl) }
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Finset.sum_equiv sw (by simp) fun ⟨ω, ω'⟩ _ => ?_
    have hwt :
        (∏ i : Fin n, (μ i (ω i)).toReal) * (∏ i : Fin n, (μ i (ω' i)).toReal) =
          (∏ i : Fin n, (μ i (if ε i then ω' i else ω i)).toReal) *
            (∏ i : Fin n, (μ i (if ε i then ω i else ω' i)).toReal) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases ε i <;> simp [mul_comm]
    have hdiff (i : Fin n) :
        X i (ω i) - X i (ω' i) =
          (X i (if ε i then ω' i else ω i) - X i (if ε i then ω i else ω' i)) * signVal (ε i) := by
      cases ε i <;> simp [signVal]
    dsimp only [sw]
    rw [hwt]
    congr 2
    exact congrArg abs (Finset.sum_congr rfl fun i _ => hdiff i)
  -- Step 3: Average over `ε : BitString n`, apply `khintchine_rademacher`, then `sum_sq_rpow_le`!
  have hstep1 :
      ∑ ω : Fin n → α, (∏ i : Fin n, (μ i (ω i)).toReal) * |∑ i : Fin n, X i (ω i)| ^ p ≤
        ∑ ω : Fin n → α, ∑ ω' : Fin n → α,
          (∏ i : Fin n, (μ i (ω i)).toReal) * (∏ i : Fin n, (μ i (ω' i)).toReal) *
            ((∑ ε : BitString n, |∑ i : Fin n, (X i (ω i) - X i (ω' i)) * signVal (ε i)| ^ p) /
              (2 : ℝ) ^ n) := by
    calc ∑ ω : Fin n → α, (∏ i : Fin n, (μ i (ω i)).toReal) * |∑ i : Fin n, X i (ω i)| ^ p
        ≤ ∑ ω : Fin n → α, (∏ i : Fin n, (μ i (ω i)).toReal) *
            ∑ ω' : Fin n → α, (∏ i : Fin n, (μ i (ω' i)).toReal) *
              |∑ i : Fin n, (X i (ω i) - X i (ω' i))| ^ p :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (hsymm_jensen ω) (hprod_nonneg ω)
      _ = ∑ ω : Fin n → α, ∑ ω' : Fin n → α,
            (∏ i : Fin n, (μ i (ω i)).toReal) * (∏ i : Fin n, (μ i (ω' i)).toReal) *
              |∑ i : Fin n, (X i (ω i) - X i (ω' i))| ^ p := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω' _ => by ring
      _ = (∑ ε : BitString n, ∑ ω : Fin n → α, ∑ ω' : Fin n → α,
            (∏ i : Fin n, (μ i (ω i)).toReal) * (∏ i : Fin n, (μ i (ω' i)).toReal) *
              |∑ i : Fin n, (X i (ω i) - X i (ω' i)) * signVal (ε i)| ^ p) / (2 : ℝ) ^ n := by
          simp_rw [← hsign_eq]
          rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
          push_cast
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2n]
      _ = _ := by
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_comm (s := (univ : Finset (BitString n)))]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun ω' _ => ?_
          rw [← Finset.mul_sum, mul_div_assoc]
  -- Step 4: Bound `|X i (ω i) - X i (ω' i)|^p ≤ 2^(p - 1) * (|X i (ω i)|^p + |X i (ω' i)|^p)`.
  have hsub_pow (u v : ℝ) : |u - v| ^ p ≤ 2 ^ (p - 1) * (|u| ^ p + |v| ^ p) := by
    have htri : |u - v| / 2 ≤ (|u| + |v|) / 2 := by
      have := abs_sub u v; linarith
    have hj := (convexOn_rpow hp1).2 (abs_nonneg u) (abs_nonneg v)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hj
    have h1 : (|u - v| / 2) ^ p ≤ (1 / 2) * |u| ^ p + (1 / 2) * |v| ^ p :=
      (Real.rpow_le_rpow (by positivity)
        (show |u - v| / 2 ≤ 1 / 2 * |u| + 1 / 2 * |v| by linarith) (by linarith)).trans hj
    rw [Real.div_rpow (abs_nonneg _) zero_le_two] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 : ℝ) ^ p by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    refine hmul.trans_eq ?_
    have h2p : (2 : ℝ) ^ p * (1 / 2) = (2 : ℝ) ^ (p - 1) := by
      rw [← div_eq_mul_one_div, ← Real.rpow_sub_one two_pos.ne']
    rw [mul_add, ← mul_assoc, ← mul_assoc, h2p, ← mul_add]
  -- Combine Steps 1, 2, 3, 4!
  refine hstep1.trans ?_
  calc ∑ ω : Fin n → α, ∑ ω' : Fin n → α,
          (∏ i : Fin n, (μ i (ω i)).toReal) * (∏ i : Fin n, (μ i (ω' i)).toReal) *
            ((∑ ε : BitString n, |∑ i : Fin n, (X i (ω i) - X i (ω' i)) * signVal (ε i)| ^ p) /
              (2 : ℝ) ^ n)
      ≤ ∑ ω : Fin n → α, ∑ ω' : Fin n → α,
          (∏ i : Fin n, (μ i (ω i)).toReal) * (∏ i : Fin n, (μ i (ω' i)).toReal) *
            ((3 * Real.sqrt 2 / 2) ^ p * p ^ (p / 2) *
              ((n : ℝ) ^ (p / 2 - 1) *
                ∑ i : Fin n, |X i (ω i) - X i (ω' i)| ^ p)) := by
        refine Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun ω' _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hprod_nonneg ω) (hprod_nonneg ω'))
        exact (khintchine_rademacher (fun i => X i (ω i) - X i (ω' i)) hp).trans
          (mul_le_mul_of_nonneg_left (sum_sq_rpow_le hn _ hp) (by positivity))
    _ ≤ ∑ ω : Fin n → α, ∑ ω' : Fin n → α,
          (∏ i : Fin n, (μ i (ω i)).toReal) * (∏ i : Fin n, (μ i (ω' i)).toReal) *
            ((3 * Real.sqrt 2 / 2) ^ p * p ^ (p / 2) * (n : ℝ) ^ (p / 2 - 1) *
              2 ^ (p - 1) * ∑ i : Fin n, (|X i (ω i)| ^ p + |X i (ω' i)| ^ p)) := by
        refine Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun ω' _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hprod_nonneg ω) (hprod_nonneg ω'))
        have hsum_le :
            ∑ i : Fin n, |X i (ω i) - X i (ω' i)| ^ p ≤
              2 ^ (p - 1) * ∑ i : Fin n, (|X i (ω i)| ^ p + |X i (ω' i)| ^ p) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => hsub_pow _ _
        have hc : 0 ≤ (3 * Real.sqrt 2 / 2) ^ p * p ^ (p / 2) * (n : ℝ) ^ (p / 2 - 1) := by
          positivity
        calc (3 * Real.sqrt 2 / 2) ^ p * p ^ (p / 2) *
              ((n : ℝ) ^ (p / 2 - 1) * ∑ i : Fin n, |X i (ω i) - X i (ω' i)| ^ p)
            = ((3 * Real.sqrt 2 / 2) ^ p * p ^ (p / 2) * (n : ℝ) ^ (p / 2 - 1)) *
                ∑ i : Fin n, |X i (ω i) - X i (ω' i)| ^ p := by ring
          _ ≤ ((3 * Real.sqrt 2 / 2) ^ p * p ^ (p / 2) * (n : ℝ) ^ (p / 2 - 1)) *
                (2 ^ (p - 1) * ∑ i : Fin n, (|X i (ω i)| ^ p + |X i (ω' i)| ^ p)) :=
              mul_le_mul_of_nonneg_left hsum_le hc
          _ = _ := by ring
    _ = (3 * Real.sqrt 2) ^ p * p ^ (p / 2) * (n : ℝ) ^ (p / 2 - 1) *
          ∑ i : Fin n, ∑ a : α, (μ i a).toReal * |X i a| ^ p := by
        have hmarg_abs (i : Fin n) :
            ∑ ω : Fin n → α, (∏ j : Fin n, (μ j (ω j)).toReal) * |X i (ω i)| ^ p =
              ∑ a : α, (μ i a).toReal * |X i a| ^ p := by
          have hfac (ω : Fin n → α) :
              (∏ j : Fin n, (μ j (ω j)).toReal) * |X i (ω i)| ^ p =
                ∏ j : Fin n, (if j = i then (μ j (ω j)).toReal * |X j (ω j)| ^ p
                  else (μ j (ω j)).toReal) := by
            conv_lhs => rw [← Finset.mul_prod_erase univ (fun j => (μ j (ω j)).toReal) (mem_univ i)]
            conv_rhs => rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
            simp only [↓reduceIte]
            have hrest :
                ∏ j ∈ univ.erase i, (μ j (ω j)).toReal =
                  ∏ j ∈ univ.erase i, (if j = i then (μ j (ω j)).toReal * |X j (ω j)| ^ p
                    else (μ j (ω j)).toReal) :=
              Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
            rw [hrest]; ring
          simp_rw [hfac]
          rw [← Fintype.prod_sum (fun j a => if j = i then (μ j a).toReal * |X j a| ^ p
            else (μ j a).toReal)]
          rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
          have hrest :
              ∏ j ∈ univ.erase i, ∑ a : α, (if j = i then (μ j a).toReal * |X j a| ^ p
                else (μ j a).toReal) = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
            exact sum_toReal (μ j)
          rw [hrest, mul_one]; simp
        have hdouble :
            ∑ ω : Fin n → α, ∑ ω' : Fin n → α,
              (∏ i : Fin n, (μ i (ω i)).toReal) * (∏ i : Fin n, (μ i (ω' i)).toReal) *
                ∑ i : Fin n, (|X i (ω i)| ^ p + |X i (ω' i)| ^ p) =
            2 * ∑ i : Fin n, ∑ a : α, (μ i a).toReal * |X i a| ^ p := by
          have hsplit (ω ω' : Fin n → α) :
              (∏ i : Fin n, (μ i (ω i)).toReal) * (∏ i : Fin n, (μ i (ω' i)).toReal) *
                ∑ i : Fin n, (|X i (ω i)| ^ p + |X i (ω' i)| ^ p) =
              (∏ i : Fin n, (μ i (ω' i)).toReal) *
                ((∏ i : Fin n, (μ i (ω i)).toReal) * ∑ i : Fin n, |X i (ω i)| ^ p) +
              (∏ i : Fin n, (μ i (ω i)).toReal) *
                ((∏ i : Fin n, (μ i (ω' i)).toReal) * ∑ i : Fin n, |X i (ω' i)| ^ p) := by
            rw [Finset.sum_add_distrib]; ring
          simp_rw [hsplit, Finset.sum_add_distrib]
          have hpart1 :
              ∑ ω : Fin n → α, ∑ ω' : Fin n → α, (∏ i : Fin n, (μ i (ω' i)).toReal) *
                  ((∏ i : Fin n, (μ i (ω i)).toReal) * ∑ i : Fin n, |X i (ω i)| ^ p) =
                ∑ ω : Fin n → α, (∏ i : Fin n, (μ i (ω i)).toReal) * ∑ i : Fin n,
                  |X i (ω i)| ^ p := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [← Finset.sum_mul, hprod_sum, one_mul]
          have hpart2 :
              ∑ ω : Fin n → α, ∑ ω' : Fin n → α, (∏ i : Fin n, (μ i (ω i)).toReal) *
                  ((∏ i : Fin n, (μ i (ω' i)).toReal) * ∑ i : Fin n, |X i (ω' i)| ^ p) =
                ∑ ω' : Fin n →
                  α, (∏ i : Fin n, (μ i (ω' i)).toReal) * ∑ i : Fin n, |X i (ω' i)| ^ p := by
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul, hprod_sum, one_mul]
          rw [hpart1, hpart2]
          have hsingle :
              ∑ ω : Fin n → α, (∏ j : Fin n, (μ j (ω j)).toReal) * ∑ i : Fin n, |X i (ω i)| ^ p =
                ∑ i : Fin n, ∑ a : α, (μ i a).toReal * |X i a| ^ p := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => hmarg_abs i
          rw [hsingle]; ring
        have hpull :
            ∑ ω : Fin n → α, ∑ ω' : Fin n → α,
              (∏ i : Fin n, (μ i (ω i)).toReal) * (∏ i : Fin n, (μ i (ω' i)).toReal) *
                ((3 * Real.sqrt 2 / 2) ^ p * p ^ (p / 2) * (n : ℝ) ^ (p / 2 - 1) *
                  2 ^ (p - 1) * ∑ i : Fin n, (|X i (ω i)| ^ p + |X i (ω' i)| ^ p)) =
            ((3 * Real.sqrt 2 / 2) ^ p * p ^ (p / 2) * (n : ℝ) ^ (p / 2 - 1) * 2 ^ (p - 1)) *
              (2 * ∑ i : Fin n, ∑ a : α, (μ i a).toReal * |X i a| ^ p) := by
          rw [← hdouble, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω' _ => by ring
        rw [hpull]
        have hconst : (3 * Real.sqrt 2 / 2) ^ p * (2 : ℝ) ^ (p - 1) * 2 =
          (3 * Real.sqrt 2) ^ p := by
          rw [Real.div_rpow (by positivity) zero_le_two, mul_assoc,
            ← Real.rpow_add_one two_pos.ne', sub_add_cancel, div_mul_cancel₀ _ (by positivity)]
        calc (3 * Real.sqrt 2 / 2) ^ p * p ^ (p / 2) * (n : ℝ) ^ (p / 2 - 1) * (2 : ℝ) ^ (p - 1) *
              (2 * ∑ i : Fin n, ∑ a : α, (μ i a).toReal * |X i a| ^ p)
            = ((3 * Real.sqrt 2 / 2) ^ p * (2 : ℝ) ^ (p - 1) * 2) * p ^ (p / 2) *
                (n : ℝ) ^ (p / 2 - 1) * ∑ i : Fin n, ∑ a : α, (μ i a).toReal * |X i a| ^ p := by
              ring
          _ = _ := by rw [hconst]

/-! ### Scalar Almost `ℓ`-wise Concentration (`lem:k_wise_concentration`) -/

/-- **Unit-span product lemma**: for `a_j ∈ [0, 1]` and `x_j, y_j ∈ [-a_j, 1 - a_j]`, the
difference of products `∏ j, x j - ∏ j, y j` is at most `1`. -/
private lemma prod_sub_prod_le_one {ι : Type*} (s : Finset ι) (a x y : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1)
    (hx : ∀ i ∈ s, -a i ≤ x i ∧ x i ≤ 1 - a i)
    (hy : ∀ i ∈ s, -a i ≤ y i ∧ y i ≤ 1 - a i) :
    (∏ i ∈ s, x i) - (∏ i ∈ s, y i) ≤ 1 := by
  -- Prove simultaneously by induction on `s` that `M_+(s) + M_-(s) ≤ 1`,
  -- where `x_i ∈ [-a_i, 1 - a_i]` implies `∏ x_i ∈ [-M_-(s), M_+(s)]` with
  -- `M_+(s) + M_-(s) = ∏_{i ∈ s} ((1 - a_i) + a_i) = 1`!
  suffices h : ∃ p m : ℝ, 0 ≤ p ∧ 0 ≤ m ∧ p + m ≤ 1 ∧
      (∀ z : ι → ℝ, (∀ i ∈ s, -a i ≤ z i ∧ z i ≤ 1 - a i) →
        -m ≤ ∏ i ∈ s, z i ∧ ∏ i ∈ s, z i ≤ p) by
    obtain ⟨p, m, _, _, hpm, hbd⟩ := h
    have hx' := hbd x hx
    have hy' := hbd y hy
    linarith
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, fun _ _ => by simp⟩
  | @insert j s hj ih =>
    obtain ⟨p, m, hp, hm, hpm, hbd⟩ := ih
      (fun i hi => ha i (mem_insert_of_mem hi))
      (fun i hi => hx i (mem_insert_of_mem hi))
      (fun i hi => hy i (mem_insert_of_mem hi))
    have haj := ha j (mem_insert_self j s)
    let p' := max ((1 - a j) * p) (a j * m)
    let m' := max ((1 - a j) * m) (a j * p)
    refine ⟨p', m', ?_, ?_, ?_, ?_⟩
    · exact le_max_of_le_left (mul_nonneg (by linarith) hp)
    · exact le_max_of_le_left (mul_nonneg (by linarith) hm)
    · -- `p' + m' ≤ (1 - a j) * (p + m) + a j * (p + m) = p + m ≤ 1`!
      -- Wait: `max(A, B) + max(C, D) = max(A+C, A+D, B+C, B+D)`!
      -- Check all 4 pairs:
      -- (1-a)p + (1-a)m = (1-a)(p+m) ≤ 1-a ≤ 1;
      -- a m + a p = a(p+m) ≤ a ≤ 1;
      -- (1-a)p + a p = p ≤ p + m ≤ 1;
      -- a m + (1-a)m = m ≤ p + m ≤ 1!!
      -- EVERY SINGLE ONE OF THE 4 PAIRS IS `≤ 1`!!
      dsimp only [p', m']
      rcases le_total ((1 - a j) * p) (a j * m) with h1 | h1 <;>
        rcases le_total ((1 - a j) * m) (a j * p) with h2 | h2 <;>
        simp only [max_eq_right, max_eq_left, h1, h2] <;> nlinarith
    · intro z hz
      rw [Finset.prod_insert hj]
      have hzj := hz j (mem_insert_self j s)
      have hzs := hbd z (fun i hi => hz i (mem_insert_of_mem hi))
      set P := ∏ i ∈ s, z i
      rcases le_total 0 (z j) with hzp | hzn
      · constructor
        · have h1 : -((1 - a j) * m) ≤ z j * P := by nlinarith
          have h2 : (1 - a j) * m ≤ m' := le_max_left _ _
          linarith
        · have h1 : z j * P ≤ (1 - a j) * p := by nlinarith
          have h2 : (1 - a j) * p ≤ p' := le_max_left _ _
          linarith
      · constructor
        · have h1 : -(a j * p) ≤ z j * P := by nlinarith
          have h2 : a j * p ≤ m' := le_max_right _ _
          linarith
        · have h1 : z j * P ≤ a j * m := by nlinarith
          have h2 : a j * m ≤ p' := le_max_right _ _
          linarith

/-- **Scalar Almost `ℓ`-wise Concentration (`lem:k_wise_concentration`)**: for any `γ`-almost
`ℓ`-wise independent distribution `D` on `(BitString m)^t` with positive even `ℓ` and `t ≥ 1`,
and any functions `f₁, ..., fₜ : BitString m → [0, 1]`,
`Pr_D [|avg (f_i(Z_i) - E f_i)| ≤ ε] ≥ 1 - (25 * ℓ / (ε² * t))^(ℓ / 2) - γ / ε^ℓ`. -/
theorem k_wise_concentration {m t ℓ : ℕ} (ht : 1 ≤ t) (hℓ_pos : 2 ≤ ℓ) (hℓ_even : Even ℓ)
    {γ ε : ℝ} (hε : 0 < ε) {D : PMF (Fin t → BitString m)}
    (hD : IsAlmostLWiseIndependent ℓ γ D)
    (f : Fin t → BitString m → ℝ) (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) :
    1 - (25 * (ℓ : ℝ) / (ε ^ 2 * (t : ℝ))) ^ (ℓ / 2) - γ / ε ^ ℓ ≤
      (D.toOuterMeasure {z | |avgReal (fun i => f i (z i) - expectUniform (f i))| ≤ ε}).toReal := by
  classical
  obtain ⟨h, rfl⟩ := hℓ_even
  have hh_pos : 1 ≤ h := by omega
  have hhalf : (h + h) / 2 = h := by omega
  rw [hhalf]
  let W : Fin t → BitString m → ℝ := fun i x => f i x - expectUniform (f i)
  let U : PMF (Fin t → BitString m) := PMF.uniformOfFintype (Fin t → BitString m)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  -- Step 1: Compare `𝔼_D [(∑ W_i(z_i))^(2h)]` with `𝔼_U [(∑ W_i(u_i))^(2h)]` via unit-span lemma.
  have hmom_diff :
      ∑ z : Fin t → BitString m, (D z).toReal * (∑ i : Fin t, W i (z i)) ^ (h + h) ≤
        (∑ u : Fin t → BitString m, (U u).toReal * (∑ i : Fin t, W i (u i)) ^ (h + h)) +
          γ * (t : ℝ) ^ (h + h) := by
    have hexpand (z : Fin t → BitString m) :
        (∑ i : Fin t, W i (z i)) ^ (h + h) =
          ∑ v : Fin (h + h) → Fin t, ∏ r : Fin (h + h), W (v r) (z (v r)) := by
      simpa using Fintype.sum_pow (fun i : Fin t => W i (z i)) (h + h)
    simp_rw [hexpand, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    have htuple (v : Fin (h + h) → Fin t) :
        (∑ z : Fin t → BitString m, (D z).toReal * ∏ r : Fin (h + h), W (v r) (z (v r))) -
            (∑ u : Fin t → BitString m, (U u).toReal * ∏ r : Fin (h + h), W (v r) (u (v r))) ≤
          γ := by
      let S : Finset (Fin t) := univ.image v
      have hS_le : #S ≤ h + h := by
        calc #S ≤ #(univ : Finset (Fin (h + h))) := Finset.card_image_le
          _ = h + h := by simp
      let g : (S → BitString m) → ℝ :=
        fun w => ∏ r : Fin (h + h), W (v r) (w ⟨v r, mem_image_of_mem v (mem_univ r)⟩)
      have hpush (P : PMF (Fin t → BitString m)) :
          ∑ z : Fin t → BitString m, (P z).toReal * ∏ r : Fin (h + h), W (v r) (z (v r)) =
            ∑ w : S → BitString m, ((P.map S.restrict) w).toReal * g w := by
        have h1 (w : S → BitString m) :
            ((P.map S.restrict) w).toReal =
              ∑ z ∈ univ.filter (fun z : Fin t →
                BitString m => S.restrict z = w), (P z).toReal := by
          rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hzw : S.restrict z = w
          · simp [hzw]
          · simp [hzw, Ne.symm hzw]
        simp_rw [h1, Finset.sum_mul]
        rw [← Finset.sum_fiberwise_of_maps_to (g := S.restrict)
          (t := (univ : Finset (S → BitString m))) (fun _ _ => mem_univ _)]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z hz => ?_
        have hzw : S.restrict z = w := (mem_filter.mp hz).2
        congr 1
        dsimp only [g]
        refine Finset.prod_congr rfl fun r _ => ?_
        have := congrFun hzw ⟨v r, mem_image_of_mem v (mem_univ r)⟩
        simpa [Finset.restrict] using congrArg (W (v r)) this
      rw [hpush D, hpush U]
      have hU_map : U.map S.restrict = PMF.uniformOfFintype (S → BitString m) :=
        uniformOfFintype_pi_map_restrict S
      rw [hU_map]
      -- By `prod_sub_prod_le_one`, `g w₁ - g w₂ ≤ 1` for all `w₁, w₂`!
      have hspan (w₁ w₂ : S → BitString m) : g w₁ - g w₂ ≤ 1 := by
        refine prod_sub_prod_le_one univ (fun r => expectUniform (f (v r)))
          (fun r => W (v r) (w₁ ⟨v r, mem_image_of_mem v (mem_univ r)⟩))
          (fun r => W (v r) (w₂ ⟨v r, mem_image_of_mem v (mem_univ r)⟩))
          (fun r _ => expectUniform_mem_unit (hf (v r)))
          (fun r _ => by
            have := hf (v r) (w₁ ⟨v r, mem_image_of_mem v (mem_univ r)⟩)
            dsimp only [W]; constructor <;> linarith)
          (fun r _ => by
            have := hf (v r) (w₂ ⟨v r, mem_image_of_mem v (mem_univ r)⟩)
            dsimp only [W]; constructor <;> linarith)
      let gMin : ℝ := (univ : Finset (S → BitString m)).inf' univ_nonempty g
      let g' : (S → BitString m) → ℝ := fun w => g w - gMin
      have hg'0 (w : S → BitString m) : 0 ≤ g' w := by
        dsimp only [g']; linarith [Finset.inf'_le (f := g) (mem_univ w)]
      have hg'1 (w : S → BitString m) : g' w ≤ 1 := by
        obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_eq_inf' univ_nonempty g
        dsimp only [g', gMin]
        rw [hw₀]
        exact hspan w w₀
      have hshift (P : PMF (S → BitString m)) :
          ∑ w : S → BitString m, (P w).toReal * g' w =
            (∑ w : S → BitString m, (P w).toReal * g w) - gMin := by
        simp only [g', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
      have hdist := abs_sum_mul_sub_le_dist (D.map S.restrict)
        (PMF.uniformOfFintype (S → BitString m)) g' hg'0 hg'1
      rw [hshift, hshift, sub_sub_sub_cancel_right] at hdist
      exact ((le_abs_self _).trans hdist).trans (hD S hS_le)
    calc ∑ v : Fin (h + h) → Fin t,
            ∑ z : Fin t → BitString m, (D z).toReal * ∏ r : Fin (h + h), W (v r) (z (v r))
        ≤ ∑ v : Fin (h + h) → Fin t,
            ((∑ u : Fin t → BitString m, (U u).toReal * ∏ r : Fin (h + h), W (v r) (u (v r))) +
              γ) := Finset.sum_le_sum fun v _ => by linarith [htuple v]
      _ = (∑ v : Fin (h + h) → Fin t,
            ∑ u : Fin t → BitString m, (U u).toReal * ∏ r : Fin (h + h), W (v r) (u (v r))) +
            γ * (t : ℝ) ^ (h + h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_comm]
          push_cast; rfl
  -- Step 2: Bound `𝔼_U [(∑ W_i(u_i))^(2h)] ≤ (25 * (h + h) * t) ^ h` via `marcinkiewicz_zygmund`.
  have hmz_bound :
      ∑ u : Fin t → BitString m, (U u).toReal * (∑ i : Fin t, W i (u i)) ^ (h + h) ≤
        (25 * ((h + h : ℕ) : ℝ) * (t : ℝ)) ^ h := by
    let μ : Fin t → PMF (BitString m) := fun _ => PMF.uniformOfFintype (BitString m)
    have hmean (i : Fin t) : ∑ a : BitString m, (μ i a).toReal * W i a = 0 := by
      simp only [μ, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        BitString.card, ← Finset.mul_sum, W, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, expectUniform_eq_sum_div]
      push_cast
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]
      ring
    have hp : (2 : ℝ) ≤ ((h + h : ℕ) : ℝ) := by exact_mod_cast hℓ_pos
    have hmz := marcinkiewicz_zygmund ht μ W hmean hp
    have hU_eq (u : Fin t → BitString m) :
        (U u).toReal = ∏ i : Fin t, (μ i (u i)).toReal := by
      simp only [U, μ, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fun, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
      push_cast
      rw [← inv_pow]
    have habs_pow (x : ℝ) : |x| ^ (((h + h : ℕ) : ℝ)) = x ^ (h + h) := by
      rw [Real.rpow_natCast, ← two_mul, pow_mul, sq_abs, ← pow_mul]
    simp_rw [hU_eq, ← habs_pow]
    refine hmz.trans ?_
    have hW_abs (i : Fin t) (a : BitString m) : |W i a| ^ (((h + h : ℕ) : ℝ)) ≤ 1 := by
      rw [Real.rpow_natCast]
      have hfa := hf i a
      have hμa := expectUniform_mem_unit (hf i)
      have habs : |W i a| ≤ 1 := by rw [abs_le]; dsimp only [W]; constructor <;> linarith
      exact pow_le_one₀ (abs_nonneg _) habs
    have hsum_W :
        ∑ i : Fin t, ∑ a : BitString m, (μ i a).toReal * |W i a| ^ (((h + h : ℕ) : ℝ)) ≤
          (t : ℝ) := by
      calc ∑ i : Fin t, ∑ a : BitString m, (μ i a).toReal * |W i a| ^ (((h + h : ℕ) : ℝ))
          ≤ ∑ i : Fin t, ∑ a : BitString m, (μ i a).toReal * 1 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (hW_abs i a) ENNReal.toReal_nonneg
        _ = (t : ℝ) := by simp [sum_toReal]
    have hhalfR : ((h + h : ℕ) : ℝ) / 2 = (h : ℝ) := by push_cast; ring
    have hconst_le : (3 * Real.sqrt 2) ^ (((h + h : ℕ) : ℝ)) ≤ (25 : ℝ) ^ h := by
      rw [Real.rpow_natCast, ← two_mul, pow_mul]
      have hsq : (3 * Real.sqrt 2) ^ 2 = 18 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      rw [hsq]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) h
    calc (3 * Real.sqrt 2) ^ (((h + h : ℕ) : ℝ)) * ((h + h : ℕ) : ℝ) ^ (((h + h : ℕ) : ℝ) / 2) *
            (t : ℝ) ^ (((h + h : ℕ) : ℝ) / 2 - 1) *
            ∑ i : Fin t, ∑ a : BitString m, (μ i a).toReal * |W i a| ^ (((h + h : ℕ) : ℝ))
        ≤ (25 : ℝ) ^ h * ((h + h : ℕ) : ℝ) ^ (h : ℝ) * (t : ℝ) ^ ((h : ℝ) - 1) * (t : ℝ) := by
          rw [hhalfR]; gcongr
      _ = (25 * ((h + h : ℕ) : ℝ) * (t : ℝ)) ^ h := by
          rw [Real.rpow_natCast, mul_assoc ((25 : ℝ) ^ h * _),
            ← Real.rpow_add_one ht_pos.ne', sub_add_cancel, Real.rpow_natCast]
          ring
  -- Step 3: Markov's inequality on `|avgReal (W ·)| > ε`.
  have hcompl := toOuterMeasure_toReal_add_compl D
    {z | |avgReal (fun i => W i (z i))| ≤ ε}
  suffices hbad :
      (D.toOuterMeasure {z | |avgReal (fun i => W i (z i))| ≤ ε}ᶜ).toReal ≤
        (25 * ((h + h : ℕ) : ℝ) / (ε ^ 2 * (t : ℝ))) ^ h + γ / ε ^ (h + h) by
    linarith
  rw [toOuterMeasure_apply_toReal]
  have hte_pos : (0 : ℝ) < ((t : ℝ) * ε) ^ (h + h) := by positivity
  have hmarkov :
      (∑ z : Fin t → BitString m,
        if z ∈ {z | |avgReal (fun i => W i (z i))| ≤ ε}ᶜ then (D z).toReal else 0) *
          ((t : ℝ) * ε) ^ (h + h) ≤
        ∑ z : Fin t → BitString m, (D z).toReal * (∑ i : Fin t, W i (z i)) ^ (h + h) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with hz
    · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, avgReal_eq_sum_div, abs_div,
        abs_of_pos ht_pos] at hz
      have hgt : (t : ℝ) * ε < |∑ i : Fin t, W i (z i)| := by
        rw [lt_div_iff₀ ht_pos] at hz; linarith
      have hpow : ((t : ℝ) * ε) ^ (h + h) ≤ (∑ i : Fin t, W i (z i)) ^ (h + h) := by
        have h1 := pow_le_pow_left₀ (by positivity) hgt.le (h + h)
        rw [← two_mul, pow_mul ((t : ℝ) * ε), pow_mul |∑ i : Fin t, W i (z i)|,
          sq_abs, ← pow_mul, ← pow_mul, two_mul] at h1
        exact h1
      exact mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg
    · rw [zero_mul]
      have hnn : 0 ≤ (∑ i : Fin t, W i (z i)) ^ (h + h) := by
        rw [← two_mul, pow_mul]; positivity
      exact mul_nonneg ENNReal.toReal_nonneg hnn
  have hle_div :
      (∑ z : Fin t → BitString m,
        if z ∈ {z | |avgReal (fun i => W i (z i))| ≤ ε}ᶜ then (D z).toReal else 0) ≤
      ((25 * ((h + h : ℕ) : ℝ) * (t : ℝ)) ^ h + γ * (t : ℝ) ^ (h + h)) /
        ((t : ℝ) * ε) ^ (h + h) := by
    rw [le_div_iff₀ hte_pos]
    exact hmarkov.trans (hmom_diff.trans (add_le_add_left hmz_bound _))
  refine (le_of_eq (Finset.sum_congr rfl fun _ _ => by congr)).trans (hle_div.trans_eq ?_)
  rw [add_div]
  congr 1
  · have hden : ((t : ℝ) * ε) ^ (h + h) = (ε ^ 2 * (t : ℝ)) ^ h * (t : ℝ) ^ h := by
      rw [← two_mul, pow_mul]; ring
    rw [hden, div_pow]
    have ht_ne : (t : ℝ) ^ h ≠ 0 := by positivity
    have hε_ne : (ε ^ 2 * (t : ℝ)) ^ h ≠ 0 := by positivity
    field_simp [ht_ne, hε_ne]
    ring
  · rw [mul_pow]
    have ht_ne : (t : ℝ) ^ (h + h) ≠ 0 := by positivity
    field_simp [ht_ne]

/-- **Almost `ℓ`-wise Independence Strong Averaging Sampler (`lem:general_ell_wise_sampler`)**:
for any `m ≥ 1`, `0 < δ < 1`, `0 < ε < 1`, and `2 ≤ s`, there exists a strong `(δ, ε)`
averaging sampler for domain `BitString m` with `t ≤ 25 * ℓ * s / ε² + 1` samples and
`n ≤ ℓ * (m + 2 * log₂(1 / ε)) + 2 * log₂(1 / δ) + 2 * log₂(ℓ m + 2) +`
`2 * log₂(log₂(t m + 2) + 2) + 6` random bits, where `ℓ = 2 * max 1 ⌈log₂(2 / δ) / log₂ s⌉₊`. -/
theorem general_ell_wise_sampler_explicit {m : ℕ} (hm : 1 ≤ m) {δ ε s : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1) (hs2 : 2 ≤ s) :
    let h : ℕ := max 1 ⌈Real.logb 2 (2 / δ) / Real.logb 2 s⌉₊
    let ℓ : ℕ := 2 * h
    let t : ℕ := max 1 ⌈25 * (ℓ : ℝ) * s / ε ^ 2⌉₊
    ∃ (n : ℕ) (samp : BitString n → Fin t → BitString m),
      1 ≤ t ∧
      (t : ℝ) ≤ 25 * (ℓ : ℝ) * s / ε ^ 2 + 1 ∧
      (h : ℝ) ≤ Real.logb 2 (2 / δ) / Real.logb 2 s + 1 ∧
      (n : ℝ) ≤ (ℓ : ℝ) * ((m : ℝ) + 2 * Real.logb 2 (1 / ε)) + 2 * Real.logb 2 (1 / δ) +
        2 * Real.logb 2 ((ℓ * m : ℝ) + 2) +
        2 * Real.logb 2 (Real.logb 2 ((t * m : ℝ) + 2) + 2) + 6 ∧
      IsStrongAveragingSampler samp δ ε := by
  intro h ℓ t
  have hs_pos : 0 < s := by linarith
  have hlog_s_ge : 1 ≤ Real.logb 2 s := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hs_pos, Real.rpow_one]; exact hs2
  have hlog_s_pos : 0 < Real.logb 2 s := by linarith
  have hlog_2δ_pos : 0 < Real.logb 2 (2 / δ) :=
    Real.logb_pos (by norm_num) (by rw [one_lt_div hδ]; linarith)
  have hratio_pos : 0 < Real.logb 2 (2 / δ) / Real.logb 2 s := div_pos hlog_2δ_pos hlog_s_pos
  have hh1 : 1 ≤ h := le_max_left _ _
  have hℓ2 : 2 ≤ ℓ := by omega
  have hℓ_even : Even ℓ := ⟨h, by omega⟩
  have hh_ge : Real.logb 2 (2 / δ) / Real.logb 2 s ≤ (h : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hh_le : (h : ℝ) ≤ Real.logb 2 (2 / δ) / Real.logb 2 s + 1 := by
    dsimp only [h]
    rw [Nat.cast_max]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hratio_pos.le).le
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_ge : 25 * (ℓ : ℝ) * s / ε ^ 2 ≤ (t : ℝ) := by
    have hle : ⌈25 * (ℓ : ℝ) * s / ε ^ 2⌉₊ ≤ t := le_max_right 1 _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have ht_le : (t : ℝ) ≤ 25 * (ℓ : ℝ) * s / ε ^ 2 + 1 := by
    dsimp only [t]
    rw [Nat.cast_max]
    exact max_le (by linarith [show 0 ≤ 25 * (ℓ : ℝ) * s / ε ^ 2 by positivity])
      (Nat.ceil_lt_add_one (by positivity)).le
  set γ : ℝ := δ * ε ^ ℓ / 2
  have hγ_pos : 0 < γ := by positivity
  have hγ_le1 : γ ≤ 1 := by
    have hεp : ε ^ ℓ ≤ 1 := pow_le_one₀ hε.le hε1.le
    dsimp only [γ]; nlinarith
  obtain ⟨n, G, hn_le, hG⟩ :=
    exists_almost_l_wise_generator (t := t) (m := m) (ℓ := ℓ) ht1 hm (by omega) hγ_pos hγ_le1
  refine ⟨n, G, ht1, ht_le, hh_le, ?_, ?_⟩
  · -- Randomness bound from `hn_le` + `log₂(1 / γ) = log₂(1 / δ) + ℓ * log₂(1 / ε) + 1`.
    have hlog_γ : Real.logb 2 (1 / γ) =
      Real.logb 2 (1 / δ) + (ℓ : ℝ) * Real.logb 2 (1 / ε) + 1 := by
      have hrew : 1 / γ = (1 / δ) * (1 / ε) ^ ℓ * 2 := by
        dsimp only [γ]; rw [one_div_pow]; field_simp [hδ.ne', hε.ne']
      rw [hrew, Real.logb_mul (by positivity) two_ne_zero,
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    rw [hlog_γ] at hn_le
    have hℓm : ((ℓ * m : ℕ) : ℝ) = (ℓ : ℝ) * (m : ℝ) := by push_cast; rfl
    linarith
  · -- Strong sampler guarantee via `k_wise_concentration`.
    intro f hf
    have hconc := k_wise_concentration ht1 hℓ2 hℓ_even hε hG f hf
    have hterm1 : (25 * (ℓ : ℝ) / (ε ^ 2 * (t : ℝ))) ^ (ℓ / 2) ≤ δ / 2 := by
      have hhalf : ℓ / 2 = h := by omega
      rw [hhalf]
      have hbase : 25 * (ℓ : ℝ) / (ε ^ 2 * (t : ℝ)) ≤ s⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have h1 := (div_le_iff₀ (by positivity)).mp ht_ge
        calc 25 * (ℓ : ℝ) = (25 * (ℓ : ℝ) * s) * s⁻¹ := by field_simp [hs_pos.ne']
          _ ≤ ((t : ℝ) * ε ^ 2) * s⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = s⁻¹ * (ε ^ 2 * (t : ℝ)) := by ring
      calc (25 * (ℓ : ℝ) / (ε ^ 2 * (t : ℝ))) ^ h
          ≤ (s⁻¹) ^ h := pow_le_pow_left₀ (by positivity) hbase h
        _ = (s ^ h)⁻¹ := inv_pow s h
        _ ≤ (2 / δ)⁻¹ := by
            refine inv_anti₀ (by positivity) ?_
            rw [← Real.rpow_natCast]
            have hlog_le : Real.logb 2 (2 / δ) ≤ (h : ℝ) * Real.logb 2 s :=
              (div_le_iff₀ hlog_s_pos).mp hh_ge
            have hrpow : (2 : ℝ) ^ Real.logb 2 (2 / δ) ≤ (2 : ℝ) ^ ((h : ℝ) * Real.logb 2 s) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
            rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
              mul_comm, Real.rpow_mul zero_le_two,
              Real.rpow_logb (by norm_num) (by norm_num) hs_pos] at hrpow
            exact hrpow
        _ = δ / 2 := by field_simp [hδ.ne']
    have hterm2 : γ / ε ^ ℓ = δ / 2 := by
      dsimp only [γ]; field_simp [hε.ne']
    -- Translate `((PMF.uniformOfFintype _).map G).toOuterMeasure S` back to `uniformProb`.
    have hprob_eq :
        (((PMF.uniformOfFintype (BitString n)).map G).toOuterMeasure
            {z | |avgReal (fun i => f i (z i) - expectUniform (f i))| ≤ ε}).toReal =
          uniformProb {x | |avgReal (fun i => f i (G x i) - expectUniform (f i))| ≤ ε} :=
      (uniformProb_preimage_eq_map G
        {z | |avgReal (fun i => f i (z i) - expectUniform (f i))| ≤ ε}).symm
    rw [hprob_eq] at hconc
    linarith

/-- Clean asymptotic statement of `lem:general_ell_wise_sampler`: for every `η > 0`, there exist
constants `C_t, C_n > 0` such that for all `m ≥ 1`, `0 < δ ≤ ε < 1`, and `2 ≤ s < 1 / δ`, there
is a strong `(δ, ε)` averaging sampler for `BitString m` with `t ≤ C_t * (s / ε²) * log₂(1 / δ)`
samples and
`n ≤ 14 * ((m + log₂(1 / ε)) / log₂ s) * log₂(1 / δ) + (2 + η) * log₂(1 / δ) + C_n`
random bits. -/
theorem general_ell_wise_sampler {η : ℝ} (hη : 0 < η) :
    ∃ (C_t C_n : ℝ), 0 < C_t ∧ 0 < C_n ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {δ ε s : ℝ}, 0 < δ → δ ≤ ε → ε < 1 → 2 ≤ s → s < 1 / δ →
        ∃ (n t : ℕ) (samp : BitString n → Fin t → BitString m),
          1 ≤ t ∧
          (t : ℝ) ≤ C_t * (s / ε ^ 2) * Real.logb 2 (1 / δ) ∧
          (n : ℝ) ≤ 14 * (((m : ℝ) + Real.logb 2 (1 / ε)) / Real.logb 2 s) *
              Real.logb 2 (1 / δ) + (2 + η) * Real.logb 2 (1 / δ) + C_n ∧
          IsStrongAveragingSampler samp δ ε := by
  -- Helper: `2 * log₂(u + 2) ≤ c * u + C(c)` for any `c > 0` and `u ≥ 0`.
  have hlog_linear (c : ℝ) (hc : 0 < c) :
      ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 ≤ u → 2 * Real.logb 2 (u + 2) ≤ c * u + K := by
    let a : ℝ := c * Real.log 2 / 2
    have ha : 0 < a := by
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    refine ⟨max 1 (2 * c + 2 * Real.logb 2 (1 / a) + 2), by positivity, fun u hu => ?_⟩
    have hu2 : 0 < u + 2 := by linarith
    have hln : Real.log (a * (u + 2)) ≤ a * (u + 2) - 1 := by
      linarith [Real.log_le_sub_one_of_pos (mul_pos ha hu2)]
    have hlog_split : Real.log (u + 2) = Real.log (a * (u + 2)) + Real.log (1 / a) := by
      rw [← Real.log_mul (mul_pos ha hu2).ne' (one_div_pos.mpr ha).ne']
      congr 1; field_simp [ha.ne']
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hbd : 2 * Real.logb 2 (u + 2) ≤ c * (u + 2) + 2 * Real.logb 2 (1 / a) := by
      rw [Real.logb, Real.logb, hlog_split, add_div, mul_add]
      have h1 : 2 * (Real.log (a * (u + 2)) / Real.log 2) ≤ c * (u + 2) := by
        calc 2 * (Real.log (a * (u + 2)) / Real.log 2)
            ≤ 2 * (a * (u + 2) / Real.log 2) := by gcongr; linarith
          _ = c * (u + 2) := by dsimp only [a]; field_simp [hlog2_pos.ne']
      linarith
    have hmax := le_max_right (1 : ℝ) (2 * c + 2 * Real.logb 2 (1 / a) + 2)
    linarith
  obtain ⟨K₁, hK₁, hlin₁⟩ := hlog_linear (min 1 (η / 24)) (by positivity)
  obtain ⟨K₂, hK₂, hlin₂⟩ := hlog_linear (min 1 (η / 24)) (by positivity)
  refine ⟨300, K₁ + K₂ + 40, by norm_num, by positivity, ?_⟩
  intro m hm δ ε s hδ hδε hε1 hs2 hsδ
  have hε : 0 < ε := lt_of_lt_of_le hδ hδε
  have hδ1 : δ < 1 := lt_of_le_of_lt hδε hε1
  have hs_pos : 0 < s := by linarith
  have hlog_s_ge : 1 ≤ Real.logb 2 s := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hs_pos, Real.rpow_one]; exact hs2
  have hlog_δ_gt1 : 1 < Real.logb 2 (1 / δ) := by
    have h2lt : (2 : ℝ) < 1 / δ := lt_of_le_of_lt hs2 hsδ
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_one]
    exact h2lt
  have hlog_s_lt_δ : Real.logb 2 s < Real.logb 2 (1 / δ) :=
    Real.logb_lt_logb (by norm_num) hs_pos hsδ
  have hratio_gt1 : 1 < Real.logb 2 (1 / δ) / Real.logb 2 s :=
    (one_lt_div (by linarith)).mpr hlog_s_lt_δ
  have hlog_2δ : Real.logb 2 (2 / δ) = Real.logb 2 (1 / δ) + 1 := by
    rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring, Real.logb_mul two_ne_zero (by positivity),
      Real.logb_self_eq_one (by norm_num), add_comm]
  set h : ℕ := max 1 ⌈Real.logb 2 (2 / δ) / Real.logb 2 s⌉₊
  set ℓ : ℕ := 2 * h
  set t : ℕ := max 1 ⌈25 * (ℓ : ℝ) * s / ε ^ 2⌉₊
  obtain ⟨n, samp, ht1, ht_le, hh_le, hn_le, hsamp⟩ :=
    general_ell_wise_sampler_explicit hm hδ hδ1 hε hε1 hs2
  change 1 ≤ t at ht1
  change (t : ℝ) ≤ 25 * (ℓ : ℝ) * s / ε ^ 2 + 1 at ht_le
  change (h : ℝ) ≤ Real.logb 2 (2 / δ) / Real.logb 2 s + 1 at hh_le
  change (n : ℝ) ≤ (ℓ : ℝ) * ((m : ℝ) + 2 * Real.logb 2 (1 / ε)) + 2 * Real.logb 2 (1 / δ) +
    2 * Real.logb 2 ((ℓ * m : ℝ) + 2) +
    2 * Real.logb 2 (Real.logb 2 ((t * m : ℝ) + 2) + 2) + 6 at hn_le
  have hℓ_le : (ℓ : ℝ) ≤ 6 * (Real.logb 2 (1 / δ) / Real.logb 2 s) := by
    have hh_le' : (h : ℝ) ≤ 3 * (Real.logb 2 (1 / δ) / Real.logb 2 s) := by
      rw [hlog_2δ, add_div] at hh_le
      have h1 : 1 / Real.logb 2 s ≤ 1 := div_le_one_of_le₀ hlog_s_ge (by linarith)
      linarith
    push_cast [ℓ]
    linarith
  have hℓ_le_δ : (ℓ : ℝ) ≤ 6 * Real.logb 2 (1 / δ) := by
    have : Real.logb 2 (1 / δ) / Real.logb 2 s ≤ Real.logb 2 (1 / δ) :=
      div_le_self (by linarith) hlog_s_ge
    linarith
  have hlog_ε_nn : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hε).mpr hε1.le)
  have ht_bound : (t : ℝ) ≤ 300 * (s / ε ^ 2) * Real.logb 2 (1 / δ) := by
    have h1 : 25 * (ℓ : ℝ) * s / ε ^ 2 ≤ 150 * (s / ε ^ 2) * Real.logb 2 (1 / δ) := by
      have h2 := mul_le_mul_of_nonneg_right hℓ_le_δ (show 0 ≤ 25 * (s / ε ^ 2) by positivity)
      have hL : 25 * (ℓ : ℝ) * s / ε ^ 2 = (ℓ : ℝ) * (25 * (s / ε ^ 2)) := by ring
      have hR : 150 * (s / ε ^ 2) * Real.logb 2 (1 / δ) =
          6 * Real.logb 2 (1 / δ) * (25 * (s / ε ^ 2)) := by ring
      linarith
    have hone : (1 : ℝ) ≤ 150 * (s / ε ^ 2) * Real.logb 2 (1 / δ) := by
      have hsε : 2 ≤ s / ε ^ 2 := by
        have hεsq : ε ^ 2 ≤ 1 := by nlinarith
        rw [le_div_iff₀ (by positivity)]; nlinarith
      nlinarith
    linarith
  refine ⟨n, t, samp, ht1, ht_bound, ?_, hsamp⟩
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2log_lin (u : ℝ) (hu : 0 ≤ u) : 2 * Real.logb 2 (u + 4) ≤ u + 6 := by
    have hln4 := Real.log_le_sub_one_of_pos (show 0 < (u + 4) / 4 by positivity)
    have hrew4 : Real.log (u + 4) = 2 * Real.log 2 + Real.log ((u + 4) / 4) := by
      rw [show 2 * Real.log 2 = Real.log 4 by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num,
        ← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    have hgoal : Real.log ((u + 4) / 4) ≤ (u / 2 + 1) * Real.log 2 := by nlinarith
    rw [Real.logb, hrew4, add_div, mul_div_cancel_right₀ _ (by linarith)]
    have : Real.log ((u + 4) / 4) / Real.log 2 ≤ u / 2 + 1 :=
      (div_le_iff₀ (by linarith)).mpr hgoal
    linarith
  have hm_le : (m : ℝ) ≤ (((m : ℝ) + Real.logb 2 (1 / ε)) / Real.logb 2 s) *
      Real.logb 2 (1 / δ) := by
    have h1 : (m : ℝ) ≤ (m : ℝ) * (Real.logb 2 (1 / δ) / Real.logb 2 s) := by
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have h2 : (m : ℝ) * (Real.logb 2 (1 / δ) / Real.logb 2 s) ≤
        ((m : ℝ) + Real.logb 2 (1 / ε)) * (Real.logb 2 (1 / δ) / Real.logb 2 s) := by
      gcongr; linarith
    have hR : ((m : ℝ) + Real.logb 2 (1 / ε)) * (Real.logb 2 (1 / δ) / Real.logb 2 s) =
        (((m : ℝ) + Real.logb 2 (1 / ε)) / Real.logb 2 s) * Real.logb 2 (1 / δ) := by ring
    linarith
  have hmin1 : min 1 (η / 24) ≤ η / 24 := min_le_right _ _
  have hmin2 : min 1 (η / 24) ≤ 1 := min_le_left _ _
  have htermA :
      2 * Real.logb 2 ((ℓ * m : ℝ) + 2) ≤
        (((m : ℝ) + Real.logb 2 (1 / ε)) / Real.logb 2 s) * Real.logb 2 (1 / δ) +
          (η / 4) * Real.logb 2 (1 / δ) + K₁ + 6 := by
    have hprod : (ℓ * m : ℝ) + 2 ≤ ((ℓ : ℝ) + 2) * ((m : ℝ) + 4) := by
      have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
      nlinarith only [hℓ0, hm0]
    have hsplit : 2 * Real.logb 2 ((ℓ * m : ℝ) + 2) ≤
        2 * Real.logb 2 ((ℓ : ℝ) + 2) + 2 * Real.logb 2 ((m : ℝ) + 4) := by
      rw [← mul_add, ← Real.logb_mul (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num) (by positivity) hprod) zero_le_two
    have h1 := hlin₁ (ℓ : ℝ) (by positivity)
    have h2 := h2log_lin (m : ℝ) (by positivity)
    have h1' : min 1 (η / 24) * (ℓ : ℝ) ≤ (η / 4) * Real.logb 2 (1 / δ) := by
      calc min 1 (η / 24) * (ℓ : ℝ) ≤ (η / 24) * (6 * Real.logb 2 (1 / δ)) :=
            mul_le_mul hmin1 hℓ_le_δ (by positivity) (by positivity)
        _ = (η / 4) * Real.logb 2 (1 / δ) := by ring
    linarith only [hsplit, h1, h2, h1', hm_le]
  have htermB :
      2 * Real.logb 2 (Real.logb 2 ((t * m : ℝ) + 2) + 2) ≤
        (((m : ℝ) + Real.logb 2 (1 / ε)) / Real.logb 2 s) * Real.logb 2 (1 / δ) +
          (η / 4) * Real.logb 2 (1 / δ) + K₂ + 15 := by
    have htm_le : (t * m : ℝ) + 2 ≤ ((t : ℝ) + 2) * ((m : ℝ) + 2) := by
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
      nlinarith only [ht0, hm0]
    have hlog_tm :
        Real.logb 2 ((t * m : ℝ) + 2) ≤
          Real.logb 2 ((t : ℝ) + 2) + Real.logb 2 ((m : ℝ) + 2) := by
      rw [← Real.logb_mul (by positivity) (by positivity)]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) htm_le
    have hlog_δ_le_inv : Real.logb 2 (1 / δ) ≤ 1 / δ := by
      have hln2 := Real.log_le_sub_one_of_pos (show 0 < (1 / δ) / 2 by positivity)
      have hrew : Real.log (1 / δ) = Real.log 2 + Real.log ((1 / δ) / 2) := by
        rw [← Real.log_mul two_ne_zero (by positivity)]; congr 1; ring
      rw [Real.logb, div_le_iff₀ (by linarith only [hlog2_ge]), hrew]
      have h1 : (2 : ℝ) < 1 / δ := lt_of_le_of_lt hs2 hsδ
      nlinarith only [hln2, hlog2_ge, h1]
    have ht2_le : (t : ℝ) + 2 ≤ 512 * (1 / δ) ^ 4 := by
      have hsε : s / ε ^ 2 ≤ (1 / δ) ^ 3 := by
        have h1 : 1 / ε ≤ 1 / δ := one_div_le_one_div_of_le hδ hδε
        have h2 : 1 / ε ^ 2 ≤ (1 / δ) ^ 2 := by
          rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) h1 2
        calc s / ε ^ 2 = s * (1 / ε ^ 2) := by ring
          _ ≤ (1 / δ) * (1 / δ) ^ 2 := mul_le_mul hsδ.le h2 (by positivity) (by positivity)
          _ = (1 / δ) ^ 3 := by ring
      have hpow4 : 1 ≤ (1 / δ) ^ 4 := one_le_pow₀ (by linarith only [hs2, hsδ])
      have hprod4 : (s / ε ^ 2) * Real.logb 2 (1 / δ) ≤ (1 / δ) ^ 4 := by
        calc (s / ε ^ 2) * Real.logb 2 (1 / δ)
            ≤ (1 / δ) ^ 3 * (1 / δ) :=
              mul_le_mul hsε hlog_δ_le_inv (by linarith only [hlog_δ_gt1]) (by positivity)
          _ = (1 / δ) ^ 4 := by ring
      linarith only [ht_bound, hpow4, hprod4]
    have hlog_t2 : Real.logb 2 ((t : ℝ) + 2) ≤ 4 * Real.logb 2 (1 / δ) + 9 := by
      have h1 : Real.logb 2 ((t : ℝ) + 2) ≤ Real.logb 2 (512 * (1 / δ) ^ 4) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) ht2_le
      have h512 : Real.logb 2 (512 : ℝ) = 9 := by
        rw [show (512 : ℝ) = 2 ^ (9 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num), mul_one]
        norm_num
      rw [Real.logb_mul (by norm_num) (by positivity), h512, Real.logb_pow] at h1
      push_cast at h1
      linarith only [h1]
    have hlog_m2_le : Real.logb 2 ((m : ℝ) + 2) ≤ (m : ℝ) + 2 := by
      have hln := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 2) / 2 by positivity)
      have hrew : Real.log ((m : ℝ) + 2) = Real.log 2 + Real.log (((m : ℝ) + 2) / 2) := by
        rw [← Real.log_mul two_ne_zero (by positivity)]; congr 1; ring
      rw [Real.logb, div_le_iff₀ (by linarith only [hlog2_ge]), hrew]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
      nlinarith only [hln, hlog2_ge, hm_nn]
    have hinner_le :
        Real.logb 2 ((t * m : ℝ) + 2) + 2 ≤
          ((4 * Real.logb 2 (1 / δ) + 9) + 2) * ((m : ℝ) + 4) := by
      have h1 : 0 ≤ 4 * Real.logb 2 (1 / δ) + 9 := by linarith only [hlog_δ_gt1]
      have h2 : 0 ≤ (m : ℝ) + 2 := by positivity
      nlinarith only [hlog_tm, hlog_t2, hlog_m2_le, h1, h2]
    have hsplitB :
        2 * Real.logb 2 (Real.logb 2 ((t * m : ℝ) + 2) + 2) ≤
          2 * Real.logb 2 ((4 * Real.logb 2 (1 / δ) + 9) + 2) +
            2 * Real.logb 2 ((m : ℝ) + 4) := by
      rw [← mul_add, ← Real.logb_mul (by linarith only [hlog_δ_gt1]) (by positivity)]
      refine mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num) (by
          have : 0 ≤ Real.logb 2 ((t * m : ℝ) + 2) :=
            Real.logb_nonneg (by norm_num)
              (by linarith only [show (0 : ℝ) ≤ (t * m : ℝ) by positivity])
          linarith only [this]) hinner_le) zero_le_two
    have h1 := hlin₂ (4 * Real.logb 2 (1 / δ) + 9) (by linarith only [hlog_δ_gt1])
    have h2 := h2log_lin (m : ℝ) (by positivity)
    have h1' : min 1 (η / 24) * (4 * Real.logb 2 (1 / δ) + 9) ≤
        (η / 4) * Real.logb 2 (1 / δ) + 9 := by
      have ha : min 1 (η / 24) * (4 * Real.logb 2 (1 / δ)) ≤ (η / 4) * Real.logb 2 (1 / δ) := by
        calc min 1 (η / 24) * (4 * Real.logb 2 (1 / δ))
            ≤ (η / 24) * (4 * Real.logb 2 (1 / δ)) :=
              mul_le_mul_of_nonneg_right hmin1 (by linarith only [hlog_δ_gt1])
          _ ≤ (η / 4) * Real.logb 2 (1 / δ) := by nlinarith only [hη, hlog_δ_gt1]
      have hb : min 1 (η / 24) * 9 ≤ 9 := by linarith only [hmin2]
      linarith only [ha, hb]
    linarith only [hsplitB, h1, h2, h1', hm_le]
  have hmain_term :
      (ℓ : ℝ) * ((m : ℝ) + 2 * Real.logb 2 (1 / ε)) ≤
        12 * (((m : ℝ) + Real.logb 2 (1 / ε)) / Real.logb 2 s) * Real.logb 2 (1 / δ) := by
    have h1 : (m : ℝ) + 2 * Real.logb 2 (1 / ε) ≤ 2 * ((m : ℝ) + Real.logb 2 (1 / ε)) := by
      linarith only [hlog_ε_nn]
    have h2 : (ℓ : ℝ) * ((m : ℝ) + 2 * Real.logb 2 (1 / ε)) ≤
        (6 * (Real.logb 2 (1 / δ) / Real.logb 2 s)) * (2 * ((m : ℝ) + Real.logb 2 (1 / ε))) :=
      mul_le_mul hℓ_le h1 (by positivity) (by positivity)
    have hR : (6 * (Real.logb 2 (1 / δ) / Real.logb 2 s)) * (2 * ((m : ℝ) + Real.logb 2 (1 / ε))) =
        12 * (((m : ℝ) + Real.logb 2 (1 / ε)) / Real.logb 2 s) * Real.logb 2 (1 / δ) := by ring
    linarith only [h2, hR]
  nlinarith only [hn_le, htermA, htermB, hmain_term, hη, hlog_δ_gt1]

end Papers.arxiv_2411_10870
