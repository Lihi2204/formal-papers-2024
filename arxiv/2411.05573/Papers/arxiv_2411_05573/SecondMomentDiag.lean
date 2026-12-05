module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2411_05573.SecondMomentAFE

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Diagonal Contribution to the Second Moment of `ζ(1/2 + it)`

This module proves continuity of `secondMomentDiag` on `(0, ∞)` and establishes the pointwise
asymptotic `secondMomentDiag t = log (t / (2π)) + 2 * γ₀ + O(t ^ (-1 / 2))` for `t ≥ 625`, yielding
`∫ t in 1..T, secondMomentDiag t = T * log (T / (2π)) + (2 * γ₀ - 1) * T + O(T ^ (1 / 2))`.

## Main declarations

- `Papers.arxiv_2411_05573.continuousOn_secondMomentDiag`: continuity of `secondMomentDiag` on
  `Set.Ioi 0`.
- `Papers.arxiv_2411_05573.secondMomentDiag_pointwise_le`: pointwise asymptotic bound
  `|secondMomentDiag t - (log (t / (2π)) + 2 * γ₀)| ≤ C * t ^ (-1 / 2)` for `t ≥ 625`.
- `Papers.arxiv_2411_05573.integral_secondMomentDiag_asymp`: integrated diagonal asymptotic
  `∫ t in 1..T, secondMomentDiag t = T * log (T / (2π)) + (2 * γ₀ - 1) * T + O(T ^ (1 / 2))`.

## Source correspondence

- `main.tex` (lines 251–254, proof of `\label{lem:TwistSecond}`):
  diagonal contribution to Ingham's (1926) second moment formula.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2411_05573

/-! ### Section 1: Continuity of `secondMomentDiag` on `(0, ∞)` -/

private lemma summable_nat_add_one_rpow_diag {α : ℝ} (hα : 1 < α) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α)) := by
  refine ((summable_nat_rpow_inv.mpr hα).comp_injective Nat.succ_injective).congr fun n ↦ ?_
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  simp only [Function.comp_def, Nat.cast_succ, Real.rpow_neg hn]

/-- Continuity of `secondMomentDiag` on `(0, ∞)`. -/
theorem continuousOn_secondMomentDiag : ContinuousOn secondMomentDiag (Ioi (0 : ℝ)) := by
  intro t₀ ht₀
  set T : ℝ := t₀ + 1
  have hT_pos : 0 < T := by change 0 < t₀ at ht₀; dsimp only [T]; linarith
  have hsub_open : IsOpen (Ioo (0 : ℝ) T) := isOpen_Ioo
  have ht₀_mem : t₀ ∈ Ioo (0 : ℝ) T := ⟨ht₀, by dsimp only [T]; linarith⟩
  let f : ℕ → ℝ → ℝ := fun n x ↦
    ((n : ℝ) + 1)⁻¹ * gaussWeight (2 * Real.pi * ((n : ℝ) + 1) ^ 2 / x)
  have hf_cont : ∀ n : ℕ, ContinuousOn (f n) (Ioo (0 : ℝ) T) := fun n ↦ by
    refine continuousOn_const.mul (continuousOn_gaussWeight.comp ?_ fun x hx ↦ ?_)
    · exact continuousOn_const.div continuousOn_id fun x hx ↦ ne_of_gt hx.1
    · have hx_pos : 0 < x := hx.1
      exact mem_Ioi.mpr (div_pos (mul_pos (by positivity) (sq_pos_of_pos (by positivity))) hx_pos)
  let u : ℕ → ℝ := fun n ↦
    (Real.exp 4 * T ^ 2 / (4 * Real.pi ^ 2)) * ((n : ℝ) + 1) ^ (-(5 : ℝ))
  have hu_sum : Summable u :=
    (summable_nat_add_one_rpow_diag (by norm_num : (1 : ℝ) < 5)).mul_left _
  have hu_bd : ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) T, ‖f n x‖ ≤ u n := fun n x hx ↦ by
    have hx_pos : 0 < x := hx.1
    have hxT : x ≤ T := hx.2.le
    have hn_pos : 0 < (n : ℝ) + 1 := by positivity
    dsimp only [f, u]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussWeight_pos _).le)]
    calc ((n : ℝ) + 1)⁻¹ * gaussWeight (2 * Real.pi * ((n : ℝ) + 1) ^ 2 / x)
        ≤ ((n : ℝ) + 1)⁻¹ * (Real.exp 4 / (2 * Real.pi * ((n : ℝ) + 1) ^ 2 / x) ^ 2) :=
          mul_le_mul_of_nonneg_left (gaussWeight_le_exp_four_div_sq (by positivity)) (by positivity)
      _ = (Real.exp 4 * x ^ 2 / (4 * Real.pi ^ 2)) * ((n : ℝ) + 1) ^ (-(5 : ℝ)) := by
          rw [Real.rpow_neg hn_pos.le, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
          field_simp [hn_pos.ne', Real.pi_pos.ne', hx_pos.ne']
          ring
      _ ≤ (Real.exp 4 * T ^ 2 / (4 * Real.pi ^ 2)) * ((n : ℝ) + 1) ^ (-(5 : ℝ)) := by
          gcongr
  have htsum_cont : ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, f n x) (Ioo (0 : ℝ) T) :=
    continuousOn_tsum hf_cont hu_sum hu_bd
  have h2_cont : ContinuousOn secondMomentDiag (Ioo (0 : ℝ) T) :=
    (continuousOn_const.mul htsum_cont).congr fun _ _ ↦ rfl
  exact (h2_cont.continuousAt (hsub_open.mem_nhds ht₀_mem)).continuousWithinAt

/-! ### Section 2: Euler–Mascheroni series and harmonic/integral comparison -/

private lemma log_one_add_ge_sub_sq {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2)
  have hmono : MonotoneOn g (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (ContinuousOn.sub continuousOn_id (continuousOn_pow 2))
      exact (continuousOn_const.add continuousOn_id).log fun u hu ↦ by
        have hu' : (0 : ℝ) ≤ u := hu
        dsimp
        linarith
    · intro u hu
      rw [interior_Ici] at hu
      have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + u)) u :=
        ((hasDerivAt_id' u).const_add 1).log (by linarith [mem_Ioi.mp hu])
      have hd2 : HasDerivAt (fun y : ℝ ↦ y - y ^ 2) (1 - 2 * u) u := by
        simpa using (hasDerivAt_id' u).fun_sub (hasDerivAt_pow 2 u)
      exact (hd1.fun_sub hd2).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hu_pos : 0 < u := hu
      have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + u)) u :=
        ((hasDerivAt_id' u).const_add 1).log (by linarith)
      have hd2 : HasDerivAt (fun y : ℝ ↦ y - y ^ 2) (1 - 2 * u) u := by
        simpa using (hasDerivAt_id' u).fun_sub (hasDerivAt_pow 2 u)
      rw [(hd1.fun_sub hd2).deriv]
      have hpos1u : 0 < 1 + u := by linarith
      rw [sub_nonneg, le_div_iff₀ hpos1u]
      nlinarith
  have h0 : g 0 ≤ g x := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp only [g] at h0
  simp only [add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at h0
  linarith

private noncomputable def emTerm (n : ℕ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ - Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1))

private lemma emTerm_nonneg (n : ℕ) : 0 ≤ emTerm n := by
  dsimp only [emTerm]
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hn2 : 0 < (n : ℝ) + 2 := by positivity
  have h1 := Real.log_lt_sub_one_of_pos (div_pos hn2 hn1)
    (ne_of_gt (by rw [one_lt_div hn1]; linarith))
  have h2 : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = ((n : ℝ) + 1)⁻¹ := by
    field_simp [hn1.ne']; ring
  linarith

private lemma emTerm_le_inv_sq (n : ℕ) : emTerm n ≤ (((n : ℝ) + 1) ^ 2)⁻¹ := by
  dsimp only [emTerm]
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hrew : ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 + ((n : ℝ) + 1)⁻¹ := by
    field_simp [hn1.ne']; ring
  rw [hrew]
  have h1 := log_one_add_ge_sub_sq (inv_nonneg.mpr hn1.le)
  rw [inv_pow] at h1
  linarith

private lemma sum_range_emTerm (N : ℕ) :
    ∑ n ∈ Finset.range N, emTerm n = (harmonic N : ℝ) - Real.log ((N : ℝ) + 1) := by
  induction N with
  | zero => simp [harmonic_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    dsimp only [emTerm]
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have hk2 : 0 < (k : ℝ) + 2 := by positivity
    rw [Real.log_div hk2.ne' hk1.ne']
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
    ring

private lemma hasSum_emTerm : HasSum emTerm Real.eulerMascheroniConstant := by
  rw [hasSum_iff_tendsto_nat_of_nonneg emTerm_nonneg]
  simpa only [sum_range_emTerm] using Real.tendsto_harmonic_sub_log_add_one

private lemma emTerm_eq_sub_integral (n : ℕ) :
    emTerm n = ((n : ℝ) + 1)⁻¹ - ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹ := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h0 : (0 : ℝ) ∉ uIcc ((n : ℝ) + 1) ((n : ℝ) + 2) := by
    rw [uIcc_of_le (by linarith)]
    intro h
    linarith [h.1]
  rw [integral_inv h0, Real.log_div hn2.ne' hn1.ne']
  dsimp only [emTerm]
  rw [Real.log_div hn2.ne' hn1.ne']

private lemma sum_Ico_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

private lemma abel_sum_diff_inv {ψ : ℕ → ℝ} {M : ℕ} (hM : 2 ≤ M) :
    ∑ n ∈ Finset.Ico 1 M, (ψ (n + 1) - ψ n) / (n : ℝ) =
      ψ M / ((M : ℝ) - 1) - ψ 1 +
        ∑ k ∈ Finset.Ico 2 M, ψ k * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, Nat.cast_ofNat, add_zero]
    rw [Finset.sum_Ico_succ_top (by norm_num), Finset.Ico_self, Finset.sum_empty, zero_add]
    norm_num
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih,
      Finset.sum_Ico_succ_top (by omega : 2 ≤ k)]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    push_cast
    field_simp [hk_ne, hkm1_ne]
    ring

private lemma gaussWeight_integral_eval {t : ℝ} (ht : 2 * Real.pi < t) {R : ℝ} (hR : t ≤ R) :
    |(∫ x in (1 : ℝ)..R, (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t)) -
        Real.log (t / (2 * Real.pi))| ≤
      (Real.exp 4 * (2 * Real.pi) ^ 2 / 2) / t ^ 2 := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have ht_pos : 0 < t := h2pi_pos.trans ht
  have h1R : 1 ≤ R := by linarith [Real.two_le_pi]
  let φ : ℝ → ℝ := fun x ↦ 2 * Real.pi * x ^ 2 / t
  let φ' : ℝ → ℝ := fun x ↦ 4 * Real.pi * x / t
  have hderiv : ∀ x ∈ uIcc (1 : ℝ) R, HasDerivAt φ (φ' x) x := fun x _ ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    refine ((hd.const_mul (2 * Real.pi)).div_const t).congr_deriv ?_
    dsimp only [φ']; ring
  have hcont_φ' : ContinuousOn φ' (uIcc (1 : ℝ) R) := by
    dsimp only [φ']; fun_prop
  let g : ℝ → ℝ := fun u ↦ gaussWeight u / u
  have hg_cont_Ioi : ContinuousOn g (Ioi (0 : ℝ)) :=
    continuousOn_gaussWeight.div continuousOn_id fun _ hu ↦ ne_of_gt hu
  have himg_sub : φ '' uIcc (1 : ℝ) R ⊆ Ioi (0 : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [uIcc_of_le h1R] at hx
    have hx_pos : 0 < x := by linarith [hx.1]
    exact mem_Ioi.mpr (by dsimp only [φ]; positivity)
  have hcov1 : ∫ x in (1 : ℝ)..R, (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t) =
      ∫ u in (2 * Real.pi / t)..(2 * Real.pi * R ^ 2 / t), g u := by
    have hcongr : ∫ x in (1 : ℝ)..R, (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t) =
        ∫ x in (1 : ℝ)..R, (g ∘ φ) x * φ' x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le h1R] at hx
      have hx_ne : x ≠ 0 := by linarith [hx.1]
      dsimp only [Function.comp_def, g, φ, φ']
      field_simp [hx_ne, h2pi_pos.ne', ht_pos.ne']; ring
    rw [hcongr,
      intervalIntegral.integral_comp_mul_deriv' hderiv hcont_φ' (hg_cont_Ioi.mono himg_sub)]
    simp only [φ, one_pow, mul_one]
  have hlo_lt1 : 2 * Real.pi / t < 1 := (div_lt_one ht_pos).mpr ht
  have h1_le_hi : t / (2 * Real.pi) ≤ 2 * Real.pi * R ^ 2 / t := by
    have h2 : t ^ 2 ≤ (2 * Real.pi * R) ^ 2 := by
      have : t ≤ 2 * Real.pi * R := by nlinarith [Real.two_le_pi]
      nlinarith
    rw [div_le_div_iff₀ h2pi_pos ht_pos]
    nlinarith [sq_pos_of_pos Real.pi_pos]
  have h1_le_t2pi : 1 < t / (2 * Real.pi) := (one_lt_div h2pi_pos).mpr ht
  have hi_low : IntervalIntegrable g volume (2 * Real.pi / t) 1 :=
    (hg_cont_Ioi.mono fun u hu ↦ by
      rw [uIcc_of_le hlo_lt1.le] at hu
      exact lt_of_lt_of_le (div_pos h2pi_pos ht_pos) hu.1).intervalIntegrable
  have hi_mid : IntervalIntegrable g volume 1 (t / (2 * Real.pi)) :=
    (hg_cont_Ioi.mono fun u hu ↦ by
      rw [uIcc_of_le h1_le_t2pi.le] at hu
      exact mem_Ioi.mpr (by linarith [hu.1])).intervalIntegrable
  have hi_tail : IntervalIntegrable g volume (t / (2 * Real.pi)) (2 * Real.pi * R ^ 2 / t) :=
    (hg_cont_Ioi.mono fun u hu ↦ by
      rw [uIcc_of_le h1_le_hi] at hu
      exact (div_pos ht_pos h2pi_pos).trans_le hu.1).intervalIntegrable
  have hi_high : IntervalIntegrable g volume 1 (2 * Real.pi * R ^ 2 / t) :=
    hi_mid.trans hi_tail
  have hsplit1 : ∫ u in (2 * Real.pi / t)..(2 * Real.pi * R ^ 2 / t), g u =
      (∫ u in (2 * Real.pi / t)..1, g u) + ∫ u in (1 : ℝ)..(2 * Real.pi * R ^ 2 / t), g u :=
    (intervalIntegral.integral_add_adjacent_intervals hi_low hi_high).symm
  have hlow_eq : ∫ u in (2 * Real.pi / t)..1, g u =
      Real.log (t / (2 * Real.pi)) - ∫ v in (1 : ℝ)..(t / (2 * Real.pi)), g v := by
    have hinv_int : IntervalIntegrable (fun u : ℝ ↦ (1 : ℝ) / u) volume (2 * Real.pi / t) 1 := by
      have hc : ContinuousOn (fun u : ℝ ↦ (1 : ℝ) / u) (uIcc (2 * Real.pi / t) 1) :=
        continuousOn_const.div continuousOn_id fun u hu ↦ by
          rw [uIcc_of_le hlo_lt1.le] at hu
          exact (lt_of_lt_of_le (div_pos h2pi_pos ht_pos) hu.1).ne'
      exact hc.intervalIntegrable
    have hrem_int :
        IntervalIntegrable (fun u : ℝ ↦ gaussWeight u⁻¹ / u) volume (2 * Real.pi / t) 1 := by
      refine (ContinuousOn.div
        (continuousOn_gaussWeight.comp (continuousOn_inv₀.mono fun u hu ↦ ?_) fun u hu ↦ ?_)
        continuousOn_id fun u hu ↦ ?_).intervalIntegrable
      · rw [uIcc_of_le hlo_lt1.le] at hu
        exact (lt_of_lt_of_le (div_pos h2pi_pos ht_pos) hu.1).ne'
      · rw [uIcc_of_le hlo_lt1.le] at hu
        exact mem_Ioi.mpr (inv_pos.mpr (lt_of_lt_of_le (div_pos h2pi_pos ht_pos) hu.1))
      · rw [uIcc_of_le hlo_lt1.le] at hu
        exact (lt_of_lt_of_le (div_pos h2pi_pos ht_pos) hu.1).ne'
    have hcongr_sub : ∫ u in (2 * Real.pi / t)..1, g u =
        ∫ u in (2 * Real.pi / t)..1, (1 / u - gaussWeight u⁻¹ / u) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [g]
      have hgw : gaussWeight u = 1 - gaussWeight u⁻¹ :=
        eq_sub_of_add_eq (gaussWeight_add_inv u)
      rw [hgw, sub_div]
    have hlog_eval : ∫ u in (2 * Real.pi / t)..1, (1 : ℝ) / u = Real.log (t / (2 * Real.pi)) := by
      have h0 : (0 : ℝ) ∉ uIcc (2 * Real.pi / t) 1 := by
        rw [uIcc_of_le hlo_lt1.le]
        intro h
        linarith [h.1, div_pos h2pi_pos ht_pos]
      simpa only [one_div, Real.log_one, zero_sub, ← Real.log_inv, inv_div] using integral_inv h0
    have hcov2 : ∫ u in (2 * Real.pi / t)..1, gaussWeight u⁻¹ / u =
        ∫ v in (1 : ℝ)..(t / (2 * Real.pi)), g v := by
      have hd_inv : ∀ u ∈ uIcc (2 * Real.pi / t) 1,
          HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(u ^ 2)⁻¹) u := fun u hu ↦ by
        rw [uIcc_of_le hlo_lt1.le] at hu
        exact hasDerivAt_inv (lt_of_lt_of_le (div_pos h2pi_pos ht_pos) hu.1).ne'
      have hcont_inv' : ContinuousOn (fun u : ℝ ↦ -(u ^ 2)⁻¹) (uIcc (2 * Real.pi / t) 1) :=
        ((continuousOn_pow 2).inv₀ fun u hu ↦ by
          rw [uIcc_of_le hlo_lt1.le] at hu
          exact pow_ne_zero 2 (lt_of_lt_of_le (div_pos h2pi_pos ht_pos) hu.1).ne').neg
      have himg2 : (fun u : ℝ ↦ u⁻¹) '' uIcc (2 * Real.pi / t) 1 ⊆ Ioi (0 : ℝ) := by
        rintro _ ⟨u, hu, rfl⟩
        rw [uIcc_of_le hlo_lt1.le] at hu
        exact inv_pos.mpr (lt_of_lt_of_le (div_pos h2pi_pos ht_pos) hu.1)
      have hcongr2 : ∫ u in (2 * Real.pi / t)..1, gaussWeight u⁻¹ / u =
          -(∫ u in (2 * Real.pi / t)..1, (g ∘ (fun x : ℝ ↦ x⁻¹)) u * (-(u ^ 2)⁻¹)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hlo_lt1.le] at hu
        have hu_ne : u ≠ 0 := (lt_of_lt_of_le (div_pos h2pi_pos ht_pos) hu.1).ne'
        dsimp only [Function.comp_def, g]
        field_simp [hu_ne]
      rw [hcongr2, intervalIntegral.integral_comp_mul_deriv' hd_inv hcont_inv'
        (hg_cont_Ioi.mono himg2), inv_one, inv_div, intervalIntegral.integral_symm, neg_neg]
    rw [hcongr_sub, intervalIntegral.integral_sub hinv_int hrem_int, hlog_eval, hcov2]
  have hsplit2 : ∫ u in (1 : ℝ)..(2 * Real.pi * R ^ 2 / t), g u =
      (∫ u in (1 : ℝ)..(t / (2 * Real.pi)), g u) +
        ∫ u in (t / (2 * Real.pi))..(2 * Real.pi * R ^ 2 / t), g u :=
    (intervalIntegral.integral_add_adjacent_intervals hi_mid hi_tail).symm
  rw [hcov1, hsplit1, hlow_eq, hsplit2]
  have hdiff_eq :
      Real.log (t / (2 * Real.pi)) - (∫ v in (1 : ℝ)..(t / (2 * Real.pi)), g v) +
        ((∫ u in (1 : ℝ)..(t / (2 * Real.pi)), g u) +
          ∫ u in (t / (2 * Real.pi))..(2 * Real.pi * R ^ 2 / t), g u) -
        Real.log (t / (2 * Real.pi)) =
      ∫ u in (t / (2 * Real.pi))..(2 * Real.pi * R ^ 2 / t), g u := by ring
  rw [hdiff_eq]
  have hnn : 0 ≤ ∫ u in (t / (2 * Real.pi))..(2 * Real.pi * R ^ 2 / t), g u :=
    intervalIntegral.integral_nonneg h1_le_hi fun u hu ↦ by
      have hu_pos : 0 < u := (div_pos ht_pos h2pi_pos).trans_le hu.1
      exact div_nonneg (gaussWeight_pos u).le hu_pos.le
  rw [abs_of_nonneg hnn]
  have h0_mem : (0 : ℝ) ∉ uIcc (t / (2 * Real.pi)) (2 * Real.pi * R ^ 2 / t) := by
    rw [uIcc_of_le h1_le_hi]
    intro h
    linarith [h.1, div_pos ht_pos h2pi_pos]
  have hi_rpow : IntervalIntegrable (fun u : ℝ ↦ Real.exp 4 * u ^ (-3 : ℝ)) volume
      (t / (2 * Real.pi)) (2 * Real.pi * R ^ 2 / t) :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr h0_mem)).const_mul _
  have hmono : ∫ u in (t / (2 * Real.pi))..(2 * Real.pi * R ^ 2 / t), g u ≤
      ∫ u in (t / (2 * Real.pi))..(2 * Real.pi * R ^ 2 / t), Real.exp 4 * u ^ (-3 : ℝ) := by
    refine intervalIntegral.integral_mono_on h1_le_hi hi_tail hi_rpow fun u hu ↦ ?_
    have hu_pos : 0 < u := (div_pos ht_pos h2pi_pos).trans_le hu.1
    dsimp only [g]
    calc gaussWeight u / u ≤ (Real.exp 4 / u ^ 2) / u :=
          div_le_div_of_nonneg_right (gaussWeight_le_exp_four_div_sq hu_pos) hu_pos.le
      _ = Real.exp 4 * u ^ (-3 : ℝ) := by
          rw [Real.rpow_neg hu_pos.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
          field_simp [hu_pos.ne']
  have heval_tail :
      ∫ u in (t / (2 * Real.pi))..(2 * Real.pi * R ^ 2 / t), Real.exp 4 * u ^ (-3 : ℝ) ≤
        (Real.exp 4 * (2 * Real.pi) ^ 2 / 2) / t ^ 2 := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, h0_mem⟩)]
    have hhi_nn : 0 ≤ (((2 * Real.pi * R ^ 2 / t) ^ 2)⁻¹ : ℝ) := by positivity
    have hlo_eq : (((t / (2 * Real.pi)) ^ 2)⁻¹ : ℝ) = (2 * Real.pi) ^ 2 / t ^ 2 := by
      rw [div_pow, inv_div]
    norm_num
    calc Real.exp 4 *
          ((((2 * Real.pi * R ^ 2 / t) ^ 2)⁻¹ - ((t / (2 * Real.pi)) ^ 2)⁻¹) / (-2 : ℝ))
        = (Real.exp 4 / 2) *
            (((t / (2 * Real.pi)) ^ 2)⁻¹ - ((2 * Real.pi * R ^ 2 / t) ^ 2)⁻¹) := by ring
      _ ≤ (Real.exp 4 / 2) * (((t / (2 * Real.pi)) ^ 2)⁻¹ - 0) := by
          gcongr
      _ = (Real.exp 4 * (2 * Real.pi) ^ 2 / 2) / t ^ 2 := by
          rw [sub_zero, hlo_eq]; ring
  exact hmono.trans heval_tail

/-! ### Section 3: Pointwise asymptotic for `secondMomentDiag` and integrated diagonal -/

/-- Pointwise asymptotic for the diagonal term `secondMomentDiag t` for `t ≥ 625`:
`secondMomentDiag t = log (t / (2π)) + 2 * γ₀ + O(t ^ (-1 / 2))`. -/
theorem secondMomentDiag_pointwise_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 625 ≤ t →
      |secondMomentDiag t - (Real.log (t / (2 * Real.pi)) + 2 * Real.eulerMascheroniConstant)| ≤
        C * t ^ (-(1 / 2 : ℝ)) := by
  let C_em : ℝ := 2 * (Real.exp 4 * (2 * Real.pi) ^ 2 + 2)
  let C_disc : ℝ := 2 * (3 + 8 * Real.pi ^ 2 * Real.exp 4 + 2)
  let C_int : ℝ := Real.exp 4 * (2 * Real.pi) ^ 2 / 2
  refine ⟨C_em + C_disc + C_int, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have h2pi_lt : 2 * Real.pi < t := by linarith [Real.pi_lt_four]
  let M : ℕ := Nat.floor (Real.sqrt t)
  have hsqrt25 : 25 ≤ Real.sqrt t := by
    rw [show (25 : ℝ) = Real.sqrt 625 by
      rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt ht
  have hM25 : 25 ≤ M := Nat.le_floor hsqrt25
  have hM2 : 2 ≤ M := by omega
  have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt t := Nat.floor_le (Real.sqrt_nonneg t)
  have hsqrt_le_2M : Real.sqrt t ≤ 2 * (M : ℝ) := by
    have h1 := Nat.lt_floor_add_one (Real.sqrt t)
    have h2 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    dsimp only [M] at h1 ⊢
    linarith
  have hinv_M : (1 : ℝ) / (M : ℝ) ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow]
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    rw [one_div, show 2 * (Real.sqrt t)⁻¹ = (Real.sqrt t / 2)⁻¹ by rw [inv_div]; ring]
    exact inv_anti₀ (by positivity) (by linarith)
  have hinv_Mm1 : (1 : ℝ) / ((M : ℝ) - 1) ≤ 3 * t ^ (-(1 / 2 : ℝ)) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
      linarith
    have h1 : Real.sqrt t ≤ 3 * ((M : ℝ) - 1) := by
      have h25 : (25 : ℝ) ≤ M := by exact_mod_cast hM25
      linarith [Nat.lt_floor_add_one (Real.sqrt t)]
    rw [Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow, one_div,
      show 3 * (Real.sqrt t)⁻¹ = (Real.sqrt t / 3)⁻¹ by rw [inv_div]; ring]
    exact inv_anti₀ (by positivity) (by linarith)
  let φ : ℕ → ℝ := fun n ↦ gaussWeight (2 * Real.pi * (n : ℝ) ^ 2 / t)
  have hφ_bd : ∀ n : ℕ, 1 ≤ n →
      1 - φ n ≤ Real.exp 4 * (2 * Real.pi) ^ 2 * (n : ℝ) ^ 4 / t ^ 2 := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hu_pos : 0 < 2 * Real.pi * (n : ℝ) ^ 2 / t := by positivity
    have hadd := gaussWeight_add_inv (2 * Real.pi * (n : ℝ) ^ 2 / t)
    have hle := gaussWeight_le_exp_four_div_sq (inv_pos.mpr hu_pos)
    have h1sub : 1 - φ n = gaussWeight (2 * Real.pi * (n : ℝ) ^ 2 / t)⁻¹ := by
      dsimp only [φ]; linarith
    rw [h1sub]
    refine hle.trans_eq ?_
    rw [inv_pow, div_inv_eq_mul]
    ring
  have hφ_anti : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → φ b ≤ φ a := fun {a b} ha hab ↦ by
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (ha.trans hab)
    exact antitoneOn_gaussWeight (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))
      (by gcongr)
  have hφ_pos : ∀ n : ℕ, 0 < φ n := fun n ↦ gaussWeight_pos _
  have hφ_lt1 : ∀ n : ℕ, φ n < 1 := fun n ↦ gaussWeight_lt_one _
  have hsum_emφ : Summable (fun n : ℕ ↦ emTerm n * φ (n + 1)) :=
    hasSum_emTerm.summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (emTerm_nonneg n) (hφ_pos _).le)
      (fun n ↦ mul_le_of_le_one_right (emTerm_nonneg n) (hφ_lt1 _).le)
  have hem_sub :
      |∑' n : ℕ, emTerm n * φ (n + 1) - Real.eulerMascheroniConstant| ≤
        (Real.exp 4 * (2 * Real.pi) ^ 2 + 2) * t ^ (-(1 / 2 : ℝ)) := by
    have hdiff_sum : HasSum (fun n : ℕ ↦ emTerm n * (1 - φ (n + 1)))
        (Real.eulerMascheroniConstant - ∑' n : ℕ, emTerm n * φ (n + 1)) := by
      have h := hasSum_emTerm.sub hsum_emφ.hasSum
      refine h.congr_fun fun n ↦ ?_
      ring
    have hnn_diff : ∀ n : ℕ, 0 ≤ emTerm n * (1 - φ (n + 1)) := fun n ↦
      mul_nonneg (emTerm_nonneg n) (sub_nonneg.mpr (hφ_lt1 _).le)
    have hbd_N : ∀ N : ℕ, M ≤ N →
        ∑ n ∈ Finset.range N, emTerm n * (1 - φ (n + 1)) ≤
          (Real.exp 4 * (2 * Real.pi) ^ 2 + 2) * t ^ (-(1 / 2 : ℝ)) := fun N hMN ↦ by
      have hsplit : Finset.range N = Finset.range M ∪ Finset.Ico M N := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range M) (Finset.Ico M N) :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hhead : ∑ n ∈ Finset.range M, emTerm n * (1 - φ (n + 1)) ≤
          Real.exp 4 * (2 * Real.pi) ^ 2 * t ^ (-(1 / 2 : ℝ)) := by
        have hterm : ∀ n ∈ Finset.range M,
            emTerm n * (1 - φ (n + 1)) ≤ Real.exp 4 * (2 * Real.pi) ^ 2 * (M : ℝ) ^ 2 / t ^ 2 :=
          fun n hn ↦ by
            have hn_lt : n < M := Finset.mem_range.mp hn
            have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
            have hn1_le : (n : ℝ) + 1 ≤ M := by exact_mod_cast (by omega : n + 1 ≤ M)
            have h1 := emTerm_le_inv_sq n
            have h2 := hφ_bd (n + 1) (by omega)
            rw [Nat.cast_add, Nat.cast_one] at h2
            calc emTerm n * (1 - φ (n + 1))
                ≤ (((n : ℝ) + 1) ^ 2)⁻¹ *
                    (Real.exp 4 * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 4 / t ^ 2) :=
                  mul_le_mul h1 h2 (sub_nonneg.mpr (hφ_lt1 _).le) (by positivity)
              _ = Real.exp 4 * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2 / t ^ 2 := by
                  field_simp [hn1_pos.ne']
              _ ≤ Real.exp 4 * (2 * Real.pi) ^ 2 * (M : ℝ) ^ 2 / t ^ 2 := by gcongr
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hM3 : (M : ℝ) * (M : ℝ) ^ 2 / t ^ 2 ≤ t ^ (-(1 / 2 : ℝ)) := by
          have hsq : (M : ℝ) ^ 2 ≤ t := by
            simpa [Real.sq_sqrt ht_pos.le] using pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_sqrt 2
          have hcube : (M : ℝ) * (M : ℝ) ^ 2 ≤ Real.sqrt t * t :=
            mul_le_mul hM_le_sqrt hsq (by positivity) (Real.sqrt_nonneg t)
          calc (M : ℝ) * (M : ℝ) ^ 2 / t ^ 2
              ≤ (Real.sqrt t * t) / t ^ 2 := div_le_div_of_nonneg_right hcube (by positivity)
            _ = t ^ (-(1 / 2 : ℝ)) := by
                rw [Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow,
                  show (Real.sqrt t * t) / t ^ 2 = (Real.sqrt t * t) / (t * t) by ring,
                  mul_div_mul_right _ _ ht_pos.ne', Real.sqrt_eq_rpow]
                have hrt : t ^ (1 / 2 : ℝ) / t = (t ^ (1 / 2 : ℝ))⁻¹ := by
                  have hrt_sq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
                    rw [← Real.rpow_add ht_pos]; norm_num
                  field_simp [(Real.rpow_pos_of_pos ht_pos _).ne']
                  linarith
                rw [hrt, ← Real.sqrt_eq_rpow]
        calc (M : ℝ) * (Real.exp 4 * (2 * Real.pi) ^ 2 * (M : ℝ) ^ 2 / t ^ 2)
            = Real.exp 4 * (2 * Real.pi) ^ 2 * ((M : ℝ) * (M : ℝ) ^ 2 / t ^ 2) := by ring
          _ ≤ Real.exp 4 * (2 * Real.pi) ^ 2 * t ^ (-(1 / 2 : ℝ)) := by gcongr
      have htail : ∑ n ∈ Finset.Ico M N, emTerm n * (1 - φ (n + 1)) ≤
          2 * t ^ (-(1 / 2 : ℝ)) := by
        have hstep : ∀ n ∈ Finset.Ico M N,
            emTerm n * (1 - φ (n + 1)) ≤ (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ := fun n hn ↦ by
          have hnM : M ≤ n := (Finset.mem_Ico.mp hn).1
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have h1 : emTerm n * (1 - φ (n + 1)) ≤ emTerm n :=
            mul_le_of_le_one_right (emTerm_nonneg n) (by linarith [hφ_pos (n + 1)])
          have h2 : (((n : ℝ) + 1) ^ 2)⁻¹ ≤ ((n : ℝ) * ((n : ℝ) + 1))⁻¹ := by
            refine inv_anti₀ (by positivity) ?_
            nlinarith
          have h3 : ((n : ℝ) * ((n : ℝ) + 1))⁻¹ = (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ := by
            field_simp [hn_pos.ne']; ring
          exact h1.trans ((emTerm_le_inv_sq n).trans (h2.trans_eq h3))
        have htel : ∑ n ∈ Finset.Ico M N, ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹) =
            (M : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
          have h := sum_Ico_sub (fun k : ℕ ↦ (k : ℝ)⁻¹) hMN
          simpa only [Nat.cast_add, Nat.cast_one] using h
        calc ∑ n ∈ Finset.Ico M N, emTerm n * (1 - φ (n + 1))
            ≤ ∑ n ∈ Finset.Ico M N, ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹) := Finset.sum_le_sum hstep
          _ = (M : ℝ)⁻¹ - (N : ℝ)⁻¹ := htel
          _ ≤ (M : ℝ)⁻¹ := sub_le_self _ (by positivity)
          _ = 1 / (M : ℝ) := (one_div _).symm
          _ ≤ 2 * t ^ (-(1 / 2 : ℝ)) := hinv_M
      linarith
    have hdiff_le : Real.eulerMascheroniConstant - ∑' n : ℕ, emTerm n * φ (n + 1) ≤
        (Real.exp 4 * (2 * Real.pi) ^ 2 + 2) * t ^ (-(1 / 2 : ℝ)) := by
      refine le_of_tendsto hdiff_sum.tendsto_sum_nat ?_
      filter_upwards [eventually_ge_atTop M] with N hMN
      exact hbd_N N hMN
    have hdiff_nn : 0 ≤ Real.eulerMascheroniConstant - ∑' n : ℕ, emTerm n * φ (n + 1) := by
      rw [sub_nonneg, ← hasSum_emTerm.tsum_eq]
      exact hsum_emφ.tsum_le_tsum (fun n ↦ mul_le_of_le_one_right (emTerm_nonneg n)
        (hφ_lt1 _).le) hasSum_emTerm.summable
    rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    exact hdiff_le
  have hdisc_bd : ∀ N : ℕ, M ≤ N →
      |2 * (∑ n ∈ Finset.range N, φ (n + 1) * ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹) -
          ∫ x in (1 : ℝ)..((N : ℝ) + 1), (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t)| ≤
        C_disc * t ^ (-(1 / 2 : ℝ)) := fun N hMN ↦ by
    have hcont_g : ContinuousOn (fun x : ℝ ↦ (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t))
        (Ici (1 : ℝ)) := by
      refine (continuousOn_const.div continuousOn_id fun x hx ↦ ?_).mul ?_
      · have hx1 : (1 : ℝ) ≤ x := hx
        exact (by linarith : x ≠ 0)
      · refine continuousOn_gaussWeight.comp ?_ fun x hx ↦ ?_
        · fun_prop
        · have hx1 : (1 : ℝ) ≤ x := hx
          exact mem_Ioi.mpr (by positivity)
    have hint_N : ∀ N' : ℕ, ∫ x in (1 : ℝ)..((N' : ℝ) + 1),
          (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t) =
        ∑ n ∈ Finset.range N',
          ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t) := by
      intro N'
      induction N' with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hi1 : IntervalIntegrable
            (fun x : ℝ ↦ (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t))
            volume 1 ((k : ℝ) + 1) :=
          (hcont_g.mono fun x hx ↦ by
            rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)] at hx
            exact hx.1).intervalIntegrable
        have hi2 : IntervalIntegrable
            (fun x : ℝ ↦ (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t))
            volume ((k : ℝ) + 1) ((k : ℝ) + 2) :=
          (hcont_g.mono fun x hx ↦ by
            rw [uIcc_of_le (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)] at hx
            exact mem_Ici.mpr (by linarith [hx.1])).intervalIntegrable
        push_cast
        have h12 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
        rw [h12]
        exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have hstep_bd : ∀ n ∈ Finset.range N,
        0 ≤ φ (n + 1) * (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹) -
              (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2),
                x⁻¹ * gaussWeight (2 * Real.pi * x ^ 2 / t)) ∧
          φ (n + 1) * (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹) -
              (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2),
                x⁻¹ * gaussWeight (2 * Real.pi * x ^ 2 / t)) ≤
            (φ (n + 1) - φ (n + 2)) / ((n : ℝ) + 1) := fun n _ ↦ by
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle_n : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
      have hi_inv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume ((n : ℝ) + 1) ((n : ℝ) + 2) :=
        (continuousOn_inv₀.mono fun x hx ↦ by
          rw [uIcc_of_le hle_n] at hx; exact (by linarith [hx.1] : x ≠ 0)).intervalIntegrable
      have hi_gx : IntervalIntegrable
          (fun x : ℝ ↦ x⁻¹ * gaussWeight (2 * Real.pi * x ^ 2 / t))
          volume ((n : ℝ) + 1) ((n : ℝ) + 2) := by
        refine (ContinuousOn.mul (continuousOn_inv₀.mono fun x hx ↦ by
          rw [uIcc_of_le hle_n] at hx; exact (by linarith [hx.1] : x ≠ 0))
          (continuousOn_gaussWeight.comp (by fun_prop) fun x hx ↦ by
            rw [uIcc_of_le hle_n] at hx
            have hx_pos : 0 < x := by linarith [hx.1]
            exact mem_Ioi.mpr (by positivity))).intervalIntegrable
      have hmono_x : ∀ x ∈ Icc ((n : ℝ) + 1) ((n : ℝ) + 2),
          φ (n + 2) ≤ gaussWeight (2 * Real.pi * x ^ 2 / t) ∧
            gaussWeight (2 * Real.pi * x ^ 2 / t) ≤ φ (n + 1) := fun x hx ↦ by
        have hx_pos : 0 < x := by linarith [hx.1]
        have hlo : 2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t ≤ 2 * Real.pi * x ^ 2 / t := by
          gcongr; exact hx.1
        have hhi : 2 * Real.pi * x ^ 2 / t ≤ 2 * Real.pi * ((n : ℝ) + 2) ^ 2 / t := by
          gcongr; exact hx.2
        have hn1_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        have hn2_cast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
        refine ⟨?_, ?_⟩
        · dsimp only [φ]; rw [hn2_cast]
          exact antitoneOn_gaussWeight (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))
            hhi
        · dsimp only [φ]; rw [hn1_cast]
          exact antitoneOn_gaussWeight (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))
            hlo
      have hge0 : ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2),
            x⁻¹ * gaussWeight (2 * Real.pi * x ^ 2 / t) ≤
          φ (n + 1) * ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hle_n hi_gx (hi_inv.const_mul _) fun x hx ↦ ?_
        have hx_pos : 0 < x := by linarith [hx.1]
        rw [mul_comm (φ (n + 1))]
        exact mul_le_mul_of_nonneg_left (hmono_x x hx).2 (by positivity)
      have hle_diff :
          φ (n + 1) * (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹) -
            (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2),
              x⁻¹ * gaussWeight (2 * Real.pi * x ^ 2 / t)) ≤
          (φ (n + 1) - φ (n + 2)) / ((n : ℝ) + 1) := by
        have hlo : φ (n + 2) * (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹) ≤
            ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2),
              x⁻¹ * gaussWeight (2 * Real.pi * x ^ 2 / t) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hle_n (hi_inv.const_mul _) hi_gx fun x hx ↦ ?_
          have hx_pos : 0 < x := by linarith [hx.1]
          rw [mul_comm (φ (n + 2))]
          exact mul_le_mul_of_nonneg_left (hmono_x x hx).1 (by positivity)
        have hint_inv_le : ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹ ≤ ((n : ℝ) + 1)⁻¹ := by
          have h1 := intervalIntegral.integral_mono_on hle_n hi_inv intervalIntegrable_const
            fun x hx ↦ inv_anti₀ hn1_pos hx.1
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show ((n : ℝ) + 2 - ((n : ℝ) + 1)) * ((n : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹ by ring]
            at h1
          exact h1
        calc φ (n + 1) * (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹) -
              ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2),
                x⁻¹ * gaussWeight (2 * Real.pi * x ^ 2 / t)
            ≤ (φ (n + 1) - φ (n + 2)) * ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹ := by
              linarith
          _ ≤ (φ (n + 1) - φ (n + 2)) * ((n : ℝ) + 1)⁻¹ :=
              mul_le_mul_of_nonneg_left hint_inv_le (sub_nonneg.mpr (hφ_anti (by omega) (by omega)))
          _ = (φ (n + 1) - φ (n + 2)) / ((n : ℝ) + 1) := by rw [div_eq_mul_inv]
      exact ⟨sub_nonneg.mpr hge0, hle_diff⟩
    have hrew_int :
        2 * (∑ n ∈ Finset.range N, φ (n + 1) * ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹) -
          ∫ x in (1 : ℝ)..((N : ℝ) + 1), (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t) =
        2 * ∑ n ∈ Finset.range N,
          (φ (n + 1) * (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹) -
            ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2),
              x⁻¹ * gaussWeight (2 * Real.pi * x ^ 2 / t)) := by
      rw [hint_N N]
      have hmul2 : ∀ n : ℕ,
          ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t) =
            2 * ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2),
              x⁻¹ * gaussWeight (2 * Real.pi * x ^ 2 / t) := fun n ↦ by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        ring
      simp_rw [hmul2, ← Finset.mul_sum, Finset.sum_sub_distrib]
      ring
    rw [hrew_int]
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N,
        (φ (n + 1) * (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹) -
          ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2),
            x⁻¹ * gaussWeight (2 * Real.pi * x ^ 2 / t)) :=
      Finset.sum_nonneg fun n hn ↦ (hstep_bd n hn).1
    rw [abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hsum_nn]
    have hsum_k :
        ∑ n ∈ Finset.range N, (φ (n + 1) - φ (n + 2)) / ((n : ℝ) + 1) =
          ∑ k ∈ Finset.Ico 1 (N + 1), (φ k - φ (k + 1)) / (k : ℝ) := by
      refine Finset.sum_bij (fun n _ ↦ n + 1)
        (fun n hn ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
          by have := Finset.mem_Ico.mp hk; omega⟩)
        (fun n _ ↦ by push_cast; rfl)
    have hsplit_k : Finset.Ico 1 (N + 1) = Finset.Ico 1 M ∪ Finset.Ico M (N + 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj_k : Disjoint (Finset.Ico 1 M) (Finset.Ico M (N + 1)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_Ico] at h1 h2; omega
    have hhead_k : ∑ k ∈ Finset.Ico 1 M, (φ k - φ (k + 1)) / (k : ℝ) ≤
        (3 + 8 * Real.pi ^ 2 * Real.exp 4) * t ^ (-(1 / 2 : ℝ)) := by
      let ψ : ℕ → ℝ := fun k ↦ 1 - φ k
      have heq_ψ : ∀ k, (φ k - φ (k + 1)) / (k : ℝ) = (ψ (k + 1) - ψ k) / (k : ℝ) := fun k ↦ by
        dsimp only [ψ]; ring
      simp_rw [heq_ψ]
      rw [abel_sum_diff_inv hM2]
      have hψ_nn : ∀ k, 0 ≤ ψ k := fun k ↦ sub_nonneg.mpr (hφ_lt1 k).le
      have hψM : ψ M / ((M : ℝ) - 1) ≤ 3 * t ^ (-(1 / 2 : ℝ)) := by
        calc ψ M / ((M : ℝ) - 1) ≤ 1 / ((M : ℝ) - 1) :=
              div_le_div_of_nonneg_right (by dsimp [ψ]; linarith [hφ_pos M])
                (by
                  have hM2' : (2 : ℝ) ≤ M := by exact_mod_cast hM2
                  linarith)
          _ ≤ 3 * t ^ (-(1 / 2 : ℝ)) := hinv_Mm1
      have hsum_k2 : ∑ k ∈ Finset.Ico 2 M, ψ k * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤
          8 * Real.pi ^ 2 * Real.exp 4 * t ^ (-(1 / 2 : ℝ)) := by
        have hstep2 : ∀ k ∈ Finset.Ico 2 M,
            ψ k * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤
              8 * Real.pi ^ 2 * Real.exp 4 * (M : ℝ) ^ 2 / t ^ 2 := fun k hk ↦ by
          have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
          have hkM : k < M := (Finset.mem_Ico.mp hk).2
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
            have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
            linarith
          have h1 : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) ≤ 2 / (k : ℝ) ^ 2 := by
            have hhalf : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by
              have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
              linarith
            rw [show 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) by
              field_simp [hk_pos.ne', hkm1_pos.ne']; ring]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have h2 := hφ_bd k (by omega)
          have hk_le : (k : ℝ) ≤ M := by exact_mod_cast hkM.le
          calc ψ k * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))
              ≤ (Real.exp 4 * (2 * Real.pi) ^ 2 * (k : ℝ) ^ 4 / t ^ 2) * (2 / (k : ℝ) ^ 2) :=
                mul_le_mul h2 h1 (by
                  rw [one_div, one_div, sub_nonneg]; exact inv_anti₀ hkm1_pos (by linarith))
                  (by positivity)
            _ = 8 * Real.pi ^ 2 * Real.exp 4 * (k : ℝ) ^ 2 / t ^ 2 := by
                field_simp [hk_pos.ne']; ring
            _ ≤ 8 * Real.pi ^ 2 * Real.exp 4 * (M : ℝ) ^ 2 / t ^ 2 := by gcongr
        refine (Finset.sum_le_sum hstep2).trans ?_
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hM_ge_card : ((M - 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : M - 2 ≤ M)
        have hsq : (M : ℝ) ^ 2 ≤ t := by
          simpa [Real.sq_sqrt ht_pos.le] using pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_sqrt 2
        have hM3 : (M : ℝ) * (M : ℝ) ^ 2 / t ^ 2 ≤ t ^ (-(1 / 2 : ℝ)) := by
          have hcube : (M : ℝ) * (M : ℝ) ^ 2 ≤ Real.sqrt t * t :=
            mul_le_mul hM_le_sqrt hsq (by positivity) (Real.sqrt_nonneg t)
          calc (M : ℝ) * (M : ℝ) ^ 2 / t ^ 2
              ≤ (Real.sqrt t * t) / t ^ 2 := div_le_div_of_nonneg_right hcube (by positivity)
            _ = t ^ (-(1 / 2 : ℝ)) := by
                rw [Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow,
                  show (Real.sqrt t * t) / t ^ 2 = (Real.sqrt t * t) / (t * t) by ring,
                  mul_div_mul_right _ _ ht_pos.ne', Real.sqrt_eq_rpow]
                have hrt : t ^ (1 / 2 : ℝ) / t = (t ^ (1 / 2 : ℝ))⁻¹ := by
                  have hrt_sq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
                    rw [← Real.rpow_add ht_pos]; norm_num
                  field_simp [(Real.rpow_pos_of_pos ht_pos _).ne']
                  linarith
                rw [hrt, ← Real.sqrt_eq_rpow]
        calc ((M - 2 : ℕ) : ℝ) * (8 * Real.pi ^ 2 * Real.exp 4 * (M : ℝ) ^ 2 / t ^ 2)
            ≤ (M : ℝ) * (8 * Real.pi ^ 2 * Real.exp 4 * (M : ℝ) ^ 2 / t ^ 2) := by gcongr
          _ = 8 * Real.pi ^ 2 * Real.exp 4 * ((M : ℝ) * (M : ℝ) ^ 2 / t ^ 2) := by ring
          _ ≤ 8 * Real.pi ^ 2 * Real.exp 4 * t ^ (-(1 / 2 : ℝ)) := by gcongr
      linarith [hψ_nn 1]
    have htail_k : ∑ k ∈ Finset.Ico M (N + 1), (φ k - φ (k + 1)) / (k : ℝ) ≤
        2 * t ^ (-(1 / 2 : ℝ)) := by
      have hstep : ∀ k ∈ Finset.Ico M (N + 1),
          (φ k - φ (k + 1)) / (k : ℝ) ≤ (φ k - φ (k + 1)) / (M : ℝ) := fun k hk ↦ by
        have hkM : M ≤ k := (Finset.mem_Ico.mp hk).1
        have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hφ_anti (by omega) (by omega)))
          hM_pos (Nat.cast_le.mpr hkM)
      have htel : ∑ k ∈ Finset.Ico M (N + 1), (φ k - φ (k + 1)) = φ M - φ (N + 1) :=
        sum_Ico_sub φ (by omega)
      calc ∑ k ∈ Finset.Ico M (N + 1), (φ k - φ (k + 1)) / (k : ℝ)
          ≤ ∑ k ∈ Finset.Ico M (N + 1), (φ k - φ (k + 1)) / (M : ℝ) := Finset.sum_le_sum hstep
        _ = (∑ k ∈ Finset.Ico M (N + 1), (φ k - φ (k + 1))) / (M : ℝ) :=
            (Finset.sum_div _ _ _).symm
        _ = (φ M - φ (N + 1)) / (M : ℝ) := by rw [htel]
        _ ≤ 1 / (M : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [hφ_lt1 M, hφ_pos (N + 1)]) (by positivity)
        _ ≤ 2 * t ^ (-(1 / 2 : ℝ)) := hinv_M
    have hbd1 := Finset.sum_le_sum fun n hn ↦ (hstep_bd n hn).2
    rw [hsum_k, hsplit_k, Finset.sum_union hdisj_k] at hbd1
    have hfin : ∑ n ∈ Finset.range N, (φ (n + 1) * (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹) -
          ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹ * gaussWeight (2 * Real.pi * x ^ 2 / t)) ≤
        (3 + 8 * Real.pi ^ 2 * Real.exp 4 + 2) * t ^ (-(1 / 2 : ℝ)) := by linarith
    dsimp only [C_disc]
    linarith
  have hconv : Tendsto (fun N : ℕ ↦
      |2 * (∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * φ (n + 1)) -
        (Real.log (t / (2 * Real.pi)) + 2 * Real.eulerMascheroniConstant)|)
      atTop
      (𝓝 |secondMomentDiag t -
        (Real.log (t / (2 * Real.pi)) + 2 * Real.eulerMascheroniConstant)|) := by
    refine ((continuous_abs (G := ℝ)).tendsto _).comp (Tendsto.sub ?_ tendsto_const_nhds)
    rw [secondMomentDiag_def]
    have hdiag_t : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * φ (n + 1))
        atTop
        (𝓝 (∑' n : ℕ, ((n : ℝ) + 1)⁻¹ * gaussWeight (2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t))) := by
      simpa only [φ, Nat.cast_add, Nat.cast_one] using
        (summable_secondMomentDiagTerm ht_pos).hasSum.tendsto_sum_nat
    exact tendsto_const_nhds.mul hdiag_t
  have hrhs_conv : Tendsto (fun N : ℕ ↦
      2 * |∑ n ∈ Finset.range N, emTerm n * φ (n + 1) - ∑' n : ℕ, emTerm n * φ (n + 1)| +
        (C_em + C_disc + C_int) * t ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 ((C_em + C_disc + C_int) * t ^ (-(1 / 2 : ℝ)))) := by
    have h0 : Tendsto (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, emTerm n * φ (n + 1) - ∑' n : ℕ, emTerm n * φ (n + 1))
        atTop (𝓝 0) := by
      simpa only [sub_self] using
        hsum_emφ.hasSum.tendsto_sum_nat.sub_const (∑' n : ℕ, emTerm n * φ (n + 1))
    have h1 : Tendsto (fun N : ℕ ↦
        |∑ n ∈ Finset.range N, emTerm n * φ (n + 1) - ∑' n : ℕ, emTerm n * φ (n + 1)|)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero] using ((continuous_abs (G := ℝ)).tendsto 0).comp h0
    simpa only [mul_zero, zero_add] using (h1.const_mul 2).add tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hconv hrhs_conv ?_
  filter_upwards [eventually_ge_atTop (max M (Nat.ceil t))] with N hN
  have hMN : M ≤ N := (le_max_left _ _).trans hN
  have htN : t ≤ (N : ℝ) + 1 := by
    have ht_ceil : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
    have hN_cast : (Nat.ceil t : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hN)
    linarith
  have hsum_split :
      2 * (∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * φ (n + 1)) =
        2 * (∑ n ∈ Finset.range N, emTerm n * φ (n + 1)) +
        2 * (∑ n ∈ Finset.range N, φ (n + 1) * ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [emTerm_eq_sub_integral n]
    ring
  have hint_bd := gaussWeight_integral_eval h2pi_lt htN
  have hint_rpow : (Real.exp 4 * (2 * Real.pi) ^ 2 / 2) / t ^ 2 ≤ C_int * t ^ (-(1 / 2 : ℝ)) := by
    have hpow : t ^ (-2 : ℝ) ≤ t ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have hsq_eq : (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := by
      rw [Real.rpow_neg ht_pos.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [div_eq_mul_inv, hsq_eq]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hdisc := hdisc_bd N hMN
  rw [hsum_split]
  have hdecomp :
      2 * (∑ n ∈ Finset.range N, emTerm n * φ (n + 1)) +
          2 * (∑ n ∈ Finset.range N, φ (n + 1) * ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹) -
          (Real.log (t / (2 * Real.pi)) + 2 * Real.eulerMascheroniConstant) =
        2 * (∑ n ∈ Finset.range N, emTerm n * φ (n + 1) - ∑' n : ℕ, emTerm n * φ (n + 1)) +
          2 * (∑' n : ℕ, emTerm n * φ (n + 1) - Real.eulerMascheroniConstant) +
          (2 * (∑ n ∈ Finset.range N, φ (n + 1) * ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹) -
            ∫ x in (1 : ℝ)..((N : ℝ) + 1), (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t)) +
          ((∫ x in (1 : ℝ)..((N : ℝ) + 1), (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t)) -
            Real.log (t / (2 * Real.pi))) := by ring
  rw [hdecomp]
  have h1 := abs_add_le (2 * (∑ n ∈ Finset.range N, emTerm n * φ (n + 1) -
      ∑' n : ℕ, emTerm n * φ (n + 1)) + 2 * (∑' n : ℕ, emTerm n * φ (n + 1) -
      Real.eulerMascheroniConstant) +
      (2 * (∑ n ∈ Finset.range N, φ (n + 1) * ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹) -
        ∫ x in (1 : ℝ)..((N : ℝ) + 1), (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t)))
      ((∫ x in (1 : ℝ)..((N : ℝ) + 1), (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t)) -
        Real.log (t / (2 * Real.pi)))
  have h2 := abs_add_le (2 * (∑ n ∈ Finset.range N, emTerm n * φ (n + 1) -
      ∑' n : ℕ, emTerm n * φ (n + 1)) + 2 * (∑' n : ℕ, emTerm n * φ (n + 1) -
      Real.eulerMascheroniConstant))
      (2 * (∑ n ∈ Finset.range N, φ (n + 1) * ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x⁻¹) -
        ∫ x in (1 : ℝ)..((N : ℝ) + 1), (2 / x) * gaussWeight (2 * Real.pi * x ^ 2 / t))
  have h3 := abs_add_le (2 * (∑ n ∈ Finset.range N, emTerm n * φ (n + 1) -
      ∑' n : ℕ, emTerm n * φ (n + 1)))
      (2 * (∑' n : ℕ, emTerm n * φ (n + 1) - Real.eulerMascheroniConstant))
  have hem2 : |2 * (∑' n : ℕ, emTerm n * φ (n + 1) - Real.eulerMascheroniConstant)| ≤
      C_em * t ^ (-(1 / 2 : ℝ)) := by
    rw [abs_mul, abs_of_pos zero_lt_two]
    exact (mul_le_mul_of_nonneg_left hem_sub zero_le_two).trans_eq (by dsimp only [C_em]; ring)
  have htail2 : |2 * (∑ n ∈ Finset.range N, emTerm n * φ (n + 1) -
        ∑' n : ℕ, emTerm n * φ (n + 1))| =
      2 * |∑ n ∈ Finset.range N, emTerm n * φ (n + 1) - ∑' n : ℕ, emTerm n * φ (n + 1)| := by
    rw [abs_mul, abs_of_pos zero_lt_two]
  linarith [hint_bd.trans hint_rpow]

/-- Integrated asymptotic for the diagonal contribution to the second moment:
`∫ t in 1..T, secondMomentDiag t = T * log (T / (2π)) + (2 * γ₀ - 1) * T + O(T ^ (1 / 2))`. -/
theorem integral_secondMomentDiag_asymp :
    (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, secondMomentDiag t) -
      (T * Real.log (T / (2 * Real.pi)) + (2 * Real.eulerMascheroniConstant - 1) * T))
      =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) := by
  obtain ⟨C_pt, hC_pt, hpt⟩ := secondMomentDiag_pointwise_le
  let C_low : ℝ := |∫ t in (1 : ℝ)..625, secondMomentDiag t| +
    |∫ t in (1 : ℝ)..625, (Real.log (t / (2 * Real.pi)) + 2 * Real.eulerMascheroniConstant)| +
    |625 * Real.log (625 / (2 * Real.pi)) + (2 * Real.eulerMascheroniConstant - 1) * 625|
  refine IsBigO.of_bound (C_low + 2 * C_pt) ?_
  filter_upwards [eventually_ge_atTop (625 : ℝ)] with T hT
  have hT1 : 1 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hdiag_int1 : IntervalIntegrable secondMomentDiag volume 1 625 :=
    (continuousOn_secondMomentDiag.mono fun t ht ↦ by
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 625)] at ht
      exact mem_Ioi.mpr (by linarith [ht.1])).intervalIntegrable
  have hdiag_int2 : IntervalIntegrable secondMomentDiag volume 625 T :=
    (continuousOn_secondMomentDiag.mono fun t ht ↦ by
      rw [uIcc_of_le hT] at ht
      exact mem_Ioi.mpr (by linarith [ht.1])).intervalIntegrable
  let Lfun : ℝ → ℝ := fun t ↦ Real.log (t / (2 * Real.pi)) + 2 * Real.eulerMascheroniConstant
  have hL_cont : ContinuousOn Lfun (Ici (1 : ℝ)) := by
    refine ContinuousOn.add ((continuousOn_id.div_const _).log fun t ht ↦ ?_) continuousOn_const
    have ht1' : (1 : ℝ) ≤ t := ht
    dsimp only [id_eq]
    exact (div_pos (by linarith) (by positivity)).ne'
  have hL_int2 : IntervalIntegrable Lfun volume 625 T :=
    (hL_cont.mono fun t ht ↦ by
      rw [uIcc_of_le hT] at ht; exact mem_Ici.mpr (by linarith [ht.1])).intervalIntegrable
  have hL_eval : ∫ t in (625 : ℝ)..T, Lfun t =
      (T * Real.log (T / (2 * Real.pi)) + (2 * Real.eulerMascheroniConstant - 1) * T) -
        (625 * Real.log (625 / (2 * Real.pi)) + (2 * Real.eulerMascheroniConstant - 1) * 625) := by
    have hd : ∀ t ∈ uIcc (625 : ℝ) T,
        HasDerivAt (fun u : ℝ ↦
          u * Real.log (u / (2 * Real.pi)) + (2 * Real.eulerMascheroniConstant - 1) * u)
          (Lfun t) t := fun t ht ↦ by
      rw [uIcc_of_le hT] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlog_d : HasDerivAt (fun u : ℝ ↦ Real.log (u / (2 * Real.pi))) t⁻¹ t :=
        (((hasDerivAt_id t).div_const (2 * Real.pi)).log
          (div_pos ht_pos (by positivity)).ne').congr_deriv (by
            dsimp only [id_eq]
            field_simp [ht_pos.ne'])
      have hm := (hasDerivAt_id t).mul hlog_d
      have hlin := (hasDerivAt_id t).const_mul (2 * Real.eulerMascheroniConstant - 1)
      refine (hm.add hlin).congr_deriv ?_
      dsimp only [Lfun, id_eq]
      field_simp [ht_pos.ne']
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hL_int2
  have hsplit : ∫ t in (1 : ℝ)..T, secondMomentDiag t =
      (∫ t in (1 : ℝ)..625, secondMomentDiag t) + ∫ t in (625 : ℝ)..T, secondMomentDiag t :=
    (intervalIntegral.integral_add_adjacent_intervals hdiag_int1 hdiag_int2).symm
  have hdiff_tail : |∫ t in (625 : ℝ)..T, (secondMomentDiag t - Lfun t)| ≤
      2 * C_pt * T ^ (1 / 2 : ℝ) := by
    have h0_mem : (0 : ℝ) ∉ uIcc (625 : ℝ) T := by
      rw [uIcc_of_le hT]; intro h; linarith [h.1]
    have hrpow_int : IntervalIntegrable (fun t : ℝ ↦ C_pt * t ^ (-(1 / 2 : ℝ))) volume 625 T :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr h0_mem)).const_mul C_pt
    have h1 : |∫ t in (625 : ℝ)..T, (secondMomentDiag t - Lfun t)| ≤
        ∫ t in (625 : ℝ)..T, |secondMomentDiag t - Lfun t| :=
      intervalIntegral.abs_integral_le_integral_abs hT
    have h2 : ∫ t in (625 : ℝ)..T, |secondMomentDiag t - Lfun t| ≤
        ∫ t in (625 : ℝ)..T, C_pt * t ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hT (hdiag_int2.sub hL_int2).abs hrpow_int
        fun t ht ↦ hpt t ht.1
    have h3 : ∫ t in (625 : ℝ)..T, C_pt * t ^ (-(1 / 2 : ℝ)) ≤ 2 * C_pt * T ^ (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, h0_mem⟩)]
      norm_num
      have h625_nn : 0 ≤ (625 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
      nlinarith
    exact h1.trans (h2.trans h3)
  have hsub_int : (∫ t in (625 : ℝ)..T, secondMomentDiag t) - ∫ t in (625 : ℝ)..T, Lfun t =
      ∫ t in (625 : ℝ)..T, (secondMomentDiag t - Lfun t) :=
    (intervalIntegral.integral_sub hdiag_int2 hL_int2).symm
  have hCL_le : C_low ≤ C_low * T ^ (1 / 2 : ℝ) :=
    le_mul_of_one_le_right (by dsimp [C_low]; positivity) (Real.one_le_rpow hT1 (by norm_num))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hT_pos.le _), hsplit]
  have hrew :
      (∫ t in (1 : ℝ)..625, secondMomentDiag t) + (∫ t in (625 : ℝ)..T, secondMomentDiag t) -
        (T * Real.log (T / (2 * Real.pi)) + (2 * Real.eulerMascheroniConstant - 1) * T) =
      (∫ t in (1 : ℝ)..625, secondMomentDiag t) -
        (625 * Real.log (625 / (2 * Real.pi)) + (2 * Real.eulerMascheroniConstant - 1) * 625) +
        (∫ t in (625 : ℝ)..T, (secondMomentDiag t - Lfun t)) := by
    rw [← hsub_int, hL_eval]; ring
  rw [hrew]
  have habs_tri := abs_add_le
    ((∫ t in (1 : ℝ)..625, secondMomentDiag t) -
      (625 * Real.log (625 / (2 * Real.pi)) + (2 * Real.eulerMascheroniConstant - 1) * 625))
    (∫ t in (625 : ℝ)..T, (secondMomentDiag t - Lfun t))
  have habs_sub := abs_sub
    (∫ t in (1 : ℝ)..625, secondMomentDiag t)
    (625 * Real.log (625 / (2 * Real.pi)) + (2 * Real.eulerMascheroniConstant - 1) * 625)
  have hlow_bd : |∫ t in (1 : ℝ)..625, secondMomentDiag t| +
      |625 * Real.log (625 / (2 * Real.pi)) + (2 * Real.eulerMascheroniConstant - 1) * 625| ≤
      C_low := by
    dsimp only [C_low]; linarith [abs_nonneg (∫ t in (1 : ℝ)..625, Lfun t)]
  nlinarith

end Papers.arxiv_2411_05573
