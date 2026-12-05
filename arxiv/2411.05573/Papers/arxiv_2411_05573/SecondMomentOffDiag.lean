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
public import Papers.arxiv_2411_05573.SecondMomentAFE

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Off-Diagonal Contribution to the Second Moment of `ζ(1/2 + it)`

This module proves continuity of `secondMomentOffDiag` on `(0, ∞)` and establishes the integrated
off-diagonal cancellation bound `∫ t in 1..T, secondMomentOffDiag t = O(T ^ (1 / 2) * log T)`
via term-by-term integration by parts and splitting into `2a ≤ b` and `a < b < 2a` regimes,
supporting Ingham's (1926) second moment asymptotic in `Papers.arxiv_2411_05573.SecondMoment`.

## Main declarations

- `Papers.arxiv_2411_05573.continuousOn_secondMomentOffDiag`: continuity on `Set.Ioi 0`.
- `Papers.arxiv_2411_05573.integral_secondMomentOffDiag_isBigO`: integrated `O(T^(1/2) log T)`.

## Source correspondence

- `main.tex` (lines 251–254, proof of `\label{lem:TwistSecond}`):
  off-diagonal contribution to Ingham's (1926) second moment formula.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2411_05573

/-! ### Section 1: Continuity of `secondMomentOffDiag` on `(0, ∞)` -/

private lemma summable_nat_add_one_rpow_sm {α : ℝ} (hα : 1 < α) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α)) := by
  refine ((summable_nat_rpow_inv.mpr hα).comp_injective Nat.succ_injective).congr fun n ↦ ?_
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  simp only [Function.comp_def, Nat.cast_succ, Real.rpow_neg hn]

private lemma summable_prod_rpow_five_halves :
    Summable (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) *
      ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ))) :=
  (summable_nat_add_one_rpow_sm (by norm_num : (1 : ℝ) < 5 / 2)).mul_of_nonneg
    (summable_nat_add_one_rpow_sm (by norm_num : (1 : ℝ) < 5 / 2))
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)

private lemma continuousOn_secondMomentOffDiagTerm (p : ℕ × ℕ) (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ secondMomentOffDiagTerm t p) (Set.Ico a b) := by
  have heq : (fun t : ℝ ↦ secondMomentOffDiagTerm t p) = fun t : ℝ ↦
      if p.1 = p.2 then (0 : ℂ) else
        ((((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          cexp (((t * Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1)) : ℝ) : ℂ) * I) *
          (gaussWeight (2 * Real.pi * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / t) : ℂ) :=
    funext fun t ↦ secondMomentOffDiagTerm_def t p
  rw [heq]
  by_cases hp : p.1 = p.2
  · simp only [hp, ↓reduceIte]; exact continuousOn_const
  · simp only [hp, ↓reduceIte]
    refine (continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).mul ?_
    refine Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_gaussWeight.comp ?_ fun x hx ↦ ?_)
    · exact continuousOn_const.div continuousOn_id fun x hx ↦ (ha.trans_le hx.1).ne'
    · exact mem_Ioi.mpr (div_pos (by positivity) (ha.trans_le hx.1))

private lemma continuousOn_secondMomentOffDiagTerm_Icc (p : ℕ × ℕ) (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ secondMomentOffDiagTerm t p) (Set.Icc a b) :=
  (continuousOn_secondMomentOffDiagTerm p a (b + 1) ha).mono
    fun _ ht ↦ ⟨ht.1, by linarith [ht.2]⟩

/-- Continuity of `secondMomentOffDiag` on `(0, ∞)`. -/
private lemma continuousOn_secondMomentOffDiagTerm_Ioo (p : ℕ × ℕ) (U : ℝ) :
    ContinuousOn (fun t : ℝ ↦ secondMomentOffDiagTerm t p) (Ioo (0 : ℝ) U) := by
  intro t ht
  have hlo : 0 < t / 2 := by linarith [ht.1]
  have hnb : Ico (t / 2) U ∈ 𝓝[Ioo 0 U] t :=
    nhdsWithin_le_nhds (Filter.mem_of_superset (Ioo_mem_nhds (by linarith [ht.1]) ht.2)
      Ioo_subset_Ico_self)
  exact ((continuousOn_secondMomentOffDiagTerm p (t / 2) U hlo).continuousWithinAt
    ⟨by linarith [ht.1], ht.2⟩).mono_of_mem_nhdsWithin hnb

/-- Continuity of `secondMomentOffDiag` on `(0, ∞)`. -/
theorem continuousOn_secondMomentOffDiag : ContinuousOn secondMomentOffDiag (Ioi (0 : ℝ)) := by
  intro t₀ ht₀
  set T : ℝ := t₀ + 1
  have hsub_open : IsOpen (Ioo (0 : ℝ) T) := isOpen_Ioo
  have ht₀_mem : t₀ ∈ Ioo (0 : ℝ) T := ⟨ht₀, by dsimp only [T]; linarith⟩
  have hf_cont : ∀ p : ℕ × ℕ, ContinuousOn (fun t : ℝ ↦ secondMomentOffDiagTerm t p)
      (Ioo (0 : ℝ) T) := fun p ↦ continuousOn_secondMomentOffDiagTerm_Ioo p T
  let u : ℕ × ℕ → ℝ := fun p ↦
    (Real.exp 4 * T ^ 2 / (4 * Real.pi ^ 2)) *
      (((p.1 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ)))
  have hu_sum : Summable u := summable_prod_rpow_five_halves.mul_left _
  have hu_bd : ∀ p : ℕ × ℕ, ∀ t ∈ Ioo (0 : ℝ) T, ‖secondMomentOffDiagTerm t p‖ ≤ u p :=
    fun p t ht ↦ norm_secondMomentOffDiagTerm_le ht.1 ht.2.le p
  have htsum_cont : ContinuousOn (fun t : ℝ ↦ ∑' p : ℕ × ℕ, secondMomentOffDiagTerm t p)
      (Ioo (0 : ℝ) T) := continuousOn_tsum hf_cont hu_sum hu_bd
  have h2_cont : ContinuousOn secondMomentOffDiag (Ioo (0 : ℝ) T) :=
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn htsum_cont)).congr
      fun _ _ ↦ rfl
  exact (h2_cont.continuousAt (hsub_open.mem_nhds ht₀_mem)).continuousWithinAt

/-! ### Section 2: Elementary `p`-series, harmonic, and oscillatory IBP bounds -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
    linarith
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    rw [Real.exp_neg] at h1
    have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [lt_inv_comm₀ (by positivity) hp] at h1
    linarith
  exact (Real.lt_log_iff_exp_lt zero_lt_two |>.mpr h2).le

private lemma sum_inv_Icc_le_sm (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (max N 1 : ℕ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_succ : 1 ≤ k + 1 := by omega
      rw [max_eq_left hk1] at ih
      rw [Finset.sum_Icc_succ_top hk_succ, max_eq_left hk_succ]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr hk_succ
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp [hk1_pos.ne']; ring
      linarith

private lemma sum_inv_sqrt_Icc_le_sm (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hrp : ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, one_div]
    have hstep : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt n) := by
      rw [div_le_iff₀ hpos]
      have hsq : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt n ^ 2 = 1 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
          Nat.cast_add, Nat.cast_one]; ring
      nlinarith [Real.sqrt_nonneg (n : ℝ),
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ n) : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
    rw [hrp]; linarith

private lemma rpow_neg_le_sub_div {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (-α) ≤ (((n - 1 : ℕ) : ℝ) ^ (1 - α) - (n : ℝ) ^ (1 - α)) / (α - 1) := by
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h0_not : (0 : ℝ) ∉ uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ) := by
    rw [uIcc_of_le (by exact_mod_cast (by omega : n - 1 ≤ n))]
    intro h; linarith [h.1]
  have hint : ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-α) =
      (((n - 1 : ℕ) : ℝ) ^ (1 - α) - (n : ℝ) ^ (1 - α)) / (α - 1) := by
    rw [integral_rpow (Or.inr ⟨by linarith, h0_not⟩)]
    have h1 : -α + 1 = 1 - α := by ring
    have h2 : α - 1 = -(-α + 1) := by ring
    rw [h1, h2, div_neg]
    ring
  have hmono : (n : ℝ) ^ (-α) ≤ ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-α) := by
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
    have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
      linarith
    have hconst : (n : ℝ) ^ (-α) = ∫ _ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (n : ℝ) ^ (-α) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hsub1, one_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_rpow (Or.inr h0_not)) fun x hx ↦ ?_
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn1_pos hx.1) hx.2 (by linarith)
  exact hmono.trans_eq hint

private lemma tsum_rpow_neg_from_le {α : ℝ} (hα : 1 < α) {M : ℕ} (hM : 1 ≤ M) :
    (∑' k : ℕ, ((M + 1 + k : ℕ) : ℝ) ^ (-α)) ≤ (M : ℝ) ^ (1 - α) / (α - 1) := by
  have hsum : Summable (fun k : ℕ ↦ ((M + 1 + k : ℕ) : ℝ) ^ (-α)) := by
    refine ((Real.summable_nat_rpow_inv.mpr hα).comp_injective
      (show Function.Injective (fun k : ℕ ↦ M + 1 + k) from
        fun a b h ↦ by dsimp at h; omega)).congr fun k ↦ ?_
    dsimp [Function.comp_def]
    rw [Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div, one_div]
  refine hsum.tsum_le_of_sum_le fun s ↦ ?_
  set N : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range N := fun k hk ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hle1 : ∑ k ∈ s, ((M + 1 + k : ℕ) : ℝ) ^ (-α) ≤
      ∑ k ∈ Finset.range N, ((M + 1 + k : ℕ) : ℝ) ^ (-α) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have htele : ∑ k ∈ Finset.range N, ((M + 1 + k : ℕ) : ℝ) ^ (-α) ≤
      (((M : ℝ) ^ (1 - α) - ((M + N : ℕ) : ℝ) ^ (1 - α)) / (α - 1)) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep := rpow_neg_le_sub_div hα (n := M + 1 + m) (by omega)
      have hm1 : M + 1 + m - 1 = M + m := by omega
      have hm2 : M + 1 + m = M + (m + 1) := by omega
      rw [hm1] at hstep
      rw [hm2] at hstep ⊢
      have hadd :
          (((M : ℝ) ^ (1 - α) - ((M + m : ℕ) : ℝ) ^ (1 - α)) / (α - 1)) +
          (((M + m : ℕ) : ℝ) ^ (1 - α) - ((M + (m + 1) : ℕ) : ℝ) ^ (1 - α)) / (α - 1) =
          (((M : ℝ) ^ (1 - α) - ((M + (m + 1) : ℕ) : ℝ) ^ (1 - α)) / (α - 1)) := by ring
      linarith
  have hdrop : (((M : ℝ) ^ (1 - α) - ((M + N : ℕ) : ℝ) ^ (1 - α)) / (α - 1)) ≤
      (M : ℝ) ^ (1 - α) / (α - 1) :=
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)
  exact hle1.trans (htele.trans hdrop)

private lemma half_le_floor_of_one_le {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  by_cases h2 : x < 2
  · have h1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
    linarith
  · linarith [Nat.lt_floor_add_one x]

private lemma norm_integral_gaussWeight_mul_exp_I_le {c ω T : ℝ} (hc : 0 < c) (hω : ω ≠ 0)
    (hT : 1 ≤ T) :
    ‖∫ t in (1 : ℝ)..T,
      (gaussWeight (c / t) : ℂ) * cexp (((t * ω : ℝ) : ℂ) * I)‖ ≤
      3 * gaussWeight (c / T) / |ω| := by
  set u : ℝ → ℝ := fun t ↦ gaussWeight (c / t)
  set u' : ℝ → ℝ := fun t ↦
    ((2 * Real.sqrt Real.pi * (c / t))⁻¹ * Real.exp (-((Real.log (c / t)) ^ 2 / 4))) * (c / t ^ 2)
  set v : ℝ → ℂ := fun t ↦ -(I / (ω : ℂ)) * cexp (((t * ω : ℝ) : ℂ) * I)
  have hderiv_u : ∀ t ∈ Set.uIcc (1 : ℝ) T, HasDerivAt u (u' t) t := fun t ht ↦ by
    rw [uIcc_of_le hT] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hg := hasDerivAt_gaussWeight (div_pos hc ht_pos)
    have hdiv : HasDerivAt (fun x : ℝ ↦ c / x) (-(c / t ^ 2)) t := by
      refine ((hasDerivAt_inv ht_pos.ne').const_mul c).congr_deriv ?_
      ring
    refine (hg.comp t hdiv).congr_deriv ?_
    dsimp only [u']; ring
  have hderiv_v : ∀ t ∈ Set.uIcc (1 : ℝ) T,
      HasDerivAt v (cexp (((t * ω : ℝ) : ℂ) * I)) t := fun t _ ↦ by
    have harg : HasDerivAt (fun x : ℝ ↦ ((x * ω : ℝ) : ℂ) * I) ((ω : ℂ) * I) t := by
      have hreal : HasDerivAt (fun x : ℝ ↦ x * ω) ω t := by
        simpa using (hasDerivAt_id' t).mul_const ω
      exact (hreal.ofReal_comp).mul_const I
    refine ((harg.cexp).const_mul (-(I / (ω : ℂ)))).congr_deriv ?_
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    calc -(I / (ω : ℂ)) * (cexp (((t * ω : ℝ) : ℂ) * I) * ((ω : ℂ) * I))
        = (-(I * I) * ((ω : ℂ) / (ω : ℂ))) * cexp (((t * ω : ℝ) : ℂ) * I) := by ring
      _ = cexp (((t * ω : ℝ) : ℂ) * I) := by rw [Complex.I_mul_I, div_self hωc]; ring
  have hu'_cont : ContinuousOn u' (Set.Icc 1 T) := by
    have h_pos : ∀ t ∈ Set.Icc (1 : ℝ) T, 0 < t := fun t ht ↦ by linarith [ht.1]
    have hc_div : ContinuousOn (fun t : ℝ ↦ c / t) (Set.Icc 1 T) :=
      continuousOn_const.div continuousOn_id fun t ht ↦ (h_pos t ht).ne'
    have hlog : ContinuousOn (fun t : ℝ ↦ Real.log (c / t)) (Set.Icc 1 T) :=
      hc_div.log fun t ht ↦ (div_pos hc (h_pos t ht)).ne'
    have hfac1 : ContinuousOn (fun t : ℝ ↦ (2 * Real.sqrt Real.pi * (c / t))⁻¹) (Set.Icc 1 T) :=
      (continuousOn_const.mul hc_div).inv₀ fun t ht ↦ by
        have ht0 : 0 < t := h_pos t ht
        exact mul_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne')
          (div_pos hc ht0).ne'
    have hfac2 : ContinuousOn (fun t : ℝ ↦ Real.exp (-((Real.log (c / t)) ^ 2 / 4)))
        (Set.Icc 1 T) :=
      Real.continuous_exp.comp_continuousOn (((hlog.pow 2).div_const 4).neg)
    have hfac3 : ContinuousOn (fun t : ℝ ↦ c / t ^ 2) (Set.Icc 1 T) :=
      continuousOn_const.div (continuousOn_pow 2) fun t ht ↦ pow_ne_zero 2 (h_pos t ht).ne'
    exact (hfac1.mul hfac2).mul hfac3
  have hu'_int : IntervalIntegrable (fun t : ℝ ↦ (u' t : ℂ)) volume 1 T :=
    (Complex.continuous_ofReal.comp_continuousOn hu'_cont).intervalIntegrable_of_Icc hT
  have hv'_int : IntervalIntegrable (fun t : ℝ ↦ cexp (((t * ω : ℝ) : ℂ) * I)) volume 1 T :=
    (by fun_prop : Continuous fun t : ℝ ↦ cexp (((t * ω : ℝ) : ℂ) * I)).intervalIntegrable 1 T
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ (hderiv_u t ht).ofReal_comp) hderiv_v hu'_int hv'_int
  have hv_norm : ∀ t : ℝ, ‖v t‖ = |ω|⁻¹ := fun t ↦ by
    dsimp only [v]
    rw [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, one_div, mul_one]
  have hu_mono : u 1 ≤ u T := by
    dsimp only [u]
    refine antitoneOn_gaussWeight (mem_Ioi.mpr (div_pos hc (by linarith)))
      (mem_Ioi.mpr (div_pos hc zero_lt_one)) ?_
    exact div_le_div_of_nonneg_left hc.le zero_lt_one hT
  have hu_nn : ∀ t : ℝ, 0 ≤ u t := fun t ↦ (gaussWeight_pos _).le
  have hu'_nn : ∀ t ∈ Set.Icc (1 : ℝ) T, 0 ≤ u' t := fun t ht ↦ by
    have ht0 : 0 < t := by linarith [ht.1]
    dsimp only [u']; positivity
  have hint_u' : ∫ t in (1 : ℝ)..T, u' t = u T - u 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u (hu'_cont.intervalIntegrable_of_Icc hT)
  have hrem_bd : ‖∫ t in (1 : ℝ)..T, (u' t : ℂ) * v t‖ ≤ u T * |ω|⁻¹ := by
    have hdom_int : IntervalIntegrable (fun t : ℝ ↦ u' t * |ω|⁻¹) volume 1 T :=
      (hu'_cont.mul continuousOn_const).intervalIntegrable_of_Icc hT
    calc ‖∫ t in (1 : ℝ)..T, (u' t : ℂ) * v t‖
        ≤ ∫ t in (1 : ℝ)..T, u' t * |ω|⁻¹ := by
          refine intervalIntegral.norm_integral_le_of_norm_le hT
            (Eventually.of_forall fun t ht ↦ ?_) hdom_int
          have ht_Icc : t ∈ Set.Icc 1 T := Set.Ioc_subset_Icc_self ht
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu'_nn t ht_Icc), hv_norm]
      _ = (∫ t in (1 : ℝ)..T, u' t) * |ω|⁻¹ := intervalIntegral.integral_mul_const _ _
      _ = (u T - u 1) * |ω|⁻¹ := by rw [hint_u']
      _ ≤ u T * |ω|⁻¹ := mul_le_mul_of_nonneg_right (sub_le_self _ (hu_nn 1)) (by positivity)
  have hbdry_T : ‖(u T : ℂ) * v T‖ ≤ u T * |ω|⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu_nn T), hv_norm]
  have hbdry_1 : ‖(u 1 : ℂ) * v 1‖ ≤ u T * |ω|⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu_nn 1), hv_norm]
    exact mul_le_mul_of_nonneg_right hu_mono (by positivity)
  rw [hibp, div_eq_mul_inv]
  calc ‖(u T : ℂ) * v T - (u 1 : ℂ) * v 1 - ∫ t in (1 : ℝ)..T, (u' t : ℂ) * v t‖
      ≤ ‖(u T : ℂ) * v T - (u 1 : ℂ) * v 1‖ + ‖∫ t in (1 : ℝ)..T, (u' t : ℂ) * v t‖ :=
        norm_sub_le _ _
    _ ≤ (‖(u T : ℂ) * v T‖ + ‖(u 1 : ℂ) * v 1‖) +
          ‖∫ t in (1 : ℝ)..T, (u' t : ℂ) * v t‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ 3 * u T * |ω|⁻¹ := by linarith

/-! ### Section 3: Integrated off-diagonal cancellation `O(T ^ (1 / 2) * log T)` -/

private lemma norm_integral_offDiagTerm_le {T : ℝ} (hT : 1 ≤ T) {m n : ℕ} (hm : m < n) :
    ‖∫ t in (1 : ℝ)..T, secondMomentOffDiagTerm t (m, n)‖ ≤
      (3 * (max 1 (Real.exp 4 / (4 * Real.pi ^ 2)))) *
        ((((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          min 1 (T ^ 2 / (((m : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2)) /
            Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))) := by
  set a : ℝ := (m : ℝ) + 1
  set b : ℝ := (n : ℝ) + 1
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hab_lt : a < b := by dsimp [a, b]; exact_mod_cast Nat.succ_lt_succ hm
  set ω : ℝ := Real.log (b / a)
  have hω_pos : 0 < ω := Real.log_pos ((one_lt_div ha_pos).mpr hab_lt)
  have hc_pos : 0 < 2 * Real.pi * a * b := by positivity
  have hcongr : ∫ t in (1 : ℝ)..T, secondMomentOffDiagTerm t (m, n) =
      (((a * b) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ t in (1 : ℝ)..T,
          (gaussWeight (2 * Real.pi * a * b / t) : ℂ) * cexp (((t * ω : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [secondMomentOffDiagTerm_def]
    simp only [hm.ne, ↓reduceIte]
    dsimp only [a, b, ω]
    ring
  have hibp := norm_integral_gaussWeight_mul_exp_I_le hc_pos hω_pos.ne' hT
  rw [abs_of_pos hω_pos] at hibp
  set C_g : ℝ := max 1 (Real.exp 4 / (4 * Real.pi ^ 2))
  have hgw : gaussWeight (2 * Real.pi * a * b / T) ≤ C_g * min 1 (T ^ 2 / (a ^ 2 * b ^ 2)) := by
    by_cases hle : a * b ≤ T
    · have hmin : min 1 (T ^ 2 / (a ^ 2 * b ^ 2)) = 1 := min_eq_left (by
        rw [one_le_div (by positivity)]
        have hsq : (a * b) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
        linarith)
      rw [hmin, mul_one]
      exact (gaussWeight_lt_one _).le.trans (le_max_left _ _)
    · push Not at hle
      have hmin : min 1 (T ^ 2 / (a ^ 2 * b ^ 2)) = T ^ 2 / (a ^ 2 * b ^ 2) := min_eq_right (by
        rw [div_le_one (by positivity)]
        have hsq : T ^ 2 ≤ (a * b) ^ 2 := pow_le_pow_left₀ (by linarith) hle.le 2
        linarith)
      rw [hmin]
      have hTpos : 0 < T := by linarith
      have hgw2 := gaussWeight_le_exp_four_div_sq
        (show 0 < 2 * Real.pi * a * b / T from div_pos hc_pos hTpos)
      have heq : Real.exp 4 / (2 * Real.pi * a * b / T) ^ 2 =
          (Real.exp 4 / (4 * Real.pi ^ 2)) * (T ^ 2 / (a ^ 2 * b ^ 2)) := by
        field_simp [Real.pi_pos.ne', ha_pos.ne', hb_pos.ne', hTpos.ne']; ring
      rw [heq] at hgw2
      exact hgw2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [hcongr, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (a * b) ^ (-(1 / 2 : ℝ)) *
        ‖∫ t in (1 : ℝ)..T,
          (gaussWeight (2 * Real.pi * a * b / t) : ℂ) * cexp (((t * ω : ℝ) : ℂ) * I)‖
      ≤ (a * b) ^ (-(1 / 2 : ℝ)) * (3 * gaussWeight (2 * Real.pi * a * b / T) / ω) :=
        mul_le_mul_of_nonneg_left hibp (by positivity)
    _ ≤ (a * b) ^ (-(1 / 2 : ℝ)) * (3 * (C_g * min 1 (T ^ 2 / (a ^ 2 * b ^ 2))) / ω) := by
        gcongr
    _ = (3 * C_g) * ((a * b) ^ (-(1 / 2 : ℝ)) * min 1 (T ^ 2 / (a ^ 2 * b ^ 2)) / ω) := by
        ring

private lemma log_div_ge_sub_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) / b ≤ Real.log (b / a) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  rw [Real.log_div hb.ne' ha.ne']
  have h2 : 1 - a / b = (b - a) / b := by field_simp [hb.ne']
  linarith

private noncomputable def offDiagC₀ : ℝ := 3 * max 1 (Real.exp 4 / (4 * Real.pi ^ 2))

private lemma offDiagC₀_pos : 0 < offDiagC₀ := by dsimp [offDiagC₀]; positivity

private noncomputable def offDiagIntNorm (T : ℝ) (p : ℕ × ℕ) : ℝ :=
  ‖∫ t in (1 : ℝ)..T, secondMomentOffDiagTerm t p‖

private lemma offDiagIntNorm_nonneg (T : ℝ) (p : ℕ × ℕ) : 0 ≤ offDiagIntNorm T p := norm_nonneg _

private noncomputable def offDiagG (T : ℝ) (p : ℕ × ℕ) : ℝ :=
  if p.1 < p.2 then offDiagIntNorm T p else 0

private lemma offDiagG_nonneg (T : ℝ) (p : ℕ × ℕ) : 0 ≤ offDiagG T p := by
  dsimp [offDiagG]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]

private noncomputable def offDiagG₁ (T : ℝ) (p : ℕ × ℕ) : ℝ :=
  if 2 * (p.1 + 1) ≤ p.2 + 1 ∧ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ≤ T then offDiagG T p else 0

private noncomputable def offDiagG₂ (T : ℝ) (p : ℕ × ℕ) : ℝ :=
  if 2 * (p.1 + 1) ≤ p.2 + 1 ∧ T < ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) then offDiagG T p else 0

private noncomputable def offDiagG₃ (T : ℝ) (p : ℕ × ℕ) : ℝ :=
  if p.1 < p.2 ∧ p.2 + 1 < 2 * (p.1 + 1) ∧ p.1 + 1 ≤ ⌊Real.sqrt T⌋₊ then offDiagG T p
  else 0

private noncomputable def offDiagG₄ (T : ℝ) (p : ℕ × ℕ) : ℝ :=
  if p.1 < p.2 ∧ p.2 + 1 < 2 * (p.1 + 1) ∧ ⌊Real.sqrt T⌋₊ < p.1 + 1 then offDiagG T p
  else 0

private lemma offDiagIntNorm_le_dom {T : ℝ} (hT : 1 ≤ T) (p : ℕ × ℕ) :
    offDiagIntNorm T p ≤
      ((T - 1) * (Real.exp 4 * T ^ 2 / (4 * Real.pi ^ 2))) *
        (((p.1 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ))) := by
  dsimp only [offDiagIntNorm]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := T)
    (C := (Real.exp 4 * T ^ 2 / (4 * Real.pi ^ 2)) *
      (((p.1 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ))))
    fun t ht ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hT)]; ring)
  rw [uIoc_of_le hT] at ht
  exact norm_secondMomentOffDiagTerm_le (by linarith [ht.1]) ht.2 p

private lemma summable_offDiagIntNorm {T : ℝ} (hT : 1 ≤ T) : Summable (offDiagIntNorm T) :=
  (summable_prod_rpow_five_halves.mul_left _).of_nonneg_of_le
    (offDiagIntNorm_nonneg T) (offDiagIntNorm_le_dom hT)

private lemma summable_offDiagG {T : ℝ} (hT : 1 ≤ T) : Summable (offDiagG T) :=
  (summable_offDiagIntNorm hT).of_nonneg_of_le (offDiagG_nonneg T)
    fun p ↦ by dsimp [offDiagG]; split_ifs <;> [exact le_rfl; exact offDiagIntNorm_nonneg T p]

private lemma summable_offDiagG_sub {T : ℝ} (hT : 1 ≤ T) (gi : ℕ × ℕ → ℝ)
    (hgi : ∀ p, gi p = offDiagG T p ∨ gi p = 0) : Summable gi :=
  (summable_offDiagG hT).of_nonneg_of_le
    (fun p ↦ by rcases hgi p with h | h; · rw [h]; exact offDiagG_nonneg T p
                · rw [h])
    (fun p ↦ by rcases hgi p with h | h; · rw [h]
                · rw [h]; exact offDiagG_nonneg T p)

private lemma offDiagG_split (T : ℝ) (p : ℕ × ℕ) :
    offDiagG T p = offDiagG₁ T p + offDiagG₂ T p + offDiagG₃ T p + offDiagG₄ T p := by
  rcases p with ⟨m, n⟩
  dsimp [offDiagG, offDiagG₁, offDiagG₂, offDiagG₃, offDiagG₄]
  by_cases hmn : m < n
  · simp only [hmn, ↓reduceIte, true_and]
    by_cases h2 : 2 * (m + 1) ≤ n + 1
    · have h2n : ¬ n + 1 < 2 * (m + 1) := by omega
      simp only [h2, h2n, false_and, ite_false, add_zero]
      by_cases hT : ((m : ℝ) + 1) * ((n : ℝ) + 1) ≤ T
      · have hTn : ¬ T < ((m : ℝ) + 1) * ((n : ℝ) + 1) := not_lt.mpr hT
        simp [hT, hTn]
      · have hTn : T < ((m : ℝ) + 1) * ((n : ℝ) + 1) := lt_of_not_ge hT
        simp [hT, hTn]
    · have h2y : n + 1 < 2 * (m + 1) := by omega
      simp only [h2, h2y, false_and, ite_false, true_and, zero_add]
      by_cases hsq : m + 1 ≤ ⌊Real.sqrt T⌋₊
      · have hsqn : ¬ ⌊Real.sqrt T⌋₊ < m + 1 := by omega
        simp [hsq, hsqn]
      · have hsqn : ⌊Real.sqrt T⌋₊ < m + 1 := by omega
        simp [hsq, hsqn]
  · simp [hmn]

private lemma tsum_offDiagIntNorm_eq_two_tsum_offDiagG {T : ℝ} (hT : 1 ≤ T) :
    ∑' p : ℕ × ℕ, offDiagIntNorm T p = 2 * ∑' p : ℕ × ℕ, offDiagG T p := by
  have hf_sum := summable_offDiagIntNorm hT
  have hg_sum := summable_offDiagG hT
  have hf_diag : ∀ m : ℕ, offDiagIntNorm T (m, m) = 0 := fun m ↦ by
    simp [offDiagIntNorm, secondMomentOffDiagTerm_def]
  have hf_swap : ∀ p : ℕ × ℕ, offDiagIntNorm T p.swap = offDiagIntNorm T p := fun ⟨m, n⟩ ↦ by
    dsimp only [offDiagIntNorm, Prod.swap]
    have hf_int : IntervalIntegrable (fun t : ℝ ↦ secondMomentOffDiagTerm t (m, n))
        volume 1 T :=
      (continuousOn_secondMomentOffDiagTerm_Icc (m, n) 1 T zero_lt_one).intervalIntegrable_of_Icc
        hT
    have hconj : ∫ t in (1 : ℝ)..T, secondMomentOffDiagTerm t (n, m) =
        conj (∫ t in (1 : ℝ)..T, secondMomentOffDiagTerm t (m, n)) := by
      have hpt : ∀ t : ℝ, secondMomentOffDiagTerm t (n, m) =
          conj (secondMomentOffDiagTerm t (m, n)) := fun t ↦ by
        rw [secondMomentOffDiagTerm_def, secondMomentOffDiagTerm_def]
        by_cases hmn : m = n
        · simp [hmn]
        · have hnm : n ≠ m := Ne.symm hmn
          simp only [hnm, hmn, ↓reduceIte, map_mul, Complex.conj_ofReal]
          have ha : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hb : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hlog : Real.log (((m : ℝ) + 1) / ((n : ℝ) + 1)) =
              -Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1)) := by
            rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']; ring
          rw [show conj (cexp (((t * Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1)) : ℝ) : ℂ) * I)) =
              cexp (((t * Real.log (((m : ℝ) + 1) / ((n : ℝ) + 1)) : ℝ) : ℂ) * I) by
            rw [← Complex.exp_conj, hlog]; congr 1; simp]
          rw [mul_comm ((n : ℝ) + 1) ((m : ℝ) + 1),
            mul_right_comm (2 * Real.pi) ((n : ℝ) + 1) ((m : ℝ) + 1)]
      simp_rw [hpt]
      exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hf_int
    rw [hconj, Complex.norm_conj]
  set g' : ℕ × ℕ → ℝ := fun p ↦ if p.2 < p.1 then offDiagIntNorm T p else 0
  have hg'_sum : Summable g' := hf_sum.of_nonneg_of_le
    (fun p ↦ by dsimp [g']; split_ifs <;> [exact offDiagIntNorm_nonneg T p; exact le_rfl])
    (fun p ↦ by dsimp [g']; split_ifs <;> [exact le_rfl; exact offDiagIntNorm_nonneg T p])
  have hsplit : ∀ p : ℕ × ℕ, offDiagIntNorm T p = offDiagG T p + g' p := fun ⟨m, n⟩ ↦ by
    dsimp [offDiagG, g']
    rcases lt_trichotomy m n with h1 | h2 | h3
    · simp [h1, h1.asymm]
    · subst h2; simp [hf_diag m]
    · simp [h3, h3.asymm]
  have hg'_eq : ∑' p : ℕ × ℕ, g' p = ∑' p : ℕ × ℕ, offDiagG T p := by
    have hswap_eq : ∑' p : ℕ × ℕ, g' p = ∑' p : ℕ × ℕ, offDiagG T p.swap :=
      tsum_congr fun ⟨m, n⟩ ↦ by
        dsimp [offDiagG, g', Prod.swap]
        have h := hf_swap (m, n)
        dsimp only [Prod.swap] at h
        rw [h]
    rw [hswap_eq]
    exact (Equiv.prodComm ℕ ℕ).tsum_eq (offDiagG T)
  rw [tsum_congr hsplit, hg_sum.tsum_add hg'_sum, hg'_eq]; ring

private lemma tsum_offDiagG₁_le {T : ℝ} (hT : 4 ≤ T) :
    ∑' p : ℕ × ℕ, offDiagG₁ T p ≤ (12 * offDiagC₀) * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
  have hT1 : 1 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hflT1 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT1)
  let S₁ : Finset (ℕ × ℕ) := Finset.Icc 0 (⌊T⌋₊ - 1) ×ˢ Finset.Icc 0 (⌊T⌋₊ - 1)
  have hvan : ∀ p : ℕ × ℕ, p ∉ S₁ → offDiagG₁ T p = 0 := fun ⟨m, n⟩ hp ↦ by
    dsimp only [offDiagG₁]
    split_ifs with hc
    · exfalso
      have hm1 : ((m + 1 : ℕ) : ℝ) ≤ T := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        push_cast; nlinarith [hc.2]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≤ T := by
        have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        push_cast; nlinarith [hc.2]
      exact hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
        have := Nat.le_floor hm1; omega⟩,
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, by have := Nat.le_floor hn1; omega⟩⟩)
    · rfl
  rw [tsum_eq_sum hvan]
  set S_ab : Finset (ℕ × ℕ) := Finset.Icc 1 ⌊T⌋₊ ×ˢ Finset.Icc 1 ⌊T⌋₊
  have hbij : ∑ p ∈ S₁, offDiagG₁ T p ≤ ∑ q ∈ S_ab,
      if (q.1 : ℝ) * (q.2 : ℝ) ≤ T then
        (2 * offDiagC₀) * ((q.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (q.2 : ℝ) ^ (-(1 / 2 : ℝ)))
      else 0 := by
    have hsum_eq : ∑ p ∈ S₁, offDiagG₁ T p = ∑ q ∈ S_ab, offDiagG₁ T (q.1 - 1, q.2 - 1) :=
      Finset.sum_bij (fun p _ ↦ (p.1 + 1, p.2 + 1))
        (fun ⟨m, n⟩ hp ↦ by
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
        (fun ⟨m₁, n₁⟩ _ ⟨m₂, n₂⟩ _ h ↦ by
          have := Prod.mk.inj h; exact Prod.ext (by omega) (by omega))
        (fun ⟨a, b⟩ hq ↦ by
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq
          exact ⟨(a - 1, b - 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Prod.ext (by omega) (by omega)⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_eq]
    refine Finset.sum_le_sum fun ⟨a, b⟩ hq ↦ ?_
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq
    have ha1 : 1 ≤ a := hq.1.1; have hb1 : 1 ≤ b := hq.2.1
    have hC0_nn : 0 ≤ offDiagC₀ := offDiagC₀_pos.le
    dsimp only [offDiagG₁, offDiagG]
    have hcast_a : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by
      exact_mod_cast (by omega : a - 1 + 1 = a)
    have hcast_b : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by
      exact_mod_cast (by omega : b - 1 + 1 = b)
    rw [hcast_a, hcast_b, show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
    by_cases hcond : 2 * a ≤ b ∧ (a : ℝ) * (b : ℝ) ≤ T
    · have hmn : a - 1 < b - 1 := by omega
      simp only [hcond, hmn, ↓reduceIte]
      have hterm : offDiagIntNorm T (a - 1, b - 1) ≤ offDiagC₀ * (((a : ℝ) * (b : ℝ)) ^
          (-(1 / 2 : ℝ)) * min 1 (T ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) /
            Real.log ((b : ℝ) / (a : ℝ))) := by
        simpa only [offDiagIntNorm, offDiagC₀, hcast_a, hcast_b] using
          norm_integral_offDiagTerm_le hT1 hmn
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
        half_le_log_two.trans (Real.log_le_log zero_lt_two (by
          rw [le_div_iff₀ (Nat.cast_pos.mpr ha1)]; exact_mod_cast hcond.1))
      have hmin1 : min 1 (T ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) ≤ 1 := min_le_left _ _
      have hrpow : ((a : ℝ) * (b : ℝ)) ^ (-(1 / 2 : ℝ)) =
          (a : ℝ) ^ (-(1 / 2 : ℝ)) * (b : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc offDiagIntNorm T (a - 1, b - 1)
          ≤ offDiagC₀ * (((a : ℝ) * (b : ℝ)) ^ (-(1 / 2 : ℝ)) *
              min 1 (T ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) /
                Real.log ((b : ℝ) / (a : ℝ))) := hterm
        _ ≤ offDiagC₀ * (((a : ℝ) ^ (-(1 / 2 : ℝ)) * (b : ℝ) ^ (-(1 / 2 : ℝ))) * 1 / (1 / 2)) := by
            rw [hrpow]; gcongr
        _ = (2 * offDiagC₀) * ((a : ℝ) ^ (-(1 / 2 : ℝ)) * (b : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
    · simp only [hcond, ↓reduceIte]
      split_ifs <;> [positivity; exact le_rfl]
  have hinner : ∑ q ∈ S_ab,
        (if (q.1 : ℝ) * (q.2 : ℝ) ≤ T then
          (2 * offDiagC₀) * ((q.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (q.2 : ℝ) ^ (-(1 / 2 : ℝ)))
        else 0) ≤ (12 * offDiagC₀) * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
    rw [Finset.sum_product]
    calc ∑ a ∈ Finset.Icc 1 ⌊T⌋₊, ∑ b ∈ Finset.Icc 1 ⌊T⌋₊,
          (if (a : ℝ) * (b : ℝ) ≤ T then
            (2 * offDiagC₀) * ((a : ℝ) ^ (-(1 / 2 : ℝ)) * (b : ℝ) ^ (-(1 / 2 : ℝ)))
          else 0)
        ≤ ∑ a ∈ Finset.Icc 1 ⌊T⌋₊,
            (2 * offDiagC₀) * (a : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt (T / (a : ℝ))) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
          have hle_sum : ∑ b ∈ Finset.Icc 1 ⌊T⌋₊,
                (if (a : ℝ) * (b : ℝ) ≤ T then
                  (2 * offDiagC₀) * ((a : ℝ) ^ (-(1 / 2 : ℝ)) * (b : ℝ) ^ (-(1 / 2 : ℝ)))
                else 0) ≤
              ∑ b ∈ Finset.Icc 1 ⌊T / (a : ℝ)⌋₊,
                (2 * offDiagC₀) * (a : ℝ) ^ (-(1 / 2 : ℝ)) * (b : ℝ) ^ (-(1 / 2 : ℝ)) := by
            have hsub : (Finset.Icc (1 : ℕ) ⌊T⌋₊).filter
                (fun b : ℕ ↦ (a : ℝ) * (b : ℝ) ≤ T) ⊆
                Finset.Icc 1 ⌊T / (a : ℝ)⌋₊ := fun b hb ↦ by
              rw [Finset.mem_filter, Finset.mem_Icc] at hb
              exact Finset.mem_Icc.mpr ⟨hb.1.1,
                Nat.le_floor ((le_div_iff₀ ha_pos).mpr (by linarith [hb.2]))⟩
            rw [← Finset.sum_filter (p := fun b : ℕ ↦ (a : ℝ) * (b : ℝ) ≤ T)]
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ ↦ by have := offDiagC₀_pos.le; positivity)).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ by ring)
          have hC0_nn : 0 ≤ offDiagC₀ := offDiagC₀_pos.le
          calc ∑ b ∈ Finset.Icc 1 ⌊T⌋₊, _
              ≤ (2 * offDiagC₀) * (a : ℝ) ^ (-(1 / 2 : ℝ)) *
                  ∑ b ∈ Finset.Icc 1 ⌊T / (a : ℝ)⌋₊, (b : ℝ) ^ (-(1 / 2 : ℝ)) :=
                hle_sum.trans_eq (by rw [← Finset.mul_sum])
            _ ≤ (2 * offDiagC₀) * (a : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt ⌊T / (a : ℝ)⌋₊) := by
                gcongr; exact sum_inv_sqrt_Icc_le_sm _
            _ ≤ (2 * offDiagC₀) * (a : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt (T / (a : ℝ))) := by
                gcongr; exact Nat.floor_le (div_nonneg hT_pos.le ha_pos.le)
      _ = (4 * offDiagC₀ * T ^ (1 / 2 : ℝ)) * ∑ a ∈ Finset.Icc 1 ⌊T⌋₊, (1 : ℝ) / (a : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
          rw [Real.sqrt_div hT_pos.le, ← Real.sqrt_eq_rpow,
            Real.rpow_neg ha_pos.le, ← Real.sqrt_eq_rpow]
          field_simp [ha_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne']
          rw [Real.sq_sqrt ha_pos.le]; ring
      _ ≤ (4 * offDiagC₀ * T ^ (1 / 2 : ℝ)) * (1 + Real.log (max ⌊T⌋₊ 1 : ℕ)) := by
          have := offDiagC₀_pos.le; gcongr; exact sum_inv_Icc_le_sm _
      _ ≤ (4 * offDiagC₀ * T ^ (1 / 2 : ℝ)) * (1 + Real.log T) := by
          have hmax : (max ⌊T⌋₊ 1 : ℕ) = ⌊T⌋₊ := max_eq_left hflT1
          have := offDiagC₀_pos.le
          rw [hmax]; gcongr; exact Nat.floor_le hT_pos.le
      _ ≤ (12 * offDiagC₀) * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
          have hprod : 0 ≤ offDiagC₀ * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
            have := offDiagC₀_pos.le; have := Real.log_nonneg hT1; positivity
          linarith
  exact hbij.trans hinner

private lemma tsum_offDiagG₂_le {T : ℝ} (hT : 4 ≤ T) (hg₂ : Summable (offDiagG₂ T)) :
    ∑' p : ℕ × ℕ, offDiagG₂ T p ≤ (64 * offDiagC₀) * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
  have hT1 : 1 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hfl1 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT1)
  have hC0_nn : 0 ≤ offDiagC₀ := offDiagC₀_pos.le
  have hinner_bd : ∀ m : ℕ, ∑' n : ℕ, offDiagG₂ T (m, n) ≤
      if m + 1 ≤ ⌊T⌋₊ then
        (8 * offDiagC₀ * T ^ (1 / 2 : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1))
      else (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * (5 / 3) := fun m ↦ by
    have ha_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hterm_le : ∀ n : ℕ, offDiagG₂ T (m, n) ≤
        if T < ((m : ℝ) + 1) * ((n : ℝ) + 1) then
          (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) *
            ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ))
        else 0 := fun n ↦ by
      dsimp only [offDiagG₂, offDiagG]
      by_cases hcond : 2 * (m + 1) ≤ n + 1 ∧ T < ((m : ℝ) + 1) * ((n : ℝ) + 1)
      · have hmn : m < n := by omega
        simp only [hcond, hmn, ↓reduceIte]
        have hterm : offDiagIntNorm T (m, n) ≤ offDiagC₀ * ((((m : ℝ) + 1) * ((n : ℝ) + 1)) ^
            (-(1 / 2 : ℝ)) * min 1 (T ^ 2 / (((m : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2)) /
              Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))) := by
          simpa only [offDiagIntNorm, offDiagC₀] using norm_integral_offDiagTerm_le hT1 hmn
        have hb_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1)) :=
          half_le_log_two.trans (Real.log_le_log zero_lt_two (by
            rw [le_div_iff₀ ha_pos]; exact_mod_cast hcond.1))
        have hmin : min 1 (T ^ 2 / (((m : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2)) ≤
            T ^ 2 / (((m : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) := min_le_right _ _
        have hrpow1 : (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            (T ^ 2 / (((m : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2)) =
            T ^ 2 * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by
          have ha2 : ((m : ℝ) + 1) ^ 2 = ((m : ℝ) + 1) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
          have hb2 : ((n : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
          have h52 : -(1 / 2 : ℝ) + -(2 : ℝ) = -(5 / 2 : ℝ) := by norm_num
          rw [Real.mul_rpow ha_pos.le hb_pos.le, ha2, hb2]
          calc (((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) *
                (T ^ 2 / (((m : ℝ) + 1) ^ (2 : ℝ) * ((n : ℝ) + 1) ^ (2 : ℝ)))
              = T ^ 2 * (((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((m : ℝ) + 1) ^ (-(2 : ℝ))) *
                  (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(2 : ℝ))) := by
                simp_rw [Real.rpow_neg ha_pos.le, Real.rpow_neg hb_pos.le]; ring
            _ = T ^ 2 * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by
                rw [← Real.rpow_add ha_pos, ← Real.rpow_add hb_pos, h52]
        calc offDiagIntNorm T (m, n)
            ≤ offDiagC₀ * ((((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                min 1 (T ^ 2 / (((m : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2)) /
                  Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))) := hterm
          _ ≤ offDiagC₀ * ((((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                (T ^ 2 / (((m : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2)) / (1 / 2)) := by gcongr
          _ = (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) *
                ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by rw [mul_div_assoc', hrpow1]; ring
      · simp only [hcond, ↓reduceIte]
        split_ifs <;> [positivity; exact le_rfl]
    have hm_sum : Summable (fun n : ℕ ↦ offDiagG₂ T (m, n)) :=
      hg₂.comp_injective (fun a b h ↦ congrArg Prod.snd h)
    by_cases hm_le : m + 1 ≤ ⌊T⌋₊
    · simp only [hm_le, ↓reduceIte]
      set M : ℕ := ⌊T / ((m : ℝ) + 1)⌋₊
      have hm_T : (m : ℝ) + 1 ≤ T := by
        have : ((m + 1 : ℕ) : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast hm_le
        have hfl := Nat.floor_le hT_pos.le
        push_cast at this; linarith
      have hTM : 1 ≤ T / ((m : ℝ) + 1) := (one_le_div ha_pos).mpr hm_T
      have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hTM)
      have hshift : ∀ n : ℕ, n < M → offDiagG₂ T (m, n) = 0 := fun n hn ↦ by
        dsimp only [offDiagG₂]
        split_ifs with hc
        · exfalso
          have hn_le : ((n + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ M)
          have hMf : (M : ℝ) ≤ T / ((m : ℝ) + 1) :=
            Nat.floor_le (div_nonneg hT_pos.le ha_pos.le)
          have hprod := (le_div_iff₀ ha_pos).mp (hn_le.trans hMf)
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
          rw [hcast] at hprod; nlinarith [hc.2]
        · rfl
      have htsum_shift : ∑' n : ℕ, offDiagG₂ T (m, n) = ∑' k : ℕ, offDiagG₂ T (m, M + k) := by
        rw [← hm_sum.sum_add_tsum_nat_add M, Finset.sum_eq_zero fun n hn ↦
          hshift n (Finset.mem_range.mp hn), zero_add]
        exact tsum_congr fun k ↦ by rw [Nat.add_comm]
      have hmaj_sum : Summable (fun k : ℕ ↦
          (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) *
            ((M + 1 + k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) :=
        (((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 2)).comp_injective
          (i := fun k : ℕ ↦ M + 1 + k) (fun _ _ h ↦ Nat.add_left_cancel h)).mul_left _).congr
          fun _ ↦ by dsimp [Function.comp_def]; rw [Real.rpow_neg (Nat.cast_nonneg _)]
      have hcomp_sum : Summable (fun k : ℕ ↦ offDiagG₂ T (m, M + k)) :=
        hm_sum.comp_injective (fun a b h ↦ Nat.add_left_cancel h)
      have htele := tsum_rpow_neg_from_le (α := 5 / 2) (by norm_num) hM1
      have hM_lo : (M : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          2 ^ (3 / 2 : ℝ) * T ^ (-(3 / 2 : ℝ)) * ((m : ℝ) + 1) ^ (3 / 2 : ℝ) := by
        have hhalf := half_le_floor_of_one_le hTM
        have h1 : (M : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (T / ((m : ℝ) + 1) / 2) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        have h2 : (T / ((m : ℝ) + 1) / 2) ^ (-(3 / 2 : ℝ)) =
            2 ^ (3 / 2 : ℝ) * T ^ (-(3 / 2 : ℝ)) * ((m : ℝ) + 1) ^ (3 / 2 : ℝ) := by
          rw [div_div, Real.div_rpow hT_pos.le (by positivity),
            Real.mul_rpow (by positivity) zero_le_two,
            Real.rpow_neg hT_pos.le, Real.rpow_neg (by positivity), Real.rpow_neg zero_le_two]
          field_simp [(Real.rpow_pos_of_pos hT_pos _).ne',
            (Real.rpow_pos_of_pos ha_pos _).ne', (Real.rpow_pos_of_pos zero_lt_two _).ne']
        exact h1.trans_eq h2
      calc ∑' n : ℕ, offDiagG₂ T (m, n)
          = ∑' k : ℕ, offDiagG₂ T (m, M + k) := htsum_shift
        _ ≤ ∑' k : ℕ, (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) *
              ((M + 1 + k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := by
            refine hcomp_sum.tsum_le_tsum (fun k ↦ ?_) hmaj_sum
            refine (hterm_le (M + k)).trans ?_
            split_ifs
            · exact le_of_eq (by push_cast; ring_nf)
            · positivity
        _ = (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) *
              ∑' k : ℕ, ((M + 1 + k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := tsum_mul_left
        _ ≤ (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) *
              ((M : ℝ) ^ (-(3 / 2 : ℝ)) / (3 / 2 : ℝ)) := by
            gcongr
            simpa [show (1 : ℝ) - 5 / 2 = -(3 / 2 : ℝ) by norm_num,
              show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] using htele
        _ ≤ (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) *
              ((2 ^ (3 / 2 : ℝ) * T ^ (-(3 / 2 : ℝ)) * ((m : ℝ) + 1) ^ (3 / 2 : ℝ)) /
                (3 / 2 : ℝ)) := by gcongr
        _ ≤ (8 * offDiagC₀ * T ^ (1 / 2 : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1)) := by
            have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans_eq (by norm_num)
            have hT_half : T ^ 2 * T ^ (-(3 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast T 2, ← Real.rpow_add hT_pos]; push_cast; norm_num
            have hm_inv : ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((m : ℝ) + 1) ^ (3 / 2 : ℝ) =
                1 / ((m : ℝ) + 1) := by
              rw [← Real.rpow_add ha_pos, show -(5 / 2 : ℝ) + 3 / 2 = -1 by norm_num,
                Real.rpow_neg_one, one_div]
            have hrew :
                (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) *
                  ((2 ^ (3 / 2 : ℝ) * T ^ (-(3 / 2 : ℝ)) * ((m : ℝ) + 1) ^ (3 / 2 : ℝ)) /
                    (3 / 2 : ℝ)) =
                (4 / 3 * (2 : ℝ) ^ (3 / 2 : ℝ)) * offDiagC₀ * (T ^ 2 * T ^ (-(3 / 2 : ℝ))) *
                  (((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((m : ℝ) + 1) ^ (3 / 2 : ℝ)) := by ring
            rw [hrew, hT_half, hm_inv]
            have hcoeff : 4 / 3 * (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 8 := by linarith
            calc (4 / 3 * (2 : ℝ) ^ (3 / 2 : ℝ)) * offDiagC₀ * T ^ (1 / 2 : ℝ) *
                  (1 / ((m : ℝ) + 1))
                ≤ 8 * offDiagC₀ * T ^ (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1)) := by gcongr
              _ = _ := by ring
    · simp only [hm_le, ↓reduceIte]
      have hmaj_sum : Summable (fun n : ℕ ↦
          (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) *
            ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ))) :=
        (summable_nat_add_one_rpow_sm (by norm_num : (1 : ℝ) < 5 / 2)).mul_left _
      have h52_tsum : ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) ≤ 5 / 3 := by
        have hsum52 := summable_nat_add_one_rpow_sm (by norm_num : (1 : ℝ) < 5 / 2)
        rw [← hsum52.sum_add_tsum_nat_add 1, Finset.sum_range_one, Nat.cast_zero, zero_add,
          Real.one_rpow]
        have htele1 := tsum_rpow_neg_from_le (α := 5 / 2) (by norm_num) (M := 1) le_rfl
        have hcongr : ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + 1) ^ (-(5 / 2 : ℝ)) =
            ∑' k : ℕ, ((1 + 1 + k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) :=
          tsum_congr fun k ↦ by push_cast; ring_nf
        rw [hcongr]
        have h13 : ((1 : ℕ) : ℝ) ^ (1 - (5 / 2 : ℝ)) / (5 / 2 - 1) = 2 / 3 := by norm_num
        linarith [htele1.trans_eq h13]
      calc ∑' n : ℕ, offDiagG₂ T (m, n)
          ≤ ∑' n : ℕ, (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) *
              ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by
            refine hm_sum.tsum_le_tsum (fun n ↦ ?_) hmaj_sum
            refine (hterm_le n).trans ?_
            split_ifs
            · exact le_rfl
            · positivity
        _ = (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) *
              ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := tsum_mul_left
        _ ≤ (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * (5 / 3) := by gcongr
  have houter_sum : Summable (fun m : ℕ ↦ ∑' n : ℕ, offDiagG₂ T (m, n)) := hg₂.prod
  have hmaj_outer : Summable (fun m : ℕ ↦
      if m + 1 ≤ ⌊T⌋₊ then
        (8 * offDiagC₀ * T ^ (1 / 2 : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1))
      else (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * (5 / 3)) := by
    refine (((summable_nat_add_one_rpow_sm (by norm_num : (1 : ℝ) < 5 / 2)).mul_left
      (2 * offDiagC₀ * T ^ 2)).mul_right (5 / 3)).congr_cofinite ?_
    filter_upwards [(Finset.range ⌊T⌋₊).finite_toSet.compl_mem_cofinite] with m hm
    have hgt : ¬(m + 1 ≤ ⌊T⌋₊) := by simp at hm; omega
    simp [hgt]
  have htsum_outer := houter_sum.tsum_le_tsum hinner_bd hmaj_outer
  have hsplit_maj :
      (∑' m : ℕ, if m + 1 ≤ ⌊T⌋₊ then
          (8 * offDiagC₀ * T ^ (1 / 2 : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1))
        else (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * (5 / 3)) =
      (∑ m ∈ Finset.range ⌊T⌋₊, (8 * offDiagC₀ * T ^ (1 / 2 : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1))) +
      ∑' k : ℕ, (2 * offDiagC₀ * T ^ 2) * ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) * (5 / 3) := by
    rw [← hmaj_outer.sum_add_tsum_nat_add ⌊T⌋₊]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm; simp only [show m + 1 ≤ ⌊T⌋₊ by omega, ↓reduceIte]
    · refine tsum_congr fun k ↦ ?_
      simp only [show ¬(k + ⌊T⌋₊ + 1 ≤ ⌊T⌋₊) by omega, ↓reduceIte]
      push_cast; ring_nf
  have hfin_bd :
      (∑ m ∈ Finset.range ⌊T⌋₊, (8 * offDiagC₀ * T ^ (1 / 2 : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1))) ≤
        (8 * offDiagC₀ * T ^ (1 / 2 : ℝ)) * (1 + Real.log T) := by
    rw [← Finset.mul_sum]
    have hbij : ∑ m ∈ Finset.range ⌊T⌋₊, (1 : ℝ) / ((m : ℝ) + 1) =
        ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (1 : ℝ) / (k : ℝ) :=
      Finset.sum_bij (fun m _ ↦ m + 1)
        (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
          by rw [Finset.mem_Icc] at hk; omega⟩)
        (fun m _ ↦ by push_cast; rfl)
    rw [hbij]
    have hharm := sum_inv_Icc_le_sm ⌊T⌋₊
    rw [max_eq_left hfl1] at hharm
    have hfl_le : Real.log (⌊T⌋₊ : ℝ) ≤ Real.log T :=
      Real.log_le_log (Nat.cast_pos.mpr hfl1) (Nat.floor_le hT_pos.le)
    gcongr; linarith
  have htail_bd :
      (∑' k : ℕ, (2 * offDiagC₀ * T ^ 2) * ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) * (5 / 3)) ≤
        16 * offDiagC₀ * T ^ (1 / 2 : ℝ) := by
    have htele := tsum_rpow_neg_from_le (α := 5 / 2) (by norm_num) hfl1
    have hfl_lo : (⌊T⌋₊ : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 ^ (3 / 2 : ℝ) * T ^ (-(3 / 2 : ℝ)) := by
      have hhalf := half_le_floor_of_one_le hT1
      calc (⌊T⌋₊ : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (T / 2) ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by norm_num)
        _ = 2 ^ (3 / 2 : ℝ) * T ^ (-(3 / 2 : ℝ)) := by
            rw [Real.div_rpow hT_pos.le zero_le_two, div_eq_mul_inv,
              ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
    have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans_eq (by norm_num)
    have h20 : (20 / 9 * (2 : ℝ) ^ (3 / 2 : ℝ)) ≤ 16 := by linarith
    have hT_half : T ^ 2 * T ^ (-(3 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast T 2, ← Real.rpow_add hT_pos]; push_cast; norm_num
    calc (∑' k : ℕ, (2 * offDiagC₀ * T ^ 2) * ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) * (5 / 3))
        = (10 / 3 * offDiagC₀ * T ^ 2) *
            ∑' k : ℕ, ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := by
          rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
      _ ≤ (10 / 3 * offDiagC₀ * T ^ 2) * ((⌊T⌋₊ : ℝ) ^ (-(3 / 2 : ℝ)) / (3 / 2 : ℝ)) := by
          gcongr
          simpa [show (1 : ℝ) - 5 / 2 = -(3 / 2 : ℝ) by norm_num,
            show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] using htele
      _ ≤ (10 / 3 * offDiagC₀ * T ^ 2) *
            ((2 ^ (3 / 2 : ℝ) * T ^ (-(3 / 2 : ℝ))) / (3 / 2 : ℝ)) := by gcongr
      _ = (20 / 9 * (2 : ℝ) ^ (3 / 2 : ℝ)) * offDiagC₀ * (T ^ 2 * T ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ 16 * offDiagC₀ * T ^ (1 / 2 : ℝ) := by rw [hT_half]; gcongr
  have htail_bd' : 16 * offDiagC₀ * T ^ (1 / 2 : ℝ) ≤
      16 * offDiagC₀ * T ^ (1 / 2 : ℝ) * (1 + Real.log T) :=
    le_mul_of_one_le_right (by positivity) (by linarith [Real.log_nonneg hT1])
  calc ∑' p : ℕ × ℕ, offDiagG₂ T p
      = ∑' m : ℕ, ∑' n : ℕ, offDiagG₂ T (m, n) :=
          hg₂.tsum_prod' (fun m ↦ hg₂.comp_injective fun a b h ↦ congrArg Prod.snd h)
    _ ≤ _ := htsum_outer
    _ = _ := hsplit_maj
    _ ≤ (8 * offDiagC₀ * T ^ (1 / 2 : ℝ)) * (1 + Real.log T) +
          16 * offDiagC₀ * T ^ (1 / 2 : ℝ) * (1 + Real.log T) :=
        add_le_add hfin_bd (htail_bd.trans htail_bd')
    _ ≤ (64 * offDiagC₀) * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
        have hprod : 0 ≤ offDiagC₀ * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
          have := Real.log_nonneg hT1; positivity
        linarith

private lemma tsum_offDiagG₃_le {T : ℝ} (hT : 4 ≤ T) :
    ∑' p : ℕ × ℕ, offDiagG₃ T p ≤ (12 * offDiagC₀) * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
  have hT1 : 1 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hC0_nn : 0 ≤ offDiagC₀ := offDiagC₀_pos.le
  have hfl_sq2 : 2 ≤ ⌊Real.sqrt T⌋₊ := Nat.le_floor (by
    have : Real.sqrt 4 ≤ Real.sqrt T := Real.sqrt_le_sqrt hT
    rwa [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at this)
  let S₃ : Finset (ℕ × ℕ) :=
    Finset.Icc 0 (⌊Real.sqrt T⌋₊ - 1) ×ˢ Finset.Icc 0 (2 * ⌊Real.sqrt T⌋₊ - 1)
  have hvan : ∀ p : ℕ × ℕ, p ∉ S₃ → offDiagG₃ T p = 0 := fun ⟨m, n⟩ hp ↦ by
    dsimp only [offDiagG₃]
    split_ifs with hc
    · exfalso
      exact hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩⟩)
    · rfl
  rw [tsum_eq_sum hvan]
  have hsum_eq : ∑ p ∈ S₃, offDiagG₃ T p ≤
      ∑ a ∈ Finset.Icc 2 ⌊Real.sqrt T⌋₊, ∑ r ∈ Finset.Icc 1 (a - 1),
        (2 * offDiagC₀) * ((1 : ℝ) / (r : ℝ)) := by
    have hre : ∑ p ∈ S₃, offDiagG₃ T p = ∑ a ∈ Finset.Icc 1 ⌊Real.sqrt T⌋₊,
        ∑ b ∈ Finset.Icc 1 (2 * ⌊Real.sqrt T⌋₊), offDiagG₃ T (a - 1, b - 1) := by
      rw [Finset.sum_product]
      refine Finset.sum_bij (fun m _ ↦ m + 1)
        (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_Icc] at hm; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun a ha ↦ ⟨a - 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_Icc] at ha; omega⟩,
          by rw [Finset.mem_Icc] at ha; omega⟩)
        (fun m _ ↦ Finset.sum_bij (fun n _ ↦ n + 1)
          (fun n hn ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_Icc] at hn; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun b hb ↦ ⟨b - 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_Icc] at hb; omega⟩,
            by rw [Finset.mem_Icc] at hb; omega⟩)
          (fun _ _ ↦ rfl))
    rw [hre]
    have hfilt1 : ∀ a ∈ Finset.Icc 1 ⌊Real.sqrt T⌋₊,
        ∑ b ∈ Finset.Icc 1 (2 * ⌊Real.sqrt T⌋₊), offDiagG₃ T (a - 1, b - 1) ≤
          if 2 ≤ a then ∑ r ∈ Finset.Icc 1 (a - 1), (2 * offDiagC₀) * ((1 : ℝ) / (r : ℝ))
          else 0 := by
      intro a ha
      rcases Finset.mem_Icc.mp ha with ⟨ha1, ha_sq⟩
      by_cases ha2 : 2 ≤ a
      · simp only [ha2, ↓reduceIte]
        have hsub_b : ∀ b ∈ Finset.Icc 1 (2 * ⌊Real.sqrt T⌋₊), offDiagG₃ T (a - 1, b - 1) ≤
            if a + 1 ≤ b ∧ b ≤ 2 * a - 1 then
              (2 * offDiagC₀) * ((1 : ℝ) / ((b - a : ℕ) : ℝ))
            else 0 := fun b hb ↦ by
          have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
          dsimp only [offDiagG₃, offDiagG]
          have hcast_a : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by
            exact_mod_cast (by omega : a - 1 + 1 = a)
          have hcast_b : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by
            exact_mod_cast (by omega : b - 1 + 1 = b)
          by_cases hcond : a - 1 < b - 1 ∧ b - 1 + 1 < 2 * (a - 1 + 1) ∧
              a - 1 + 1 ≤ ⌊Real.sqrt T⌋₊
          · have hmn : a - 1 < b - 1 := hcond.1
            have hba : a + 1 ≤ b ∧ b ≤ 2 * a - 1 := by omega
            simp only [hcond, hba, ↓reduceIte]
            have hterm : offDiagIntNorm T (a - 1, b - 1) ≤ offDiagC₀ * (((a : ℝ) * (b : ℝ)) ^
                (-(1 / 2 : ℝ)) * min 1 (T ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) /
                  Real.log ((b : ℝ) / (a : ℝ))) := by
              simpa only [offDiagIntNorm, offDiagC₀, hcast_a, hcast_b] using
                norm_integral_offDiagTerm_le hT1 hmn
            have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
            have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
            have hlog_lo : ((b - a : ℕ) : ℝ) / (2 * (a : ℝ)) ≤
                Real.log ((b : ℝ) / (a : ℝ)) := by
              have hb_lt : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (by omega : b ≤ 2 * a)
              have hdiff : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by
                have h1 : ((b - a : ℕ) : ℝ) + (a : ℝ) = (b : ℝ) := by
                  exact_mod_cast (by omega : (b - a : ℕ) + a = b)
                linarith
              rw [hdiff]
              exact (div_le_div_of_nonneg_left (by linarith) hb_pos hb_lt).trans
                (log_div_ge_sub_div ha_pos hb_pos)
            have hr_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hrpow : ((a : ℝ) * (b : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ (a : ℝ)⁻¹ := by
              have hab_le : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : a ≤ b)
              have h1 : (a : ℝ) ^ 2 ≤ (a : ℝ) * (b : ℝ) := by nlinarith
              calc ((a : ℝ) * (b : ℝ)) ^ (-(1 / 2 : ℝ))
                  ≤ ((a : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) :=
                    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
                _ = (a : ℝ) ^ (-1 : ℝ) := by
                    rw [← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_mul ha_pos.le]; norm_num
                _ = (a : ℝ)⁻¹ := Real.rpow_neg_one _
            have hmin : min 1 (T ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) ≤ 1 := min_le_left _ _
            calc offDiagIntNorm T (a - 1, b - 1)
                ≤ offDiagC₀ * (((a : ℝ) * (b : ℝ)) ^ (-(1 / 2 : ℝ)) *
                    min 1 (T ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) /
                      Real.log ((b : ℝ) / (a : ℝ))) := hterm
              _ ≤ offDiagC₀ * (((a : ℝ)⁻¹ * 1) / (((b - a : ℕ) : ℝ) / (2 * (a : ℝ)))) := by
                  gcongr
              _ = (2 * offDiagC₀) * ((1 : ℝ) / ((b - a : ℕ) : ℝ)) := by
                  field_simp [ha_pos.ne', hr_pos.ne']
          · simp only [hcond, ↓reduceIte]
            split_ifs <;> [positivity; exact le_rfl]
        refine (Finset.sum_le_sum hsub_b).trans ?_
        rw [← Finset.sum_filter (p := fun b : ℕ ↦ a + 1 ≤ b ∧ b ≤ 2 * a - 1)]
        refine le_of_eq (Finset.sum_bij (fun b _ ↦ b - a)
          (fun b hb ↦ by
            rcases Finset.mem_filter.mp hb with ⟨_, hba1, hba2⟩
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun b₁ hb₁ b₂ hb₂ h ↦ by
            rcases Finset.mem_filter.mp hb₁ with ⟨_, hb₁1, _⟩
            rcases Finset.mem_filter.mp hb₂ with ⟨_, hb₂1, _⟩
            omega)
          (fun r hr ↦ by
            rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
            exact ⟨a + r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              ⟨by omega, by omega⟩⟩, by omega⟩)
          (fun _ _ ↦ rfl))
      · simp only [ha2, ↓reduceIte]
        refine (Finset.sum_eq_zero fun b _ ↦ ?_).le
        dsimp only [offDiagG₃]; split_ifs with hc; · omega
        · rfl
    refine (Finset.sum_le_sum hfilt1).trans ?_
    rw [← Finset.sum_filter (p := fun a : ℕ ↦ 2 ≤ a)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at ha; exact Finset.mem_Icc.mpr ⟨ha.2, ha.1.2⟩)
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hbd3 : ∑ a ∈ Finset.Icc 2 ⌊Real.sqrt T⌋₊, ∑ r ∈ Finset.Icc 1 (a - 1),
        (2 * offDiagC₀) * ((1 : ℝ) / (r : ℝ)) ≤
      (12 * offDiagC₀) * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
    have hinner : ∀ a ∈ Finset.Icc 2 ⌊Real.sqrt T⌋₊,
        ∑ r ∈ Finset.Icc 1 (a - 1), (2 * offDiagC₀) * ((1 : ℝ) / (r : ℝ)) ≤
          2 * offDiagC₀ * (1 + Real.log T) := fun a ha ↦ by
      rw [Finset.mem_Icc] at ha
      have ha1 : (a : ℝ) ≤ Real.sqrt T :=
        (Nat.cast_le.mpr ha.2).trans (Nat.floor_le (Real.sqrt_nonneg T))
      have hsq_le : Real.sqrt T ≤ T := by nlinarith [Real.sqrt_nonneg T, Real.sq_sqrt hT_pos.le]
      have hharm := sum_inv_Icc_le_sm (a - 1)
      rw [max_eq_left (by omega : 1 ≤ a - 1)] at hharm
      have ha_sub_le : ((a - 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : a - 1 ≤ a)
      have hlog_a : Real.log ((a - 1 : ℕ) : ℝ) ≤ Real.log T :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by linarith)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hharm.trans (by linarith)) (by positivity)
    have hcard : ((Finset.Icc 2 ⌊Real.sqrt T⌋₊).card : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
      rw [Nat.card_Icc]
      have h1 : ((⌊Real.sqrt T⌋₊ + 1 - 2 : ℕ) : ℝ) ≤ (⌊Real.sqrt T⌋₊ : ℝ) := by
        exact_mod_cast (by omega : ⌊Real.sqrt T⌋₊ + 1 - 2 ≤ ⌊Real.sqrt T⌋₊)
      exact h1.trans ((Nat.floor_le (Real.sqrt_nonneg T)).trans_eq (Real.sqrt_eq_rpow T))
    have hlog1 : 0 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT1]
    calc ∑ a ∈ Finset.Icc 2 ⌊Real.sqrt T⌋₊, _
        ≤ ∑ _ ∈ Finset.Icc 2 ⌊Real.sqrt T⌋₊, 2 * offDiagC₀ * (1 + Real.log T) :=
          Finset.sum_le_sum hinner
      _ = ((Finset.Icc 2 ⌊Real.sqrt T⌋₊).card : ℝ) * (2 * offDiagC₀ * (1 + Real.log T)) := by simp
      _ ≤ T ^ (1 / 2 : ℝ) * (2 * offDiagC₀ * (1 + Real.log T)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 * offDiagC₀) * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by ring
      _ ≤ (12 * offDiagC₀) * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
          have hprod : 0 ≤ offDiagC₀ * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by positivity
          linarith
  exact hsum_eq.trans hbd3

private lemma tsum_offDiagG₄_le {T : ℝ} (hT : 4 ≤ T) (hg₄ : Summable (offDiagG₄ T)) :
    ∑' p : ℕ × ℕ, offDiagG₄ T p ≤
      (32 * offDiagC₀ ^ 2 + 12 * offDiagC₀) * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
  have hT1 : 1 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hC0_nn : 0 ≤ offDiagC₀ := offDiagC₀_pos.le
  have hfl1 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT1)
  have hsq_pos : 2 ≤ ⌊Real.sqrt T⌋₊ := Nat.le_floor (by
    have : Real.sqrt 4 ≤ Real.sqrt T := Real.sqrt_le_sqrt hT
    rwa [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at this)
  have hinner_bd : ∀ m : ℕ, ∑' n : ℕ, offDiagG₄ T (m, n) ≤
      if ⌊Real.sqrt T⌋₊ < m + 1 then
        (2 * offDiagC₀ * T ^ 2) * (1 + Real.log ((m : ℝ) + 1)) / ((m : ℝ) + 1) ^ 4
      else 0 := fun m ↦ by
    by_cases hm_gt : ⌊Real.sqrt T⌋₊ < m + 1
    · simp only [hm_gt, ↓reduceIte]
      set a : ℕ := m + 1
      have ha2 : 2 ≤ a := by omega
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
      have hvan : ∀ n : ℕ, n ∉ Finset.Icc a (2 * a - 2) → offDiagG₄ T (m, n) = 0 := fun n hn ↦ by
        dsimp only [offDiagG₄]
        split_ifs with hc
        · exfalso; apply hn; rw [Finset.mem_Icc]; omega
        · rfl
      rw [tsum_eq_sum hvan]
      have hterm_le : ∀ n ∈ Finset.Icc a (2 * a - 2), offDiagG₄ T (m, n) ≤
          (2 * offDiagC₀ * T ^ 2 / (a : ℝ) ^ 4) * ((1 : ℝ) / ((n + 1 - a : ℕ) : ℝ)) :=
        fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        dsimp only [offDiagG₄, offDiagG]
        by_cases hcond : m < n ∧ n + 1 < 2 * (m + 1) ∧ ⌊Real.sqrt T⌋₊ < m + 1
        · simp only [hcond, ↓reduceIte]
          have hterm : offDiagIntNorm T (m, n) ≤ offDiagC₀ *
              ((((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                min 1 (T ^ 2 / (((m : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2)) /
                  Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))) := by
            simpa only [offDiagIntNorm, offDiagC₀] using norm_integral_offDiagTerm_le hT1 hcond.1
          set b : ℕ := n + 1
          have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
          have hmin : min 1 (T ^ 2 / (((m : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2)) ≤
              T ^ 2 / (a : ℝ) ^ 4 := by
            refine (min_le_right _ _).trans ?_
            have hm1 : (a : ℝ) = (m : ℝ) + 1 := by push_cast [a]; rfl
            have hnb : (a : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : a ≤ n + 1)
            have hsq : (a : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ ha_pos.le hnb 2
            have hab4 : (a : ℝ) ^ 4 ≤ ((m : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
              rw [← hm1]
              exact (by ring : (a : ℝ) ^ 4 = (a : ℝ) ^ 2 * (a : ℝ) ^ 2).trans_le
                (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
            exact div_le_div_of_nonneg_left (sq_nonneg T) (by positivity) hab4
          have hlog_lo : ((b - a : ℕ) : ℝ) / (2 * (a : ℝ)) ≤
              Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1)) := by
            have hm1 : (a : ℝ) = (m : ℝ) + 1 := by push_cast [a]; rfl
            have hn1 : (b : ℝ) = (n : ℝ) + 1 := by push_cast [b]; rfl
            rw [← hm1, ← hn1]
            have hb_le : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (by omega : b ≤ 2 * a)
            have hdiff : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by
              have h1 : ((b - a : ℕ) : ℝ) + (a : ℝ) = (b : ℝ) := by
                exact_mod_cast (by omega : (b - a : ℕ) + a = b)
              linarith
            rw [hdiff]
            exact (div_le_div_of_nonneg_left (by linarith) hb_pos hb_le).trans
              (log_div_ge_sub_div ha_pos hb_pos)
          have hr_pos : (0 : ℝ) < ((n + 1 - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hrpow : (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) ≤ (a : ℝ)⁻¹ := by
            have hm1 : (a : ℝ) = (m : ℝ) + 1 := by push_cast [a]; rfl
            have hnb : (a : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : a ≤ n + 1)
            have h1 : (a : ℝ) ^ 2 ≤ ((m : ℝ) + 1) * ((n : ℝ) + 1) := by rw [← hm1]; nlinarith
            calc (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ))
                ≤ ((a : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
              _ = (a : ℝ) ^ (-1 : ℝ) := by
                  rw [← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_mul ha_pos.le]; norm_num
              _ = (a : ℝ)⁻¹ := Real.rpow_neg_one _
          calc offDiagIntNorm T (m, n)
              ≤ offDiagC₀ * ((((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                  min 1 (T ^ 2 / (((m : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2)) /
                    Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))) := hterm
            _ ≤ offDiagC₀ * (((a : ℝ)⁻¹ * (T ^ 2 / (a : ℝ) ^ 4)) /
                  (((n + 1 - a : ℕ) : ℝ) / (2 * (a : ℝ)))) := by gcongr
            _ = (2 * offDiagC₀ * T ^ 2 / (a : ℝ) ^ 4) * ((1 : ℝ) / ((n + 1 - a : ℕ) : ℝ)) := by
                field_simp [ha_pos.ne', hr_pos.ne']
        · simp only [hcond, ↓reduceIte]; positivity
      have hsum_r : ∑ n ∈ Finset.Icc a (2 * a - 2),
            (2 * offDiagC₀ * T ^ 2 / (a : ℝ) ^ 4) * ((1 : ℝ) / ((n + 1 - a : ℕ) : ℝ)) ≤
          (2 * offDiagC₀ * T ^ 2) * (1 + Real.log (a : ℝ)) / (a : ℝ) ^ 4 := by
        rw [← Finset.mul_sum]
        have hbij : ∑ n ∈ Finset.Icc a (2 * a - 2), (1 : ℝ) / ((n + 1 - a : ℕ) : ℝ) =
            ∑ r ∈ Finset.Icc 1 (a - 1), (1 : ℝ) / (r : ℝ) :=
          Finset.sum_bij (fun n _ ↦ n + 1 - a)
            (fun n hn ↦ by
              rw [Finset.mem_Icc] at hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun n₁ hn₁ n₂ hn₂ h ↦ by rw [Finset.mem_Icc] at hn₁ hn₂; omega)
            (fun r hr ↦ by
              rw [Finset.mem_Icc] at hr
              exact ⟨a + r - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
            (fun _ _ ↦ rfl)
        rw [hbij]
        have hharm := sum_inv_Icc_le_sm (a - 1)
        rw [max_eq_left (by omega : 1 ≤ a - 1)] at hharm
        have hlog_a : Real.log ((a - 1 : ℕ) : ℝ) ≤ Real.log (a : ℝ) := Real.log_le_log
          (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : a - 1 ≤ a))
        calc (2 * offDiagC₀ * T ^ 2 / (a : ℝ) ^ 4) * _
            ≤ (2 * offDiagC₀ * T ^ 2 / (a : ℝ) ^ 4) * (1 + Real.log (a : ℝ)) := by
              gcongr; linarith
          _ = _ := by ring
      exact (Finset.sum_le_sum hterm_le).trans (hsum_r.trans_eq (by push_cast [a]; rfl))
    · simp only [hm_gt, ↓reduceIte]
      have h0 : ∀ n, offDiagG₄ T (m, n) = 0 := fun n ↦
        ite_eq_right fun hc ↦ (hm_gt hc.2.2).elim
      simp only [h0, tsum_zero, le_rfl]
  have houter_sum : Summable (fun m : ℕ ↦ ∑' n : ℕ, offDiagG₄ T (m, n)) := hg₄.prod
  have hmaj_outer : Summable (fun m : ℕ ↦
      if ⌊Real.sqrt T⌋₊ < m + 1 then
        (2 * offDiagC₀ * T ^ 2) * (1 + Real.log ((m : ℝ) + 1)) / ((m : ℝ) + 1) ^ 4
      else 0) := by
    have h3sum : Summable (fun m : ℕ ↦ (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(3 : ℝ))) :=
      (summable_nat_add_one_rpow_sm (by norm_num : (1 : ℝ) < 3)).mul_left _
    refine h3sum.of_nonneg_of_le (fun m ↦ by
      split_ifs
      · have h1m : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hlg := Real.log_nonneg h1m
        positivity
      · exact le_rfl) fun m ↦ ?_
    split_ifs
    · have hlog : 1 + Real.log ((m : ℝ) + 1) ≤ (m : ℝ) + 1 := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (m : ℝ) + 1)]
      calc (2 * offDiagC₀ * T ^ 2) * (1 + Real.log ((m : ℝ) + 1)) / ((m : ℝ) + 1) ^ 4
          ≤ (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) / ((m : ℝ) + 1) ^ 4 := by gcongr
        _ = (2 * offDiagC₀ * T ^ 2) * ((m : ℝ) + 1) ^ (-(3 : ℝ)) := by
            rw [Real.rpow_neg (by linarith), show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
            field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]
    · positivity
  have htsum_outer := houter_sum.tsum_le_tsum hinner_bd hmaj_outer
  have hsplit_maj :
      (∑' m : ℕ, if ⌊Real.sqrt T⌋₊ < m + 1 then
          (2 * offDiagC₀ * T ^ 2) * (1 + Real.log ((m : ℝ) + 1)) / ((m : ℝ) + 1) ^ 4
        else 0) =
      (∑ m ∈ Finset.Ico ⌊Real.sqrt T⌋₊ ⌊T⌋₊,
        (2 * offDiagC₀ * T ^ 2) * (1 + Real.log ((m : ℝ) + 1)) / ((m : ℝ) + 1) ^ 4) +
      ∑' k : ℕ, (2 * offDiagC₀ * T ^ 2) * (1 + Real.log ((⌊T⌋₊ + 1 + k : ℕ) : ℝ)) /
        ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ 4 := by
    have hsq_le_T : ⌊Real.sqrt T⌋₊ ≤ ⌊T⌋₊ := Nat.floor_mono (by
      nlinarith [Real.sqrt_nonneg T, Real.sq_sqrt hT_pos.le])
    rw [← hmaj_outer.sum_add_tsum_nat_add ⌊T⌋₊]
    congr 1
    · have hsplit_range : Finset.range ⌊T⌋₊ =
          Finset.range ⌊Real.sqrt T⌋₊ ∪ Finset.Ico ⌊Real.sqrt T⌋₊ ⌊T⌋₊ := by
        ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range ⌊Real.sqrt T⌋₊) (Finset.Ico ⌊Real.sqrt T⌋₊ ⌊T⌋₊) := by
        rw [Finset.disjoint_left]; intro m h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hsplit_range, Finset.sum_union hdisj,
        Finset.sum_eq_zero fun m hm ↦ by
          rw [Finset.mem_range] at hm
          simp only [show ¬(⌊Real.sqrt T⌋₊ < m + 1) by omega, ↓reduceIte],
        zero_add]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm; simp only [show ⌊Real.sqrt T⌋₊ < m + 1 by omega, ↓reduceIte]
    · refine tsum_congr fun k ↦ ?_
      simp only [show ⌊Real.sqrt T⌋₊ < k + ⌊T⌋₊ + 1 by omega, ↓reduceIte]
      push_cast; ring_nf
  have hmid_bd :
      (∑ m ∈ Finset.Ico ⌊Real.sqrt T⌋₊ ⌊T⌋₊,
        (2 * offDiagC₀ * T ^ 2) * (1 + Real.log ((m : ℝ) + 1)) / ((m : ℝ) + 1) ^ 4) ≤
        (16 / 3) * offDiagC₀ * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
    have hterm_m : ∀ m ∈ Finset.Ico ⌊Real.sqrt T⌋₊ ⌊T⌋₊,
        (2 * offDiagC₀ * T ^ 2) * (1 + Real.log ((m : ℝ) + 1)) / ((m : ℝ) + 1) ^ 4 ≤
          (2 * offDiagC₀ * T ^ 2 * (1 + Real.log T)) * ((m : ℝ) + 1) ^ (-(4 : ℝ)) := fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      have hmT : (m : ℝ) + 1 ≤ T := by
        have : ((m + 1 : ℕ) : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ ⌊T⌋₊)
        have hfl := Nat.floor_le hT_pos.le
        push_cast at this; linarith
      have hlog_le : Real.log ((m : ℝ) + 1) ≤ Real.log T := Real.log_le_log (by positivity) hmT
      have hrew : (2 * offDiagC₀ * T ^ 2 * (1 + Real.log T)) * ((m : ℝ) + 1) ^ (-(4 : ℝ)) =
          (2 * offDiagC₀ * T ^ 2) * (1 + Real.log T) / ((m : ℝ) + 1) ^ 4 := by
        rw [Real.rpow_neg (by positivity), show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        ring
      rw [hrew]; gcongr
    have hsum_4 : ∑ m ∈ Finset.Ico ⌊Real.sqrt T⌋₊ ⌊T⌋₊, ((m : ℝ) + 1) ^ (-(4 : ℝ)) ≤
        (⌊Real.sqrt T⌋₊ : ℝ) ^ (-(3 : ℝ)) / 3 := by
      have hsum4 : Summable (fun k : ℕ ↦ ((⌊Real.sqrt T⌋₊ + 1 + k : ℕ) : ℝ) ^ (-(4 : ℝ))) :=
        ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 4)).comp_injective
          (i := fun k : ℕ ↦ ⌊Real.sqrt T⌋₊ + 1 + k) (fun _ _ h ↦ Nat.add_left_cancel h)).congr
          fun _ ↦ by dsimp [Function.comp_def]; rw [Real.rpow_neg (Nat.cast_nonneg _)]
      have hsub : (∑ m ∈ Finset.Ico ⌊Real.sqrt T⌋₊ ⌊T⌋₊, ((m : ℝ) + 1) ^ (-(4 : ℝ))) ≤
          ∑ k ∈ Finset.range (⌊T⌋₊ - ⌊Real.sqrt T⌋₊),
            ((⌊Real.sqrt T⌋₊ + 1 + k : ℕ) : ℝ) ^ (-(4 : ℝ)) :=
        (Finset.sum_bij (fun m _ ↦ m - ⌊Real.sqrt T⌋₊)
          (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hm; omega))
          (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Ico] at hm₁ hm₂; omega)
          (fun k hk ↦ ⟨⌊Real.sqrt T⌋₊ + k, Finset.mem_Ico.mpr
            ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩, by omega⟩)
          fun m hm ↦ by
            rw [Finset.mem_Ico] at hm
            rw [show ⌊Real.sqrt T⌋₊ + 1 + (m - ⌊Real.sqrt T⌋₊) = m + 1 by omega]
            push_cast; rfl).le
      have htail_4 : ∑ k ∈ Finset.range (⌊T⌋₊ - ⌊Real.sqrt T⌋₊),
            ((⌊Real.sqrt T⌋₊ + 1 + k : ℕ) : ℝ) ^ (-(4 : ℝ)) ≤
          ∑' k : ℕ, ((⌊Real.sqrt T⌋₊ + 1 + k : ℕ) : ℝ) ^ (-(4 : ℝ)) :=
        hsum4.sum_le_tsum _ fun _ _ ↦ by positivity
      have htele4 := tsum_rpow_neg_from_le (α := 4) (by norm_num) (by omega : 1 ≤ ⌊Real.sqrt T⌋₊)
      rw [show (1 : ℝ) - 4 = -(3 : ℝ) by norm_num, show (4 : ℝ) - 1 = 3 by norm_num] at htele4
      exact hsub.trans (htail_4.trans htele4)
    have hsq_half : (⌊Real.sqrt T⌋₊ : ℝ) ^ (-(3 : ℝ)) ≤ 8 * T ^ (-(3 / 2 : ℝ)) := by
      have h1 : 1 ≤ Real.sqrt T := by
        have : Real.sqrt 1 ≤ Real.sqrt T := Real.sqrt_le_sqrt hT1
        rwa [Real.sqrt_one] at this
      have hhalf := half_le_floor_of_one_le h1
      calc (⌊Real.sqrt T⌋₊ : ℝ) ^ (-(3 : ℝ)) ≤ (Real.sqrt T / 2) ^ (-(3 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by norm_num)
        _ = 8 * T ^ (-(3 / 2 : ℝ)) := by
            rw [Real.div_rpow (Real.sqrt_nonneg _) zero_le_two, Real.sqrt_eq_rpow,
              ← Real.rpow_mul hT_pos.le,
              show (1 / 2 : ℝ) * -(3 : ℝ) = -(3 / 2 : ℝ) by norm_num,
              show (2 : ℝ) ^ (-(3 : ℝ)) = (8 : ℝ)⁻¹ by norm_num, div_inv_eq_mul, mul_comm]
    have hT_half : T ^ 2 * T ^ (-(3 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast T 2, ← Real.rpow_add hT_pos]; push_cast; norm_num
    have hlog_nn : 0 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT1]
    calc ∑ m ∈ Finset.Ico ⌊Real.sqrt T⌋₊ ⌊T⌋₊, _
        ≤ ∑ m ∈ Finset.Ico ⌊Real.sqrt T⌋₊ ⌊T⌋₊,
            (2 * offDiagC₀ * T ^ 2 * (1 + Real.log T)) * ((m : ℝ) + 1) ^ (-(4 : ℝ)) :=
          Finset.sum_le_sum hterm_m
      _ = (2 * offDiagC₀ * T ^ 2 * (1 + Real.log T)) *
            ∑ m ∈ Finset.Ico ⌊Real.sqrt T⌋₊ ⌊T⌋₊, ((m : ℝ) + 1) ^ (-(4 : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * offDiagC₀ * T ^ 2 * (1 + Real.log T)) * ((⌊Real.sqrt T⌋₊ : ℝ) ^ (-(3 : ℝ)) / 3) := by
          gcongr
      _ ≤ (2 * offDiagC₀ * T ^ 2 * (1 + Real.log T)) * ((8 * T ^ (-(3 / 2 : ℝ))) / 3) := by gcongr
      _ = (16 / 3) * offDiagC₀ * (T ^ 2 * T ^ (-(3 / 2 : ℝ))) * (1 + Real.log T) := by ring
      _ = (16 / 3) * offDiagC₀ * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by rw [hT_half]
  have htail_bd :
      (∑' k : ℕ, (2 * offDiagC₀ * T ^ 2) * (1 + Real.log ((⌊T⌋₊ + 1 + k : ℕ) : ℝ)) /
          ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ 4) ≤ 4 * offDiagC₀ := by
    have htele3 := tsum_rpow_neg_from_le (α := 3) (by norm_num) hfl1
    rw [show (1 : ℝ) - 3 = -(2 : ℝ) by norm_num, show (3 : ℝ) - 1 = 2 by norm_num] at htele3
    have hmaj3 : Summable (fun k : ℕ ↦ (2 * offDiagC₀ * T ^ 2) *
        ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ (-(3 : ℝ))) :=
      (((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3)).comp_injective
        (i := fun k : ℕ ↦ ⌊T⌋₊ + 1 + k) (fun _ _ h ↦ Nat.add_left_cancel h)).mul_left _).congr
        fun _ ↦ by dsimp [Function.comp_def]; rw [Real.rpow_neg (Nat.cast_nonneg _)]
    have hterm_3 : ∀ k : ℕ, (2 * offDiagC₀ * T ^ 2) *
          (1 + Real.log ((⌊T⌋₊ + 1 + k : ℕ) : ℝ)) / ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ 4 ≤
        (2 * offDiagC₀ * T ^ 2) * ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ (-(3 : ℝ)) := fun k ↦ by
      have hk_pos : (0 : ℝ) < ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog : 1 + Real.log ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ≤ ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hk_pos]
      calc (2 * offDiagC₀ * T ^ 2) * (1 + Real.log ((⌊T⌋₊ + 1 + k : ℕ) : ℝ)) /
            ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ 4
          ≤ (2 * offDiagC₀ * T ^ 2) * ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) /
              ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ 4 := by gcongr
        _ = (2 * offDiagC₀ * T ^ 2) * ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ (-(3 : ℝ)) := by
            rw [Real.rpow_neg hk_pos.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
            field_simp [hk_pos.ne']
    have hcomp4 : Summable (fun k : ℕ ↦ (2 * offDiagC₀ * T ^ 2) *
        (1 + Real.log ((⌊T⌋₊ + 1 + k : ℕ) : ℝ)) / ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ 4) :=
      hmaj3.of_nonneg_of_le (fun _ ↦ by positivity) hterm_3
    have hfl_lo : (⌊T⌋₊ : ℝ) ^ (-(2 : ℝ)) ≤ 4 * T ^ (-(2 : ℝ)) := by
      have hhalf := half_le_floor_of_one_le hT1
      calc (⌊T⌋₊ : ℝ) ^ (-(2 : ℝ)) ≤ (T / 2) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by norm_num)
        _ = 4 * T ^ (-(2 : ℝ)) := by
            rw [Real.div_rpow hT_pos.le zero_le_two,
              show (2 : ℝ) ^ (-(2 : ℝ)) = (4 : ℝ)⁻¹ by norm_num, div_inv_eq_mul, mul_comm]
    have hT2_cancel : T ^ 2 * T ^ (-(2 : ℝ)) = 1 := by
      rw [← Real.rpow_natCast T 2, ← Real.rpow_add hT_pos]; push_cast; simp
    calc ∑' k : ℕ, (2 * offDiagC₀ * T ^ 2) * (1 + Real.log ((⌊T⌋₊ + 1 + k : ℕ) : ℝ)) /
            ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ 4
        ≤ ∑' k : ℕ, (2 * offDiagC₀ * T ^ 2) * ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ (-(3 : ℝ)) :=
          hcomp4.tsum_le_tsum hterm_3 hmaj3
      _ = (2 * offDiagC₀ * T ^ 2) * ∑' k : ℕ, ((⌊T⌋₊ + 1 + k : ℕ) : ℝ) ^ (-(3 : ℝ)) :=
          tsum_mul_left
      _ ≤ (2 * offDiagC₀ * T ^ 2) * ((⌊T⌋₊ : ℝ) ^ (-(2 : ℝ)) / 2) := by gcongr
      _ ≤ (2 * offDiagC₀ * T ^ 2) * ((4 * T ^ (-(2 : ℝ))) / 2) := by gcongr
      _ = 4 * offDiagC₀ * (T ^ 2 * T ^ (-(2 : ℝ))) := by ring
      _ = 4 * offDiagC₀ := by rw [hT2_cancel, mul_one]
  have h4C_le : 4 * offDiagC₀ ≤ 4 * offDiagC₀ * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
    have hmul1 : 1 ≤ T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
      nlinarith [Real.one_le_rpow hT1 (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.log_nonneg hT1]
    exact (le_mul_of_one_le_right (by positivity) hmul1).trans_eq (by ring)
  have hcoeff4 : (16 / 3 + 4 : ℝ) * offDiagC₀ ≤ 32 * offDiagC₀ ^ 2 + 12 * offDiagC₀ := by
    have hsqC : 0 ≤ 32 * offDiagC₀ ^ 2 := by positivity
    linarith
  have hlog_nn : 0 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT1]
  calc ∑' p : ℕ × ℕ, offDiagG₄ T p
      = ∑' m : ℕ, ∑' n : ℕ, offDiagG₄ T (m, n) :=
          hg₄.tsum_prod' (fun m ↦ hg₄.comp_injective fun a b h ↦ congrArg Prod.snd h)
    _ ≤ _ := htsum_outer
    _ = _ := hsplit_maj
    _ ≤ (16 / 3) * offDiagC₀ * T ^ (1 / 2 : ℝ) * (1 + Real.log T) +
          4 * offDiagC₀ * T ^ (1 / 2 : ℝ) * (1 + Real.log T) :=
        add_le_add hmid_bd (htail_bd.trans h4C_le)
    _ ≤ (32 * offDiagC₀ ^ 2 + 12 * offDiagC₀) * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
        nlinarith [Real.rpow_nonneg hT_pos.le (1 / 2 : ℝ)]

private lemma tsum_offDiag_norm_le :
    ∃ K > 0, ∀ T : ℝ, 4 ≤ T →
      (∑' p : ℕ × ℕ, ‖∫ t in (1 : ℝ)..T, secondMomentOffDiagTerm t p‖) ≤
        K * T ^ (1 / 2 : ℝ) * (1 + Real.log T) := by
  refine ⟨2 * (32 * offDiagC₀ ^ 2 + 100 * offDiagC₀),
    mul_pos zero_lt_two (by have := offDiagC₀_pos; positivity), fun T hT4 ↦ ?_⟩
  have hT1 : 1 ≤ T := by linarith
  have hg₁ := summable_offDiagG_sub hT1 (offDiagG₁ T) fun p ↦ by
    dsimp [offDiagG₁]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hg₂ := summable_offDiagG_sub hT1 (offDiagG₂ T) fun p ↦ by
    dsimp [offDiagG₂]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hg₃ := summable_offDiagG_sub hT1 (offDiagG₃ T) fun p ↦ by
    dsimp [offDiagG₃]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hg₄ := summable_offDiagG_sub hT1 (offDiagG₄ T) fun p ↦ by
    dsimp [offDiagG₄]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hsplit : ∑' p : ℕ × ℕ, offDiagG T p =
      ∑' p : ℕ × ℕ, offDiagG₁ T p + ∑' p : ℕ × ℕ, offDiagG₂ T p +
        ∑' p : ℕ × ℕ, offDiagG₃ T p + ∑' p : ℕ × ℕ, offDiagG₄ T p := by
    rw [tsum_congr (offDiagG_split T), ((hg₁.add hg₂).add hg₃).tsum_add hg₄,
      (hg₁.add hg₂).tsum_add hg₃, hg₁.tsum_add hg₂]
  have h1 := tsum_offDiagG₁_le hT4
  have h2 := tsum_offDiagG₂_le hT4 hg₂
  have h3 := tsum_offDiagG₃_le hT4
  have h4 := tsum_offDiagG₄_le hT4 hg₄
  change ∑' p : ℕ × ℕ, offDiagIntNorm T p ≤ _
  rw [tsum_offDiagIntNorm_eq_two_tsum_offDiagG hT1, hsplit]
  linarith

/-- Integrated asymptotic bound for the off-diagonal contribution to the second moment:
`∫ t in 1..T, secondMomentOffDiag t = O(T ^ (1 / 2) * log T)`. -/
theorem integral_secondMomentOffDiag_isBigO :
    (fun T : ℝ ↦ ∫ t in (1 : ℝ)..T, secondMomentOffDiag t) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T := by
  obtain ⟨K, hK, htsum_bd⟩ := tsum_offDiag_norm_le
  refine IsBigO.of_bound (4 * K) ?_
  filter_upwards [eventually_ge_atTop (max 4 (Real.exp 1))] with T hT
  have hT4 : 4 ≤ T := (le_max_left _ _).trans hT
  have hT_exp : Real.exp 1 ≤ T := (le_max_right _ _).trans hT
  have hT1 : 1 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hlogT : 1 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT_exp
  have hf_cont : ContinuousOn (fun t : ℝ ↦ ∑' p : ℕ × ℕ, secondMomentOffDiagTerm t p)
      (Set.Icc 1 T) := by
    intro t ht
    set U : ℝ := T + 1
    have ht_oo : t ∈ Ioo (0 : ℝ) U := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hf_c : ∀ p : ℕ × ℕ, ContinuousOn (fun x : ℝ ↦ secondMomentOffDiagTerm x p)
        (Ioo (0 : ℝ) U) := fun p ↦ continuousOn_secondMomentOffDiagTerm_Ioo p U
    let u : ℕ × ℕ → ℝ := fun p ↦
      (Real.exp 4 * U ^ 2 / (4 * Real.pi ^ 2)) *
        (((p.1 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ)))
    have hts := continuousOn_tsum hf_c (summable_prod_rpow_five_halves.mul_left _)
      fun p x hx ↦ norm_secondMomentOffDiagTerm_le hx.1 hx.2.le p
    exact (hts.continuousAt (isOpen_Ioo.mem_nhds ht_oo)).continuousWithinAt
  have hre_int : ∫ t in (1 : ℝ)..T, secondMomentOffDiag t =
      2 * (∫ t in (1 : ℝ)..T, ∑' p : ℕ × ℕ, secondMomentOffDiagTerm t p).re := by
    have heq : ∫ t in (1 : ℝ)..T, secondMomentOffDiag t =
        2 * ∫ t in (1 : ℝ)..T, (∑' p : ℕ × ℕ, secondMomentOffDiagTerm t p).re := by
      simp_rw [secondMomentOffDiag_def]
      exact intervalIntegral.integral_const_mul _ _
    rw [heq]
    congr 1
    simpa only [Complex.reCLM_apply] using
      Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
        (hf_cont.intervalIntegrable_of_Icc hT1)
  have hinter : ∫ t in (1 : ℝ)..T, ∑' p : ℕ × ℕ, secondMomentOffDiagTerm t p =
      ∑' p : ℕ × ℕ, ∫ t in (1 : ℝ)..T, secondMomentOffDiagTerm t p := by
    have hF_int : ∀ p : ℕ × ℕ, Integrable (fun t : ℝ ↦ secondMomentOffDiagTerm t p)
        (volume.restrict (Set.Ioc 1 T)) := fun p ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT1).mp
        ((continuousOn_secondMomentOffDiagTerm_Icc p 1 T zero_lt_one).intervalIntegrable_of_Icc hT1)
    have hsum_int : Summable (fun p : ℕ × ℕ ↦
        ∫ t in Set.Ioc (1 : ℝ) T, ‖secondMomentOffDiagTerm t p‖) := by
      refine (summable_prod_rpow_five_halves.mul_left
          ((T - 1) * (Real.exp 4 * T ^ 2 / (4 * Real.pi ^ 2)))).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
      rw [← intervalIntegral.integral_of_le hT1]
      exact (intervalIntegral.integral_mono_on hT1
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT1).mpr (hF_int p)).norm
        intervalIntegrable_const fun t ht ↦
          norm_secondMomentOffDiagTerm_le (by linarith [ht.1]) ht.2 p).trans_eq (by simp; ring)
    simp_rw [intervalIntegral.integral_of_le hT1]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_int).symm
  have hnorm_sum : Summable (fun p : ℕ × ℕ ↦ ‖∫ t in (1 : ℝ)..T, secondMomentOffDiagTerm t p‖) :=
    (summable_prod_rpow_five_halves.mul_left
      ((T - 1) * (Real.exp 4 * T ^ 2 / (4 * Real.pi ^ 2)))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := T)
          (C := (Real.exp 4 * T ^ 2 / (4 * Real.pi ^ 2)) *
            (((p.1 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ))))
          fun t ht ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hT1)]; ring)
        rw [uIoc_of_le hT1] at ht
        exact norm_secondMomentOffDiagTerm_le (by linarith [ht.1]) ht.2 p
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hT_pos.le _)
    (by linarith)), hre_int, abs_mul, abs_of_pos zero_lt_two, hinter]
  calc 2 * |(∑' p : ℕ × ℕ, ∫ t in (1 : ℝ)..T, secondMomentOffDiagTerm t p).re|
      ≤ 2 * ‖∑' p : ℕ × ℕ, ∫ t in (1 : ℝ)..T, secondMomentOffDiagTerm t p‖ := by
        gcongr; exact Complex.abs_re_le_norm _
    _ ≤ 2 * ∑' p : ℕ × ℕ, ‖∫ t in (1 : ℝ)..T, secondMomentOffDiagTerm t p‖ := by
        gcongr; exact norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ 2 * (K * T ^ (1 / 2 : ℝ) * (1 + Real.log T)) := by gcongr; exact htsum_bd T hT4
    _ ≤ 2 * (K * T ^ (1 / 2 : ℝ) * (2 * Real.log T)) := by gcongr; linarith
    _ = (4 * K) * (T ^ (1 / 2 : ℝ) * Real.log T) := by ring

end Papers.arxiv_2411_05573
