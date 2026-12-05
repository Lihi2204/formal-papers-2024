module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiehong Zhao, Zhen-Hang Yang, "Absolutely
   monotonic functions related to the asymptotic formula for the complete elliptic integral of
   the first kind", arXiv:2405.19651, https://arxiv.org/abs/2405.19651. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19651.MainTheorem
public import Papers.arxiv_2405_19651.AsymptoticsAndLemma4
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import PaperLib.Analysis.SpecialFunctions.CentralBinom
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic

/-!
# Proposition 4 (`symDiffRatio`) and Section 4 Remarks 6–8 (`ratioJ`, Open Conjectures)

Formalizes the remaining results of `arXiv:2405.19651v1` using standard Lean axioms:
1. Eq.: `F(1/2, 1/2; 2; 1) = 4 / π`
   (`ordinaryHypergeometric_half_half_two_at_one`).
2. Prop. 4: CM/AM of `symDiffRatio`, `prop4_ineq_left`/`prop4_ineq_right`,
   and sharpness `prop4_best_constants` for `prop4Alpha` and `prop4Beta`.
3. Remark 6: `hasDerivAt_funcF_half`, `sqrt_one_sub_mul_deriv_funcF_half`, `auxG_neg_on_Ico`.
4. Remark 7: `ratio_b_W_zero_gt_one`, `strictAntiOn_funcF_half`, `ratioJCoeff_pos`,
   `hasSum_ratioJ`, `absolutelyMonotoneOn_ratioJ`, `strictMonoOn_ratioJ`.
5. Remark 8: `ratioLogK`, `tianYangConjecture1Part1`, `tianYangConjecture1Part2`, and
   `andersonVamanamurthyVuorinenOpenProblem`.

Source: `main.tex` (`arXiv:2405.19651v1`). Errata: none.
-/

namespace Papers.arxiv_2405_19651

open Finset Filter Real Set TauCeti.Real
open scoped ContDiff ENNReal Nat Topology

public section

/-! ### 1. Gauss Evaluation at `x = 1` -/

private lemma ascPochhammer_two_eq' (n : ℕ) :
    (ascPochhammer ℝ n).eval (2 : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    ring

/-- **Gauss summation**: `F(1/2, 1/2; 2; 1) = 4 / π`. -/
theorem ordinaryHypergeometric_half_half_two_at_one :
    ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 1 = 4 / Real.pi := by
  rw [ordinaryHypergeometric_eq_tsum, ← hasSum_wallisRatio_sq_div_succ.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [one_pow, smul_eq_mul, mul_one, ascPochhammer_two_eq', wallisRatio_def,
    Real.centralBinomHalf_eq_ascPochhammer_div_factorial]
  field_simp

/-! ### 2. Proposition 4 -/

/-- Lower optimal constant `β = 4 √2 - (1 / √π) Γ(3/4)^2 exp(Γ(1/4)^2 / (4 √π))`. -/
noncomputable def prop4Beta : ℝ :=
  4 * Real.sqrt 2 -
    (1 / Real.sqrt Real.pi) * Real.Gamma (3 / 4) ^ 2 *
      Real.exp (Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt Real.pi))

/-- Unfolding lemma for `prop4Beta`. -/
theorem prop4Beta_def : prop4Beta =
    4 * Real.sqrt 2 - (1 / Real.sqrt Real.pi) * Real.Gamma (3 / 4) ^ 2 *
      Real.exp (Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt Real.pi)) := by rw [prop4Beta]

/-- Upper optimal constant `α = exp(π / 2) - 4` in Proposition 4. -/
noncomputable def prop4Alpha : ℝ := Real.exp (Real.pi / 2) - 4

/-- Unfolding lemma for `prop4Alpha`. -/
theorem prop4Alpha_def : prop4Alpha = Real.exp (Real.pi / 2) - 4 := by rw [prop4Alpha]

/-- Away from `x = 1/2`, `symDiffRatio x` equals `symQuot (fun y ↦ -funcG 4 y) (1 / 2) x`. -/
theorem symDiffRatio_eq_symQuot_of_ne {x : ℝ} (hx : x ≠ 1 / 2) :
    symDiffRatio x = symQuot (fun y ↦ -funcG 4 y) (1 / 2) x := by
  rw [symDiffRatio_def, symQuot_of_ne _ hx]; ring

/-- Reflection symmetry `H(1 - x) = H(x)`. -/
theorem symDiffRatio_one_sub (x : ℝ) : symDiffRatio (1 - x) = symDiffRatio x := by
  rw [symDiffRatio_def, symDiffRatio_def, sub_sub_cancel,
    show 1 - 2 * (1 - x) = -(1 - 2 * x) by ring, div_neg, ← neg_div, neg_sub]

private noncomputable abbrev funcG4Analytic (x : ℝ) : ℝ :=
  Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x) -
    4 / Real.sqrt (1 - x)

/-- Strict positivity of all derivatives of order `m ≥ 1` of `-G_4` on `(0, 1)`. -/
theorem neg_funcG_four_iteratedDeriv_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < iteratedDeriv m (fun y ↦ -funcG 4 y) x := by
  have heq : EqOn (fun y ↦ -funcG 4 y) (fun y ↦ -funcG4Analytic y) (Ioo 0 1) := fun y hy ↦
    congrArg Neg.neg (eqOn_funcG_analytic 4 ⟨hy.1.le, hy.2⟩)
  have hid : iteratedDeriv m (fun y ↦ -funcG 4 y) x = -iteratedDeriv m funcG4Analytic x := by
    rw [EqOn.iteratedDeriv_of_isOpen heq isOpen_Ioo m hx,
      show (fun y ↦ -funcG4Analytic y) = -funcG4Analytic from rfl, iteratedDeriv_neg]
  have hsum : HasSum (fun k : ℕ ↦ ((k + m).descFactorial m : ℝ) * (-gCoeff 4 (k + m)) * x ^ k)
      (-iteratedDeriv m funcG4Analytic x) := by
    have h := (hasFPowerSeriesOnBall_iteratedDeriv (hasFPowerSeriesOnBall_funcG 4)
      zero_lt_one ENNReal.ofReal_one.le m).hasSum (mem_eball_zero_iff.mpr (by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hx.1, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
        exact hx.2))
    rw [zero_add] at h
    exact h.neg.congr_fun fun k ↦ by simp [FormalMultilinearSeries.ofScalars, smul_eq_mul]
  have hpos0 : 0 < ((0 + m).descFactorial m : ℝ) * (-gCoeff 4 (0 + m)) * x ^ 0 := by
    simp only [zero_add, Nat.descFactorial_self, pow_zero, mul_one]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))
      (neg_pos.mpr (gCoeff_neg_of_ge hm le_rfl))
  rw [hid, ← hsum.tsum_eq]
  refine hpos0.trans_le (hsum.summable.le_tsum 0 fun k _ ↦ mul_nonneg (mul_nonneg
    (Nat.cast_nonneg _) (neg_nonneg.mpr (gCoeff_neg_of_ge (by omega : 1 ≤ k + m) le_rfl).le))
    (pow_nonneg hx.1.le _))

private lemma Ioo_half_sub_half :
    Set.Ioo ((1 / 2 : ℝ) - 1 / 2) ((1 / 2 : ℝ) + 1 / 2) = Set.Ioo 0 1 := by norm_num

private lemma am_congr {f g : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hfg : EqOn f g s)
    (hg : AbsolutelyMonotoneOn g s) : AbsolutelyMonotoneOn f s := by
  rw [AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg hs] at hg ⊢
  exact ⟨hg.1.congr hfg, fun n x hx ↦ by rw [iteratedDerivWithin_congr hfg hx]; exact hg.2 n x hx⟩

private lemma symDiffRatio_cm_am_aux :
    TauCeti.CompletelyMonotoneOn symDiffRatio (Ioo 0 (1 / 2)) ∧
      AbsolutelyMonotoneOn symDiffRatio (Ioo (1 / 2) 1) := by
  have ham_d : AbsolutelyMonotoneOn (deriv (fun y ↦ -funcG 4 y)) (Ioo 0 1) :=
    am_congr (uniqueDiffOn_Ioo 0 1) (fun y _ ↦ by
      change deriv (-funcG 4) y = -iteratedDeriv 1 (funcG 4) y; rw [deriv.neg, iteratedDeriv_one])
      ((theorem1_part_ii_neg (k := 1) le_rfl 4).mpr le_rfl)
  have hcmam := symQuot_cm_am_Ioo (c := 1 / 2) (R := 1 / 2) (by norm_num)
    (Ioo_half_sub_half.symm ▸ (contDiffOn_funcG 4).neg) (Ioo_half_sub_half.symm ▸ ham_d)
  rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hcmam
  have h1 := hcmam.1
  rw [TauCeti.CompletelyMonotoneOn.iff_neg_one_pow_mul_iteratedDerivWithin_nonneg
    (uniqueDiffOn_Ioo 0 (1 / 2))] at h1 ⊢
  have heq1 : EqOn symDiffRatio (symQuot (fun y ↦ -funcG 4 y) (1 / 2)) (Ioo 0 (1 / 2)) :=
    fun _ hx ↦ symDiffRatio_eq_symQuot_of_ne hx.2.ne
  refine ⟨⟨h1.1.congr heq1,
      fun n x hx ↦ by rw [iteratedDerivWithin_congr heq1 hx]; exact h1.2 n x hx⟩,
    am_congr (uniqueDiffOn_Ioo (1 / 2) 1)
      (fun _ hx ↦ symDiffRatio_eq_symQuot_of_ne hx.1.ne') hcmam.2⟩

/-- **Proposition 4, CM part**: `H` is completely monotonic on `(0, 1/2)`. -/
theorem completelyMonotoneOn_symDiffRatio :
    TauCeti.CompletelyMonotoneOn symDiffRatio (Ioo 0 (1 / 2)) := symDiffRatio_cm_am_aux.1

/-- **Proposition 4, AM part**: `H` is absolutely monotonic on `(1/2, 1)`. -/
theorem absolutelyMonotoneOn_symDiffRatio :
    AbsolutelyMonotoneOn symDiffRatio (Ioo (1 / 2) 1) := symDiffRatio_cm_am_aux.2

private lemma symQuot_neg_funcG_four_strictMono_parts :
    StrictAntiOn (symQuot (fun y ↦ -funcG 4 y) (1 / 2)) (Ioc 0 (1 / 2)) ∧
      StrictMonoOn (symQuot (fun y ↦ -funcG 4 y) (1 / 2)) (Ico (1 / 2) 1) := by
  have hsc := symQuot_strictConvexOn_Ioo (c := 1 / 2) (R := 1 / 2) (by norm_num)
    (Ioo_half_sub_half.symm ▸ (contDiffOn_funcG 4).neg) (k := 1) le_rfl
    fun x hx ↦ neg_funcG_four_iteratedDeriv_pos (by norm_num) (Ioo_half_sub_half ▸ hx)
  rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    show 2 * 1 - 2 = 0 by norm_num, iteratedDeriv_zero] at hsc
  exact ⟨hsc.2.1, hsc.2.2⟩

/-- `H` is strictly decreasing on `(0, 1/2)`. -/
theorem symDiffRatio_strictAntiOn : StrictAntiOn symDiffRatio (Ioo 0 (1 / 2)) :=
  fun _ hx _ hy hxy ↦ by
    rw [symDiffRatio_eq_symQuot_of_ne hx.2.ne, symDiffRatio_eq_symQuot_of_ne hy.2.ne]
    exact symQuot_neg_funcG_four_strictMono_parts.1 ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ hxy

/-- `H` is strictly increasing on `(1/2, 1)`. -/
theorem symDiffRatio_strictMonoOn : StrictMonoOn symDiffRatio (Ioo (1 / 2) 1) :=
  fun _ hx _ hy hxy ↦ by
    rw [symDiffRatio_eq_symQuot_of_ne hx.1.ne', symDiffRatio_eq_symQuot_of_ne hy.1.ne']
    exact symQuot_neg_funcG_four_strictMono_parts.2 ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy

private lemma hasDerivAt_legendreK_sqrt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ ↦ legendreK (Real.sqrt t))
      ((Real.pi / 8) * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 2 x) x := by
  have h1 := (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (c := 1)
    (fun n ↦ by positivity) (by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1)).const_mul
    (Real.pi / 2)
  refine (h1.congr_deriv (by norm_num; ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht; exact legendreK_sqrt_eq ht.1.le ht.2

/-- Evaluation `-G_4'(1 / 2) = prop4Beta` (`main.tex:885-890`). -/
theorem neg_deriv_funcG_four_at_half : -deriv (funcG 4) (1 / 2) = prop4Beta := by
  have h1x : (0 : ℝ) < 1 - 1 / 2 := by norm_num
  have hs_pos : 0 < Real.sqrt (1 - 1 / 2) := Real.sqrt_pos.mpr h1x
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t))
      (-1 / (2 * Real.sqrt (1 - 1 / 2))) (1 / 2) :=
    ((Real.hasDerivAt_sqrt h1x.ne').comp (1 / 2 : ℝ)
      ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)).congr_deriv (by ring)
  have hinv : HasDerivAt (fun t : ℝ ↦ 4 / Real.sqrt (1 - t))
      (2 / ((1 - 1 / 2) * Real.sqrt (1 - 1 / 2))) (1 / 2) := by
    refine (((hsqrt.inv hs_pos.ne').const_mul 4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [Pi.inv_apply, div_eq_mul_inv])).congr_deriv ?_
    field_simp [hs_pos.ne', h1x.ne']; linarith [Real.sq_sqrt h1x.le]
  have hd := (((hasDerivAt_legendreK_sqrt (x := 1 / 2) (by norm_num) (by norm_num)).exp).sub
    hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ funcG_def 4 t) |>.deriv
  have heul := Real.ordinaryHypergeometric_euler_transform (3 / 2 : ℝ) (3 / 2) (c := 2)
    (fun n ↦ by positivity) (by norm_num : |(1 / 2 : ℝ)| < 1)
  rw [show (2 - 3 / 2 - 3 / 2 : ℝ) = -1 by norm_num, show (2 - 3 / 2 : ℝ) = 1 / 2 by norm_num,
    Real.rpow_neg_one, show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at heul
  have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by rw [show (3 / 2 : ℝ) =
    1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hK : legendreK (Real.sqrt (1 / 2)) = Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt Real.pi) := by
    rw [legendreK_sqrt_eq (by norm_num) (by norm_num),
      ordinaryHypergeometric_half_half_one_at_half, hpi32]
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
  have hs2 : (1 - (1 / 2 : ℝ)) * Real.sqrt (1 - 1 / 2) = 1 / (2 * Real.sqrt 2) := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, Real.sqrt_div zero_le_one]; simp; ring
  rw [hd, heul, ordinaryHypergeometric_half_half_two_at_half, hK, hpi32, hs2, prop4Beta_def]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr (zero_lt_two' ℝ)).ne']; ring

private lemma symQuot_neg_funcG_four_at_half :
    symQuot (fun z ↦ -funcG 4 z) (1 / 2) (1 / 2) = prop4Beta := by
  rw [symQuot_self]; change deriv (-funcG 4) (1 / 2) = prop4Beta
  rw [deriv.neg, neg_deriv_funcG_four_at_half]

/-- Limit `H(x) → prop4Beta` as `x → 1/2` (`x ≠ 1/2`). -/
theorem tendsto_symDiffRatio_half :
    Tendsto symDiffRatio (𝓝[≠] (1 / 2)) (𝓝 prop4Beta) := by
  have hcd := contDiffOn_symQuot_Ioo (h := fun y ↦ -funcG 4 y) (c := 1 / 2) (R := 1 / 2)
    (by norm_num) (Ioo_half_sub_half.symm ▸ (contDiffOn_funcG 4).neg)
  rw [Ioo_half_sub_half] at hcd
  have hcont : ContinuousAt (symQuot (fun y ↦ -funcG 4 y) (1 / 2)) (1 / 2) :=
    hcd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (by norm_num))
  refine ((symQuot_neg_funcG_four_at_half ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx; exact (symDiffRatio_eq_symQuot_of_ne hx).symm

private lemma tendsto_one_sub (a : ℝ) (s : Set ℝ) :
    Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[s] a) (𝓝 (1 - a)) :=
  ((by fun_prop : Continuous fun x : ℝ ↦ 1 - x).tendsto a).mono_left nhdsWithin_le_nhds

/-- Right-hand limit `H(x) → prop4Alpha` as `x → 0⁺`. -/
theorem tendsto_symDiffRatio_zero_right :
    Tendsto symDiffRatio (𝓝[>] 0) (𝓝 prop4Alpha) := by
  have hG0 : Tendsto (funcG 4) (𝓝[>] 0) (𝓝 prop4Alpha) := by
    have hcont : ContinuousAt funcG4Analytic 0 :=
      (hasFPowerSeriesOnBall_funcG 4).analyticOnNhd.continuousOn.continuousAt
        (Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self zero_lt_one))
    have h0 : funcG4Analytic 0 = prop4Alpha := by simp [funcG4Analytic, prop4Alpha_def]
    refine (by simpa only [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto funcG4Analytic (𝓝[>] 0) (𝓝 prop4Alpha)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    exact (eqOn_funcG_analytic 4 ⟨hx.1.le, hx.2⟩).symm
  have h1sub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] 0) (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using tendsto_one_sub 0 _,
      by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); change 1 - x < 1; linarith⟩
  have hG1 : Tendsto (fun x : ℝ ↦ funcG 4 (1 - x)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_exp_legendreK_sub_four_div_sqrt_nhdsLT_one.comp h1sub).congr
      fun x ↦ (funcG_def 4 (1 - x)).symm
  have hden : Tendsto (fun x : ℝ ↦ 1 - 2 * x) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((by fun_prop : Continuous fun x : ℝ ↦ 1 - 2 * x).tendsto 0).mono_left
      nhdsWithin_le_nhds
  simpa [sub_zero, div_one] using
    ((hG0.sub hG1).div hden one_ne_zero).congr fun x ↦ (symDiffRatio_def x).symm

/-- Left-hand limit `H(x) → prop4Alpha` as `x → 1⁻`. -/
theorem tendsto_symDiffRatio_one_left :
    Tendsto symDiffRatio (𝓝[<] 1) (𝓝 prop4Alpha) := by
  have h1sub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using tendsto_one_sub 1 _,
      by filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1); change 0 < 1 - x; linarith⟩
  exact (tendsto_symDiffRatio_zero_right.comp h1sub).congr fun x ↦ symDiffRatio_one_sub x

/-- Strict bounds `prop4Beta < H(x) < prop4Alpha` on `(0, 1/2) ∪ (1/2, 1)`. -/
theorem symDiffRatio_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1) :
    prop4Beta < symDiffRatio x ∧ symDiffRatio x < prop4Alpha := by
  have hleft :
      ∀ y ∈ Ioo (0 : ℝ) (1 / 2), prop4Beta < symDiffRatio y ∧ symDiffRatio y < prop4Alpha := by
    intro y hy
    have hlow : prop4Beta < symDiffRatio y := by
      rw [← symQuot_neg_funcG_four_at_half, symDiffRatio_eq_symQuot_of_ne hy.2.ne]
      exact symQuot_neg_funcG_four_strictMono_parts.1 ⟨hy.1, hy.2.le⟩ ⟨by norm_num, le_rfl⟩ hy.2
    have hup : symDiffRatio y < prop4Alpha := by
      have hz : y / 2 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hle : symDiffRatio (y / 2) ≤ prop4Alpha :=
        ge_of_tendsto tendsto_symDiffRatio_zero_right (by
          filter_upwards [Ioo_mem_nhdsGT hz.1] with t ht
          exact symDiffRatio_strictAntiOn.antitoneOn ⟨ht.1, ht.2.trans hz.2⟩ hz ht.2.le)
      exact (symDiffRatio_strictAntiOn hz hy (by linarith [hy.1])).trans_le hle
    exact ⟨hlow, hup⟩
  rcases hx with hx1 | hx2
  · exact hleft x hx1
  · rw [← symDiffRatio_one_sub x]; exact hleft (1 - x) ⟨by linarith [hx2.2], by linarith [hx2.1]⟩

private lemma symDiffRatio_sq_eq {r : ℝ} (hr : 0 < r) :
    (1 - 2 * r ^ 2) * symDiffRatio (r ^ 2) =
      Real.exp (legendreK r) - Real.exp (legendreK (Real.sqrt (1 - r ^ 2))) +
        4 / r - 4 / Real.sqrt (1 - r ^ 2) := by
  by_cases h0 : 1 - 2 * r ^ 2 = 0
  · rw [show 1 - r ^ 2 = r ^ 2 by linarith, Real.sqrt_sq hr.le, h0, zero_mul]; ring
  · rw [symDiffRatio_def, mul_div_cancel₀ _ h0, funcG_def, funcG_def, Real.sqrt_sq hr.le,
      show 1 - (1 - r ^ 2) = r ^ 2 by ring, Real.sqrt_sq hr.le]; ring

private lemma sq_lt_half_of_lt {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / Real.sqrt 2) :
    r ^ 2 < 1 / 2 := by
  have hlt := sq_lt_sq' (by linarith [h0, show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]) h1
  rwa [div_pow, one_pow, Real.sq_sqrt zero_le_two] at hlt

private lemma half_lt_sq_of_gt {r : ℝ} (h0 : 1 / Real.sqrt 2 < r) : 1 / 2 < r ^ 2 := by
  have hlt := sq_lt_sq' (by linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]) h0
  rwa [div_pow, one_pow, Real.sq_sqrt zero_le_two] at hlt

/-- **Proposition 4, left half**: double inequality on `(0, 1 / √2)`. -/
theorem prop4_ineq_left {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / Real.sqrt 2) :
    prop4Beta * (1 - 2 * r ^ 2) <
        Real.exp (legendreK r) - Real.exp (legendreK (Real.sqrt (1 - r ^ 2))) +
          4 / r - 4 / Real.sqrt (1 - r ^ 2) ∧
      Real.exp (legendreK r) - Real.exp (legendreK (Real.sqrt (1 - r ^ 2))) +
          4 / r - 4 / Real.sqrt (1 - r ^ 2) <
        prop4Alpha * (1 - 2 * r ^ 2) := by
  obtain ⟨hb, ha⟩ := symDiffRatio_mem_Ioo (Or.inl ⟨sq_pos_of_pos hr0, sq_lt_half_of_lt hr0 hr1⟩)
  have hpos : 0 < 1 - 2 * r ^ 2 := by linarith [sq_lt_half_of_lt hr0 hr1]
  rw [← symDiffRatio_sq_eq hr0]; exact ⟨by nlinarith, by nlinarith⟩

/-- **Proposition 4, right half**: reversed double inequality on
`(1 / √2, 1)`. -/
theorem prop4_ineq_right {r : ℝ} (hr0 : 1 / Real.sqrt 2 < r) (hr1 : r < 1) :
    prop4Alpha * (1 - 2 * r ^ 2) <
        Real.exp (legendreK r) - Real.exp (legendreK (Real.sqrt (1 - r ^ 2))) +
          4 / r - 4 / Real.sqrt (1 - r ^ 2) ∧
      Real.exp (legendreK r) - Real.exp (legendreK (Real.sqrt (1 - r ^ 2))) +
          4 / r - 4 / Real.sqrt (1 - r ^ 2) <
        prop4Beta * (1 - 2 * r ^ 2) := by
  have hr_pos : 0 < r := lt_trans (by positivity) hr0
  obtain ⟨hb, ha⟩ :=
    symDiffRatio_mem_Ioo (Or.inr ⟨half_lt_sq_of_gt hr0, by nlinarith [hr1, hr_pos]⟩)
  have hneg : 1 - 2 * r ^ 2 < 0 := by linarith [half_lt_sq_of_gt hr0]
  rw [← symDiffRatio_sq_eq hr_pos]; exact ⟨by nlinarith, by nlinarith⟩

/-- **Proposition 4, sharpness**: `prop4Alpha` and `prop4Beta` are the best
constants on both `(0, 1 / √2)` and `(1 / √2, 1)`. -/
theorem prop4_best_constants :
    (∀ β' : ℝ,
      (∀ r ∈ Ioo (0 : ℝ) (1 / Real.sqrt 2),
        β' * (1 - 2 * r ^ 2) ≤
          Real.exp (legendreK r) - Real.exp (legendreK (Real.sqrt (1 - r ^ 2))) +
            4 / r - 4 / Real.sqrt (1 - r ^ 2)) →
      β' ≤ prop4Beta) ∧
    (∀ α' : ℝ,
      (∀ r ∈ Ioo (0 : ℝ) (1 / Real.sqrt 2),
        Real.exp (legendreK r) - Real.exp (legendreK (Real.sqrt (1 - r ^ 2))) +
          4 / r - 4 / Real.sqrt (1 - r ^ 2) ≤ α' * (1 - 2 * r ^ 2)) →
      prop4Alpha ≤ α') ∧
    (∀ β' : ℝ,
      (∀ r ∈ Ioo (1 / Real.sqrt 2) 1,
        Real.exp (legendreK r) - Real.exp (legendreK (Real.sqrt (1 - r ^ 2))) +
          4 / r - 4 / Real.sqrt (1 - r ^ 2) ≤ β' * (1 - 2 * r ^ 2)) →
      β' ≤ prop4Beta) ∧
    (∀ α' : ℝ,
      (∀ r ∈ Ioo (1 / Real.sqrt 2) 1,
        α' * (1 - 2 * r ^ 2) ≤
          Real.exp (legendreK r) - Real.exp (legendreK (Real.sqrt (1 - r ^ 2))) +
            4 / r - 4 / Real.sqrt (1 - r ^ 2)) →
      prop4Alpha ≤ α') := by
  have hs : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hh_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hh_lt : 1 / Real.sqrt 2 < 1 := by
    have : (1 / Real.sqrt 2) ^ 2 < 1 := by rw [hs]; norm_num
    nlinarith [hh_pos]
  have hsq_tend (a : ℝ) (s : Set ℝ) : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[s] a) (𝓝 (a ^ 2)) :=
    ((continuous_pow 2).tendsto a).mono_left nhdsWithin_le_nhds
  have hlim_beta {s : Set ℝ} (hs' : ∀ᶠ r in 𝓝[s] (1 / Real.sqrt 2), r ^ 2 ≠ 1 / 2) :
      Tendsto (fun r : ℝ ↦ symDiffRatio (r ^ 2)) (𝓝[s] (1 / Real.sqrt 2)) (𝓝 prop4Beta) :=
    tendsto_symDiffRatio_half.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [hs] using hsq_tend (1 / Real.sqrt 2) _, hs'⟩)
  have hlim_lt := hlim_beta (s := Iio _) (by
    filter_upwards [Ioo_mem_nhdsLT hh_pos] with r hr; exact (sq_lt_half_of_lt hr.1 hr.2).ne)
  have hlim_gt := hlim_beta (s := Ioi _) (by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 / Real.sqrt 2 < r)
    exact (half_lt_sq_of_gt hr).ne')
  have hlim_zero : Tendsto (fun r : ℝ ↦ symDiffRatio (r ^ 2)) (𝓝[>] 0) (𝓝 prop4Alpha) :=
    tendsto_symDiffRatio_zero_right.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hsq_tend 0 _, by
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r); exact sq_pos_of_pos hr⟩)
  have hlim_one : Tendsto (fun r : ℝ ↦ symDiffRatio (r ^ 2)) (𝓝[<] 1) (𝓝 prop4Alpha) :=
    tendsto_symDiffRatio_one_left.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hsq_tend 1 _, by
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
        change r ^ 2 < 1; nlinarith [hr.1, hr.2]⟩)
  refine ⟨fun β' h ↦ ge_of_tendsto hlim_lt ?_, fun α' h ↦ le_of_tendsto hlim_zero ?_,
      fun β' h ↦ ge_of_tendsto hlim_gt ?_, fun α' h ↦ le_of_tendsto hlim_one ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hh_pos] with r hr
    have := sq_lt_half_of_lt hr.1 hr.2; have hle := h r hr
    rw [← symDiffRatio_sq_eq hr.1] at hle; nlinarith
  · filter_upwards [Ioo_mem_nhdsGT hh_pos] with r hr
    have := sq_lt_half_of_lt hr.1 hr.2; have hle := h r hr
    rw [← symDiffRatio_sq_eq hr.1] at hle; nlinarith
  · filter_upwards [Ioo_mem_nhdsGT hh_lt] with r hr
    have := half_lt_sq_of_gt hr.1; have hle := h r hr
    rw [← symDiffRatio_sq_eq (lt_trans hh_pos hr.1)] at hle; nlinarith
  · filter_upwards [Ioo_mem_nhdsLT hh_lt] with r hr
    have := half_lt_sq_of_gt hr.1; have hle := h r hr
    rw [← symDiffRatio_sq_eq (lt_trans hh_pos hr.1)] at hle; nlinarith

/-! ### 3. Section 4, Remark 6 -/

/-- Derivative identity `F_{1/2}'(x) = G(x) / √(1 - x)` for `x ∈ (0, 1)` (Section 4, Remark 6). -/
theorem hasDerivAt_funcF_half {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (funcF (1 / 2)) (auxG x / Real.sqrt (1 - x)) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t)) (-1 / (2 * Real.sqrt (1 - x))) x :=
    ((Real.hasDerivAt_sqrt h1x.ne').comp x ((hasDerivAt_id x).const_sub 1)).congr_deriv (by ring)
  have heul := Real.ordinaryHypergeometric_euler_transform (3 / 2 : ℝ) (3 / 2) (c := 2)
    (fun n ↦ by positivity) (by rw [abs_of_pos hx0]; exact hx1)
  rw [show (2 - 3 / 2 - 3 / 2 : ℝ) = -1 by norm_num,
    show (2 - 3 / 2 : ℝ) = 1 / 2 by norm_num, Real.rpow_neg_one] at heul
  have heq : ∀ᶠ t : ℝ in 𝓝 x, funcF (1 / 2) t = ((fun u : ℝ ↦ Real.sqrt (1 - u)) *
      (fun u : ℝ ↦ Real.exp (legendreK (Real.sqrt u)))) t := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t _
    simp only [Pi.mul_apply, funcF_def, ← Real.sqrt_eq_rpow]
  refine ((hsqrt.mul (hasDerivAt_legendreK_sqrt hx0 hx1).exp).congr_of_eventuallyEq
    heq).congr_deriv ?_
  rw [auxG_def, heul]; field_simp [(Real.sqrt_pos.mpr h1x).ne', h1x.ne']
  rw [Real.sq_sqrt h1x.le]; ring

/-- Equation `√(1 - x) F_{1/2}'(x) = G(x)` for `x ∈ (0, 1)` (Section 4, Remark 6). -/
theorem sqrt_one_sub_mul_deriv_funcF_half {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.sqrt (1 - x) * deriv (funcF (1 / 2)) x = auxG x := by
  rw [(hasDerivAt_funcF_half hx0 hx1).deriv,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (sub_pos.mpr hx1)).ne']

/-- Strict negativity `G(x) < 0` on `[0, 1)`
(since `F(1/2, 1/2; 2; x) < F(1/2, 1/2; 2; 1) = 4/π`). -/
theorem auxG_neg_on_Ico {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : auxG x < 0 := by
  have hdiff := hasSum_wallisRatio_sq_div_succ.sub
    (hasSum_ordinaryHypergeometric_half_half_two (by rw [abs_of_nonneg hx0]; exact hx1))
  have hpos1 : 0 < wallisRatio 1 ^ 2 / ((1 : ℕ) + 1 : ℝ) -
      (wallisRatio 1 ^ 2 / ((1 : ℕ) + 1 : ℝ)) * x ^ 1 := by
    rw [wallisRatio_one, pow_one]; nlinarith [hx1]
  have hlt : ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x < 4 / Real.pi := by
    rw [← sub_pos, ← hdiff.tsum_eq]
    refine hpos1.trans_le (hdiff.summable.le_tsum 1 fun n _ ↦ ?_)
    rw [← mul_one_sub]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ hx0 hx1.le))
  have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < Real.pi / 8)
  rw [show (Real.pi / 8) * (4 / Real.pi) = 1 / 2 by field_simp [Real.pi_ne_zero]; ring] at hmul
  rw [auxG_def]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hmul) (Real.exp_pos _)

/-! ### 4. Section 4, Remark 7 -/

/-- First step unimodality `b_1 / W_1 < b_0 / W_0` (Section 4, Remark 7). -/
theorem ratio_b_W_zero_gt_one :
    expEllipticCoeff 1 / wallisRatio 1 < expEllipticCoeff 0 / wallisRatio 0 := by
  rw [expEllipticCoeff_div_wallisRatio_zero, expEllipticCoeff_div_wallisRatio_one]
  nlinarith [Real.pi_lt_four, Real.exp_pos (Real.pi / 2)]

/-- `F_{1/2}` is strictly decreasing on `[0, 1)` (Section 4, Remark 7). -/
theorem strictAntiOn_funcF_half : StrictAntiOn (funcF (1 / 2)) (Ico 0 1) := by
  have hcont_exp : ContinuousOn (fun x : ℝ ↦ Real.exp (legendreK (Real.sqrt x))) (Ico 0 1) :=
    (hasFPowerSeriesOnBall_exp_analytic.analyticOnNhd.continuousOn.mono fun x hx ↦ by
      rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx.1, ENNReal.ofReal_lt_one]
      exact hx.2).congr fun _ hx ↦ congrArg Real.exp (legendreK_sqrt_eq hx.1 hx.2)
  have hcont_pow : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (1 / 2 : ℝ)) (Ico 0 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
      Or.inl (sub_pos.mpr hx.2).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 1)
    ((hcont_pow.mul hcont_exp).congr fun x _ ↦ funcF_def _ x) fun x hx ↦ ?_
  rw [interior_Ico] at hx; rw [(hasDerivAt_funcF_half hx.1 hx.2).deriv]
  exact div_neg_of_neg_of_pos (auxG_neg_on_Ico hx.1.le hx.2)
    (Real.sqrt_pos.mpr (sub_pos.mpr hx.2))

/-- `F_{1/2}` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_funcF_half_Ioo : StrictAntiOn (funcF (1 / 2)) (Ioo 0 1) :=
  strictAntiOn_funcF_half.mono Ioo_subset_Ico_self

/-- Maclaurin coefficients of `1 - x + √(1 - x) = x / (1 / √(1 - x) - 1)`. -/
noncomputable def invBCoeff : ℕ → ℝ
  | 0 => 2
  | 1 => -3 / 2
  | n + 2 => -(wallisRatio (n + 1) / (2 * ((n : ℝ) + 2)))

@[simp] theorem invBCoeff_zero : invBCoeff 0 = 2 := by rfl
@[simp] theorem invBCoeff_one : invBCoeff 1 = -3 / 2 := by rfl

/-- Explicit formula `invBCoeff n = -(W_{n-1} / (2n))` for `n ≥ 2`. -/
theorem invBCoeff_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    invBCoeff n = -(wallisRatio (n - 1) / (2 * (n : ℝ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [invBCoeff, show m + 2 - 1 = m + 1 by omega]; simp only [Nat.cast_add, Nat.cast_ofNat]

/-- Strict negativity `invBCoeff n < 0` for all `n ≥ 1`. -/
theorem invBCoeff_neg {n : ℕ} (hn : 1 ≤ n) : invBCoeff n < 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [invBCoeff_one]; norm_num
  · rw [invBCoeff_of_two_le hgt, neg_lt_zero]; exact div_pos (wallisRatio_pos _) (by positivity)

private lemma summable_norm_invBCoeff_pow {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖invBCoeff n * x ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left 2)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg x) n)
  rcases n with _ | _ | m
  · norm_num
  · norm_num
  · rw [invBCoeff_of_two_le (by omega), show m + 2 - 1 = m + 1 by omega, abs_neg,
      abs_of_pos (div_pos (wallisRatio_pos _) (by positivity)), div_le_iff₀ (by positivity)]
    have hw : wallisRatio (m + 1) ≤ 1 := wallisRatio_def _ ▸ Real.centralBinomHalf_le_one _
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Maclaurin expansion `1 - x + √(1 - x) = ∑_{n=0}^∞ invBCoeff n * x^n` on `(-1, 1)`. -/
theorem hasSum_invBCoeff_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ invBCoeff n * x ^ n) (1 - x + Real.sqrt (1 - x)) := by
  have hbin : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Ring.choose (1 / 2 : ℝ) n * x ^ n)
      (Real.sqrt (1 - x)) := by
    rw [sub_eq_add_neg]
    exact (Real.hasSum_ringChoose_one_half_mul_pow (r := -x)
      (by simpa [abs_neg] using hx)).congr_fun fun n ↦ by
      rw [neg_eq_neg_one_mul x, mul_pow]; ring
  have hlin : HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else if n = 1 then -1 else 0) * x ^ n)
      (1 - x) := by
    rw [← show ∑ n ∈ range 2, (if n = 0 then (1 : ℝ) else if n = 1 then -1 else 0) * x ^ n =
        1 - x by simp [Finset.sum_range_succ]; ring]
    exact hasSum_sum_of_ne_finset_zero (s := range 2) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn; simp [show n ≠ 0 by omega, show n ≠ 1 by omega]
  refine (hlin.add hbin).congr_fun fun n ↦ ?_
  rw [← add_mul]; congr 1
  rcases n with _ | _ | m
  · simp; norm_num
  · simp; norm_num
  · rw [invBCoeff_of_two_le (by omega), show m + 2 - 1 = m + 1 by omega,
      show m + 2 = (m + 1) + 1 by rfl, Real.choose_one_half_succ (m + 1)]
    have hs1 : (-1 : ℝ) ^ ((m + 1) + 1) * (-1 : ℝ) ^ (m + 1) = -1 := by
      rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
    simp only [Nat.succ_ne_zero, ↓reduceIte, show m + 1 + 1 ≠ 1 by omega, zero_add]
    rw [wallisRatio_def, ← mul_div_assoc, ← mul_assoc, hs1]; push_cast; ring

private lemma cauchy_prod_succ_eq (a b : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    (∑ j ∈ range (n + 1), a (n + 1 - j) * b j) * x ^ n =
      ∑ k ∈ range (n + 1), (a (k + 1) * x ^ k) * (b (n - k) * x ^ (n - k)) := by
  rw [← Finset.sum_range_reflect (fun j ↦ a (n + 1 - j) * b j) (n + 1), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [show n + 1 - 1 - k = n - k by omega, show n + 1 - (n - k) = k + 1 by omega,
    mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hk']

private lemma summable_norm_succ_pow_of_le {a : ℕ → ℝ} {C x : ℝ} (hx : |x| < 1)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ C) : Summable (fun n : ℕ ↦ ‖a (n + 1) * x ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left C)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (ha _).1]
  exact mul_le_mul_of_nonneg_right (ha _).2 (pow_nonneg (abs_nonneg x) n)

private lemma hasSum_cauchy_succ_mul_invBCoeff {a : ℕ → ℝ} {x A : ℝ} (hx : |x| < 1)
    (hs : Summable (fun n : ℕ ↦ ‖a (n + 1) * x ^ n‖))
    (hA : HasSum (fun n : ℕ ↦ a (n + 1) * x ^ n) A) :
    HasSum (fun n : ℕ ↦ (∑ j ∈ range (n + 1), a (n + 1 - j) * invBCoeff j) * x ^ n)
      (A * (1 - x + Real.sqrt (1 - x))) := by
  have hprod := hasSum_sum_range_mul_of_summable_norm hs (summable_norm_invBCoeff_pow hx)
  rw [hA.tsum_eq, (hasSum_invBCoeff_pow hx).tsum_eq] at hprod
  exact hprod.congr_fun fun n ↦ cauchy_prod_succ_eq a invBCoeff x n

private lemma mul_tsum_succ_pow {a : ℕ → ℝ} {x S : ℝ} (h : HasSum (fun n ↦ a n * x ^ n) S) :
    x * (∑' n : ℕ, a (n + 1) * x ^ n) = S - a 0 := by
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at h1
  rw [← h1.tsum_eq, ← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_succ]; ring

private lemma inv_sqrt_one_sub_sub_one_mul {x : ℝ} (hx1 : x < 1) :
    (1 / Real.sqrt (1 - x) - 1) * (1 - x + Real.sqrt (1 - x)) = x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  field_simp [(Real.sqrt_pos.mpr h1x).ne']; nlinarith [Real.sq_sqrt h1x.le]

private lemma hasSum_wallisRatio_succ_mul_invBCoeff_one {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ (∑ j ∈ range (n + 1), wallisRatio (n + 1 - j) * invBCoeff j) * x ^ n) 1 := by
  have hs := summable_norm_succ_pow_of_le hx fun n ↦
    ⟨(wallisRatio_pos n).le, wallisRatio_def n ▸ Real.centralBinomHalf_le_one n⟩
  have hval : (∑' n : ℕ, wallisRatio (n + 1) * x ^ n) * (1 - x + Real.sqrt (1 - x)) = 1 := by
    by_cases hx0 : x = 0
    · subst hx0; rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]; simp; norm_num
    · have hmul_x := mul_tsum_succ_pow (hasSum_inv_sqrt_one_sub hx)
      rw [wallisRatio_zero] at hmul_x
      exact mul_left_cancel₀ hx0
        (by rw [← mul_assoc, hmul_x, inv_sqrt_one_sub_sub_one_mul (abs_lt.mp hx).2, mul_one])
  exact hval ▸ hasSum_cauchy_succ_mul_invBCoeff hx hs hs.of_norm.hasSum

/-- Cauchy product identity `∑_{j=0}^n W_{n+1-j} invBCoeff(j) = 0` for `n ≥ 1`. -/
theorem sum_range_wallisRatio_succ_mul_invBCoeff {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ range (n + 1), wallisRatio (n + 1 - j) * invBCoeff j = 0 := by
  have hfps : HasFPowerSeriesOnBall (fun _ : ℝ ↦ (1 : ℝ))
      (FormalMultilinearSeries.ofScalars ℝ
        (fun k ↦ ∑ j ∈ range (k + 1), wallisRatio (k + 1 - j) * invBCoeff j)) 0 1 :=
    ENNReal.ofReal_one ▸ hasFPowerSeriesOnBall_of_hasSum_pow zero_lt_one fun _ hx ↦
      hasSum_wallisRatio_succ_mul_invBCoeff_one hx
  have h0 := iteratedDeriv_at_zero_of_hasFPowerSeriesOnBall hfps n
  simp only [iteratedDeriv_const, show n ≠ 0 by omega, ↓reduceIte] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- Identity `W_{n+1} invBCoeff(0) = ∑_{j=1}^n (-invBCoeff j) W_{n+1-j}` for `n ≥ 1`. -/
theorem wallisRatio_succ_mul_invBCoeff_zero {n : ℕ} (hn : 1 ≤ n) :
    wallisRatio (n + 1) * invBCoeff 0 =
      ∑ j ∈ Finset.Ico 1 (n + 1), (-invBCoeff j) * wallisRatio (n + 1 - j) := by
  have h := sum_range_wallisRatio_succ_mul_invBCoeff hn
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n), tsub_zero] at h
  rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Maclaurin coefficients of `J(x) = (∑_{n=0}^∞ b_{n+1} x^n) * (∑_{n=0}^∞ invBCoeff n * x^n)`. -/
noncomputable def ratioJCoeff (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), expEllipticCoeff (n + 1 - j) * invBCoeff j

/-- Unfolding lemma for `ratioJCoeff`. -/
theorem ratioJCoeff_def (n : ℕ) : ratioJCoeff n =
    ∑ j ∈ range (n + 1), expEllipticCoeff (n + 1 - j) * invBCoeff j := by rw [ratioJCoeff]

/-- Explicit difference-of-ratios formula for `ratioJCoeff n` (`n ≥ 1`). -/
theorem ratioJCoeff_eq_sum_Ico {n : ℕ} (hn : 1 ≤ n) :
    ratioJCoeff n =
      ∑ j ∈ Finset.Ico 1 (n + 1), (-invBCoeff j) * wallisRatio (n + 1 - j) *
        (expEllipticCoeff (n + 1) / wallisRatio (n + 1) -
          expEllipticCoeff (n + 1 - j) / wallisRatio (n + 1 - j)) := by
  rw [ratioJCoeff_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n),
    tsub_zero, show expEllipticCoeff (n + 1) * invBCoeff 0 =
      (expEllipticCoeff (n + 1) / wallisRatio (n + 1)) * (wallisRatio (n + 1) * invBCoeff 0) by
      field_simp [wallisRatio_ne_zero (n + 1)],
    wallisRatio_succ_mul_invBCoeff_zero hn, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [wallisRatio_ne_zero (n + 1 - j)]; ring

/-- Strict positivity `ratioJCoeff n > 0` for all `n : ℕ`. -/
theorem ratioJCoeff_pos (n : ℕ) : 0 < ratioJCoeff n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ratioJCoeff_def, Finset.range_one, Finset.sum_singleton, tsub_zero, invBCoeff_zero]
    exact mul_pos (expEllipticCoeff_pos 1) zero_lt_two
  · rw [ratioJCoeff_eq_sum_Ico hn]
    refine Finset.sum_pos (fun j hj ↦ ?_) (Finset.nonempty_Ico.mpr (by omega))
    rw [Finset.mem_Ico] at hj
    exact mul_pos (mul_pos (neg_pos.mpr (invBCoeff_neg hj.1)) (wallisRatio_pos _))
      (sub_pos.mpr (strictMonoOn_expEllipticCoeff_div_wallisRatio
        (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)))

private lemma hasSum_ratioJAnalytic {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ ratioJCoeff n * x ^ n)
      ((∑' n : ℕ, expEllipticCoeff (n + 1) * x ^ n) * (1 - x + Real.sqrt (1 - x))) := by
  have hs := summable_norm_succ_pow_of_le hx fun n ↦
    ⟨(expEllipticCoeff_pos n).le, expEllipticCoeff_le_exp_pi_div_two n⟩
  exact (hasSum_cauchy_succ_mul_invBCoeff hx hs hs.of_norm.hasSum).congr_fun fun n ↦ by
    rw [ratioJCoeff_def]

private lemma eqOn_ratioJ_analytic :
    EqOn ratioJ (fun x : ℝ ↦
      (∑' n : ℕ, expEllipticCoeff (n + 1) * x ^ n) * (1 - x + Real.sqrt (1 - x))) (Ioo 0 1) := by
  intro x hx
  have hxA := mul_tsum_succ_pow (hasSum_exp_legendreK_sqrt hx.1.le hx.2)
  rw [expEllipticCoeff_zero] at hxA
  have hden_pos : 0 < 1 / Real.sqrt (1 - x) - 1 := sub_pos.mpr ((one_lt_div
    (Real.sqrt_pos.mpr (sub_pos.mpr hx.2))).mpr
    ((Real.sqrt_lt_sqrt (sub_pos.mpr hx.2).le (by linarith [hx.1])).trans_eq Real.sqrt_one))
  rw [ratioJ_def, div_eq_iff hden_pos.ne', mul_assoc, mul_comm (1 - x + Real.sqrt (1 - x)),
    inv_sqrt_one_sub_sub_one_mul hx.2, mul_comm, hxA]

/-- Power series expansion `J(x) = ∑_{n=0}^∞ ratioJCoeff n * x^n` on `(0, 1)`. -/
theorem hasSum_ratioJ {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ ratioJCoeff n * x ^ n) (ratioJ x) :=
  eqOn_ratioJ_analytic ⟨hx0, hx1⟩ ▸ hasSum_ratioJAnalytic (by rw [abs_of_pos hx0]; exact hx1)

/-- Analytic extension of `J` to `(-1, 1)` admits `ratioJCoeff` as its scalar power series. -/
theorem hasFPowerSeriesOnBall_ratioJ_analytic :
    HasFPowerSeriesOnBall
      (fun x : ℝ ↦ (∑' n : ℕ, expEllipticCoeff (n + 1) * x ^ n) * (1 - x + Real.sqrt (1 - x)))
      (FormalMultilinearSeries.ofScalars ℝ ratioJCoeff) 0 1 :=
  ENNReal.ofReal_one ▸ hasFPowerSeriesOnBall_of_hasSum_pow zero_lt_one fun _ hx ↦
    hasSum_ratioJAnalytic hx

/-- **Section 4, Remark 7**: `J(x) = (exp(K(√x)) - exp(π/2)) / (1/√(1-x) - 1)` is absolutely
monotonic on `(0, 1)`. -/
theorem absolutelyMonotoneOn_ratioJ : AbsolutelyMonotoneOn ratioJ (Ioo 0 1) :=
  am_congr (uniqueDiffOn_Ioo 0 1) eqOn_ratioJ_analytic
    ((absolutelyMonotoneOn_Ioo_iff_coeff_nonneg hasFPowerSeriesOnBall_ratioJ_analytic zero_lt_one
      ENNReal.ofReal_one.le).mpr fun n ↦ (ratioJCoeff_pos n).le)

/-- `J(x)` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_ratioJ : StrictMonoOn ratioJ (Ioo 0 1) := by
  intro x hx y hy hxy
  have hdiff := (hasSum_ratioJ hy.1 hy.2).sub (hasSum_ratioJ hx.1 hx.2)
  have hpos1 : 0 < ratioJCoeff 1 * y ^ 1 - ratioJCoeff 1 * x ^ 1 := by
    simp only [pow_one, ← mul_sub]; exact mul_pos (ratioJCoeff_pos 1) (sub_pos.mpr hxy)
  rw [← sub_pos, ← hdiff.tsum_eq]
  refine hpos1.trans_le (hdiff.summable.le_tsum 1 fun n _ ↦ ?_)
  rw [← mul_sub]
  exact mul_nonneg (ratioJCoeff_pos n).le (sub_nonneg.mpr (pow_le_pow_left₀ hx.1.le hxy.le n))

/-! ### 5. Section 4, Remark 8 (Three Unresolved Conjectures) -/

/-- Auxiliary ratio `f_p(x) = K(√x) / ln(p / √(1 - x))` (`main.tex:144`). -/
noncomputable def ratioLogK (p x : ℝ) : ℝ :=
  legendreK (Real.sqrt x) / Real.log (p / Real.sqrt (1 - x))

/-- Unfolding lemma for `ratioLogK`. -/
theorem ratioLogK_def (p x : ℝ) : ratioLogK p x =
    legendreK (Real.sqrt x) / Real.log (p / Real.sqrt (1 - x)) := by rw [ratioLogK]

/-- **Tian–Yang Conjecture 1, part (i)** (Section 4, Remark 8(i)): `-f_4'''` is absolutely
monotonic on `(0, 1)`. -/
def tianYangConjecture1Part1 : Prop :=
  AbsolutelyMonotoneOn (fun x : ℝ ↦ -iteratedDeriv 3 (ratioLogK 4) x) (Ioo 0 1)

/-- Unfolding equivalence for `tianYangConjecture1Part1`. -/
theorem tianYangConjecture1Part1_iff : tianYangConjecture1Part1 ↔
    AbsolutelyMonotoneOn (fun x : ℝ ↦ -iteratedDeriv 3 (ratioLogK 4) x) (Ioo 0 1) := by
  rw [tianYangConjecture1Part1]

/-- **Tian–Yang Conjecture 1, part (ii)** (Section 4, Remark 8(ii)): `1 / f_4` is absolutely
monotonic on `(0, 1)`. -/
def tianYangConjecture1Part2 : Prop :=
  AbsolutelyMonotoneOn (fun x : ℝ ↦ (ratioLogK 4 x)⁻¹) (Ioo 0 1)

/-- Unfolding equivalence for `tianYangConjecture1Part2`. -/
theorem tianYangConjecture1Part2_iff : tianYangConjecture1Part2 ↔
    AbsolutelyMonotoneOn (fun x : ℝ ↦ (ratioLogK 4 x)⁻¹) (Ioo 0 1) := by
  rw [tianYangConjecture1Part2]

/-- **Anderson–Vamanamurthy–Vuorinen Open Problem** (Section 4, Remark 8(iii)):
`(f_4(x) - 1) / (1 - x)` is absolutely monotonic on `(0, 1)`. -/
def andersonVamanamurthyVuorinenOpenProblem : Prop :=
  AbsolutelyMonotoneOn (fun x : ℝ ↦ (ratioLogK 4 x - 1) / (1 - x)) (Ioo 0 1)

/-- Unfolding equivalence for `andersonVamanamurthyVuorinenOpenProblem`. -/
theorem andersonVamanamurthyVuorinenOpenProblem_iff :
    andersonVamanamurthyVuorinenOpenProblem ↔
      AbsolutelyMonotoneOn (fun x : ℝ ↦ (ratioLogK 4 x - 1) / (1 - x)) (Ioo 0 1) := by
  rw [andersonVamanamurthyVuorinenOpenProblem]

end

end Papers.arxiv_2405_19651
