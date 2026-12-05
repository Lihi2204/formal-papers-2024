module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Defs
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Global and Local Minima of the Classical Brjuno Function ($\alpha = 1$)

Formalization of the classical $\alpha = 1$ results in Section 1.1 of Bakhtawar–Carminati–Marmi
(`arXiv:2401.17679v2`):
1. **Balazard–Martin Global Minimum Theorem** (`brjunoFun_one_ge_goldenInv`,
   `brjunoFun_one_min_Icc`): $B_1(g) \le B_1(x)$ for all $x \in \mathbb{R}$, proved under standard
   Lean axioms via 1-step and 2-step functional inequalities.
2. **Noble Numbers and Local Minima Conjecture** (`IsNobleNumber`, `isNobleNumber_iff`,
   `isNobleNumber_iff_exists_block`, `LocalMinimaConjecture`): characterization of preimages of $g$
   under the Gauss map and the canonical conjecture statement $\mathcal{M} = \mathcal{N}$.

The Section 4 cusp scaling near $g$ (Theorem 1.4 `\label{AIM}`, Lemmas 4.2–4.4) and the $(0, 1/2)$
minimum and noble-number local minima (Corollary 4.1 `\label{CBM}`, Corollaries 1.5 and 4.5) are
formalized in `AlphaOneScaling` and `AlphaOneNobleMinima`.

## Main declarations

- `brjunoFun_one_ge_goldenInv`, `brjunoFun_one_min_Icc`: Balazard–Martin global minimum theorem.
- `IsNobleNumber`, `isNobleNumber_iff`, `isNobleNumber_iff_exists_block`: noble numbers
  $\mathcal{N}$.
- `LocalMinimaConjecture`: local minima conjecture for $B_1$ using Mathlib `IsLocalMin`.

## Source correspondence

In `BCM.tex` (`arXiv:2401.17679v2`, Section 1.1):
- Theorem 1.1 (`\label{BM}`, `BCM.tex:247-250`): `brjunoFun_one_ge_goldenInv`,
  `brjunoFun_one_min_Icc`.
- Definition 1.2 (`\label{noble}`, `BCM.tex:270-273`): `IsNobleNumber`, `isNobleNumber_iff`,
  `isNobleNumber_iff_exists_block`.
- Conjecture 1.3 (`BCM.tex:276-278`): `LocalMinimaConjecture` (using `IsLocalMin`).
-/

public section

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### Golden Ratio Identities and Elementary Calculus Bounds -/

section GoldenCalculus

theorem goldenVal_pos : 0 < goldenVal := by
  rw [goldenVal_def]
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

theorem one_lt_goldenVal : 1 < goldenVal := by
  rw [goldenVal_eq_one_add_goldenInv]; linarith [goldenInv_pos]

theorem goldenVal_lt_two : goldenVal < 2 := by
  rw [goldenVal_eq_one_add_goldenInv]; linarith [goldenInv_lt_one]

theorem goldenInv_lt_goldenVal : goldenInv < goldenVal :=
  goldenInv_lt_one.trans one_lt_goldenVal

theorem goldenVal_sq : goldenVal ^ 2 = goldenVal + 1 := by
  rw [goldenVal_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * h5

theorem one_sub_goldenInv : 1 - goldenInv = goldenInv ^ 2 :=
  goldenInv_sq.symm

theorem goldenInv_sq_lt_one_half : goldenInv ^ 2 < 1 / 2 := by
  rw [goldenInv_sq]; linarith [one_half_lt_goldenInv]

theorem one_third_lt_goldenInv_sq : 1 / 3 < goldenInv ^ 2 := by
  rw [goldenInv_sq, goldenInv_def]
  have h5 : Real.sqrt 5 < 7 / 3 := by
    rw [show (7 / 3 : ℝ) = Real.sqrt ((7 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem goldenInv_add_goldenVal : goldenInv + goldenVal = Real.sqrt 5 := by
  rw [goldenInv_def, goldenVal_def]; ring

theorem goldenVal_sub_goldenInv : goldenVal - goldenInv = 1 := by
  rw [goldenInv_def, goldenVal_def]; ring

theorem brjunoFun_one_goldenInv :
    brjunoFun 1 goldenInv = ENNReal.ofReal (-Real.log goldenInv / (1 - goldenInv)) :=
  brjunoFun_goldenInv goldenInv_lt_one le_rfl

theorem brjunoFun_one_goldenInv_sq :
    brjunoFun 1 (goldenInv ^ 2) = ENNReal.ofReal (-3 * Real.log goldenInv) :=
  brjunoFun_goldenInv_sq goldenInv_lt_one le_rfl

private lemma neg_log_goldenInv_pos : 0 < -Real.log goldenInv :=
  neg_pos.mpr (Real.log_neg goldenInv_pos goldenInv_lt_one)

private lemma brjunoFun_one_goldenInv_ne_top : brjunoFun 1 goldenInv ≠ ⊤ := by
  rw [brjunoFun_one_goldenInv]; exact ENNReal.ofReal_ne_top

private lemma toReal_brjunoFun_one_goldenInv :
    (brjunoFun 1 goldenInv).toReal = -Real.log goldenInv / (1 - goldenInv) := by
  rw [brjunoFun_one_goldenInv, ENNReal.toReal_ofReal]
  exact div_nonneg neg_log_goldenInv_pos.le (sub_nonneg.mpr goldenInv_lt_one.le)

private lemma toReal_brjunoFun_one_goldenInv_pos :
    0 < (brjunoFun 1 goldenInv).toReal := by
  rw [toReal_brjunoFun_one_goldenInv]
  exact div_pos neg_log_goldenInv_pos (sub_pos.mpr goldenInv_lt_one)

private lemma toReal_brjunoFun_one_goldenInv_fixed :
    (brjunoFun 1 goldenInv).toReal =
      -Real.log goldenInv + goldenInv * (brjunoFun 1 goldenInv).toReal := by
  rw [toReal_brjunoFun_one_goldenInv]
  have hne : 1 - goldenInv ≠ 0 := (sub_pos.mpr goldenInv_lt_one).ne'
  field_simp [hne]; ring

private lemma neg_log_goldenInv_eq_log_goldenVal : -Real.log goldenInv = Real.log goldenVal := by
  rw [goldenVal_eq_inv_goldenInv, Real.log_inv]

private lemma toReal_brjunoFun_one_goldenInv_lt_goldenVal :
    (brjunoFun 1 goldenInv).toReal < goldenVal := by
  rw [toReal_brjunoFun_one_goldenInv, neg_log_goldenInv_eq_log_goldenVal, one_sub_goldenInv]
  have hlog : Real.log goldenVal < goldenInv := by
    have hlt := Real.log_lt_sub_one_of_pos goldenVal_pos one_lt_goldenVal.ne'
    linarith [goldenVal_eq_one_add_goldenInv]
  have hsq : 0 < goldenInv ^ 2 := sq_pos_of_pos goldenInv_pos
  rw [div_lt_iff₀ hsq]
  calc
    Real.log goldenVal < goldenInv := hlog
    _ = goldenVal * goldenInv ^ 2 := by
      calc
        goldenInv = 1 * goldenInv := (one_mul _).symm
        _ = (goldenVal * goldenInv) * goldenInv := by
          rw [mul_comm goldenVal, goldenInv_mul_goldenVal]
        _ = goldenVal * goldenInv ^ 2 := by ring

private lemma toReal_brjunoFun_one_goldenInv_lt_inv_goldenInv :
    (brjunoFun 1 goldenInv).toReal < goldenInv⁻¹ := by
  rw [← goldenVal_eq_inv_goldenInv]
  exact toReal_brjunoFun_one_goldenInv_lt_goldenVal

private lemma strictAntiOn_neg_log_div_one_sub :
    StrictAntiOn (fun x : ℝ ↦ -Real.log x / (1 - x)) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
  · have hlog0 : ContinuousOn Real.log (Ioo 0 1) :=
      Real.continuousOn_log.mono fun _ hx ↦ hx.1.ne'
    exact hlog0.neg.div (continuous_const.sub continuous_id).continuousOn
      fun _ hx ↦ (sub_pos.mpr hx.2).ne'
  · intro x hx
    rw [interior_Ioo] at hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hd : HasDerivAt (fun x : ℝ ↦ -Real.log x / (1 - x))
        ((-(x⁻¹) * (1 - x) - (-Real.log x) * (-1)) / (1 - x) ^ 2) x :=
      ((Real.hasDerivAt_log hx0.ne').neg).div ((hasDerivAt_id x).const_sub 1) h1x.ne'
    rw [hd.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos h1x)
    have hinv_gt : 1 < x⁻¹ := (one_lt_inv₀ hx0).mpr hx.2
    have hlog_lt : Real.log x⁻¹ < x⁻¹ - 1 :=
      Real.log_lt_sub_one_of_pos (inv_pos.mpr hx0) hinv_gt.ne'
    rw [Real.log_inv] at hlog_lt
    have hnum : -(x⁻¹) * (1 - x) - -Real.log x * -1 = -Real.log x - (x⁻¹ - 1) := by
      field_simp [hx0.ne']; ring
    linarith

private lemma strictAntiOn_phiZero :
    StrictAntiOn
      (fun x : ℝ ↦ -Real.log x + x * (brjunoFun 1 goldenInv).toReal) (Ioc 0 goldenInv) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 goldenInv) ?_ ?_
  · have hlog0 : ContinuousOn Real.log (Ioc 0 goldenInv) :=
      Real.continuousOn_log.mono fun _ hx ↦ hx.1.ne'
    exact hlog0.neg.add (continuous_id.continuousOn.mul continuousOn_const)
  · intro x hx
    rw [interior_Ioc] at hx
    have hx0 : 0 < x := hx.1
    have hd : HasDerivAt (fun x : ℝ ↦ -Real.log x + x * (brjunoFun 1 goldenInv).toReal)
        (-(x⁻¹) + 1 * (brjunoFun 1 goldenInv).toReal) x :=
      ((Real.hasDerivAt_log hx0.ne').neg).add ((hasDerivAt_id x).mul_const _)
    rw [hd.deriv]
    have hinv : goldenInv⁻¹ < x⁻¹ := inv_strictAnti₀ hx0 hx.2
    linarith [toReal_brjunoFun_one_goldenInv_lt_inv_goldenInv]

private lemma strictMonoOn_psiTwo :
    StrictMonoOn
      (fun x : ℝ ↦
        -(1 - x) * Real.log x - x * Real.log (1 - x) +
          (1 - x) * (brjunoFun 1 goldenInv).toReal)
      (Ico (2 / 3) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico (2 / 3) 1) ?_ ?_
  · have hlog1 : ContinuousOn (fun x : ℝ ↦ Real.log x) (Ico (2 / 3) 1) :=
      Real.continuousOn_log.mono fun _ hx ↦ (by linarith [hx.1] : (0 : ℝ) < _).ne'
    have hlog2 : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (Ico (2 / 3) 1) :=
      Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
        fun _ hx ↦ (sub_pos.mpr hx.2).ne'
    refine (((continuous_const.sub continuous_id).continuousOn.neg.mul hlog1).sub
      (continuous_id.continuousOn.mul hlog2)).add
      ((continuous_const.sub continuous_id).continuousOn.mul continuousOn_const)
  · intro x hx
    rw [interior_Ico] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hlog1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - x)) x :=
      ((hasDerivAt_id x).const_sub 1).log h1x.ne'
    have hd : HasDerivAt
        (fun x : ℝ ↦
          -(1 - x) * Real.log x - x * Real.log (1 - x) +
            (1 - x) * (brjunoFun 1 goldenInv).toReal)
        ((-(-1) * Real.log x + -(1 - x) * x⁻¹) -
          (1 * Real.log (1 - x) + x * ((-1) / (1 - x))) +
          (-1) * (brjunoFun 1 goldenInv).toReal) x :=
      ((((hasDerivAt_id x).const_sub 1).neg).mul (Real.hasDerivAt_log hx0.ne')).sub
        ((hasDerivAt_id x).mul hlog1) |>.add
        (((hasDerivAt_id x).const_sub 1).mul_const _)
    rw [hd.deriv]
    have hlog_ge : 1 / 2 ≤ Real.log x - Real.log (1 - x) := by
      rw [← Real.log_div hx0.ne' h1x.ne']
      have hdiv_pos : 0 < x / (1 - x) := div_pos hx0 h1x
      have hdiv_ge : 2 ≤ x / (1 - x) := by
        rw [le_div_iff₀ h1x]; linarith [hx.1]
      have hinv_le : (x / (1 - x))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ hdiv_pos (by norm_num)]; linarith
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hdiv_pos)
      rw [Real.log_inv] at h1
      linarith
    have hrat_ge : 3 / 2 ≤ -(1 - x) * x⁻¹ - x * ((-1) / (1 - x)) := by
      have hid : -(1 - x) * x⁻¹ - x * ((-1) / (1 - x)) - 3 / 2 =
          ((2 * x - 1) * 2 - 3 * x * (1 - x)) / (2 * x * (1 - x)) := by
        field_simp [hx0.ne', h1x.ne']; ring
      have hnum : 0 ≤ (2 * x - 1) * 2 - 3 * x * (1 - x) := by
        nlinarith [hx.1, hx.2]
      have hden : 0 < 2 * x * (1 - x) := by positivity
      linarith [div_nonneg hnum hden.le]
    have hC_lt : (brjunoFun 1 goldenInv).toReal < 2 :=
      toReal_brjunoFun_one_goldenInv_lt_goldenVal.trans goldenVal_lt_two
    linarith

private lemma toReal_brjunoFun_one_goldenInv_lt_127 :
    (brjunoFun 1 goldenInv).toReal < 1.27 := by
  rw [toReal_brjunoFun_one_goldenInv, neg_log_goldenInv_eq_log_goldenVal, one_sub_goldenInv]
  have h5_lt : Real.sqrt 5 < 2.24 := by
    rw [show (2.24 : ℝ) = Real.sqrt ((2.24) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hG_lt : goldenVal < 1.62 := by rw [goldenVal_def]; linarith
  have hG2_lt : goldenVal ^ 2 < 2.62 := by rw [goldenVal_sq]; linarith
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hG2_pos : 0 < goldenVal ^ 2 := sq_pos_of_pos goldenVal_pos
  have hdiv_lt : goldenVal ^ 2 / Real.exp 1 < 0.964 := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith
  have hlog_div : Real.log (goldenVal ^ 2 / Real.exp 1) < goldenVal ^ 2 / Real.exp 1 - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hG2_pos (Real.exp_pos 1)) (by linarith)
  rw [Real.log_div hG2_pos.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_pow] at hlog_div
  push_cast at hlog_div
  have hlogG_lt : Real.log goldenVal < 0.482 := by linarith
  have hinv_eq : (goldenInv ^ 2)⁻¹ = goldenVal ^ 2 := by
    rw [← inv_pow, ← goldenVal_eq_inv_goldenInv]
  rw [div_eq_mul_inv, hinv_eq]
  nlinarith [Real.log_pos one_lt_goldenVal, hG2_pos]

private lemma brjunoFun_one_goldenInv_lt_psiTwo_two_thirds :
    (brjunoFun 1 goldenInv).toReal <
      -(1 - (2 / 3 : ℝ)) * Real.log (2 / 3) - (2 / 3) * Real.log (1 - 2 / 3) +
        (1 - 2 / 3) * (brjunoFun 1 goldenInv).toReal := by
  have hC : (brjunoFun 1 goldenInv).toReal < 1.27 := toReal_brjunoFun_one_goldenInv_lt_127
  have hlog27 : 2.6 < Real.log (27 / 2) := by
    have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hexp13 : Real.exp 13 < (27 / 2 : ℝ) ^ 5 := by
      calc
        Real.exp 13 = Real.exp 1 ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (2.7182818286 : ℝ) ^ 13 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
        _ < (27 / 2 : ℝ) ^ 5 := by norm_num
    have h5 : (13 : ℝ) < (5 : ℕ) * Real.log (27 / 2) := by
      rw [← Real.log_pow, Real.lt_log_iff_exp_lt (by norm_num)]
      exact hexp13
    push_cast at h5
    linarith
  have hlog_eq :
      -(1 - (2 / 3 : ℝ)) * Real.log (2 / 3) - (2 / 3) * Real.log (1 - 2 / 3) =
        (1 / 3) * Real.log (27 / 2) := by
    have h13 : 1 - (2 / 3 : ℝ) = 1 / 3 := by norm_num
    rw [h13, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one,
      show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hlog_eq]
  norm_num at *
  linarith

private lemma strictMonoOn_phiOne_upper :
    StrictMonoOn
      (fun x : ℝ ↦
        -Real.log x + x * Real.log (x / (1 - 2 * x)) +
          (1 - 2 * x) * (brjunoFun 1 goldenInv).toReal)
      (Ico (2 / 5) (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico (2 / 5) (1 / 2)) ?_ ?_
  · have hlog1' : ContinuousOn Real.log (Ico (2 / 5) (1 / 2)) :=
      Real.continuousOn_log.mono fun x hx ↦ (by linarith [hx.1] : (0 : ℝ) < x).ne'
    have hlog1 : ContinuousOn (fun x : ℝ ↦ -Real.log x) (Ico (2 / 5) (1 / 2)) :=
      hlog1'.neg
    have hlog2 : ContinuousOn (fun x : ℝ ↦ Real.log (x / (1 - 2 * x))) (Ico (2 / 5) (1 / 2)) :=
      Real.continuousOn_log.comp
        (continuous_id.continuousOn.div
          (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
          fun x hx ↦ (by linarith [hx.2] : (1 : ℝ) - 2 * x ≠ 0))
        fun x hx ↦ div_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
    exact (hlog1.add (continuous_id.continuousOn.mul hlog2)).add
      ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.mul
        continuousOn_const)
  · intro x hx
    rw [interior_Ico] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h12x : 0 < 1 - 2 * x := by linarith [hx.2]
    have hq : HasDerivAt (fun x : ℝ ↦ x / (1 - 2 * x))
        ((1 * (1 - 2 * x) - x * (-(2 * 1))) / (1 - 2 * x) ^ 2) x :=
      (hasDerivAt_id x).div (((hasDerivAt_id x).const_mul 2).const_sub 1) h12x.ne'
    have hlogq : HasDerivAt (fun x : ℝ ↦ Real.log (x / (1 - 2 * x)))
        (((1 * (1 - 2 * x) - x * (-(2 * 1))) / (1 - 2 * x) ^ 2) / (x / (1 - 2 * x))) x :=
      hq.log (div_pos hx0 h12x).ne'
    have hd : HasDerivAt
        (fun x : ℝ ↦
          -Real.log x + x * Real.log (x / (1 - 2 * x)) +
            (1 - 2 * x) * (brjunoFun 1 goldenInv).toReal)
        (-(x⁻¹) + (1 * Real.log (x / (1 - 2 * x)) +
          x * (((1 * (1 - 2 * x) - x * (-(2 * 1))) / (1 - 2 * x) ^ 2) / (x / (1 - 2 * x)))) +
          (-(2 * 1)) * (brjunoFun 1 goldenInv).toReal) x :=
      (((Real.hasDerivAt_log hx0.ne').neg).add ((hasDerivAt_id x).mul hlogq)).add
        ((((hasDerivAt_id x).const_mul 2).const_sub 1).mul_const _)
    rw [hd.deriv]
    have hrat_ge : 5 / 2 ≤ -(x⁻¹) +
        x * (((1 * (1 - 2 * x) - x * (-(2 * 1))) / (1 - 2 * x) ^ 2) / (x / (1 - 2 * x))) := by
      have hdiv_ne : x / (1 - 2 * x) ≠ 0 := (div_pos hx0 h12x).ne'
      have hid : -(x⁻¹) +
          x * (((1 * (1 - 2 * x) - x * (-(2 * 1))) / (1 - 2 * x) ^ 2) / (x / (1 - 2 * x))) -
            5 / 2 =
          ((3 * x - 1) * 2 - 5 * x * (1 - 2 * x)) / (2 * x * (1 - 2 * x)) := by
        have h12x' : 1 - x * 2 ≠ 0 := by linarith
        field_simp [hx0.ne', h12x.ne', h12x', hdiv_ne]
        ring
      have hnum : 0 ≤ (3 * x - 1) * 2 - 5 * x * (1 - 2 * x) := by
        nlinarith [hx.1, hx.2]
      have hden : 0 < 2 * x * (1 - 2 * x) := by positivity
      linarith [div_nonneg hnum hden.le]
    have hlog_ge : 1 / 2 ≤ Real.log (x / (1 - 2 * x)) := by
      have hdiv_pos : 0 < x / (1 - 2 * x) := div_pos hx0 h12x
      have hdiv_ge : 2 ≤ x / (1 - 2 * x) := by
        rw [le_div_iff₀ h12x]; linarith [hx.1]
      have hinv_le : (x / (1 - 2 * x))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ hdiv_pos (by norm_num)]; linarith
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hdiv_pos)
      rw [Real.log_inv] at h1
      linarith
    have hC_lt : (brjunoFun 1 goldenInv).toReal < 1.27 := toReal_brjunoFun_one_goldenInv_lt_127
    linarith

end GoldenCalculus

/-! ### Balazard–Martin Global Minimum Theorem (Theorem 1.1 `\label{BM}`) -/

section BalazardMartin

private lemma brjunoFun_one_step_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    brjunoFun 1 x =
      ENNReal.ofReal (-Real.log x) + ENNReal.ofReal x * brjunoFun 1 (alphaGaussMap 1 x) :=
  brjunoFun_eq_add_mul (by norm_num) le_rfl hx0 hx1

private lemma alphaGaussMap_one_of_mem_Ioo_half_one {x : ℝ} (hx0 : 1 / 2 < x) (hx1 : x < 1) :
    alphaGaussMap 1 x = (1 - x) / x := by
  rw [alphaGaussMap_of_ne_zero (by linarith)]
  have hinv_gt : 1 < x⁻¹ := (one_lt_inv₀ (by linarith)).mpr hx1
  have hinv_lt : x⁻¹ < 2 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  have hfl : ⌊x⁻¹ - 1 + 1⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hfl, Int.cast_one, abs_of_pos (by linarith)]
  field_simp [(by linarith : x ≠ 0)]

private lemma alphaGaussMap_one_of_mem_Ioo_third_half {x : ℝ} (hx0 : 1 / 3 < x) (hx1 : x < 1 / 2) :
    alphaGaussMap 1 x = (1 - 2 * x) / x := by
  rw [alphaGaussMap_of_ne_zero (by linarith)]
  have hinv_gt : 2 < x⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith
  have hinv_lt : x⁻¹ < 3 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  have hfl : ⌊x⁻¹ - 1 + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hfl, Int.cast_ofNat, abs_of_pos (by linarith)]
  field_simp [(by linarith : x ≠ 0)]

private lemma toReal_brjunoFun_one_step {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hBx : brjunoFun 1 x ≠ ⊤) :
    brjunoFun 1 (alphaGaussMap 1 x) ≠ ⊤ ∧
      (brjunoFun 1 x).toReal = -Real.log x + x * (brjunoFun 1 (alphaGaussMap 1 x)).toReal := by
  have hstep := brjunoFun_one_step_of_mem_Ioo hx0 hx1
  have hBA_ne : brjunoFun 1 (alphaGaussMap 1 x) ≠ ⊤ := by
    intro htop
    rw [hstep, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hx0).ne', add_top] at hBx
    exact hBx rfl
  refine ⟨hBA_ne, ?_⟩
  have hlog_nonneg : 0 ≤ -Real.log x :=
    neg_nonneg.mpr (Real.log_nonpos hx0.le hx1.le)
  rw [hstep, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBA_ne),
    ENNReal.toReal_ofReal hlog_nonneg, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx0.le]

private lemma one_step_phi_ineq {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hBx : brjunoFun 1 (1 / (1 + y)) ≠ ⊤) :
    let x : ℝ := 1 / (1 + y)
    let C : ℝ := (brjunoFun 1 goldenInv).toReal
    let l : ℝ := goldenInv⁻¹ - C
    brjunoFun 1 y ≠ ⊤ ∧
      x * ((brjunoFun 1 y).toReal - C) - l * (x - goldenInv) ≤
        (brjunoFun 1 x).toReal - C := by
  intro x C l
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx_half : 1 / 2 < x := by
    dsimp [x]; rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hx1 : x < 1 := by
    dsimp [x]; rw [div_lt_one (by linarith)]; linarith
  have hAx : alphaGaussMap 1 x = y := by
    rw [alphaGaussMap_one_of_mem_Ioo_half_one hx_half hx1]
    dsimp [x]; field_simp [(by linarith : 1 + y ≠ 0)]; ring
  obtain ⟨hBy_ne, hrec⟩ := toReal_brjunoFun_one_step hx0 hx1 hBx
  rw [hAx] at hBy_ne hrec
  refine ⟨hBy_ne, ?_⟩
  have hlog_bound : 1 - x / goldenInv ≤ -Real.log (x / goldenInv) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 goldenInv_pos)
    linarith
  have hlog_split : -Real.log (x / goldenInv) = -Real.log x - (-Real.log goldenInv) := by
    rw [Real.log_div hx0.ne' goldenInv_pos.ne']; ring
  have hC_fix : C = -Real.log goldenInv + goldenInv * C := toReal_brjunoFun_one_goldenInv_fixed
  have halg : -Real.log x + x * (brjunoFun 1 y).toReal - C -
      (x * ((brjunoFun 1 y).toReal - C) - l * (x - goldenInv)) =
      (-Real.log (x / goldenInv) - (1 - x / goldenInv)) +
        (C - (-Real.log goldenInv + goldenInv * C)) := by
    dsimp [l]
    rw [hlog_split]
    field_simp [goldenInv_pos.ne']
    linear_combination -2 * goldenInv * hC_fix
  linarith

private lemma two_step_phi_ineq {u : ℝ} (hu_gt : goldenInv < u) (hu_lt : u < 1)
    (hBw : brjunoFun 1 (1 / (1 + 1 / (1 + u))) ≠ ⊤) :
    let v : ℝ := 1 / (1 + u)
    let w : ℝ := 1 / (1 + v)
    let C : ℝ := (brjunoFun 1 goldenInv).toReal
    let l : ℝ := goldenInv⁻¹ - C
    brjunoFun 1 u ≠ ⊤ ∧
      w * v * ((brjunoFun 1 u).toReal - C) +
          l * ((2 * goldenInv - 1) * (u - goldenInv)) / (2 + u) ≤
        (brjunoFun 1 w).toReal - C := by
  intro v w C l
  have hu0 : 0 < u := goldenInv_pos.trans hu_gt
  have hv0 : 0 < v := by dsimp [v]; positivity
  have hv1 : v < 1 := by dsimp [v]; rw [div_lt_one (by linarith)]; linarith
  obtain ⟨hBv_ne, hstep1⟩ := one_step_phi_ineq hv0 hv1 hBw
  obtain ⟨hBu_ne, hstep2⟩ := one_step_phi_ineq hu0 hu_lt hBv_ne
  refine ⟨hBu_ne, ?_⟩
  have hw0 : 0 < w := by dsimp [w]; positivity
  have hcomb : w * (v * ((brjunoFun 1 u).toReal - C) - l * (v - goldenInv)) - l * (w - goldenInv) ≤
      (brjunoFun 1 w).toReal - C := by
    have hmul := mul_le_mul_of_nonneg_left hstep2 hw0.le
    linarith
  have hid : w * (v - goldenInv) + (w - goldenInv) =
      -((2 * goldenInv - 1) * (u - goldenInv)) / (2 + u) := by
    have hv_def : v = 1 / (1 + u) := rfl
    have hw_def : w = 1 / (1 + v) := rfl
    rw [hw_def, hv_def]
    have h1u : 1 + u ≠ 0 := by linarith
    have h2u : 2 + u ≠ 0 := by linarith
    have hden : 1 + 1 / (1 + u) ≠ 0 := by positivity
    have hgsq : goldenInv ^ 2 = 1 - goldenInv := goldenInv_sq
    field_simp [h1u, h2u, hden]
    linear_combination -2 * (2 + u) * hgsq
  have hl_pos : 0 < l := sub_pos.mpr toReal_brjunoFun_one_goldenInv_lt_inv_goldenInv
  have hlin : w * (v * ((brjunoFun 1 u).toReal - C) - l * (v - goldenInv)) - l * (w - goldenInv) =
      w * v * ((brjunoFun 1 u).toReal - C) - l * (w * (v - goldenInv) + (w - goldenInv)) := by
    ring
  rw [hlin, hid] at hcomb
  have hneg_div : l * (-((2 * goldenInv - 1) * (u - goldenInv)) / (2 + u)) =
      -(l * ((2 * goldenInv - 1) * (u - goldenInv)) / (2 + u)) := by ring
  linarith

/-- **Balazard–Martin Theorem** (Theorem 1.1 `\label{BM}`): on $[0, 1]$, the classical Brjuno
function $B_1$ attains its global minimum at $g = (\sqrt{5} - 1)/2$. -/
theorem brjunoFun_one_min_Icc :
    ∀ x ∈ Icc (0 : ℝ) 1, brjunoFun 1 goldenInv ≤ brjunoFun 1 x := by
  let S : Set ℝ≥0∞ := Set.range (fun x : Icc (0 : ℝ) 1 ↦ brjunoFun 1 x)
  let m : ℝ≥0∞ := sInf S
  have hm_le_g : m ≤ brjunoFun 1 goldenInv :=
    sInf_le ⟨⟨goldenInv, goldenInv_pos.le, goldenInv_lt_one.le⟩, rfl⟩
  have hm_ne_top : m ≠ ⊤ := (lt_of_le_of_lt hm_le_g
    (lt_top_iff_ne_top.mpr brjunoFun_one_goldenInv_ne_top)).ne
  by_contra hnot
  push Not at hnot
  obtain ⟨x_bad, hx_bad_mem, hx_bad_lt⟩ := hnot
  have hm_le_bad : m ≤ brjunoFun 1 x_bad := sInf_le ⟨⟨x_bad, hx_bad_mem⟩, rfl⟩
  have hm_lt_g : m < brjunoFun 1 goldenInv := hm_le_bad.trans_lt hx_bad_lt
  let C : ℝ := (brjunoFun 1 goldenInv).toReal
  let m₀ : ℝ := m.toReal
  have hm_eq : ENNReal.ofReal m₀ = m := ENNReal.ofReal_toReal hm_ne_top
  have hC_eq : ENNReal.ofReal C = brjunoFun 1 goldenInv :=
    ENNReal.ofReal_toReal brjunoFun_one_goldenInv_ne_top
  have hm₀_lt_C : m₀ < C := by
    rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg, hm_eq, hC_eq]
    exact hm_lt_g
  let Δ : ℝ := C - m₀
  have hΔ_pos : 0 < Δ := sub_pos.mpr hm₀_lt_C
  let ε : ℝ := (1 - goldenInv) * Δ
  have hε_pos : 0 < ε := mul_pos (sub_pos.mpr goldenInv_lt_one) hΔ_pos
  have hm_lt_eps : m < m + ENNReal.ofReal ε := by
    rw [← hm_eq, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε_pos.le,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  obtain ⟨_, ⟨⟨x, hx_mem⟩, rfl⟩, hx_lt⟩ := sInf_lt_iff.mp hm_lt_eps
  have hx_lt_g : brjunoFun 1 x < brjunoFun 1 goldenInv := by
    refine hx_lt.trans_le ?_
    rw [← hm_eq, ← hC_eq, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε_pos.le,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
    dsimp [ε, Δ]
    nlinarith [one_half_lt_goldenInv, hΔ_pos]
  have hx_ne_top : brjunoFun 1 x ≠ ⊤ :=
    (hx_lt_g.trans (lt_top_iff_ne_top.mpr brjunoFun_one_goldenInv_ne_top)).ne
  have hx_irr : Irrational x := by
    by_contra hq
    rw [brjunoFun_of_not_irrational hq] at hx_ne_top
    exact hx_ne_top rfl
  have hx0 : 0 < x := lt_of_le_of_ne hx_mem.1 (Ne.symm hx_irr.ne_zero)
  have hx1 : x < 1 := lt_of_le_of_ne hx_mem.2 (fun h ↦ by subst h; exact absurd hx_irr (by simp))
  have hx_ne_g : x ≠ goldenInv := fun h ↦ by subst h; exact lt_irrefl _ hx_lt_g
  have hx_toReal_lt : (brjunoFun 1 x).toReal < m₀ + ε := by
    rw [← ENNReal.ofReal_lt_ofReal_iff (by positivity), ENNReal.ofReal_toReal hx_ne_top,
      ENNReal.ofReal_add ENNReal.toReal_nonneg hε_pos.le, hm_eq]
    exact hx_lt
  have hm_le_of_Icc : ∀ z ∈ Icc (0 : ℝ) 1, m₀ ≤ (brjunoFun 1 z).toReal ∨ brjunoFun 1 z = ⊤ := by
    intro z hz
    by_cases hz_top : brjunoFun 1 z = ⊤
    · exact Or.inr hz_top
    · left
      have hmz : m ≤ brjunoFun 1 z := sInf_le ⟨⟨z, hz⟩, rfl⟩
      rwa [← hm_eq, ← ENNReal.ofReal_toReal hz_top,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hmz
  rcases lt_or_gt_of_ne hx_ne_g with hlt_g | hgt_g
  · -- Case 1: x ∈ (0, g)
    obtain ⟨hy_ne_top, hrec⟩ := toReal_brjunoFun_one_step hx0 hx1 hx_ne_top
    have hy_mem : alphaGaussMap 1 x ∈ Icc (0 : ℝ) 1 := alphaGaussMap_mem_Icc (by norm_num) x
    have hm_le_y : m₀ ≤ (brjunoFun 1 (alphaGaussMap 1 x)).toReal :=
      (hm_le_of_Icc _ hy_mem).resolve_right hy_ne_top
    have hlog_gt : (1 - x) * C < -Real.log x := by
      have hanti := strictAntiOn_neg_log_div_one_sub ⟨hx0, hx1⟩
        ⟨goldenInv_pos, goldenInv_lt_one⟩ hlt_g
      dsimp only at hanti
      rw [← toReal_brjunoFun_one_goldenInv] at hanti
      have hmul := (lt_div_iff₀ (sub_pos.mpr hx1)).mp hanti
      linarith [mul_comm C (1 - x)]
    have hbound : m₀ + ε < (brjunoFun 1 x).toReal := by
      dsimp [ε, Δ]
      nlinarith [hx0, hlt_g, hΔ_pos]
    linarith
  · by_cases hlt_23 : x < 2 / 3
    · -- Case 2: x ∈ (g, 2/3)
      let v : ℝ := (1 - x) / x
      let u : ℝ := (1 - v) / v
      have hv_gt : 1 / 2 < v := by
        dsimp [v]; rw [lt_div_iff₀ hx0]; linarith
      have hv_lt : v < goldenInv := by
        dsimp [v]; rw [div_lt_iff₀ hx0]
        calc
          1 - x < 1 - goldenInv := by linarith
          _ = goldenInv ^ 2 := one_sub_goldenInv
          _ = goldenInv * goldenInv := sq goldenInv
          _ < goldenInv * x := by nlinarith [goldenInv_pos]
      have hv0 : 0 < v := by linarith
      have hv1 : v < 1 := hv_lt.trans goldenInv_lt_one
      have hu_gt : goldenInv < u := by
        dsimp [u]; rw [lt_div_iff₀ hv0]
        calc
          goldenInv * v < goldenInv * goldenInv := by nlinarith [goldenInv_pos]
          _ = goldenInv ^ 2 := (sq goldenInv).symm
          _ = 1 - goldenInv := goldenInv_sq
          _ < 1 - v := by linarith
      have hu_lt : u < 1 := by
        dsimp [u]; rw [div_lt_one hv0]; linarith
      have hv_eq : 1 / (1 + u) = v := by
        dsimp [u]; field_simp [hv0.ne']; ring
      have hx_eq : 1 / (1 + v) = x := by
        dsimp [v]; field_simp [hx0.ne']; ring
      have hBw : brjunoFun 1 (1 / (1 + 1 / (1 + u))) ≠ ⊤ := by
        rw [hv_eq, hx_eq]; exact hx_ne_top
      obtain ⟨hBu_ne, h2⟩ := two_step_phi_ineq hu_gt hu_lt hBw
      rw [hv_eq, hx_eq] at h2
      have hm_le_u : m₀ ≤ (brjunoFun 1 u).toReal :=
        (hm_le_of_Icc u ⟨(goldenInv_pos.trans hu_gt).le, hu_lt.le⟩).resolve_right hBu_ne
      have hl_pos : 0 < goldenInv⁻¹ - C :=
        sub_pos.mpr toReal_brjunoFun_one_goldenInv_lt_inv_goldenInv
      have herr_pos :
          0 < (goldenInv⁻¹ - C) * ((2 * goldenInv - 1) * (u - goldenInv)) / (2 + u) := by
        refine div_pos (mul_pos hl_pos (mul_pos ?_ (sub_pos.mpr hu_gt)))
          (by linarith [goldenInv_pos])
        linarith [one_half_lt_goldenInv]
      have hxv_lt : x * v < 1 - goldenInv := by
        rw [← hx_eq, ← hv_eq]
        have h1u : 0 < 1 + u := by linarith [goldenInv_pos]
        have h2u : 0 < 2 + u := by linarith [goldenInv_pos]
        have hprod : 1 / (1 + 1 / (1 + u)) * (1 / (1 + u)) = 1 / (2 + u) := by
          field_simp [h1u.ne', h2u.ne']; ring
        rw [hprod, div_lt_iff₀ h2u, one_sub_goldenInv]
        calc
          1 = goldenInv ^ 2 * goldenVal ^ 2 := by
            rw [← mul_pow, goldenInv_mul_goldenVal, one_pow]
          _ = goldenInv ^ 2 * (goldenVal + 1) := by rw [goldenVal_sq]
          _ = goldenInv ^ 2 * (2 + goldenInv) := by rw [goldenVal_eq_one_add_goldenInv]; ring
          _ < goldenInv ^ 2 * (2 + u) := by nlinarith [sq_pos_of_pos goldenInv_pos]
      have hxv_pos : 0 < x * v := mul_pos hx0 hv0
      have hstep_u : x * v * (m₀ - C) ≤ x * v * ((brjunoFun 1 u).toReal - C) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hm_le_u C) hxv_pos.le
      have hstep_eps : -(1 - goldenInv) * Δ < x * v * (m₀ - C) := by
        have h1 : x * v * (C - m₀) < (1 - goldenInv) * (C - m₀) :=
          mul_lt_mul_of_pos_right hxv_lt hΔ_pos
        dsimp [Δ]; linarith
      have h2g : (1 - goldenInv) * Δ < goldenInv * Δ :=
        mul_lt_mul_of_pos_right (by linarith [one_half_lt_goldenInv]) hΔ_pos
      have h2' : x * v * ((brjunoFun 1 u).toReal - C) +
          (goldenInv⁻¹ - C) * ((2 * goldenInv - 1) * (u - goldenInv)) / (2 + u) ≤
          (brjunoFun 1 x).toReal - C := h2
      have hbound : m₀ + ε < (brjunoFun 1 x).toReal := by
        dsimp [ε, Δ] at *
        linarith [herr_pos]
      dsimp [ε, Δ] at hx_toReal_lt
      linarith
    · -- Case 3: x ∈ [2/3, 1)
      have hx_gt_23 : 2 / 3 < x := lt_of_le_of_ne (not_lt.mp hlt_23) fun h ↦ by
        subst h
        exact absurd hx_irr (by
          rw [show (2 / 3 : ℝ) = ((2 / 3 : ℚ) : ℝ) by norm_num]
          exact Rat.not_irrational (2 / 3))
      obtain ⟨hv_ne_top, hrec1⟩ := toReal_brjunoFun_one_step hx0 hx1 hx_ne_top
      have hv_eq : alphaGaussMap 1 x = (1 - x) / x :=
        alphaGaussMap_one_of_mem_Ioo_half_one (by linarith) hx1
      have hv0 : 0 < (1 - x) / x := div_pos (sub_pos.mpr hx1) hx0
      have hv1 : (1 - x) / x < 1 := by rw [div_lt_one hx0]; linarith
      rw [hv_eq] at hv_ne_top hrec1
      obtain ⟨hu_ne_top, hrec2⟩ := toReal_brjunoFun_one_step hv0 hv1 hv_ne_top
      have hm_le_u : m₀ ≤ (brjunoFun 1 (alphaGaussMap 1 ((1 - x) / x))).toReal :=
        (hm_le_of_Icc _ (alphaGaussMap_mem_Icc (by norm_num) _)).resolve_right hu_ne_top
      have hlog_v : -Real.log ((1 - x) / x) = Real.log x - Real.log (1 - x) := by
        rw [Real.log_div (sub_pos.mpr hx1).ne' hx0.ne']; ring
      have hrec12 : (brjunoFun 1 x).toReal =
          -(1 - x) * Real.log x - x * Real.log (1 - x) +
            (1 - x) * (brjunoFun 1 (alphaGaussMap 1 ((1 - x) / x))).toReal := by
        rw [hrec1, hrec2, hlog_v]
        field_simp [hx0.ne']; ring
      have hpsi_gt : C < -(1 - x) * Real.log x - x * Real.log (1 - x) + (1 - x) * C :=
        brjunoFun_one_goldenInv_lt_psiTwo_two_thirds.trans
          (strictMonoOn_psiTwo ⟨le_rfl, by norm_num⟩ ⟨hx_gt_23.le, hx1⟩ hx_gt_23)
      have hbound : m₀ + ε < (brjunoFun 1 x).toReal := by
        dsimp [ε, Δ]
        nlinarith [hx_gt_23, hx1, hΔ_pos, goldenInv_sq_lt_one_half, one_sub_goldenInv]
      linarith

/-- **Balazard–Martin Theorem** (Theorem 1.1 `\label{BM}`): for all $x \in \mathbb{R}$,
$B_1(g) \le B_1(x)$. -/
theorem brjunoFun_one_ge_goldenInv (x : ℝ) : brjunoFun 1 goldenInv ≤ brjunoFun 1 x := by
  have hmod_eq : alphaMod 1 x = x - (⌊x⌋ : ℝ) := by
    rw [alphaMod_of_ge_half (by norm_num)]
    have hfl : ⌊x - 1 + 1⌋ = ⌊x⌋ := by ring_nf
    rw [hfl, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
  have hper : brjunoFun 1 (alphaMod 1 x) = brjunoFun 1 x := by
    have h1 := brjunoFun_add_intCast 1 (alphaMod 1 x) ⌊x⌋
    nth_rw 1 [hmod_eq] at h1
    rw [sub_add_cancel] at h1
    exact h1.symm
  rw [← hper]
  exact brjunoFun_one_min_Icc (alphaMod 1 x) (alphaMod_mem_Icc (by norm_num) x)

end BalazardMartin

/-! ### Noble Numbers and Local Minima Conjecture (Definition 1.2 & Conjecture 1.3) -/

section NobleAndConjecture

/-- **Definition 1.2** (Noble numbers): $\nu \in \mathbb{R}$ is a noble number if its fractional
part lies in $\bigcup_{k \in \mathbb{N}} A_1^{-k}(g)$, i.e., its regular continued fraction
expansion terminates in $\overline{1}$. -/
def IsNobleNumber (ν : ℝ) : Prop :=
  ∃ k : ℕ, (alphaGaussMap 1)^[k] (alphaMod 1 ν) = goldenInv

theorem isNobleNumber_iff (ν : ℝ) :
    IsNobleNumber ν ↔ ∃ k : ℕ, (alphaGaussMap 1)^[k] (alphaMod 1 ν) = goldenInv :=
  Iff.rfl

theorem isNobleNumber_goldenInv : IsNobleNumber goldenInv :=
  ⟨0, by simp [alphaMod_eq_self le_rfl goldenInv_pos.le goldenInv_lt_one]⟩

theorem isNobleNumber_goldenInv_sq : IsNobleNumber (goldenInv ^ 2) := by
  refine ⟨1, ?_⟩
  have hmod : alphaMod 1 (goldenInv ^ 2) = goldenInv ^ 2 :=
    alphaMod_eq_self le_rfl (sq_nonneg _) (goldenInv_sq_lt_one_half.trans (by norm_num))
  rw [Function.iterate_one, hmod,
    alphaGaussMap_one_of_mem_Ioo_third_half one_third_lt_goldenInv_sq goldenInv_sq_lt_one_half]
  have h12g : 1 - 2 * goldenInv ^ 2 = goldenInv ^ 3 := by
    have hgsq : goldenInv ^ 2 = 1 - goldenInv := goldenInv_sq
    calc
      1 - 2 * goldenInv ^ 2 = 1 - 2 * (1 - goldenInv) := by rw [hgsq]
      _ = goldenInv - (1 - goldenInv) := by ring
      _ = goldenInv - goldenInv ^ 2 := by rw [hgsq]
      _ = goldenInv * (1 - goldenInv) := by ring
      _ = goldenInv * goldenInv ^ 2 := by rw [← hgsq]
      _ = goldenInv ^ 3 := by ring
  rw [h12g]
  have hg_ne : goldenInv ≠ 0 := goldenInv_pos.ne'
  field_simp [hg_ne]

theorem isNobleNumber_add_intCast (ν : ℝ) (k : ℤ) :
    IsNobleNumber (ν + k) ↔ IsNobleNumber ν := by
  simp [IsNobleNumber, alphaMod_add_intCast]

private lemma gaussBranch_mem_Ioo {d : ℕ} (hd : 1 ≤ d) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    GenContFract.gaussBranch (d : ℝ) y ∈ Ioo (0 : ℝ) 1 := by
  rw [GenContFract.gaussBranch_eq_inv]
  have hd_pos : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  refine ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

private lemma alphaGaussMap_one_gaussBranch {d : ℕ} (hd : 1 ≤ d) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) :
    alphaGaussMap 1 (GenContFract.gaussBranch (d : ℝ) y) = y := by
  have hx := gaussBranch_mem_Ioo hd hy0 hy1
  rw [alphaGaussMap_of_ne_zero hx.1.ne', GenContFract.gaussBranch_eq_inv, inv_inv]
  have hfl : ⌊(d : ℝ) + y - 1 + 1⌋ = (d : ℤ) := by
    have h1 : ⌊(y : ℝ) + (d : ℤ)⌋ = ⌊y⌋ + (d : ℤ) := Int.floor_add_intCast y d
    have h2 : ⌊y⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hy0.le, hy1⟩
    have h3 : (d : ℝ) + y - 1 + 1 = y + (d : ℤ) := by push_cast; ring
    rw [h3, h1, h2, zero_add]
  rw [hfl, Int.cast_natCast, add_sub_cancel_left, abs_of_pos hy0]

private lemma foldr_gaussBranch_goldenInv_mem_Ioo :
    ∀ {S : List ℕ}, (∀ d ∈ S, 1 ≤ d) →
      (S.map (Nat.cast : ℕ → ℝ)).foldr GenContFract.gaussBranch goldenInv ∈ Ioo (0 : ℝ) 1
  | [], _ => ⟨goldenInv_pos, goldenInv_lt_one⟩
  | d :: rest, hS => by
    have hd : 1 ≤ d := hS d List.mem_cons_self
    have hrest := foldr_gaussBranch_goldenInv_mem_Ioo
      fun b hb ↦ hS b (List.mem_cons_of_mem d hb)
    simpa only [List.map_cons, List.foldr_cons] using gaussBranch_mem_Ioo hd hrest.1 hrest.2

private lemma iterate_alphaGaussMap_foldr_gaussBranch :
    ∀ {S : List ℕ}, (∀ d ∈ S, 1 ≤ d) →
      (alphaGaussMap 1)^[S.length]
        ((S.map (Nat.cast : ℕ → ℝ)).foldr GenContFract.gaussBranch goldenInv) = goldenInv
  | [], _ => rfl
  | d :: rest, hS => by
    have hd : 1 ≤ d := hS d List.mem_cons_self
    have hrest_pos := foldr_gaussBranch_goldenInv_mem_Ioo
      fun b hb ↦ hS b (List.mem_cons_of_mem d hb)
    rw [List.length_cons, Function.iterate_succ_apply, List.map_cons, List.foldr_cons,
      alphaGaussMap_one_gaussBranch hd hrest_pos.1 hrest_pos.2]
    exact iterate_alphaGaussMap_foldr_gaussBranch fun b hb ↦ hS b (List.mem_cons_of_mem d hb)

private lemma exists_block_of_iterate_eq_goldenInv :
    ∀ {k : ℕ} {x : ℝ}, 0 ≤ x → x < 1 → (alphaGaussMap 1)^[k] x = goldenInv →
      ∃ S : List ℕ, (∀ d ∈ S, 1 ≤ d) ∧
        x = (S.map (Nat.cast : ℕ → ℝ)).foldr GenContFract.gaussBranch goldenInv
  | 0, x, _, _, hk => ⟨[], by simp, by simpa using hk⟩
  | k + 1, x, hx0, hx1, hk => by
    have hx_ne : x ≠ 0 := by
      intro h0
      subst h0
      have hzero : ∀ m : ℕ, (alphaGaussMap 1)^[m] 0 = 0 := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, alphaGaussMap_zero]
      rw [hzero] at hk
      exact goldenInv_pos.ne' hk.symm
    have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_ne)
    have hAx_mem := alphaGaussMap_mem_Icc (α := 1) (by norm_num) x
    have hAx_lt : alphaGaussMap 1 x < 1 := by
      refine lt_of_le_of_ne hAx_mem.2 fun h1 ↦ ?_
      have hA1 : alphaGaussMap 1 1 = 0 := by simp [alphaGaussMap_def]
      have h0 : ∀ m : ℕ, (alphaGaussMap 1)^[m] 1 = 0 ∨ m = 0 := fun m ↦ by
        cases m with
        | zero => exact Or.inr rfl
        | succ m =>
          left
          rw [Function.iterate_succ_apply, hA1]
          induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply', ih, alphaGaussMap_zero]
      rw [Function.iterate_succ_apply, h1] at hk
      rcases h0 k with hkz | rfl
      · rw [hkz] at hk; exact goldenInv_pos.ne' hk.symm
      · exact goldenInv_lt_one.ne' hk
    rw [Function.iterate_succ_apply] at hk
    obtain ⟨S', hS', hAx_eq⟩ := exists_block_of_iterate_eq_goldenInv hAx_mem.1 hAx_lt hk
    have hinv_gt : 1 < x⁻¹ := (one_lt_inv₀ hx_pos).mpr hx1
    have hfl_pos : 1 ≤ ⌊x⁻¹⌋ := Int.le_floor.mpr (by push_cast; linarith)
    let d : ℕ := ⌊x⁻¹⌋.toNat
    have hd_cast : (d : ℤ) = ⌊x⁻¹⌋ := Int.toNat_of_nonneg (by linarith)
    have hd_ge : 1 ≤ d := by omega
    have hAx_formula : alphaGaussMap 1 x = x⁻¹ - (d : ℝ) := by
      rw [alphaGaussMap_of_ne_zero hx_ne]
      have hfl1 : ⌊x⁻¹ - 1 + 1⌋ = ⌊x⁻¹⌋ := by ring_nf
      rw [hfl1, ← hd_cast, Int.cast_natCast, abs_of_nonneg]
      have hle : (⌊x⁻¹⌋ : ℝ) ≤ x⁻¹ := Int.floor_le _
      rw [← hd_cast, Int.cast_natCast] at hle
      linarith
    refine ⟨d :: S', ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hd_ge
      · exact hS' b hb'
    · rw [List.map_cons, List.foldr_cons, ← hAx_eq, GenContFract.gaussBranch_eq_inv, hAx_formula]
      have hsum : (d : ℝ) + (x⁻¹ - (d : ℝ)) = x⁻¹ := by ring
      rw [hsum, inv_inv]

/-- Characterization of noble numbers via finite regular continued fraction blocks
$\nu = a_0 + [0; a_1, \dots, a_n, g]$ with $a_i \ge 1$. -/
theorem isNobleNumber_iff_exists_block (ν : ℝ) :
    IsNobleNumber ν ↔
      ∃ (a₀ : ℤ) (S : List ℕ), (∀ d ∈ S, 1 ≤ d) ∧
        ν = (a₀ : ℝ) +
          (S.map (Nat.cast : ℕ → ℝ)).foldr GenContFract.gaussBranch goldenInv := by
  constructor
  · rintro ⟨k, hk⟩
    have hmod_eq : alphaMod 1 ν = ν - (⌊ν⌋ : ℝ) := by
      rw [alphaMod_of_ge_half (by norm_num)]
      have hfl : ⌊ν - 1 + 1⌋ = ⌊ν⌋ := by ring_nf
      rw [hfl, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le ν))]
    have hmod_lt : alphaMod 1 ν < 1 := by
      rw [hmod_eq]; linarith [Int.lt_floor_add_one ν]
    obtain ⟨S, hS, hfold⟩ := exists_block_of_iterate_eq_goldenInv (alphaMod_nonneg 1 ν) hmod_lt hk
    refine ⟨⌊ν⌋, S, hS, ?_⟩
    linarith [hmod_eq, hfold]
  · rintro ⟨a₀, S, hS, rfl⟩
    have hx_mem := foldr_gaussBranch_goldenInv_mem_Ioo hS
    have hmod_eq :
        alphaMod 1
          ((a₀ : ℝ) + (S.map (Nat.cast : ℕ → ℝ)).foldr GenContFract.gaussBranch goldenInv) =
          (S.map (Nat.cast : ℕ → ℝ)).foldr GenContFract.gaussBranch goldenInv := by
      rw [add_comm, alphaMod_add_intCast, alphaMod_eq_self le_rfl hx_mem.1.le hx_mem.2]
    exact ⟨S.length, by rw [hmod_eq]; exact iterate_alphaGaussMap_foldr_gaussBranch hS⟩

/-- **Conjecture 1.3** (Local Minima Conjecture for $B_1$): the set of local minima of the
classical Brjuno function $B_1$ coincides with the set of noble numbers $\mathcal{N}$. -/
def LocalMinimaConjecture : Prop :=
  ∀ x : ℝ, IsLocalMin (brjunoFun 1) x ↔ IsNobleNumber x

end NobleAndConjecture

end Papers.arxiv_2401_17679
