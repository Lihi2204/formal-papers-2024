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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The Matching Map $\phi$, Difference Weight $h$, and Threshold $\gamma^*$

Formalization of the matching map $\phi(t) = (1 + t) / (2 + t)$, the difference weight $h(y)$
from Lemma 5.6 (`\label{l:matching}`, `BCM.tex:1248, 1260`), and the unique root
$\gamma^* \in (1 - \gamma, 3/5)$ from Theorem 1.7 (`\label{monotonic}`,
`BCM.tex:320-324, 1333`) of Bakhtawar--Carminati--Marmi (`arXiv:2401.17679v2`) under standard Lean
axioms only.

## Main declarations

- `matchingPhi`: matching map $\phi(t) = (1 + t) / (2 + t)$, with monotonicity, fixed point $g$,
  silver symmetry $\phi(\gamma) = 1 - \gamma$, and forward iteration growth toward $g$.
- `matchingWeight`, `matchingWeightDeriv`: difference weight $h(y)$ and its derivative $h'(y)$ on
  $(1/2, 1)$, with continuity on $[1/2, 1)$ and strict concavity ($h'$ strictly decreasing).
- `gammaStar`: the unique root of $h$ in $(1/2, 1)$, satisfying
  $1/2 < 1 - \gamma < \gamma^* < 59/100 < 3/5 < g$, with $h > 0$ on $(1/2, \gamma^*)$ and $h < 0$
  on $(\gamma^*, 1)$.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2401_17679

/-! ### The Matching Map $\phi(t) = (1 + t) / (2 + t)$ -/

section MatchingPhi

/-- The matching boundary map $\phi(t) = (1 + t) / (2 + t)$ (`BCM.tex:1248`). -/
noncomputable def matchingPhi (t : ℝ) : ℝ := (1 + t) / (2 + t)

theorem matchingPhi_def (t : ℝ) : matchingPhi t = (1 + t) / (2 + t) := by rfl

theorem one_sub_matchingPhi {t : ℝ} (ht : 2 + t ≠ 0) :
    1 - matchingPhi t = (2 + t)⁻¹ := by
  rw [matchingPhi_def]
  field_simp [ht]
  ring

theorem matchingPhi_strictMonoOn : StrictMonoOn matchingPhi (Ici 0) := by
  intro a ha b hb hab
  have ha2 : (0 : ℝ) < 2 + a := by linarith [mem_Ici.mp ha]
  have hb2 : (0 : ℝ) < 2 + b := by linarith [mem_Ici.mp hb]
  rw [matchingPhi_def, matchingPhi_def, div_lt_div_iff₀ ha2 hb2]
  nlinarith

theorem matchingPhi_half : matchingPhi (1 / 2) = 3 / 5 := by
  norm_num [matchingPhi_def]

theorem matchingPhi_goldenInv : matchingPhi goldenInv = goldenInv := by
  rw [matchingPhi_def, div_eq_iff (by linarith [goldenInv_pos] : 2 + goldenInv ≠ 0)]
  linear_combination -goldenInv_sq

theorem matchingPhi_silverInv : matchingPhi silverInv = 1 - silverInv := by
  rw [matchingPhi_def, div_eq_iff (by linarith [silverInv_pos] : 2 + silverInv ≠ 0)]
  have hs := silverInv_sq
  nlinarith

theorem lt_matchingPhi_of_mem_Ico {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < goldenInv) :
    t < matchingPhi t := by
  rw [matchingPhi_def, lt_div_iff₀ (by linarith : (0 : ℝ) < 2 + t)]
  have hprod : (goldenInv - t) * (1 + goldenInv + t) = 1 - t - t ^ 2 := by
    linear_combination goldenInv_sq
  have hpos : 0 < (goldenInv - t) * (1 + goldenInv + t) :=
    mul_pos (sub_pos.mpr ht1) (by linarith [goldenInv_pos])
  linarith

theorem matchingPhi_lt_goldenInv {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < goldenInv) :
    matchingPhi t < goldenInv := by
  rw [← matchingPhi_goldenInv]
  exact matchingPhi_strictMonoOn ht0 goldenInv_pos.le ht1

private lemma goldenInv_sub_matchingPhi_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < goldenInv) :
    goldenInv - matchingPhi t ≤ (1 / 4 : ℝ) * (goldenInv - t) := by
  have hdiff : goldenInv - matchingPhi t =
      (goldenInv - t) / ((2 + goldenInv) * (2 + t)) := by
    nth_rw 1 [← matchingPhi_goldenInv]
    rw [matchingPhi_def, matchingPhi_def]
    have hg2 : 0 < 2 + goldenInv := by linarith [goldenInv_pos]
    have ht2 : 0 < 2 + t := by linarith
    field_simp [hg2.ne', ht2.ne']
    ring
  have hinv : ((2 + goldenInv) * (2 + t))⁻¹ ≤ (1 / 4 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith [goldenInv_pos])
  rw [hdiff, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right hinv (sub_nonneg.mpr ht1.le)

private lemma iterate_matchingPhi_mem_Ico {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < goldenInv) (n : ℕ) :
    0 ≤ matchingPhi^[n] t ∧ matchingPhi^[n] t < goldenInv ∧
      goldenInv - matchingPhi^[n] t ≤ (1 / 4 : ℝ) ^ n * (goldenInv - t) := by
  induction n with
  | zero => simp [ht0, ht1]
  | succ n ih =>
    rcases ih with ⟨hn0, hn1, hnd⟩
    rw [Function.iterate_succ_apply']
    refine ⟨hn0.trans (lt_matchingPhi_of_mem_Ico hn0 hn1).le,
      matchingPhi_lt_goldenInv hn0 hn1, ?_⟩
    have hstep := goldenInv_sub_matchingPhi_le hn0 hn1
    have hmul := mul_le_mul_of_nonneg_left hnd (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [pow_succ']
    linarith

theorem exists_iterate_matchingPhi_gt {t u : ℝ} (ht0 : 0 ≤ t) (htg : t < goldenInv)
    (hu : u < goldenInv) : ∃ N : ℕ, u < matchingPhi^[N] t := by
  have hgt_pos : 0 < goldenInv - t := sub_pos.mpr htg
  have hgu_pos : 0 < goldenInv - u := sub_pos.mpr hu
  obtain ⟨N, hN⟩ :=
    exists_pow_lt_of_lt_one (div_pos hgu_pos hgt_pos) (by norm_num : (1 / 4 : ℝ) < 1)
  have hN' : (1 / 4 : ℝ) ^ N * (goldenInv - t) < goldenInv - u := (lt_div_iff₀ hgt_pos).mp hN
  refine ⟨N, ?_⟩
  have hiter := (iterate_matchingPhi_mem_Ico ht0 htg N).2.2
  linarith

end MatchingPhi

/-! ### Difference Weight $h(y)$, Derivative $h'(y)$, and Strict Concavity -/

section MatchingWeight

/-- The matching difference weight $h(y)$ from Lemma 5.6 (`BCM.tex:1260`). -/
noncomputable def matchingWeight (y : ℝ) : ℝ :=
  (y - 1) * Real.log y + y * Real.log (1 - y) - (2 * y - 1) * Real.log (2 * y - 1)

theorem matchingWeight_def (y : ℝ) :
    matchingWeight y =
      (y - 1) * Real.log y + y * Real.log (1 - y) - (2 * y - 1) * Real.log (2 * y - 1) := by
  rfl

theorem matchingWeight_eq_logs {y : ℝ} (hy0 : 1 / 2 < y) (hy1 : y < 1) :
    matchingWeight y =
      Real.log (1 / y) + y * Real.log (y / (2 * y - 1)) - Real.log (1 / (1 - y)) -
        (1 - y) * Real.log ((1 - y) / (2 * y - 1)) := by
  have hy_pos : 0 < y := by linarith
  have h1y_pos : 0 < 1 - y := by linarith
  have h2y_pos : 0 < 2 * y - 1 := by linarith
  rw [matchingWeight_def, one_div, Real.log_inv, one_div, Real.log_inv,
    Real.log_div hy_pos.ne' h2y_pos.ne', Real.log_div h1y_pos.ne' h2y_pos.ne']
  ring

theorem matchingWeight_eq {y : ℝ} (hy0 : 1 / 2 < y) (hy1 : y < 1) :
    matchingWeight y =
      -Real.log y + Real.log (1 - y) + y * Real.log y - (1 - y) * Real.log (1 - y) -
        (2 * y - 1) * Real.log (2 * y - 1) := by
  have hy_pos : 0 < y := by linarith
  have h1y_pos : 0 < 1 - y := by linarith
  have h2y_pos : 0 < 2 * y - 1 := by linarith
  rw [matchingWeight_eq_logs hy0 hy1, one_div, Real.log_inv, one_div, Real.log_inv,
    Real.log_div hy_pos.ne' h2y_pos.ne', Real.log_div h1y_pos.ne' h2y_pos.ne']
  ring

theorem matchingWeight_half : matchingWeight (1 / 2) = 0 := by
  rw [matchingWeight_def]
  norm_num

theorem continuousOn_matchingWeight : ContinuousOn matchingWeight (Ico (1 / 2) 1) := by
  have h1 : ContinuousOn (fun y : ℝ ↦ (y - 1) * Real.log y) (Ico (1 / 2) 1) :=
    (continuous_id.sub continuous_const).continuousOn.mul
      (Real.continuousOn_log.mono fun y hy ↦ ne_of_gt (by linarith [hy.1]))
  have h2 : ContinuousOn (fun y : ℝ ↦ y * Real.log (1 - y)) (Ico (1 / 2) 1) :=
    continuous_id.continuousOn.mul
      (Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
        fun y hy ↦ ne_of_gt (by linarith [hy.2]))
  have h3 : ContinuousOn (fun y : ℝ ↦ (2 * y - 1) * Real.log (2 * y - 1)) (Ico (1 / 2) 1) :=
    (Real.continuous_mul_log.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn
  change ContinuousOn
    (fun y : ℝ ↦ (y - 1) * Real.log y + y * Real.log (1 - y) -
      (2 * y - 1) * Real.log (2 * y - 1)) (Ico (1 / 2) 1)
  exact (h1.add h2).sub h3

/-- Derivative $h'(y)$ of the matching weight on $(1/2, 1)$. -/
noncomputable def matchingWeightDeriv (y : ℝ) : ℝ :=
  Real.log y + (y - 1) / y + Real.log (1 - y) - y / (1 - y) - 2 * Real.log (2 * y - 1) - 2

theorem matchingWeightDeriv_def (y : ℝ) :
    matchingWeightDeriv y =
      Real.log y + (y - 1) / y + Real.log (1 - y) - y / (1 - y) -
        2 * Real.log (2 * y - 1) - 2 := by
  rfl

theorem hasDerivAt_matchingWeight {y : ℝ} (hy0 : 1 / 2 < y) (hy1 : y < 1) :
    HasDerivAt matchingWeight (matchingWeightDeriv y) y := by
  have hy_ne : y ≠ 0 := by linarith
  have h1y_ne : 1 - y ≠ 0 := by linarith
  have h2y_ne : 2 * y - 1 ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun s : ℝ ↦ (s - 1) * Real.log s)
      (1 * Real.log y + (y - 1) * y⁻¹) y :=
    ((hasDerivAt_id' y).sub_const 1).mul (Real.hasDerivAt_log hy_ne)
  have hd_log1y : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((0 - 1) / (1 - y)) y :=
    ((hasDerivAt_const y 1).sub (hasDerivAt_id' y)).log h1y_ne
  have hd2 : HasDerivAt (fun s : ℝ ↦ s * Real.log (1 - s))
      (1 * Real.log (1 - y) + y * ((0 - 1) / (1 - y))) y :=
    (hasDerivAt_id' y).mul hd_log1y
  have hd_lin2 : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) (2 * 1) y :=
    ((hasDerivAt_id' y).const_mul 2).sub_const 1
  have hd3 : HasDerivAt (fun s : ℝ ↦ (2 * s - 1) * Real.log (2 * s - 1))
      ((2 * 1) * Real.log (2 * y - 1) + (2 * y - 1) * ((2 * 1) / (2 * y - 1))) y :=
    hd_lin2.mul (hd_lin2.log h2y_ne)
  have hsum : HasDerivAt
      (fun s : ℝ ↦ (s - 1) * Real.log s + s * Real.log (1 - s) -
        (2 * s - 1) * Real.log (2 * s - 1))
      (1 * Real.log y + (y - 1) * y⁻¹ + (1 * Real.log (1 - y) + y * ((0 - 1) / (1 - y))) -
        ((2 * 1) * Real.log (2 * y - 1) + (2 * y - 1) * ((2 * 1) / (2 * y - 1)))) y :=
    (hd1.add hd2).sub hd3
  change HasDerivAt matchingWeight _ y at hsum
  refine hsum.congr_deriv ?_
  rw [matchingWeightDeriv_def, mul_div_cancel₀ _ h2y_ne]
  field_simp [hy_ne, h1y_ne]
  ring

private lemma hasDerivAt_matchingWeightDeriv {y : ℝ} (hy0 : 1 / 2 < y) (hy1 : y < 1) :
    HasDerivAt matchingWeightDeriv
      (1 / y + 1 / y ^ 2 - 1 / (1 - y) - 1 / (1 - y) ^ 2 - 4 / (2 * y - 1)) y := by
  have hy_ne : y ≠ 0 := by linarith
  have h1y_ne : 1 - y ≠ 0 := by linarith
  have h2y_ne : 2 * y - 1 ≠ 0 := by linarith
  have hd_log : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy_ne
  have hd_q1 : HasDerivAt (fun s : ℝ ↦ (s - 1) / s)
      ((1 * y - (y - 1) * 1) / y ^ 2) y :=
    ((hasDerivAt_id' y).sub_const 1).div (hasDerivAt_id' y) hy_ne
  have hd_log1y : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((0 - 1) / (1 - y)) y :=
    ((hasDerivAt_const y 1).sub (hasDerivAt_id' y)).log h1y_ne
  have hd_q2 : HasDerivAt (fun s : ℝ ↦ s / (1 - s))
      ((1 * (1 - y) - y * (0 - 1)) / (1 - y) ^ 2) y :=
    (hasDerivAt_id' y).div ((hasDerivAt_const y 1).sub (hasDerivAt_id' y)) h1y_ne
  have hd_log2y : HasDerivAt (fun s : ℝ ↦ 2 * Real.log (2 * s - 1))
      (2 * ((2 * 1) / (2 * y - 1))) y :=
    (((hasDerivAt_id' y).const_mul 2).sub_const 1).log h2y_ne |>.const_mul 2
  have hd_all : HasDerivAt
      (fun s : ℝ ↦ Real.log s + (s - 1) / s + Real.log (1 - s) - s / (1 - s) -
        2 * Real.log (2 * s - 1) - 2)
      (y⁻¹ + (1 * y - (y - 1) * 1) / y ^ 2 + (0 - 1) / (1 - y) -
        (1 * (1 - y) - y * (0 - 1)) / (1 - y) ^ 2 -
        2 * ((2 * 1) / (2 * y - 1))) y :=
    ((((hd_log.add hd_q1).add hd_log1y).sub hd_q2).sub hd_log2y).sub_const 2
  change HasDerivAt matchingWeightDeriv _ y at hd_all
  refine hd_all.congr_deriv ?_
  field_simp [hy_ne, h1y_ne, h2y_ne]
  ring

private lemma continuousOn_matchingWeightDeriv :
    ContinuousOn matchingWeightDeriv (Ioo (1 / 2) 1) := by
  have h1 : ContinuousOn (fun y : ℝ ↦ Real.log y + (y - 1) / y) (Ioo (1 / 2) 1) :=
    (Real.continuousOn_log.mono fun y hy ↦ ne_of_gt (by linarith [hy.1])).add
      ((continuous_id.sub continuous_const).continuousOn.div continuous_id.continuousOn
        fun y hy ↦ ne_of_gt (by linarith [hy.1]))
  have h2 : ContinuousOn (fun y : ℝ ↦ Real.log (1 - y)) (Ioo (1 / 2) 1) :=
    Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
      fun y hy ↦ ne_of_gt (by linarith [hy.2])
  have h3 : ContinuousOn (fun y : ℝ ↦ y / (1 - y)) (Ioo (1 / 2) 1) :=
    continuous_id.continuousOn.div (continuous_const.sub continuous_id).continuousOn
      fun y hy ↦ ne_of_gt (by linarith [hy.2])
  have h4 : ContinuousOn (fun y : ℝ ↦ 2 * Real.log (2 * y - 1)) (Ioo (1 / 2) 1) :=
    continuousOn_const.mul
      (Real.continuousOn_log.comp
        ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
        fun y hy ↦ ne_of_gt (by linarith [hy.1]))
  change ContinuousOn
    (fun y : ℝ ↦ Real.log y + (y - 1) / y + Real.log (1 - y) - y / (1 - y) -
      2 * Real.log (2 * y - 1) - 2) (Ioo (1 / 2) 1)
  exact ((((h1.add h2).sub h3).sub h4).sub continuousOn_const)

theorem strictAntiOn_matchingWeightDeriv :
    StrictAntiOn matchingWeightDeriv (Ioo (1 / 2) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo (1 / 2) 1) continuousOn_matchingWeightDeriv ?_
  intro y hy
  rw [interior_Ioo] at hy
  rw [(hasDerivAt_matchingWeightDeriv hy.1 hy.2).deriv]
  have h1y_pos : 0 < 1 - y := by linarith [hy.2]
  have h1y_lt : 1 - y < y := by linarith [hy.1]
  have h2y_pos : 0 < 2 * y - 1 := by linarith [hy.1]
  have hinv1 : 1 / y < 1 / (1 - y) := one_div_lt_one_div_of_lt h1y_pos h1y_lt
  have hinv2 : 1 / y ^ 2 < 1 / (1 - y) ^ 2 :=
    one_div_lt_one_div_of_lt (sq_pos_of_pos h1y_pos)
      (sq_lt_sq' (by linarith [hy.1, hy.2]) h1y_lt)
  have h4 : 0 < 4 / (2 * y - 1) := div_pos (by norm_num) h2y_pos
  linarith

end MatchingWeight

/-! ### Numerical Sign Witnesses and the Root $\gamma^* \in (1 - \gamma, 3/5)$ -/

section RootGammaStar

private lemma lt_sqrt_num {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < b) : a < Real.sqrt b :=
  Real.sqrt_sq ha ▸ Real.sqrt_lt_sqrt (sq_nonneg a) h

private lemma sqrt_lt_num {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a < b ^ 2) :
    Real.sqrt a < b :=
  Real.sqrt_sq hb ▸ Real.sqrt_lt_sqrt ha h

private lemma sqrt_two_gt : (1414 : ℝ) / 1000 < Real.sqrt 2 :=
  lt_sqrt_num (by norm_num) (by norm_num)

private lemma sqrt_two_lt : Real.sqrt 2 < (1415 : ℝ) / 1000 :=
  sqrt_lt_num (by norm_num) (by norm_num) (by norm_num)

private lemma one_sub_silverInv_lt_059 : 1 - silverInv < (59 : ℝ) / 100 := by
  have h : (141 : ℝ) / 100 < Real.sqrt 2 := lt_sqrt_num (by norm_num) (by norm_num)
  rw [silverInv_def]
  linarith

private lemma one_half_lt_one_sub_silverInv : (1 : ℝ) / 2 < 1 - silverInv := by
  linarith [silverInv_lt_one_half]

private lemma three_fifths_lt_goldenInv : (3 : ℝ) / 5 < goldenInv := by
  have h : (11 : ℝ) / 5 < Real.sqrt 5 := lt_sqrt_num (by norm_num) (by norm_num)
  rw [goldenInv_def]
  linarith

theorem matchingWeight_one_sub_silverInv_pos : 0 < matchingWeight (1 - silverInv) := by
  have h1g_eq : 1 - silverInv = Real.sqrt 2 * silverInv := by
    rw [silverInv_def]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -h2
  have h2g_eq : 2 * (1 - silverInv) - 1 = silverInv ^ 2 := by
    rw [silverInv_sq]
    ring
  have hlog1g : Real.log (1 - silverInv) = Real.log 2 / 2 + Real.log silverInv := by
    rw [h1g_eq, Real.log_mul (Real.sqrt_pos.mpr (by norm_num)).ne' silverInv_pos.ne',
      Real.log_sqrt (by norm_num)]
  have hlog2g : Real.log (2 * (1 - silverInv) - 1) = 2 * Real.log silverInv := by
    rw [h2g_eq, Real.log_pow]
    push_cast
    ring
  have hw_eq : matchingWeight (1 - silverInv) =
      silverInv * (silverInv * (-Real.log silverInv) - Real.log 2 / 2) := by
    rw [matchingWeight_def, hlog1g, hlog2g, h2g_eq, sub_sub_cancel_left, sub_sub_cancel]
    have hs := silverInv_sq
    linear_combination -Real.log silverInv * hs
  have hlog_inv : -Real.log silverInv = Real.log 2 + Real.log (silverVal / 2) := by
    rw [← Real.log_inv, ← silverVal_eq_inv_silverInv]
    nth_rw 1 [show silverVal = 2 * (silverVal / 2) by ring]
    rw [Real.log_mul (by norm_num) (by rw [silverVal_def]; positivity)]
  have hlog_half_sv : 3 - 2 * Real.sqrt 2 ≤ Real.log (silverVal / 2) := by
    have hpos : 0 < silverVal / 2 := by rw [silverVal_def]; positivity
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have hinv : (silverVal / 2)⁻¹ = 2 * silverInv := by
      rw [inv_div, show (2 : ℝ) / silverVal = 2 * silverVal⁻¹ by ring, silverVal_eq_inv_silverInv,
        inv_inv]
    rw [hinv, silverInv_def] at h1
    linarith
  have hneg_log_lo : (863 : ℝ) / 1000 < -Real.log silverInv := by
    linarith [hlog_inv, hlog_half_sv, Real.log_two_gt_d9, sqrt_two_lt]
  have hsv_lo : (414 : ℝ) / 1000 < silverInv := by
    rw [silverInv_def]
    linarith [sqrt_two_gt]
  have hprod : (357 : ℝ) / 1000 < silverInv * (-Real.log silverInv) :=
    lt_of_lt_of_le (by norm_num)
      (mul_le_mul hsv_lo.le hneg_log_lo.le (by norm_num) silverInv_pos.le)
  have hhalf_log2 : Real.log 2 / 2 < (347 : ℝ) / 1000 := by
    linarith [Real.log_two_lt_d9]
  rw [hw_eq]
  exact mul_pos silverInv_pos (by linarith)

theorem matchingWeight_059_neg : matchingWeight (59 / 100) < 0 := by
  have h59 : Real.log (59 / 100 : ℝ) = Real.log 59 - Real.log 100 :=
    Real.log_div (by norm_num) (by norm_num)
  have h41 : Real.log (41 / 100 : ℝ) = Real.log 41 - Real.log 100 :=
    Real.log_div (by norm_num) (by norm_num)
  have h18 : Real.log (9 / 50 : ℝ) = Real.log 18 - Real.log 100 := by
    rw [show (9 / 50 : ℝ) = 18 / 100 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have hw : 100 * matchingWeight (59 / 100) =
      -41 * Real.log 59 + 59 * Real.log 41 - 18 * Real.log 18 := by
    rw [matchingWeight_def]
    norm_num
    rw [h59, h41, h18]
    ring
  have hlog60 : Real.log (60 : ℝ) = 2 * Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (60 : ℝ) = 2 ^ 2 * 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    ring
  have hlog59_lo : 2 * Real.log 2 + Real.log 3 + Real.log 5 - 1 / 59 ≤ Real.log 59 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 59 / 60)
    have hdiv : Real.log (59 / 60 : ℝ) = Real.log 59 - Real.log 60 :=
      Real.log_div (by norm_num) (by norm_num)
    norm_num at h1
    linarith
  have hlog81_2 : Real.log (81 / 2 : ℝ) = 4 * Real.log 3 - Real.log 2 := by
    rw [show (81 / 2 : ℝ) = 3 ^ 4 / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  have hlog41_hi : Real.log 41 ≤ 4 * Real.log 3 - Real.log 2 + 1 / 81 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 82 / 81)
    have hdiv : Real.log (82 / 81 : ℝ) = Real.log 41 - Real.log (81 / 2) := by
      rw [show (82 / 81 : ℝ) = 41 / (81 / 2) by norm_num,
        Real.log_div (by norm_num) (by norm_num)]
    linarith
  have hlog18 : Real.log (18 : ℝ) = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  have h100_neg : 100 * matchingWeight (59 / 100) < 0 := by
    linarith [hw, hlog59_lo, hlog41_hi, hlog18,
      Real.log_two_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]
  linarith

theorem matchingWeight_goldenInv_neg : matchingWeight goldenInv < 0 := by
  have h1g : 1 - goldenInv = goldenInv ^ 2 := goldenInv_sq.symm
  have h2g : 2 * goldenInv - 1 = goldenInv ^ 3 := by
    have hg := goldenInv_sq
    calc
      2 * goldenInv - 1 = goldenInv - (1 - goldenInv) := by ring
      _ = goldenInv - goldenInv ^ 2 := by rw [hg]
      _ = goldenInv * (1 - goldenInv) := by ring
      _ = goldenInv * goldenInv ^ 2 := by rw [hg]
      _ = goldenInv ^ 3 := by ring
  have hw : matchingWeight goldenInv = (2 - 3 * goldenInv) * Real.log goldenInv := by
    rw [matchingWeight_def, h1g, h2g, Real.log_pow, Real.log_pow]
    push_cast
    rw [← h2g]
    ring
  have hcoef_pos : 0 < 2 - 3 * goldenInv := by
    have h3 : 3 * Real.sqrt 5 < 7 := by
      have hsq : 45 < (7 : ℝ) ^ 2 := by norm_num
      have hs := sqrt_lt_num (by norm_num) (by norm_num) hsq
      rw [show (45 : ℝ) = 3 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)] at hs
      exact hs
    rw [goldenInv_def]
    linarith
  have hlog_neg : Real.log goldenInv < 0 := Real.log_neg goldenInv_pos goldenInv_lt_one
  rw [hw]
  exact mul_neg_of_pos_of_neg hcoef_pos hlog_neg

private lemma exists_matchingWeight_eq_zero :
    ∃ c ∈ Ioo (1 - silverInv) (59 / 100), matchingWeight c = 0 := by
  have hab : 1 - silverInv ≤ (59 : ℝ) / 100 := one_sub_silverInv_lt_059.le
  have hsub : Icc (1 - silverInv) (59 / 100) ⊆ Ico (1 / 2) 1 := fun x hx ↦
    ⟨one_half_lt_one_sub_silverInv.le.trans hx.1, hx.2.trans_lt (by norm_num)⟩
  have hcont : ContinuousOn matchingWeight (Icc (1 - silverInv) (59 / 100)) :=
    continuousOn_matchingWeight.mono hsub
  have h0 : (0 : ℝ) ∈ Icc (matchingWeight (59 / 100)) (matchingWeight (1 - silverInv)) :=
    ⟨matchingWeight_059_neg.le, matchingWeight_one_sub_silverInv_pos.le⟩
  obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hab hcont h0
  refine ⟨c, ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩, hce⟩
  · intro heq
    rw [← heq] at hce
    linarith [matchingWeight_one_sub_silverInv_pos]
  · intro heq
    rw [heq] at hce
    linarith [matchingWeight_059_neg]

/-- The unique threshold $\gamma^* \in (1 - \gamma, 59/100) \subset (1 - \gamma, 3/5)$ where
$h(\gamma^*) = 0$ (`BCM.tex:322, 1333`). -/
noncomputable def gammaStar : ℝ := Classical.choose exists_matchingWeight_eq_zero

theorem one_sub_silverInv_lt_gammaStar : 1 - silverInv < gammaStar :=
  (Classical.choose_spec exists_matchingWeight_eq_zero).1.1

theorem gammaStar_lt_059 : gammaStar < 59 / 100 :=
  (Classical.choose_spec exists_matchingWeight_eq_zero).1.2

theorem gammaStar_lt_three_fifths : gammaStar < 3 / 5 :=
  gammaStar_lt_059.trans (by norm_num)

theorem gammaStar_lt_goldenInv : gammaStar < goldenInv :=
  gammaStar_lt_three_fifths.trans three_fifths_lt_goldenInv

theorem one_half_lt_gammaStar : 1 / 2 < gammaStar :=
  one_half_lt_one_sub_silverInv.trans one_sub_silverInv_lt_gammaStar

theorem matchingWeight_gammaStar : matchingWeight gammaStar = 0 :=
  (Classical.choose_spec exists_matchingWeight_eq_zero).2

private lemma exists_deriv_zero_gammaStar :
    ∃ ξ ∈ Ioo (1 / 2) gammaStar, matchingWeightDeriv ξ = 0 := by
  have hsub : Icc (1 / 2) gammaStar ⊆ Ico (1 / 2) 1 := fun x hx ↦
    ⟨hx.1, hx.2.trans_lt (gammaStar_lt_059.trans (by norm_num))⟩
  refine exists_hasDerivAt_eq_zero one_half_lt_gammaStar
    (continuousOn_matchingWeight.mono hsub)
    (matchingWeight_half.trans matchingWeight_gammaStar.symm)
    fun x hx ↦ hasDerivAt_matchingWeight hx.1 (hx.2.trans (gammaStar_lt_059.trans (by norm_num)))

private lemma matchingWeight_pos_and_neg_aux :
    (∀ y ∈ Ioo (1 / 2) gammaStar, 0 < matchingWeight y) ∧
      (∀ y ∈ Ioo gammaStar 1, matchingWeight y < 0) := by
  obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_deriv_zero_gammaStar
  have hξ_Ioo : ξ ∈ Ioo (1 / 2) 1 :=
    ⟨hξ_mem.1, hξ_mem.2.trans (gammaStar_lt_059.trans (by norm_num))⟩
  have hmono : StrictMonoOn matchingWeight (Icc (1 / 2) ξ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (1 / 2) ξ)
      (continuousOn_matchingWeight.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hξ_Ioo.2⟩) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx_Ioo : x ∈ Ioo (1 / 2) 1 := ⟨hx.1, hx.2.trans hξ_Ioo.2⟩
    rw [(hasDerivAt_matchingWeight hx_Ioo.1 hx_Ioo.2).deriv, ← hξ_deriv]
    exact strictAntiOn_matchingWeightDeriv hx_Ioo hξ_Ioo hx.2
  have hanti : StrictAntiOn matchingWeight (Ico ξ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico ξ 1)
      (continuousOn_matchingWeight.mono fun x hx ↦ ⟨hξ_Ioo.1.le.trans hx.1, hx.2⟩) ?_
    intro x hx
    rw [interior_Ico] at hx
    have hx_Ioo : x ∈ Ioo (1 / 2) 1 := ⟨hξ_Ioo.1.trans hx.1, hx.2⟩
    rw [(hasDerivAt_matchingWeight hx_Ioo.1 hx_Ioo.2).deriv, ← hξ_deriv]
    exact strictAntiOn_matchingWeightDeriv hξ_Ioo hx_Ioo hx.1
  have hgs_mem : gammaStar ∈ Ico ξ 1 :=
    ⟨hξ_mem.2.le, gammaStar_lt_059.trans (by norm_num)⟩
  constructor
  · intro y hy
    rcases le_or_gt y ξ with hyξ | hyξ
    · rw [← matchingWeight_half]
      exact hmono ⟨le_rfl, hξ_mem.1.le⟩ ⟨hy.1.le, hyξ⟩ hy.1
    · rw [← matchingWeight_gammaStar]
      exact hanti ⟨hyξ.le, hy.2.trans (gammaStar_lt_059.trans (by norm_num))⟩ hgs_mem hy.2
  · intro y hy
    rw [← matchingWeight_gammaStar]
    exact hanti hgs_mem ⟨hξ_mem.2.le.trans hy.1.le, hy.2⟩ hy.1

theorem matchingWeight_pos_of_mem_Ioo {y : ℝ} (hy0 : 1 / 2 < y) (hy1 : y < gammaStar) :
    0 < matchingWeight y :=
  matchingWeight_pos_and_neg_aux.1 y ⟨hy0, hy1⟩

theorem matchingWeight_nonneg_of_mem_Ico {y : ℝ} (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ gammaStar) :
    0 ≤ matchingWeight y := by
  rcases eq_or_lt_of_le hy0 with rfl | hy0'
  · rw [matchingWeight_half]
  · rcases eq_or_lt_of_le hy1 with rfl | hy1'
    · rw [matchingWeight_gammaStar]
    · exact (matchingWeight_pos_of_mem_Ioo hy0' hy1').le

theorem matchingWeight_neg_of_mem_Ioo {y : ℝ} (hy0 : gammaStar < y) (hy1 : y < 1) :
    matchingWeight y < 0 :=
  matchingWeight_pos_and_neg_aux.2 y ⟨hy0, hy1⟩

theorem matchingWeight_nonpos_of_mem_Ico {y : ℝ} (hy0 : gammaStar ≤ y) (hy1 : y < 1) :
    matchingWeight y ≤ 0 := by
  rcases eq_or_lt_of_le hy0 with rfl | hy0'
  · rw [matchingWeight_gammaStar]
  · exact (matchingWeight_neg_of_mem_Ioo hy0' hy1).le

theorem matchingWeight_eq_zero_iff_of_mem_Ioo {y : ℝ} (hy0 : 1 / 2 < y) (hy1 : y < 1) :
    matchingWeight y = 0 ↔ y = gammaStar := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ matchingWeight_gammaStar⟩
  rcases lt_trichotomy y gammaStar with hlt | rfl | hgt
  · exact absurd hy (matchingWeight_pos_of_mem_Ioo hy0 hlt).ne'
  · rfl
  · exact absurd hy (matchingWeight_neg_of_mem_Ioo hgt hy1).ne

theorem matchingWeight_bounded_on_Icc :
    ∃ M : ℝ, 0 < M ∧ ∀ y ∈ Icc (1 / 2) goldenInv, |matchingWeight y| ≤ M := by
  have hsub : Icc (1 / 2) goldenInv ⊆ Ico (1 / 2) 1 := fun y hy ↦
    ⟨hy.1, hy.2.trans_lt goldenInv_lt_one⟩
  have hcont_abs : ContinuousOn (fun y : ℝ ↦ |matchingWeight y|) (Icc (1 / 2) goldenInv) :=
    (continuousOn_matchingWeight.mono hsub).abs
  have hne : (Icc (1 / 2 : ℝ) goldenInv).Nonempty := ⟨1 / 2, le_rfl, one_half_lt_goldenInv.le⟩
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn hne hcont_abs
  refine ⟨max |matchingWeight y₀| 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y hy ↦ ?_⟩
  exact (hy₀ hy).trans (le_max_left _ _)

end RootGammaStar

end Papers.arxiv_2401_17679
