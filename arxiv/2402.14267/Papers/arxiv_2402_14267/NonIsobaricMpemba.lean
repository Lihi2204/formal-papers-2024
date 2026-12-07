module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Bravetti, Miguel Ángel García
   Ariza, Pablo Padilla, "Asymmetric Relaxations Through the Lens of Information Geometry",
   arXiv:2402.14267 (v2), https://arxiv.org/abs/2402.14267v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14267.DualGeometry
public import Papers.arxiv_2402_14267.IdealGasHessian2D
public import Papers.arxiv_2402_14267.IdealGasIsobaric

import Papers.arxiv_2402_14267.GeneralAsymmetry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Non-Isobaric Relaxation of Closed Ideal Gases and Mpemba-like Asymmetry

Formalization of Section 7 (`\label{sec:Mpemba}`, lines 640–713) and Appendix C
(`\label{app:Mpemba}`, lines 880–959) of `arXiv:2402.14267v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), building on the 2D ideal gas Hessian geometry in
`Papers.arxiv_2402_14267.IdealGasHessian2D`:

- **Mpemba-like non-isobaric vs. isobaric cooling comparison**: `exists_unique_equidistant_P02`
  with bounds `189.487 < P₀² < 189.488`, `exists_unique_mpemba_crit_time` with bounds
  `0.51 < t_* < 0.52`, `mpemba_equalSpeed_AC_lt`, `mpemba_nonisobaric_faster_isobaric`,
  `mpemba_speedDiff_profile`, and `mpemba_figure3_profile`.
- **Verified source discrepancies**: `eq_AChIG_missing_factor_three_counterexample` (Eq. `(23)` at
  `drafta.tex:709–710` omits factor `3` on `dT dP²`) and `app_C_deltaA_21_disproof` (`App. C` at
  `drafta.tex:943–944, 957` computes `ΔA(t_*) = 21.8106` whereas true `ΔA(t_*) < 16`, and
  prints `D₁ - D₂ < 0` while asserting `ΔD*_q > 0`).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2402_14267

section RationalExpLogBounds

private lemma lt_log_div_of_sum_gt {x a : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ)
    (ha : a < 2 * ∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1)) :
    a < Real.log ((1 + x) / (1 - x)) := by
  linarith [Real.sum_range_le_log_div hx0 hx1 n]

private lemma log_div_lt_of_sum_lt {x a : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ)
    (ha : 2 * ((∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1)) +
      x ^ (2 * n + 1) / (1 - x ^ 2)) < a) :
    Real.log ((1 + x) / (1 - x)) < a := by
  linarith [Real.log_div_le_sum_range_add hx0 hx1 n]

private lemma lt_exp_neg_of_upper_lt {q b : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) (hn : 0 < n)
    (hb : 0 < b)
    (hsum : (∑ m ∈ Finset.range n, q ^ m / m.factorial) +
      q ^ n * (n + 1) / (n.factorial * n) < b⁻¹) :
    b < Real.exp (-q) := by
  have hexp : Real.exp q < b⁻¹ := (Real.exp_bound' hq0 hq1 hn).trans_lt hsum
  rw [Real.exp_neg]
  exact (lt_inv_comm₀ (Real.exp_pos q) hb).mp hexp

private lemma exp_neg_lt_of_sum_lt {q b : ℝ} (hq0 : 0 ≤ q) (n : ℕ) (hb : 0 < b)
    (hsum : b⁻¹ < ∑ m ∈ Finset.range n, q ^ m / m.factorial) :
    Real.exp (-q) < b := by
  have hexp : b⁻¹ < Real.exp q := hsum.trans_le (Real.sum_le_exp_of_nonneg hq0 n)
  rw [Real.exp_neg]
  exact (inv_lt_comm₀ hb (Real.exp_pos q)).mp hexp

private lemma log_five_fourths_bounds :
    (0.22314355 : ℝ) < Real.log (5 / 4) ∧ Real.log (5 / 4) < 0.22314356 := by
  have hdiv : (5 / 4 : ℝ) = (1 + (1 / 9 : ℝ)) / (1 - 1 / 9) := by norm_num
  rw [hdiv]
  refine ⟨lt_log_div_of_sum_gt (by norm_num) (by norm_num) 4 ?_,
    log_div_lt_of_sum_lt (by norm_num) (by norm_num) 4 ?_⟩ <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num

private lemma log_189487_lt : Real.log (189.487 / 100) < 0.63915029 := by
  have hdiv : (189.487 / 100 : ℝ) = (1 + (89487 / 289487 : ℝ)) / (1 - 89487 / 289487) := by
    norm_num
  rw [hdiv]
  refine log_div_lt_of_sum_lt (by norm_num) (by norm_num) 7 ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num

private lemma lt_log_189488 : (0.63915550 : ℝ) < Real.log (189.488 / 100) := by
  have hdiv : (189.488 / 100 : ℝ) = (1 + (89488 / 289488 : ℝ)) / (1 - 89488 / 289488) := by
    norm_num
  rw [hdiv]
  refine lt_log_div_of_sum_gt (by norm_num) (by norm_num) 7 ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num

private lemma exp_neg_051_bounds :
    (0.6004 : ℝ) < Real.exp (-0.51) ∧ Real.exp (-0.51) < 0.6005 := by
  refine ⟨lt_exp_neg_of_upper_lt (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num) ?_,
    exp_neg_lt_of_sum_lt (by norm_num) 7 (by norm_num) ?_⟩ <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial]
    norm_num

private lemma exp_neg_052_bounds :
    (0.5945 : ℝ) < Real.exp (-0.52) ∧ Real.exp (-0.52) < 0.5946 := by
  refine ⟨lt_exp_neg_of_upper_lt (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num) ?_,
    exp_neg_lt_of_sum_lt (by norm_num) 7 (by norm_num) ?_⟩ <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial]
    norm_num

private lemma exp_neg_1_bounds :
    (0.367 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 0.369 := by
  refine ⟨lt_exp_neg_of_upper_lt (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num) ?_,
    exp_neg_lt_of_sum_lt (by norm_num) 6 (by norm_num) ?_⟩ <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial]
    norm_num

end RationalExpLogBounds

section NonIsobaricMpembaComparison

private noncomputable def mpembaInitDiff (P : ℝ) : ℝ :=
  idealGasAvail (3 / 2) 1 1 275 100 300 P - idealGasAvail (3 / 2) 1 1 275 100 375 100

private lemma mpembaInitDiff_eq (P : ℝ) :
    mpembaInitDiff P =
      275 * (-39 / 22 + 1200 / (11 * P) + Real.log (P / 100) + 5 / 2 * Real.log (5 / 4)) := by
  have hlog : Real.log (375 / 275 : ℝ) - Real.log (300 / 275 : ℝ) = Real.log (5 / 4) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1
    norm_num
  rw [mpembaInitDiff, idealGasAvail_isobaric (3 / 2) 1 1 275 (Pq := 100) (by norm_num) 375,
    idealGasAvail_def, idealGasS_def]
  have h1 : (275 : ℝ) * (1 * 1 * ((3 / 2 + 1) * Real.log (300 / 275) - Real.log (P / 100))) =
      275 * (5 / 2) * Real.log (300 / 275) - 275 * Real.log (P / 100) := by ring
  linear_combination h1 + 687.5 * hlog

private lemma mpembaInitDiff_continuousAt {P : ℝ} (hP : 0 < P) :
    ContinuousAt mpembaInitDiff P := by
  have hdiv : ContinuousAt (fun x : ℝ ↦ (1200 : ℝ) / (11 * x)) P :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero (by norm_num) hP.ne')
  have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (x / 100)) P :=
    (Real.continuousAt_log (div_pos hP (by norm_num)).ne').comp_of_eq
      (continuousAt_id.div_const 100) rfl
  have hcont : ContinuousAt (fun x : ℝ ↦
      275 * (-39 / 22 + 1200 / (11 * x) + Real.log (x / 100) + 5 / 2 * Real.log (5 / 4))) P :=
    ((((continuousAt_const.add hdiv).add hlog).add continuousAt_const).const_mul 275)
  refine hcont.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  rw [mpembaInitDiff_eq]

private lemma mpembaInitDiff_189487_neg : mpembaInitDiff 189.487 < 0 := by
  rw [mpembaInitDiff_eq]
  nlinarith [log_189487_lt, log_five_fourths_bounds.2]

private lemma mpembaInitDiff_189488_pos : 0 < mpembaInitDiff 189.488 := by
  rw [mpembaInitDiff_eq]
  nlinarith [lt_log_189488, log_five_fourths_bounds.1]

private lemma mpembaInitDiff_100_neg : mpembaInitDiff 100 < 0 := by
  rw [mpembaInitDiff_eq, div_self (by norm_num), Real.log_one]
  nlinarith [log_five_fourths_bounds.2]

private lemma mpembaInitDiff_anti_left :
    StrictAntiOn mpembaInitDiff (Icc 100 (1200 / 11)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 100 (1200 / 11))
    (f' := fun P ↦ 275 * (-1200 / (11 * P ^ 2) + P⁻¹))
    (fun P hP ↦ ?_) (fun P hP ↦ ?_) (fun P hP ↦ ?_)
  · exact (mpembaInitDiff_continuousAt (lt_of_lt_of_le (by norm_num) hP.1)).continuousWithinAt
  · rw [interior_Icc] at hP
    have hP_pos : 0 < P := lt_trans (by norm_num) hP.1
    have hd_inv : HasDerivAt (fun x : ℝ ↦ 1200 / (11 * x)) (-1200 / (11 * P ^ 2)) P := by
      have h := ((hasDerivAt_id P).inv hP_pos.ne').const_mul (1200 / 11 : ℝ)
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
        simp [div_eq_mul_inv]; ring)).congr_deriv (by simp; ring)
    have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (x / 100)) P⁻¹ P := by
      have h := ((hasDerivAt_id P).div_const (100 : ℝ)).log (div_pos hP_pos (by norm_num)).ne'
      exact h.congr_deriv (by simp; field_simp [hP_pos.ne'])
    have hd := ((((hasDerivAt_const P (-39 / 22 : ℝ)).add hd_inv).add hd_log).add
      (hasDerivAt_const P (5 / 2 * Real.log (5 / 4)))).const_mul 275
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall
      mpembaInitDiff_eq)).hasDerivWithinAt.congr_deriv (by ring)
  · rw [interior_Icc] at hP
    have hP_pos : 0 < P := lt_trans (by norm_num) hP.1
    have hnum : 275 * (-1200 / (11 * P ^ 2) + P⁻¹) = 25 * (11 * P - 1200) / P ^ 2 := by
      field_simp [hP_pos.ne']; ring
    rw [hnum]
    exact div_neg_of_neg_of_pos (by linarith [hP.2]) (sq_pos_of_pos hP_pos)

private lemma mpembaInitDiff_mono_right :
    StrictMonoOn mpembaInitDiff (Ici (1200 / 11)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (1200 / 11))
    (f' := fun P ↦ 275 * (-1200 / (11 * P ^ 2) + P⁻¹))
    (fun P hP ↦ ?_) (fun P hP ↦ ?_) (fun P hP ↦ ?_)
  · exact (mpembaInitDiff_continuousAt
      (lt_of_lt_of_le (by norm_num) (mem_Ici.mp hP))).continuousWithinAt
  · rw [interior_Ici] at hP
    have hP_pos : 0 < P := lt_trans (by norm_num) hP
    have hd_inv : HasDerivAt (fun x : ℝ ↦ 1200 / (11 * x)) (-1200 / (11 * P ^ 2)) P := by
      have h := ((hasDerivAt_id P).inv hP_pos.ne').const_mul (1200 / 11 : ℝ)
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
        simp [div_eq_mul_inv]; ring)).congr_deriv (by simp; ring)
    have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (x / 100)) P⁻¹ P := by
      have h := ((hasDerivAt_id P).div_const (100 : ℝ)).log (div_pos hP_pos (by norm_num)).ne'
      exact h.congr_deriv (by simp; field_simp [hP_pos.ne'])
    have hd := ((((hasDerivAt_const P (-39 / 22 : ℝ)).add hd_inv).add hd_log).add
      (hasDerivAt_const P (5 / 2 * Real.log (5 / 4)))).const_mul 275
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall
      mpembaInitDiff_eq)).hasDerivWithinAt.congr_deriv (by ring)
  · rw [interior_Ici] at hP
    have hP_pos : 0 < P := lt_trans (by norm_num) hP
    have hnum : 275 * (-1200 / (11 * P ^ 2) + P⁻¹) = 25 * (11 * P - 1200) / P ^ 2 := by
      field_simp [hP_pos.ne']; ring
    rw [hnum]
    exact div_pos (by linarith [mem_Ioi.mp hP]) (sq_pos_of_pos hP_pos)

/-- Bounds `189.487 < P₀² < 189.488` for any equidistant non-isobaric initial pressure
`P₀² > 100` (`arXiv:2402.14267v2`, Sec. 7 & App. C). -/
theorem equidistant_P02_bounds {P₀₂ : ℝ} (hgt : 100 < P₀₂)
    (heq : idealGasAvail (3 / 2) 1 1 275 100 300 P₀₂ =
      idealGasAvail (3 / 2) 1 1 275 100 375 100) :
    189.487 < P₀₂ ∧ P₀₂ < 189.488 := by
  have hzero : mpembaInitDiff P₀₂ = 0 := sub_eq_zero.mpr heq
  have hge : 1200 / 11 < P₀₂ := by
    by_contra hle
    push Not at hle
    have hlt := mpembaInitDiff_anti_left ⟨le_rfl, by norm_num⟩ ⟨hgt.le, hle⟩ hgt
    linarith [mpembaInitDiff_100_neg]
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith [mpembaInitDiff_189487_neg]
    · have hm := mpembaInitDiff_mono_right hge.le (by rw [mem_Ici]; norm_num) hlt
      linarith [mpembaInitDiff_189487_neg]
  · by_contra hge2
    push Not at hge2
    rcases eq_or_lt_of_le hge2 with rfl | hlt
    · linarith [mpembaInitDiff_189488_pos]
    · have hm := mpembaInitDiff_mono_right (by rw [mem_Ici]; norm_num) hge.le hlt
      linarith [mpembaInitDiff_189488_pos]

/-- **Existence and uniqueness of the equidistant non-isobaric initial pressure** `P₀² > 100`
(`arXiv:2402.14267v2`, Section 7 `\label{sec:Mpemba}`). -/
theorem exists_unique_equidistant_P02 :
    ∃! P₀₂ : ℝ, 100 < P₀₂ ∧
      idealGasAvail (3 / 2) 1 1 275 100 300 P₀₂ =
        idealGasAvail (3 / 2) 1 1 275 100 375 100 := by
  have hcont : ContinuousOn mpembaInitDiff (Icc 189.487 189.488) := fun P hP ↦
    (mpembaInitDiff_continuousAt (lt_of_lt_of_le (by norm_num) hP.1)).continuousWithinAt
  rcases intermediate_value_Icc (by norm_num : (189.487 : ℝ) ≤ 189.488) hcont
    ⟨mpembaInitDiff_189487_neg.le, mpembaInitDiff_189488_pos.le⟩ with ⟨P₀₂, hP_mem, hP_zero⟩
  have hP_gt : 100 < P₀₂ := by linarith [hP_mem.1]
  have hP_eq : idealGasAvail (3 / 2) 1 1 275 100 300 P₀₂ =
      idealGasAvail (3 / 2) 1 1 275 100 375 100 := sub_eq_zero.mp hP_zero
  refine ⟨P₀₂, ⟨hP_gt, hP_eq⟩, fun P' ⟨hP'_gt, hP'_eq⟩ ↦ ?_⟩
  have hb1 := equidistant_P02_bounds hP_gt hP_eq
  have hb2 := equidistant_P02_bounds hP'_gt hP'_eq
  have hmono : ∀ a b : ℝ, 1200 / 11 ≤ a → 1200 / 11 ≤ b →
      mpembaInitDiff a = mpembaInitDiff b → a = b := fun a b ha hb hab ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (mpembaInitDiff_mono_right ha hb hlt).ne
    · rfl
    · exact absurd hab.symm (mpembaInitDiff_mono_right hb ha hgt).ne
  exact hmono P' P₀₂ (by linarith [hb2.1]) (by linarith [hb1.1])
    (by simp [mpembaInitDiff, hP'_eq, hP_eq])

/-- Isobaric cooling curve `γ¹(t) = (275 + 100 e^{-t}, 100)` (`arXiv:2402.14267v2`, Sec. 7 &
App. C). -/
noncomputable def mpembaGamma1 (t : ℝ) : ℝ × ℝ :=
  (isobaricTemp 275 375 1 t, 100)

/-- Definitional unfolding of `mpembaGamma1`. -/
theorem mpembaGamma1_def (t : ℝ) :
    mpembaGamma1 t = (isobaricTemp 275 375 1 t, 100) := by rw [mpembaGamma1]

/-- Non-isobaric cooling curve `γ²(t) = (275 + 25 e^{-t}, 100 + (P₀² - 100) e^{-t})`
(`arXiv:2402.14267v2`, Sec. 7 & App. C). -/
noncomputable def mpembaGamma2 (P₀₂ t : ℝ) : ℝ × ℝ :=
  (isobaricTemp 275 300 1 t, isobaricTemp 100 P₀₂ 1 t)

/-- Definitional unfolding of `mpembaGamma2`. -/
theorem mpembaGamma2_def (P₀₂ t : ℝ) :
    mpembaGamma2 P₀₂ t = (isobaricTemp 275 300 1 t, isobaricTemp 100 P₀₂ 1 t) := by
  rw [mpembaGamma2]

private noncomputable def mpembaSpeedQ (ΔP u : ℝ) : ℝ :=
  25000 / (275 + 100 * u) - 1562.5 / (275 + 25 * u) +
    50 * ΔP / (100 + ΔP * u) - (275 + 25 * u) * ΔP ^ 2 / (100 + ΔP * u) ^ 2

private lemma mpembaSpeedDiff_eq (P₀₂ t : ℝ) :
    idealGasMetric (3 / 2) 1 1 (mpembaGamma1 t).1 (mpembaGamma1 t).2
        (-((mpembaGamma1 t).1 - 275)) 0 (-((mpembaGamma1 t).1 - 275)) 0 -
      idealGasMetric (3 / 2) 1 1 (mpembaGamma2 P₀₂ t).1 (mpembaGamma2 P₀₂ t).2
        (-((mpembaGamma2 P₀₂ t).1 - 275)) (-((mpembaGamma2 P₀₂ t).2 - 100))
        (-((mpembaGamma2 P₀₂ t).1 - 275)) (-((mpembaGamma2 P₀₂ t).2 - 100)) =
      (Real.exp (-t)) ^ 2 * mpembaSpeedQ (P₀₂ - 100) (Real.exp (-t)) := by
  simp only [mpembaGamma1_def, mpembaGamma2_def, isobaricTemp_def, idealGasMetric_def,
    mpembaSpeedQ, neg_one_mul]
  ring

private lemma mpembaSpeedQ_strictMonoOn {ΔP : ℝ} (hlo : 89.487 < ΔP) (hhi : ΔP < 89.488) :
    StrictMonoOn (mpembaSpeedQ ΔP) (Icc 0 1) := by
  let dQ : ℝ → ℝ := fun u ↦
    -2500000 / (275 + 100 * u) ^ 2 + 39062.5 / (275 + 25 * u) ^ 2 +
      ΔP ^ 2 * (2 * (275 + 25 * u) * ΔP - 75 * (100 + ΔP * u)) / (100 + ΔP * u) ^ 3
  have hdQ : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (mpembaSpeedQ ΔP) (dQ u) u := fun u hu ↦ by
    have hT1 : 0 < 275 + 100 * u := by linarith [hu.1]
    have hT2 : 0 < 275 + 25 * u := by linarith [hu.1]
    have hP2 : 0 < 100 + ΔP * u := by nlinarith [hu.1]
    have hd1 : HasDerivAt (fun v : ℝ ↦ 25000 / (275 + 100 * v))
        (-2500000 / (275 + 100 * u) ^ 2) u := by
      have h := (hasDerivAt_const u (25000 : ℝ)).div
        ((hasDerivAt_const u (275 : ℝ)).add ((hasDerivAt_id u).const_mul 100)) hT1.ne'
      exact h.congr_deriv (by simp; ring)
    have hd2 : HasDerivAt (fun v : ℝ ↦ 1562.5 / (275 + 25 * v))
        (-39062.5 / (275 + 25 * u) ^ 2) u := by
      have h := (hasDerivAt_const u (1562.5 : ℝ)).div
        ((hasDerivAt_const u (275 : ℝ)).add ((hasDerivAt_id u).const_mul 25)) hT2.ne'
      exact h.congr_deriv (by simp; ring)
    have hd3 : HasDerivAt (fun v : ℝ ↦ 50 * ΔP / (100 + ΔP * v))
        (-50 * ΔP ^ 2 / (100 + ΔP * u) ^ 2) u := by
      have h := (hasDerivAt_const u (50 * ΔP)).div
        ((hasDerivAt_const u (100 : ℝ)).add ((hasDerivAt_id u).const_mul ΔP)) hP2.ne'
      exact h.congr_deriv (by simp; ring)
    have hd4 : HasDerivAt (fun v : ℝ ↦ (275 + 25 * v) * ΔP ^ 2 / (100 + ΔP * v) ^ 2)
        ((25 * ΔP ^ 2 * (100 + ΔP * u) - 2 * ΔP ^ 3 * (275 + 25 * u)) / (100 + ΔP * u) ^ 3)
        u := by
      have hnum : HasDerivAt (fun v : ℝ ↦ (275 + 25 * v) * ΔP ^ 2) (25 * ΔP ^ 2) u := by
        refine (((hasDerivAt_const u (275 : ℝ)).add
          ((hasDerivAt_id u).const_mul 25)).mul_const (ΔP ^ 2)).congr_deriv ?_
        simp
      have hden : HasDerivAt (fun v : ℝ ↦ (100 + ΔP * v) ^ 2)
          (2 * ΔP * (100 + ΔP * u)) u := by
        have h := ((hasDerivAt_const u (100 : ℝ)).add ((hasDerivAt_id u).const_mul ΔP)).pow 2
        exact h.congr_deriv (by simp; ring)
      refine (hnum.div hden (pow_ne_zero 2 hP2.ne')).congr_deriv ?_
      rw [show ((100 + ΔP * u) ^ 2) ^ 2 = (100 + ΔP * u) ^ 3 * (100 + ΔP * u) by ring,
        show 25 * ΔP ^ 2 * (100 + ΔP * u) ^ 2 -
          (275 + 25 * u) * ΔP ^ 2 * (2 * ΔP * (100 + ΔP * u)) =
          (25 * ΔP ^ 2 * (100 + ΔP * u) - 2 * ΔP ^ 3 * (275 + 25 * u)) * (100 + ΔP * u) by ring,
        mul_div_mul_right _ _ hP2.ne']
    have h34 : -50 * ΔP ^ 2 / (100 + ΔP * u) ^ 2 -
        (25 * ΔP ^ 2 * (100 + ΔP * u) - 2 * ΔP ^ 3 * (275 + 25 * u)) / (100 + ΔP * u) ^ 3 =
        ΔP ^ 2 * (2 * (275 + 25 * u) * ΔP - 75 * (100 + ΔP * u)) / (100 + ΔP * u) ^ 3 := by
      have h50 : -50 * ΔP ^ 2 / (100 + ΔP * u) ^ 2 =
          (-50 * ΔP ^ 2 * (100 + ΔP * u)) / (100 + ΔP * u) ^ 3 := by
        rw [show (100 + ΔP * u) ^ 3 = (100 + ΔP * u) ^ 2 * (100 + ΔP * u) by ring,
          mul_div_mul_right _ _ hP2.ne']
      rw [h50, ← sub_div]
      congr 1
      ring
    refine (((hd1.sub hd2).add hd3).sub hd4).congr_deriv ?_
    dsimp [dQ]
    linear_combination h34
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
    (fun u hu ↦ (hdQ u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hdQ u (interior_subset hu)).hasDerivWithinAt) (fun u hu ↦ ?_)
  rw [interior_Icc] at hu
  have hT1_lb : (275 : ℝ) ^ 2 ≤ (275 + 100 * u) ^ 2 := by nlinarith [hu.1]
  have h1 : -33.06 < -2500000 / (275 + 100 * u) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [hT1_lb]
  have hT2_pos : 0 < 275 + 25 * u := by linarith [hu.1]
  have h2 : 0 < 39062.5 / (275 + 25 * u) ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hT2_pos)
  have hP2_ub : 100 + ΔP * u ≤ 189.488 := by nlinarith [hu.1, hu.2]
  have hP2_pos : 0 < 100 + ΔP * u := by nlinarith [hu.1]
  have hnum_lb : 39480 < 2 * (275 + 25 * u) * ΔP - 75 * (100 + ΔP * u) := by
    nlinarith [hu.1, hu.2]
  have h3 : 46.4 < ΔP ^ 2 * (2 * (275 + 25 * u) * ΔP - 75 * (100 + ΔP * u)) /
      (100 + ΔP * u) ^ 3 := by
    rw [lt_div_iff₀ (pow_pos hP2_pos 3)]
    have hpow : (100 + ΔP * u) ^ 3 ≤ (189.488 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hP2_pos.le hP2_ub 3
    have hsq : (89.487 : ℝ) ^ 2 < ΔP ^ 2 := by nlinarith
    nlinarith
  dsimp [dQ]
  linarith

private lemma mpembaSpeedQ_05946_neg {ΔP : ℝ} (hlo : 89.487 < ΔP) (hhi : ΔP < 89.488) :
    mpembaSpeedQ ΔP 0.5946 < 0 := by
  have hP2_lo : 100 + 89.487 * 0.5946 < 100 + ΔP * 0.5946 := by linarith
  have hP2_hi : 100 + ΔP * 0.5946 < 100 + 89.488 * 0.5946 := by linarith
  have hP2_pos : 0 < 100 + ΔP * 0.5946 := by linarith
  have hterm3 : 50 * ΔP / (100 + ΔP * 0.5946) <
      50 * 89.488 / (100 + 89.487 * 0.5946) := by
    rw [div_lt_div_iff₀ hP2_pos (by norm_num)]
    nlinarith
  have hterm4 : (275 + 25 * 0.5946) * 89.487 ^ 2 / (100 + 89.488 * 0.5946) ^ 2 <
      (275 + 25 * 0.5946) * ΔP ^ 2 / (100 + ΔP * 0.5946) ^ 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (pow_pos hP2_pos 2)]
    have hsq1 : (89.487 : ℝ) ^ 2 < ΔP ^ 2 := by nlinarith
    have hsq2 : (100 + ΔP * 0.5946) ^ 2 < (100 + 89.488 * 0.5946) ^ 2 := by nlinarith
    nlinarith
  dsimp [mpembaSpeedQ]
  linarith [show 25000 / (275 + 100 * (0.5946 : ℝ)) - 1562.5 / (275 + 25 * 0.5946) +
    50 * 89.488 / (100 + 89.487 * 0.5946) -
    (275 + 25 * 0.5946) * 89.487 ^ 2 / (100 + 89.488 * 0.5946) ^ 2 < 0 by norm_num]

private lemma mpembaSpeedQ_06004_pos {ΔP : ℝ} (hlo : 89.487 < ΔP) (hhi : ΔP < 89.488) :
    0 < mpembaSpeedQ ΔP 0.6004 := by
  have hP2_lo : 100 + 89.487 * 0.6004 < 100 + ΔP * 0.6004 := by linarith
  have hP2_hi : 100 + ΔP * 0.6004 < 100 + 89.488 * 0.6004 := by linarith
  have hP2_pos : 0 < 100 + ΔP * 0.6004 := by linarith
  have hterm3 : 50 * 89.487 / (100 + 89.488 * 0.6004) <
      50 * ΔP / (100 + ΔP * 0.6004) := by
    rw [div_lt_div_iff₀ (by norm_num) hP2_pos]
    nlinarith
  have hterm4 : (275 + 25 * 0.6004) * ΔP ^ 2 / (100 + ΔP * 0.6004) ^ 2 <
      (275 + 25 * 0.6004) * 89.488 ^ 2 / (100 + 89.487 * 0.6004) ^ 2 := by
    rw [div_lt_div_iff₀ (pow_pos hP2_pos 2) (by norm_num)]
    have hsq1 : ΔP ^ 2 < (89.488 : ℝ) ^ 2 := by nlinarith
    have hsq2 : (100 + 89.487 * 0.6004) ^ 2 < (100 + ΔP * 0.6004) ^ 2 := by nlinarith
    nlinarith
  dsimp [mpembaSpeedQ]
  linarith [show 0 < 25000 / (275 + 100 * (0.6004 : ℝ)) - 1562.5 / (275 + 25 * 0.6004) +
    50 * 89.487 / (100 + 89.488 * 0.6004) -
    (275 + 25 * 0.6004) * 89.488 ^ 2 / (100 + 89.487 * 0.6004) ^ 2 by norm_num]

/-- Bounds `0.51 < t_* < 0.52` for any critical equal-speed time `t_* > 0`
(`arXiv:2402.14267v2`, Sec. 7 & App. C). -/
theorem mpemba_crit_time_bounds {P₀₂ tstar : ℝ} (hlo : 189.487 < P₀₂) (hhi : P₀₂ < 189.488)
    (ht : 0 < tstar)
    (heq : idealGasMetric (3 / 2) 1 1 (mpembaGamma1 tstar).1 (mpembaGamma1 tstar).2
        (-((mpembaGamma1 tstar).1 - 275)) 0 (-((mpembaGamma1 tstar).1 - 275)) 0 =
      idealGasMetric (3 / 2) 1 1 (mpembaGamma2 P₀₂ tstar).1 (mpembaGamma2 P₀₂ tstar).2
        (-((mpembaGamma2 P₀₂ tstar).1 - 275)) (-((mpembaGamma2 P₀₂ tstar).2 - 100))
        (-((mpembaGamma2 P₀₂ tstar).1 - 275)) (-((mpembaGamma2 P₀₂ tstar).2 - 100))) :
    0.51 < tstar ∧ tstar < 0.52 := by
  have hQ0 : mpembaSpeedQ (P₀₂ - 100) (Real.exp (-tstar)) = 0 := by
    have hdiff := mpembaSpeedDiff_eq P₀₂ tstar
    rw [heq, sub_self] at hdiff
    exact ((mul_eq_zero.mp hdiff.symm).resolve_left
      (sq_pos_of_pos (Real.exp_pos _)).ne')
  have hu_mem : Real.exp (-tstar) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hmono := mpembaSpeedQ_strictMonoOn (by linarith : 89.487 < P₀₂ - 100)
    (by linarith : P₀₂ - 100 < 89.488)
  have hlt_06004 : Real.exp (-tstar) < 0.6004 := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with h | h
    · rw [← h] at hQ0
      linarith [mpembaSpeedQ_06004_pos (by linarith : 89.487 < P₀₂ - 100)
        (by linarith : P₀₂ - 100 < 89.488)]
    · have hm := hmono ⟨by norm_num, by norm_num⟩ hu_mem h
      linarith [mpembaSpeedQ_06004_pos (by linarith : 89.487 < P₀₂ - 100)
        (by linarith : P₀₂ - 100 < 89.488)]
  have hgt_05946 : (0.5946 : ℝ) < Real.exp (-tstar) := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [h] at hQ0
      linarith [mpembaSpeedQ_05946_neg (by linarith : 89.487 < P₀₂ - 100)
        (by linarith : P₀₂ - 100 < 89.488)]
    · have hm := hmono hu_mem ⟨by norm_num, by norm_num⟩ h
      linarith [mpembaSpeedQ_05946_neg (by linarith : 89.487 < P₀₂ - 100)
        (by linarith : P₀₂ - 100 < 89.488)]
  have hexp_lt : Real.exp (-tstar) < Real.exp (-0.51) := hlt_06004.trans exp_neg_051_bounds.1
  have hexp_gt : Real.exp (-0.52) < Real.exp (-tstar) := exp_neg_052_bounds.2.trans hgt_05946
  exact ⟨by linarith [Real.exp_lt_exp.mp hexp_lt], by linarith [Real.exp_lt_exp.mp hexp_gt]⟩

/-- **Existence and uniqueness of the critical equal-speed time** `t_* > 0`
(`arXiv:2402.14267v2`, Sec. 7 & App. C). -/
theorem exists_unique_mpemba_crit_time {P₀₂ : ℝ} (hlo : 189.487 < P₀₂) (hhi : P₀₂ < 189.488) :
    ∃! tstar : ℝ, 0 < tstar ∧
      idealGasMetric (3 / 2) 1 1 (mpembaGamma1 tstar).1 (mpembaGamma1 tstar).2
          (-((mpembaGamma1 tstar).1 - 275)) 0 (-((mpembaGamma1 tstar).1 - 275)) 0 =
        idealGasMetric (3 / 2) 1 1 (mpembaGamma2 P₀₂ tstar).1 (mpembaGamma2 P₀₂ tstar).2
          (-((mpembaGamma2 P₀₂ tstar).1 - 275)) (-((mpembaGamma2 P₀₂ tstar).2 - 100))
          (-((mpembaGamma2 P₀₂ tstar).1 - 275)) (-((mpembaGamma2 P₀₂ tstar).2 - 100)) := by
  have hcont : ContinuousOn (mpembaSpeedQ (P₀₂ - 100)) (Icc 0.5946 0.6004) := fun u hu ↦ by
    have hT1 : 275 + 100 * u ≠ 0 := by linarith [hu.1]
    have hT2 : 275 + 25 * u ≠ 0 := by linarith [hu.1]
    have hP2 : 100 + (P₀₂ - 100) * u ≠ 0 := by nlinarith [hu.1]
    exact ((((continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul
      continuousAt_id)) hT1).sub (continuousAt_const.div (continuousAt_const.add
      (continuousAt_const.mul continuousAt_id)) hT2)).add (continuousAt_const.div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hP2)).sub
      (((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul
      continuousAt_const).div ((continuousAt_const.add (continuousAt_const.mul
      continuousAt_id)).pow 2) (pow_ne_zero 2 hP2))).continuousWithinAt
  rcases intermediate_value_Icc (by norm_num : (0.5946 : ℝ) ≤ 0.6004) hcont
    ⟨(mpembaSpeedQ_05946_neg (by linarith) (by linarith)).le,
      (mpembaSpeedQ_06004_pos (by linarith) (by linarith)).le⟩ with ⟨u, hu_mem, hu_zero⟩
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu_mem.1
  have hu_lt : u < 1 := lt_of_le_of_lt hu_mem.2 (by norm_num)
  let t0 := -Real.log u
  have ht0_pos : 0 < t0 := neg_pos.mpr (Real.log_neg hu_pos hu_lt)
  have ht0_eq : idealGasMetric (3 / 2) 1 1 (mpembaGamma1 t0).1 (mpembaGamma1 t0).2
      (-((mpembaGamma1 t0).1 - 275)) 0 (-((mpembaGamma1 t0).1 - 275)) 0 =
    idealGasMetric (3 / 2) 1 1 (mpembaGamma2 P₀₂ t0).1 (mpembaGamma2 P₀₂ t0).2
      (-((mpembaGamma2 P₀₂ t0).1 - 275)) (-((mpembaGamma2 P₀₂ t0).2 - 100))
      (-((mpembaGamma2 P₀₂ t0).1 - 275)) (-((mpembaGamma2 P₀₂ t0).2 - 100)) := by
    apply sub_eq_zero.mp
    rw [mpembaSpeedDiff_eq, show -t0 = Real.log u by simp [t0], Real.exp_log hu_pos, hu_zero,
      mul_zero]
  refine ⟨t0, ⟨ht0_pos, ht0_eq⟩, fun t ⟨ht_pos, ht_eq⟩ ↦ ?_⟩
  have hQ_t : mpembaSpeedQ (P₀₂ - 100) (Real.exp (-t)) = 0 := by
    have hdiff := mpembaSpeedDiff_eq P₀₂ t
    rw [ht_eq, sub_self] at hdiff
    exact (mul_eq_zero.mp hdiff.symm).resolve_left (sq_pos_of_pos (Real.exp_pos _)).ne'
  have hmono := mpembaSpeedQ_strictMonoOn (by linarith : 89.487 < P₀₂ - 100)
    (by linarith : P₀₂ - 100 < 89.488)
  have hu_eq : Real.exp (-t) = u := by
    have ht_mem : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    have hu_mem' : u ∈ Icc (0 : ℝ) 1 := ⟨hu_pos.le, hu_lt.le⟩
    rcases lt_trichotomy (Real.exp (-t)) u with hlt | heq | hgt
    · exact absurd (hQ_t.trans hu_zero.symm) (hmono ht_mem hu_mem' hlt).ne
    · exact heq
    · exact absurd (hu_zero.trans hQ_t.symm) (hmono hu_mem' ht_mem hgt).ne
  have hexp_eq : Real.exp (-t) = Real.exp (-t0) := by
    rw [hu_eq, show -t0 = Real.log u by simp [t0], Real.exp_log hu_pos]
  linarith [Real.exp_injective hexp_eq]

private lemma mpemba_AC_bounds_on_box {P₀₂ t : ℝ} (hPlo : 189.487 < P₀₂)
    (hPhi : P₀₂ < 189.488) (htlo : 0.51 < t) (hthi : t < 0.52) :
    idealGasAC (3 / 2) 1 1 (mpembaGamma2 P₀₂ t).1 (mpembaGamma2 P₀₂ t).2
        (-((mpembaGamma2 P₀₂ t).1 - 275)) (-((mpembaGamma2 P₀₂ t).2 - 100)) < -18 ∧
      -5 < idealGasAC (3 / 2) 1 1 (mpembaGamma1 t).1 (mpembaGamma1 t).2
        (-((mpembaGamma1 t).1 - 275)) 0 ∧
      idealGasAC (3 / 2) 1 1 (mpembaGamma1 t).1 (mpembaGamma1 t).2
          (-((mpembaGamma1 t).1 - 275)) 0 -
        idealGasAC (3 / 2) 1 1 (mpembaGamma2 P₀₂ t).1 (mpembaGamma2 P₀₂ t).2
          (-((mpembaGamma2 P₀₂ t).1 - 275)) (-((mpembaGamma2 P₀₂ t).2 - 100)) < 16 := by
  let u := Real.exp (-t)
  let ΔP := P₀₂ - 100
  have hu_lo : 0.5945 < u :=
    exp_neg_052_bounds.1.trans (Real.exp_lt_exp.mpr (by linarith))
  have hu_hi : u < 0.6005 :=
    (Real.exp_lt_exp.mpr (by linarith)).trans exp_neg_051_bounds.2
  have hu_pos : 0 < u := Real.exp_pos (-t)
  have hΔP_lo : 89.487 < ΔP := by dsimp [ΔP]; linarith
  have hΔP_hi : ΔP < 89.488 := by dsimp [ΔP]; linarith
  have hΔP_pos : 0 < ΔP := by linarith
  have hAC1_eq : idealGasAC (3 / 2) 1 1 (mpembaGamma1 t).1 (mpembaGamma1 t).2
      (-((mpembaGamma1 t).1 - 275)) 0 =
      -(2.5 * (100 * u) ^ 3 / (275 + 100 * u) ^ 2) := by
    simp only [mpembaGamma1_def, isobaricTemp_def, idealGasAC_def, neg_one_mul]
    ring
  have hAC2_eq : idealGasAC (3 / 2) 1 1 (mpembaGamma2 P₀₂ t).1 (mpembaGamma2 P₀₂ t).2
      (-((mpembaGamma2 P₀₂ t).1 - 275)) (-((mpembaGamma2 P₀₂ t).2 - 100)) =
      -(2.5 * (25 * u) ^ 3 / (275 + 25 * u) ^ 2) +
        3 * (25 * u) * (ΔP * u) ^ 2 / (100 + ΔP * u) ^ 2 -
        2 * (275 + 25 * u) * (ΔP * u) ^ 3 / (100 + ΔP * u) ^ 3 := by
    simp only [mpembaGamma2_def, isobaricTemp_def, idealGasAC_def, neg_one_mul]
    dsimp [u, ΔP]
    ring
  have hAC1_lo : -(2.5 * (100 * 0.6005) ^ 3 / (275 + 100 * 0.5945) ^ 2) <
      -(2.5 * (100 * u) ^ 3 / (275 + 100 * u) ^ 2) := by
    rw [neg_lt_neg_iff]
    exact div_lt_div₀ (by gcongr) (by gcongr) (by positivity) (by positivity)
  have hAC1_hi : -(2.5 * (100 * u) ^ 3 / (275 + 100 * u) ^ 2) <
      -(2.5 * (100 * 0.5945) ^ 3 / (275 + 100 * 0.6005) ^ 2) := by
    rw [neg_lt_neg_iff]
    exact div_lt_div₀ (by gcongr) (by gcongr) (by positivity) (by positivity)
  have ha_lo : -(2.5 * (25 * 0.6005) ^ 3 / (275 + 25 * 0.5945) ^ 2) <
      -(2.5 * (25 * u) ^ 3 / (275 + 25 * u) ^ 2) := by
    rw [neg_lt_neg_iff]
    exact div_lt_div₀ (by gcongr) (by gcongr) (by positivity) (by positivity)
  have ha_hi : -(2.5 * (25 * u) ^ 3 / (275 + 25 * u) ^ 2) <
      -(2.5 * (25 * 0.5945) ^ 3 / (275 + 25 * 0.6005) ^ 2) := by
    rw [neg_lt_neg_iff]
    exact div_lt_div₀ (by gcongr) (by gcongr) (by positivity) (by positivity)
  have hb_lo : 3 * (25 * 0.5945) * (89.487 * 0.5945) ^ 2 / (100 + 89.488 * 0.6005) ^ 2 <
      3 * (25 * u) * (ΔP * u) ^ 2 / (100 + ΔP * u) ^ 2 :=
    div_lt_div₀ (by gcongr) (by gcongr) (by positivity) (by positivity)
  have hb_hi : 3 * (25 * u) * (ΔP * u) ^ 2 / (100 + ΔP * u) ^ 2 <
      3 * (25 * 0.6005) * (89.488 * 0.6005) ^ 2 / (100 + 89.487 * 0.5945) ^ 2 :=
    div_lt_div₀ (by gcongr) (by gcongr) (by positivity) (by positivity)
  have hc_lo : 2 * (275 + 25 * 0.5945) * (89.487 * 0.5945) ^ 3 / (100 + 89.488 * 0.6005) ^ 3 <
      2 * (275 + 25 * u) * (ΔP * u) ^ 3 / (100 + ΔP * u) ^ 3 :=
    div_lt_div₀ (by gcongr) (by gcongr) (by positivity) (by positivity)
  have hc_hi : 2 * (275 + 25 * u) * (ΔP * u) ^ 3 / (100 + ΔP * u) ^ 3 <
      2 * (275 + 25 * 0.6005) * (89.488 * 0.6005) ^ 3 / (100 + 89.487 * 0.5945) ^ 3 :=
    div_lt_div₀ (by gcongr) (by gcongr) (by positivity) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [hAC2_eq]
    have hnum1 : -(2.5 * (25 * 0.5945) ^ 3 / (275 + 25 * (0.6005 : ℝ)) ^ 2) +
        3 * (25 * 0.6005) * (89.488 * 0.6005) ^ 2 / (100 + 89.487 * 0.5945) ^ 2 -
        2 * (275 + 25 * 0.5945) * (89.487 * 0.5945) ^ 3 /
          (100 + 89.488 * 0.6005) ^ 3 < -18 := by norm_num
    linarith only [ha_hi, hb_hi, hc_lo, hnum1]
  · rw [hAC1_eq]
    have hnum2 : (-5 : ℝ) < -(2.5 * (100 * 0.6005) ^ 3 / (275 + 100 * 0.5945) ^ 2) := by norm_num
    linarith only [hAC1_lo, hnum2]
  · rw [hAC1_eq, hAC2_eq]
    have hnum3 : -(2.5 * (100 * 0.5945) ^ 3 / (275 + 100 * (0.6005 : ℝ)) ^ 2) -
        (-(2.5 * (25 * 0.6005) ^ 3 / (275 + 25 * 0.5945) ^ 2) +
        3 * (25 * 0.5945) * (89.487 * 0.5945) ^ 2 / (100 + 89.488 * 0.6005) ^ 2 -
        2 * (275 + 25 * 0.6005) * (89.488 * 0.6005) ^ 3 /
          (100 + 89.487 * 0.5945) ^ 3) < 16 := by norm_num
    linarith only [hAC1_hi, ha_lo, hb_lo, hc_hi, hnum3]

/-- **Amari–Chentsov inequality at equal speeds** (`arXiv:2402.14267v2`, Sec. 7 & App. C):
at any equal-speed time `t > 0`, `C*(η̇²)³ < -18 < -5 < C*(η̇¹)³`. -/
theorem mpemba_equalSpeed_AC_lt {P₀₂ t : ℝ} (hlo : 189.487 < P₀₂) (hhi : P₀₂ < 189.488)
    (ht : 0 < t)
    (heq : idealGasMetric (3 / 2) 1 1 (mpembaGamma1 t).1 (mpembaGamma1 t).2
        (-((mpembaGamma1 t).1 - 275)) 0 (-((mpembaGamma1 t).1 - 275)) 0 =
      idealGasMetric (3 / 2) 1 1 (mpembaGamma2 P₀₂ t).1 (mpembaGamma2 P₀₂ t).2
        (-((mpembaGamma2 P₀₂ t).1 - 275)) (-((mpembaGamma2 P₀₂ t).2 - 100))
        (-((mpembaGamma2 P₀₂ t).1 - 275)) (-((mpembaGamma2 P₀₂ t).2 - 100))) :
    idealGasAC (3 / 2) 1 1 (mpembaGamma2 P₀₂ t).1 (mpembaGamma2 P₀₂ t).2
        (-((mpembaGamma2 P₀₂ t).1 - 275)) (-((mpembaGamma2 P₀₂ t).2 - 100)) < -18 ∧
      -5 < idealGasAC (3 / 2) 1 1 (mpembaGamma1 t).1 (mpembaGamma1 t).2
        (-((mpembaGamma1 t).1 - 275)) 0 ∧
      idealGasAC (3 / 2) 1 1 (mpembaGamma2 P₀₂ t).1 (mpembaGamma2 P₀₂ t).2
          (-((mpembaGamma2 P₀₂ t).1 - 275)) (-((mpembaGamma2 P₀₂ t).2 - 100)) <
        idealGasAC (3 / 2) 1 1 (mpembaGamma1 t).1 (mpembaGamma1 t).2
          (-((mpembaGamma1 t).1 - 275)) 0 := by
  obtain ⟨htlo, hthi⟩ := mpemba_crit_time_bounds hlo hhi ht heq
  obtain ⟨hAC2, hAC1, _⟩ := mpemba_AC_bounds_on_box hlo hhi htlo hthi
  exact ⟨hAC2, hAC1, by linarith⟩

/-- **Mpemba-like asymmetric relaxation** (`arXiv:2402.14267v2`, Section 7 `\label{sec:Mpemba}`):
for a closed monoatomic ideal gas (`c = 3/2`, `N₀ k_B = 1`, `λ = 1`) relaxing to
`(T_q, P_q) = (275, 100)`, the isobaric cooling trajectory `γ¹` starting at higher temperature
`T₀¹ = 375, P₀¹ = 100` relaxes strictly faster than the equidistant non-isobaric cooling
trajectory `γ²` starting at lower temperature `T₀² = 300` and pressure `P₀² > 100` for all
`t > 0`. -/
theorem mpemba_nonisobaric_faster_isobaric {P₀₂ : ℝ} (hgt : 100 < P₀₂)
    (h_init : idealGasAvail (3 / 2) 1 1 275 100 300 P₀₂ =
      idealGasAvail (3 / 2) 1 1 275 100 375 100) :
    ∀ t : ℝ, 0 < t →
      idealGasAvail (3 / 2) 1 1 275 100 (mpembaGamma1 t).1 (mpembaGamma1 t).2 <
        idealGasAvail (3 / 2) 1 1 275 100 (mpembaGamma2 P₀₂ t).1 (mpembaGamma2 P₀₂ t).2 := by
  obtain ⟨hPlo, hPhi⟩ := equidistant_P02_bounds hgt h_init
  let ψ := idealGasPsiCoord (3 / 2) 1 1 275 100
  let ηq : ℝ × ℝ := (275, -100)
  let η₁ : ℝ → ℝ × ℝ := fun t ↦ ((mpembaGamma1 t).1, -(mpembaGamma1 t).2)
  let η₂ : ℝ → ℝ × ℝ := fun t ↦ ((mpembaGamma2 P₀₂ t).1, -(mpembaGamma2 P₀₂ t).2)
  have hT₁_pos : ∀ t : ℝ, 0 < (mpembaGamma1 t).1 := fun t ↦ by
    rw [mpembaGamma1_def, isobaricTemp_def]
    linarith [Real.exp_pos (-1 * t)]
  have hT₂_pos : ∀ t : ℝ, 0 < (mpembaGamma2 P₀₂ t).1 := fun t ↦ by
    rw [mpembaGamma2_def, isobaricTemp_def]
    linarith [Real.exp_pos (-1 * t)]
  have hP₂_pos : ∀ t : ℝ, 0 < (mpembaGamma2 P₀₂ t).2 := fun t ↦ by
    simp only [mpembaGamma2_def, isobaricTemp_def]
    linarith [mul_pos (sub_pos.mpr hgt) (Real.exp_pos (-1 * t))]
  have hmem₁ : ∀ t : ℝ, η₁ t ∈ {η : ℝ × ℝ | 0 < η.1 ∧ η.2 < 0} := fun t ↦
    ⟨hT₁_pos t, by simp [η₁, mpembaGamma1_def]⟩
  have hmem₂ : ∀ t : ℝ, η₂ t ∈ {η : ℝ × ℝ | 0 < η.1 ∧ η.2 < 0} := fun t ↦
    ⟨hT₂_pos t, neg_lt_zero.mpr (hP₂_pos t)⟩
  have hψcd := contDiffOn_idealGasPsiCoord (3 / 2) 1 1 (Tq := 275) (Pq := 100)
    (by norm_num) (by norm_num)
  have hcont_iso : ∀ a b : ℝ, Continuous (isobaricTemp a b 1) := fun a b ↦ by
    rw [show isobaricTemp a b 1 = fun t ↦ a + (b - a) * Real.exp (-1 * t) from
      funext fun t ↦ isobaricTemp_def a b 1 t]
    exact continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hη₁_eq : η₁ = fun t ↦ (isobaricTemp 275 375 1 t, -100) := funext fun t ↦ by
    simp [η₁, mpembaGamma1_def]
  have hη₂_eq : η₂ = fun t ↦ (isobaricTemp 275 300 1 t, -isobaricTemp 100 P₀₂ 1 t) :=
    funext fun t ↦ by simp [η₂, mpembaGamma2_def]
  have hη₁_cont : ContinuousOn η₁ (Ici 0) := by
    rw [hη₁_eq]
    exact ((hcont_iso 275 375).prodMk continuous_const).continuousOn
  have hη₂_cont : ContinuousOn η₂ (Ici 0) := by
    rw [hη₂_eq]
    exact ((hcont_iso 275 300).prodMk (hcont_iso 100 P₀₂).neg).continuousOn
  have hη₁_ode : ∀ t > 0, HasDerivAt η₁ (-(1 : ℝ) • (η₁ t - ηq)) t := fun t _ ↦ by
    rw [hη₁_eq]
    refine (((hasDerivAt_isobaricTemp 275 375 1 t).hasFDerivAt.prodMk
      (hasDerivAt_const t (-100 : ℝ)).hasFDerivAt).hasDerivAt).congr_deriv ?_
    ext <;> simp [ηq]
  have hη₂_ode : ∀ t > 0, HasDerivAt η₂ (-(1 : ℝ) • (η₂ t - ηq)) t := fun t _ ↦ by
    rw [hη₂_eq]
    refine (((hasDerivAt_isobaricTemp 275 300 1 t).hasFDerivAt.prodMk
      (hasDerivAt_isobaricTemp 100 P₀₂ 1 t).neg.hasFDerivAt).hasDerivAt).congr_deriv ?_
    ext
    · simp [ηq]
    · simp [ηq]; ring
  have htend_iso : ∀ a b : ℝ, Tendsto (isobaricTemp a b 1) atTop (𝓝 a) := fun a b ↦ by
    have hexp : Tendsto (fun t ↦ Real.exp (-1 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := a)).add (hexp.const_mul (b - a))).congr fun t ↦
        (isobaricTemp_def a b 1 t).symm
  have hψq : ContDiffAt ℝ 1 ψ ηq :=
    (hψcd.contDiffAt (isOpen_idealGasDomain.mem_nhds ⟨by norm_num, by norm_num⟩)).of_le
      (by norm_num)
  have htend₁ := tendsto_bregmanDivergence_right_of_tendsto hψq
    (((htend_iso 275 375).prodMk (tendsto_const_nhds (x := -100))).mono_right nhds_prod_eq.ge)
  have htend₂ := tendsto_bregmanDivergence_right_of_tendsto hψq
    (((htend_iso 275 300).prodMk (htend_iso 100 P₀₂).neg).mono_right nhds_prod_eq.ge)
  have h_dual := asymmetric_relaxation_dual one_pos
    ((hψcd.contDiffAt (isOpen_idealGasDomain.mem_nhds (hmem₁ 0))).of_le (by norm_num))
    ((hψcd.contDiffAt (isOpen_idealGasDomain.mem_nhds (hmem₂ 0))).of_le (by norm_num))
    (fun t _ ↦ hψcd.contDiffAt (isOpen_idealGasDomain.mem_nhds (hmem₁ t)))
    (fun t _ ↦ hψcd.contDiffAt (isOpen_idealGasDomain.mem_nhds (hmem₂ t)))
    hη₁_cont hη₂_cont hη₁_ode hη₂_ode
    (by
      rw [hη₁_eq, hη₂_eq]
      dsimp [ψ, ηq]
      rw [isobaricTemp_zero, isobaricTemp_zero, isobaricTemp_zero,
        bregmanDivergence_idealGasPsiCoord_eq_avail (3 / 2) 1 1 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num),
        bregmanDivergence_idealGasPsiCoord_eq_avail (3 / 2) 1 1 (by norm_num) (by norm_num)
          (by norm_num) (by linarith),
        h_init.symm])
    (by
      rw [hη₁_eq, hη₂_eq]
      simpa using htend₂.sub htend₁)
    (fun t ht heq ↦ by
      have hd₁ : deriv η₁ t = (-((mpembaGamma1 t).1 - 275), -(0 : ℝ)) := by
        rw [(hη₁_ode t ht).deriv]
        ext <;> simp [η₁, ηq, mpembaGamma1_def]
      have hd₂ : deriv η₂ t =
          (-((mpembaGamma2 P₀₂ t).1 - 275), -(-((mpembaGamma2 P₀₂ t).2 - 100))) := by
        rw [(hη₂_ode t ht).deriv]
        ext
        · simp [η₂, ηq, mpembaGamma2_def]
        · simp [η₂, ηq, mpembaGamma2_def]; ring
      rw [hd₁, hd₂] at heq ⊢
      rw [idealGasMetric_eq_hessMetric (3 / 2) 1 1 (by norm_num) (by norm_num)
          (hT₂_pos t) (hP₂_pos t),
        idealGasMetric_eq_hessMetric (3 / 2) 1 1 (by norm_num) (by norm_num)
          (hT₁_pos t) (by rw [mpembaGamma1_def]; norm_num)] at heq
      have hAC := (mpemba_equalSpeed_AC_lt hPlo hPhi ht heq.symm).2.2
      rw [← idealGasAC_eq_amariChentsovDual (3 / 2) 1 1 (by norm_num) (by norm_num)
          (hT₂_pos t) (hP₂_pos t),
        ← idealGasAC_eq_amariChentsovDual (3 / 2) 1 1 (by norm_num) (by norm_num)
          (hT₁_pos t) (by rw [mpembaGamma1_def]; norm_num)]
      exact hAC)
  intro t ht
  have h_res := h_dual t ht
  dsimp [η₁, η₂, ηq] at h_res
  rwa [bregmanDivergence_idealGasPsiCoord_eq_avail (3 / 2) 1 1 (by norm_num) (by norm_num)
      (hT₁_pos t) (by rw [mpembaGamma1_def]; norm_num),
    bregmanDivergence_idealGasPsiCoord_eq_avail (3 / 2) 1 1 (by norm_num) (by norm_num)
      (hT₂_pos t) (hP₂_pos t)] at h_res

/-- **Figure 3 speed-difference and availability-difference profile** (`arXiv:2402.14267v2`,
Figure 3 `Mpemba.eps` and Section 7): for `P₀² ∈ (189.487, 189.488)` and critical equal-speed
time `t_* > 0`, `‖γ̇¹(t)‖² - ‖γ̇²(t)‖²` is strictly positive on `[0, t_*)`, zero at `t_*`, and
strictly negative on `(t_*, ∞)`, so `ΔD(t) = D_q*(γ¹(t)) - D_q*(γ²(t))` strictly decreases on
`[0, t_*]`, strictly increases on `[t_*, ∞)`, and attains its unique global minimum at `t_*`. -/
theorem mpemba_speedDiff_profile {P₀₂ tstar : ℝ} (hPlo : 189.487 < P₀₂) (hPhi : P₀₂ < 189.488)
    (htstar : 0 < tstar)
    (heq : idealGasMetric (3 / 2) 1 1 (mpembaGamma1 tstar).1 (mpembaGamma1 tstar).2
        (-((mpembaGamma1 tstar).1 - 275)) 0 (-((mpembaGamma1 tstar).1 - 275)) 0 =
      idealGasMetric (3 / 2) 1 1 (mpembaGamma2 P₀₂ tstar).1 (mpembaGamma2 P₀₂ tstar).2
        (-((mpembaGamma2 P₀₂ tstar).1 - 275)) (-((mpembaGamma2 P₀₂ tstar).2 - 100))
        (-((mpembaGamma2 P₀₂ tstar).1 - 275)) (-((mpembaGamma2 P₀₂ tstar).2 - 100))) :
    let speed₁ := fun t ↦ idealGasMetric (3 / 2) 1 1 (mpembaGamma1 t).1 (mpembaGamma1 t).2
      (-((mpembaGamma1 t).1 - 275)) 0 (-((mpembaGamma1 t).1 - 275)) 0
    let speed₂ := fun t ↦ idealGasMetric (3 / 2) 1 1
      (mpembaGamma2 P₀₂ t).1 (mpembaGamma2 P₀₂ t).2
      (-((mpembaGamma2 P₀₂ t).1 - 275)) (-((mpembaGamma2 P₀₂ t).2 - 100))
      (-((mpembaGamma2 P₀₂ t).1 - 275)) (-((mpembaGamma2 P₀₂ t).2 - 100))
    let ΔD := fun t ↦
      idealGasAvail (3 / 2) 1 1 275 100 (mpembaGamma1 t).1 (mpembaGamma1 t).2 -
        idealGasAvail (3 / 2) 1 1 275 100 (mpembaGamma2 P₀₂ t).1 (mpembaGamma2 P₀₂ t).2
    (∀ t ∈ Ico 0 tstar, 0 < speed₁ t - speed₂ t) ∧
      speed₁ tstar - speed₂ tstar = 0 ∧
      (∀ t ∈ Ioi tstar, speed₁ t - speed₂ t < 0) ∧
      (∀ t : ℝ, HasDerivAt ΔD (-(speed₁ t - speed₂ t)) t) ∧
      StrictAntiOn ΔD (Icc 0 tstar) ∧ StrictMonoOn ΔD (Ici tstar) ∧
      (∀ t ≥ 0, ΔD tstar ≤ ΔD t) ∧
      (∀ t ≥ 0, t ≠ tstar → ΔD tstar < ΔD t) := by
  intro speed₁ speed₂ ΔD
  have hQ_star : mpembaSpeedQ (P₀₂ - 100) (Real.exp (-tstar)) = 0 := by
    have hdiff := mpembaSpeedDiff_eq P₀₂ tstar
    rw [show speed₁ tstar - speed₂ tstar = 0 from sub_eq_zero.mpr heq] at hdiff
    exact (mul_eq_zero.mp hdiff.symm).resolve_left (sq_pos_of_pos (Real.exp_pos _)).ne'
  have hmono := mpembaSpeedQ_strictMonoOn (by linarith : 89.487 < P₀₂ - 100)
    (by linarith : P₀₂ - 100 < 89.488)
  have hu_star : Real.exp (-tstar) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hpos_left : ∀ t ∈ Ico 0 tstar, 0 < speed₁ t - speed₂ t := fun t ht ↦ by
    have hu_t : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [ht.1])⟩
    have hQ_pos : 0 < mpembaSpeedQ (P₀₂ - 100) (Real.exp (-t)) := by
      rw [← hQ_star]
      exact hmono hu_star hu_t (Real.exp_lt_exp.mpr (by linarith [ht.2]))
    dsimp [speed₁, speed₂]
    rw [mpembaSpeedDiff_eq]
    exact mul_pos (sq_pos_of_pos (Real.exp_pos _)) hQ_pos
  have hzero_star : speed₁ tstar - speed₂ tstar = 0 := sub_eq_zero.mpr heq
  have hneg_right : ∀ t ∈ Ioi tstar, speed₁ t - speed₂ t < 0 := fun t ht ↦ by
    have hu_t : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [htstar, mem_Ioi.mp ht])⟩
    have hQ_neg : mpembaSpeedQ (P₀₂ - 100) (Real.exp (-t)) < 0 := by
      rw [← hQ_star]
      exact hmono hu_t hu_star (Real.exp_lt_exp.mpr (by linarith [mem_Ioi.mp ht]))
    dsimp [speed₁, speed₂]
    rw [mpembaSpeedDiff_eq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (Real.exp_pos _)) hQ_neg
  have hderiv_all : ∀ t : ℝ, HasDerivAt ΔD (-(speed₁ t - speed₂ t)) t := by
    let ψ := idealGasPsiCoord (3 / 2) 1 1 275 100
    let ηq : ℝ × ℝ := (275, -100)
    let η₁ : ℝ → ℝ × ℝ := fun t ↦ ((mpembaGamma1 t).1, -(mpembaGamma1 t).2)
    let η₂ : ℝ → ℝ × ℝ := fun t ↦ ((mpembaGamma2 P₀₂ t).1, -(mpembaGamma2 P₀₂ t).2)
    have hT₁_pos : ∀ t : ℝ, 0 < (mpembaGamma1 t).1 := fun t ↦ by
      rw [mpembaGamma1_def, isobaricTemp_def]
      linarith [Real.exp_pos (-1 * t)]
    have hT₂_pos : ∀ t : ℝ, 0 < (mpembaGamma2 P₀₂ t).1 := fun t ↦ by
      rw [mpembaGamma2_def, isobaricTemp_def]
      linarith [Real.exp_pos (-1 * t)]
    have hP₂_pos : ∀ t : ℝ, 0 < (mpembaGamma2 P₀₂ t).2 := fun t ↦ by
      simp only [mpembaGamma2_def, isobaricTemp_def]
      linarith [mul_pos (by linarith : (0 : ℝ) < P₀₂ - 100) (Real.exp_pos (-1 * t))]
    have hψcd := contDiffOn_idealGasPsiCoord (3 / 2) 1 1 (Tq := 275) (Pq := 100)
      (by norm_num) (by norm_num)
    have hη₁_ode : ∀ t : ℝ, HasDerivAt η₁ (-(1 : ℝ) • (η₁ t - ηq)) t := fun t ↦ by
      have heq1 : η₁ = fun r ↦ (isobaricTemp 275 375 1 r, -100) := funext fun r ↦ by
        simp [η₁, mpembaGamma1_def]
      rw [heq1]
      refine (((hasDerivAt_isobaricTemp 275 375 1 t).hasFDerivAt.prodMk
        (hasDerivAt_const t (-100 : ℝ)).hasFDerivAt).hasDerivAt).congr_deriv ?_
      ext <;> simp [ηq]
    have hη₂_ode : ∀ t : ℝ, HasDerivAt η₂ (-(1 : ℝ) • (η₂ t - ηq)) t := fun t ↦ by
      have heq2 : η₂ = fun r ↦ (isobaricTemp 275 300 1 r, -isobaricTemp 100 P₀₂ 1 r) :=
        funext fun r ↦ by simp [η₂, mpembaGamma2_def]
      rw [heq2]
      refine (((hasDerivAt_isobaricTemp 275 300 1 t).hasFDerivAt.prodMk
        (hasDerivAt_isobaricTemp 100 P₀₂ 1 t).neg.hasFDerivAt).hasDerivAt).congr_deriv ?_
      ext
      · simp [ηq]
      · simp [ηq]; ring
    intro t
    have hm₁ : η₁ t ∈ {η : ℝ × ℝ | 0 < η.1 ∧ η.2 < 0} := ⟨hT₁_pos t, by
      dsimp [η₁]
      rw [mpembaGamma1_def]
      norm_num⟩
    have hm₂ : η₂ t ∈ {η : ℝ × ℝ | 0 < η.1 ∧ η.2 < 0} :=
      ⟨hT₂_pos t, neg_lt_zero.mpr (hP₂_pos t)⟩
    have hcd₁ : ContDiffAt ℝ 2 ψ (η₁ t) := by
      apply ContDiffAt.of_le (hψcd.contDiffAt (isOpen_idealGasDomain.mem_nhds hm₁))
      norm_num
    have hcd₂ : ContDiffAt ℝ 2 ψ (η₂ t) := by
      apply ContDiffAt.of_le (hψcd.contDiffAt (isOpen_idealGasDomain.mem_nhds hm₂))
      norm_num
    have hd₁ := hasDerivAt_bregmanDivergence_dual_along_flow hcd₁ (hη₁_ode t) one_ne_zero
    have hd₂ := hasDerivAt_bregmanDivergence_dual_along_flow hcd₂ (hη₂_ode t) one_ne_zero
    have hderiv₁_eq : deriv η₁ t = (-((mpembaGamma1 t).1 - 275), -(0 : ℝ)) := by
      rw [(hη₁_ode t).deriv]
      ext <;> simp [η₁, ηq, mpembaGamma1_def]
    have hderiv₂_eq : deriv η₂ t =
        (-((mpembaGamma2 P₀₂ t).1 - 275), -(-((mpembaGamma2 P₀₂ t).2 - 100))) := by
      rw [(hη₂_ode t).deriv]
      ext
      · simp [η₂, ηq, mpembaGamma2_def]
      · simp [η₂, ηq, mpembaGamma2_def]; ring
    refine ((hd₁.sub hd₂).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · dsimp [ΔD]
      rw [bregmanDivergence_idealGasPsiCoord_eq_avail (3 / 2) 1 1 (by norm_num) (by norm_num)
          (hT₁_pos r) (by rw [mpembaGamma1_def]; norm_num),
        bregmanDivergence_idealGasPsiCoord_eq_avail (3 / 2) 1 1 (by norm_num) (by norm_num)
          (hT₂_pos r) (hP₂_pos r)]
    · rw [hderiv₁_eq, hderiv₂_eq]
      dsimp [η₁, η₂, speed₁, speed₂]
      rw [idealGasMetric_eq_hessMetric (3 / 2) 1 1 (by norm_num) (by norm_num)
          (hT₁_pos t) (by rw [mpembaGamma1_def]; norm_num),
        idealGasMetric_eq_hessMetric (3 / 2) 1 1 (by norm_num) (by norm_num)
          (hT₂_pos t) (hP₂_pos t)]
      ring
  have hanti : StrictAntiOn ΔD (Icc 0 tstar) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 tstar)
      (fun t _ ↦ (hderiv_all t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv_all t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact neg_lt_zero.mpr (hpos_left t ⟨ht.1.le, ht.2⟩))
  have hmono_D : StrictMonoOn ΔD (Ici tstar) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici tstar)
      (fun t _ ↦ (hderiv_all t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv_all t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact neg_pos.mpr (hneg_right t ht))
  have hmin_le : ∀ t ≥ 0, ΔD tstar ≤ ΔD t := fun t ht ↦ by
    rcases le_total t tstar with hle | hge
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (hanti ⟨ht, hlt.le⟩ ⟨htstar.le, le_rfl⟩ hlt).le
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · exact le_rfl
      · exact (hmono_D (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt).le
  have hmin_lt : ∀ t ≥ 0, t ≠ tstar → ΔD tstar < ΔD t := fun t ht hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti ⟨ht, hlt.le⟩ ⟨htstar.le, le_rfl⟩ hlt
    · exact hmono_D (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt
  exact ⟨hpos_left, hzero_star, hneg_right, hderiv_all, hanti, hmono_D, hmin_le, hmin_lt⟩

/-- **Figure 3 full profile under initial equidistance** (`arXiv:2402.14267v2`, Figure 3
`Mpemba.eps` at `drafta.tex:691`): for `P₀² > 100` equidistant to `(375, 100)`, there is a
unique critical equal-speed time `t_* > 0`, and `ΔD(t) = D_q*(γ¹(t)) - D_q*(γ²(t))` is strictly
negative for all `t > 0`, strictly decreasing on `[0, t_*]`, strictly increasing on `[t_*, ∞)`,
and attains its unique global minimum at `t_*`. -/
theorem mpemba_figure3_profile {P₀₂ : ℝ} (hgt : 100 < P₀₂)
    (h_init : idealGasAvail (3 / 2) 1 1 275 100 300 P₀₂ =
      idealGasAvail (3 / 2) 1 1 275 100 375 100) :
    let speed₁ := fun t ↦ idealGasMetric (3 / 2) 1 1 (mpembaGamma1 t).1 (mpembaGamma1 t).2
      (-((mpembaGamma1 t).1 - 275)) 0 (-((mpembaGamma1 t).1 - 275)) 0
    let speed₂ := fun t ↦ idealGasMetric (3 / 2) 1 1
      (mpembaGamma2 P₀₂ t).1 (mpembaGamma2 P₀₂ t).2
      (-((mpembaGamma2 P₀₂ t).1 - 275)) (-((mpembaGamma2 P₀₂ t).2 - 100))
      (-((mpembaGamma2 P₀₂ t).1 - 275)) (-((mpembaGamma2 P₀₂ t).2 - 100))
    let ΔD := fun t ↦
      idealGasAvail (3 / 2) 1 1 275 100 (mpembaGamma1 t).1 (mpembaGamma1 t).2 -
        idealGasAvail (3 / 2) 1 1 275 100 (mpembaGamma2 P₀₂ t).1 (mpembaGamma2 P₀₂ t).2
    (∃! tstar : ℝ, 0 < tstar ∧ speed₁ tstar = speed₂ tstar) ∧
      ∀ tstar : ℝ, 0 < tstar → speed₁ tstar = speed₂ tstar →
        (∀ t ∈ Ico 0 tstar, 0 < speed₁ t - speed₂ t) ∧
        (∀ t ∈ Ioi tstar, speed₁ t - speed₂ t < 0) ∧
        StrictAntiOn ΔD (Icc 0 tstar) ∧ StrictMonoOn ΔD (Ici tstar) ∧
        ΔD tstar < 0 ∧ (∀ t > 0, ΔD t < 0) ∧
        (∀ t ≥ 0, ΔD tstar ≤ ΔD t) ∧
        (∀ t ≥ 0, t ≠ tstar → ΔD tstar < ΔD t) := by
  intro speed₁ speed₂ ΔD
  obtain ⟨hPlo, hPhi⟩ := equidistant_P02_bounds hgt h_init
  refine ⟨exists_unique_mpemba_crit_time hPlo hPhi, fun tstar htstar heq ↦ ?_⟩
  obtain ⟨hpos_l, _, hneg_r, _, hanti, hmono_D, hmin_le, hmin_lt⟩ :=
    mpemba_speedDiff_profile hPlo hPhi htstar heq
  have hΔD_neg : ∀ t > 0, ΔD t < 0 := fun t ht ↦
    sub_neg.mpr (mpemba_nonisobaric_faster_isobaric hgt h_init t ht)
  exact ⟨hpos_l, hneg_r, hanti, hmono_D, hΔD_neg tstar htstar, hΔD_neg, hmin_le, hmin_lt⟩

end NonIsobaricMpembaComparison

section NonIsobaricErrata

/-- Paper's Eq. `(23)` (`drafta.tex:710`) omitting the factor `3` on the `dT dP²` cross term. -/
noncomputable def idealGasACPaperEq23 (c N₀ kB T P uT uP : ℝ) : ℝ :=
  N₀ * kB * (((c + 1) / T ^ 2) * uT ^ 3 - (1 / P ^ 2) * uT * uP ^ 2 + (2 * T / P ^ 3) * uP ^ 3)

/-- Definitional unfolding of `idealGasACPaperEq23`. -/
theorem idealGasACPaperEq23_def (c N₀ kB T P uT uP : ℝ) :
    idealGasACPaperEq23 c N₀ kB T P uT uP =
      N₀ * kB * (((c + 1) / T ^ 2) * uT ^ 3 - (1 / P ^ 2) * uT * uP ^ 2 +
        (2 * T / P ^ 3) * uP ^ 3) := by
  rw [idealGasACPaperEq23]

/-- **Source erratum (`Eq. (23)`, `drafta.tex:710`)**: `idealGasACPaperEq23` differs from the
true dual Amari–Chentsov tensor `amariChentsovDual (idealGasPsiCoord ...)` at
`(T, P) = (300, 100)`, `(uT, uP) = (1, 1)` because the mixed term `dT dP²` requires factor `3`.
-/
theorem eq_AChIG_missing_factor_three_counterexample :
    idealGasACPaperEq23 (3 / 2) 1 1 300 100 1 1 ≠
      amariChentsovDual (idealGasPsiCoord (3 / 2) 1 1 275 100)
        (300, -100) (1, -1) (1, -1) (1, -1) := by
  rw [← idealGasAC_eq_amariChentsovDual (3 / 2) 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 1 1, idealGasACPaperEq23_def, idealGasAC_def]
  norm_num

/-- **Source erratum (`Appendix C`, `drafta.tex:943–944, 957`)**:
for any `P₀² ∈ (189.487, 189.488)` (including `P₀² = 189.4875` used in `App. C`) and
`t_* ∈ (0.51, 0.52)`, the true `ΔA(t_*) = C*(η̇¹)³ - C*(η̇²)³` is strictly below `16`
(disproving the claimed `ΔA(t_*) = 21.8106` at `drafta.tex:957`), and at `t = 1` the
difference printed as `ΔD_q^*` in `drafta.tex:943–944` (`D₁ - D₂`) is strictly negative
(contradicting the claim `ΔD_q^* > 0` at `drafta.tex:948`). -/
theorem app_C_deltaA_21_disproof {P₀₂ tstar : ℝ} (hPlo : 189.487 < P₀₂) (hPhi : P₀₂ < 189.488)
    (htlo : 0.51 < tstar) (hthi : tstar < 0.52) :
    idealGasAC (3 / 2) 1 1 (mpembaGamma1 tstar).1 (mpembaGamma1 tstar).2
        (-((mpembaGamma1 tstar).1 - 275)) 0 -
      idealGasAC (3 / 2) 1 1 (mpembaGamma2 P₀₂ tstar).1 (mpembaGamma2 P₀₂ tstar).2
        (-((mpembaGamma2 P₀₂ tstar).1 - 275)) (-((mpembaGamma2 P₀₂ tstar).2 - 100)) < 16 ∧
      idealGasAvail (3 / 2) 1 1 275 100 (mpembaGamma1 1).1 (mpembaGamma1 1).2 -
        idealGasAvail (3 / 2) 1 1 275 100 (mpembaGamma2 P₀₂ 1).1 (mpembaGamma2 P₀₂ 1).2 < 0 := by
  refine ⟨(mpemba_AC_bounds_on_box hPlo hPhi htlo hthi).2.2, ?_⟩
  let u1 := Real.exp (-1)
  have hu1_lo : 0.367 < u1 := exp_neg_1_bounds.1
  have hu1_hi : u1 < 0.369 := exp_neg_1_bounds.2
  let T1 := (mpembaGamma1 1).1
  let T2 := (mpembaGamma2 P₀₂ 1).1
  let P2 := (mpembaGamma2 P₀₂ 1).2
  have hT1_def : T1 = 275 + 100 * u1 := by
    simp [T1, mpembaGamma1_def, isobaricTemp_def, u1]; norm_num
  have hT2_def : T2 = 275 + 25 * u1 := by
    simp [T2, mpembaGamma2_def, isobaricTemp_def, u1]; norm_num
  have hP2_def : P2 = 100 + (P₀₂ - 100) * u1 := by
    simp [P2, mpembaGamma2_def, isobaricTemp_def, u1]
  have hT1_lo : 311.7 < T1 := by linarith
  have hT1_hi : T1 < 311.9 := by linarith
  have hT2_lo : 284.175 < T2 := by linarith
  have hT2_hi : T2 < 284.225 := by linarith
  have hP2_lo : 132.84 < P2 := by nlinarith
  have hP2_hi : P2 < 133.03 := by nlinarith
  have hD_eq : idealGasAvail (3 / 2) 1 1 275 100 T1 100 -
      idealGasAvail (3 / 2) 1 1 275 100 T2 P2 =
      (5 / 2 * T1 - T2 * (3 / 2 + 100 / P2)) -
        275 * (5 / 2 * Real.log (T1 / T2) + Real.log (P2 / 100)) := by
    have hlogT : Real.log (T1 / 275) - Real.log (T2 / 275) = Real.log (T1 / T2) := by
      rw [← Real.log_div (by linarith) (by linarith), div_div_div_cancel_right₀ (by norm_num)]
    rw [idealGasAvail_isobaric (3 / 2) 1 1 275 (Pq := 100) (by norm_num) T1,
      idealGasAvail_def, idealGasS_def]
    linear_combination -687.5 * hlogT
  have hlogT12 : 0.0916 < Real.log (T1 / T2) := by
    have h_ratio : 1.096 < T1 / T2 := (lt_div_iff₀ (by linarith)).mpr (by linarith)
    have h1 : 0.0916 < Real.log 1.096 := by
      rw [show (1.096 : ℝ) = (1 + (0.096 / 2.096 : ℝ)) / (1 - 0.096 / 2.096) by norm_num]
      refine lt_log_div_of_sum_gt (by norm_num) (by norm_num) 1 ?_
      simp
      norm_num
    exact h1.trans (Real.log_lt_log (by norm_num) h_ratio)
  have hlogP2 : 0.282 < Real.log (P2 / 100) := by
    have h_ratio : 1.3284 < P2 / 100 := (lt_div_iff₀ (by norm_num)).mpr (by linarith)
    have h1 : 0.282 < Real.log 1.3284 := by
      rw [show (1.3284 : ℝ) = (1 + (0.3284 / 2.3284 : ℝ)) / (1 - 0.3284 / 2.3284) by norm_num]
      refine lt_log_div_of_sum_gt (by norm_num) (by norm_num) 1 ?_
      simp
      norm_num
    exact h1.trans (Real.log_lt_log (by norm_num) h_ratio)
  have hinv_P2 : 100 / (133.03 : ℝ) < 100 / P2 :=
    div_lt_div_of_pos_left (by norm_num) (by linarith) hP2_hi
  have hprod : 284.175 * (3 / 2 + 100 / 133.03) < T2 * (3 / 2 + 100 / P2) := by nlinarith
  have hpart1 : 5 / 2 * T1 - T2 * (3 / 2 + 100 / P2) <
      5 / 2 * 311.9 - 284.175 * (3 / 2 + 100 / 133.03) := by linarith
  have hpart2 : 275 * (5 / 2 * (0.0916 : ℝ) + 0.282) <
      275 * (5 / 2 * Real.log (T1 / T2) + Real.log (P2 / 100)) := by linarith
  have hnum : 5 / 2 * (311.9 : ℝ) - 284.175 * (3 / 2 + 100 / 133.03) <
      275 * (5 / 2 * (0.0916 : ℝ) + 0.282) := by norm_num
  have hsub : idealGasAvail (3 / 2) 1 1 275 100 T1 100 -
      idealGasAvail (3 / 2) 1 1 275 100 T2 P2 < 0 := by linarith [hD_eq]
  dsimp only [T1, T2, P2] at hsub
  rw [mpembaGamma1_def] at hsub ⊢
  exact hsub

/-- Specialization of `app_C_deltaA_21_disproof` at the exact Appendix C parameters
`P₀² = 189.4875` and `t_* = 0.511743` (`drafta.tex:938, 949, 957`). -/
theorem app_C_deltaA_21_disproof_paper_approx :
    idealGasAC (3 / 2) 1 1 (mpembaGamma1 0.511743).1 (mpembaGamma1 0.511743).2
        (-((mpembaGamma1 0.511743).1 - 275)) 0 -
      idealGasAC (3 / 2) 1 1 (mpembaGamma2 189.4875 0.511743).1
        (mpembaGamma2 189.4875 0.511743).2
        (-((mpembaGamma2 189.4875 0.511743).1 - 275))
        (-((mpembaGamma2 189.4875 0.511743).2 - 100)) < 16 ∧
      idealGasAvail (3 / 2) 1 1 275 100 (mpembaGamma1 1).1 (mpembaGamma1 1).2 -
        idealGasAvail (3 / 2) 1 1 275 100 (mpembaGamma2 189.4875 1).1
          (mpembaGamma2 189.4875 1).2 < 0 :=
  app_C_deltaA_21_disproof (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end NonIsobaricErrata

end Papers.arxiv_2402_14267

