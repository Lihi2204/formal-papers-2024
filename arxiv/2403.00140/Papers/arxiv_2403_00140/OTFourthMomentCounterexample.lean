module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v4),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00140.TwoGroupCounterexampleBase

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Probability.Moments.Variance

/-!
# Missing Fourth-Moment Counterexample for Optimal-Transport Asymptotic Normality

This module constructs a genuine-carrier counterexample demonstrating that finite fourth moments of
the response `Y` (equivalently of `ε`) are necessary for root-`n` asymptotic normality of
optimal-transport estimators in `\label{prop:ot_asympt_norm}` of Polina Arsenteva, Mohamed Amine
Benadjaoud, and Hervé Cardot, *"Bootstrap inference for linear regression between variables that
are never jointly observed: application in in vivo experiments"*, `arXiv:2403.00140v4`, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00140.exists_ot_asympt_norm_missing_Y_fourth_moment_counterexample`: when
  `MemLp X 4 P` and `MemLp Y 2 P` hold while `¬ MemLp Y 4 P`, no measurable `IsOtEstimator`
  sequence converges in distribution at rate `√n`.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v4`).

- `\label{prop:ot_asympt_norm}` (`Vivo_LR_11-24.tex:272-281`):
  `exists_ot_asympt_norm_missing_Y_fourth_moment_counterexample`.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section OTMissingFourthMomentCounterexample

private def heavyN (m : ℕ) : ℕ := 64 * 2 ^ (16 * m)

private noncomputable def heavyA (m : ℕ) : ℝ := (2 : ℝ) ^ (7 * m)

private noncomputable def heavyP (m : ℕ) : ℝ≥0 := ((1024 * 2 ^ (16 * m) : ℕ) : ℝ≥0)⁻¹

private lemma heavyA_pos (m : ℕ) : 0 < heavyA m := by dsimp [heavyA]; positivity

private lemma heavyA_strictMono : StrictMono heavyA := fun a b hab ↦
  (pow_lt_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).mpr (by omega)

private lemma heavyP_coe (m : ℕ) :
    (heavyP m : ℝ) = (1 / 1024 : ℝ) * ((2 : ℝ) ^ (16 * m))⁻¹ := by
  rw [heavyP, NNReal.coe_inv, NNReal.coe_natCast]; push_cast; rw [mul_inv]; ring

private lemma heavyP_le_geom (m : ℕ) : (heavyP m : ℝ) ≤ (1 / 1024 : ℝ) * (1 / 2 : ℝ) ^ m := by
  rw [heavyP_coe, one_div (2 : ℝ), inv_pow]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega))) (by norm_num)

private lemma heavyP_summable : Summable heavyP := by
  rw [← NNReal.summable_coe]
  exact Summable.of_nonneg_of_le (fun _ ↦ NNReal.coe_nonneg _) heavyP_le_geom
    ((summable_geometric_two).mul_left (1 / 1024 : ℝ))

private lemma heavyP_tsum_le : (∑' m, (heavyP m : ℝ)) ≤ 1 / 512 := by
  refine ((NNReal.summable_coe.mpr heavyP_summable).tsum_le_tsum heavyP_le_geom
    ((summable_geometric_two).mul_left (1 / 1024 : ℝ))).trans ?_
  rw [tsum_mul_left, tsum_geometric_two]; norm_num

private lemma heavyP_mul_sq_eq (m : ℕ) :
    (heavyP m : ℝ) * heavyA m ^ 2 = (1 / 1024 : ℝ) * (1 / 4 : ℝ) ^ m := by
  have ha2 : heavyA m ^ 2 = (2 : ℝ) ^ (14 * m) := by dsimp [heavyA]; rw [← pow_mul]; ring_nf
  have h16 : (2 : ℝ) ^ (16 * m) = (2 : ℝ) ^ (14 * m) * (2 : ℝ) ^ (2 * m) := by
    rw [← pow_add]; congr 1; omega
  have h4 : (1 / 4 : ℝ) ^ m = ((2 : ℝ) ^ (2 * m))⁻¹ := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, inv_pow, ← pow_mul]
  rw [heavyP_coe, ha2, h16, h4]; field_simp

private lemma heavyP_mul_sq_summable : Summable (fun m ↦ (heavyP m : ℝ) * heavyA m ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((summable_geometric_two).mul_left (1 / 1024 : ℝ))
  rw [heavyP_mul_sq_eq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by norm_num)

private lemma heavyP_mul_pow_four (m : ℕ) :
    (heavyP m : ℝ) * heavyA m ^ 4 = (1 / 1024 : ℝ) * (4096 : ℝ) ^ m := by
  have ha4 : heavyA m ^ 4 = (2 : ℝ) ^ (28 * m) := by dsimp [heavyA]; rw [← pow_mul]; ring_nf
  have h28 : (2 : ℝ) ^ (28 * m) = (2 : ℝ) ^ (16 * m) * (2 : ℝ) ^ (12 * m) := by
    rw [← pow_add]; congr 1; omega
  have h4096 : (2 : ℝ) ^ (12 * m) = (4096 : ℝ) ^ m := by rw [pow_mul]; norm_num
  rw [heavyP_coe, ha4, h28, h4096]; field_simp

private lemma heavyP_tail_le (m : ℕ) : ∑' r : ℕ, heavyP (r + m) ≤ 2 * heavyP m := by
  have hle (r : ℕ) : (heavyP (r + m) : ℝ) ≤ (heavyP m : ℝ) * (1 / 2 : ℝ) ^ r := by
    have hpow : (2 : ℝ) ^ (16 * m) * (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (16 * (r + m)) := by
      rw [show 16 * (r + m) = 16 * m + 16 * r by omega, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (by omega)) (by positivity)
    have hinv : ((2 : ℝ) ^ (16 * (r + m)))⁻¹ ≤ ((2 : ℝ) ^ (16 * m))⁻¹ * ((2 : ℝ) ^ r)⁻¹ := by
      rw [← one_div, ← one_div, ← one_div, div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le (by positivity) hpow
    rw [heavyP_coe, heavyP_coe, one_div (2 : ℝ), inv_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  have hg : Summable fun r : ℕ ↦ (heavyP m : ℝ) * (1 / 2 : ℝ) ^ r :=
    summable_geometric_two.mul_left (heavyP m : ℝ)
  have hs : Summable fun r : ℕ ↦ (heavyP (r + m) : ℝ) :=
    Summable.of_nonneg_of_le (fun _ ↦ NNReal.coe_nonneg _) hle hg
  have hreal : (∑' r : ℕ, (heavyP (r + m) : ℝ)) ≤ 2 * (heavyP m : ℝ) := by
    refine (hs.tsum_le_tsum hle hg).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_two, mul_comm]
  rw [← NNReal.coe_le_coe, NNReal.coe_tsum, NNReal.coe_mul, NNReal.coe_ofNat]
  exact hreal

private noncomputable def heavyAtom (m : ℕ) : Measure ℝ :=
  (heavyP m / 2 : ℝ≥0) • Measure.dirac (heavyA m) +
    (heavyP m / 2 : ℝ≥0) • Measure.dirac (-heavyA m)

private lemma heavyAtom_univ (m : ℕ) : heavyAtom m Set.univ = (heavyP m : ℝ≥0∞) := by
  simp only [heavyAtom, add_apply, smul_apply, measure_univ, ENNReal.smul_def,
    smul_eq_mul, mul_one, ENNReal.coe_div two_ne_zero, ENNReal.coe_ofNat]
  exact ENNReal.add_halves _

private lemma heavyAtom_integrable {f : ℝ → ℝ} (hf : StronglyMeasurable f) (m : ℕ) :
    Integrable f (heavyAtom m) :=
  ((integrable_dirac' hf (by simp)).smul_measure ENNReal.coe_ne_top).add_measure
    ((integrable_dirac' hf (by simp)).smul_measure ENNReal.coe_ne_top)

private lemma heavyAtom_integral {f : ℝ → ℝ} (hf : StronglyMeasurable f) (m : ℕ) :
    ∫ x, f x ∂heavyAtom m = ((heavyP m : ℝ) / 2) * (f (heavyA m) + f (-heavyA m)) := by
  have hi (a : ℝ) : Integrable f ((heavyP m / 2 : ℝ≥0) • Measure.dirac a) :=
    (integrable_dirac' hf (by simp)).smul_measure ENNReal.coe_ne_top
  rw [heavyAtom, integral_add_measure (hi _) (hi _)]
  simp only [ENNReal.smul_def, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
    NNReal.coe_div, NNReal.coe_ofNat]
  rw [integral_dirac' _ _ hf, integral_dirac' _ _ hf]; ring

private noncomputable def heavyRem : ℝ≥0 := 1 - ∑' m, heavyP m

private noncomputable def heavyPε : Measure ℝ :=
  (heavyRem : ℝ≥0) • Measure.dirac 0 + Measure.sum heavyAtom

private lemma heavyRem_add_tsum : heavyRem + ∑' m, heavyP m = 1 :=
  tsub_add_cancel_of_le (NNReal.coe_le_coe.mp (by
    rw [NNReal.coe_tsum, NNReal.coe_one]; exact heavyP_tsum_le.trans (by norm_num)))

private instance instIsProbabilityMeasureHeavyPε : IsProbabilityMeasure heavyPε := by
  refine ⟨?_⟩
  rw [heavyPε, add_apply, smul_apply, measure_univ, ENNReal.smul_def,
    smul_eq_mul, mul_one, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [heavyAtom_univ, ← ENNReal.coe_tsum heavyP_summable, ← ENNReal.coe_add,
    heavyRem_add_tsum, ENNReal.coe_one]

private lemma heavyPε_sum_integrable {f : ℝ → ℝ} (hf : StronglyMeasurable f)
    (hs : Summable fun m ↦ (heavyP m : ℝ) * (|f (heavyA m)| + |f (-heavyA m)|)) :
    Integrable f (Measure.sum heavyAtom) := by
  refine integrable_sum_measure (fun m ↦ heavyAtom_integrable hf m) ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (hs.mul_left (1 / 2 : ℝ))
  rw [heavyAtom_integral hf.norm m]; simp only [Real.norm_eq_abs]; linarith

private lemma heavyPε_integrable {f : ℝ → ℝ} (hf : StronglyMeasurable f)
    (hs : Summable fun m ↦ (heavyP m : ℝ) * (|f (heavyA m)| + |f (-heavyA m)|)) :
    Integrable f heavyPε :=
  ((integrable_dirac' hf (by simp)).smul_measure ENNReal.coe_ne_top).add_measure
    (heavyPε_sum_integrable hf hs)

private lemma heavyPε_integral {f : ℝ → ℝ} (hf : StronglyMeasurable f)
    (hs : Summable fun m ↦ (heavyP m : ℝ) * (|f (heavyA m)| + |f (-heavyA m)|)) :
    ∫ x, f x ∂heavyPε =
      (heavyRem : ℝ) * f 0 + ∑' m, ((heavyP m : ℝ) / 2) * (f (heavyA m) + f (-heavyA m)) := by
  have hsum := heavyPε_sum_integrable hf hs
  have h0 : Integrable f (heavyRem • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac' hf (by simp)).smul_measure ENNReal.coe_ne_top
  rw [heavyPε, integral_add_measure h0 hsum,
    ENNReal.smul_def, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
    integral_dirac' _ _ hf, integral_sum_measure hsum]
  congr 1; exact tsum_congr fun m ↦ heavyAtom_integral hf m

private lemma heavyPε_mean_zero : ∫ x : ℝ, x ∂heavyPε = 0 := by
  have hs : Summable fun m ↦ (heavyP m : ℝ) * (|heavyA m| + |-heavyA m|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (heavyP_mul_sq_summable.mul_left 2)
    have h1 : 1 ≤ heavyA m := by dsimp [heavyA]; exact one_le_pow₀ one_le_two
    have h2 : |heavyA m| ≤ heavyA m ^ 2 := by rw [abs_of_pos (heavyA_pos m)]; nlinarith
    rw [abs_neg]; nlinarith [NNReal.coe_nonneg (heavyP m)]
  rw [heavyPε_integral (f := fun x : ℝ ↦ x) measurable_id.stronglyMeasurable hs]; simp

private lemma heavyPε_memLp_two : MemLp (id : ℝ → ℝ) 2 heavyPε := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  refine heavyPε_integrable (f := fun x : ℝ ↦ x ^ 2) (by fun_prop) ?_
  simpa [abs_of_nonneg (sq_nonneg (heavyA _)), neg_sq, ← two_mul, mul_left_comm] using
    heavyP_mul_sq_summable.mul_left 2

private lemma heavyPε_var_eq :
    Var[id; heavyPε] = ∑' m, (heavyP m : ℝ) * heavyA m ^ 2 := by
  have hs : Summable fun m ↦ (heavyP m : ℝ) * (|heavyA m ^ 2| + |(-heavyA m) ^ 2|) := by
    simpa [abs_of_nonneg (sq_nonneg (heavyA _)), neg_sq, ← two_mul, mul_left_comm] using
      heavyP_mul_sq_summable.mul_left 2
  rw [variance_eq_sub heavyPε_memLp_two, show ∫ x, (id ^ 2) x ∂heavyPε = ∫ x, x ^ 2 ∂heavyPε
    from rfl, heavyPε_integral (f := fun x : ℝ ↦ x ^ 2) (by fun_prop) hs,
    show ∫ x, id x ∂heavyPε = 0 from heavyPε_mean_zero]
  simp only [zero_pow two_ne_zero, mul_zero, zero_add, sub_zero, neg_sq]
  exact tsum_congr fun m ↦ by ring

private lemma heavyPε_var_bounds :
    (1 / 1024 : ℝ) ≤ Var[id; heavyPε] ∧ Var[id; heavyPε] ≤ 1 / 512 := by
  rw [heavyPε_var_eq]
  refine ⟨?_, ?_⟩
  · have hm0 : (heavyP 0 : ℝ) * heavyA 0 ^ 2 = 1 / 1024 := by rw [heavyP_mul_sq_eq]; norm_num
    exact hm0 ▸ heavyP_mul_sq_summable.le_tsum 0 fun _ _ ↦ by positivity
  · refine (heavyP_mul_sq_summable.tsum_le_tsum (fun m ↦ ?_)
      ((summable_geometric_two).mul_left (1 / 1024 : ℝ))).trans ?_
    · rw [heavyP_mul_sq_eq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by norm_num)
    · rw [tsum_mul_left, tsum_geometric_two]; norm_num

private lemma heavyPε_not_memLp_four : ¬ MemLp (id : ℝ → ℝ) 4 heavyPε := by
  intro h4
  have hint := h4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  obtain ⟨m, hm⟩ := exists_nat_gt (1024 * ∫ x, ‖id x‖ ^ 4 ∂heavyPε)
  have hle : heavyAtom m ≤ heavyPε :=
    (Measure.le_sum heavyAtom m).trans (Measure.le_add_left le_rfl)
  have hmono := integral_mono_measure hle (Eventually.of_forall fun _ ↦ by positivity) hint
  have hint_m : ∫ x, ‖id x‖ ^ 4 ∂heavyAtom m = (heavyP m : ℝ) * heavyA m ^ 4 := by
    rw [heavyAtom_integral (by fun_prop) m]
    simp [Real.norm_eq_abs, abs_of_pos (heavyA_pos m)]; ring
  have hm_le : (m : ℝ) ≤ (4096 : ℝ) ^ m := by
    exact_mod_cast (Nat.lt_pow_self (a := 4096) (n := m) (by norm_num)).le
  rw [hint_m, heavyP_mul_pow_four] at hmono; linarith

private noncomputable def truncSq (m : ℕ) (x : ℝ) : ℝ := if |x| < heavyA m then x ^ 2 else 0

private lemma measurable_truncSq (m : ℕ) : Measurable (truncSq m) :=
  (measurable_id.pow_const 2).ite
    (measurableSet_lt measurable_norm measurable_const) measurable_const

private lemma truncSq_integral (m : ℕ) :
    ∫ x, truncSq m x ∂heavyPε = ∑ l ∈ Finset.range m, (heavyP l : ℝ) * heavyA l ^ 2 := by
  have hs : Summable fun l ↦ (heavyP l : ℝ) * (|truncSq m (heavyA l)| + |truncSq m (-heavyA l)|) :=
    summable_of_ne_finset_zero (s := Finset.range m) fun l hl ↦ by
      have hge : heavyA m ≤ heavyA l :=
        heavyA_strictMono.monotone (not_lt.mp (Finset.mem_range.not.mp hl))
      simp [truncSq, abs_of_pos (heavyA_pos l), hge.not_gt]
  rw [heavyPε_integral (measurable_truncSq m).stronglyMeasurable hs]
  have h0 : truncSq m 0 = 0 := by simp [truncSq]
  rw [h0, mul_zero, zero_add, tsum_eq_sum (s := Finset.range m) fun l hl ↦ by
    have hge : heavyA m ≤ heavyA l :=
      heavyA_strictMono.monotone (not_lt.mp (Finset.mem_range.not.mp hl))
    simp [truncSq, abs_of_pos (heavyA_pos l), hge.not_gt]]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlt : heavyA l < heavyA m := heavyA_strictMono (Finset.mem_range.mp hl)
  simp [truncSq, abs_of_pos (heavyA_pos l), hlt]; ring

private lemma geom_4096_sum_le (m : ℕ) :
    ∑ l ∈ Finset.range m, (4096 : ℝ) ^ l ≤ (4096 : ℝ) ^ m / 4095 := by
  induction m with
  | zero => norm_num
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; linarith

private lemma truncSq_sq_integral_le (m : ℕ) :
    ∫ x, truncSq m x ^ 2 ∂heavyPε ≤ (1 / 1024 : ℝ) * ((4096 : ℝ) ^ m / 4095) := by
  have hs : Summable fun l ↦
      (heavyP l : ℝ) * (|truncSq m (heavyA l) ^ 2| + |truncSq m (-heavyA l) ^ 2|) :=
    summable_of_ne_finset_zero (s := Finset.range m) fun l hl ↦ by
      have hge : heavyA m ≤ heavyA l :=
        heavyA_strictMono.monotone (not_lt.mp (Finset.mem_range.not.mp hl))
      simp [truncSq, abs_of_pos (heavyA_pos l), hge.not_gt]
  rw [heavyPε_integral ((measurable_truncSq m).pow_const 2).stronglyMeasurable hs]
  have h0 : truncSq m 0 ^ 2 = 0 := by simp [truncSq]
  rw [h0, mul_zero, zero_add, tsum_eq_sum (s := Finset.range m) fun l hl ↦ by
    have hge : heavyA m ≤ heavyA l :=
      heavyA_strictMono.monotone (not_lt.mp (Finset.mem_range.not.mp hl))
    simp [truncSq, abs_of_pos (heavyA_pos l), hge.not_gt]]
  have hsum_eq : ∑ l ∈ Finset.range m, ((heavyP l : ℝ) / 2) *
        (truncSq m (heavyA l) ^ 2 + truncSq m (-heavyA l) ^ 2) =
      (1 / 1024 : ℝ) * ∑ l ∈ Finset.range m, (4096 : ℝ) ^ l := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlt : heavyA l < heavyA m := heavyA_strictMono (Finset.mem_range.mp hl)
    have h4 := heavyP_mul_pow_four l
    simp only [truncSq, abs_neg, abs_of_pos (heavyA_pos l), hlt, ite_true, neg_sq]
    linarith
  rw [hsum_eq]; exact mul_le_mul_of_nonneg_left (geom_4096_sum_le m) (by norm_num)

private lemma heavyPε_tail_meas (m : ℕ) :
    heavyPε {x : ℝ | heavyA m ≤ |x|} ≤ ((2 * heavyP m : ℝ≥0) : ℝ≥0∞) := by
  let f : ℕ → ℝ≥0 := fun l ↦ if m ≤ l then heavyP l else 0
  have hf_sum : Summable f := NNReal.summable_coe.mp (Summable.of_nonneg_of_le
    (fun l ↦ NNReal.coe_nonneg (f l))
    (fun l ↦ NNReal.coe_le_coe.mpr (by dsimp [f]; split_ifs <;> simp))
    (NNReal.summable_coe.mpr heavyP_summable))
  have htail : ∑' l : ℕ, f l ≤ 2 * heavyP m := by
    rw [← NNReal.coe_le_coe, NNReal.coe_tsum, NNReal.coe_mul, NNReal.coe_ofNat]
    have hf_real : Summable fun l : ℕ ↦ (f l : ℝ) := NNReal.summable_coe.mpr hf_sum
    rw [← hf_real.sum_add_tsum_nat_add m, Finset.sum_eq_zero (fun l hl ↦ by
      dsimp [f]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_range.mp hl).not_ge]; rfl),
      zero_add]
    have hcongr : (∑' r : ℕ, (f (r + m) : ℝ)) = ∑' r : ℕ, (heavyP (r + m) : ℝ) :=
      tsum_congr fun r ↦ by
        dsimp [f]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left m r) h]
    rw [hcongr]
    exact_mod_cast heavyP_tail_le m
  have hm_set : MeasurableSet {x : ℝ | heavyA m ≤ |x|} :=
    measurableSet_le measurable_const measurable_norm
  have hdir0 : Measure.dirac (0 : ℝ) {x : ℝ | heavyA m ≤ |x|} = 0 := by
    rw [Measure.dirac_apply' _ hm_set]; simp [(heavyA_pos m).not_ge]
  have hatom (l : ℕ) : heavyAtom l {x : ℝ | heavyA m ≤ |x|} ≤ (f l : ℝ≥0∞) := by
    by_cases hl : m ≤ l
    · rw [show f l = heavyP l from ite_eq_left_iff.mpr fun h ↦ absurd hl h]
      exact (measure_mono (Set.subset_univ _)).trans_eq (heavyAtom_univ l)
    · rw [show f l = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hl]
      have hlt : heavyA l < heavyA m := heavyA_strictMono (lt_of_not_ge hl)
      simp only [heavyAtom, add_apply, smul_apply, Measure.dirac_apply' _ hm_set,
        Set.mem_ofPred_eq, abs_neg, abs_of_pos (heavyA_pos l), hlt.not_ge,
        Set.indicator_of_notMem, not_false_eq_true, smul_zero, add_zero, ENNReal.coe_zero, le_refl]
  rw [heavyPε, add_apply, smul_apply, hdir0, smul_zero, zero_add,
    Measure.sum_apply _ hm_set]
  refine (tsum_le_tsum hatom).trans ?_
  rw [← ENNReal.coe_tsum hf_sum, ENNReal.coe_le_coe]
  exact htail

private lemma sampleGroupVarY_le_mean_sq_sub {K : ℕ} {ny : Fin K → ℕ}
    (yS : (k : Fin K) → Fin (ny k) → ℝ) (k : Fin K) (μ : ℝ) :
    sampleGroupVarY yS k ≤ (ny k : ℝ)⁻¹ * ∑ i : Fin (ny k), (yS k i - μ) ^ 2 := by
  rcases Nat.eq_zero_or_pos (ny k) with hn0 | hnk
  · simp [hn0, sampleGroupVarY_apply]
  have hn_ne : (ny k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnk.ne'
  have hsum_c : ∑ i : Fin (ny k), (yS k i - sampleGroupMeanY yS k) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sampleGroupMeanY_apply, mul_inv_cancel_left₀ hn_ne, sub_self]
  have hdiff : ∑ i : Fin (ny k), (yS k i - μ) ^ 2 =
      ∑ i : Fin (ny k), (yS k i - sampleGroupMeanY yS k) ^ 2 +
      (ny k : ℝ) * (sampleGroupMeanY yS k - μ) ^ 2 := by
    calc ∑ i : Fin (ny k), (yS k i - μ) ^ 2
        = ∑ i : Fin (ny k), ((yS k i - sampleGroupMeanY yS k) ^ 2 +
            2 * (sampleGroupMeanY yS k - μ) * (yS k i - sampleGroupMeanY yS k) +
            (sampleGroupMeanY yS k - μ) ^ 2) := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_c, mul_zero,
            add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sampleGroupVarY_eq_sq_sub, hdiff, mul_add]
  linarith [mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (ny k)))
    (mul_nonneg (Nat.cast_nonneg (ny k)) (sq_nonneg (sampleGroupMeanY yS k - μ)))]

private lemma memLp_sum_fin {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun ω ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_fin {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun ω ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fin {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_fin fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma otHeavy_subseq_tail_prob {Ωs : Type*} [MeasurableSpace Ωs] {Ps : Measure Ωs}
    [IsProbabilityMeasure Ps] {Xs : Fin 2 → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)}
    {Ys : Fin 2 → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample (twoGroupMeasure (Measure.dirac 0) heavyPε) Ps
      (twoGroupX ![0, 1]) (twoGroupY ![0, 1] 0 1) twoGroupG Xs Ys)
    {θHat : ℕ → Ωs → EuclideanSpace ℝ (Fin 3)}
    (hθHat : ∀ n, ∀ᵐ ω ∂Ps,
      IsOtEstimator (affineBox (-1) 1 0 2 (Var[id; heavyPε] / 2) (3 * Var[id; heavyPε] / 2))
        (uniformGroupWeights 2) (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω))
    {R : ℝ} (m : ℕ)
    (hR1 : R ≤ (Var[id; heavyPε] / 2) * √(heavyN m : ℝ))
    (hR2 : R ≤ (1 / 256 : ℝ) * (2 : ℝ) ^ (6 * m)) :
    (1 / 2 : ℝ≥0∞) ≤
      Ps {ω | √((heavyN m - 1 : ℕ) + 1 : ℝ) *
        (θHat (heavyN m - 1) ω (Fin.last 2) - Var[id; heavyPε]) ≤ -R} := by
  let P := twoGroupMeasure (Measure.dirac 0) heavyPε
  let μX : Fin 2 → ℝ := ![0, 1]
  let σSq := Var[id; heavyPε]
  let n := heavyN m
  have hn_pos : 0 < n := by dsimp [n, heavyN]; positivity
  have hns : (n - 1) + 1 = n := Nat.sub_add_cancel hn_pos
  have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hns
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsqrt_n : √(n : ℝ) = 8 * (2 : ℝ) ^ (8 * m) := by
    rw [show (n : ℝ) = (8 * (2 : ℝ) ^ (8 * m)) ^ 2 by
      dsimp [n, heavyN]; push_cast; rw [mul_pow, ← pow_mul]; ring_nf]
    exact Real.sqrt_sq (by positivity)
  let c : ℝ := (1 / 256 : ℝ) * (2 : ℝ) ^ (6 * m)
  have hc_pos : 0 < c := by positivity
  have hs := isTwoCohortSample_def P Ps (twoGroupX μX) (twoGroupY μX 0 1) twoGroupG Xs Ys ▸ hsamp
  have hE_law (k : Fin 2) (j : ℕ) : HasLaw (fun ω ↦ Ys k j ω - μX k) heavyPε Ps := by
    have hm_sub : Measurable (fun y : ℝ ↦ y - μX k) := measurable_id.sub_const _
    refine ⟨hm_sub.comp (hs.2.1 k j) |>.aemeasurable, ?_⟩
    change Ps.map ((fun y : ℝ ↦ y - μX k) ∘ Ys k j) = heavyPε
    rw [← Measure.map_map hm_sub (hs.2.1 k j), (hs.2.2.2.2.2.2.2.2 k j).map_eq,
      twoGroup_cond_map_Y_dirac_zero (Pε := heavyPε) μX 0 1 k,
      Measure.map_map hm_sub (by fun_prop)]
    have hfn : ((fun y : ℝ ↦ y - μX k) ∘ fun e ↦ (0 + 1 * μX k) + e) = id :=
      funext fun e ↦ by simp
    rw [hfn, Measure.map_id]
  let W : Fin 2 → Fin n → Ωs → ℝ := fun k j ω ↦ truncSq m (Ys k j.1 ω - μX k)
  let Z : Fin 2 → Ωs → ℝ := fun k ω ↦ (√(n : ℝ))⁻¹ * ∑ j : Fin n, W k j ω
  have hW_m (k : Fin 2) (j : Fin n) : Measurable (W k j) :=
    (measurable_truncSq m).comp ((hs.2.1 k j.1).sub_const _)
  have hW_Lp (k : Fin 2) (j : Fin n) : MemLp (W k j) 2 Ps :=
    MemLp.of_bound (hW_m k j).aestronglyMeasurable (heavyA m ^ 2) (Eventually.of_forall fun ω ↦ by
      dsimp [W, truncSq]; split_ifs with h
      · rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (by rw [abs_of_pos (heavyA_pos m)]; exact h.le)
      · simp [sq_nonneg])
  have hW_int (k : Fin 2) (j : Fin n) : ∫ ω, W k j ω ∂Ps = ∫ x, truncSq m x ∂heavyPε := by
    change ∫ ω, truncSq m (Ys k j.1 ω - μX k) ∂Ps = _
    rw [← integral_map (hE_law k j.1).aemeasurable (measurable_truncSq m).aestronglyMeasurable,
      (hE_law k j.1).map_eq]
  have hW_var (k : Fin 2) (j : Fin n) :
      Var[W k j; Ps] ≤ (1 / 1024 : ℝ) * ((4096 : ℝ) ^ m / 4095) := by
    have hv : Var[W k j; Ps] ≤ ∫ ω, W k j ω ^ 2 ∂Ps := by
      rw [variance_eq_sub (hW_Lp k j), show ∫ x, (W k j ^ 2) x ∂Ps = ∫ ω, W k j ω ^ 2 ∂Ps from rfl]
      linarith [sq_nonneg (∫ ω, W k j ω ∂Ps)]
    have hsq : ∫ ω, W k j ω ^ 2 ∂Ps = ∫ x, truncSq m x ^ 2 ∂heavyPε := by
      change ∫ ω, (truncSq m (Ys k j.1 ω - μX k)) ^ 2 ∂Ps = _
      rw [← integral_map (hE_law k j.1).aemeasurable
        ((measurable_truncSq m).pow_const 2).aestronglyMeasurable, (hE_law k j.1).map_eq]
    exact hv.trans (hsq ▸ truncSq_sq_integral_le m)
  have hZ_Lp (k : Fin 2) : MemLp (Z k) 2 Ps :=
    (memLp_sum_fin fun j _ ↦ hW_Lp k j).const_mul _
  have hZ_mean (k : Fin 2) : Ps[Z k] = √(n : ℝ) * ∫ x, truncSq m x ∂heavyPε := by
    change ∫ ω, (√(n : ℝ))⁻¹ * ∑ j : Fin n, W k j ω ∂Ps = _
    rw [integral_const_mul, integral_sum_fin fun j _ ↦ (hW_Lp k j).integrable one_le_two]
    simp_rw [hW_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, show (√(n : ℝ))⁻¹ * (n : ℝ) = √(n : ℝ) by
      rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hnR_pos).ne',
        Real.mul_self_sqrt hnR_pos.le]]
  have hZ_var (k : Fin 2) :
      Var[Z k; Ps] ≤ (1 / 1024 : ℝ) * ((4096 : ℝ) ^ m / 4095) := by
    have hind : Pairwise fun j₁ j₂ : Fin n ↦ IndepFun (W k j₁) (W k j₂) Ps := fun j₁ j₂ hne ↦
      ((hs.2.2.2.2.2.2.1 k).indepFun (Fin.val_injective.ne hne)).comp
        ((measurable_truncSq m).comp (measurable_id.sub_const _))
        ((measurable_truncSq m).comp (measurable_id.sub_const _))
    have hsum_v : Var[fun ω ↦ ∑ j : Fin n, W k j ω; Ps] = ∑ j : Fin n, Var[W k j; Ps] := by
      rw [variance_fun_sum (fun j ↦ hW_Lp k j)]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ (hind hne.symm).covariance_eq_zero
        (hW_Lp k j₁) (hW_Lp k j₂)) (fun hmem ↦ (hmem (Finset.mem_univ j₁)).elim),
        covariance_self (hW_Lp k j₁).aemeasurable]
    have hmul_v : Var[Z k; Ps] = (n : ℝ)⁻¹ * Var[fun ω ↦ ∑ j : Fin n, W k j ω; Ps] := by
      rw [show Z k = fun ω ↦ (√(n : ℝ))⁻¹ * ∑ j : Fin n, W k j ω from rfl,
        variance_const_mul, inv_pow, Real.sq_sqrt hnR_pos.le]
    rw [hmul_v, hsum_v]
    calc (n : ℝ)⁻¹ * ∑ j : Fin n, Var[W k j; Ps]
        ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, (1 / 1024 : ℝ) * ((4096 : ℝ) ^ m / 4095) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hW_var k j) (by positivity)
      _ = (1 / 1024 : ℝ) * ((4096 : ℝ) ^ m / 4095) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hnR_pos.ne', one_mul]
  let A_ev : Set Ωs := {ω | sampleGroupMeanX (prefixX Xs (fun _ ↦ n) ω) =
    (fun k ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k) ∧
    sampleGroupCovX (prefixX Xs (fun _ ↦ n) ω) = 0 ∧
    IsOtEstimator (affineBox (-1) 1 0 2 (σSq / 2) (3 * σSq / 2)) (uniformGroupWeights 2)
      (prefixX Xs (fun _ ↦ n) ω) (prefixY Ys (fun _ ↦ n) ω) (θHat (n - 1) ω)}
  let Bad : Set Ωs := ⋃ (k : Fin 2) (j : Fin n), {ω | heavyA m ≤ |Ys k j.1 ω - μX k|}
  let C_ev (k : Fin 2) : Set Ωs := {ω | c ≤ |Z k ω - Ps[Z k]|}
  have hA_ae : ∀ᵐ ω ∂Ps, ω ∈ A_ev := by
    have hfn : (fun _ : Fin 2 ↦ (n - 1) + 1) = fun _ ↦ n := funext fun _ ↦ hns
    have hθ' : ∀ᵐ ω ∂Ps, IsOtEstimator (affineBox (-1) 1 0 2 (σSq / 2) (3 * σSq / 2))
        (uniformGroupWeights 2) (prefixX Xs (fun _ ↦ n) ω) (prefixY Ys (fun _ ↦ n) ω)
        (θHat (n - 1) ω) :=
      (hθHat (n - 1)).mono fun ω h ↦ by rwa [hfn] at h
    filter_upwards [ae_sampleGroupMeanX_and_covX_dirac_zero μX hsamp, hθ'] with ω hXc hEst
    exact ⟨(hXc (fun _ ↦ n) fun _ ↦ hn_pos).1, (hXc (fun _ ↦ n) fun _ ↦ hn_pos).2, hEst⟩
  have hA_compl : Ps A_evᶜ = 0 := ae_iff.mp hA_ae
  have hBad_le : Ps Bad ≤ (1 / 4 : ℝ≥0∞) := by
    have hBad_eq : Bad = ⋃ k ∈ (Finset.univ : Finset (Fin 2)),
        ⋃ j ∈ (Finset.univ : Finset (Fin n)), {ω | heavyA m ≤ |Ys k j.1 ω - μX k|} := by
      ext ω; simp [Bad]
    rw [hBad_eq]
    refine (measure_biUnion_finset_le Finset.univ _).trans ?_
    calc ∑ k : Fin 2, Ps (⋃ j ∈ (Finset.univ : Finset (Fin n)),
            {ω | heavyA m ≤ |Ys k j.1 ω - μX k|})
        ≤ ∑ k : Fin 2, ∑ j : Fin n, Ps {ω | heavyA m ≤ |Ys k j.1 ω - μX k|} :=
          Finset.sum_le_sum fun k _ ↦ measure_biUnion_finset_le Finset.univ _
      _ ≤ ∑ _k : Fin 2, ∑ _j : Fin n, ((2 * heavyP m : ℝ≥0) : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hpre : {ω | heavyA m ≤ |Ys k j.1 ω - μX k|} =
              (fun ω ↦ Ys k j.1 ω - μX k) ⁻¹' {x : ℝ | heavyA m ≤ |x|} := rfl
          rw [hpre, ← Measure.map_apply_of_aemeasurable (hE_law k j.1).aemeasurable
            (measurableSet_le measurable_const continuous_abs.measurable), (hE_law k j.1).map_eq]
          exact heavyPε_tail_meas m
      _ = ((4 * n * heavyP m : ℝ≥0) : ℝ≥0∞) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.coe_natCast, ← ENNReal.coe_mul]
          congr 1; ring
      _ = (1 / 4 : ℝ≥0∞) := by
          have hnn : (4 * (n : ℝ≥0) * heavyP m : ℝ≥0) = (1 / 4 : ℝ≥0) := by
            rw [← NNReal.coe_inj]; dsimp [n, heavyN]; push_cast; rw [heavyP_coe]; field_simp; ring
          rw [hnn]; norm_num
  have hC_le (k : Fin 2) : Ps (C_ev k) ≤ (1 / 8 : ℝ≥0∞) := by
    refine (meas_ge_le_variance_div_sq (hZ_Lp k) hc_pos).trans ?_
    have hc2 : c ^ 2 = (1 / 65536 : ℝ) * (4096 : ℝ) ^ m := by
      dsimp [c]; rw [mul_pow, ← pow_mul, show (6 * m) * 2 = 12 * m by omega, pow_mul]
      norm_num
    have hne : (4096 : ℝ) ^ m ≠ 0 := by positivity
    have hdiv : Var[Z k; Ps] / c ^ 2 ≤ 1 / 8 := by
      calc Var[Z k; Ps] / c ^ 2
          ≤ ((1 / 1024 : ℝ) * ((4096 : ℝ) ^ m / 4095)) / ((1 / 65536 : ℝ) * (4096 : ℝ) ^ m) :=
            hc2 ▸ div_le_div_of_nonneg_right (hZ_var k) (sq_nonneg c)
        _ = 64 / 4095 := by field_simp [hne]; norm_num
        _ ≤ 1 / 8 := by norm_num
    refine (ENNReal.ofReal_le_ofReal hdiv).trans_eq ?_
    rw [show (1 / 8 : ℝ) = ((1 / 8 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]; norm_num
  let Good : Set Ωs := A_ev ∩ Badᶜ ∩ (C_ev 0)ᶜ ∩ (C_ev 1)ᶜ
  have hGood_ge : (1 / 2 : ℝ≥0∞) ≤ Ps Good := by
    have hcompl : Goodᶜ = A_evᶜ ∪ Bad ∪ C_ev 0 ∪ C_ev 1 := by
      ext ω; simp only [Good, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, not_and,
        not_not]; tauto
    have hsum12 : (1 / 4 : ℝ≥0∞) + 1 / 8 + 1 / 8 = 1 / 2 := by
      rw [show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num,
        show (1 / 8 : ℝ≥0∞) = ((1 / 8 : ℝ≥0) : ℝ≥0∞) by norm_num,
        show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num,
        ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_inj]
      norm_num
    have hcompl_le : Ps Goodᶜ ≤ (1 / 2 : ℝ≥0∞) := by
      rw [hcompl]
      exact ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add hA_compl.le hBad_le))
          (hC_le 0))) (hC_le 1))).trans_eq (by rw [zero_add, hsum12])
    have huniv : (1 : ℝ≥0∞) ≤ Ps Good + Ps Goodᶜ := by
      rw [← measure_univ (μ := Ps), ← Set.union_compl_self Good]; exact measure_union_le _ _
    have hnot : ¬ Ps Good < (1 / 2 : ℝ≥0∞) := fun hlt ↦ by
      have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
      have hlt1 : Ps Good + Ps Goodᶜ < 1 :=
        (ENNReal.add_lt_add_of_lt_of_le (by norm_num) hlt hcompl_le).trans_eq hhalf
      exact not_lt_of_ge huniv hlt1
    exact not_lt.mp hnot
  refine hGood_ge.trans (measure_mono fun ω ⟨⟨⟨hA, hBad⟩, hC0⟩, hC1⟩ ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  have hEst := (affineBox_ot_properties (by norm_num) (by norm_num)
    (half_pos (lt_of_lt_of_le (by norm_num) heavyPε_var_bounds.1)).le
    (by linarith [heavyPε_var_bounds.1]) hA.1 hA.2.1).2 (θHat (n - 1) ω) hA.2.2
  have hBad' (k : Fin 2) (j : Fin n) : |Ys k j.1 ω - μX k| < heavyA m := by
    by_contra hge; exact hBad (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, not_lt.mp hge⟩⟩)
  have hSk (k : Fin 2) :
      √(n : ℝ) * (sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) k ^ 2 - σSq) ≤ -c := by
    have hvar_sq : sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) k ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ j : Fin n, W k j ω := by
      rw [sampleGroupStdY_apply, Real.sq_sqrt (sampleGroupVarY_nonneg _ _)]
      refine (sampleGroupVarY_le_mean_sq_sub (prefixY Ys (fun _ ↦ n) ω) k (μX k)).trans_eq ?_
      exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ by
        simp [W, truncSq, hBad' k j, prefixY_apply])
    have hmul_sum : √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, W k j ω) = Z k ω := by
      have hsqrt_inv : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
        rw [← div_eq_mul_inv, div_eq_iff hnR_pos.ne', inv_mul_eq_div,
          eq_div_iff (Real.sqrt_pos.mpr hnR_pos).ne', Real.mul_self_sqrt hnR_pos.le]
      dsimp [Z]; rw [← mul_assoc, hsqrt_inv]
    have hbias : 2 * c ≤ √(n : ℝ) * (σSq - ∫ x, truncSq m x ∂heavyPε) := by
      have hdiff_ge : (heavyP m : ℝ) * heavyA m ^ 2 ≤ σSq - ∫ x, truncSq m x ∂heavyPε := by
        rw [show σSq = Var[id; heavyPε] from rfl, heavyPε_var_eq, truncSq_integral]
        have hle :=
          heavyP_mul_sq_summable.sum_le_tsum (Finset.range (m + 1)) fun _ _ ↦ by positivity
        rw [Finset.sum_range_succ] at hle; linarith
      have hprod : √(n : ℝ) * ((heavyP m : ℝ) * heavyA m ^ 2) = 2 * c := by
        rw [hsqrt_n, heavyP_mul_sq_eq]; dsimp [c]
        rw [show (1 / 4 : ℝ) ^ m = ((2 : ℝ) ^ (2 * m))⁻¹ by
            rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, inv_pow, ← pow_mul],
          show (2 : ℝ) ^ (8 * m) = (2 : ℝ) ^ (6 * m) * (2 : ℝ) ^ (2 * m) by
            rw [← pow_add]; congr 1; omega]
        field_simp; norm_num
      linarith [mul_le_mul_of_nonneg_left hdiff_ge (Real.sqrt_nonneg (n : ℝ))]
    have hZk : Z k ω - Ps[Z k] < c := by
      fin_cases k
      · simpa using (abs_lt.mp (not_le.mp (by simpa [C_ev] using hC0))).2
      · simpa using (abs_lt.mp (not_le.mp (by simpa [C_ev] using hC1))).2
    have hsub : √(n : ℝ) * (sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) k ^ 2 - σSq) ≤
        (Z k ω - Ps[Z k]) - √(n : ℝ) * (σSq - ∫ x, truncSq m x ∂heavyPε) := by
      calc √(n : ℝ) * (sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) k ^ 2 - σSq)
          ≤ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, W k j ω - σSq) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hvar_sq σSq) (Real.sqrt_nonneg _)
        _ = Z k ω - √(n : ℝ) * σSq := by rw [mul_sub, hmul_sum]
        _ = (Z k ω - Ps[Z k]) - √(n : ℝ) * (σSq - ∫ x, truncSq m x ∂heavyPε) := by
            rw [hZ_mean]; ring
    linarith
  have hmean_sq : ((sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 0 +
      sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 1) / 2) ^ 2 ≤
      (sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 0 ^ 2 +
        sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 1 ^ 2) / 2 := by
    nlinarith [sq_nonneg (sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 0 -
      sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 1)]
  have hleft_le : √(n : ℝ) * (((sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 0 +
      sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 1) / 2) ^ 2 - σSq) ≤ -R := by
    have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hmean_sq σSq) (Real.sqrt_nonneg (n : ℝ))
    have h2 : √(n : ℝ) * ((sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 0 ^ 2 +
        sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 1 ^ 2) / 2 - σSq) =
        (√(n : ℝ) * (sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 0 ^ 2 - σSq) +
          √(n : ℝ) * (sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 1 ^ 2 - σSq)) / 2 := by ring
    have hcR : R ≤ c := hR2
    linarith [h1, h2, hSk 0, hSk 1, hcR]
  rw [hn_cast, show (Fin.last 2 : Fin 3) = Fin.last 2 from rfl, hEst]
  have hmax_le : max (σSq / 2) (min (3 * σSq / 2) (((sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 0 +
      sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 1) / 2) ^ 2)) ≤
      max (σSq / 2) (((sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 0 +
        sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 1) / 2) ^ 2) :=
    max_le_max_left _ (min_le_right _ _)
  have hmul_max : √(n : ℝ) * (max (σSq / 2) (min (3 * σSq / 2)
      (((sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 0 +
        sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 1) / 2) ^ 2)) - σSq) ≤
      max (-(σSq / 2) * √(n : ℝ)) (√(n : ℝ) * (((sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 0 +
        sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 1) / 2) ^ 2 - σSq)) := by
    rcases le_total (σSq / 2) (((sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 0 +
        sampleGroupStdY (prefixY Ys (fun _ ↦ n) ω) 1) / 2) ^ 2) with hle | hle
    · refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hmax_le _)
        (Real.sqrt_nonneg _)) ?_
      rw [max_eq_right hle]; exact le_max_right _ _
    · refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hmax_le _)
        (Real.sqrt_nonneg _)) ?_
      rw [max_eq_left hle, show √(n : ℝ) * (σSq / 2 - σSq) = -(σSq / 2) * √(n : ℝ) by ring]
      exact le_max_left _ _
  exact hmul_max.trans (max_le (by linarith) hleft_le)

/-- **Missing fourth-moment counterexample to `\label{prop:ot_asympt_norm}`**:
for a two-group model with `PX = Measure.dirac 0`, `μX = ![0, 1]`, `β = (0, 1)`, symmetric
discrete heavy-tailed noise `heavyPε` (`MemLp id 2 heavyPε`, `0 < Var[id; heavyPε]`,
`¬ MemLp id 4 heavyPε`), and compact parameter box `Θ` containing `θ₀` in its interior, all
second-moment, rank, compactness, non-zero, interiority, and two-cohort sampling hypotheses hold,
yet `¬ MemLp Y 4 P`, and no optimal-transport minimizer converges in distribution at rate `√n`. -/
theorem exists_ot_asympt_norm_missing_Y_fourth_moment_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ωs : Type) (_ : MeasurableSpace Ωs) (Ps : Measure Ωs) (_ : IsProbabilityMeasure Ps)
      (X : Ω → EuclideanSpace ℝ (Fin 1)) (Y : Ω → ℝ) (G : Ω → Fin 2) (ε : Ω → ℝ)
      (β : EuclideanSpace ℝ (Fin 2)) (π : Fin 2 → ℝ)
      (Xs : Fin 2 → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)) (Ys : Fin 2 → ℕ → Ωs → ℝ)
      (Θ : Set (EuclideanSpace ℝ (Fin 3))),
      IsGroupedLinearModel P X Y G ε β ∧
      MemLp X 4 P ∧ MemLp Y 2 P ∧ ¬ MemLp Y 4 P ∧ 0 < Var[ε; P] ∧
      HasFullDesignRank (condMeanX P X G) ∧
      IsProbabilityWeights π ∧ (∀ k : Fin 2, 0 < π k) ∧
      IsCompact Θ ∧ (interior Θ).Nonempty ∧ 0 ∉ Θ ∧ Θ ⊆ {θ | 0 ≤ paramSigmaSq θ} ∧
      joinParam β (Var[ε; P]) ∈ interior Θ ∧
      IsTwoCohortSample P Ps X Y G Xs Ys ∧
      (∃ θHat : ℕ → Ωs → EuclideanSpace ℝ (Fin 3),
        (∀ n, Measurable (θHat n)) ∧
        ∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
          (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω)) ∧
      ∀ θHat : ℕ → Ωs → EuclideanSpace ℝ (Fin 3),
        (∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
          (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω)) →
        ¬ ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
            (_ : IsProbabilityMeasure P') (Z : Ω' → EuclideanSpace ℝ (Fin 3)),
            TendstoInDistribution
              (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) • (θHat n ω - joinParam β (Var[ε; P])))
              atTop Z (fun _ ↦ Ps) P' := by
  let μX : Fin 2 → ℝ := ![0, 1]
  let P := twoGroupMeasure (Measure.dirac 0) heavyPε
  let X := twoGroupX μX; let Y := twoGroupY μX 0 1; let β := joinBeta 0 (WithLp.toLp 2 ![1])
  let π : Fin 2 → ℝ := uniformGroupWeights 2
  let σSq := Var[id; heavyPε]
  let Θ : Set (EuclideanSpace ℝ (Fin 3)) := affineBox (-1) 1 0 2 (σSq / 2) (3 * σSq / 2)
  have hσ_pos : 0 < σSq := lt_of_lt_of_le (by norm_num) heavyPε_var_bounds.1
  obtain ⟨hmodel, hX2, hY2, hvar_eq, _, hRank, _, _, _⟩ := twoGroup_dirac_setup μX
    (by simp [μX]) 0 1 le_rfl heavyPε_memLp_two heavyPε_mean_zero
  have hvar : Var[twoGroupEps; P] = σSq := hvar_eq
  have hπ := uniformGroupWeights_two_isProb
  have hY4_not : ¬ MemLp Y 4 P := fun hY4 ↦ by
    have hY4_cond : MemLp Y 4 (P[|twoGroupG ⁻¹' {0}]) := by
      have hne : P (twoGroupG ⁻¹' {0}) ≠ 0 := by
        rw [show P = twoGroupMeasure _ _ from rfl, twoGroupMeasure_group_eq]; norm_num
      exact (hY4.restrict (twoGroupG ⁻¹' {0})).smul_measure (ENNReal.inv_ne_top.mpr hne)
    have hmap0 : (P[|twoGroupG ⁻¹' {0}]).map Y = heavyPε := by
      simpa [P, Y, μX] using twoGroup_cond_map_Y_dirac_zero (Pε := heavyPε) μX 0 1 0
    have hLp_map : MemLp (id : ℝ → ℝ) 4 ((P[|twoGroupG ⁻¹' {0}]).map Y) :=
      (memLp_map_measure_iff aestronglyMeasurable_id
        (measurable_twoGroupY μX 0 1).aemeasurable).mpr hY4_cond
    rw [hmap0] at hLp_map
    exact heavyPε_not_memLp_four hLp_map
  let θ₀ := joinParam β (Var[twoGroupEps; P])
  have hθ₀_0 : θ₀ 0 = 0 := by
    change joinParam β (Var[twoGroupEps; P]) (0 : Fin 2).castSucc = 0
    rw [joinParam_castSucc, joinBeta_zero]
  have hθ₀_1 : θ₀ 1 = 1 := by
    change joinParam β (Var[twoGroupEps; P]) (1 : Fin 2).castSucc = 1
    rw [joinParam_castSucc, show (1 : Fin 2) = (0 : Fin 1).succ from rfl, joinBeta_succ]; rfl
  have hθ₀_2 : θ₀ (Fin.last 2) = σSq := by
    change joinParam β (Var[twoGroupEps; P]) (Fin.last 2) = σSq; rw [joinParam_last, hvar]
  have hθ₀_int : θ₀ ∈ interior Θ := mem_interior_affineBox (by rw [hθ₀_0]; norm_num)
    (by rw [hθ₀_0, hθ₀_1]; norm_num) (by rw [hθ₀_2]; exact ⟨by linarith, by linarith⟩)
  obtain ⟨Ωs, mΩs, Ps, Xs, Ys, hPs_prob, hsamp⟩ :=
    exists_isTwoCohortSample P X Y twoGroupG twoGroupEps β hmodel
  have hs := isTwoCohortSample_def P Ps X Y twoGroupG Xs Ys ▸ hsamp
  refine ⟨(Fin 2 × ℝ) × ℝ, inferInstance, P, inferInstance, Ωs, mΩs, Ps, hPs_prob,
    X, Y, twoGroupG, twoGroupEps, β, π, Xs, Ys, Θ, hmodel,
    memLp_twoGroupX μX (MemLp.of_bound aestronglyMeasurable_id 0 (by rw [ae_iff]; simp)),
    hY2, hY4_not, hvar ▸ hσ_pos, hRank,
    hπ, (isProbabilityWeights_iff.mp hπ).1, isCompact_affineBox _ _ _ _ _ _, ⟨θ₀, hθ₀_int⟩,
    fun h ↦ by
      have h' := (mem_affineBox_iff.mp h).2.2.1; simp at h'; linarith [hσ_pos],
    fun θ h ↦ by
      rw [Set.mem_ofPred_eq, paramSigmaSq_apply]; linarith [(mem_affineBox_iff.mp h).2.2.1],
    hθ₀_int, hsamp, ⟨fun n ω ↦ affineBoxOpt (-1) 1 0 2 (σSq / 2) (3 * σSq / 2)
      (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω))
      (sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω)),
      fun n ↦ measurable_affineBoxOpt _ _ _ _ _ _ hs.2.1 _, fun n ↦ by
        filter_upwards [ae_sampleGroupMeanX_and_covX_dirac_zero μX hsamp] with ω hX_c
        obtain ⟨hmX, hGx⟩ := hX_c (fun _ ↦ n + 1) fun _ ↦ Nat.succ_pos n
        exact (affineBox_ot_properties (by norm_num) (by norm_num) (by linarith) (by linarith)
          hmX hGx).1⟩, ?_⟩
  rintro θHat hθHat ⟨Ω', mΩ', P', hP', Z, hlim⟩
  let T : ℕ → Ωs → ℝ := fun n ω ↦ √((n : ℝ) + 1) * (θHat n ω (Fin.last 2) - σSq)
  have hT_lim : TendstoInDistribution T atTop (fun ω' ↦ Z ω' (Fin.last 2)) (fun _ ↦ Ps) P' := by
    have hp := hlim.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin 3) ↦ z (Fin.last 2))
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 2)).continuous
    rwa [show (fun (n : ℕ) ↦ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z (Fin.last 2)) ∘ fun ω ↦
        √((n : ℝ) + 1) • (θHat n ω - θ₀)) = T from funext fun n ↦ funext fun ω ↦ by
      change √((n : ℝ) + 1) * (θHat n ω (Fin.last 2) - θ₀ (Fin.last 2)) = T n ω; rw [hθ₀_2]] at hp
  have hT_pm : Tendsto (fun n ↦ @Measure.toProbabilityMeasure ℝ _ (Ps.map (T n))
      ((Measure.isProbabilityMeasure_map_iff (hT_lim.forall_aemeasurable n)).mpr inferInstance))
      atTop (𝓝 (P'.map (fun ω' ↦ Z ω' (Fin.last 2))).toProbabilityMeasure) := hT_lim.tendsto
  obtain ⟨R, hR⟩ := ((tendsto_cdf_atBot (P'.map (fun ω' ↦ Z ω' (Fin.last 2)))).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).exists
  let R₀ := max 1 (-R)
  have hR₀_ge : -R ≤ R₀ := le_max_right _ _
  have hcdf_lt : (P'.map (fun ω' ↦ Z ω' (Fin.last 2))) (Set.Iic (-R₀)) < (1 / 2 : ℝ≥0∞) := by
    rw [← ofReal_cdf]
    have hcdf_mono : cdf (P'.map (fun ω' ↦ Z ω' (Fin.last 2))) (-R₀) ≤
        cdf (P'.map (fun ω' ↦ Z ω' (Fin.last 2))) R := monotone_cdf _ (by linarith)
    refine (ENNReal.ofReal_le_ofReal (hcdf_mono.trans hR.le)).trans_lt ?_
    rw [show (1 / 8 : ℝ) = ((1 / 8 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]; norm_num
  have hclosed := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hT_pm
    (isClosed_Iic (a := -R₀))
  have hfreq : ∃ᶠ n in atTop, (1 / 2 : ℝ≥0∞) ≤ Ps.map (T n) (Set.Iic (-R₀)) := by
    rw [frequently_atTop]
    intro N
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (2 * R₀ / σSq) (256 * R₀))
    let m := max N M₀
    refine ⟨heavyN m - 1, ?_, ?_⟩
    · have hm_lt : m < 2 ^ (16 * m) :=
        (Nat.lt_pow_self (a := 2) (n := m) one_lt_two).trans_le
          (Nat.pow_le_pow_right two_pos (by omega))
      dsimp [heavyN]; have := Nat.one_le_two_pow (n := 16 * m); omega
    · rw [Measure.map_apply_of_aemeasurable (hT_lim.forall_aemeasurable _) measurableSet_Iic]
      have hm_le_pow6 : (m : ℝ) ≤ (2 : ℝ) ^ (6 * m) := by
        exact_mod_cast (Nat.lt_pow_self (a := 2) (n := m) one_lt_two).le.trans
          (Nat.pow_le_pow_right two_pos (by omega))
      have hsqrt_ge : (m : ℝ) ≤ √(heavyN m : ℝ) := by
        rw [show √(heavyN m : ℝ) = 8 * (2 : ℝ) ^ (8 * m) by
          rw [show (heavyN m : ℝ) = (8 * (2 : ℝ) ^ (8 * m)) ^ 2 by
            dsimp [heavyN]; push_cast; rw [mul_pow, ← pow_mul]; ring_nf]
          exact Real.sqrt_sq (by positivity)]
        have h1 : (2 : ℝ) ^ (6 * m) ≤ (2 : ℝ) ^ (8 * m) :=
          pow_le_pow_right₀ one_le_two (by omega)
        linarith [hm_le_pow6, show (0 : ℝ) ≤ (2 : ℝ) ^ (8 * m) by positivity]
      have hm_ge : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right N M₀
      have hR1 : R₀ ≤ (σSq / 2) * √(heavyN m : ℝ) := by
        have h := (le_max_left (2 * R₀ / σSq) (256 * R₀)).trans_lt hM₀
        have hlt : 2 * R₀ / σSq < √(heavyN m : ℝ) := h.trans_le (hm_ge.trans hsqrt_ge)
        rw [div_lt_iff₀ hσ_pos] at hlt; linarith
      have hR2 : R₀ ≤ (1 / 256 : ℝ) * (2 : ℝ) ^ (6 * m) := by
        have h := (le_max_right (2 * R₀ / σSq) (256 * R₀)).trans_lt hM₀
        linarith [h.trans_le (hm_ge.trans hm_le_pow6)]
      exact otHeavy_subseq_tail_prob hsamp hθHat m hR1 hR2
  exact not_lt_of_ge ((le_limsup_of_frequently_le hfreq).trans hclosed) hcdf_lt

end OTMissingFourthMomentCounterexample

end Papers.arxiv_2403_00140
