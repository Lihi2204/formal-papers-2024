module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Kager, Ronald Meester, "On the
   relation between likelihood ratios and p-values for testing success probabilities of
   Bernoulli trials", arXiv:2408.12905, https://arxiv.org/abs/2408.12905. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GeneralizedMarcumQ
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.OptimalStopping.BrownianOptionalSampling
public import Papers.arxiv_2408_12905.WienerWitness

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.BrownianMotion.NormalizedIncrements
import TauCeti.Probability.Process.HittingTime

/-!
# Brownian Optional Stopping on Square-Root Boundaries and Shepp's Moment Formula

Sections 2.4 and 3.4 of Wouter Kager and Ronald Meester (`arXiv:2408.12905v2`) for
$T = \inf\{t \ge m : |W_t| \ge c\sqrt{t}\}$.

## Main declarations

* `sqrtBoundaryStoppingTime`, `sqrtBoundaryStoppingTime_def`, `le_sqrtBoundaryStoppingTime`,
  `isStoppingTime_sqrtBoundaryStoppingTime`, `sqrtBoundaryStoppingTime_eq_of_ge`,
  `abs_eval_untopD_sqrtBoundaryStoppingTime_eq`, `abs_eval_le_of_le_sqrtBoundaryStoppingTime`,
  `ae_sqrtBoundaryStoppingTime_lt_top`, `rpow_neg_mul_kummerM_eq_integral`,
  `setIntegral_Ioo_kummerM_mul_gaussianPDFReal`, `integral_rpow_sqrtBoundaryStoppingTime`,
  `integral_rpow_sqrtBoundaryStoppingTime_zero_start`,
  `integral_rpow_neg_half_sqrtBoundaryStoppingTime`,
  `stoppingLRApprox`, `stoppingLRApprox_def`, `stoppingLR_lt_stoppingLRApprox`,
  `stoppingLR_gt_lower_bound`, `tendsto_stoppingLR_div_stoppingLRApprox`, `kummerM_neg_one_half`,
  `strictAntiOn_kummerM_neg_half`, `existsUnique_root_kummerM_neg_half`,
  `not_integrable_sqrtBoundaryStoppingTime_of_one_le`,
  `lintegral_sqrtBoundaryStoppingTime_eq_top_of_one_le`,
  `integrable_sqrtBoundaryStoppingTime_iff_lt_one`,
  `integral_sqrtBoundaryStoppingTime_of_lt_one`,
  `integral_rpow_neg_half_sqrtBoundaryStoppingTime_gluedWienerProcess`.

## Source correspondence

`LRvsPvalR2.tex` (`arXiv:2408.12905v2`): `\label{s: stopping}`,
`\eqref{E(LR) stopping}`, `\eqref{Shepp}`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2408_12905

/-! ### 1. Canonical Brownian Square-Root Stopping Time -/

section SqrtBoundaryStoppingTime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- First hitting time after `m` of the two-sided square-root boundary `|W_t| ≥ c √t`. -/
def sqrtBoundaryStoppingTime (W : ℝ≥0 → Ω → ℝ) (m : ℝ≥0) (c : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  hittingAfter (fun t ω ↦ |W t ω| - c * Real.sqrt (t : ℝ)) (Set.Ici (0 : ℝ)) m ω

/-- Definitional unfolding of `sqrtBoundaryStoppingTime`. -/
theorem sqrtBoundaryStoppingTime_def (W : ℝ≥0 → Ω → ℝ) (m : ℝ≥0) (c : ℝ) (ω : Ω) :
    sqrtBoundaryStoppingTime W m c ω =
      hittingAfter (fun t ω ↦ |W t ω| - c * Real.sqrt (t : ℝ)) (Set.Ici (0 : ℝ)) m ω := by rfl

/-- The square-root stopping time is always at least `m`. -/
theorem le_sqrtBoundaryStoppingTime (W : ℝ≥0 → Ω → ℝ) (m : ℝ≥0) (c : ℝ) (ω : Ω) :
    (m : WithTop ℝ≥0) ≤ sqrtBoundaryStoppingTime W m c ω := le_hittingAfter ω

/-- Adaptedness and path continuity imply `sqrtBoundaryStoppingTime W m c` is a stopping time. -/
theorem isStoppingTime_sqrtBoundaryStoppingTime (hadapt : Adapted ℱ W)
    (hcont : ∀ ω, Continuous (W · ω)) (m : ℝ≥0) (c : ℝ) :
    IsStoppingTime ℱ (sqrtBoundaryStoppingTime W m c) :=
  (show Adapted ℱ (fun t ω ↦ |W t ω| - c * Real.sqrt (t : ℝ)) from fun t ↦
    (continuous_abs.measurable.comp (hadapt t)).sub measurable_const
  ).isStoppingTime_hittingAfter_of_isClosed (fun ω ↦ by fun_prop) isClosed_Ici m

/-- When `|W m ω| ≥ c √m`, we have `sqrtBoundaryStoppingTime W m c ω = m`. -/
theorem sqrtBoundaryStoppingTime_eq_of_ge {m : ℝ≥0} {c : ℝ} {ω : Ω}
    (hge : c * Real.sqrt (m : ℝ) ≤ |W m ω|) :
    sqrtBoundaryStoppingTime W m c ω = (m : WithTop ℝ≥0) :=
  le_antisymm (hittingAfter_le_of_mem le_rfl (Set.mem_Ici.mpr (sub_nonneg.mpr hge)))
    (le_sqrtBoundaryStoppingTime W m c ω)

private lemma abs_eval_lt_of_lt_sqrtBoundaryStoppingTime {m t : ℝ≥0} {c : ℝ} {ω : Ω}
    (hmt : m ≤ t) (ht : (t : WithTop ℝ≥0) < sqrtBoundaryStoppingTime W m c ω) :
    |W t ω| < c * Real.sqrt (t : ℝ) := by
  by_contra hge
  have hle : sqrtBoundaryStoppingTime W m c ω ≤ (t : WithTop ℝ≥0) :=
    hittingAfter_le_of_mem hmt (Set.mem_Ici.mpr (sub_nonneg.mpr (not_lt.mp hge)))
  exact not_lt_of_ge hle ht

/-- A continuous path starting strictly inside the boundary hits at finite `T ω` with equality. -/
theorem abs_eval_untopD_sqrtBoundaryStoppingTime_eq {m : ℝ≥0} {c : ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (hlt : |W m ω| < c * Real.sqrt (m : ℝ))
    (hfin : sqrtBoundaryStoppingTime W m c ω < ⊤) :
    |W ((sqrtBoundaryStoppingTime W m c ω).untopD 0) ω| =
      c * Real.sqrt (((sqrtBoundaryStoppingTime W m c ω).untopD 0 : ℝ≥0) : ℝ) := by
  set f : ℝ≥0 → ℝ := fun t ↦ |W t ω| - c * Real.sqrt (t : ℝ)
  have hfc : Continuous f := by fun_prop
  obtain ⟨u, hu_eq, hmu, hfu⟩ := isClosed_Ici.exists_hittingAfter_eq hfc hfin.ne
  change sqrtBoundaryStoppingTime W m c ω = (u : WithTop ℝ≥0) at hu_eq
  rw [hu_eq, WithTop.untopD_coe]; refine le_antisymm ?_ (sub_nonneg.mp hfu)
  by_contra hgt; push Not at hgt
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hfc) u (sub_pos.mpr hgt)
  let δ : ℝ := min (ε / 2) (((u : ℝ) - (m : ℝ)) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr
    (NNReal.coe_lt_coe.mpr (lt_of_le_of_ne hmu (by rintro rfl; linarith)))))
  have hδ_le : δ ≤ ((u : ℝ) - (m : ℝ)) / 2 := min_le_right _ _
  let v : ℝ≥0 := ((u : ℝ) - δ).toNNReal
  have hv : (v : ℝ) = (u : ℝ) - δ := Real.coe_toNNReal _ (by linarith [m.coe_nonneg])
  have hfv : 0 < f v := hball (by
    rw [Metric.mem_ball, NNReal.dist_eq, hv, show (u : ℝ) - δ - (u : ℝ) = -δ by ring, abs_neg,
      abs_of_pos hδ]; exact (min_le_left _ _).trans_lt (half_lt_self hε))
  linarith [abs_eval_lt_of_lt_sqrtBoundaryStoppingTime (m := m) (t := v)
    (NNReal.coe_le_coe.mp (by rw [hv]; linarith))
    (by rw [hu_eq]; exact WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (by rw [hv]; linarith))),
    show f v = |W v ω| - c * Real.sqrt (v : ℝ) from rfl]

/-- For a continuous path starting strictly inside the boundary at `m`, `|W t ω| ≤ c √t` up to
`sqrtBoundaryStoppingTime W m c ω`. -/
theorem abs_eval_le_of_le_sqrtBoundaryStoppingTime {m t : ℝ≥0} {c : ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (hlt : |W m ω| < c * Real.sqrt (m : ℝ)) (hmt : m ≤ t)
    (ht : (t : WithTop ℝ≥0) ≤ sqrtBoundaryStoppingTime W m c ω) :
    |W t ω| ≤ c * Real.sqrt (t : ℝ) := by
  rcases lt_or_eq_of_le ht with hlt_t | heq_t
  · exact (abs_eval_lt_of_lt_sqrtBoundaryStoppingTime hmt hlt_t).le
  · have heq := abs_eval_untopD_sqrtBoundaryStoppingTime_eq hcont hlt
      (lt_of_le_of_lt heq_t.symm.le (WithTop.coe_lt_top t))
    rw [← heq_t, WithTop.untopD_coe] at heq; exact heq.le

private lemma measure_forall_geometric_grid_eq_zero (hW : IsPreBrownianReal W P) (a : Ω → ℝ)
    {m : ℝ≥0} (hm : 0 < m) (c : ℝ) :
    P {ω | ∀ k : ℕ, |W (m * (4 : ℝ≥0) ^ k) ω - a ω| <
        c * Real.sqrt ((m * (4 : ℝ≥0) ^ k : ℝ≥0) : ℝ)} = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let R : ℝ := Real.sqrt 3 * c; let p : ℝ≥0∞ := gaussianReal 0 1 (Set.Ioo (-R) R)
  have hp_lt : p < 1 := by
    have hcomp : 0 < gaussianReal 0 1 (Set.Ioo (-R) R)ᶜ := lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp
      (by rw [← measureReal_def, ← gaussianQ_eq_measureReal_Ioi]; exact gaussianQ_pos R)).1
      (measure_mono (fun _ hx hmem ↦ not_lt_of_ge (Set.mem_Ioi.mp hx).le hmem.2))
    exact (ENNReal.lt_add_right (measure_ne_top _ _) hcomp.ne').trans_eq
      (by simpa using measure_add_measure_compl (μ := gaussianReal 0 1) measurableSet_Ioo)
  have hle : ∀ N : ℕ, P {ω | ∀ k : ℕ, |W (m * (4 : ℝ≥0) ^ k) ω - a ω| <
      c * Real.sqrt ((m * (4 : ℝ≥0) ^ k : ℝ≥0) : ℝ)} ≤ p ^ N := fun N ↦ by
    let g : Fin (N + 1) → ℝ≥0 := fun k ↦ m * (4 : ℝ≥0) ^ (k : ℕ)
    have hlaw := hW.hasLaw_normalizedBrownianIncrements (t := g) fun _ _ hij ↦
      mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num : (1 : ℝ≥0) < 4) hij) hm
    have hsub : {ω | ∀ k : ℕ, |W (m * (4 : ℝ≥0) ^ k) ω - a ω| <
          c * Real.sqrt ((m * (4 : ℝ≥0) ^ k : ℝ≥0) : ℝ)} ⊆
        (normalizedBrownianIncrements W g) ⁻¹' (Set.univ.pi fun _ ↦ Set.Ioo (-R) R) :=
      fun ω hω ↦ by
        simp only [Set.mem_preimage, Set.mem_univ_pi]; intro i
        have ht0 : (0 : ℝ) < (g i.castSucc : ℝ) := by dsimp only [g]; positivity
        have ht1 : (g i.succ : ℝ) = 4 * (g i.castSucc : ℝ) := by
          simp only [g, Fin.val_succ, Fin.val_castSucc, NNReal.coe_mul, NNReal.coe_pow,
            NNReal.coe_ofNat, pow_succ]; ring
        have hsq1 : Real.sqrt (g i.succ : ℝ) = 2 * Real.sqrt (g i.castSucc : ℝ) := by
          rw [ht1, Real.sqrt_mul (by norm_num),
            show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
        have hsqd : Real.sqrt ((g i.succ : ℝ) - (g i.castSucc : ℝ)) =
            Real.sqrt 3 * Real.sqrt (g i.castSucc : ℝ) := by
          rw [show (g i.succ : ℝ) - (g i.castSucc : ℝ) = 3 * (g i.castSucc : ℝ) by linarith,
            Real.sqrt_mul (by norm_num)]
        have hdp : 0 < Real.sqrt ((g i.succ : ℝ) - (g i.castSucc : ℝ)) := by rw [hsqd]; positivity
        have hR : R * (Real.sqrt 3 * Real.sqrt (g i.castSucc : ℝ)) =
            3 * c * Real.sqrt (g i.castSucc : ℝ) := by
          dsimp only [R]
          linear_combination c * Real.sqrt (g i.castSucc : ℝ) *
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
        refine abs_lt.mp ?_
        rw [normalizedBrownianIncrements_apply, abs_div, abs_of_pos hdp, div_lt_iff₀ hdp, hsqd, hR]
        calc |W (g i.succ) ω - W (g i.castSucc) ω|
            ≤ |W (g i.succ) ω - a ω| + |W (g i.castSucc) ω - a ω| := by
              rw [show W (g i.succ) ω - W (g i.castSucc) ω =
                (W (g i.succ) ω - a ω) - (W (g i.castSucc) ω - a ω) by ring]; exact abs_sub _ _
          _ < c * Real.sqrt (g i.succ : ℝ) + c * Real.sqrt (g i.castSucc : ℝ) :=
              add_lt_add (hω i.succ) (hω i.castSucc)
          _ = 3 * c * Real.sqrt (g i.castSucc : ℝ) := by rw [hsq1]; ring
    exact (measure_mono hsub).trans_eq (by
      rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo), hlaw.map_eq, Measure.pi_pi]; simp [p])
  exact le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp_lt)
    (Eventually.of_forall hle)) zero_le

/-- **Almost-sure finiteness**: for any pre-Brownian motion `W`, `m > 0`, and `c : ℝ`,
`sqrtBoundaryStoppingTime W m c ω < ⊤` holds `P`-almost surely. -/
theorem ae_sqrtBoundaryStoppingTime_lt_top (hW : IsPreBrownianReal W P)
    {m : ℝ≥0} (hm : 0 < m) (c : ℝ) : ∀ᵐ ω ∂P, sqrtBoundaryStoppingTime W m c ω < ⊤ := by
  rw [ae_iff]; exact measure_mono_null (show {ω | ¬ sqrtBoundaryStoppingTime W m c ω < ⊤} ⊆
      {ω | ∀ k : ℕ, |W (m * (4 : ℝ≥0) ^ k) ω - 0| <
        c * Real.sqrt ((m * (4 : ℝ≥0) ^ k : ℝ≥0) : ℝ)} from fun ω hω k ↦ by
    rw [sub_zero]; exact abs_eval_lt_of_lt_sqrtBoundaryStoppingTime
      (le_mul_of_one_le_right (zero_le (a := m)) (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 4)))
      ((by simpa [lt_top_iff_ne_top] using hω : sqrtBoundaryStoppingTime W m c ω = ⊤) ▸
        WithTop.coe_lt_top _)) (measure_forall_geometric_grid_eq_zero hW (fun _ ↦ 0) hm c)

end SqrtBoundaryStoppingTime

/-! ### 2. Kummer Integral Representations -/

section KummerIntegrals

private lemma ascPochhammer_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < (ascPochhammer ℝ n).eval r := by
  induction n with | zero => simp | succ k ih => rw [ascPochhammer_succ_eval]; positivity

private lemma ascPochhammer_succ_left_eval (r : ℝ) (k : ℕ) :
    (ascPochhammer ℝ (k + 1)).eval r = r * (ascPochhammer ℝ k).eval (r + 1) := by
  have hX : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, hX,
    ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_half_mul_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (n ! : ℝ) = ((2 * n)! : ℝ) / (4 : ℝ) ^ n := by
  have h1 := Real.Gamma_add_nat_div_Gamma_eq (n := n) (1 / 2 : ℝ)
    (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [add_comm (1 / 2 : ℝ) (n : ℝ), Real.Gamma_nat_add_half_eq_factorial n,
    Real.Gamma_one_half_eq] at h1
  rw [← h1]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (by positivity : (4 : ℝ) ^ n ≠ 0),
    Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma ascPochhammer_ne_zero {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (n : ℕ) :
    (ascPochhammer ℝ n).eval b ≠ 0 := by
  induction n with | zero => simp | succ k ih =>
    rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (hb k)

private lemma ascPochhammer_add_eval (b : ℝ) (k m : ℕ) :
    (ascPochhammer ℝ (k + m)).eval b =
      (ascPochhammer ℝ k).eval b * (ascPochhammer ℝ m).eval (b + k) := by
  induction m with | zero => simp | succ j ih =>
    rw [← add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, mul_assoc]
    congr 1; push_cast; ring

private lemma real_hasSum_kummer1F1 (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a /
      ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n) (Real.kummer1F1 a b x) := by
  rw [Real.kummer1F1_def]; exact (Real.summable_kummer1F1 a hb x).hasSum

private lemma hasDerivAt_kummer1F1 (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    HasDerivAt (Real.kummer1F1 a b) ((a / b) * Real.kummer1F1 (a + 1) (b + 1) x) x := by
  have hb1 : ∀ n : ℕ, (b + 1) + n ≠ 0 := fun n ↦ by convert hb (n + 1) using 1; push_cast; ring
  let R : ℝ := |x| + 1
  let c : ℕ → ℝ := fun n ↦ (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ))
  let c' : ℕ → ℝ := fun k ↦
    (ascPochhammer ℝ k).eval (a + 1) / ((ascPochhammer ℝ k).eval (b + 1) * (k ! : ℝ))
  have hc_shift : ∀ k : ℕ, c (k + 1) * ((k + 1 : ℕ) : ℝ) = (a / b) * c' k := fun k ↦ by
    dsimp only [c, c']
    rw [ascPochhammer_succ_left_eval a k, ascPochhammer_succ_left_eval b k, Nat.factorial_succ]
    push_cast; field_simp [(by simpa using hb 0 : b ≠ 0), ascPochhammer_ne_zero hb1 k,
      Nat.cast_ne_zero.mpr k.factorial_ne_zero, (by positivity : ((k : ℝ) + 1) ≠ 0)]
  let u : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | k + 1 => |a / b| * |c' k * R ^ k|
  have hu : Summable u := (summable_nat_add_iff 1).mp
    ((summable_norm_iff.mpr (Real.summable_kummer1F1 (a + 1) hb1 R)).mul_left |a / b|)
  have hbd : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → ‖c n * ((n : ℝ) * y ^ (n - 1))‖ ≤ u n := by
    intro n y hy; cases n with | zero => simp [u] | succ k =>
      dsimp only [u]; rw [Nat.add_sub_cancel, ← mul_assoc, hc_shift k, mul_assoc, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (by positivity : 0 ≤ R)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg y) (mem_ball_zero_iff.mp hy).le k) (abs_nonneg _))
          (abs_nonneg _)
  have hder := hasDerivAt_tsum_of_isPreconnected (g := fun n y ↦ c n * y ^ n)
    (g' := fun n y ↦ c n * ((n : ℝ) * y ^ (n - 1))) (y := x) hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected (fun n y _ ↦ (hasDerivAt_pow n y).const_mul (c n)) hbd
    (Metric.mem_ball_self (by positivity)) (Real.summable_kummer1F1 a hb 0) (by simp [R])
  have hsum : ∑' n : ℕ, c n * ((n : ℝ) * x ^ (n - 1)) =
      (a / b) * Real.kummer1F1 (a + 1) (b + 1) x := by
    rw [(hu.of_norm_bounded fun n ↦ hbd n x (by simp [R])).tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel, Real.kummer1F1_def]
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [← mul_assoc, hc_shift k, mul_assoc]
  rwa [show (fun z : ℝ ↦ ∑' n : ℕ, c n * z ^ n) = Real.kummer1F1 a b from
    funext fun z ↦ (Real.kummer1F1_def a b z).symm, hsum] at hder

private lemma continuous_kummer1F1 (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) :
    Continuous (Real.kummer1F1 a b) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_kummer1F1 a hb x).continuousAt

private lemma kummer1F1_kummer_transform (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    Real.kummer1F1 a b x = Real.exp x * Real.kummer1F1 (b - a) b (-x) := by
  have hcv : ∀ (n : ℕ) (u v : ℝ),
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ k *
        (ascPochhammer ℝ k).eval (v - u) * (ascPochhammer ℝ (n - k)).eval (v + k) =
      (ascPochhammer ℝ n).eval u := by
    intro n; induction n with | zero => intro _ _; simp | succ m ih =>
      intro u v
      let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (v - u) *
        (ascPochhammer ℝ (m + 1 - k)).eval (v + k)
      have hpascal : ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * f k =
          ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (f k + f (k + 1)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_range_succ', Finset.sum_range_succ,
          Finset.sum_range_succ' (f := fun k ↦ (m.choose k : ℝ) * f k),
          Finset.sum_range_succ (f := fun k ↦ (m.choose k : ℝ) * f (k + 1))]
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
        have hs : ∑ k ∈ Finset.range m, ((m + 1).choose (k + 1) : ℝ) * f (k + 1) =
            ∑ k ∈ Finset.range m, ((m.choose (k + 1) : ℝ) * f (k + 1) +
              (m.choose k : ℝ) * f (k + 1)) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add]; ring
        rw [hs, Finset.sum_add_distrib]; ring
      calc ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k *
            (ascPochhammer ℝ k).eval (v - u) * (ascPochhammer ℝ (m + 1 - k)).eval (v + k)
          = ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * f k :=
            Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; ring
        _ = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (f k + f (k + 1)) := hpascal
        _ = u * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (-1 : ℝ) ^ k *
            (ascPochhammer ℝ k).eval ((v + 1) - (u + 1)) *
            (ascPochhammer ℝ (m - k)).eval ((v + 1) + k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); dsimp only [f]
            rw [show m + 1 - k = (m - k) + 1 by omega, show m + 1 - (k + 1) = m - k by omega,
              ascPochhammer_succ_left_eval (v + k) (m - k), ascPochhammer_succ_eval, pow_succ,
              show (v + 1) - (u + 1) = v - u by ring, show (v + (k : ℝ)) + 1 = (v + 1) + k by ring,
              show v + ((k + 1 : ℕ) : ℝ) = (v + 1) + k by push_cast; ring]; ring
        _ = u * (ascPochhammer ℝ m).eval (u + 1) := by rw [ih (u + 1) (v + 1)]
        _ = (ascPochhammer ℝ (m + 1)).eval u := (ascPochhammer_succ_left_eval u m).symm
  rw [mul_comm, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, Real.kummer1F1_def,
    Real.kummer1F1_def, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_iff.mpr (Real.summable_kummer1F1 (b - a) hb (-x)))
      (summable_norm_iff.mpr (Real.summable_pow_div_factorial x))]
  refine (tsum_congr fun n ↦ ?_).symm
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    ((ascPochhammer ℝ i).eval (b - a) / ((ascPochhammer ℝ i).eval b * (i ! : ℝ)) * (-x) ^ i) *
      (x ^ j / (j ! : ℝ))), ← hcv n a b, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hpoch : (ascPochhammer ℝ n).eval b =
      (ascPochhammer ℝ k).eval b * (ascPochhammer ℝ (n - k)).eval (b + k) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkn]; exact ascPochhammer_add_eval b k (n - k)
  have hpow : (-x) ^ k * x ^ (n - k) = (-1 : ℝ) ^ k * x ^ n := by
    rw [neg_eq_neg_one_mul, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]
  have hbnk : (ascPochhammer ℝ (n - k)).eval (b + k) ≠ 0 :=
    ascPochhammer_ne_zero (fun j ↦ by convert hb (k + j) using 1; push_cast; ring) (n - k)
  rw [hpoch, ← hchoose, show ((ascPochhammer ℝ k).eval (b - a) / ((ascPochhammer ℝ k).eval b *
    (k ! : ℝ)) * (-x) ^ k) * (x ^ (n - k) / ((n - k)! : ℝ)) = ((ascPochhammer ℝ k).eval (b - a) *
      ((-x) ^ k * x ^ (n - k))) / ((ascPochhammer ℝ k).eval b * (k ! : ℝ) * ((n - k)! : ℝ))
    by ring, hpow]
  field_simp [ascPochhammer_ne_zero hb k, Nat.cast_ne_zero.mpr k.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero, Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne',
    hbnk]

private lemma kummer1F1_pos_of_pos_of_nonneg {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    0 < Real.kummer1F1 a b x := lt_of_lt_of_le zero_lt_one (by
  simpa using le_hasSum (real_hasSum_kummer1F1 a (fun n ↦ by positivity) x) 0 fun n _ ↦ by
    have := ascPochhammer_pos ha n; have := ascPochhammer_pos hb n; positivity)

private lemma lintegral_kummer_eval {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (2 * a - 1) * Real.cosh (s * x) * Real.exp (-(s ^ 2 * t / 2))) =
      ENNReal.ofReal ((2 / ((2 : ℝ) ^ a * Real.Gamma a))⁻¹ *
        (t ^ (-a) * Real.kummer1F1 a (1 / 2) (x ^ 2 / (2 * t)))) := by
  let F : ℕ → ℝ → ℝ := fun n s ↦
    s ^ (2 * a - 1) * ((s * x) ^ (2 * n) / ((2 * n)! : ℝ)) * Real.exp (-(s ^ 2 * t / 2))
  have hF_nn : ∀ n s, 0 < s → 0 ≤ F n s := fun n s hs ↦ by dsimp only [F]; rw [pow_mul]; positivity
  have hF_eq : ∀ n s, 0 < s → F n s = (x ^ (2 * n) / ((2 * n)! : ℝ)) *
      (s ^ (2 * a + 2 * (n : ℝ) - 1) * Real.exp (-(t / 2) * s ^ (2 : ℝ))) := fun n s hs ↦ by
    dsimp only [F]; rw [mul_pow, ← Real.rpow_natCast s (2 * n), Real.rpow_two,
      show -(s ^ 2 * t / 2) = -(t / 2) * s ^ 2 by ring,
      show s ^ (2 * a - 1) * (s ^ ((2 * n : ℕ) : ℝ) * x ^ (2 * n) / ((2 * n)! : ℝ)) *
          Real.exp (-(t / 2) * s ^ 2) = (x ^ (2 * n) / ((2 * n)! : ℝ)) *
          ((s ^ (2 * a - 1) * s ^ ((2 * n : ℕ) : ℝ)) * Real.exp (-(t / 2) * s ^ 2)) by ring,
      ← Real.rpow_add hs]; congr 3; push_cast; ring
  have hF_int : ∀ n, IntegrableOn (F n) (Set.Ioi (0 : ℝ)) volume := fun n ↦
    IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul_rpow
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) two_pos (half_pos ht)).const_mul _)
      (fun s hs ↦ (hF_eq n s hs).symm) measurableSet_Ioi
  have hterm : ∀ n, ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (F n s) =
      ENNReal.ofReal (((2 : ℝ) ^ a * Real.Gamma a / 2) * t ^ (-a) *
        ((ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval (1 / 2) * (n ! : ℝ)) *
          (x ^ 2 / (2 * t)) ^ n)) := fun n ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hF_int n)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs ↦ hF_nn n s hs)),
      setIntegral_congr_fun measurableSet_Ioi (hF_eq n), integral_const_mul]
    have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ))
      (q := 2 * a + 2 * (n : ℝ) - 1) (b := t / 2) two_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (half_pos ht)
    rw [show (2 * a + 2 * (n : ℝ) - 1 + 1) / 2 = a + (n : ℝ) by ring,
      show -(2 * a + 2 * (n : ℝ) - 1 + 1) / 2 = -(a + (n : ℝ)) by ring] at hgam
    have hGam : Real.Gamma (a + (n : ℝ)) = (ascPochhammer ℝ n).eval a * Real.Gamma a :=
      (div_eq_iff (Real.Gamma_pos_of_pos ha).ne').mp (Real.Gamma_add_nat_div_Gamma_eq (n := n) a
        (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]))
    have ht2 : (t / 2) ^ (-(a + (n : ℝ))) = (2 : ℝ) ^ a * t ^ (-a) * (2 / t) ^ n := by
      rw [Real.div_rpow ht.le zero_le_two, Real.rpow_neg ht.le, Real.rpow_neg zero_le_two,
        Real.rpow_add ht, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_natCast,
        Real.rpow_neg ht.le, div_pow]
      field_simp [(Real.rpow_pos_of_pos two_pos a).ne', (Real.rpow_pos_of_pos ht a).ne',
        pow_ne_zero n ht.ne', pow_ne_zero n two_ne_zero]
    congr 1; rw [hgam, hGam, ht2, show x ^ (2 * n) = (x ^ 2) ^ n by rw [pow_mul],
      ascPochhammer_half_mul_factorial n, div_pow, div_pow, mul_pow,
      show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← mul_pow]; norm_num]
    field_simp [Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero,
      pow_ne_zero n two_ne_zero, pow_ne_zero n ht.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ by
      have hcs := ((Real.hasSum_cosh (s * x)).mul_left (s ^ (2 * a - 1))).mul_right
        (Real.exp (-(s ^ 2 * t / 2)))
      rw [← hcs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hF_nn n s hs) hcs.summable]),
    lintegral_tsum (f := fun n s ↦ ENNReal.ofReal (F n s)) fun n ↦
      ENNReal.measurable_ofReal.comp_aemeasurable (hF_int n).aestronglyMeasurable.aemeasurable]
  simp_rw [hterm]
  have hsum := (real_hasSum_kummer1F1 a (b := (1 / 2 : ℝ)) (fun n ↦ by positivity)
    (x ^ 2 / (2 * t))).mul_left (((2 : ℝ) ^ a * Real.Gamma a / 2) * t ^ (-a))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
      have := Real.Gamma_pos_of_pos ha; have := ascPochhammer_pos ha n
      have := ascPochhammer_pos (by norm_num : (0 : ℝ) < 1 / 2) n; positivity)
    hsum.summable, hsum.tsum_eq]
  congr 1; field_simp [(Real.rpow_pos_of_pos two_pos a).ne', (Real.Gamma_pos_of_pos ha).ne']

/-- **Laplace–Gamma integral representation of Kummer's function** for `a > 0`, `t > 0`, `x : ℝ`. -/
theorem rpow_neg_mul_kummerM_eq_integral {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    t ^ (-a) * Real.kummer1F1 a (1 / 2) (x ^ 2 / (2 * t)) =
      (2 / ((2 : ℝ) ^ a * Real.Gamma a)) *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * a - 1) * Real.cosh (s * x) *
          Real.exp (-(s ^ 2 * t / 2)) := by
  have hK : 0 < 2 / ((2 : ℝ) ^ a * Real.Gamma a) := by have := Real.Gamma_pos_of_pos ha; positivity
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s : ℝ ↦
      s ^ (2 * a - 1) * Real.cosh (s * x) * Real.exp (-(s ^ 2 * t / 2)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.cosh_pos _).le) (Real.exp_pos _).le)
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (2 * a - 1) * Real.cosh (s * x) *
      Real.exp (-(s ^ 2 * t / 2))) (Set.Ioi (0 : ℝ)) volume :=
    ⟨(((continuousOn_id.rpow_const fun s (hs : s ∈ Set.Ioi (0 : ℝ)) ↦ Or.inl hs.ne').mul
        (Real.continuous_cosh.comp (continuous_id.mul continuous_const)).continuousOn).mul
        (Real.continuous_exp.comp (((continuous_pow 2).mul continuous_const).div_const 2).neg
        ).continuousOn).aestronglyMeasurable measurableSet_Ioi,
      by rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_kummer_eval ha ht x]
         exact ENNReal.ofReal_lt_top⟩
  have hpos := kummer1F1_pos_of_pos_of_nonneg ha (by norm_num : (0 : ℝ) < 1 / 2)
    (by positivity : 0 ≤ x ^ 2 / (2 * t))
  rw [(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) (by positivity)).mp
    ((ofReal_integral_eq_lintegral_ofReal hint hnn).trans (lintegral_kummer_eval ha ht x)),
    mul_inv_cancel_left₀ hK.ne']

/-- **Gaussian integral identity for Kummer's function** for all `μ : ℝ` and `0 ≤ c`. -/
theorem setIntegral_Ioo_kummerM_mul_gaussianPDFReal (μ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in Set.Ioo (-c) c, Real.kummer1F1 (-μ) (1 / 2) (x ^ 2 / 2) * gaussianPDFReal 0 1 x =
      Real.sqrt (2 / Real.pi) * c * Real.exp (-(c ^ 2 / 2)) *
        Real.kummer1F1 (1 - μ) (3 / 2) (c ^ 2 / 2) := by
  have hexp : ∀ (a b z : ℝ), (∀ n : ℕ, b + n ≠ 0) →
      Real.exp (-z) * Real.kummer1F1 a b z = Real.kummer1F1 (b - a) b (-z) := fun a b z hb ↦ by
    rw [kummer1F1_kummer_transform a hb z, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
  let α : ℝ := 1 / 2 + μ
  have hcontig : ∀ z : ℝ, Real.kummer1F1 α (3 / 2) z +
      2 * z * ((α / (3 / 2 : ℝ)) * Real.kummer1F1 (α + 1) (5 / 2) z) =
        Real.kummer1F1 α (1 / 2) z :=
    fun z ↦ by
      have h2 : HasSum (fun n : ℕ ↦ 2 * ((n : ℝ) * ((ascPochhammer ℝ n).eval α /
          ((ascPochhammer ℝ n).eval (3 / 2) * (n ! : ℝ)) * z ^ n)))
          (2 * z * (α / (3 / 2 : ℝ) * Real.kummer1F1 (α + 1) (5 / 2) z)) := by
        refine (hasSum_nat_add_iff' 1).mp ?_
        simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
        refine (((real_hasSum_kummer1F1 (α + 1) (b := (5 / 2 : ℝ)) (fun n ↦ by positivity) z
          ).mul_left (α / (3 / 2 : ℝ))).mul_left (2 * z)).congr_fun fun k ↦ ?_
        rw [ascPochhammer_succ_left_eval α k, ascPochhammer_succ_left_eval (3 / 2 : ℝ) k,
          show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, Nat.factorial_succ, pow_succ]
        push_cast; field_simp [(ascPochhammer_pos (by norm_num : (0 : ℝ) < 5 / 2) k).ne',
          Nat.cast_ne_zero.mpr k.factorial_ne_zero, (by positivity : ((k : ℝ) + 1) ≠ 0)]
      refine ((real_hasSum_kummer1F1 α (fun n ↦ by positivity) z).add h2).unique
        ((real_hasSum_kummer1F1 α (fun n ↦ by positivity) z).congr_fun fun n ↦ ?_)
      have hpoch : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (2 * (n : ℝ) + 1) =
          (ascPochhammer ℝ n).eval (3 / 2 : ℝ) := by
        induction n with | zero => simp | succ k ih =>
          rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval,
            show (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * ((1 / 2 : ℝ) + k) *
              (2 * ((k + 1 : ℕ) : ℝ) + 1) = ((ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
                (2 * (k : ℝ) + 1)) * ((3 / 2 : ℝ) + (k : ℝ)) by push_cast; ring, ih]
      rw [← hpoch]; field_simp [(ascPochhammer_pos (by norm_num : (0 : ℝ) < 1 / 2) n).ne',
        (by positivity : (2 * (n : ℝ) + 1) ≠ 0), Nat.cast_ne_zero.mpr n.factorial_ne_zero]; ring
  have hg_deriv : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ v * Real.kummer1F1 α (3 / 2) (-(v ^ 2 / 2)))
      (Real.kummer1F1 α (1 / 2) (-(u ^ 2 / 2))) u := fun u ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-u) u :=
      (((hasDerivAt_pow 2 u).div_const 2).fun_neg).congr_deriv (by ring)
    refine ((hasDerivAt_id u).mul ((hasDerivAt_kummer1F1 α (fun n ↦ by positivity)
      (-(u ^ 2 / 2))).comp u hsq)).congr_deriv ?_
    dsimp only [Function.comp_def, id_eq]; rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]
    linarith [hcontig (-(u ^ 2 / 2)),
      show 2 * -(u ^ 2 / 2) * (α / (3 / 2) * Real.kummer1F1 (α + 1) (5 / 2) (-(u ^ 2 / 2))) =
        u * (α / (3 / 2) * Real.kummer1F1 (α + 1) (5 / 2) (-(u ^ 2 / 2)) * -u) by ring]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg_deriv u)
    (((continuous_kummer1F1 α fun n ↦ by positivity).comp
      ((continuous_pow 2).div_const 2).neg).intervalIntegrable (-c) c)
  have hsqrt_id : (Real.sqrt (2 * Real.pi))⁻¹ * 2 = Real.sqrt (2 / Real.pi) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    exact (Real.sq_sqrt zero_le_two).symm
  rw [setIntegral_congr_fun measurableSet_Ioo (fun x _ ↦ by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        show Real.kummer1F1 (-μ) (1 / 2) (x ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-(x ^ 2 / 2)) * Real.kummer1F1 (-μ) (1 / 2) (x ^ 2 / 2)) by ring,
        hexp (-μ) (1 / 2) (x ^ 2 / 2) fun n ↦ by positivity,
        show (1 / 2 : ℝ) - -μ = α by dsimp only [α]; ring]),
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), hftc, neg_sq,
    show c * Real.kummer1F1 α (3 / 2) (-(c ^ 2 / 2)) -
      -c * Real.kummer1F1 α (3 / 2) (-(c ^ 2 / 2)) =
      2 * (c * Real.kummer1F1 α (3 / 2) (-(c ^ 2 / 2))) by ring,
    show α = (3 / 2 : ℝ) - (1 - μ) by dsimp only [α]; ring,
    ← hexp (1 - μ) (3 / 2) (c ^ 2 / 2) fun n ↦ by positivity, ← mul_assoc, hsqrt_id]; ring

end KummerIntegrals

/-! ### 3. Shepp's Moment Formulas for All Negative Exponents -/

section SheppMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma coe_untopD_eq {τ : WithTop ℝ≥0} (h : τ < ⊤) :
    ((τ.untopD (0 : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0) = τ := by
  cases τ with | top => exact absurd rfl h.ne | coe _ => rfl

private def symmExpMartingale (s : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * (exponentialMartingale s W t ω + exponentialMartingale (-s) W t ω)

private lemma symmExpMartingale_eq (s : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    symmExpMartingale s W t ω = Real.cosh (s * W t ω) * Real.exp (-(s ^ 2 * (t : ℝ) / 2)) := by
  dsimp only [symmExpMartingale]; rw [exponentialMartingale_def, exponentialMartingale_def,
    Real.cosh_eq, neg_sq, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, neg_mul]; ring

private lemma cosh_mul_exp_le_exp_sq_div_two {s c t x : ℝ} (ht : 0 ≤ t)
    (hbd : |x| ≤ c * Real.sqrt t) :
    Real.cosh (s * x) * Real.exp (-(s ^ 2 * t / 2)) ≤ Real.exp (c ^ 2 / 2) := by
  have hcosh : Real.cosh (s * x) ≤ Real.exp (|s| * (c * Real.sqrt t)) :=
    (show Real.cosh (s * x) ≤ Real.exp |s * x| by
      rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (le_abs_self (s * x)),
        Real.exp_le_exp.mpr (neg_le_abs (s * x))]).trans (Real.exp_le_exp.mpr
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbd (abs_nonneg s)))
  exact (mul_le_mul_of_nonneg_right hcosh (Real.exp_pos _).le).trans (by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr
      (by nlinarith [sq_nonneg (|s| * Real.sqrt t - c), Real.sq_sqrt ht, sq_abs s]))

private lemma martingale_symmExpMartingale (hW : IsFilteredPreBrownianReal ℱ W P) (s : ℝ) :
    Martingale (symmExpMartingale s W) ℱ P :=
  ((hW.martingale_exponentialMartingale s).add (hW.martingale_exponentialMartingale (-s))).smul _

private lemma exists_integrable_bound_symmExpMartingale
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω)) (s : ℝ) (T : ℝ≥0) :
    ∃ Z : Ω → ℝ, Integrable Z P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |symmExpMartingale s W t ω| ≤ Z ω := by
  obtain ⟨Z₁, hZ₁_int, hZ₁_bd⟩ := exists_integrable_bound_exponentialMartingale hW hcont s T
  obtain ⟨Z₂, hZ₂_int, hZ₂_bd⟩ := exists_integrable_bound_exponentialMartingale hW hcont (-s) T
  refine ⟨fun ω ↦ (1 / 2 : ℝ) * (Z₁ ω + Z₂ ω), (hZ₁_int.add hZ₂_int).const_mul _, ?_⟩
  filter_upwards [hZ₁_bd, hZ₂_bd] with ω h1 h2 t ht
  dsimp only [symmExpMartingale]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (h1 t ht) (h2 t ht)))
    (by norm_num)

private lemma measurable_coe_untopD_of_isStoppingTime {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) : Measurable (fun ω ↦ (((τ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) := by
  refine measurable_of_Iic fun r ↦ ?_; by_cases hr : 0 ≤ r
  · have htop : MeasurableSet {ω | τ ω = ⊤} := by
      rw [show {ω | τ ω = ⊤} = (⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)})ᶜ by
        ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
        cases τ ω with
        | top => simp
        | coe u =>
          simp only [WithTop.coe_ne_top, WithTop.coe_le_coe, false_iff, not_forall, not_not]
          exact ⟨⌈(u : ℝ)⌉₊, NNReal.coe_le_coe.mp (Nat.le_ceil _)⟩]
      exact (MeasurableSet.iUnion fun n : ℕ ↦
        ℱ.le (n : ℝ≥0) _ (hτ.measurableSet_le (n : ℝ≥0))).compl
    rw [show (fun ω ↦ (((τ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) ⁻¹' Set.Iic r =
        {ω | τ ω ≤ (r.toNNReal : WithTop ℝ≥0)} ∪ {ω | τ ω = ⊤} by
      ext ω; simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq]
      cases τ ω with
      | top => simp [hr]
      | coe u =>
        simp only [WithTop.untopD_coe, WithTop.coe_le_coe, WithTop.coe_ne_top, or_false,
          Real.le_toNNReal_iff_coe_le hr]]
    exact (ℱ.le r.toNNReal _ (hτ.measurableSet_le r.toNNReal)).union htop
  · convert MeasurableSet.empty
    ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le (lt_of_not_ge hr) ((τ ω).untopD (0 : ℝ≥0)).coe_nonneg

private lemma shepp_tonelli_identity [IsFiniteMeasure P] {R X : Ω → ℝ}
    (hR_meas : Measurable R) (hX_meas : Measurable X) {μ m c : ℝ} (hμ : μ < 0) (hm : 0 < m)
    (hR_ge : ∀ᵐ ω ∂P, m ≤ R ω)
    (hX_int : Integrable (fun ω ↦ Real.kummer1F1 (-μ) (1 / 2) (X ω ^ 2 / (2 * m))) P)
    (hlap : ∀ s : ℝ, 0 < s →
      Integrable (fun ω ↦ Real.cosh (s * (c * Real.sqrt (R ω))) * Real.exp (-(s ^ 2 * R ω / 2))) P ∧
      Integrable (fun ω ↦ Real.cosh (s * X ω) * Real.exp (-(s ^ 2 * m / 2))) P ∧
      ∫ ω, Real.cosh (s * (c * Real.sqrt (R ω))) * Real.exp (-(s ^ 2 * R ω / 2)) ∂P =
        ∫ ω, Real.cosh (s * X ω) * Real.exp (-(s ^ 2 * m / 2)) ∂P) :
    Real.kummer1F1 (-μ) (1 / 2) (c ^ 2 / 2) * ∫ ω, R ω ^ μ ∂P =
      m ^ μ * ∫ ω, Real.kummer1F1 (-μ) (1 / 2) (X ω ^ 2 / (2 * m)) ∂P := by
  let a : ℝ := -μ; have ha : 0 < a := neg_pos.mpr hμ
  let K : ℝ := 2 / ((2 : ℝ) ^ a * Real.Gamma a)
  have hK : 0 < K := by have := Real.Gamma_pos_of_pos ha; positivity
  have hL : ∫⁻ ω, (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (2 * a - 1) *
      Real.cosh (s * (c * Real.sqrt (R ω))) * Real.exp (-(s ^ 2 * R ω / 2)))) ∂P =
      ∫⁻ ω, ENNReal.ofReal (K⁻¹ * (R ω ^ μ * Real.kummer1F1 a (1 / 2) (c ^ 2 / 2))) ∂P :=
    lintegral_congr_ae (hR_ge.mono fun ω hω ↦ by
      have hp : 0 < R ω := lt_of_lt_of_le hm hω
      dsimp only; rw [lintegral_kummer_eval ha hp (c * Real.sqrt (R ω)),
        show (c * Real.sqrt (R ω)) ^ 2 / (2 * R ω) = c ^ 2 / 2 by
          rw [mul_pow, Real.sq_sqrt hp.le]; field_simp [hp.ne'],
        show -a = μ by dsimp only [a]; ring])
  have hR : ∫⁻ ω, (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (2 * a - 1) *
      Real.cosh (s * X ω) * Real.exp (-(s ^ 2 * m / 2)))) ∂P =
      ∫⁻ ω, ENNReal.ofReal (K⁻¹ * (m ^ μ * Real.kummer1F1 a (1 / 2) (X ω ^ 2 / (2 * m)))) ∂P :=
    lintegral_congr fun ω ↦ by
      rw [lintegral_kummer_eval ha hm (X ω), show -a = μ by dsimp only [a]; ring]
  have hswap : ∫⁻ ω, ENNReal.ofReal (K⁻¹ * (R ω ^ μ * Real.kummer1F1 a (1 / 2) (c ^ 2 / 2))) ∂P =
      ∫⁻ ω, ENNReal.ofReal (K⁻¹ * (m ^ μ * Real.kummer1F1 a (1 / 2) (X ω ^ 2 / (2 * m)))) ∂P := by
    rw [← hL, ← hR, lintegral_lintegral_swap (by fun_prop : Measurable fun p : Ω × ℝ ↦
      ENNReal.ofReal (p.2 ^ (2 * a - 1) * Real.cosh (p.2 * (c * Real.sqrt (R p.1))) *
        Real.exp (-(p.2 ^ 2 * R p.1 / 2)))).aemeasurable,
      lintegral_lintegral_swap (f := fun ω s ↦ ENNReal.ofReal (s ^ (2 * a - 1) *
        Real.cosh (s * X ω) * Real.exp (-(s ^ 2 * m / 2))))
        (by fun_prop : Measurable fun p : Ω × ℝ ↦ ENNReal.ofReal (p.2 ^ (2 * a - 1) *
          Real.cosh (p.2 * X p.1) * Real.exp (-(p.2 ^ 2 * m / 2)))).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    obtain ⟨hLi, hRi, heq⟩ := hlap s hs
    have hn : ∀ x y : ℝ, 0 ≤ s ^ (2 * a - 1) * (Real.cosh x * Real.exp y) := fun x y ↦
      mul_nonneg (Real.rpow_nonneg hs.le _) (mul_nonneg (Real.cosh_pos x).le (Real.exp_pos y).le)
    simp_rw [mul_assoc]
    rw [← ofReal_integral_eq_lintegral_ofReal (hLi.const_mul _) (Eventually.of_forall fun _ ↦
        hn _ _), ← ofReal_integral_eq_lintegral_ofReal (hRi.const_mul _)
        (Eventually.of_forall fun _ ↦ hn _ _), integral_const_mul, integral_const_mul, heq]
  have hR_int : Integrable (fun ω ↦ R ω ^ μ) P :=
    (integrable_const (m ^ μ)).mono' (hR_meas.pow_const μ).aestronglyMeasurable
      (hR_ge.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hm.le.trans hω) μ)]
        exact Real.rpow_le_rpow_of_nonpos hm hω hμ.le)
  have hkm : ∀ x : ℝ, 0 ≤ x → 0 < Real.kummer1F1 a (1 / 2) x := fun x hx ↦
    kummer1F1_pos_of_pos_of_nonneg ha (by norm_num : (0 : ℝ) < 1 / 2) hx
  have hL_nn : ∀ᵐ ω ∂P, 0 ≤ K⁻¹ * (R ω ^ μ * Real.kummer1F1 a (1 / 2) (c ^ 2 / 2)) :=
    hR_ge.mono fun ω hω ↦ by
      have := hkm (c ^ 2 / 2) (by positivity); have := hm.le.trans hω; positivity
  have hR_nn : ∀ᵐ ω ∂P, 0 ≤ K⁻¹ * (m ^ μ * Real.kummer1F1 a (1 / 2) (X ω ^ 2 / (2 * m))) :=
    Eventually.of_forall fun ω ↦ by
      have := hkm (X ω ^ 2 / (2 * m)) (by positivity); positivity
  rw [← ofReal_integral_eq_lintegral_ofReal ((hR_int.mul_const _).const_mul _) hL_nn,
    ← ofReal_integral_eq_lintegral_ofReal ((hX_int.const_mul _).const_mul _) hR_nn] at hswap
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hL_nn)
    (integral_nonneg_of_ae hR_nn)).mp hswap
  rw [integral_const_mul, integral_mul_const, integral_const_mul, integral_const_mul] at hreal
  exact mul_left_cancel₀ (inv_ne_zero hK.ne') (by linarith)

private lemma setIntegral_symmExpMartingale_stopped (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {m : ℝ≥0} (hm : 0 < m) (c s : ℝ) :
    Integrable (stoppedValueReal (symmExpMartingale s W) (sqrtBoundaryStoppingTime W m c))
        (P.restrict {ω | |W m ω| < c * Real.sqrt (m : ℝ)}) ∧
      Integrable (symmExpMartingale s W m) (P.restrict {ω | |W m ω| < c * Real.sqrt (m : ℝ)}) ∧
      ∫ ω in {ω | |W m ω| < c * Real.sqrt (m : ℝ)},
          stoppedValueReal (symmExpMartingale s W) (sqrtBoundaryStoppingTime W m c) ω ∂P =
        ∫ ω in {ω | |W m ω| < c * Real.sqrt (m : ℝ)}, symmExpMartingale s W m ω ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let A : Set Ω := {ω | |W m ω| < c * Real.sqrt (m : ℝ)}; have hA_ℱm : MeasurableSet[ℱ m] A :=
    measurableSet_lt (continuous_abs.measurable.comp (hW.adapted m)) measurable_const
  have hA_σ : MeasurableSet[(isStoppingTime_const ℱ m).measurableSpace] A :=
    ((isStoppingTime_const ℱ m).measurableSet A).mpr ⟨le_iSup (fun t ↦ ℱ t) m A hA_ℱm, fun t ↦ by
      by_cases hmt : m ≤ t
      · convert ℱ.mono hmt A hA_ℱm
        ext ω; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, WithTop.coe_le_coe.mpr hmt⟩⟩
      · convert @MeasurableSet.empty Ω (ℱ t)
        ext ω; exact ⟨fun h ↦ hmt (WithTop.coe_le_coe.mp h.2), False.elim⟩⟩
  obtain ⟨Zm, hZm_int, hZm_bd⟩ := exists_integrable_bound_symmExpMartingale hW hcont s m
  have hdom_A : ∀ᵐ ω ∂(P.restrict A), ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ sqrtBoundaryStoppingTime W m c ω →
        |symmExpMartingale s W t ω| ≤ Real.exp (c ^ 2 / 2) + Zm ω := by
    rw [ae_restrict_iff' (ℱ.le m A hA_ℱm)]; filter_upwards [hZm_bd] with ω hZm hω t ht
    rcases le_or_gt m t with hmt | htm
    · rw [symmExpMartingale_eq, abs_of_pos (mul_pos (Real.cosh_pos _) (Real.exp_pos _))]
      exact (cosh_mul_exp_le_exp_sq_div_two t.coe_nonneg
        (abs_eval_le_of_le_sqrtBoundaryStoppingTime (hcont ω) hω hmt ht)).trans
        (le_add_of_nonneg_right ((abs_nonneg _).trans (hZm 0 (zero_le (a := m)))))
    · exact (hZm t htm.le).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hopt := setIntegral_stoppedValueReal_eq_of_le_of_dominated
    (martingale_symmExpMartingale hW s)
    (fun ω ↦ by simp_rw [symmExpMartingale_eq]; have := hcont ω; fun_prop)
    (isStoppingTime_const ℱ m) (isStoppingTime_sqrtBoundaryStoppingTime hW.adapted hcont m c)
    (le_sqrtBoundaryStoppingTime W m c) hA_σ
    (ae_restrict_of_ae (ae_sqrtBoundaryStoppingTime_lt_top hW.toIsPreBrownianReal hm c))
    (exists_integrable_bound_symmExpMartingale hW hcont s)
    ((integrable_const (Real.exp (c ^ 2 / 2))).add hZm_int).integrableOn hdom_A
  rwa [show stoppedValueReal (symmExpMartingale s W) (fun _ ↦ (m : WithTop ℝ≥0)) =
    symmExpMartingale s W m from funext fun _ ↦ stoppedValueReal_coe _ _ rfl] at hopt

private lemma measureReal_gaussianReal_Ioo_compl {c : ℝ} (hc : 0 ≤ c) :
    (gaussianReal 0 1).real (Set.Ioo (-c) c)ᶜ = 2 * gaussianQ c := by
  have hnull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hIoo_Ioc : (gaussianReal 0 1) (Set.Ioo (-c) c) = (gaussianReal 0 1) (Set.Ioc (-c) c) :=
    le_antisymm (measure_mono Set.Ioo_subset_Ioc_self) (by
      have hu : Set.Ioc (-c) c ⊆ Set.Ioo (-c) c ∪ {c} := fun _ hx ↦
        (lt_or_eq_of_le hx.2).imp (fun hlt ↦ ⟨hx.1, hlt⟩) id
      simpa using (measure_mono hu).trans (measure_union_le (μ := gaussianReal 0 1) _ _))
  rw [probReal_compl_eq_one_sub measurableSet_Ioo, measureReal_def, hIoo_Ioc,
    ← measure_cdf (gaussianReal 0 1), StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((cdf (gaussianReal 0 1)).mono (by linarith))),
    gaussianQ_eq_one_sub_cdf, ← gaussianQ_eq_cdf_neg, gaussianQ_eq_one_sub_cdf]; ring

private lemma hasLaw_eval_div_sqrt (hW : IsFilteredPreBrownianReal ℱ W P)
    {m : ℝ≥0} (hm : 0 < m) (c : ℝ) :
    HasLaw (fun ω ↦ W m ω / Real.sqrt (m : ℝ)) (gaussianReal 0 1) P ∧
      {ω | |W m ω| < c * Real.sqrt (m : ℝ)} =
        (fun ω ↦ W m ω / Real.sqrt (m : ℝ)) ⁻¹' Set.Ioo (-c) c := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := NNReal.coe_pos.mpr hm
  refine ⟨?_, ?_⟩
  · have hvar : m / NNReal.mk (Real.sqrt (m : ℝ) ^ 2) (sq_nonneg _) = (1 : ℝ≥0) := by
      apply NNReal.coe_injective; simp [Real.sq_sqrt hm_pos.le, div_self hm_pos.ne']
    convert! gaussianReal_div_const (hW.hasLaw_eval m) (Real.sqrt (m : ℝ)) using 1
    exact congrArg₂ gaussianReal (zero_div _).symm hvar.symm
  · ext ω; have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    change |W m ω| < c * Real.sqrt (m : ℝ) ↔ -c < W m ω / Real.sqrt (m : ℝ) ∧
      W m ω / Real.sqrt (m : ℝ) < c
    rw [← abs_lt, abs_div, abs_of_pos hs_pos, div_lt_iff₀ hs_pos]

/-- **Shepp's unconditional moment formula** (Eq. `\eqref{Shepp}` in `arXiv:2408.12905`) for all
`μ < 0`, `m > 0`, `c > 0`. -/
theorem integral_rpow_sqrtBoundaryStoppingTime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {μ : ℝ} (hμ : μ < 0) {m : ℝ≥0} (hm : 0 < m)
    {c : ℝ} (hc : 0 < c) :
    ∫ ω, (((sqrtBoundaryStoppingTime W m c ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) ^ μ ∂P =
      (m : ℝ) ^ μ * (2 * gaussianQ c + Real.sqrt (2 / Real.pi) *
        (Real.kummer1F1 (1 - μ) (3 / 2) (c ^ 2 / 2) / Real.kummer1F1 (-μ) (1 / 2) (c ^ 2 / 2)) *
        c * Real.exp (-(c ^ 2 / 2))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hm_pos : (0 : ℝ) < (m : ℝ) := NNReal.coe_pos.mpr hm; let T := sqrtBoundaryStoppingTime W m c
  let R : Ω → ℝ := fun ω ↦ (((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)
  have hT_fin : ∀ᵐ ω ∂P, T ω < ⊤ := ae_sqrtBoundaryStoppingTime_lt_top hW.toIsPreBrownianReal hm c
  have hR_meas : Measurable R := measurable_coe_untopD_of_isStoppingTime
    (isStoppingTime_sqrtBoundaryStoppingTime hW.adapted hcont m c)
  let A : Set Ω := {ω | |W m ω| < c * Real.sqrt (m : ℝ)}; have hA_meas : MeasurableSet A :=
    ℱ.le m A (measurableSet_lt (continuous_abs.measurable.comp (hW.adapted m)) measurable_const)
  have hW_m_meas : Measurable (W m) := (hW.adapted m).mono (ℱ.le m) le_rfl
  have hR_ge : ∀ᵐ ω ∂P, (m : ℝ) ≤ R ω := hT_fin.mono fun ω hfin ↦ NNReal.coe_le_coe.mpr
    (WithTop.coe_le_coe.mp ((coe_untopD_eq hfin).symm ▸ le_sqrtBoundaryStoppingTime W m c ω))
  have hRHS_int_A : Integrable (fun ω ↦ Real.kummer1F1 (-μ) (1 / 2) (W m ω ^ 2 / (2 * (m : ℝ))))
      (P.restrict A) := by
    have hk : Continuous (fun x : ℝ ↦ Real.kummer1F1 (-μ) (1 / 2) (x ^ 2 / (2 * (m : ℝ)))) :=
      (continuous_kummer1F1 (-μ) fun _ ↦ by positivity).comp ((continuous_pow 2).div_const _)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(c * Real.sqrt (m : ℝ)))
      (b := c * Real.sqrt (m : ℝ))).exists_bound_of_continuousOn hk.continuousOn
    refine (integrable_const M).mono' (hk.measurable.comp hW_m_meas).aestronglyMeasurable ?_
    rw [ae_restrict_iff' hA_meas]; exact Eventually.of_forall fun ω hω ↦ hM _ (abs_le.mp hω.le)
  have hton := shepp_tonelli_identity (P := P.restrict A) hR_meas hW_m_meas hμ hm_pos
    (ae_restrict_of_ae hR_ge) hRHS_int_A fun s hs ↦ by
      have hopt := setIntegral_symmExpMartingale_stopped hW hcont hm c s
      have heq : (fun ω ↦ Real.cosh (s * (c * Real.sqrt (R ω))) * Real.exp (-(s ^ 2 * R ω / 2)))
          =ᵐ[P.restrict A] stoppedValueReal (symmExpMartingale s W) T := by
        filter_upwards [ae_restrict_of_ae hT_fin, ae_restrict_mem hA_meas] with ω hfin hω
        rw [stoppedValueReal_coe _ _ (coe_untopD_eq hfin).symm, symmExpMartingale_eq,
          ← Real.cosh_abs (s * W ((T ω).untopD (0 : ℝ≥0)) ω), abs_mul, abs_of_pos hs,
          abs_eval_untopD_sqrtBoundaryStoppingTime_eq (hcont ω) hω hfin]
      have hReq : (fun ω ↦ Real.cosh (s * W m ω) * Real.exp (-(s ^ 2 * (m : ℝ) / 2))) =
          symmExpMartingale s W m := funext fun ω ↦ (symmExpMartingale_eq s W m ω).symm
      exact ⟨hopt.1.congr heq.symm, hReq ▸ hopt.2.1, by rw [integral_congr_ae heq, hReq, hopt.2.2]⟩
  let Z : Ω → ℝ := fun ω ↦ W m ω / Real.sqrt (m : ℝ)
  obtain ⟨hZ_law, hA_eq_Z⟩ := hasLaw_eval_div_sqrt hW hm c
  change A = Z ⁻¹' Set.Ioo (-c) c at hA_eq_Z
  have hgauss_A : ∫ ω in A, Real.kummer1F1 (-μ) (1 / 2) (W m ω ^ 2 / (2 * (m : ℝ))) ∂P =
      Real.sqrt (2 / Real.pi) * c * Real.exp (-(c ^ 2 / 2)) *
        Real.kummer1F1 (1 - μ) (3 / 2) (c ^ 2 / 2) := by
    have hind : ∫ ω in A, Real.kummer1F1 (-μ) (1 / 2) (W m ω ^ 2 / (2 * (m : ℝ))) ∂P =
        ∫ ω, ((Set.Ioo (-c) c).indicator
          (fun x ↦ Real.kummer1F1 (-μ) (1 / 2) (x ^ 2 / 2)) ∘ Z) ω ∂P := by
      rw [← integral_indicator hA_meas]; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      rw [hA_eq_Z, Function.comp_apply]; by_cases hmem : Z ω ∈ Set.Ioo (-c) c
      · rw [Set.indicator_of_mem (show ω ∈ Z ⁻¹' Set.Ioo (-c) c from hmem),
          Set.indicator_of_mem hmem]
        congr 1; dsimp only [Z]; rw [div_pow, Real.sq_sqrt hm_pos.le]; field_simp [hm_pos.ne']
      · rw [Set.indicator_of_notMem (show ω ∉ Z ⁻¹' Set.Ioo (-c) c from hmem),
          Set.indicator_of_notMem hmem]
    have hcm : AEStronglyMeasurable ((Set.Ioo (-c) c).indicator
        (fun x : ℝ ↦ Real.kummer1F1 (-μ) (1 / 2) (x ^ 2 / 2))) (gaussianReal 0 1) :=
      (((continuous_kummer1F1 (-μ) fun _ ↦ by positivity).comp
        ((continuous_pow 2).div_const 2)).measurable.indicator measurableSet_Ioo
      ).aestronglyMeasurable
    rw [hind, hZ_law.integral_comp hcm, integral_indicator measurableSet_Ioo,
      gaussianReal_of_var_ne_zero 0 one_ne_zero,
      setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top) _ measurableSet_Ioo,
      setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
        rw [smul_eq_mul, toReal_gaussianPDF, mul_comm (gaussianPDFReal 0 1 x)]]
    exact setIntegral_Ioo_kummerM_mul_gaussianPDFReal μ hc.le
  have hkm : 0 < Real.kummer1F1 (-μ) (1 / 2) (c ^ 2 / 2) :=
    kummer1F1_pos_of_pos_of_nonneg (neg_pos.mpr hμ) (by norm_num) (by positivity)
  have hInt_A : ∫ ω in A, R ω ^ μ ∂P = (m : ℝ) ^ μ * (Real.sqrt (2 / Real.pi) *
      (Real.kummer1F1 (1 - μ) (3 / 2) (c ^ 2 / 2) / Real.kummer1F1 (-μ) (1 / 2) (c ^ 2 / 2)) *
      c * Real.exp (-(c ^ 2 / 2))) := by
    rw [hgauss_A] at hton
    have hsol : ∫ ω in A, R ω ^ μ ∂P = ((m : ℝ) ^ μ * (Real.sqrt (2 / Real.pi) * c *
        Real.exp (-(c ^ 2 / 2)) * Real.kummer1F1 (1 - μ) (3 / 2) (c ^ 2 / 2))) /
        Real.kummer1F1 (-μ) (1 / 2) (c ^ 2 / 2) := (eq_div_iff hkm.ne').mpr (by linarith)
    rw [hsol]; ring
  have hInt_Ac : ∫ ω in Aᶜ, R ω ^ μ ∂P = (m : ℝ) ^ μ * (2 * gaussianQ c) := by
    have hcongr : ∫ ω in Aᶜ, R ω ^ μ ∂P = ∫ _ in Aᶜ, (m : ℝ) ^ μ ∂P :=
      setIntegral_congr_fun hA_meas.compl fun ω hω ↦ by
        dsimp only [R, T]; rw [sqrtBoundaryStoppingTime_eq_of_ge (not_lt.mp hω), WithTop.untopD_coe]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]; congr 1
    rw [measureReal_def, show P Aᶜ = (gaussianReal 0 1) (Set.Ioo (-c) c)ᶜ by
      rw [show Aᶜ = Z ⁻¹' (Set.Ioo (-c) c)ᶜ by rw [hA_eq_Z]; rfl, ← hZ_law.map_eq,
        Measure.map_apply_of_aemeasurable hZ_law.aemeasurable measurableSet_Ioo.compl],
      ← measureReal_def, measureReal_gaussianReal_Ioo_compl hc.le]
  have hR_int : Integrable (fun ω ↦ R ω ^ μ) P :=
    (integrable_const ((m : ℝ) ^ μ)).mono' (hR_meas.pow_const μ).aestronglyMeasurable
      (hR_ge.mono fun ω hmu ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hm_pos.le.trans hmu) μ)]
        exact Real.rpow_le_rpow_of_nonpos hm_pos hmu hμ.le)
  change ∫ ω, R ω ^ μ ∂P = _; rw [← integral_add_compl hA_meas hR_int, hInt_A, hInt_Ac]; ring

/-- **Conditional Shepp moment formula** (line 1209 of `arXiv:2408.12905`): for `t ↦ W t - W m`
restarted at `0` at time `m`, `E[T_0^μ] = m^μ / M(-μ, 1/2, c^2/2)` for `μ < 0`, `m > 0`, `c > 0`. -/
theorem integral_rpow_sqrtBoundaryStoppingTime_zero_start (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {μ : ℝ} (hμ : μ < 0) {m : ℝ≥0} (hm : 0 < m)
    {c : ℝ} (hc : 0 < c) :
    ∫ ω, (((sqrtBoundaryStoppingTime (fun t ω ↦ W t ω - W m ω) m c ω).untopD (0 : ℝ≥0) :
        ℝ≥0) : ℝ) ^ μ ∂P = (m : ℝ) ^ μ / Real.kummer1F1 (-μ) (1 / 2) (c ^ 2 / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let 𝒢 : Filtration ℝ≥0 mΩ := ⟨fun u ↦ ℱ (m + u), fun _ _ huv ↦ ℱ.mono (add_le_add_right huv m),
    fun u ↦ ℱ.le (m + u)⟩; let B : ℝ≥0 → Ω → ℝ := fun u ω ↦ W (m + u) ω - W m ω
  let T₀ := sqrtBoundaryStoppingTime (fun t ω ↦ W t ω - W m ω) m c
  let τ := hittingAfter (fun u ω ↦ |B u ω| - c * Real.sqrt ((m + u : ℝ≥0) : ℝ)) (Set.Ici (0 : ℝ)) 0
  let R : Ω → ℝ := fun ω ↦ (m : ℝ) + (((τ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)
  have hB_cont : ∀ ω, Continuous (B · ω) := fun ω ↦ by have := hcont ω; dsimp only [B]; fun_prop
  have hB : IsFilteredPreBrownianReal 𝒢 B P := ⟨hW.toIsPreBrownianReal.shift m,
     fun u ↦ (hW.adapted (m + u)).sub ((hW.adapted m).mono (ℱ.mono le_self_add) le_rfl),
     fun u v huv ↦ by
      rw [show B v - B u = W (m + v) - W (m + u) by ext ω; simp only [Pi.sub_apply, B]; ring]
      exact hW.indep_sub (add_le_add_right huv m)⟩
  have hτ_st : IsStoppingTime 𝒢 τ :=
    (show Adapted 𝒢 (fun u ω ↦ |B u ω| - c * Real.sqrt ((m + u : ℝ≥0) : ℝ)) from fun u ↦
      (continuous_abs.measurable.comp (hB.adapted u)).sub measurable_const
    ).isStoppingTime_hittingAfter_of_isClosed (fun ω ↦ by have := hB_cont ω; fun_prop)
      isClosed_Ici 0
  have hT₀_eq : ∀ ω, T₀ ω = (m : WithTop ℝ≥0) + τ ω := fun ω ↦ by
    have hWω := hcont ω; apply le_antisymm
    · cases hval : τ ω with
      | top => rw [WithTop.add_top]; exact le_top
      | coe u =>
        obtain ⟨u', hu', _, hmem⟩ := isClosed_Ici.exists_hittingAfter_eq
          (show Continuous (fun u : ℝ≥0 ↦ |B u ω| - c * Real.sqrt ((m + u : ℝ≥0) : ℝ)) from by
            dsimp only [B]; fun_prop) (hval ▸ WithTop.coe_ne_top)
        obtain rfl : u = u' := WithTop.coe_injective (hval.symm.trans hu')
        rw [← WithTop.coe_add]; exact hittingAfter_le_of_mem le_self_add hmem
    · cases hval : T₀ ω with
      | top => exact le_top
      | coe t =>
        obtain ⟨t', ht', hmt', hmem⟩ := isClosed_Ici.exists_hittingAfter_eq
          (show Continuous (fun t : ℝ≥0 ↦ |W t ω - W m ω| - c * Real.sqrt (t : ℝ)) from by
            fun_prop) (hval ▸ WithTop.coe_ne_top)
        obtain rfl : t = t' := WithTop.coe_injective (hval.symm.trans ht')
        exact (add_le_add_right (hittingAfter_le_of_mem (zero_le (a := t - m))
          (by simpa [B, add_tsub_cancel_of_le hmt'] using hmem)) _).trans_eq
          (by rw [← WithTop.coe_add, add_tsub_cancel_of_le hmt'])
  have hT₀_fin : ∀ᵐ ω ∂P, T₀ ω < ⊤ := by
    rw [ae_iff]
    exact measure_mono_null (show {ω | ¬ T₀ ω < ⊤} ⊆
        {ω | ∀ k : ℕ, |W (m * (4 : ℝ≥0) ^ k) ω - W m ω| <
          c * Real.sqrt ((m * (4 : ℝ≥0) ^ k : ℝ≥0) : ℝ)} from fun ω hω k ↦
      abs_eval_lt_of_lt_sqrtBoundaryStoppingTime (W := fun t ω ↦ W t ω - W m ω)
        (le_mul_of_one_le_right (zero_le (a := m)) (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 4)))
        ((by simpa [T₀, lt_top_iff_ne_top] using hω :
          sqrtBoundaryStoppingTime (fun t ω ↦ W t ω - W m ω) m c ω = ⊤) ▸ WithTop.coe_lt_top _))
      (measure_forall_geometric_grid_eq_zero hW.toIsPreBrownianReal (W m) hm c)
  have hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤ := hT₀_fin.mono fun ω hω ↦ by
    rw [hT₀_eq ω] at hω; cases hval : τ ω with
    | top => rw [hval, WithTop.add_top] at hω; exact absurd rfl hω.ne
    | coe u => exact WithTop.coe_lt_top u
  have huT : ∀ {ω}, τ ω < ⊤ → (T₀ ω).untopD (0 : ℝ≥0) = m + (τ ω).untopD (0 : ℝ≥0) :=
    fun {ω} hfin ↦ by
      conv_lhs => rw [hT₀_eq ω, ← coe_untopD_eq hfin, ← WithTop.coe_add, WithTop.untopD_coe]
  have hton := shepp_tonelli_identity (P := P) (R := R) (X := fun _ ↦ 0)
    (measurable_const.add (measurable_coe_untopD_of_isStoppingTime hτ_st)) measurable_const
    hμ (NNReal.coe_pos.mpr hm)
    (Eventually.of_forall fun ω ↦ le_add_of_nonneg_right ((τ ω).untopD (0 : ℝ≥0)).coe_nonneg)
    (integrable_const _) fun s hs ↦ by
      have hdom : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, (u : WithTop ℝ≥0) ≤ τ ω →
          |symmExpMartingale s B u ω| ≤ Real.exp (s ^ 2 * (m : ℝ) / 2) * Real.exp (c ^ 2 / 2) :=
        Eventually.of_forall fun ω u hu ↦ by
          rw [symmExpMartingale_eq, abs_of_pos (mul_pos (Real.cosh_pos _) (Real.exp_pos _)),
            show Real.cosh (s * B u ω) * Real.exp (-(s ^ 2 * (u : ℝ) / 2)) =
              Real.exp (s ^ 2 * (m : ℝ) / 2) * (Real.cosh (s * B u ω) *
                Real.exp (-(s ^ 2 * ((m + u : ℝ≥0) : ℝ) / 2))) by
                  rw [mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring]
          exact mul_le_mul_of_nonneg_left (cosh_mul_exp_le_exp_sq_div_two (m + u).coe_nonneg
            (abs_eval_le_of_le_sqrtBoundaryStoppingTime (W := fun t ω ↦ W t ω - W m ω) (c := c)
              ((hcont ω).sub continuous_const) (by rw [sub_self, abs_zero]; positivity) le_self_add
              (by change _ ≤ T₀ ω; rw [hT₀_eq ω, WithTop.coe_add]; exact add_le_add_right hu _)))
            (Real.exp_pos _).le
      have hopt := integral_stoppedValueReal_eq_of_dominated (martingale_symmExpMartingale hB s)
        (fun ω ↦ by simp_rw [symmExpMartingale_eq]; have := hB_cont ω; fun_prop) hτ_st hτ_fin
        (exists_integrable_bound_symmExpMartingale hB hB_cont s) (integrable_const _) hdom
      have heq : (fun ω ↦ Real.cosh (s * (c * Real.sqrt (R ω))) * Real.exp (-(s ^ 2 * R ω / 2)))
          =ᵐ[P] fun ω ↦ Real.exp (-(s ^ 2 * (m : ℝ) / 2)) *
            stoppedValueReal (symmExpMartingale s B) τ ω := hτ_fin.mono fun ω hfin ↦ by
          have habs := abs_eval_untopD_sqrtBoundaryStoppingTime_eq (W := fun t ω ↦ W t ω - W m ω)
            (c := c) ((hcont ω).sub continuous_const) (by rw [sub_self, abs_zero]; positivity)
            (show T₀ ω < ⊤ by
              rw [hT₀_eq ω, ← coe_untopD_eq hfin, ← WithTop.coe_add]; exact WithTop.coe_lt_top _)
          rw [huT hfin] at habs; dsimp only [R]
          rw [stoppedValueReal_coe _ _ (coe_untopD_eq hfin).symm, symmExpMartingale_eq,
            ← Real.cosh_abs (s * B ((τ ω).untopD (0 : ℝ≥0)) ω), abs_mul, abs_of_pos hs,
            show |B _ ω| = _ from habs, NNReal.coe_add, mul_left_comm (Real.exp _), ← Real.exp_add]
          congr 2; ring
      refine ⟨(hopt.1.const_mul _).congr heq.symm, integrable_const _, ?_⟩
      rw [integral_congr_ae heq, integral_const_mul, hopt.2]
      simp [symmExpMartingale_eq, B, integral_const, probReal_univ]
  have hcongr_T₀ : ∫ ω, (((T₀ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) ^ μ ∂P = ∫ ω, R ω ^ μ ∂P :=
    integral_congr_ae (hτ_fin.mono fun ω hfin ↦ by dsimp only [R]; rw [huT hfin, NNReal.coe_add])
  have hkm : 0 < Real.kummer1F1 (-μ) (1 / 2) (c ^ 2 / 2) :=
    kummer1F1_pos_of_pos_of_nonneg (neg_pos.mpr hμ) (by norm_num) (by positivity)
  simp only [zero_pow two_ne_zero, zero_div, Real.kummer1F1_zero_right, integral_const,
    probReal_univ, smul_eq_mul, mul_one] at hton
  change ∫ ω, (((T₀ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) ^ μ ∂P = _
  rw [hcongr_T₀]; exact (eq_div_iff hkm.ne').mpr (by linarith)

/-- **Shepp's formula at `μ = -1 / 2`** (lines 1246–1250 of `arXiv:2408.12905`). -/
theorem integral_rpow_neg_half_sqrtBoundaryStoppingTime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {m : ℝ≥0} (hm : 0 < m) {c : ℝ} (hc : 0 < c) :
    ∫ ω, (((sqrtBoundaryStoppingTime W m c ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) ^ (-(1 / 2 : ℝ)) ∂P =
      (Real.sqrt (m : ℝ))⁻¹ *
        (2 * gaussianQ c + Real.sqrt (2 / Real.pi) * c * Real.exp (-(c ^ 2 / 2))) := by
  rw [integral_rpow_sqrtBoundaryStoppingTime hW hcont (by norm_num : -(1 / 2 : ℝ) < 0) hm hc,
    Real.rpow_neg m.coe_nonneg, ← Real.sqrt_eq_rpow,
    show (1 : ℝ) - -(1 / 2 : ℝ) = 3 / 2 by ring, show -(-(1 / 2 : ℝ)) = 1 / 2 by ring,
    Real.kummer1F1_self fun _ ↦ by positivity, Real.kummer1F1_self fun _ ↦ by positivity,
    div_self (Real.exp_pos _).ne', mul_one]

end SheppMoments

/-! ### 4. Expected Stopping Likelihood Ratio Approximation and Two-Sided Bounds -/

section StoppingLRApprox

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Approximate expected stopping likelihood ratio Eq. `\eqref{E(LR) stopping}`. -/
def stoppingLRApprox (m : ℝ≥0) (c : ℝ) : ℝ := (Real.sqrt (m : ℝ))⁻¹ * ((1 + c ^ 2) / c)

/-- Definitional unfolding of `stoppingLRApprox`. -/
theorem stoppingLRApprox_def (m : ℝ≥0) (c : ℝ) :
    stoppingLRApprox m c = (Real.sqrt (m : ℝ))⁻¹ * ((1 + c ^ 2) / c) := by rfl

private lemma stoppingLR_eq_inv_sqrt_mul_millsRatio_add (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {m : ℝ≥0} (hm : 0 < m) {c : ℝ} (hc : 0 < c) :
    Real.sqrt (Real.pi / 2) * Real.exp (c ^ 2 / 2) *
        ∫ ω, (((sqrtBoundaryStoppingTime W m c ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) ^
          (-(1 / 2 : ℝ)) ∂P = (Real.sqrt (m : ℝ))⁻¹ * (millsRatio c + c) := by
  rw [integral_rpow_neg_half_sqrtBoundaryStoppingTime hW hcont hm hc,
    gaussianQ_eq_millsRatio_mul_gaussianPDFReal, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp : Real.exp (c ^ 2 / 2) * Real.exp (-(c ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpi : Real.sqrt (Real.pi / 2) * (2 * (Real.sqrt (2 * Real.pi))⁻¹) = 1 := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul zero_le_two, mul_inv]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr two_pos).ne']
    linarith [Real.mul_self_sqrt zero_le_two]
  have hpi2 : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2),
      show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'], Real.sqrt_one]
  linear_combination (Real.sqrt (m : ℝ))⁻¹ * (millsRatio c *
      (Real.exp (c ^ 2 / 2) * Real.exp (-(c ^ 2 / 2)) * hpi + hexp) +
    c * (Real.exp (c ^ 2 / 2) * Real.exp (-(c ^ 2 / 2)) * hpi2 + hexp))

/-- **Strict upper bound** on the Brownian expected stopping likelihood ratio. -/
theorem stoppingLR_lt_stoppingLRApprox (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {m : ℝ≥0} (hm : 0 < m) {c : ℝ} (hc : 0 < c) :
    Real.sqrt (Real.pi / 2) * Real.exp (c ^ 2 / 2) *
        ∫ ω, (((sqrtBoundaryStoppingTime W m c ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) ^
          (-(1 / 2 : ℝ)) ∂P < stoppingLRApprox m c := by
  rw [stoppingLR_eq_inv_sqrt_mul_millsRatio_add hW hcont hm hc, stoppingLRApprox_def]
  have : c⁻¹ + c = (1 + c ^ 2) / c := by field_simp [hc.ne']
  exact mul_lt_mul_of_pos_left (by linarith [millsRatio_lt_inv hc])
    (inv_pos.mpr (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hm)))

/-- **Strict lower bound** on the Brownian expected stopping likelihood ratio. -/
theorem stoppingLR_gt_lower_bound (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {m : ℝ≥0} (hm : 0 < m) {c : ℝ} (hc : 0 < c) :
    (Real.sqrt (m : ℝ))⁻¹ * (c / (c ^ 2 + 1) + c) < Real.sqrt (Real.pi / 2) *
      Real.exp (c ^ 2 / 2) * ∫ ω, (((sqrtBoundaryStoppingTime W m c ω).untopD (0 : ℝ≥0) :
        ℝ≥0) : ℝ) ^ (-(1 / 2 : ℝ)) ∂P := by
  rw [stoppingLR_eq_inv_sqrt_mul_millsRatio_add hW hcont hm hc]
  exact mul_lt_mul_of_pos_left (add_lt_add_left (div_add_one_lt_millsRatio c) c)
    (inv_pos.mpr (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hm)))

/-- **Asymptotic equivalence as `c → +∞`** for the Brownian expected stopping likelihood ratio. -/
theorem tendsto_stoppingLR_div_stoppingLRApprox (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {m : ℝ≥0} (hm : 0 < m) :
    Tendsto (fun c : ℝ ↦ (Real.sqrt (Real.pi / 2) * Real.exp (c ^ 2 / 2) *
        ∫ ω, (((sqrtBoundaryStoppingTime W m c ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) ^
          (-(1 / 2 : ℝ)) ∂P) / stoppingLRApprox m c) atTop (𝓝 1) := by
  have hm_pos : 0 < (Real.sqrt (m : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hm))
  have hlow : Tendsto (fun c : ℝ ↦ 1 - 1 / (c ^ 2 + 1) ^ 2) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun c ↦ by dsimp only [id]; nlinarith [sq_nonneg (c - 1 / 2)]) tendsto_id))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (eventually_gt_atTop (0 : ℝ) |>.mono fun c hc ↦ ?_)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun c hc ↦ (div_le_one
      (by rw [stoppingLRApprox_def]; positivity)).mpr
      (stoppingLR_lt_stoppingLRApprox hW hcont hm hc).le)
  rw [show 1 - 1 / (c ^ 2 + 1) ^ 2 = ((Real.sqrt (m : ℝ))⁻¹ * (c / (c ^ 2 + 1) + c)) /
      stoppingLRApprox m c by
    rw [stoppingLRApprox_def]; field_simp [hm_pos.ne', hc.ne',
      (by positivity : (1 + c ^ 2) ≠ 0), (by positivity : (c ^ 2 + 1) ≠ 0)]; ring]
  exact div_le_div_of_nonneg_right (stoppingLR_gt_lower_bound hW hcont hm hc).le
    (by rw [stoppingLRApprox_def]; positivity)

end StoppingLRApprox

/-! ### 5. Positive-`μ` Root Thresholds and Concrete Wiener-Space Witness -/

section RootThresholds

/-- Exact closed form at `μ = 1`: `Real.kummer1F1 (-1) (1 / 2) (c² / 2) = 1 - c²` (root `c = 1`). -/
theorem kummerM_neg_one_half (c : ℝ) : Real.kummer1F1 (-1) (1 / 2) (c ^ 2 / 2) = 1 - c ^ 2 := by
  have hfin : HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval (-1 : ℝ) /
      ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (n ! : ℝ)) * (c ^ 2 / 2) ^ n)
      (∑ n ∈ Finset.range 2, (ascPochhammer ℝ n).eval (-1 : ℝ) /
        ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (n ! : ℝ)) * (c ^ 2 / 2) ^ n) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      have hp : (ascPochhammer ℝ n).eval (-1 : ℝ) = 0 := by
        rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨1, by rw [Finset.mem_range] at hn; omega,
          by norm_num⟩
      simp [hp]
  rw [(real_hasSum_kummer1F1 (-1 : ℝ) (b := (1 / 2 : ℝ)) (fun _ ↦ by positivity)
    (c ^ 2 / 2)).unique hfin, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, mul_one, div_one]; ring

/-- `c ↦ Real.kummer1F1 (-(1 / 2)) (1 / 2) (c² / 2)` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_kummerM_neg_half :
    StrictAntiOn (fun c : ℝ ↦ Real.kummer1F1 (-(1 / 2)) (1 / 2) (c ^ 2 / 2)) (Set.Ici (0 : ℝ)) := by
  have hmono : StrictMonoOn (fun z : ℝ ↦ -Real.kummer1F1 (-(1 / 2)) (1 / 2) z) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_kummer1F1 (-(1 / 2)) fun _ ↦ by positivity).neg.continuousOn
      fun z hz ↦ by
        rw [(hasDerivAt_kummer1F1 (-(1 / 2)) (fun _ ↦ by positivity) z).fun_neg.deriv]
        have hpos : 0 < Real.kummer1F1 (-(1 / 2) + 1) (1 / 2 + 1) z :=
          kummer1F1_pos_of_pos_of_nonneg (by norm_num) (by norm_num)
            (le_of_lt (by simpa [interior_Ici] using hz))
        linarith [show -(1 / 2 : ℝ) / (1 / 2 : ℝ) = -1 by norm_num]
  exact fun _ hx _ hy hxy ↦ neg_lt_neg_iff.mp (hmono (Set.mem_Ici.mpr (by positivity))
    (Set.mem_Ici.mpr (by positivity)) (by nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]))

private lemma kummerM_neg_half_eq_one_sub_tsum (z : ℝ) :
    HasSum (fun k : ℕ ↦ z ^ (k + 1) / ((2 * ((k + 1 : ℕ) : ℝ) - 1) * ((k + 1)! : ℝ)))
      (1 - Real.kummer1F1 (-(1 / 2)) (1 / 2) z) := by
  have hratio : ∀ k : ℕ, 1 ≤ k →
      (ascPochhammer ℝ k).eval (-(1 / 2 : ℝ)) / (ascPochhammer ℝ k).eval (1 / 2 : ℝ) =
        -(1 / (2 * (k : ℝ) - 1)) := fun k hk ↦ by
    induction k with | zero => omega | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
      · simp [ascPochhammer_one]; norm_num
      · rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, ih hm,
          show (2 * ((m + 1 : ℕ) : ℝ) - 1) = 2 * (m : ℝ) + 1 by push_cast; ring]
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        field_simp [(by linarith : (2 * (m : ℝ) - 1) ≠ 0), (by positivity : (1 / 2 : ℝ) + m ≠ 0),
          (by linarith : (2 * (m : ℝ) + 1) ≠ 0)]; ring
  have hshift := (hasSum_nat_add_iff' 1).mpr
    (real_hasSum_kummer1F1 (-(1 / 2)) (b := (1 / 2 : ℝ)) (fun _ ↦ by positivity) z).neg
  simp only [Finset.sum_range_one, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero,
    Nat.cast_one, pow_zero, mul_one, div_one] at hshift
  rw [show -Real.kummer1F1 (-(1 / 2)) (1 / 2) z - -1 = 1 - Real.kummer1F1 (-(1 / 2)) (1 / 2) z
    by ring] at hshift; refine hshift.congr_fun fun k ↦ ?_
  rw [show (ascPochhammer ℝ (k + 1)).eval (-(1 / 2 : ℝ)) /
      ((ascPochhammer ℝ (k + 1)).eval (1 / 2 : ℝ) * ((k + 1)! : ℝ)) =
      (ascPochhammer ℝ (k + 1)).eval (-(1 / 2 : ℝ)) /
        (ascPochhammer ℝ (k + 1)).eval (1 / 2 : ℝ) / ((k + 1)! : ℝ) by ring,
    hratio (k + 1) (Nat.succ_le_succ (Nat.zero_le k))]
  have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  field_simp [Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero,
    (by linarith : (2 * ((k + 1 : ℕ) : ℝ) - 1) ≠ 0)]

/-- **Unique positive root of `M(-1/2, 1/2, c²/2)` in `(1.3069, 1.3070)`**
(lines 1230–1234 of `arXiv:2408.12905v2`, matching Abramowitz & Stegun's `1.3069` threshold to
four decimal places). -/
theorem existsUnique_root_kummerM_neg_half :
    ∃! c₀ : ℝ, 0 < c₀ ∧ Real.kummer1F1 (-(1 / 2)) (1 / 2) (c₀ ^ 2 / 2) = 0 ∧
      c₀ ∈ Set.Ioo (13069 / 10000 : ℝ) (13070 / 10000 : ℝ) := by
  let f : ℝ → ℝ := fun c ↦ Real.kummer1F1 (-(1 / 2)) (1 / 2) (c ^ 2 / 2)
  let term : ℝ → ℕ → ℝ := fun z k ↦ z ^ (k + 1) / ((2 * ((k + 1 : ℕ) : ℝ) - 1) * ((k + 1)! : ℝ))
  have hf_hi : f (13070 / 10000) < 0 := by
    let z : ℝ := (13070 / 10000 : ℝ) ^ 2 / 2
    have hle := sum_le_hasSum (Finset.range 6) (fun k _ ↦ div_nonneg (pow_nonneg (by positivity) _)
      (mul_nonneg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]) (Nat.cast_nonneg _)))
      (kummerM_neg_half_eq_one_sub_tsum z)
    have : (1 : ℝ) < ∑ k ∈ Finset.range 6, term z k := by
      simp only [term, z, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    dsimp only [f]; linarith
  have hf_lo : 0 < f (13069 / 10000) := by
    let z : ℝ := (13069 / 10000 : ℝ) ^ 2 / 2; have htail_bd := hasSum_le (fun j : ℕ ↦ by
      have hfac : 5040 * 7 ^ j ≤ (j + 6 + 1)! := by
        induction j with | zero => norm_num [Nat.factorial] | succ m ih =>
          rw [show m + 1 + 6 + 1 = (m + 6 + 1) + 1 by omega, Nat.factorial_succ, pow_succ]
          nlinarith
      have hden : (65520 : ℝ) * (7 : ℝ) ^ j ≤
          (2 * ((j + 6 + 1 : ℕ) : ℝ) - 1) * ((j + 6 + 1)! : ℝ) := by
        have h13 : (13 : ℝ) ≤ 2 * ((j + 6 + 1 : ℕ) : ℝ) - 1 := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
        linarith [mul_le_mul h13 (by exact_mod_cast hfac : (5040 : ℝ) * 7 ^ j ≤ ((j + 6 + 1)! : ℝ))
          (by positivity) (by linarith)]
      calc term z (j + 6) ≤ 1 / ((65520 : ℝ) * (7 : ℝ) ^ j) := div_le_div₀ zero_le_one
            (pow_le_one₀ (by norm_num [z]) (by norm_num [z])) (by positivity) hden
        _ = (1 / 65520 : ℝ) * (1 / 7 : ℝ) ^ j := by rw [one_div_pow]; ring)
      ((hasSum_nat_add_iff' 6).mpr (kummerM_neg_half_eq_one_sub_tsum z))
      ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 65520 : ℝ))
    have : (∑ k ∈ Finset.range 6, term z k) + (1 / 65520 : ℝ) * (1 - (1 / 7 : ℝ))⁻¹ < 1 := by
      simp only [term, z, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    dsimp only [f]; linarith
  obtain ⟨c₀, hc₀_Icc, hc₀_eq⟩ := intermediate_value_Icc' (f := f)
    (by norm_num : (13069 / 10000 : ℝ) ≤ 13070 / 10000)
    ((continuous_kummer1F1 (-(1 / 2)) fun _ ↦ by positivity).comp
      ((continuous_pow 2).div_const 2)).continuousOn ⟨hf_hi.le, hf_lo.le⟩
  have hc₀_Ioo : c₀ ∈ Set.Ioo (13069 / 10000 : ℝ) (13070 / 10000 : ℝ) :=
    ⟨lt_of_le_of_ne hc₀_Icc.1 (by rintro rfl; linarith),
     lt_of_le_of_ne hc₀_Icc.2 (by rintro rfl; linarith)⟩
  refine ⟨c₀, ⟨lt_trans (by norm_num) hc₀_Ioo.1, hc₀_eq, hc₀_Ioo⟩, fun c₁ ⟨hc₁_pos, hc₁_eq, _⟩ ↦
    strictAntiOn_kummerM_neg_half.injOn hc₁_pos.le (lt_trans (by norm_num) hc₀_Ioo.1).le
      (hc₁_eq.trans hc₀_eq.symm)⟩

section FirstMomentDichotomy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma setIntegral_Ioo_sq_sub_one_mul_gaussianPDFReal {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in Set.Ioo (-c) c, (x ^ 2 - 1) * gaussianPDFReal 0 1 x =
      -Real.sqrt (2 / Real.pi) * c * Real.exp (-(c ^ 2 / 2)) := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ -v * Real.exp (-(v ^ 2 / 2)))
      ((u ^ 2 - 1) * Real.exp (-(u ^ 2 / 2))) u := fun u ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-u) u :=
      (((hasDerivAt_pow 2 u).div_const 2).fun_neg).congr_deriv (by ring)
    exact ((hasDerivAt_id u).fun_neg.mul hsq.exp).congr_deriv (by simp only [id_eq]; ring)
  have hcont_f : Continuous (fun v : ℝ ↦ (v ^ 2 - 1) * Real.exp (-(v ^ 2 / 2))) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    (hcont_f.intervalIntegrable (μ := volume) (-c) c)
  have hsqrt_id : (Real.sqrt (2 * Real.pi))⁻¹ * 2 = Real.sqrt (2 / Real.pi) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    exact (Real.sq_sqrt zero_le_two).symm
  rw [setIntegral_congr_fun measurableSet_Ioo (fun x _ ↦ by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_left_comm]),
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), hftc, neg_neg, neg_sq,
    show -c * Real.exp (-(c ^ 2 / 2)) - c * Real.exp (-(c ^ 2 / 2)) =
      -(2 * (c * Real.exp (-(c ^ 2 / 2)))) by ring,
    mul_neg, ← mul_assoc, hsqrt_id]; ring

private lemma setIntegral_sq_sub_eval_m (hW : IsFilteredPreBrownianReal ℱ W P)
    {m : ℝ≥0} (hm : 0 < m) {c : ℝ} (hc : 0 ≤ c) :
    ∫ ω in {ω | |W m ω| < c * Real.sqrt (m : ℝ)}, (W m ω ^ 2 - (m : ℝ)) ∂P =
      -(m : ℝ) * (Real.sqrt (2 / Real.pi) * c * Real.exp (-(c ^ 2 / 2))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := NNReal.coe_pos.mpr hm
  let A : Set Ω := {ω | |W m ω| < c * Real.sqrt (m : ℝ)}
  have hA_meas : MeasurableSet A :=
    ℱ.le m A (measurableSet_lt (continuous_abs.measurable.comp (hW.adapted m)) measurable_const)
  let Z : Ω → ℝ := fun ω ↦ W m ω / Real.sqrt (m : ℝ)
  obtain ⟨hZ_law, hA_eq_Z⟩ := hasLaw_eval_div_sqrt hW hm c
  change A = Z ⁻¹' Set.Ioo (-c) c at hA_eq_Z
  have hind : ∫ ω in A, (W m ω ^ 2 - (m : ℝ)) ∂P =
      (m : ℝ) * ∫ ω, ((Set.Ioo (-c) c).indicator (fun x ↦ x ^ 2 - 1) ∘ Z) ω ∂P := by
    rw [← integral_const_mul, ← integral_indicator hA_meas]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply]; rw [hA_eq_Z]
    by_cases hmem : Z ω ∈ Set.Ioo (-c) c
    · rw [Set.indicator_of_mem (show ω ∈ Z ⁻¹' Set.Ioo (-c) c from hmem),
        Set.indicator_of_mem hmem]
      dsimp only [Z]; rw [div_pow, Real.sq_sqrt hm_pos.le]; field_simp [hm_pos.ne']
    · rw [Set.indicator_of_notMem (show ω ∉ Z ⁻¹' Set.Ioo (-c) c from hmem),
        Set.indicator_of_notMem hmem, mul_zero]
  have hcm : AEStronglyMeasurable
      ((Set.Ioo (-c) c).indicator (fun x : ℝ ↦ x ^ 2 - 1)) (gaussianReal 0 1) :=
    (((continuous_pow 2).sub continuous_const).measurable.indicator
      measurableSet_Ioo).aestronglyMeasurable
  rw [hind, hZ_law.integral_comp hcm, integral_indicator measurableSet_Ioo,
    gaussianReal_of_var_ne_zero 0 one_ne_zero,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top) _ measurableSet_Ioo,
    setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
      rw [smul_eq_mul, toReal_gaussianPDF, mul_comm (gaussianPDFReal 0 1 x)],
    setIntegral_Ioo_sq_sub_one_mul_gaussianPDFReal hc]; ring

private lemma exists_integrable_bound_sq_sub
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω)) (K : ℝ≥0) :
    ∃ Z : Ω → ℝ, Integrable Z P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ K → |W t ω ^ 2 - (t : ℝ)| ≤ Z ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Zm, hZm_int, hZm_bd⟩ := exists_integrable_bound_symmExpMartingale hW hcont 1 K
  refine ⟨fun ω ↦ 2 * Real.exp ((K : ℝ) / 2) * Zm ω + (K : ℝ),
    (hZm_int.const_mul _).add (integrable_const _), ?_⟩
  filter_upwards [hZm_bd] with ω hZm t ht
  have hsq_cosh : W t ω ^ 2 / 2 ≤ Real.cosh (W t ω) := by
    have hsum := sum_le_hasSum (Finset.range 2)
      (fun n _ ↦ div_nonneg (Even.pow_nonneg ⟨n, by ring⟩ _) (Nat.cast_nonneg _))
      (Real.hasSum_cosh (W t ω))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum; linarith
  have hsymm : Real.cosh (W t ω) =
      Real.exp ((t : ℝ) / 2) * symmExpMartingale 1 W t ω := by
    rw [symmExpMartingale_eq, one_mul, one_pow, one_mul, mul_left_comm, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, mul_one]
  have hexp_le : Real.exp ((t : ℝ) / 2) ≤ Real.exp ((K : ℝ) / 2) :=
    Real.exp_le_exp.mpr (by linarith [NNReal.coe_le_coe.mpr ht])
  have hsymm_nn : 0 ≤ symmExpMartingale 1 W t ω := by rw [symmExpMartingale_eq]; positivity
  have hW2 : W t ω ^ 2 ≤ 2 * Real.exp ((K : ℝ) / 2) * Zm ω := by
    have h1 : symmExpMartingale 1 W t ω ≤ Zm ω := (le_abs_self _).trans (hZm t ht)
    have h2 : Real.exp ((t : ℝ) / 2) * symmExpMartingale 1 W t ω ≤
        Real.exp ((K : ℝ) / 2) * Zm ω :=
      mul_le_mul hexp_le h1 hsymm_nn (Real.exp_pos _).le
    linarith
  have htK : (t : ℝ) ≤ (K : ℝ) := NNReal.coe_le_coe.mpr ht
  exact (abs_sub _ _).trans
    (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg t.coe_nonneg]; linarith)

private lemma measurableSet_sigma_const_Iio (hW : IsFilteredPreBrownianReal ℱ W P)
    (m : ℝ≥0) (c : ℝ) :
    MeasurableSet[(isStoppingTime_const ℱ m).measurableSpace]
      {ω | |W m ω| < c * Real.sqrt (m : ℝ)} := by
  let A : Set Ω := {ω | |W m ω| < c * Real.sqrt (m : ℝ)}
  have hA_ℱm : MeasurableSet[ℱ m] A :=
    measurableSet_lt (continuous_abs.measurable.comp (hW.adapted m)) measurable_const
  refine ((isStoppingTime_const ℱ m).measurableSet A).mpr ⟨le_iSup (fun t ↦ ℱ t) m A hA_ℱm,
    fun t ↦ ?_⟩
  by_cases hmt : m ≤ t
  · convert ℱ.mono hmt A hA_ℱm
    ext ω; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, WithTop.coe_le_coe.mpr hmt⟩⟩
  · convert @MeasurableSet.empty Ω (ℱ t)
    ext ω; exact ⟨fun h ↦ hmt (WithTop.coe_le_coe.mp h.2), False.elim⟩

private lemma setIntegral_sq_sub_stopped_of_integrable (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {m : ℝ≥0} (hm : 0 < m) {c : ℝ} (hc : 0 ≤ c)
    (hR_int : Integrable
      (fun ω ↦ (((sqrtBoundaryStoppingTime W m c ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) P) :
    ∫ ω in {ω | |W m ω| < c * Real.sqrt (m : ℝ)},
        (c ^ 2 - 1) * (((sqrtBoundaryStoppingTime W m c ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) ∂P =
      -(m : ℝ) * (Real.sqrt (2 / Real.pi) * c * Real.exp (-(c ^ 2 / 2))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let T := sqrtBoundaryStoppingTime W m c
  let R : Ω → ℝ := fun ω ↦ (((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ W t ω ^ 2 - (t : ℝ)
  let A : Set Ω := {ω | |W m ω| < c * Real.sqrt (m : ℝ)}
  have hA_ℱm : MeasurableSet[ℱ m] A :=
    measurableSet_lt (continuous_abs.measurable.comp (hW.adapted m)) measurable_const
  have hA_meas : MeasurableSet A := ℱ.le m A hA_ℱm
  obtain ⟨Zm, hZm_int, hZm_bd⟩ := exists_integrable_bound_sq_sub hW hcont m
  have hT_fin : ∀ᵐ ω ∂P, T ω < ⊤ := ae_sqrtBoundaryStoppingTime_lt_top hW.toIsPreBrownianReal hm c
  have hdom_A : ∀ᵐ ω ∂(P.restrict A), ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ T ω → |M t ω| ≤ (c ^ 2 + 1) * R ω + Zm ω := by
    rw [ae_restrict_iff' hA_meas]; filter_upwards [hZm_bd, hT_fin] with ω hZm hfin hω t ht
    rcases le_or_gt m t with hmt | htm
    · have habs := abs_eval_le_of_le_sqrtBoundaryStoppingTime (hcont ω) hω hmt ht
      have hW2 : W t ω ^ 2 ≤ c ^ 2 * (t : ℝ) := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rwa [sq_abs, mul_pow, Real.sq_sqrt t.coe_nonneg] at hsq
      have htR : (t : ℝ) ≤ R ω := NNReal.coe_le_coe.mpr
        (WithTop.coe_le_coe.mp ((coe_untopD_eq hfin).symm ▸ ht))
      have hM_abs : |M t ω| ≤ (c ^ 2 + 1) * R ω :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg t.coe_nonneg]
          nlinarith [sq_nonneg c])
      exact hM_abs.trans (le_add_of_nonneg_right ((abs_nonneg _).trans (hZm 0 (zero_le (a := m)))))
    · have hR_nn : 0 ≤ (c ^ 2 + 1) * R ω := mul_nonneg (by positivity) ((T ω).untopD 0).coe_nonneg
      exact (hZm t htm.le).trans (le_add_of_nonneg_left hR_nn)
  have hopt := setIntegral_stoppedValueReal_eq_of_le_of_dominated
    hW.martingale_sq_sub
    (fun ω ↦ by have := hcont ω; fun_prop)
    (isStoppingTime_const ℱ m) (isStoppingTime_sqrtBoundaryStoppingTime hW.adapted hcont m c)
    (le_sqrtBoundaryStoppingTime W m c) (measurableSet_sigma_const_Iio hW m c)
    (ae_restrict_of_ae hT_fin) (exists_integrable_bound_sq_sub hW hcont)
    (((hR_int.const_mul (c ^ 2 + 1)).add hZm_int).integrableOn) hdom_A
  have heq : (fun ω ↦ (c ^ 2 - 1) * R ω) =ᵐ[P.restrict A] stoppedValueReal M T := by
    filter_upwards [ae_restrict_of_ae hT_fin, ae_restrict_mem hA_meas] with ω hfin hω
    rw [stoppedValueReal_coe _ _ (coe_untopD_eq hfin).symm]
    dsimp only [M, R]
    have habs := abs_eval_untopD_sqrtBoundaryStoppingTime_eq (hcont ω) hω hfin
    have hsq := congrArg (· ^ 2) habs
    rw [sq_abs, mul_pow, Real.sq_sqrt ((T ω).untopD 0).coe_nonneg] at hsq
    change (c ^ 2 - 1) * (((T ω).untopD 0 : ℝ≥0) : ℝ) =
      W ((T ω).untopD 0) ω ^ 2 - (((T ω).untopD 0 : ℝ≥0) : ℝ)
    rw [hsq]; ring
  have hσ_eq : stoppedValueReal M (fun _ ↦ (m : WithTop ℝ≥0)) = M m :=
    funext fun _ ↦ stoppedValueReal_coe _ _ rfl
  rw [integral_congr_ae heq, hopt.2.2, hσ_eq]
  exact setIntegral_sq_sub_eval_m hW hm hc

/-- **Infinite mean stopping time for $c \ge 1$** (`LRvsPvalR2.tex`, lines 704–707 & 1232–1234):
for $m > 0$ and $c \ge 1$, the Brownian square-root stopping time is not $P$-integrable. -/
theorem not_integrable_sqrtBoundaryStoppingTime_of_one_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {m : ℝ≥0} (hm : 0 < m) {c : ℝ} (hc : 1 ≤ c) :
    ¬ Integrable (fun ω ↦ (((sqrtBoundaryStoppingTime W m c ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) P := by
  intro hR_int
  have h0c : 0 < c := zero_lt_one.trans_le hc
  have heq := setIntegral_sq_sub_stopped_of_integrable hW hcont hm h0c.le hR_int
  have hnn : 0 ≤ ∫ ω in {ω | |W m ω| < c * Real.sqrt (m : ℝ)},
      (c ^ 2 - 1) * (((sqrtBoundaryStoppingTime W m c ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) ∂P :=
    setIntegral_nonneg (ℱ.le m _ (measurableSet_lt
      (continuous_abs.measurable.comp (hW.adapted m)) measurable_const)) fun ω _ ↦
        mul_nonneg (by nlinarith) ((sqrtBoundaryStoppingTime W m c ω).untopD 0).coe_nonneg
  have hneg : -(m : ℝ) * (Real.sqrt (2 / Real.pi) * c * Real.exp (-(c ^ 2 / 2))) < 0 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := NNReal.coe_pos.mpr hm
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hm_pos) (by positivity)
  linarith

/-- **Divergence of Lebesgue expectation $\mathbb{E}[T] = \infty$ for $c \ge 1$**. -/
theorem lintegral_sqrtBoundaryStoppingTime_eq_top_of_one_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {m : ℝ≥0} (hm : 0 < m) {c : ℝ} (hc : 1 ≤ c) :
    ∫⁻ ω, ENNReal.ofReal
      (((sqrtBoundaryStoppingTime W m c ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) ∂P = ⊤ := by
  by_contra hne_top
  let R : Ω → ℝ := fun ω ↦ (((sqrtBoundaryStoppingTime W m c ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)
  have hR_meas : Measurable R := measurable_coe_untopD_of_isStoppingTime
    (isStoppingTime_sqrtBoundaryStoppingTime hW.adapted hcont m c)
  have hR_nn : 0 ≤ᵐ[P] R := Eventually.of_forall fun ω ↦ ((sqrtBoundaryStoppingTime W m c ω).untopD
    0).coe_nonneg
  exact not_integrable_sqrtBoundaryStoppingTime_of_one_le hW hcont hm hc
    ⟨hR_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hR_nn).mpr (lt_top_iff_ne_top.mpr
      hne_top)⟩

/-- **First-moment dichotomy (`LRvsPvalR2.tex`, line 1233)**: for $m > 0$ and $c > 0$,
$T = \inf\{t \ge m : |W_t| \ge c\sqrt{t}\}$ is integrable if and only if $c < 1$. -/
theorem integrable_sqrtBoundaryStoppingTime_iff_lt_one (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {m : ℝ≥0} (hm : 0 < m) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ω ↦ (((sqrtBoundaryStoppingTime W m c ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) P ↔
      c < 1 := by
  refine ⟨fun hint ↦ by_contra fun hge ↦
      not_integrable_sqrtBoundaryStoppingTime_of_one_le hW hcont hm (not_lt.mp hge) hint,
    fun hlt ↦ ?_⟩
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let T := sqrtBoundaryStoppingTime W m c
  let R : Ω → ℝ := fun ω ↦ (((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ W t ω ^ 2 - (t : ℝ)
  let A : Set Ω := {ω | |W m ω| < c * Real.sqrt (m : ℝ)}
  have hA_ℱm : MeasurableSet[ℱ m] A :=
    measurableSet_lt (continuous_abs.measurable.comp (hW.adapted m)) measurable_const
  have hA_meas : MeasurableSet A := ℱ.le m A hA_ℱm
  have hR_meas : Measurable R := measurable_coe_untopD_of_isStoppingTime
    (isStoppingTime_sqrtBoundaryStoppingTime hW.adapted hcont m c)
  have hT_fin : ∀ᵐ ω ∂P, T ω < ⊤ := ae_sqrtBoundaryStoppingTime_lt_top hW.toIsPreBrownianReal hm c
  let N₀ : ℕ := ⌈(m : ℝ)⌉₊
  let B : ℝ := ((m : ℝ) * (Real.sqrt (2 / Real.pi) * c * Real.exp (-(c ^ 2 / 2)))) / (1 - c ^ 2)
  have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith
  have hbd_N : ∀ k : ℕ, ∫⁻ ω in A, ENNReal.ofReal (min (R ω) ((N₀ + k : ℕ) : ℝ)) ∂P ≤
      ENNReal.ofReal B := fun k ↦ by
    let Nk : ℝ≥0 := ((N₀ + k : ℕ) : ℝ≥0)
    have hmNk : m ≤ Nk := NNReal.coe_le_coe.mp
      ((Nat.le_ceil (m : ℝ)).trans (Nat.cast_le.mpr (Nat.le_add_right N₀ k)))
    obtain ⟨ZK, hZK_int, hZK_bd⟩ := exists_integrable_bound_sq_sub hW hcont Nk
    have hopt := setIntegral_stoppedValue_min_eq_of_le_of_dominated
      hW.martingale_sq_sub
      (fun ω ↦ by have := hcont ω; fun_prop)
      (isStoppingTime_const ℱ m) (isStoppingTime_sqrtBoundaryStoppingTime hW.adapted hcont m c)
      (le_sqrtBoundaryStoppingTime W m c) Nk hZK_int hZK_bd (measurableSet_sigma_const_Iio hW m c)
    have hσ_eq : (fun ω ↦ stoppedValue M
        (fun _ ↦ min (m : WithTop ℝ≥0) (Nk : WithTop ℝ≥0)) ω) = M m :=
      funext fun ω ↦ by
        rw [min_eq_left (WithTop.coe_le_coe.mpr hmNk)]; rfl
    have hpt_le : ∀ᵐ ω ∂(P.restrict A),
        stoppedValue M (fun ω' ↦ min (T ω') (Nk : WithTop ℝ≥0)) ω ≤
          -(1 - c ^ 2) * min (R ω) ((N₀ + k : ℕ) : ℝ) := by
      filter_upwards [ae_restrict_of_ae hT_fin, ae_restrict_mem hA_meas] with ω hfin hω
      cases hval : T ω with
      | top => exact absurd hval hfin.ne
      | coe u =>
        have hmu : m ≤ u := WithTop.coe_le_coe.mp (hval ▸ le_sqrtBoundaryStoppingTime W m c ω)
        have hmin_eq : min (T ω) (Nk : WithTop ℝ≥0) = ((min u Nk : ℝ≥0) : WithTop ℝ≥0) := by
          rw [hval, ← WithTop.coe_min]
        have hval_stop : stoppedValue M (fun ω' ↦ min (T ω') (Nk : WithTop ℝ≥0)) ω =
            M (min u Nk) ω := by
          rw [stoppedValue, hmin_eq]; rfl
        rw [hval_stop]; dsimp only [M, R]; rw [hval, WithTop.untopD_coe]
        have habs := abs_eval_le_of_le_sqrtBoundaryStoppingTime (hcont ω) hω (le_min hmu hmNk)
          (by change _ ≤ T ω; rw [hval]; exact WithTop.coe_le_coe.mpr (min_le_left u Nk))
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs, mul_pow, Real.sq_sqrt (min u Nk).coe_nonneg] at hsq
        have hcoe_min : ((min u Nk : ℝ≥0) : ℝ) = min (u : ℝ) ((N₀ + k : ℕ) : ℝ) := by
          dsimp only [Nk]; exact NNReal.coe_min u ((N₀ + k : ℕ) : ℝ≥0)
        rw [← hcoe_min]; linarith
    have hmin_int : IntegrableOn (fun ω ↦ min (R ω) ((N₀ + k : ℕ) : ℝ)) A P := by
      refine (integrable_const ((N₀ + k : ℕ) : ℝ)).mono'
        (hR_meas.min measurable_const).aestronglyMeasurable ?_
      exact Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min ((T ω).untopD 0).coe_nonneg (Nat.cast_nonneg _))]
        exact min_le_right _ _
    have hint_le := integral_mono_ae hopt.1 (hmin_int.const_mul (-(1 - c ^ 2))) hpt_le
    rw [hopt.2.2, hσ_eq, setIntegral_sq_sub_eval_m hW hm hc.le, integral_const_mul] at hint_le
    have hreal_bd : ∫ ω in A, min (R ω) ((N₀ + k : ℕ) : ℝ) ∂P ≤ B := by
      dsimp only [B]; rw [le_div_iff₀ h1mc2]; linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hmin_int (Eventually.of_forall fun ω ↦
      le_min ((T ω).untopD 0).coe_nonneg (Nat.cast_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hreal_bd
  have hmono_k : Monotone (fun k : ℕ ↦ fun ω : Ω ↦
      ENNReal.ofReal (min (R ω) ((N₀ + k : ℕ) : ℝ))) :=
    fun i j hij ω ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr (by omega)))
  have hsup_eq : (⨆ k : ℕ, ∫⁻ ω in A, ENNReal.ofReal (min (R ω) ((N₀ + k : ℕ) : ℝ)) ∂P) =
      ∫⁻ ω in A, ENNReal.ofReal (R ω) ∂P := by
    rw [← lintegral_iSup (fun k ↦ by fun_prop) hmono_k]
    refine lintegral_congr fun ω ↦ le_antisymm
      (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (R ω)
    refine le_iSup_of_le k ?_
    rw [min_eq_left (hk.trans (Nat.cast_le.mpr (Nat.le_add_left k N₀)))]
  have hfin_A : ∫⁻ ω in A, ENNReal.ofReal (R ω) ∂P < ⊤ := by
    rw [← hsup_eq]
    exact lt_of_le_of_lt (iSup_le hbd_N) ENNReal.ofReal_lt_top
  have hint_A : IntegrableOn R A P :=
    ⟨hR_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun ω ↦ ((T ω).untopD 0).coe_nonneg)).mpr hfin_A⟩
  have hint_Ac : IntegrableOn R Aᶜ P := by
    refine (integrable_const (m : ℝ)).integrableOn.congr_fun (fun ω hω ↦ ?_) hA_meas.compl
    dsimp only [R, T]; rw [sqrtBoundaryStoppingTime_eq_of_ge (not_lt.mp hω), WithTop.untopD_coe]
  simpa [Set.union_compl_self] using hint_A.union hint_Ac

/-- **Shepp's unconditional first-moment formula (`\eqref{Shepp}` at $\mu = 1$)** for $m > 0$ and
$0 < c < 1$. -/
theorem integral_sqrtBoundaryStoppingTime_of_lt_one (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {m : ℝ≥0} (hm : 0 < m) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    ∫ ω, (((sqrtBoundaryStoppingTime W m c ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) ∂P =
      (m : ℝ) * (2 * gaussianQ c +
        Real.sqrt (2 / Real.pi) * (1 / (1 - c ^ 2)) * c * Real.exp (-(c ^ 2 / 2))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hm_pos : (0 : ℝ) < (m : ℝ) := NNReal.coe_pos.mpr hm
  let T := sqrtBoundaryStoppingTime W m c
  let R : Ω → ℝ := fun ω ↦ (((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)
  let A : Set Ω := {ω | |W m ω| < c * Real.sqrt (m : ℝ)}
  have hA_meas : MeasurableSet A :=
    ℱ.le m A (measurableSet_lt (continuous_abs.measurable.comp (hW.adapted m)) measurable_const)
  have hR_int : Integrable R P :=
    (integrable_sqrtBoundaryStoppingTime_iff_lt_one hW hcont hm hc0).mpr hc1
  have hInt_mul := setIntegral_sq_sub_stopped_of_integrable hW hcont hm hc0.le hR_int
  rw [integral_const_mul] at hInt_mul
  have h1mc2 : 1 - c ^ 2 ≠ 0 := by nlinarith
  have hInt_A : ∫ ω in A, R ω ∂P = (m : ℝ) *
      (Real.sqrt (2 / Real.pi) * (1 / (1 - c ^ 2)) * c * Real.exp (-(c ^ 2 / 2))) := by
    have hsol : (1 - c ^ 2) * ∫ ω in A, R ω ∂P =
        (m : ℝ) * (Real.sqrt (2 / Real.pi) * c * Real.exp (-(c ^ 2 / 2))) := by linarith
    calc ∫ ω in A, R ω ∂P = ((m : ℝ) * (Real.sqrt (2 / Real.pi) * c * Real.exp (-(c ^ 2 / 2)))) /
            (1 - c ^ 2) := (eq_div_iff h1mc2).mpr (by linarith)
      _ = _ := by ring
  let Z : Ω → ℝ := fun ω ↦ W m ω / Real.sqrt (m : ℝ)
  obtain ⟨hZ_law, hA_eq_Z⟩ := hasLaw_eval_div_sqrt hW hm c
  change A = Z ⁻¹' Set.Ioo (-c) c at hA_eq_Z
  have hInt_Ac : ∫ ω in Aᶜ, R ω ∂P = (m : ℝ) * (2 * gaussianQ c) := by
    have hcongr : ∫ ω in Aᶜ, R ω ∂P = ∫ _ in Aᶜ, (m : ℝ) ∂P :=
      setIntegral_congr_fun hA_meas.compl fun ω hω ↦ by
        dsimp only [R, T]; rw [sqrtBoundaryStoppingTime_eq_of_ge (not_lt.mp hω), WithTop.untopD_coe]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]; congr 1
    rw [measureReal_def, show P Aᶜ = (gaussianReal 0 1) (Set.Ioo (-c) c)ᶜ by
      rw [show Aᶜ = Z ⁻¹' (Set.Ioo (-c) c)ᶜ by rw [hA_eq_Z]; rfl, ← hZ_law.map_eq,
        Measure.map_apply_of_aemeasurable hZ_law.aemeasurable measurableSet_Ioo.compl],
      ← measureReal_def, measureReal_gaussianReal_Ioo_compl hc0.le]
  change ∫ ω, R ω ∂P = _; rw [← integral_add_compl hA_meas hR_int, hInt_A, hInt_Ac]; ring

end FirstMomentDichotomy

/-- **Concrete Wiener-space witness**: instantiation of Shepp's `μ = -1 / 2` formula on
`gluedWienerProcess` under `wienerGluedMeasure`. -/
theorem integral_rpow_neg_half_sqrtBoundaryStoppingTime_gluedWienerProcess
    {m : ℝ≥0} (hm : 0 < m) {c : ℝ} (hc : 0 < c) :
    ∫ ω, (((sqrtBoundaryStoppingTime gluedWienerProcess m c ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) ^
        (-(1 / 2 : ℝ)) ∂wienerGluedMeasure = (Real.sqrt (m : ℝ))⁻¹ *
      (2 * gaussianQ c + Real.sqrt (2 / Real.pi) * c * Real.exp (-(c ^ 2 / 2))) := by
  have : IsProbabilityMeasure wienerGluedMeasure := isProbabilityMeasure_wienerGluedMeasure
  exact integral_rpow_neg_half_sqrtBoundaryStoppingTime isFilteredPreBrownianReal_wienerGlued
    continuous_gluedWienerProcess hm hc

end RootThresholds

end Papers.arxiv_2408_12905
