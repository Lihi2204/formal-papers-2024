module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, "Translation-based
   completeness on compact intervals", arXiv:2409.17563, https://arxiv.org/abs/2409.17563v1, DOI:
   https://doi.org/10.1016/j.jat.2024.106104. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.PSeries

/-!
# The Blaschke Condition for Bounded Holomorphic Functions on the Unit Disk

This module proves the classical Blaschke zero-summability condition for bounded, not identically
vanishing holomorphic functions on the open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$
under standard Lean axioms from Mathlib's Jensen formula (`MeromorphicOn.circleAverage_log_norm`),
together with sequence-indexed, injective-sequence, subset-indexed, and contrapositive uniqueness
formulations and a harmonic boundary-approach sharpness witness.

## Main declarations

* `TranslateCompleteness.summable_analyticOrderNatAt_mul_one_sub_norm`: for any bounded holomorphic
  function `F` on `Metric.ball (0 : ℂ) 1` not vanishing identically, the multiplicity-weighted
  Blaschke family `w ↦ (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖)` is summable on
  `Metric.ball (0 : ℂ) 1`.
* `TranslateCompleteness.encard_fiber_le_analyticOrderAt_iff`: for a holomorphic function `F` on
  `Metric.ball (0 : ℂ) 1` and a sequence `z : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1`, the fiber
  multiplicity bound `∀ w ∈ Metric.ball 0 1, {n : ℕ | z n = w}.encard ≤ analyticOrderAt F w` is
  equivalent to `(∀ n, F (z n) = 0)` together with the multiplicity bound at repeated values
  (`2 ≤ {n : ℕ | z n = w}.encard`).
* `TranslateCompleteness.summable_one_sub_norm_of_zero_seq`: sequence-indexed Blaschke condition
  `Summable (fun n : ℕ ↦ 1 - ‖z n‖)` for any sequence `z : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1` whose
  fiber multiplicities are bounded by `analyticOrderAt F`.
* `TranslateCompleteness.summable_one_sub_norm_of_injective_zeros`: specialization of the Blaschke
  condition to injective zero sequences `z : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1`.
* `TranslateCompleteness.summable_one_sub_norm_subtype_zeros`: set-indexed Blaschke condition
  `Summable (fun w : Z ↦ 1 - ‖w.1‖)` for any subset `Z ⊆ Metric.ball (0 : ℂ) 1` on which `F`
  vanishes.
* `TranslateCompleteness.eqOn_zero_ball_of_not_summable_one_sub_norm`: contrapositive Blaschke
  uniqueness principle asserting that a bounded holomorphic function on `Metric.ball (0 : ℂ) 1`
  vanishing on a subset `Z ⊆ Metric.ball (0 : ℂ) 1` with `¬ Summable (fun w : Z ↦ 1 - ‖w.1‖)`
  vanishes identically on `Metric.ball (0 : ℂ) 1`.
* `TranslateCompleteness.not_summable_one_sub_norm_one_sub_inv_add_two` and
  `TranslateCompleteness.eqOn_zero_ball_of_apply_one_sub_inv_add_two_eq_zero`: concrete boundary
  uniqueness witness showing that `n ↦ 1 - 1 / (n + 2)` violates the Blaschke condition (despite
  having no accumulation point inside `Metric.ball (0 : ℂ) 1`), forcing every bounded holomorphic
  function vanishing along `1 - 1 / (n + 2)` to vanish identically on `Metric.ball (0 : ℂ) 1`.

## Source correspondence

* `main.tex`, Section 2, lines 137–146:
  `TranslateCompleteness.summable_one_sub_norm_of_zero_seq`,
  `TranslateCompleteness.encard_fiber_le_analyticOrderAt_iff`,
  `TranslateCompleteness.summable_one_sub_norm_of_injective_zeros`, and
  `TranslateCompleteness.summable_analyticOrderNatAt_mul_one_sub_norm`.
* `main.tex`, Section 2, lines 214–219 (application of the Blaschke
  condition in Step 1 of the completeness proof):
  `TranslateCompleteness.summable_one_sub_norm_subtype_zeros` and
  `TranslateCompleteness.eqOn_zero_ball_of_not_summable_one_sub_norm`.

## Formalization Notes

None.
-/

public section

namespace TranslateCompleteness

/-! ### Private Jensen-formula helpers on concentric closed subdisks -/

private lemma analyticOrderAt_ne_top_of_mem_ball {F : ℂ → ℂ}
    (hF_holo : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hF_ne : ∃ z ∈ Metric.ball (0 : ℂ) 1, F z ≠ 0) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt F w ≠ ⊤ := by
  have hF_anal : AnalyticOnNhd ℂ F (Metric.ball 0 1) := hF_holo.analyticOnNhd Metric.isOpen_ball
  rcases hF_ne with ⟨z₀, hz₀_mem, hz₀_ne⟩
  have hz₀_ord : analyticOrderAt F z₀ ≠ ⊤ := by
    rw [(hF_anal z₀ hz₀_mem).analyticOrderAt_eq_zero.mpr hz₀_ne]
    exact ENat.zero_ne_top
  exact hF_anal.analyticOrderAt_ne_top_of_isPreconnected
    (convex_ball 0 1).isPreconnected hz₀_mem hw hz₀_ord

private lemma divisor_closedBall_eq_analyticOrderNatAt {F : ℂ → ℂ} {R : ℝ}
    (hF_CB : AnalyticOnNhd ℂ F (Metric.closedBall 0 R)) {w : ℂ}
    (hw_CB : w ∈ Metric.closedBall (0 : ℂ) R) (hw_ord : analyticOrderAt F w ≠ ⊤) :
    MeromorphicOn.divisor F (Metric.closedBall 0 R) w = (analyticOrderNatAt F w : ℤ) := by
  rw [hF_CB.meromorphicOn.divisor_apply hw_CB, (hF_CB w hw_CB).meromorphicOrderAt_eq,
    ← Nat.cast_analyticOrderNatAt hw_ord]
  simp

private lemma jensen_summand_nonneg {F : ℂ → ℂ} {R : ℝ}
    (hF_CB : AnalyticOnNhd ℂ F (Metric.closedBall 0 R)) (u : ℂ) :
    0 ≤ (MeromorphicOn.divisor F (Metric.closedBall 0 R) u : ℝ) *
      Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
  by_cases hu_CB : u ∈ Metric.closedBall (0 : ℂ) R
  · by_cases hu0 : u = 0
    · subst hu0
      simp
    · have hD : (0 : ℝ) ≤ MeromorphicOn.divisor F (Metric.closedBall 0 R) u :=
        mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hF_CB u
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hu_le : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_CB
      refine mul_nonneg hD ?_
      simp only [zero_sub, norm_neg, ← div_eq_mul_inv]
      exact Real.log_nonneg ((one_le_div hu_pos).mpr hu_le)
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu_CB]

private lemma one_sub_div_le_log_mul_inv {x R : ℝ} (hx : 0 < x) (hR : 0 < R) :
    1 - x / R ≤ Real.log (R * x⁻¹) := by
  have h1 : Real.log (x / R) ≤ x / R - 1 := Real.log_le_sub_one_of_pos (div_pos hx hR)
  have h2 : Real.log (x / R) = -Real.log (R * x⁻¹) := by
    rw [← inv_div R x, Real.log_inv, div_eq_mul_inv]
  linarith

private lemma sum_nonzero_ball_mul_one_sub_div_le {F : ℂ → ℂ}
    (hF_anal : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (h_ord : ∀ w ∈ Metric.ball (0 : ℂ) 1, analyticOrderAt F w ≠ ⊤)
    {M : ℝ} (hM1 : 1 ≤ M) (hM_bdd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ ≤ M)
    (S' : Finset (Metric.ball (0 : ℂ) 1)) (hS'_ne : ∀ w ∈ S', w.1 ≠ 0)
    {R : ℝ} (hR_pos : 0 < R) (hR_lt : R < 1) (hS'_le : ∀ w ∈ S', ‖w.1‖ ≤ R) :
    ∑ w ∈ S', (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖ / R) ≤
      Real.log M - Real.log ‖meromorphicTrailingCoeffAt F 0‖ -
        (analyticOrderNatAt F 0 : ℝ) * Real.log R := by
  classical
  have hCB_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hR_lt
  have hF_CB : AnalyticOnNhd ℂ F (Metric.closedBall 0 R) := hF_anal.mono hCB_sub
  have h0_CB : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := Metric.mem_closedBall_self hR_pos.le
  have hsphere : Metric.sphere (0 : ℂ) |R| ⊆ Metric.closedBall (0 : ℂ) R := by
    rw [abs_of_pos hR_pos]
    exact Metric.sphere_subset_closedBall
  have hjensen :=
    (abs_of_pos hR_pos ▸ hF_CB.meromorphicOn).circleAverage_log_norm hR_pos.ne'
  rw [abs_of_pos hR_pos,
    divisor_closedBall_eq_analyticOrderNatAt hF_CB h0_CB (h_ord 0 (hCB_sub h0_CB)),
    Int.cast_natCast] at hjensen
  have havg : Real.circleAverage (fun z ↦ Real.log ‖F z‖) 0 R ≤ Real.log M := by
    refine Real.circleAverage_mono_on_of_le_circle
      (hF_CB.mono hsphere).meromorphicOn.circleIntegrable_log_norm fun z hz ↦ ?_
    rcases eq_or_ne (F z) 0 with h0 | hne
    · simpa [h0] using Real.log_nonneg hM1
    · exact Real.log_le_log (norm_pos_iff.mpr hne) (hM_bdd z (hCB_sub (hsphere hz)))
  let D := MeromorphicOn.divisor F (Metric.closedBall 0 R)
  let g : ℂ → ℝ := fun u ↦ (D u : ℝ) * Real.log (R * ‖(0 : ℂ) - u‖⁻¹)
  have hD_fin : Function.HasFiniteSupport D := D.finiteSupport (isCompact_closedBall 0 R)
  have hg_fin : Function.HasFiniteSupport g :=
    hD_fin.subset fun u hu ↦ by
      simp only [g, Function.mem_support, ne_eq] at hu ⊢
      intro h0
      exact hu (by simp [h0])
  let U : Finset ℂ := S'.image Subtype.val
  have hsum_le_finsum : ∑ w ∈ S', g w.1 ≤ ∑ᶠ u, g u := by
    have himg : ∑ w ∈ S', g w.1 = ∑ u ∈ U, g u :=
      (Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h).symm
    have hfinsum : ∑ᶠ u, g u = ∑ u ∈ U ∪ hg_fin.toFinset, g u := by
      refine finsum_eq_sum_of_support_subset g fun u hu ↦ ?_
      exact Finset.mem_union_right U (hg_fin.mem_toFinset.mpr hu)
    rw [himg, hfinsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun u _ _ ↦ jensen_summand_nonneg hF_CB u
  have hterm_le : ∀ w ∈ S',
      (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖ / R) ≤ g w.1 := by
    intro w hw
    have hw_CB : w.1 ∈ Metric.closedBall (0 : ℂ) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hS'_le w hw
    have hw_div : D w.1 = (analyticOrderNatAt F w.1 : ℤ) :=
      divisor_closedBall_eq_analyticOrderNatAt hF_CB hw_CB (h_ord w.1 w.2)
    simp only [g, hw_div, Int.cast_natCast, zero_sub, norm_neg]
    exact mul_le_mul_of_nonneg_left
      (one_sub_div_le_log_mul_inv (norm_pos_iff.mpr (hS'_ne w hw)) hR_pos)
      (Nat.cast_nonneg _)
  have hS'_g : ∑ w ∈ S', (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖ / R) ≤ ∑ᶠ u, g u :=
    (Finset.sum_le_sum hterm_le).trans hsum_le_finsum
  linarith

private lemma sum_nonzero_ball_mul_one_sub_le {F : ℂ → ℂ}
    (hF_anal : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (h_ord : ∀ w ∈ Metric.ball (0 : ℂ) 1, analyticOrderAt F w ≠ ⊤)
    {M : ℝ} (hM1 : 1 ≤ M) (hM_bdd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ ≤ M)
    (S' : Finset (Metric.ball (0 : ℂ) 1)) (hS'_ne : ∀ w ∈ S', w.1 ≠ 0) :
    ∑ w ∈ S', (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖) ≤
      Real.log M - Real.log ‖meromorphicTrailingCoeffAt F 0‖ := by
  let r₀ : ℝ := max ((S'.sup fun w ↦ ‖w.1‖₊ : NNReal) : ℝ) (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr₀_lt : r₀ < 1 := by
    refine max_lt ?_ (by norm_num)
    exact_mod_cast (Finset.sup_lt_iff (show (⊥ : NNReal) < 1 from zero_lt_one)).mpr
      fun w _ ↦ by exact_mod_cast mem_ball_zero_iff.mp w.2
  have hS'_r₀ : ∀ w ∈ S', ‖w.1‖ ≤ r₀ := fun w hw ↦ by
    refine le_trans ?_ (le_max_left _ _)
    exact_mod_cast Finset.le_sup (f := fun u : Metric.ball (0 : ℂ) 1 ↦ ‖u.1‖₊) hw
  let R : ℕ → ℝ := fun k ↦ 1 - (1 - r₀) / ((k : ℝ) + 2)
  have hR_gt_r₀ : ∀ k : ℕ, r₀ < R k := fun k ↦ by
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : (1 - r₀) / ((k : ℝ) + 2) < 1 - r₀ := div_lt_self (by linarith) hk2
    linarith
  have hR_lt_one : ∀ k : ℕ, R k < 1 := fun k ↦ by
    have hpos : 0 < (1 - r₀) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
    linarith
  have hR_tendsto : Filter.Tendsto R Filter.atTop (nhds 1) := by
    simpa [R] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop))
  have h_step : ∀ k : ℕ,
      ∑ w ∈ S', (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖ / R k) ≤
        Real.log M - Real.log ‖meromorphicTrailingCoeffAt F 0‖ -
          (analyticOrderNatAt F 0 : ℝ) * Real.log (R k) := fun k ↦
    sum_nonzero_ball_mul_one_sub_div_le hF_anal h_ord hM1 hM_bdd S' hS'_ne
      (hr₀_pos.trans (hR_gt_r₀ k)) (hR_lt_one k)
      (fun w hw ↦ (hS'_r₀ w hw).trans (hR_gt_r₀ k).le)
  have h_lhs : Filter.Tendsto
      (fun k : ℕ ↦ ∑ w ∈ S', (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖ / R k))
      Filter.atTop
      (nhds (∑ w ∈ S', (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖))) := by
    let A : ℝ := ∑ w ∈ S', (analyticOrderNatAt F w.1 : ℝ)
    let B : ℝ := ∑ w ∈ S', (analyticOrderNatAt F w.1 : ℝ) * ‖w.1‖
    have h_eq : (fun k : ℕ ↦ ∑ w ∈ S', (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖ / R k)) =
        fun k : ℕ ↦ A - B / R k := by
      ext k
      simp only [A, B, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    have h_lim : A - B / 1 = ∑ w ∈ S', (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖) := by
      simp only [A, B, div_one, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    rw [h_eq, ← h_lim]
    exact tendsto_const_nhds.sub (Filter.Tendsto.div tendsto_const_nhds hR_tendsto one_ne_zero)
  have h_rhs : Filter.Tendsto
      (fun k : ℕ ↦ Real.log M - Real.log ‖meromorphicTrailingCoeffAt F 0‖ -
        (analyticOrderNatAt F 0 : ℝ) * Real.log (R k))
      Filter.atTop
      (nhds (Real.log M - Real.log ‖meromorphicTrailingCoeffAt F 0‖)) := by
    have hlog : Filter.Tendsto (fun k : ℕ ↦ Real.log (R k)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hR_tendsto
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (hlog.const_mul (analyticOrderNatAt F 0 : ℝ))
  exact le_of_tendsto_of_tendsto h_lhs h_rhs (Filter.Eventually.of_forall h_step)

/-! ### Public Blaschke summability and uniqueness theorems -/

/-- **Intrinsic Divisor Blaschke Condition on the Open Unit Disk**: for any bounded holomorphic
function `F` on `Metric.ball (0 : ℂ) 1` that does not vanish identically on `Metric.ball (0 : ℂ) 1`,
the multiplicity-weighted Blaschke family `w ↦ (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖)` is
summable over `Metric.ball (0 : ℂ) 1`. -/
theorem summable_analyticOrderNatAt_mul_one_sub_norm {F : ℂ → ℂ}
    (hF_holo : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hF_bdd : BddAbove ((fun z ↦ ‖F z‖) '' Metric.ball 0 1))
    (hF_ne : ∃ z ∈ Metric.ball (0 : ℂ) 1, F z ≠ 0) :
    Summable (fun w : Metric.ball (0 : ℂ) 1 ↦ (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖)) := by
  classical
  have hF_anal : AnalyticOnNhd ℂ F (Metric.ball 0 1) := hF_holo.analyticOnNhd Metric.isOpen_ball
  have h_ord : ∀ w ∈ Metric.ball (0 : ℂ) 1, analyticOrderAt F w ≠ ⊤ :=
    fun w hw ↦ analyticOrderAt_ne_top_of_mem_ball hF_holo hF_ne hw
  rcases hF_bdd with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM_bdd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ ≤ M :=
    fun z hz ↦ (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  have hf_nonneg : ∀ w : Metric.ball (0 : ℂ) 1,
      0 ≤ (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖) := fun w ↦
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (mem_ball_zero_iff.mp w.2).le)
  refine summable_of_sum_le hf_nonneg
    (c := (analyticOrderNatAt F 0 : ℝ) +
      (Real.log M - Real.log ‖meromorphicTrailingCoeffAt F 0‖)) fun S ↦ ?_
  rw [← Finset.sum_filter_add_sum_filter_not S (fun w : Metric.ball (0 : ℂ) 1 ↦ w.1 = 0)]
  have h_zero_part :
      ∑ w ∈ S.filter (fun w : Metric.ball (0 : ℂ) 1 ↦ w.1 = 0),
          (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖) ≤
        (analyticOrderNatAt F 0 : ℝ) := by
    let origin : Metric.ball (0 : ℂ) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have hsub : S.filter (fun w : Metric.ball (0 : ℂ) 1 ↦ w.1 = 0) ⊆ {origin} := by
      intro w hw
      exact Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_filter.mp hw).2)
    calc
      ∑ w ∈ S.filter (fun w : Metric.ball (0 : ℂ) 1 ↦ w.1 = 0),
          (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖)
        ≤ ∑ w ∈ ({origin} : Finset (Metric.ball (0 : ℂ) 1)),
            (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦ hf_nonneg w
      _ = (analyticOrderNatAt F 0 : ℝ) := by simp [origin]
  have h_nonzero_part :
      ∑ w ∈ S.filter (fun w : Metric.ball (0 : ℂ) 1 ↦ ¬w.1 = 0),
          (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖) ≤
        Real.log M - Real.log ‖meromorphicTrailingCoeffAt F 0‖ :=
    sum_nonzero_ball_mul_one_sub_le hF_anal h_ord hM1 hM_bdd _
      fun w hw ↦ (Finset.mem_filter.mp hw).2
  exact add_le_add h_zero_part h_nonzero_part

/-- For a holomorphic function `F` on `Metric.ball (0 : ℂ) 1` and a sequence `z : ℕ → ℂ` in
`Metric.ball (0 : ℂ) 1`, bounding the fiber cardinality `{n : ℕ | z n = w}.encard` by
`analyticOrderAt F w` at every point `w ∈ Metric.ball (0 : ℂ) 1` is equivalent to requiring that
every term `z n` is a zero of `F` and every value repeated at least twice in `z` has multiplicity
at most `analyticOrderAt F w`. -/
theorem encard_fiber_le_analyticOrderAt_iff {F : ℂ → ℂ}
    (hF_holo : DifferentiableOn ℂ F (Metric.ball 0 1)) {z : ℕ → ℂ}
    (hz_mem : ∀ n, z n ∈ Metric.ball (0 : ℂ) 1) :
    (∀ w ∈ Metric.ball (0 : ℂ) 1, {n : ℕ | z n = w}.encard ≤ analyticOrderAt F w) ↔
      (∀ n, F (z n) = 0) ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1,
          2 ≤ {n : ℕ | z n = w}.encard → {n : ℕ | z n = w}.encard ≤ analyticOrderAt F w := by
  have hF_anal : AnalyticOnNhd ℂ F (Metric.ball 0 1) := hF_holo.analyticOnNhd Metric.isOpen_ball
  refine ⟨fun h ↦ ⟨fun n ↦ ?_, fun w hw _ ↦ h w hw⟩, fun ⟨hz_zero, hz_rep⟩ w hw ↦ ?_⟩
  · have h1 : (1 : ℕ∞) ≤ {k : ℕ | z k = z n}.encard :=
      Order.one_le_iff_ne_zero.mpr (Set.encard_ne_zero_of_mem (a := n) rfl)
    exact apply_eq_zero_of_analyticOrderAt_ne_zero
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (h1.trans (h (z n) (hz_mem n)))))
  · rcases Set.eq_empty_or_nonempty {n : ℕ | z n = w} with hemp | ⟨n, hn⟩
    · simp [hemp]
    · by_cases h2 : 2 ≤ {k : ℕ | z k = w}.encard
      · exact hz_rep w hw h2
      · have hle1 : {k : ℕ | z k = w}.encard ≤ 1 := by
          push Not at h2
          exact Order.le_of_lt_add_one h2
        have hw_zero : F w = 0 := hn ▸ hz_zero n
        have h1_ord : (1 : ℕ∞) ≤ analyticOrderAt F w :=
          Order.one_le_iff_ne_zero.mpr ((hF_anal w hw).analyticOrderAt_ne_zero.mpr hw_zero)
        exact hle1.trans h1_ord

/-- **Sequence-Indexed Blaschke Condition**: if `F` is bounded and holomorphic on
`Metric.ball (0 : ℂ) 1`, does not vanish identically on `Metric.ball (0 : ℂ) 1`, and `z : ℕ → ℂ`
is a sequence in `Metric.ball (0 : ℂ) 1` whose fiber multiplicity `{n : ℕ | z n = w}.encard` at
each `w ∈ Metric.ball (0 : ℂ) 1` is at most `analyticOrderAt F w`, then `∑ (1 - ‖z n‖) < ∞`. -/
theorem summable_one_sub_norm_of_zero_seq {F : ℂ → ℂ}
    (hF_holo : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hF_bdd : BddAbove ((fun z ↦ ‖F z‖) '' Metric.ball 0 1))
    (hF_ne : ∃ z ∈ Metric.ball (0 : ℂ) 1, F z ≠ 0) {z : ℕ → ℂ}
    (hz_mem : ∀ n, z n ∈ Metric.ball (0 : ℂ) 1)
    (hz_mult : ∀ w ∈ Metric.ball (0 : ℂ) 1, {n : ℕ | z n = w}.encard ≤ analyticOrderAt F w) :
    Summable (fun n : ℕ ↦ 1 - ‖z n‖) := by
  classical
  have h_sum := summable_analyticOrderNatAt_mul_one_sub_norm hF_holo hF_bdd hF_ne
  have h_ord : ∀ w ∈ Metric.ball (0 : ℂ) 1, analyticOrderAt F w ≠ ⊤ :=
    fun w hw ↦ analyticOrderAt_ne_top_of_mem_ball hF_holo hF_ne hw
  let g : Metric.ball (0 : ℂ) 1 → ℝ :=
    fun w ↦ (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖)
  have hg_nonneg : ∀ w : Metric.ball (0 : ℂ) 1, 0 ≤ g w := fun w ↦
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (mem_ball_zero_iff.mp w.2).le)
  refine summable_of_sum_le
    (fun n ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hz_mem n)).le)
    (c := ∑' w, g w) fun T ↦ ?_
  let u : ℕ → Metric.ball (0 : ℂ) 1 := fun n ↦ ⟨z n, hz_mem n⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := u) (t := T.image u)
    fun n hn ↦ Finset.mem_image_of_mem u hn]
  have hfiber : ∀ w ∈ T.image u,
      (∑ n ∈ T with u n = w, (1 - ‖z n‖)) ≤ g w := by
    intro w _
    have hconst : (∑ n ∈ T with u n = w, (1 - ‖z n‖)) =
        ((T.filter fun n ↦ u n = w).card : ℝ) * (1 - ‖w.1‖) := by
      calc
        (∑ n ∈ T with u n = w, (1 - ‖z n‖))
          = ∑ _n ∈ T with u _n = w, (1 - ‖w.1‖) :=
            Finset.sum_congr rfl fun n hn ↦ by
              have hzn : z n = w.1 := congrArg Subtype.val (Finset.mem_filter.mp hn).2
              rw [hzn]
        _ = ((T.filter fun n ↦ u n = w).card : ℝ) * (1 - ‖w.1‖) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hsub : ((T.filter fun n ↦ u n = w : Finset ℕ) : Set ℕ) ⊆ {n : ℕ | z n = w.1} := by
      intro n hn
      exact congrArg Subtype.val (Finset.mem_filter.mp hn).2
    have hcard_enat : (((T.filter fun n ↦ u n = w).card : ℕ) : ℕ∞) ≤
        (analyticOrderNatAt F w.1 : ℕ∞) := by
      calc
        (((T.filter fun n ↦ u n = w).card : ℕ) : ℕ∞)
          = ((T.filter fun n ↦ u n = w : Finset ℕ) : Set ℕ).encard :=
            (Set.encard_coe_eq_coe_finsetCard _).symm
        _ ≤ {n : ℕ | z n = w.1}.encard := Set.encard_le_encard hsub
        _ ≤ analyticOrderAt F w.1 := hz_mult w.1 w.2
        _ = (analyticOrderNatAt F w.1 : ℕ∞) := (Nat.cast_analyticOrderNatAt (h_ord w.1 w.2)).symm
    have hcard_nat : (T.filter fun n ↦ u n = w).card ≤ analyticOrderNatAt F w.1 :=
      Nat.cast_le.mp hcard_enat
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_nat)
      (sub_nonneg.mpr (mem_ball_zero_iff.mp w.2).le)
  exact (Finset.sum_le_sum hfiber).trans (h_sum.sum_le_tsum (T.image u) fun w _ ↦ hg_nonneg w)

/-- **Blaschke Condition for Injective Zero Sequences**: if `F` is bounded and holomorphic on
`Metric.ball (0 : ℂ) 1`, does not vanish identically on `Metric.ball (0 : ℂ) 1`, and `z : ℕ → ℂ`
is an injective sequence of zeros of `F` in `Metric.ball (0 : ℂ) 1`, then
`Summable (fun n : ℕ ↦ 1 - ‖z n‖)`. -/
theorem summable_one_sub_norm_of_injective_zeros {F : ℂ → ℂ}
    (hF_holo : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hF_bdd : BddAbove ((fun z ↦ ‖F z‖) '' Metric.ball 0 1))
    (hF_ne : ∃ z ∈ Metric.ball (0 : ℂ) 1, F z ≠ 0) {z : ℕ → ℂ}
    (hz_mem : ∀ n, z n ∈ Metric.ball (0 : ℂ) 1) (hz_inj : Function.Injective z)
    (hz_zero : ∀ n, F (z n) = 0) :
    Summable (fun n : ℕ ↦ 1 - ‖z n‖) := by
  have hF_anal : AnalyticOnNhd ℂ F (Metric.ball 0 1) := hF_holo.analyticOnNhd Metric.isOpen_ball
  refine summable_one_sub_norm_of_zero_seq hF_holo hF_bdd hF_ne hz_mem fun w hw ↦ ?_
  rcases Set.eq_empty_or_nonempty {n : ℕ | z n = w} with hemp | ⟨n, hn⟩
  · simp [hemp]
  · have hsub : {k : ℕ | z k = w} ⊆ {n} :=
      fun k hk ↦ Set.mem_singleton_iff.mpr (hz_inj (hk.trans hn.symm))
    have hle1 : {k : ℕ | z k = w}.encard ≤ 1 := by
      simpa only [Set.encard_singleton] using Set.encard_le_encard hsub
    have hw_zero : F w = 0 := hn ▸ hz_zero n
    exact hle1.trans
      (Order.one_le_iff_ne_zero.mpr ((hF_anal w hw).analyticOrderAt_ne_zero.mpr hw_zero))

/-- **Set-Indexed Blaschke Condition**: if `F` is bounded and holomorphic on
`Metric.ball (0 : ℂ) 1`, does not vanish identically on `Metric.ball (0 : ℂ) 1`, and vanishes at
every point of a subset `Z ⊆ Metric.ball (0 : ℂ) 1`, then `Summable (fun w : Z ↦ 1 - ‖w.1‖)`. -/
theorem summable_one_sub_norm_subtype_zeros {F : ℂ → ℂ}
    (hF_holo : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hF_bdd : BddAbove ((fun z ↦ ‖F z‖) '' Metric.ball 0 1))
    (hF_ne : ∃ z ∈ Metric.ball (0 : ℂ) 1, F z ≠ 0) {Z : Set ℂ}
    (hZ_sub : Z ⊆ Metric.ball (0 : ℂ) 1) (hZ_zero : ∀ w ∈ Z, F w = 0) :
    Summable (fun w : Z ↦ 1 - ‖w.1‖) := by
  have hF_anal : AnalyticOnNhd ℂ F (Metric.ball 0 1) := hF_holo.analyticOnNhd Metric.isOpen_ball
  have h_ord : ∀ w ∈ Metric.ball (0 : ℂ) 1, analyticOrderAt F w ≠ ⊤ :=
    fun w hw ↦ analyticOrderAt_ne_top_of_mem_ball hF_holo hF_ne hw
  let ι : Z → Metric.ball (0 : ℂ) 1 := fun w ↦ ⟨w.1, hZ_sub w.2⟩
  have hι_inj : Function.Injective ι :=
    fun a b hab ↦ Subtype.ext (congrArg (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) hab)
  have h_major : Summable (fun w : Z ↦ (analyticOrderNatAt F w.1 : ℝ) * (1 - ‖w.1‖)) := by
    simpa only [Function.comp_def] using
      (summable_analyticOrderNatAt_mul_one_sub_norm hF_holo hF_bdd hF_ne).comp_injective hι_inj
  refine Summable.of_nonneg_of_le
    (fun w ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hZ_sub w.2)).le)
    (fun w ↦ ?_) h_major
  have hw_ball : w.1 ∈ Metric.ball (0 : ℂ) 1 := hZ_sub w.2
  have hw_ord_ne_zero : analyticOrderAt F w.1 ≠ 0 :=
    (hF_anal w.1 hw_ball).analyticOrderAt_ne_zero.mpr (hZ_zero w.1 w.2)
  have hw_nat_pos : 1 ≤ analyticOrderNatAt F w.1 := by
    refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hw_ord_ne_zero ?_
    rw [← Nat.cast_analyticOrderNatAt (h_ord w.1 hw_ball), h0, Nat.cast_zero]
  have h1_le : (1 : ℝ) ≤ (analyticOrderNatAt F w.1 : ℝ) := by exact_mod_cast hw_nat_pos
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right h1_le (sub_nonneg.mpr (mem_ball_zero_iff.mp hw_ball).le)

/-- **Blaschke Uniqueness Principle on the Open Unit Disk**: if `F` is bounded and holomorphic on
`Metric.ball (0 : ℂ) 1` and vanishes on a subset `Z ⊆ Metric.ball (0 : ℂ) 1` for which the
Blaschke sum `fun w : Z ↦ 1 - ‖w.1‖` is not summable, then `F` vanishes identically on
`Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_zero_ball_of_not_summable_one_sub_norm {F : ℂ → ℂ}
    (hF_holo : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hF_bdd : ∃ M : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ ≤ M) {Z : Set ℂ}
    (hZ_sub : Z ⊆ Metric.ball (0 : ℂ) 1) (hZ_zero : ∀ w ∈ Z, F w = 0)
    (hZ_div : ¬Summable (fun w : Z ↦ 1 - ‖w.1‖)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = 0 := by
  by_contra! hF_ne
  rcases hF_bdd with ⟨M, hM⟩
  have hF_bdd' : BddAbove ((fun z ↦ ‖F z‖) '' Metric.ball 0 1) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hM z hz
  exact hZ_div (summable_one_sub_norm_subtype_zeros hF_holo hF_bdd' hF_ne hZ_sub hZ_zero)

/-! ### Boundary-approach sharpness and uniqueness witness -/

private lemma norm_ofReal_one_sub_inv_add_two (n : ℕ) :
    ‖((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)‖ = 1 - 1 / ((n : ℝ) + 2) := by
  have h_inv_le : 1 / ((n : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h_inv_le)]

/-- The boundary-approaching sequence `n ↦ (1 - 1 / (n + 2) : ℂ)` inside `Metric.ball (0 : ℂ) 1`
violates the Blaschke condition `∑ (1 - ‖z n‖) < ∞`. -/
theorem not_summable_one_sub_norm_one_sub_inv_add_two :
    ¬Summable (fun n : ℕ ↦ 1 - ‖((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)‖) := by
  have heq : (fun n : ℕ ↦ 1 - ‖((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)‖) =
      fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ))⁻¹ := by
    ext n
    rw [norm_ofReal_one_sub_inv_add_two, sub_sub_cancel, one_div, Nat.cast_add, Nat.cast_ofNat]
  rw [heq]
  intro hsum
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 2).mp hsum)

/-- Any bounded holomorphic function on `Metric.ball (0 : ℂ) 1` that vanishes along the real
boundary-approaching sequence `1 - 1 / (n + 2)` for all `n : ℕ` vanishes identically on
`Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_zero_ball_of_apply_one_sub_inv_add_two_eq_zero {F : ℂ → ℂ}
    (hF_holo : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hF_bdd : ∃ M : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ ≤ M)
    (hF_zero : ∀ n : ℕ, F ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = 0 := by
  let a : ℕ → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)
  have ha_mem : Set.range a ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨n, rfl⟩
    rw [mem_ball_zero_iff, norm_ofReal_one_sub_inv_add_two]
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have ha_zero : ∀ w ∈ Set.range a, F w = 0 := by
    rintro _ ⟨n, rfl⟩
    exact hF_zero n
  have ha_inj : Function.Injective a := by
    intro m n hmn
    have hreal : 1 - 1 / ((m : ℝ) + 2) = 1 - 1 / ((n : ℝ) + 2) :=
      Complex.ofReal_injective hmn
    have hinv : ((m : ℝ) + 2)⁻¹ = ((n : ℝ) + 2)⁻¹ := by
      simp only [one_div] at hreal
      linarith
    have hadd : (m : ℝ) + 2 = (n : ℝ) + 2 := inv_inj.mp hinv
    exact Nat.cast_injective (add_right_cancel hadd)
  have ha_div : ¬Summable (fun w : Set.range a ↦ 1 - ‖w.1‖) := by
    intro hsum
    have hfactor_inj : Function.Injective (Set.rangeFactorization a) :=
      fun m n hmn ↦ ha_inj (congrArg (Subtype.val : Set.range a → ℂ) hmn)
    have hsum_nat : Summable (fun n : ℕ ↦ 1 - ‖a n‖) := by
      simpa only [Function.comp_def, Set.rangeFactorization_coe] using
        hsum.comp_injective hfactor_inj
    exact not_summable_one_sub_norm_one_sub_inv_add_two hsum_nat
  exact eqOn_zero_ball_of_not_summable_one_sub_norm hF_holo hF_bdd ha_mem ha_zero ha_div

end TranslateCompleteness

end
