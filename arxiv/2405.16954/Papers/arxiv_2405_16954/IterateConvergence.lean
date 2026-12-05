module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwen Qiu, Bohao Ma, Andre Milzarek,
   "Convergence of SGD with momentum in the nonconvex case: A time window-based analysis",
   arXiv:2405.16954, https://arxiv.org/abs/2405.16954. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16954.MeritKL

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Almost-Sure Iterate Convergence under the Łojasiewicz Property (`arXiv:2405.16954`)

This module formalizes Subsection 4.2 (`thm:finite sum`), Remark `rem:iter conv`, and
Subsection 4.3 (`proof:thm:finite sum`) of Junwen Qiu, Bohao Ma, and Andre Milzarek,
*Convergence of SGD with momentum in the nonconvex setting: A time window-based analysis*,
`arXiv:2405.16954` (2024):

1. **Bounded-subsequence event (`boundedSubseqEvent`)**: measurability and characterizations of
   `𝒳 = {ω | liminf_{k → ∞} ‖x^k(ω)‖ < ∞}` alongside weighted clock schedule admissibility.
2. **Window Cauchy and summable-diameter convergence (`tendsto_of_summable_windowDiam`)**:
   telescoping time-window bounds, convergence of any trajectory with summable `d_k`, and
   `StronglyMeasurable` canonical pathwise limit `limitIter x : Ω → E`.
3. **Iterate convergence (`thm:finite sum`, `rem:iter conv`)**: pathwise convergence on
   `errorEvent ∩ boundedSubseqEvent x`, the almost-sure dichotomy
   `P {ω | ‖x^k(ω)‖ → ∞ ∨ ∃ x^* ∈ crit(f), x^k(ω) → x^*} = 1`, and measurable convergence on
   `boundedSubseqEvent x` without a priori iterate boundedness.

## Main declarations

* `Papers.arxiv_2405_16954.boundedSubseqEvent`, `Papers.arxiv_2405_16954.cauchyIterEvent`,
  `Papers.arxiv_2405_16954.limitIter`: bounded-subsequence event and canonical strongly
  measurable iterate limit.
* `Papers.arxiv_2405_16954.isAdmissibleStepSize_timeClock_rpow`,
  `Papers.arxiv_2405_16954.errorEvent_rpow_subset_errorEvent_one`,
  `Papers.arxiv_2405_16954.summable_tailError_rpow_of_mem_errorEvent`: weighted clock
  admissibility and summability of `tailError ^ ϑ`.
* `Papers.arxiv_2405_16954.norm_windowIndex_sub_windowIndex_le_sum`,
  `Papers.arxiv_2405_16954.tendsto_of_summable_windowDiam`,
  `Papers.arxiv_2405_16954.norm_sub_limit_le_tsum_windowDiam`: time-window telescoping and tail
  distance bounds.
* `Papers.arxiv_2405_16954.iterate_convergence_pathwise`,
  `Papers.arxiv_2405_16954.iterate_convergence_event_prob_eq_one`,
  `Papers.arxiv_2405_16954.iterate_convergence_on_boundedSubseqEvent`: main iterate convergence
  theorems (`thm:finite sum` and `rem:iter conv`).

## Source correspondence

* `\label{thm:finite sum}` (`sgdm.tex`, lines 733–741):
  `iterate_convergence_pathwise`, `iterate_convergence_event_prob_eq_one`.
* `\label{rem:iter conv}` (`sgdm.tex`, lines 743–753):
  `boundedSubseqEvent`, `iterate_convergence_on_boundedSubseqEvent`.
* `\label{proof:thm:finite sum}` (`sgdm.tex`, lines 774–829):
  `summable_tailError_rpow_of_mem_errorEvent`, `tendsto_of_summable_windowDiam`,
  `iterate_convergence_pathwise`.

## Formalization Notes

None. The pathwise induction uses `kl_window_ineq_unified` (`meritFirst`) so all `λ ∈ [0, 1)`
and `ν ≥ 0` are handled uniformly without extra parameters.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2405_16954

section BoundedSubsequenceAndSchedule

/-- Measurable bounded-subsequence event
`𝒳 = {ω | ∃ M : ℕ, ∃ᶠ k in atTop, ‖x k ω‖ ≤ M}` (`{ω | liminf_{k → ∞} ‖x^k(ω)‖ < ∞}`). -/
def boundedSubseqEvent {Ω E : Type*} [NormedAddCommGroup E] (x : ℕ → Ω → E) : Set Ω :=
  ⋃ M : ℕ, ⋂ N : ℕ, ⋃ k ≥ N, {ω : Ω | ‖x k ω‖ ≤ (M : ℝ)}

lemma mem_boundedSubseqEvent_iff_frequently {Ω E : Type*} [NormedAddCommGroup E]
    {x : ℕ → Ω → E} {ω : Ω} :
    ω ∈ boundedSubseqEvent x ↔ ∃ M : ℕ, ∃ᶠ k in atTop, ‖x k ω‖ ≤ (M : ℝ) := by
  simp only [boundedSubseqEvent, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq,
    Filter.frequently_atTop, ge_iff_le, exists_prop]

lemma not_mem_boundedSubseqEvent_iff_tendsto {Ω E : Type*} [NormedAddCommGroup E]
    {x : ℕ → Ω → E} {ω : Ω} :
    ω ∉ boundedSubseqEvent x ↔ Tendsto (fun k ↦ ‖x k ω‖) atTop atTop := by
  rw [mem_boundedSubseqEvent_iff_frequently, not_exists, Filter.tendsto_atTop_atTop]
  constructor
  · intro h R
    have hM := h (Nat.ceil (max R 0) + 1)
    rw [Filter.frequently_atTop, not_forall] at hM
    push Not at hM
    obtain ⟨N, hN⟩ := hM
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlt := hN k hk
    have hceil : R ≤ ((Nat.ceil (max R 0) + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (max R 0), le_max_left R 0]
    exact hceil.trans hlt.le
  · intro h M
    obtain ⟨N, hN⟩ := h ((M : ℝ) + 1)
    rw [Filter.frequently_atTop]
    push Not
    exact ⟨N, fun k hk ↦ by linarith [hN k hk]⟩

lemma mem_boundedSubseqEvent_iff_liminf_lt_top {Ω E : Type*} [NormedAddCommGroup E]
    {x : ℕ → Ω → E} {ω : Ω} :
    ω ∈ boundedSubseqEvent x ↔
      Filter.liminf (fun k ↦ (‖x k ω‖ : EReal)) atTop < ⊤ := by
  constructor
  · intro hω
    obtain ⟨M, hM⟩ := mem_boundedSubseqEvent_iff_frequently.mp hω
    have hfreq : ∃ᶠ k in atTop, (‖x k ω‖ : EReal) ≤ (M : EReal) :=
      hM.mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk
    exact (Filter.liminf_le_of_frequently_le' hfreq).trans_lt (EReal.coe_lt_top _)
  · intro hlt
    by_contra hnot
    have htend := not_mem_boundedSubseqEvent_iff_tendsto.mp hnot
    have hbot_lt : (0 : EReal) ≤ Filter.liminf (fun k ↦ (‖x k ω‖ : EReal)) atTop :=
      Filter.le_liminf_of_le
        (h := Eventually.of_forall fun k ↦ EReal.coe_nonneg.mpr (norm_nonneg _))
    have hne_bot : Filter.liminf (fun k ↦ (‖x k ω‖ : EReal)) atTop ≠ ⊥ := by
      intro hb; rw [hb] at hbot_lt; exact not_le_of_gt EReal.bot_lt_zero hbot_lt
    let L : ℝ := (Filter.liminf (fun k ↦ (‖x k ω‖ : EReal)) atTop).toReal
    have hL_eq : (L : EReal) = Filter.liminf (fun k ↦ (‖x k ω‖ : EReal)) atTop :=
      EReal.coe_toReal hlt.ne hne_bot
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp htend (L + 1)
    have hge : ((L + 1 : ℝ) : EReal) ≤ Filter.liminf (fun k ↦ (‖x k ω‖ : EReal)) atTop :=
      Filter.le_liminf_of_le
        (h := (eventually_ge_atTop N).mono fun k hk ↦ EReal.coe_le_coe_iff.mpr (hN k hk))
    rw [← hL_eq, EReal.coe_le_coe_iff] at hge
    linarith

lemma measurableSet_boundedSubseqEvent {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {x : ℕ → Ω → E} (hx : ∀ k, StronglyMeasurable (x k)) :
    MeasurableSet (boundedSubseqEvent x) :=
  MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      (hx k).norm.measurable measurableSet_Iic

lemma exists_cluster_point_of_mem_boundedSubseqEvent {Ω E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {x : ℕ → Ω → E} {ω : Ω} (hω : ω ∈ boundedSubseqEvent x) :
    ∃ (xStar : E) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k ↦ x (φ k) ω) atTop (𝓝 xStar) := by
  obtain ⟨M, hM⟩ := mem_boundedSubseqEvent_iff_frequently.mp hω
  have hfreq : ∃ᶠ k in atTop, x k ω ∈ Metric.closedBall (0 : E) M :=
    hM.mono fun k hk ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using hk
  obtain ⟨xStar, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E) M).tendsto_subseq' hfreq
  exact ⟨xStar, φ, hφ, hlim⟩

/-- Measurable event `{ω | CauchySeq (fun k ↦ x k ω)}`. -/
def cauchyIterEvent {Ω E : Type*} [NormedAddCommGroup E] (x : ℕ → Ω → E) : Set Ω :=
  ⋂ n : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ k ≥ N, {ω : Ω | ‖x m ω - x k ω‖ ≤ 1 / ((n : ℝ) + 1)}

lemma mem_cauchyIterEvent_iff {Ω E : Type*} [NormedAddCommGroup E]
    {x : ℕ → Ω → E} {ω : Ω} :
    ω ∈ cauchyIterEvent x ↔ CauchySeq (fun k ↦ x k ω) := by
  rw [Metric.cauchySeq_iff]
  simp only [cauchyIterEvent, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, dist_eq_norm]
  constructor
  · intro h ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h n
    exact ⟨N, fun m hm k hk ↦ (hN m hm k hk).trans_lt hn⟩
  · intro h n
    obtain ⟨N, hN⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨N, fun m hm k hk ↦ (hN m hm k hk).le⟩

lemma measurableSet_cauchyIterEvent {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {x : ℕ → Ω → E} (hx : ∀ k, StronglyMeasurable (x k)) :
    MeasurableSet (cauchyIterEvent x) :=
  MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
        ((hx m).sub (hx k)).norm.measurable measurableSet_Iic

/-- Canonical measurable iterate limit `limitIter x ω`, taking the limit of `x k ω` on
`cauchyIterEvent x` and `0` elsewhere so it is globally `StronglyMeasurable`. -/
def limitIter {Ω E : Type*} [NormedAddCommGroup E] (x : ℕ → Ω → E) (ω : Ω) : E :=
  limUnder atTop fun k ↦ (cauchyIterEvent x).indicator (x k) ω

lemma stronglyMeasurable_limitIter {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [CompleteSpace E] {x : ℕ → Ω → E}
    (hx : ∀ k, StronglyMeasurable (x k)) :
    StronglyMeasurable (limitIter x) := by
  let y : ℕ → Ω → E := fun k ↦ (cauchyIterEvent x).indicator (x k)
  have hcauchy : MeasurableSet (cauchyIterEvent x) := measurableSet_cauchyIterEvent hx
  have hy_meas : ∀ k, StronglyMeasurable (y k) := fun k ↦ (hx k).indicator hcauchy
  refine stronglyMeasurable_of_tendsto atTop hy_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  classical
  by_cases hω : ω ∈ cauchyIterEvent x
  · obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (mem_cauchyIterEvent_iff.mp hω)
    have hlim : Tendsto (fun k ↦ y k ω) atTop (𝓝 z) := by
      simpa only [y, Set.indicator_of_mem hω] using hz
    exact tendsto_nhds_limUnder ⟨z, hlim⟩
  · have hlim : Tendsto (fun k ↦ y k ω) atTop (𝓝 0) := by
      simpa only [y, Set.indicator_of_notMem hω] using tendsto_const_nhds
    exact tendsto_nhds_limUnder ⟨0, hlim⟩

lemma tendsto_limitIter_of_tendsto {Ω E : Type*} [NormedAddCommGroup E]
    {x : ℕ → Ω → E} {ω : Ω} {z : E} (hz : Tendsto (fun k ↦ x k ω) atTop (𝓝 z)) :
    Tendsto (fun k ↦ x k ω) atTop (𝓝 (limitIter x ω)) ∧ limitIter x ω = z := by
  have hω : ω ∈ cauchyIterEvent x := mem_cauchyIterEvent_iff.mpr hz.cauchySeq
  have hlim_eq : limitIter x ω = z := by
    have h1 : (fun k ↦ (cauchyIterEvent x).indicator (x k) ω) = fun k ↦ x k ω := by
      ext k; exact Set.indicator_of_mem hω _
    rw [limitIter, h1]
    exact hz.limUnder_eq
  exact ⟨hlim_eq ▸ hz, hlim_eq⟩

/-- Weighted schedule `β k = timeClock α k ^ r` satisfies `IsAdmissibleStepSize α β` when `α` is
positive, antitone on `[1, ∞)`, non-summable, `r > 1/2`, and `∑ α_k^2 (timeClock α k)^(2r) < ∞`. -/
lemma isAdmissibleStepSize_timeClock_rpow {α : ℕ → ℝ} (hα_pos : ∀ k ≥ 1, 0 < α k)
    (hα_anti : AntitoneOn α (Set.Ici 1)) (hα_ns : ¬ Summable α) {r : ℝ} (hr : 1 / 2 < r)
    (hα_sum : Summable fun k : ℕ ↦ α k ^ 2 * timeClock α k ^ (2 * r)) :
    IsAdmissibleStepSize α (fun k ↦ timeClock α k ^ r) := by
  have hr0 : 0 ≤ r := by linarith
  refine isAdmissibleStepSize_iff.mpr ⟨hα_pos, hα_anti, hα_ns, fun k hk ↦ ?_, ?_, ?_⟩
  · exact Real.rpow_pos_of_pos (timeClock_pos hα_pos hk) r
  · intro a ha b hb hab
    exact Real.rpow_le_rpow (timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) a)
      (timeClock_mono (fun i hi ↦ (hα_pos i hi).le) hab) hr0
  · refine hα_sum.congr fun k ↦ ?_
    have hnn := timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) k
    rw [← Real.rpow_natCast (timeClock α k ^ r) 2, ← Real.rpow_mul hnn, Nat.cast_ofNat,
      mul_comm r 2]

/-- Weighted error event for `β k = timeClock α k ^ r` (`r > 0`) is contained in the unweighted
error event `errorEvent α (fun _ ↦ 1) T e`. -/
lemma errorEvent_rpow_subset_errorEvent_one {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℕ → ℝ} (hα_pos : ∀ k ≥ 1, 0 < α k) {r : ℝ} (hr : 0 < r) (T : ℝ) (e : ℕ → Ω → E) :
    errorEvent α (fun k ↦ timeClock α k ^ r) T e ⊆ errorEvent α (fun _ ↦ 1) T e := by
  intro ω hω
  rw [mem_errorEvent_iff] at hω ⊢
  have h1_pos : 0 < timeClock α 1 ^ r := Real.rpow_pos_of_pos (timeClock_pos hα_pos le_rfl) r
  have hc_pos : 0 < (timeClock α 1 ^ r) ^ 2 := sq_pos_of_pos h1_pos
  have hbound : Summable fun k : ℕ ↦ (timeClock α 1 ^ r) ^ 2 * aggError α T e k ω ^ 2 := by
    refine (summable_nat_add_iff 1).mp ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hc_pos.le (sq_nonneg _)) (fun k ↦ ?_)
      ((summable_nat_add_iff 1).mpr hω)
    have hge1 : 1 ≤ windowIndex α T (k + 1) :=
      (Nat.le_add_left 1 k).trans (le_windowIndex α T (k + 1))
    have hclk : timeClock α 1 ≤ timeClock α (windowIndex α T (k + 1)) :=
      timeClock_mono (fun i hi ↦ (hα_pos i hi).le) hge1
    have hβ_le : timeClock α 1 ^ r ≤ timeClock α (windowIndex α T (k + 1)) ^ r :=
      Real.rpow_le_rpow (timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) 1) hclk hr.le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1_pos.le hβ_le 2) (sq_nonneg _)
  refine (hbound.mul_left ((timeClock α 1 ^ r) ^ 2)⁻¹).congr fun k ↦ ?_
  simp only [one_pow, one_mul, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne']

lemma summable_tailError_rpow_of_mem_errorEvent {Ω E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℕ → ℝ} (hα_pos : ∀ k ≥ 1, 0 < α k)
    (hα_lim : Tendsto α atTop (𝓝 0)) (hα_ns : ¬ Summable α)
    {lam T r ϑ : ℝ} (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hT0 : 0 < T) (hr : 1 / 2 < r)
    (hϑ : 1 / (2 * r) < ϑ) (hϑ_pos : 0 < ϑ) {e : ℕ → Ω → E} {ω : Ω}
    (hω : ω ∈ errorEvent α (fun k ↦ timeClock α k ^ r) T e) :
    Summable fun k : ℕ ↦ tailError lam T α e k ω ^ ϑ := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hr_pos : 0 < r := by linarith
  rw [mem_errorEvent_shifted_iff] at hω
  let w : ℕ → ℝ := fun k ↦ timeClock α (windowIndex α T k) ^ (2 * r)
  have hsum_full : Summable fun k : ℕ ↦ w (k + 1) * aggError α T e (k + 1) ω ^ 2 := by
    refine hω.congr fun k ↦ ?_
    have hnn := timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) (windowIndex α T (k + 1))
    dsimp only [w]
    rw [← Real.rpow_natCast (timeClock α (windowIndex α T (k + 1)) ^ r) 2, ← Real.rpow_mul hnn,
      Nat.cast_ofNat, mul_comm r 2]
  let B : ℝ := ∑' j : ℕ, w (j + 1) * aggError α T e (j + 1) ω ^ 2
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) _) _) (sq_nonneg _)
  obtain ⟨Kδ, hKδ1, hKδ⟩ := timeScale_windowIndex_mem_Icc hα_pos hα_lim hα_ns hT0
    (δ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hclk_ge : ∀ k ≥ Kδ + 1,
      (T / 2) * ((k - Kδ : ℕ) : ℝ) ≤ timeClock α (windowIndex α T k) := by
    intro k hk
    have hsum_ge := timeScale_windowIndex_sum_ge (fun i hi ↦ (hKδ i hi).1) le_rfl
      (by omega : Kδ ≤ k)
    have h1K : 1 ≤ windowIndex α T Kδ := hKδ1.trans (le_windowIndex α T Kδ)
    have hγ : windowIndex α T Kδ ≤ windowIndex α T k :=
      (windowIndex_strictMono α T).monotone (by omega)
    have hadd := timeScale_add (α := α) h1K hγ
    have hpos1 : 0 ≤ timeScale α 1 (windowIndex α T Kδ) :=
      timeScale_nonneg (fun i hi ↦ (hα_pos i hi).le) _
    have hsub : timeScale α 1 (windowIndex α T k) ≤ timeClock α (windowIndex α T k) := by
      rw [timeClock_def]
      exact timeScale_mono_right (fun i hi ↦ (hα_pos i hi).le) (Nat.le_succ _)
    linarith [show (1 / 2 : ℝ) * T * (k - Kδ : ℕ) = (T / 2) * (k - Kδ : ℕ) by ring]
  have h2ϑr : 1 < 2 * ϑ * r := by
    have := mul_lt_mul_of_pos_right hϑ (by positivity : 0 < 2 * r)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  let C' : ℝ := ((8 / ((1 - lam) * T)) * B * (T / 2) ^ (-(2 * r))) ^ ϑ
  have hbase : Summable fun m : ℕ ↦ C' * ((m + 1 : ℕ) : ℝ) ^ (-(2 * ϑ * r)) := by
    have h0 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 * ϑ * r))⁻¹ := Real.summable_nat_rpow_inv.mpr h2ϑr
    have h1 := ((summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (2 * ϑ * r))⁻¹) 1).mpr
      h0).mul_left C'
    refine h1.congr fun m ↦ ?_
    rw [Real.rpow_neg (by positivity)]
  rw [← summable_nat_add_iff (Kδ + 1)]
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (tailError_nonneg hlam.2 hT0 α e _ ω) ϑ)
    (fun m ↦ ?_) hbase
  let k : ℕ := m + (Kδ + 1)
  have hk_ge : Kδ + 1 ≤ k := Nat.le_add_left _ m
  have hk1 : 1 ≤ k := by omega
  have hkm : k - Kδ = m + 1 := by omega
  have hclk_m : (T / 2) * ((m + 1 : ℕ) : ℝ) ≤ timeClock α (windowIndex α T k) := by
    simpa only [hkm] using hclk_ge k hk_ge
  have hclk_pos : 0 < timeClock α (windowIndex α T k) :=
    timeClock_pos hα_pos (hk1.trans (le_windowIndex α T k))
  have hwk_pos : 0 < w k := Real.rpow_pos_of_pos hclk_pos (2 * r)
  have htail_le : ∑' i : ℕ, aggError α T e (k + i) ω ^ 2 ≤ B / w k := by
    have hsum_s : Summable fun j : ℕ ↦ aggError α T e j ω ^ 2 := by
      have hω1 := errorEvent_rpow_subset_errorEvent_one hα_pos hr_pos T e
        (by rwa [mem_errorEvent_shifted_iff])
      simpa [mem_errorEvent_iff] using hω1
    have hsum_ki : Summable fun i : ℕ ↦ aggError α T e (k + i) ω ^ 2 :=
      (summable_nat_add_iff k).mpr hsum_s |>.congr fun i ↦ by rw [add_comm]
    have hmul_sum : Summable fun i : ℕ ↦ w k * aggError α T e (k + i) ω ^ 2 :=
      hsum_ki.mul_left (w k)
    have hle_sum : ∀ i : ℕ, w k * aggError α T e (k + i) ω ^ 2 ≤
        w (k + i) * aggError α T e (k + i) ω ^ 2 := fun i ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact Real.rpow_le_rpow (timeClock_nonneg (fun j hj ↦ (hα_pos j hj).le) _)
        (timeClock_mono (fun j hj ↦ (hα_pos j hj).le)
          ((windowIndex_strictMono α T).monotone (Nat.le_add_right k i))) (by positivity)
    have hshift_B : Summable fun i : ℕ ↦ w (k + i) * aggError α T e (k + i) ω ^ 2 := by
      have hs := (summable_nat_add_iff (k - 1)).mpr hsum_full
      refine hs.congr fun i ↦ ?_
      have heq_idx : i + (k - 1) + 1 = k + i := by omega
      rw [heq_idx]
    have htsum1 : w k * ∑' i : ℕ, aggError α T e (k + i) ω ^ 2 ≤
        ∑' i : ℕ, w (k + i) * aggError α T e (k + i) ω ^ 2 := by
      rw [← hsum_ki.tsum_mul_left]
      exact hmul_sum.tsum_le_tsum hle_sum hshift_B
    have htsum2 : ∑' i : ℕ, w (k + i) * aggError α T e (k + i) ω ^ 2 ≤ B := by
      have heq_sum : ∑' i : ℕ, w (k + i) * aggError α T e (k + i) ω ^ 2 =
          ∑' i : ℕ, w (i + (k - 1) + 1) * aggError α T e (i + (k - 1) + 1) ω ^ 2 := by
        congr 1; ext i; rw [show i + (k - 1) + 1 = k + i by omega]
      rw [heq_sum]
      have hsplit := hsum_full.sum_add_tsum_nat_add (k - 1)
      have hsnn : 0 ≤ ∑ j ∈ Finset.range (k - 1),
          w (j + 1) * aggError α T e (j + 1) ω ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg
          (Real.rpow_nonneg (timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) _) _) (sq_nonneg _)
      dsimp only [B]
      linarith
    exact (le_div_iff₀' hwk_pos).mpr (htsum1.trans htsum2)
  have hu_le : tailError lam T α e k ω ≤
      (8 / ((1 - lam) * T)) * B * (T / 2) ^ (-(2 * r)) * ((m + 1 : ℕ) : ℝ) ^ (-(2 * r)) := by
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hw_inv : (w k)⁻¹ ≤ ((T / 2) * ((m + 1 : ℕ) : ℝ)) ^ (-(2 * r)) := by
      dsimp only [w]
      rw [← Real.rpow_neg hclk_pos.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hclk_m (by linarith)
    rw [Real.mul_rpow (by positivity) hm1_pos.le] at hw_inv
    calc tailError lam T α e k ω
        = (8 / ((1 - lam) * T)) * ∑' i : ℕ, aggError α T e (k + i) ω ^ 2 := tailError_def ..
      _ ≤ (8 / ((1 - lam) * T)) * (B / w k) :=
          mul_le_mul_of_nonneg_left htail_le (by positivity)
      _ = (8 / ((1 - lam) * T)) * B * (w k)⁻¹ := by ring
      _ ≤ (8 / ((1 - lam) * T)) * B *
            ((T / 2) ^ (-(2 * r)) * ((m + 1 : ℕ) : ℝ) ^ (-(2 * r))) :=
          mul_le_mul_of_nonneg_left hw_inv (by positivity)
      _ = _ := by ring
  calc tailError lam T α e k ω ^ ϑ
      ≤ ((8 / ((1 - lam) * T)) * B * (T / 2) ^ (-(2 * r)) *
          ((m + 1 : ℕ) : ℝ) ^ (-(2 * r))) ^ ϑ :=
        Real.rpow_le_rpow (tailError_nonneg hlam.2 hT0 α e k ω) hu_le hϑ_pos.le
    _ = C' * (((m + 1 : ℕ) : ℝ) ^ (-(2 * r))) ^ ϑ :=
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _)
    _ = C' * ((m + 1 : ℕ) : ℝ) ^ (-(2 * ϑ * r)) := by
        rw [← Real.rpow_mul (by positivity)]
        congr 2; ring

end BoundedSubsequenceAndSchedule

section WindowTelescoping

variable {E : Type*} [NormedAddCommGroup E]

private lemma norm_seq_windowIndex_sub_windowIndex_le_sum [NormedSpace ℝ E]
    (α : ℕ → ℝ) (T lam : ℝ) (x : ℕ → E) (y : ℕ → E)
    (hstep : ∀ j, ‖y (windowIndex α T (j + 1)) - y (windowIndex α T j)‖ ≤
      windowDiam α T lam x j)
    {m n : ℕ} (hmn : m ≤ n) :
    ‖y (windowIndex α T n) - y (windowIndex α T m)‖ ≤
      ∑ k ∈ Finset.Ico m n, windowDiam α T lam x k := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ j hmj ih =>
    rw [Finset.sum_Ico_succ_top hmj]
    calc ‖y (windowIndex α T (j + 1)) - y (windowIndex α T m)‖
        = ‖(y (windowIndex α T (j + 1)) - y (windowIndex α T j)) +
            (y (windowIndex α T j) - y (windowIndex α T m))‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y (windowIndex α T (j + 1)) - y (windowIndex α T j)‖ +
            ‖y (windowIndex α T j) - y (windowIndex α T m)‖ := norm_add_le _ _
      _ ≤ windowDiam α T lam x j + ∑ k ∈ Finset.Ico m j, windowDiam α T lam x k :=
          add_le_add (hstep j) ih
      _ = ∑ k ∈ Finset.Ico m j, windowDiam α T lam x k + windowDiam α T lam x j := add_comm _ _

/-- Telescoping iterate bound across time-window indices: for `m ≤ n`,
`‖x^{γ_n} - x^{γ_m}‖ ≤ ∑_{k=m}^{n-1} d_k`. -/
theorem norm_windowIndex_sub_windowIndex_le_sum [NormedSpace ℝ E]
    (α : ℕ → ℝ) (T lam : ℝ) (x : ℕ → E) {m n : ℕ} (hmn : m ≤ n) :
    ‖x (windowIndex α T n) - x (windowIndex α T m)‖ ≤
      ∑ k ∈ Finset.Ico m n, windowDiam α T lam x k :=
  norm_seq_windowIndex_sub_windowIndex_le_sum α T lam x x
    (fun j ↦ norm_sub_windowIndex_le_windowDiam α T lam x
      ((mem_windowSet_iff α T j (windowIndex α T (j + 1))).mpr
        ⟨windowIndex_strictMono α T (Nat.lt_succ_self j), le_rfl⟩)) hmn

/-- Telescoping auxiliary-sequence bound across time-window indices: for `m ≤ n`,
`‖z^{γ_n} - z^{γ_m}‖ ≤ ∑_{k=m}^{n-1} d_k`. -/
theorem norm_auxZ_windowIndex_sub_windowIndex_le_sum [NormedSpace ℝ E]
    (α : ℕ → ℝ) (T lam : ℝ) (x : ℕ → E) {m n : ℕ} (hmn : m ≤ n) :
    ‖auxZ lam x (windowIndex α T n) - auxZ lam x (windowIndex α T m)‖ ≤
      ∑ k ∈ Finset.Ico m n, windowDiam α T lam x k :=
  norm_seq_windowIndex_sub_windowIndex_le_sum α T lam x (auxZ lam x)
    (fun j ↦ norm_auxZ_sub_windowIndex_le_windowDiam α T lam x
      ((mem_windowSet_iff α T j (windowIndex α T (j + 1))).mpr
        ⟨windowIndex_strictMono α T (Nat.lt_succ_self j), le_rfl⟩)) hmn

private lemma sum_Ico_windowDiam_le_tsum [NormedSpace ℝ E]
    {α : ℕ → ℝ} {T lam : ℝ} {x : ℕ → E}
    (hsum : Summable fun k : ℕ ↦ windowDiam α T lam x k) {k₀ a b : ℕ} (hka : k₀ ≤ a) :
    ∑ j ∈ Finset.Ico a b, windowDiam α T lam x j ≤
      ∑' i : ℕ, windowDiam α T lam x (k₀ + i) := by
  by_cases hab : a ≤ b
  · have hshift : Summable fun i : ℕ ↦ windowDiam α T lam x (k₀ + i) :=
      (summable_nat_add_iff k₀).mpr hsum |>.congr fun i ↦ by rw [add_comm]
    calc ∑ j ∈ Finset.Ico a b, windowDiam α T lam x j
        ≤ ∑ j ∈ Finset.Ico k₀ b, windowDiam α T lam x j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hka)
            fun _ _ _ ↦ windowDiam_nonneg α T lam x _
      _ = ∑ i ∈ Finset.range (b - k₀), windowDiam α T lam x (k₀ + i) := by
          rw [Finset.sum_Ico_eq_sum_range]
      _ ≤ ∑' i : ℕ, windowDiam α T lam x (k₀ + i) :=
          hshift.sum_le_tsum _ fun _ _ ↦ windowDiam_nonneg α T lam x _
  · rw [Finset.Ico_eq_empty_of_le (Nat.le_of_not_le hab), Finset.sum_empty]
    exact tsum_nonneg fun _ ↦ windowDiam_nonneg α T lam x _

private lemma tendsto_tsum_tail_zero {a : ℕ → ℝ} (hsum : Summable a) :
    Tendsto (fun k : ℕ ↦ ∑' i : ℕ, a (k + i)) atTop (𝓝 0) := by
  have heq : (fun k : ℕ ↦ ∑' i : ℕ, a (k + i)) =
      fun k ↦ (∑' j : ℕ, a j) - ∑ j ∈ Finset.range k, a j := by
    ext k
    have h1 := hsum.sum_add_tsum_nat_add k
    have h2 : ∑' i : ℕ, a (i + k) = ∑' i : ℕ, a (k + i) := by
      congr 1; ext i; rw [add_comm]
    linarith
  rw [heq]
  have hlim :
      Tendsto (fun k ↦ (∑' j : ℕ, a j) - ∑ j ∈ Finset.range k, a j) atTop
        (𝓝 ((∑' j : ℕ, a j) - ∑' j : ℕ, a j)) :=
    tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
  rw [sub_self] at hlim
  exact hlim

/-- Summability of time-window diameters `∑ d_k < ∞` implies `x` is a Cauchy sequence and
converges in any complete normed space `E` (`subsec:toy-example`). -/
theorem tendsto_of_summable_windowDiam [NormedSpace ℝ E] [CompleteSpace E]
    {α : ℕ → ℝ} {T lam : ℝ} {x : ℕ → E}
    (hsum : Summable fun k : ℕ ↦ windowDiam α T lam x k) :
    ∃ xStar : E, Tendsto x atTop (𝓝 xStar) := by
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (tendsto_tsum_tail_zero hsum) (ε / 3) (by positivity)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero (ε / 3) (by positivity)
  let K₀ : ℕ := max K₁ K₂
  refine ⟨windowIndex α T K₀ + 1, fun m hm n hn ↦ ?_⟩
  obtain ⟨km, hkm, hmm⟩ := exists_ge_mem_windowSet_of_lt (Nat.lt_of_succ_le hm)
  obtain ⟨kn, hkn, hmn⟩ := exists_ge_mem_windowSet_of_lt (Nat.lt_of_succ_le hn)
  have hkm1 : K₁ ≤ km := (le_max_left K₁ K₂).trans hkm
  have hkn1 : K₁ ≤ kn := (le_max_left K₁ K₂).trans hkn
  have hkm2 : K₂ ≤ km := (le_max_right K₁ K₂).trans hkm
  have hkn2 : K₂ ≤ kn := (le_max_right K₁ K₂).trans hkn
  have hdm : windowDiam α T lam x km < ε / 3 := by
    have h1 := hK₂ km hkm2
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (windowDiam_nonneg α T lam x km)] at h1
  have hdn : windowDiam α T lam x kn < ε / 3 := by
    have h1 := hK₂ kn hkn2
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (windowDiam_nonneg α T lam x kn)] at h1
  have htail : ∑' i : ℕ, windowDiam α T lam x (K₁ + i) < ε / 3 := by
    have h1 := hK₁ K₁ le_rfl
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun _ ↦ windowDiam_nonneg α T lam x _)] at h1
  have hblocks : ‖x (windowIndex α T km) - x (windowIndex α T kn)‖ < ε / 3 := by
    rcases le_total km kn with hle | hle
    · rw [norm_sub_rev]
      calc ‖x (windowIndex α T kn) - x (windowIndex α T km)‖
          ≤ ∑ j ∈ Finset.Ico km kn, windowDiam α T lam x j :=
            norm_windowIndex_sub_windowIndex_le_sum α T lam x hle
        _ ≤ ∑' i : ℕ, windowDiam α T lam x (K₁ + i) := sum_Ico_windowDiam_le_tsum hsum hkm1
        _ < ε / 3 := htail
    · calc ‖x (windowIndex α T km) - x (windowIndex α T kn)‖
          ≤ ∑ j ∈ Finset.Ico kn km, windowDiam α T lam x j :=
            norm_windowIndex_sub_windowIndex_le_sum α T lam x hle
        _ ≤ ∑' i : ℕ, windowDiam α T lam x (K₁ + i) := sum_Ico_windowDiam_le_tsum hsum hkn1
        _ < ε / 3 := htail
  have hm_diam := (norm_sub_windowIndex_le_windowDiam α T lam x hmm).trans_lt hdm
  have hn_diam := (norm_sub_windowIndex_le_windowDiam α T lam x hmn).trans_lt hdn
  rw [dist_eq_norm]
  calc ‖x m - x n‖
      ≤ ‖x m - x (windowIndex α T km)‖ + ‖x (windowIndex α T km) - x (windowIndex α T kn)‖ +
          ‖x (windowIndex α T kn) - x n‖ := by
        have := norm_add_le ((x m - x (windowIndex α T km)) +
          (x (windowIndex α T km) - x (windowIndex α T kn))) (x (windowIndex α T kn) - x n)
        have hsub : (x m - x (windowIndex α T km)) +
            (x (windowIndex α T km) - x (windowIndex α T kn)) +
            (x (windowIndex α T kn) - x n) = x m - x n := by abel
        rw [hsub] at this
        linarith [norm_add_le (x m - x (windowIndex α T km))
          (x (windowIndex α T km) - x (windowIndex α T kn))]
    _ = ‖x m - x (windowIndex α T km)‖ + ‖x (windowIndex α T km) - x (windowIndex α T kn)‖ +
          ‖x n - x (windowIndex α T kn)‖ := by rw [norm_sub_rev (x (windowIndex α T kn)) (x n)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Tail iterate-distance bound at window boundary `γ_m` when `∑ d_k < ∞` and `x^k → x^*`:
`‖x^{γ_m} - x^*‖ ≤ ∑_{i=0}^∞ d_{m + i}`. -/
theorem norm_windowIndex_sub_limit_le_tsum_windowDiam [NormedSpace ℝ E]
    {α : ℕ → ℝ} {T lam : ℝ} {x : ℕ → E} {xStar : E}
    (hsum : Summable fun k : ℕ ↦ windowDiam α T lam x k)
    (hlim : Tendsto x atTop (𝓝 xStar)) (m : ℕ) :
    ‖x (windowIndex α T m) - xStar‖ ≤ ∑' i : ℕ, windowDiam α T lam x (m + i) := by
  have hlim_sub : Tendsto (fun n ↦ ‖x (windowIndex α T m) - x (windowIndex α T n)‖) atTop
      (𝓝 ‖x (windowIndex α T m) - xStar‖) :=
    ((tendsto_const_nhds.sub (hlim.comp (windowIndex_strictMono α T).tendsto_atTop)).norm)
  refine le_of_tendsto hlim_sub (eventually_ge_atTop m |>.mono fun n hmn ↦ ?_)
  rw [norm_sub_rev]
  exact (norm_windowIndex_sub_windowIndex_le_sum α T lam x hmn).trans
    (sum_Ico_windowDiam_le_tsum hsum le_rfl)

/-- Tail iterate-distance bound for any `ℓ ∈ Γ_m`: `‖x^ℓ - x^*‖ ≤ d_m + ∑_{i=0}^∞ d_{m+i}`
when `∑ d_k < ∞` and `x^k → x^*`. -/
theorem norm_sub_limit_le_tsum_windowDiam [NormedSpace ℝ E]
    {α : ℕ → ℝ} {T lam : ℝ} {x : ℕ → E} {xStar : E}
    (hsum : Summable fun k : ℕ ↦ windowDiam α T lam x k)
    (hlim : Tendsto x atTop (𝓝 xStar)) {m ℓ : ℕ} (hℓ : ℓ ∈ windowSet α T m) :
    ‖x ℓ - xStar‖ ≤ windowDiam α T lam x m + ∑' i : ℕ, windowDiam α T lam x (m + i) := by
  calc ‖x ℓ - xStar‖
      ≤ ‖x ℓ - x (windowIndex α T m)‖ + ‖x (windowIndex α T m) - xStar‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ windowDiam α T lam x m + ∑' i : ℕ, windowDiam α T lam x (m + i) :=
        add_le_add (norm_sub_windowIndex_le_windowDiam α T lam x hℓ)
          (norm_windowIndex_sub_limit_le_tsum_windowDiam hsum hlim m)

end WindowTelescoping

section IterateConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pathwise iterate convergence (`thm:finite sum`): if `ω` lies in the weighted error event
`errorEvent α (fun k ↦ timeClock α k ^ r) (canonicalWindow L lam nu) e` (`r > 1/2`) and in the
bounded-subsequence event `boundedSubseqEvent x`, then `{x^k(ω)}` has summable window diameters
and converges to a critical point `x^* ∈ critSet f`. -/
theorem iterate_convergence_pathwise [ProperSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {L fLow lam nu σ r : ℝ} {f : E → ℝ}
    {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hkl : HasLojasiewiczOnCrit f)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_anti : AntitoneOn α (Set.Ici 1))
    (hα_ns : ¬ Summable α) (hr : 1 / 2 < r)
    (hα_sum : Summable fun k : ℕ ↦ α k ^ 2 * timeClock α k ^ (2 * r))
    (hx : IsSGDMProcess ℱ f lam nu α x e) (he : IsSGDMNoise e ℱ P σ) {ω : Ω}
    (hω_s : ω ∈ errorEvent α (fun k ↦ timeClock α k ^ r) (canonicalWindow L lam nu) e)
    (hω_x : ω ∈ boundedSubseqEvent x) :
    ∃ xStar ∈ critSet f,
      Summable (fun k : ℕ ↦ windowDiam α (canonicalWindow L lam nu) lam (fun j ↦ x j ω) k) ∧
      Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) := by
  let T := canonicalWindow L lam nu
  have hL : 0 < L := hf.pos
  have hT0 : 0 < T := canonicalWindow_pos hL hlam.2 hnu
  have hαβ := isAdmissibleStepSize_timeClock_rpow hα_pos hα_anti hα_ns hr hα_sum
  have hα := hαβ.isBasicStepSize
  have hω_1 : ω ∈ errorEvent α (fun _ ↦ 1) T e :=
    errorEvent_rpow_subset_errorEvent_one hα_pos (by linarith) T e hω_s
  obtain ⟨fStar, K_T, hK_T1, hfStar_le, hstep_u, hd_lim, hxz_lim, hxprev_lim, hgx_lim, _,
      hfx_lim, hfz_lim⟩ :=
    global_convergence_pathwise hf hlam hnu hα hx he hω_1
  obtain ⟨xStar, φ, hφ_mono, hφ_lim⟩ := exists_cluster_point_of_mem_boundedSubseqEvent hω_x
  have hxStar_crit : xStar ∈ critSet f := by
    rw [mem_critSet_iff]
    have h1 : Tendsto (fun k ↦ ‖gradient f (x (φ k) ω)‖) atTop (𝓝 ‖gradient f xStar‖) :=
      ((hf.hasLipschitzGrad.continuous_grad.tendsto xStar).comp hφ_lim).norm
    have h2 : Tendsto (fun k ↦ ‖gradient f (x (φ k) ω)‖) atTop (𝓝 0) :=
      hgx_lim.comp hφ_mono.tendsto_atTop
    exact norm_eq_zero.mp (tendsto_nhds_unique h1 h2)
  have hfStar_eq : fStar = f xStar := by
    have h1 : Tendsto (fun k ↦ f (x (φ k) ω)) atTop (𝓝 (f xStar)) :=
      (hf.hasLipschitzGrad.continuous.tendsto xStar).comp hφ_lim
    have h2 : Tendsto (fun k ↦ f (x (φ k) ω)) atTop (𝓝 fStar) :=
      hfx_lim.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h2 h1
  subst hfStar_eq
  obtain ⟨θ, _, hkl_at⟩ := hasLojasiewiczOnCrit_iff.mp hkl xStar hxStar_crit
  have hθ_mem : θ ∈ Set.Ico (1 / 2 : ℝ) 1 := (hasSmoothLojasiewiczAt_iff.mp hkl_at).1
  obtain ⟨U, hU, η, hη, C, hC, hmer_kl⟩ := merit_smooth_lojasiewicz_at hf hlam hkl_at
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU
  let ϑ : ℝ := max θ ((1 / (2 * r) + 1) / 2)
  have hr2_lt1 : 1 / (2 * r) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hϑ_lo : θ ≤ ϑ := le_max_left _ _
  have hϑ_hi : ϑ < 1 := max_lt hθ_mem.2 (by linarith)
  have hϑ_gt : 1 / (2 * r) < ϑ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (by norm_num) (hθ_mem.1.trans hϑ_lo)
  have hu_ϑ_sum : Summable fun k : ℕ ↦ tailError lam T α e k ω ^ ϑ :=
    summable_tailError_rpow_of_mem_errorEvent hα_pos hαβ.tendsto_zero hα_ns hlam hT0 hr hϑ_gt
      hϑ_pos hω_s
  let ak : ℕ → E := fun k ↦ meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)
  let bk : ℕ → E := fun k ↦ auxZ lam (fun j ↦ x j ω) (windowIndex α T k)
  let dk : ℕ → ℝ := fun k ↦ windowDiam α T lam (fun j ↦ x j ω) k
  let uk : ℕ → ℝ := fun k ↦ tailError lam T α e k ω
  let Ψ : ℕ → ℝ := fun k ↦ klPotential f L lam C ϑ (f xStar) (ak k) (bk k) (uk k)
  let sM : ℝ := 150 * (1 + 2 * nu) / (1 - lam) ^ 3
  let sC : ℝ := 3 * (1 + 2 * nu) * C * T
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hsM_nn : 0 ≤ sM := div_nonneg (by positivity) (pow_nonneg h1lam.le 3)
  have hsC_nn : 0 ≤ sC := by positivity
  have hsum_s : Summable fun j : ℕ ↦ aggError α T e j ω ^ 2 := by
    simpa [mem_errorEvent_iff] using hω_1
  have hu_lim := tendsto_tailError_zero lam T α e hsum_s
  have hxz_γ_sq : Tendsto (fun k ↦ ‖bk k - ak k‖ ^ 2) atTop (𝓝 0) := by
    have hmf_lim : Tendsto (fun k ↦ ‖ak k - x (windowIndex α T k) ω‖) atTop (𝓝 0) := by
      by_cases hlam0 : lam = 0
      · subst hlam0
        have heq : (fun k ↦ ‖ak k - x (windowIndex α T k) ω‖) = fun k ↦
            ‖x (windowIndex α T k) ω - x (windowIndex α T k - 1) ω‖ := by
          ext k; simp only [ak, meritFirst_zero, norm_sub_rev]
        rw [heq]
        exact hxprev_lim.comp (windowIndex_strictMono α T).tendsto_atTop
      · simp only [ak, meritFirst_of_ne hlam0, sub_self, norm_zero]
        exact tendsto_const_nhds
    have htri : Tendsto (fun k ↦ ‖bk k - ak k‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa only [add_zero] using
          (hxz_lim.comp (windowIndex_strictMono α T).tendsto_atTop).add hmf_lim)
      calc ‖bk k - ak k‖
          ≤ ‖bk k - x (windowIndex α T k) ω‖ + ‖x (windowIndex α T k) ω - ak k‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖x (windowIndex α T k) ω - bk k‖ + ‖ak k - x (windowIndex α T k) ω‖ := by
            rw [norm_sub_rev (bk k) (x (windowIndex α T k) ω),
              norm_sub_rev (x (windowIndex α T k) ω) (ak k)]
    simpa only [zero_pow two_ne_zero] using htri.pow 2
  have hfz_γ : Tendsto (fun k ↦ f (bk k)) atTop (𝓝 (f xStar)) :=
    hfz_lim.comp (windowIndex_strictMono α T).tendsto_atTop
  have hmer_lim : Tendsto (fun k ↦ merit f L lam (ak k) (bk k)) atTop (𝓝 (f xStar)) := by
    have heq : (fun k ↦ merit f L lam (ak k) (bk k)) =
        fun k ↦ f (bk k) + meritZeta L lam * ‖bk k - ak k‖ ^ 2 := by
      ext k; exact merit_def f L lam (ak k) (bk k)
    rw [heq]
    simpa only [mul_zero, add_zero] using hfz_γ.add (hxz_γ_sq.const_mul (meritZeta L lam))
  have hy_lim : Tendsto (fun k ↦ merit f L lam (ak k) (bk k) - f xStar + uk k) atTop (𝓝 0) := by
    simpa only [sub_self, zero_add] using (hmer_lim.sub_const (f xStar)).add hu_lim
  have hΨ_lim : Tendsto Ψ atTop (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (1 - ϑ) (Or.inr (sub_pos.mpr hϑ_hi).le)).tendsto
    rw [Real.zero_rpow (sub_pos.mpr hϑ_hi).ne'] at hc
    have hcomp :
        Tendsto (fun k ↦ (merit f L lam (ak k) (bk k) - f xStar + uk k) ^ (1 - ϑ))
          atTop (𝓝 0) :=
      hc.comp hy_lim
    simpa only [Ψ, klPotential_def, mul_zero] using hcomp.const_mul ((C * (1 - ϑ))⁻¹)
  have hu_tail_lim := tendsto_tsum_tail_zero hu_ϑ_sum
  obtain ⟨K_kl, hK_kl1, hkl_win⟩ := kl_window_ineq_unified hf hlam hnu hαβ hx he
  obtain ⟨K_fx, hK_fx⟩ := Metric.tendsto_atTop.mp hfx_lim η hη
  obtain ⟨K_fz, hK_fz⟩ := Metric.tendsto_atTop.mp hfz_lim η hη
  obtain ⟨K_m1, hK_m1⟩ := Metric.tendsto_atTop.mp hmer_lim 1 one_pos
  obtain ⟨K_xz, hK_xz⟩ := Metric.tendsto_atTop.mp hxz_lim (r₀ / 3) (by positivity)
  obtain ⟨K_xp, hK_xp⟩ := Metric.tendsto_atTop.mp hxprev_lim (r₀ / 3) (by positivity)
  have hrem_lim : Tendsto (fun t ↦ sM * Ψ t + sC * ∑' i : ℕ, uk (t + i) ^ ϑ) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hΨ_lim.const_mul sM).add (hu_tail_lim.const_mul sC)
  obtain ⟨K_rem, hK_rem⟩ := Metric.tendsto_atTop.mp hrem_lim (r₀ / 3) (by positivity)
  obtain ⟨K_φ, hK_φ⟩ := Metric.tendsto_atTop.mp hφ_lim (r₀ / 6) (by positivity)
  obtain ⟨K_d, hK_d⟩ := Metric.tendsto_atTop.mp hd_lim (r₀ / 6) (by positivity)
  let K₀ : ℕ :=
    max (max (max K_T K_kl) (max (K_fx + 1) (max K_fz K_m1)))
      (max (max K_xz K_xp) (max K_rem K_d))
  have hK_T_le : K_T ≤ K₀ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hK_kl_le : K_kl ≤ K₀ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hK_fx_le : K_fx + 1 ≤ K₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hK_fz_le : K_fz ≤ K₀ :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hK_m1_le : K_m1 ≤ K₀ :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hK_xz_le : K_xz ≤ K₀ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hK_xp_le : K_xp ≤ K₀ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hK_rem_le : K_rem ≤ K₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK_d_le : K_d ≤ K₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨j, hj_gt, hj_φ⟩ :=
    ((hφ_mono.tendsto_atTop.eventually (eventually_gt_atTop (windowIndex α T K₀))).and
      (eventually_ge_atTop K_φ)).exists
  obtain ⟨t, ht_K₀, ht_mem⟩ := exists_ge_mem_windowSet_of_lt hj_gt
  have ht_x : ‖x (windowIndex α T t) ω - xStar‖ < r₀ / 3 := by
    have hφ_lt : ‖x (φ j) ω - xStar‖ < r₀ / 6 := by
      simpa only [dist_eq_norm] using hK_φ j hj_φ
    have hd_lt : dk t < r₀ / 6 := by
      have h1 := hK_d t (hK_d_le.trans ht_K₀)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (windowDiam_nonneg α T lam _ t)] at h1
    have hdiam := (norm_sub_windowIndex_le_windowDiam α T lam (fun i ↦ x i ω) ht_mem).trans_lt
      hd_lt
    calc ‖x (windowIndex α T t) ω - xStar‖
        ≤ ‖x (windowIndex α T t) ω - x (φ j) ω‖ + ‖x (φ j) ω - xStar‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖x (φ j) ω - x (windowIndex α T t) ω‖ + ‖x (φ j) ω - xStar‖ := by rw [norm_sub_rev]
      _ < r₀ / 6 + r₀ / 6 := add_lt_add hdiam hφ_lt
      _ = r₀ / 3 := by ring
  have hrem_t : sM * Ψ t + sC * ∑' i : ℕ, uk (t + i) ^ ϑ < r₀ / 3 := by
    have h1 := hK_rem t (hK_rem_le.trans ht_K₀)
    have hnn : 0 ≤ sM * Ψ t + sC * ∑' i : ℕ, uk (t + i) ^ ϑ := by
      have hΨ_nn : 0 ≤ Ψ t :=
        klPotential_nonneg hC hϑ_hi (by linarith [hfStar_le t (hK_T_le.trans ht_K₀)])
      have hut_nn : 0 ≤ ∑' i : ℕ, uk (t + i) ^ ϑ :=
        tsum_nonneg fun i ↦ Real.rpow_nonneg (tailError_nonneg hlam.2 hT0 α e _ ω) ϑ
      positivity
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
  have hΨ_nn : ∀ k ≥ t, 0 ≤ Ψ k := fun k hk ↦
    klPotential_nonneg hC hϑ_hi (by linarith [hfStar_le k (hK_T_le.trans (ht_K₀.trans hk))])
  have hkl_apply : ∀ k ≥ t, ak k ∈ Metric.ball xStar r₀ → bk k ∈ Metric.ball xStar r₀ →
      dk k ≤ sM * (Ψ k - Ψ (k + 1)) + sC * uk k ^ ϑ := by
    intro k hk ha_ball hb_ball
    have hk1 : K_T ≤ k := hK_T_le.trans (ht_K₀.trans hk)
    have hk2 : K_kl ≤ k := hK_kl_le.trans (ht_K₀.trans hk)
    have hfx_k : |f (ak k) - f xStar| < η := by
      have hk_fx : K_fx + 1 ≤ k := hK_fx_le.trans (ht_K₀.trans hk)
      have hγ_ge : K_fx + 1 ≤ windowIndex α T k := hk_fx.trans (le_windowIndex α T k)
      by_cases hlam0 : lam = 0
      · have heq : ak k = x (windowIndex α T k - 1) ω := by simp only [ak, hlam0, meritFirst_zero]
        rw [heq]
        simpa only [Real.dist_eq] using hK_fx (windowIndex α T k - 1) (by omega)
      · have heq : ak k = x (windowIndex α T k) ω := by
          simp only [ak, meritFirst_of_ne hlam0]
        rw [heq]
        simpa only [Real.dist_eq] using hK_fx (windowIndex α T k) (by omega)
    have hfz_k : |f (bk k) - f xStar| < η := by
      have hk_fz : K_fz ≤ k := hK_fz_le.trans (ht_K₀.trans hk)
      simpa only [Real.dist_eq] using hK_fz (windowIndex α T k) (hk_fz.trans (le_windowIndex α T k))
    have hm1_k : |merit f L lam (ak k) (bk k) - f xStar| < 1 := by
      have hk_m1 : K_m1 ≤ k := hK_m1_le.trans (ht_K₀.trans hk)
      simpa only [Real.dist_eq] using hK_m1 k hk_m1
    have hkl_ineq : C * |merit f L lam (ak k) (bk k) - f xStar| ^ θ ≤
        ‖meritGrad f L lam (ak k) (bk k)‖ :=
      hmer_kl (ak k) ⟨hr₀_sub ha_ball, hfx_k⟩ (bk k) ⟨hr₀_sub hb_ball, hfz_k⟩
    exact hkl_win ω hω_1 xStar hC hθ_mem hϑ_lo hϑ_hi k hk2 hkl_ineq hm1_k
      (hfStar_le k hk1) (hfStar_le (k + 1) (by omega))
  have ha_t : ak t ∈ Metric.ball xStar r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    by_cases hlam0 : lam = 0
    · have heq : ak t = x (windowIndex α T t - 1) ω := by simp only [ak, hlam0, meritFirst_zero]
      have ht_xp : K_xp ≤ windowIndex α T t :=
        hK_xp_le.trans (ht_K₀.trans (le_windowIndex α T t))
      have hxp := hK_xp (windowIndex α T t) ht_xp
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hxp
      rw [heq]
      calc ‖x (windowIndex α T t - 1) ω - xStar‖
          ≤ ‖x (windowIndex α T t - 1) ω - x (windowIndex α T t) ω‖ +
              ‖x (windowIndex α T t) ω - xStar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖x (windowIndex α T t) ω - x (windowIndex α T t - 1) ω‖ +
              ‖x (windowIndex α T t) ω - xStar‖ := by rw [norm_sub_rev]
        _ < r₀ / 3 + r₀ / 3 := add_lt_add hxp ht_x
        _ < r₀ := by linarith
    · have heq : ak t = x (windowIndex α T t) ω := by simp only [ak, meritFirst_of_ne hlam0]
      rw [heq]
      linarith
  have hb_t : bk t ∈ Metric.ball xStar r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have ht_xz : K_xz ≤ windowIndex α T t :=
      hK_xz_le.trans (ht_K₀.trans (le_windowIndex α T t))
    have hxz := hK_xz (windowIndex α T t) ht_xz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hxz
    calc ‖bk t - xStar‖
        ≤ ‖bk t - x (windowIndex α T t) ω‖ + ‖x (windowIndex α T t) ω - xStar‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖x (windowIndex α T t) ω - bk t‖ + ‖x (windowIndex α T t) ω - xStar‖ := by
          rw [norm_sub_rev]
      _ < r₀ / 3 + r₀ / 3 := add_lt_add hxz ht_x
      _ < r₀ := by linarith
  have hind : ∀ k ≥ t,
      ak k ∈ Metric.ball xStar r₀ ∧ bk k ∈ Metric.ball xStar r₀ ∧
        ∑ i ∈ Finset.Ico t (k + 1), dk i ≤
          sM * (Ψ t - Ψ (k + 1)) + sC * ∑ i ∈ Finset.Ico t (k + 1), uk i ^ ϑ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      refine ⟨ha_t, hb_t, ?_⟩
      simpa only [Nat.Ico_succ_singleton, Finset.sum_singleton] using hkl_apply t le_rfl ha_t hb_t
    | succ m hm ih =>
      have hu_sum_le : ∑ i ∈ Finset.Ico t (m + 1), uk i ^ ϑ ≤ ∑' i : ℕ, uk (t + i) ^ ϑ := by
        have hshift : Summable fun i : ℕ ↦ uk (t + i) ^ ϑ :=
          (summable_nat_add_iff t).mpr hu_ϑ_sum |>.congr fun i ↦ by rw [add_comm]
        rw [Finset.sum_Ico_eq_sum_range]
        exact hshift.sum_le_tsum _ fun _ _ ↦
          Real.rpow_nonneg (tailError_nonneg hlam.2 hT0 α e _ ω) ϑ
      have hsum_dk_lt : ∑ i ∈ Finset.Ico t (m + 1), dk i < r₀ / 3 := by
        have hΨ_m1 : 0 ≤ Ψ (m + 1) := hΨ_nn (m + 1) (by omega)
        calc ∑ i ∈ Finset.Ico t (m + 1), dk i
            ≤ sM * (Ψ t - Ψ (m + 1)) + sC * ∑ i ∈ Finset.Ico t (m + 1), uk i ^ ϑ := ih.2.2
          _ ≤ sM * Ψ t + sC * ∑' i : ℕ, uk (t + i) ^ ϑ := by
              nlinarith [hsM_nn, hsC_nn, hΨ_m1, hu_sum_le]
          _ < r₀ / 3 := hrem_t
      have ha_m1 : ak (m + 1) ∈ Metric.ball xStar r₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hak_dist : ‖ak (m + 1) - x (windowIndex α T t) ω‖ ≤
            ∑ i ∈ Finset.Ico t (m + 1), dk i := by
          by_cases hlam0 : lam = 0
          · have heq : ak (m + 1) = x (windowIndex α T (m + 1) - 1) ω := by
              simp only [ak, hlam0, meritFirst_zero]
            rw [heq, Finset.sum_Ico_succ_top hm]
            have hlt_γ : windowIndex α T m < windowIndex α T (m + 1) :=
              windowIndex_strictMono α T (Nat.lt_succ_self m)
            have hlast : ‖x (windowIndex α T (m + 1) - 1) ω - x (windowIndex α T m) ω‖ ≤ dk m := by
              rcases eq_or_lt_of_le (by omega : windowIndex α T m ≤ windowIndex α T (m + 1) - 1)
                  with heq_γ | hgt_γ
              · rw [← heq_γ, sub_self, norm_zero]
                exact windowDiam_nonneg α T lam _ m
              · exact norm_sub_windowIndex_le_windowDiam α T lam (fun j ↦ x j ω)
                  ((mem_windowSet_iff α T m (windowIndex α T (m + 1) - 1)).mpr ⟨hgt_γ, by omega⟩)
            calc ‖x (windowIndex α T (m + 1) - 1) ω - x (windowIndex α T t) ω‖
                ≤ ‖x (windowIndex α T (m + 1) - 1) ω - x (windowIndex α T m) ω‖ +
                    ‖x (windowIndex α T m) ω - x (windowIndex α T t) ω‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ dk m + ∑ i ∈ Finset.Ico t m, dk i :=
                  add_le_add hlast
                    (norm_windowIndex_sub_windowIndex_le_sum α T lam (fun j ↦ x j ω) hm)
              _ = ∑ i ∈ Finset.Ico t m, dk i + dk m := add_comm _ _
          · have heq : ak (m + 1) = x (windowIndex α T (m + 1)) ω := by
              simp only [ak, meritFirst_of_ne hlam0]
            rw [heq]
            exact norm_windowIndex_sub_windowIndex_le_sum α T lam (fun j ↦ x j ω)
              (by omega : t ≤ m + 1)
        calc ‖ak (m + 1) - xStar‖
            ≤ ‖ak (m + 1) - x (windowIndex α T t) ω‖ + ‖x (windowIndex α T t) ω - xStar‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < r₀ / 3 + r₀ / 3 := add_lt_add (hak_dist.trans_lt hsum_dk_lt) ht_x
          _ < r₀ := by linarith
      have hb_m1 : bk (m + 1) ∈ Metric.ball xStar r₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hbt_norm : ‖bk t - xStar‖ < 2 * r₀ / 3 := by
          have := Metric.mem_ball.mp hb_t
          rw [dist_eq_norm] at this
          have ht_xz : K_xz ≤ windowIndex α T t :=
            hK_xz_le.trans (ht_K₀.trans (le_windowIndex α T t))
          have hxz := hK_xz (windowIndex α T t) ht_xz
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hxz
          calc ‖bk t - xStar‖
              ≤ ‖bk t - x (windowIndex α T t) ω‖ + ‖x (windowIndex α T t) ω - xStar‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ = ‖x (windowIndex α T t) ω - bk t‖ + ‖x (windowIndex α T t) ω - xStar‖ := by
                rw [norm_sub_rev]
            _ < r₀ / 3 + r₀ / 3 := add_lt_add hxz ht_x
            _ = 2 * r₀ / 3 := by ring
        have hbk_dist : ‖bk (m + 1) - bk t‖ ≤ ∑ i ∈ Finset.Ico t (m + 1), dk i :=
          norm_auxZ_windowIndex_sub_windowIndex_le_sum α T lam (fun j ↦ x j ω)
            (by omega : t ≤ m + 1)
        calc ‖bk (m + 1) - xStar‖
            ≤ ‖bk (m + 1) - bk t‖ + ‖bk t - xStar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < r₀ / 3 + 2 * r₀ / 3 := add_lt_add (hbk_dist.trans_lt hsum_dk_lt) hbt_norm
          _ = r₀ := by ring
      refine ⟨ha_m1, hb_m1, ?_⟩
      have hstep_m1 := hkl_apply (m + 1) (by omega) ha_m1 hb_m1
      rw [Finset.sum_Ico_succ_top (by omega : t ≤ m + 1),
        Finset.sum_Ico_succ_top (by omega : t ≤ m + 1)]
      have hih := ih.2.2
      linarith
  have hsum_dk : Summable dk := by
    rw [← summable_nat_add_iff t]
    refine summable_of_sum_range_le (c := sM * Ψ t + sC * ∑' i : ℕ, uk (t + i) ^ ϑ)
      (fun _ ↦ windowDiam_nonneg α T lam _ _) fun N ↦ ?_
    have hΨ_nn' : 0 ≤ Ψ (t + N + 1) := hΨ_nn (t + N + 1) (by omega)
    have hbound := (hind (t + N) (Nat.le_add_right t N)).2.2
    have hIco_le : ∑ j ∈ Finset.range N, dk (j + t) ≤ ∑ i ∈ Finset.Ico t (t + N + 1), dk i := by
      have heq : ∑ j ∈ Finset.range N, dk (j + t) = ∑ i ∈ Finset.Ico t (t + N), dk i := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.le_succ _))
        fun _ _ _ ↦ windowDiam_nonneg α T lam _ _
    have hu_le : ∑ i ∈ Finset.Ico t (t + N + 1), uk i ^ ϑ ≤ ∑' i : ℕ, uk (t + i) ^ ϑ := by
      have hshift : Summable fun i : ℕ ↦ uk (t + i) ^ ϑ :=
        (summable_nat_add_iff t).mpr hu_ϑ_sum |>.congr fun i ↦ by rw [add_comm]
      rw [Finset.sum_Ico_eq_sum_range]
      exact hshift.sum_le_tsum _ fun _ _ ↦
        Real.rpow_nonneg (tailError_nonneg hlam.2 hT0 α e _ ω) ϑ
    calc ∑ j ∈ Finset.range N, dk (j + t)
        ≤ ∑ i ∈ Finset.Ico t (t + N + 1), dk i := hIco_le
      _ ≤ sM * (Ψ t - Ψ (t + N + 1)) + sC * ∑ i ∈ Finset.Ico t (t + N + 1), uk i ^ ϑ := hbound
      _ ≤ sM * Ψ t + sC * ∑' i : ℕ, uk (t + i) ^ ϑ := by
          nlinarith [hsM_nn, hsC_nn, hΨ_nn', hu_le]
  obtain ⟨yStar, hyStar⟩ := tendsto_of_summable_windowDiam hsum_dk
  have hy_eq : yStar = xStar :=
    tendsto_nhds_unique (hyStar.comp hφ_mono.tendsto_atTop) hφ_lim
  exact ⟨xStar, hxStar_crit, hsum_dk, hy_eq ▸ hyStar⟩

/-- Almost-sure dichotomy for iterate convergence (`thm:finite sum`): under `IsSGDMNoise`,
`IsSmoothLowerBounded`, `HasLojasiewiczOnCrit`, `λ ∈ [0, 1)`, `ν ≥ 0`, and weighted
square-summable step sizes with `r > 1/2`, the event
`{ω | ‖x^k(ω)‖ → ∞ ∨ ∃ x^* ∈ critSet f, x^k(ω) → x^*}` holds almost surely
(with probability `1`). -/
theorem iterate_convergence_ae_dichotomy [ProperSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {L fLow lam nu σ r : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hkl : HasLojasiewiczOnCrit f)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_anti : AntitoneOn α (Set.Ici 1))
    (hα_ns : ¬ Summable α) (hr : 1 / 2 < r)
    (hα_sum : Summable fun k : ℕ ↦ α k ^ 2 * timeClock α k ^ (2 * r))
    (hx : IsSGDMProcess ℱ f lam nu α x e) (he : IsSGDMNoise e ℱ P σ) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω‖) atTop atTop ∨
      ∃ xStar ∈ critSet f, Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) := by
  have hαβ := isAdmissibleStepSize_timeClock_rpow hα_pos hα_anti hα_ns hr hα_sum
  filter_upwards [ae_mem_errorEvent he hαβ (T := canonicalWindow L lam nu)] with ω hω
  by_cases hbx : ω ∈ boundedSubseqEvent x
  · obtain ⟨xStar, hxStar, _, hlim⟩ :=
      iterate_convergence_pathwise hf hkl hlam hnu hα_pos hα_anti hα_ns hr hα_sum hx he hω hbx
    exact Or.inr ⟨xStar, hxStar, hlim⟩
  · exact Or.inl (not_mem_boundedSubseqEvent_iff_tendsto.mp hbx)

/-- Exact probability-`1` formulation of `thm:finite sum`:
`P {ω | ‖x^k(ω)‖ → ∞ ∨ ∃ x^* ∈ critSet f, x^k(ω) → x^*} = 1`. -/
theorem iterate_convergence_event_prob_eq_one [ProperSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {L fLow lam nu σ r : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hkl : HasLojasiewiczOnCrit f)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_anti : AntitoneOn α (Set.Ici 1))
    (hα_ns : ¬ Summable α) (hr : 1 / 2 < r)
    (hα_sum : Summable fun k : ℕ ↦ α k ^ 2 * timeClock α k ^ (2 * r))
    (hx : IsSGDMProcess ℱ f lam nu α x e) (he : IsSGDMNoise e ℱ P σ) :
    P {ω : Ω | Tendsto (fun k ↦ ‖x k ω‖) atTop atTop ∨
        ∃ xStar ∈ critSet f, Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar)} = 1 := by
  have hαβ := isAdmissibleStepSize_timeClock_rpow hα_pos hα_anti hα_ns hr hα_sum
  have hsub : errorEvent α (fun k ↦ timeClock α k ^ r) (canonicalWindow L lam nu) e ⊆
      {ω : Ω | Tendsto (fun k ↦ ‖x k ω‖) atTop atTop ∨
        ∃ xStar ∈ critSet f, Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar)} := by
    intro ω hω
    by_cases hbx : ω ∈ boundedSubseqEvent x
    · obtain ⟨xStar, hxStar, _, hlim⟩ :=
        iterate_convergence_pathwise hf hkl hlam hnu hα_pos hα_anti hα_ns hr hα_sum hx he hω hbx
      exact Or.inr ⟨xStar, hxStar, hlim⟩
    · exact Or.inl (not_mem_boundedSubseqEvent_iff_tendsto.mp hbx)
  have hge1 : 1 ≤ P {ω : Ω | Tendsto (fun k ↦ ‖x k ω‖) atTop atTop ∨
      ∃ xStar ∈ critSet f, Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar)} := by
    calc (1 : ENNReal)
        = P (errorEvent α (fun k ↦ timeClock α k ^ r) (canonicalWindow L lam nu) e) :=
          (prob_errorEvent_eq_one he hαβ).symm
      _ ≤ _ := measure_mono hsub
  exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) hge1

/-- Iterate convergence on `boundedSubseqEvent x` (`rem:iter conv`): there exists a strongly
measurable map `xStar : Ω → E` such that almost surely on `boundedSubseqEvent x`,
`xStar ω ∈ critSet f` and `x^k(ω) → xStar ω`. Moreover, if `P (boundedSubseqEvent x) = 1`,
convergence to `xStar ω ∈ critSet f` holds almost surely on `Ω`. -/
theorem iterate_convergence_on_boundedSubseqEvent [ProperSpace E] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {L fLow lam nu σ r : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hkl : HasLojasiewiczOnCrit f)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_anti : AntitoneOn α (Set.Ici 1))
    (hα_ns : ¬ Summable α) (hr : 1 / 2 < r)
    (hα_sum : Summable fun k : ℕ ↦ α k ^ 2 * timeClock α k ^ (2 * r))
    (hx : IsSGDMProcess ℱ f lam nu α x e) (he : IsSGDMNoise e ℱ P σ) :
    ∃ xStar : Ω → E, StronglyMeasurable xStar ∧
      (∀ᵐ ω ∂P, ω ∈ boundedSubseqEvent x →
        xStar ω ∈ critSet f ∧ Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar ω))) ∧
      (P (boundedSubseqEvent x) = 1 →
        ∀ᵐ ω ∂P, xStar ω ∈ critSet f ∧ Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar ω))) := by
  refine ⟨limitIter x, stronglyMeasurable_limitIter fun k ↦ (hx.stronglyAdapted k).mono (ℱ.le k),
    ?_, ?_⟩
  · have hαβ := isAdmissibleStepSize_timeClock_rpow hα_pos hα_anti hα_ns hr hα_sum
    filter_upwards [ae_mem_errorEvent he hαβ (T := canonicalWindow L lam nu)] with ω hω hbx
    obtain ⟨z, hz_crit, _, hz_lim⟩ :=
      iterate_convergence_pathwise hf hkl hlam hnu hα_pos hα_anti hα_ns hr hα_sum hx he hω hbx
    obtain ⟨hlim, heq⟩ := tendsto_limitIter_of_tendsto hz_lim
    exact ⟨heq ▸ hz_crit, hlim⟩
  · intro hbx1
    have hαβ := isAdmissibleStepSize_timeClock_rpow hα_pos hα_anti hα_ns hr hα_sum
    have hbx_ae : ∀ᵐ ω ∂P, ω ∈ boundedSubseqEvent x :=
      (mem_ae_iff_prob_eq_one
        (measurableSet_boundedSubseqEvent fun k ↦ (hx.stronglyAdapted k).mono (ℱ.le k))).mpr hbx1
    filter_upwards [ae_mem_errorEvent he hαβ (T := canonicalWindow L lam nu), hbx_ae]
      with ω hω hbx
    obtain ⟨z, hz_crit, _, hz_lim⟩ :=
      iterate_convergence_pathwise hf hkl hlam hnu hα_pos hα_anti hα_ns hr hα_sum hx he hω hbx
    obtain ⟨hlim, heq⟩ := tendsto_limitIter_of_tendsto hz_lim
    exact ⟨heq ▸ hz_crit, hlim⟩

end IterateConvergence

end Papers.arxiv_2405_16954
