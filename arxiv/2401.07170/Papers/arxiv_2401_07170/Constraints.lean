module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Neely, "Adaptive Optimization
   for Stochastic Renewal Systems", arXiv:2401.07170 (v1), https://arxiv.org/abs/2401.07170.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07170.DriftAnalysis
public import Papers.arxiv_2401_07170.ExpectationRegion

import PaperLib.Probability.Martingale.PiecewiseExponentialDrift
import PaperLib.Probability.Martingale.QueueDrift
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Sequences

/-!
# Constraint Satisfaction and Conditional Exponential Queue Bounds (`arXiv:2401.07170v1`)

This module formalizes Section V of Michael J. Neely, *"Adaptive Optimization for Stochastic
Renewal Systems"* (`arXiv:2401.07170v1`, compiled from `adaptive-renewals-v11.tex`), establishing
under standard Lean axioms the piecewise negative conditional drift of $Z[k] = \|Q[k]\|$, the
conditional exponential moment bound via the Hajek–Neely piecewise-drift contraction theorem, the
non-asymptotic and $O(\varepsilon)$ conditional window-average constraint-violation bounds under
the Slater condition, and the unprojected virtual queue discussion.

## Main declarations

* `Papers.arxiv_2401_07170.norm_algQ_succ_sub_le`,
  `Papers.arxiv_2401_07170.abs_algZ_succ_sub_le`,
  `Papers.arxiv_2401_07170.algZ_le_sum_algQ`,
  `Papers.arxiv_2401_07170.condExp_algZ_succ_sub_le`: bounded increments and piecewise negative
  conditional drift of $Z[k] = \|Q[k]\|$.
* `Papers.arxiv_2401_07170.half_slater_le_c`,
  `Papers.arxiv_2401_07170.constEta_pos`,
  `Papers.arxiv_2401_07170.constRho_mem_Ioo`,
  `Papers.arxiv_2401_07170.constRho_lt_exp_constEta_mul`,
  `Papers.arxiv_2401_07170.constExpBoundD_pos`,
  `Papers.arxiv_2401_07170.condExp_exp_algZ_le`,
  `Papers.arxiv_2401_07170.condExp_exp_algZ_le_of_le`,
  `Papers.arxiv_2401_07170.condExp_exp_algZ_le_of_eq`: parameter bounds and multi-step
  conditional exponential moment inequality for $Z[k]$.
* `Papers.arxiv_2401_07170.constD0_pos`,
  `Papers.arxiv_2401_07170.three_mul_sq_div_four_constD0_le`,
  `Papers.arxiv_2401_07170.constLambda_eq_sub`,
  `Papers.arxiv_2401_07170.max_inv_eps_eq_inv_eps`,
  `Papers.arxiv_2401_07170.constConstraintCoeff`,
  `Papers.arxiv_2401_07170.condExp_windowAvg_alg_vecPen_le`,
  `Papers.arxiv_2401_07170.condExp_windowAvg_alg_vecPen_le_mul_eps`,
  `Papers.arxiv_2401_07170.integral_windowAvg_alg_vecPen_le_mul_eps`: automatic threshold
  simplifications, explicit non-asymptotic conditional window-average penalty bound, and explicit
  linear $O(\varepsilon)$ conditional and unconditional window-average penalty bounds.
* `Papers.arxiv_2401_07170.unprojectedQueueQ`,
  `Papers.arxiv_2401_07170.windowAvg_vecPen_le_unprojectedQueueQ_sub_div`: unprojected
  $q_1 = \infty$ virtual queue dynamics and deterministic window-average penalty bound.

## Source correspondence

* Section V Theorem 2 (`\label{thm:constraint1}`, `\eqref{eq:norm-bound}`, `\eqref{eq:Zc}`,
  `\eqref{eq:lambda}`–`\eqref{eq:d0}`, `\eqref{eq:mevan1}`–`\eqref{eq:mevan2}`), lines 907–997 of
  `adaptive-renewals-v11.tex`.
* Section V Corollary 1 (`\label{cor:1}`, `\eqref{eq:cor}`, `\eqref{eq:eta}`–`\eqref{eq:d}`),
  lines 1001–1019.
* Section V Theorem 3 (`\label{thm:constraint2}`, `\eqref{eq:suff1}`–`\eqref{eq:obs4}`), lines
  1032–1125.
* Section V-A Discussion (`\eqref{eq:discuss}`), lines 1129–1139.

## Formalization Notes

In Corollary 1 (Section V, line 1013 of `adaptive-renewals-v11.tex`, `arXiv:2401.07170v1`), the
auxiliary inequality between $\rho = 1 - \eta s / 4$ and $e^{\eta c}$ is printed with reversed
direction as $e^{\eta c} \le \rho$. For $c > 0$ and $s > 0$, $\eta c > 0$ implies
$e^{\eta c} > 1 > \rho$, so the true inequality (which ensures positivity of the numerator
$e^{\eta c} - \rho$ in `\eqref{eq:d}`) is $\rho < e^{\eta c}$, proved in
`constRho_lt_exp_constEta_mul`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_07170

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

noncomputable section

/-! ### Piecewise negative drift and bounded increments of $Z[k] = \|Q[k]\|$ -/

/-- One-step Euclidean norm increment bound $\|Q[k+1] - Q[k]\| \le c$ for the adaptive algorithm
along any bounded task sequence at task $k \ge 1$. -/
theorem norm_algQ_succ_sub_le {n : ℕ} {tMin tMax rMax c v : ℝ} (α : ℝ)
    {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ} {a : ℕ → TaskMatrix n}
    (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a)
    (hv : 0 ≤ v) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 1 ≤ k) :
    ‖algQ tMin tMax v α q a (k + 1) - algQ tMin tMax v α q a k‖ ≤ c := by
  have hY : ‖vecPen (algDecision tMin tMax v α q a k)‖ ≤ c :=
    (isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision v α q ha hk)).2.2.2.2.1
  have hsq : ‖algQ tMin tMax v α q a (k + 1) - algQ tMin tMax v α q a k‖ ^ 2 ≤
      ‖vecPen (algDecision tMin tMax v α q a k)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hqiv : 0 ≤ q i * v := mul_nonneg (hq i) hv
    have hQi_mem := algQ_mem_Icc tMin tMax α a hqiv k
    have hsucc_i : algQ tMin tMax v α q a (k + 1) i =
        projInterval 0 (q i * v) (algQ tMin tMax v α q a k i +
          vecPen (algDecision tMin tMax v α q a k) i) := by
      rw [algQ_eq_virtualQueueQ tMin tMax v α q a (k + 1),
        algQ_eq_virtualQueueQ tMin tMax v α q a k, virtualQueueQ_succ_apply v q _ hk i]
    have hself_i : algQ tMin tMax v α q a k i =
        projInterval 0 (q i * v) (algQ tMin tMax v α q a k i) :=
      (projInterval_eq_self hQi_mem).symm
    have habs : |algQ tMin tMax v α q a (k + 1) i - algQ tMin tMax v α q a k i| ≤
        |vecPen (algDecision tMin tMax v α q a k) i| := by
      rw [hsucc_i]
      nth_rw 2 [hself_i]
      exact (abs_projInterval_sub_projInterval_le hqiv
        (algQ tMin tMax v α q a k i + vecPen (algDecision tMin tMax v α q a k) i)
        (algQ tMin tMax v α q a k i)).trans_eq (by ring_nf)
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    exact sq_le_sq.mpr habs
  exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans hY

/-- Deterministic one-step increment bound $|Z[k+1] - Z[k]| \le c$ for $Z[k] = \|Q[k]\|$ along
any bounded task sequence at task $k \ge 1$. -/
theorem abs_algZ_succ_sub_le {n : ℕ} {tMin tMax rMax c v : ℝ} (α : ℝ)
    {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ} {a : ℕ → TaskMatrix n}
    (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a)
    (hv : 0 ≤ v) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 1 ≤ k) :
    |algZ tMin tMax v α q a (k + 1) - algZ tMin tMax v α q a k| ≤ c := by
  rw [algZ_def, algZ_def]
  exact (abs_norm_sub_norm_le _ _).trans (norm_algQ_succ_sub_le α ha hv hq hk)

/-- Nonnegative coordinate $\ell_2 \le \ell_1$ bound $Z[k] = \|Q[k]\| \le \sum_{i=1}^n Q_i[k]$. -/
theorem algZ_le_sum_algQ {n : ℕ} (tMin tMax : ℝ) {v : ℝ} (α : ℝ)
    {q : EuclideanSpace ℝ (Fin n)} (hv : 0 ≤ v) (hq : ∀ i : Fin n, 0 ≤ q i)
    (a : ℕ → TaskMatrix n) (k : ℕ) :
    algZ tMin tMax v α q a k ≤ ∑ i : Fin n, algQ tMin tMax v α q a k i := by
  set Qk := algQ tMin tMax v α q a k
  have hQi_nn : ∀ i : Fin n, 0 ≤ Qk i := fun i ↦
    (algQ_mem_Icc tMin tMax α a (mul_nonneg (hq i) hv) k).1
  have hsq : (algZ tMin tMax v α q a k) ^ 2 ≤ (∑ i : Fin n, Qk i) ^ 2 := by
    rw [algZ_def, EuclideanSpace.norm_sq_eq, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_le : Qk i ≤ ∑ j : Fin n, Qk j :=
      Finset.single_le_sum (fun j _ ↦ hQi_nn j) (Finset.mem_univ i)
    simp only [Real.norm_eq_abs, sq_abs]
    exact (sq (Qk i)).trans_le (mul_le_mul_of_nonneg_left hi_le (hQi_nn i))
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun i _ ↦ hQi_nn i)

private theorem sample_path_algZ_succ_sq_le {n : ℕ} {tMin tMax rMax c v α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ} {a : ℕ → TaskMatrix n}
    (ha : IsBoundedTaskSeq tMin tMax rMax c yMin yMax a)
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 1 ≤ k)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hwStar : wStar ∈ rowSet (a k)) :
    (algZ tMin tMax v α q a (k + 1)) ^ 2 ≤
      (algZ tMin tMax v α q a k) ^ 2 + v * constD0 tMin tMax rMax c v α q yMin +
        2 * ⟪algQ tMin tMax v α q a k, vecPen wStar⟫ := by
  rcases isBoundConstants_iff.mp (isBoundedTaskSeq_iff.mp ha).1 with ⟨_, ht, _, _, _, _⟩
  have hwk := isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision v α q ha hk)
  have hwStar_row := isBoundedTaskRow_iff.mp (isBoundedTaskRow_of_mem_rowSet ha hk hwStar)
  have hJ := algJ_mem_Icc ha hv hα hq k
  have hscore := rowScore_algDecision_le tMin tMax v α q a k hwStar
  rw [rowScore_def, rowScore_def] at hscore
  have hQsq := norm_algQ_succ_sq_le α ha hv.le hq hk
  have hrew : vecRew (algDecision tMin tMax v α q a k) - vecRew wStar ≤ rMax := by
    linarith [hwk.2.2.2.1, hwStar_row.2.2.1]
  have hdur : vecDur wStar - vecDur (algDecision tMin tMax v α q a k) ≤ tMax - tMin := by
    linarith [hwStar_row.2.1, hwk.1]
  have hJdur : algJ tMin tMax v α q a k *
      (vecDur wStar - vecDur (algDecision tMin tMax v α q a k)) ≤
      v * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α) * (tMax - tMin) :=
    (mul_le_mul_of_nonneg_left hdur hJ.1).trans
      (mul_le_mul_of_nonneg_right hJ.2 (sub_nonneg.mpr ht))
  have hv_rew : v * (vecRew (algDecision tMin tMax v α q a k) - vecRew wStar) ≤ v * rMax :=
    mul_le_mul_of_nonneg_left hrew hv.le
  have hd0_eq : c ^ 2 + 2 * (v * rMax) +
      2 * (v * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α) * (tMax - tMin)) =
      v * constD0 tMin tMax rMax c v α q yMin := by
    rw [constD0_def]; field_simp [hv.ne']; ring
  rw [algZ_def, algZ_def]; linarith

private theorem condExp_inner_algQ_vecPen_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {tMin tMax rMax c v α : ℝ} {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ}
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hv : 0 ≤ v) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 1 ≤ k)
    {VStar : Ω → EuclideanSpace ℝ (Fin (n + 2))} {w : EuclideanSpace ℝ (Fin (n + 2))}
    (hVStar_dec : IsDecisionVec A k VStar)
    (hVStar_ce : P[VStar | historyMeasurableSpace A k] =ᵐ[P] fun _ ↦ w) :
    P[fun ω ↦ ⟪algQ tMin tMax v α q (fun j ↦ A j ω) k, vecPen (VStar ω)⟫ |
        historyMeasurableSpace A k] =ᵐ[P]
      fun ω ↦ ⟪algQ tMin tMax v α q (fun j ↦ A j ω) k, vecPen w⟫ := by
  have hA_meas := (isIIDRenewalSeq_iff.mp hIID).2.1
  have hHk_le : historyMeasurableSpace A k ≤ mΩ := historyMeasurableSpace_le hA_meas k
  have hVStar_int := integrable_of_isDecisionVec hIID hk hVStar_dec
  have hQ_meas := measurable_algQ_history tMin tMax v α q A hk
  let term : Fin n → Ω → ℝ := fun i ω ↦
    vecPen (VStar ω) i * algQ tMin tMax v α q (fun j ↦ A j ω) k i
  have hYi_int_fn : ∀ i : Fin n, Integrable (fun ω ↦ vecPen (VStar ω) i) P := fun i ↦ by
    let Li : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (vecPenCLM n)
    simpa [Li] using Li.integrable_comp hVStar_int
  have hcoord_int : ∀ i : Fin n, Integrable (term i) P := fun i ↦ by
    have hQi_mΩ : Measurable fun ω ↦ algQ tMin tMax v α q (fun j ↦ A j ω) k i :=
      ((EuclideanSpace.proj i).continuous.measurable.comp hQ_meas).mono hHk_le le_rfl
    refine ((hYi_int_fn i).norm.mul_const (q i * v)).mono'
      ((hYi_int_fn i).aestronglyMeasurable.mul hQi_mΩ.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hQi := algQ_mem_Icc tMin tMax α (fun j ↦ A j ω) (mul_nonneg (hq i) hv) k
    rw [norm_mul, Real.norm_of_nonneg hQi.1]
    exact mul_le_mul_of_nonneg_left hQi.2 (norm_nonneg _)
  have hcoord_ce : ∀ i : Fin n, P[term i | historyMeasurableSpace A k] =ᵐ[P]
      fun ω ↦ vecPen w i * algQ tMin tMax v α q (fun j ↦ A j ω) k i := fun i ↦ by
    let Li : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (vecPenCLM n)
    have hLi_fn : Li ∘ VStar = fun ω' ↦ vecPen (VStar ω') i := funext fun ω' ↦ by simp [Li]
    have hQi_sm : StronglyMeasurable[historyMeasurableSpace A k]
        (fun ω ↦ algQ tMin tMax v α q (fun j ↦ A j ω) k i) :=
      ((EuclideanSpace.proj i).continuous.measurable.comp hQ_meas).stronglyMeasurable
    have hprod_eq : term i = (fun ω ↦ algQ tMin tMax v α q (fun j ↦ A j ω) k i) *
        fun ω ↦ vecPen (VStar ω) i := by ext ω; exact mul_comm _ _
    have hpull : P[term i | historyMeasurableSpace A k] =ᵐ[P]
        (fun ω ↦ algQ tMin tMax v α q (fun j ↦ A j ω) k i) *
          P[fun ω ↦ vecPen (VStar ω) i | historyMeasurableSpace A k] := by
      rw [hprod_eq]
      exact condExp_mul_of_stronglyMeasurable_left hQi_sm (hprod_eq ▸ hcoord_int i) (hYi_int_fn i)
    have hLi_ce := Li.comp_condExp_comm (m := historyMeasurableSpace A k) hVStar_int
    filter_upwards [hpull, hLi_ce, hVStar_ce] with ω hp hL hc
    have hL' : vecPen (P[VStar | historyMeasurableSpace A k] ω) i =
        P[fun ω' ↦ vecPen (VStar ω') i | historyMeasurableSpace A k] ω := by
      rw [hLi_fn] at hL
      simpa [Li] using hL
    rw [hp, Pi.mul_apply, ← hL', hc, mul_comm]
  have hinner_eq : (fun ω ↦ ⟪algQ tMin tMax v α q (fun j ↦ A j ω) k, vecPen (VStar ω)⟫) =
      ∑ i : Fin n, term i := by ext ω; simp [PiLp.inner_apply, term]
  rw [hinner_eq]
  filter_upwards [condExp_finsetSum (s := Finset.univ) (fun i _ ↦ hcoord_int i)
      (historyMeasurableSpace A k), ae_all_iff.mpr hcoord_ce] with ω hsum hc
  rw [hsum, Finset.sum_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simpa using hc i

/-- Bounded increments and piecewise negative conditional drift of $Z[k] = \|Q[k]\|$ under the
Slater condition: for every $k \ge 1$, $|Z[k+1] - Z[k]| \le c$ surely and
$\mathbb{E}[Z[k+1] - Z[k] \mid H[k]] \le c$ on $\{Z[k] < \lambda\}$ while
$\mathbb{E}[Z[k+1] - Z[k] \mid H[k]] \le -s / 2$ on $\{Z[k] \ge \lambda\}$ almost surely. -/
theorem condExp_algZ_succ_sub_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {tMin tMax rMax c v α s : ℝ} {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 1 ≤ k) :
    (∀ ω : Ω,
      |algZ tMin tMax v α q (fun j ↦ A j ω) (k + 1) -
        algZ tMin tMax v α q (fun j ↦ A j ω) k| ≤ c) ∧
    (P[fun ω ↦ algZ tMin tMax v α q (fun j ↦ A j ω) (k + 1) -
        algZ tMin tMax v α q (fun j ↦ A j ω) k | historyMeasurableSpace A k] ≤ᵐ[P]
      fun ω ↦ if algZ tMin tMax v α q (fun j ↦ A j ω) k <
          constLambda tMin tMax rMax c v α q yMin s then c else -(s / 2)) := by
  have hstep : ∀ ω : Ω,
      |algZ tMin tMax v α q (fun j ↦ A j ω) (k + 1) -
        algZ tMin tMax v α q (fun j ↦ A j ω) k| ≤ c :=
    fun ω ↦ abs_algZ_succ_sub_le α (hIID.isBoundedTaskSeq ω) hv.le hq hk
  refine ⟨hstep, ?_⟩
  rcases slaterCondition_iff.mp hSlater with ⟨hs, hwcl, hpen⟩
  have hA_meas := (isIIDRenewalSeq_iff.mp hIID).2.1
  have hHk_le : historyMeasurableSpace A k ≤ mΩ := historyMeasurableSpace_le hA_meas k
  set Zk : Ω → ℝ := fun ω ↦ algZ tMin tMax v α q (fun j ↦ A j ω) k
  set Zk1 : Ω → ℝ := fun ω ↦ algZ tMin tMax v α q (fun j ↦ A j ω) (k + 1)
  set Qk : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ algQ tMin tMax v α q (fun j ↦ A j ω) k
  set d₀ : ℝ := constD0 tMin tMax rMax c v α q yMin
  set lam : ℝ := constLambda tMin tMax rMax c v α q yMin s
  have hZk_sm : StronglyMeasurable[historyMeasurableSpace A k] Zk :=
    (measurable_algZ_history tMin tMax v α q A hk).stronglyMeasurable
  have hZk1_meas : Measurable Zk1 :=
    (measurable_algZ_history tMin tMax v α q A (by omega)).mono
      (historyMeasurableSpace_le hA_meas (k + 1)) le_rfl
  have hZ_bdd : ∀ (t : ℕ) (ω : Ω),
      ‖algZ tMin tMax v α q (fun j ↦ A j ω) t‖ ≤ v * ‖q‖ := fun t ω ↦ by
    rw [algZ_def, Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_algQ_le tMin tMax α hv.le hq (fun j ↦ A j ω) t
  have hZk_int : Integrable Zk P :=
    Integrable.of_bound (hZk_sm.mono hHk_le).aestronglyMeasurable (v * ‖q‖)
      (Filter.Eventually.of_forall (hZ_bdd k))
  have hZk1_int : Integrable Zk1 P :=
    Integrable.of_bound hZk1_meas.aestronglyMeasurable (v * ‖q‖)
      (Filter.Eventually.of_forall (hZ_bdd (k + 1)))
  have hZk1_sq_int : Integrable (fun ω ↦ (Zk1 ω) ^ 2) P :=
    Integrable.of_bound (hZk1_meas.pow_const 2).aestronglyMeasurable ((v * ‖q‖) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hb := hZ_bdd (k + 1) ω
        rw [Real.norm_eq_abs] at hb
        exact (sq_abs (Zk1 ω)).symm.trans_le
          (sq_le_sq' (by linarith [abs_nonneg (Zk1 ω)]) hb))
  have hdiff_le_c : P[fun ω ↦ Zk1 ω - Zk ω | historyMeasurableSpace A k] ≤ᵐ[P] fun _ ↦ c := by
    refine (condExp_mono (m := historyMeasurableSpace A k) (hZk1_int.sub hZk_int)
      (integrable_const c) (Filter.Eventually.of_forall fun ω ↦ le_of_abs_le (hstep ω))).trans_eq ?_
    rw [condExp_const hHk_le]
  obtain ⟨wSeq, hwSeq_mem, hwSeq_lim⟩ := mem_closure_iff_seq_limit.mp hwcl
  have hsq_seq : ∀ m : ℕ, ∀ᵐ ω ∂P,
      P[fun ω' ↦ (Zk1 ω') ^ 2 | historyMeasurableSpace A k] ω ≤
        (Zk ω) ^ 2 + v * d₀ + 2 * ⟪Qk ω, vecPen (wSeq m)⟫ := fun m ↦ by
    obtain ⟨VStar, hVStar_dec, _, _, _, hVStar_ce⟩ :=
      exists_indep_decisionVec_condExp_eq hIID (hwSeq_mem m) hk
    have hpt : ∀ ω : Ω, (Zk1 ω) ^ 2 ≤
        ((Zk ω) ^ 2 + v * d₀) + (2 : ℝ) • ⟪Qk ω, vecPen (VStar ω)⟫ := fun ω ↦ by
      have hsamp := sample_path_algZ_succ_sq_le (v := v) (α := α) (q := q)
        (hIID.isBoundedTaskSeq ω) hv hα hq hk ((isDecisionVec_iff.mp hVStar_dec).2 ω)
      simp only [smul_eq_mul]; linarith
    have hbase_sm : StronglyMeasurable[historyMeasurableSpace A k]
        (fun ω ↦ (Zk ω) ^ 2 + v * d₀) :=
      (hZk_sm.pow 2).add stronglyMeasurable_const
    have hbase_int : Integrable (fun ω ↦ (Zk ω) ^ 2 + v * d₀) P := by
      have hZk_sq_int : Integrable (fun ω ↦ (Zk ω) ^ 2) P :=
        Integrable.of_bound ((hZk_sm.pow 2).mono hHk_le).aestronglyMeasurable ((v * ‖q‖) ^ 2)
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hb := hZ_bdd k ω
            rw [Real.norm_eq_abs] at hb
            exact (sq_abs (Zk ω)).symm.trans_le
              (sq_le_sq' (by linarith [abs_nonneg (Zk ω)]) hb))
      exact hZk_sq_int.add (integrable_const (v * d₀))
    have hinner_int : Integrable (fun ω ↦ ⟪Qk ω, vecPen (VStar ω)⟫) P := by
      have hV_int := integrable_of_isDecisionVec hIID hk hVStar_dec
      have hY_int : Integrable (fun ω ↦ vecPen (VStar ω)) P := by
        simpa only [vecPenCLM_apply] using (vecPenCLM n).integrable_comp hV_int
      have hQ_mΩ := (measurable_algQ_history tMin tMax v α q A hk).mono hHk_le le_rfl
      refine (hY_int.norm.const_mul (v * ‖q‖)).mono'
        ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).measurable.comp
          (hQ_mΩ.prodMk (measurable_vecPen.comp
            (isDecisionVec_iff.mp hVStar_dec).1))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_algQ_le tMin tMax α hv.le hq _ k) (norm_nonneg _))
    have hmono := condExp_mono (m := historyMeasurableSpace A k) hZk1_sq_int
      (hbase_int.add (hinner_int.smul (2 : ℝ))) (Filter.Eventually.of_forall hpt)
    have hbase_ce := condExp_of_stronglyMeasurable hHk_le hbase_sm hbase_int
    filter_upwards [hmono,
      condExp_add hbase_int (hinner_int.smul (2 : ℝ)) (historyMeasurableSpace A k),
      condExp_smul (2 : ℝ) (fun ω ↦ ⟪Qk ω, vecPen (VStar ω)⟫) (historyMeasurableSpace A k),
      condExp_inner_algQ_vecPen_eq hIID hv.le hq hk hVStar_dec hVStar_ce]
      with ω hm_ω hadd_ω hsmul_ω hinner_ω
    have ha' : P[(fun ω' ↦ (Zk ω') ^ 2 + v * d₀) +
        (2 : ℝ) • fun ω' ↦ ⟪Qk ω', vecPen (VStar ω')⟫ | historyMeasurableSpace A k] ω =
        ((Zk ω) ^ 2 + v * d₀) +
          2 * P[fun ω' ↦ ⟪Qk ω', vecPen (VStar ω')⟫ | historyMeasurableSpace A k] ω := by
      rw [hadd_ω, Pi.add_apply, congrFun hbase_ce ω, hsmul_ω, Pi.smul_apply, smul_eq_mul]
    linarith
  have hsq_slater : ∀ᵐ ω ∂P, lam ≤ Zk ω →
      P[fun ω' ↦ (Zk1 ω') ^ 2 | historyMeasurableSpace A k] ω ≤ (Zk ω - s / 2) ^ 2 := by
    filter_upwards [ae_all_iff.mpr hsq_seq] with ω hω hlam
    have hcont : Continuous fun w : EuclideanSpace ℝ (Fin (n + 2)) ↦
        (Zk ω) ^ 2 + v * d₀ + 2 * ⟪Qk ω, vecPen w⟫ :=
      continuous_const.add (continuous_const.mul (continuous_const.inner continuous_vecPen))
    have hlim_le : P[fun ω' ↦ (Zk1 ω') ^ 2 | historyMeasurableSpace A k] ω ≤
        (Zk ω) ^ 2 + v * d₀ + 2 * ⟪Qk ω, vecPen wSlater⟫ :=
      ge_of_tendsto (hcont.tendsto wSlater |>.comp hwSeq_lim) (Filter.Eventually.of_forall hω)
    have hinner_le : ⟪Qk ω, vecPen wSlater⟫ ≤ -s * Zk ω := by
      have h1 : ⟪Qk ω, vecPen wSlater⟫ ≤ -s * ∑ i : Fin n, Qk ω i := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hQi := (algQ_mem_Icc tMin tMax α (fun j ↦ A j ω) (mul_nonneg (hq i) hv.le) k).1
        simp only [RCLike.inner_apply, conj_trivial]
        nlinarith [hpen i, hQi]
      have h2 := algZ_le_sum_algQ tMin tMax α hv.le hq (fun j ↦ A j ω) k
      nlinarith
    have hlam1 : v * d₀ / s - s / 4 ≤ lam := by
      dsimp only [lam]; rw [constLambda_def]; exact le_max_left _ _
    have hvd0_le : v * d₀ - s ^ 2 / 4 ≤ s * Zk ω := by
      have hmul := mul_le_mul_of_nonneg_left (hlam1.trans hlam) hs.le
      have heq : s * (v * d₀ / s - s / 4) = v * d₀ - s ^ 2 / 4 := by field_simp [hs.ne']
      linarith
    nlinarith
  have hZk_ge_half : ∀ ω ∈ {ω : Ω | lam ≤ Zk ω}, s / 2 ≤ Zk ω := fun ω hω ↦
    (by dsimp only [lam]; rw [constLambda_def]; exact le_max_right _ _ : s / 2 ≤ lam).trans hω
  have hjensen := ProbabilityTheory.condExp_le_sub_of_condExp_sq_le_sq_of_nonneg
    hHk_le hZk1_int hZk1_sq_int hZk_ge_half hsq_slater
  have hZk_ce := condExp_of_stronglyMeasurable hHk_le hZk_sm hZk_int
  filter_upwards [hdiff_le_c, hjensen,
    condExp_sub hZk1_int hZk_int (historyMeasurableSpace A k)] with ω hc_ω hj_ω hsub_ω
  split_ifs with hlt
  · exact hc_ω
  · have hge : lam ≤ Zk ω := not_lt.mp hlt
    have hsub' : P[fun ω' ↦ Zk1 ω' - Zk ω' | historyMeasurableSpace A k] ω =
        P[Zk1 | historyMeasurableSpace A k] ω - Zk ω := by
      have hsub_ω' : P[fun ω' ↦ Zk1 ω' - Zk ω' | historyMeasurableSpace A k] ω =
          P[Zk1 | historyMeasurableSpace A k] ω - P[Zk | historyMeasurableSpace A k] ω :=
        hsub_ω
      rw [hsub_ω', congrFun hZk_ce ω]
    linarith [hj_ω hge]

/-! ### Conditional exponential moment bound for $Z[k]$ -/

private theorem constEta_eq_piecewiseDriftTilt (c s : ℝ) :
    constEta c s = piecewiseDriftTilt c (s / 2) := by
  rw [constEta_def, piecewiseDriftTilt_def]; ring

private theorem constRho_eq_piecewiseDriftFactor (c s : ℝ) :
    constRho c s = piecewiseDriftFactor c (s / 2) := by
  rw [constRho_def, constEta_eq_piecewiseDriftTilt, piecewiseDriftFactor_def]; ring

private theorem constExpBoundD_eq_piecewiseDriftBound (c s lam : ℝ) :
    constExpBoundD c s lam = piecewiseDriftBound c (s / 2) lam := by
  rw [constExpBoundD_def, constEta_eq_piecewiseDriftTilt, constRho_eq_piecewiseDriftFactor,
    piecewiseDriftBound_def]

/-- When $n > 0$, the Slater slack parameter satisfies $s / 2 \le c$ and $0 < c$. -/
theorem half_slater_le_c {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {tMin tMax rMax c s : ℝ} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) (hn : 0 < n)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater) :
    s / 2 ≤ c ∧ 0 < c := by
  have hs : 0 < s := (slaterCondition_iff.mp hSlater).1
  have hsc : s ≤ c := le_c_of_slaterCondition hIID hn hSlater
  exact ⟨by linarith, lt_of_lt_of_le hs hsc⟩

/-- Strict positivity $0 < \eta$ of `constEta c s` for $c > 0$ and $s > 0$. -/
theorem constEta_pos {c s : ℝ} (hc : 0 < c) (hs : 0 < s) : 0 < constEta c s := by
  rw [constEta_eq_piecewiseDriftTilt]
  exact piecewiseDriftTilt_pos hc (half_pos hs)

/-- Contraction range $0 < \rho < 1$ (`constRho c s ∈ Set.Ioo 0 1`) for $s > 0$ and
$s / 2 \le c$. -/
theorem constRho_mem_Ioo {c s : ℝ} (hs : 0 < s) (hsc : s / 2 ≤ c) :
    constRho c s ∈ Set.Ioo 0 1 := by
  have hc : 0 < c := lt_of_lt_of_le (half_pos hs) hsc
  rw [constRho_eq_piecewiseDriftFactor]
  exact ⟨piecewiseDriftFactor_pos hc (half_pos hs) hsc,
    piecewiseDriftFactor_lt_one hc (half_pos hs)⟩

/-- Strict inequality $\rho < e^{\eta c}$ for $c > 0$ and $s > 0$, repairing the reversed
inequality printed in the source text and ensuring positivity of $e^{\eta c} - \rho$. -/
theorem constRho_lt_exp_constEta_mul {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    constRho c s < Real.exp (constEta c s * c) := by
  rw [constRho_eq_piecewiseDriftFactor, constEta_eq_piecewiseDriftTilt]
  exact piecewiseDriftFactor_lt_exp hc (half_pos hs)

/-- Strict positivity $0 < d$ of `constExpBoundD c s lam` for $c > 0$, $s > 0$, and any threshold
`lam : ℝ`. -/
theorem constExpBoundD_pos {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (lam : ℝ) :
    0 < constExpBoundD c s lam := by
  rw [constExpBoundD_eq_piecewiseDriftBound]
  exact piecewiseDriftBound_pos hc (half_pos hs) lam

/-- Multi-step conditional exponential moment inequality for $Z[k] = \|Q[k]\|$: for $n > 0$ and
all $1 \le k_0 \le k$,
$\mathbb{E}[e^{\eta Z[k]} \mid H[k_0]] \le d + (e^{\eta Z[k_0]} - d)\rho^{k - k_0}$ almost
surely. -/
theorem condExp_exp_algZ_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {tMin tMax rMax c v α s : ℝ} {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i)
    {k₀ k : ℕ} (hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k) :
    P[fun ω ↦ Real.exp (constEta c s * algZ tMin tMax v α q (fun j ↦ A j ω) k) |
        historyMeasurableSpace A k₀] ≤ᵐ[P]
      fun ω ↦
        constExpBoundD c s (constLambda tMin tMax rMax c v α q yMin s) +
          (Real.exp (constEta c s * algZ tMin tMax v α q (fun j ↦ A j ω) k₀) -
            constExpBoundD c s (constLambda tMin tMax rMax c v α q yMin s)) *
            (constRho c s) ^ (k - k₀) := by
  have hs : 0 < s := (slaterCondition_iff.mp hSlater).1
  obtain ⟨hsc, hc⟩ := half_slater_le_c hIID hn hSlater
  have hA_meas := (isIIDRenewalSeq_iff.mp hIID).2.1
  let ℱ := historyFiltration A hA_meas
  let Z0 : ℕ → Ω → ℝ := fun j ω ↦ algZ tMin tMax v α q (fun t ↦ A t ω) (j + 1)
  set lam := constLambda tMin tMax rMax c v α q yMin s
  have hZ0_meas : ∀ j, k₀ - 1 ≤ j → j ≤ k - 1 → StronglyMeasurable[ℱ j] (Z0 j) := fun j _ _ ↦ by
    rw [historyFiltration_apply]
    exact (measurable_algZ_history tMin tMax v α q A (by omega)).stronglyMeasurable
  have hZ0_int : Integrable
      (fun ω ↦ Real.exp (piecewiseDriftTilt c (s / 2) * Z0 (k₀ - 1) ω)) P := by
    set η := piecewiseDriftTilt c (s / 2)
    have hη : 0 < η := piecewiseDriftTilt_pos hc (half_pos hs)
    have hm : Measurable (Z0 (k₀ - 1)) :=
      (measurable_algZ_history tMin tMax v α q A (by omega)).mono
        (historyMeasurableSpace_le hA_meas (k₀ - 1 + 1)) le_rfl
    refine Integrable.of_bound
      (Real.continuous_exp.comp_aestronglyMeasurable (hm.aestronglyMeasurable.const_mul η))
      (Real.exp (η * (v * ‖q‖))) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hZle : Z0 (k₀ - 1) ω ≤ v * ‖q‖ := by
      dsimp only [Z0]; rw [algZ_def]; exact norm_algQ_le tMin tMax α hv.le hq _ _
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZle hη.le)
  have hstep_bdd : ∀ j, k₀ - 1 ≤ j → j < k - 1 → ∀ᵐ ω ∂P, |Z0 (j + 1) ω - Z0 j ω| ≤ c :=
    fun j _ _ ↦ Filter.Eventually.of_forall fun ω ↦
      (condExp_algZ_succ_sub_le hIID hSlater hv hα hq (k := j + 1) (by omega)).1 ω
  have hdrift : ∀ j, k₀ - 1 ≤ j → j < k - 1 →
      ∀ᵐ ω ∂P, lam ≤ Z0 j ω → P[fun ω' ↦ Z0 (j + 1) ω' - Z0 j ω' | ℱ j] ω ≤ -(s / 2) :=
    fun j _ _ ↦ by
      rw [historyFiltration_apply]
      filter_upwards [(condExp_algZ_succ_sub_le hIID hSlater hv hα hq
        (k := j + 1) (by omega)).2] with ω hω hge
      dsimp only [Z0] at hge ⊢
      split_ifs at hω with hlt
      · exact absurd hlt (not_lt.mpr hge)
      · exact hω
  have hunroll := ProbabilityTheory.condExp_exp_piecewise_drift_le
    (ℱ := ℱ) (Z := Z0) (lam := lam) hc (half_pos hs) hsc (show k₀ - 1 ≤ k - 1 by omega)
    hZ0_meas hZ0_int hstep_bdd hdrift
  dsimp only [ℱ, Z0] at hunroll
  rw [historyFiltration_apply, show k₀ - 1 + 1 = k₀ by omega, show k - 1 + 1 = k by omega,
    show k - 1 - (k₀ - 1) = k - k₀ by omega, ← constEta_eq_piecewiseDriftTilt,
    ← constRho_eq_piecewiseDriftFactor, ← constExpBoundD_eq_piecewiseDriftBound] at hunroll
  exact hunroll

/-- Event-localized conditional exponential moment bound on $\{Z[k_0] \le z_0\}$. -/
theorem condExp_exp_algZ_le_of_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {tMin tMax rMax c v α s : ℝ} {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i)
    {k₀ k : ℕ} (hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k) (z₀ : ℝ) :
    ∀ᵐ ω ∂P, algZ tMin tMax v α q (fun j ↦ A j ω) k₀ ≤ z₀ →
      P[fun ω' ↦ Real.exp (constEta c s * algZ tMin tMax v α q (fun j ↦ A j ω') k) |
          historyMeasurableSpace A k₀] ω ≤
        constExpBoundD c s (constLambda tMin tMax rMax c v α q yMin s) +
          (Real.exp (constEta c s * z₀) -
            constExpBoundD c s (constLambda tMin tMax rMax c v α q yMin s)) *
            (constRho c s) ^ (k - k₀) := by
  have hs : 0 < s := (slaterCondition_iff.mp hSlater).1
  obtain ⟨hsc, hc⟩ := half_slater_le_c hIID hn hSlater
  have hη : 0 < constEta c s := constEta_pos hc hs
  have hρ_pos : 0 < constRho c s := (constRho_mem_Ioo hs hsc).1
  filter_upwards [condExp_exp_algZ_le hn hIID hSlater hv hα hq hk₀ hk] with ω hω hz
  have hexp : Real.exp (constEta c s * algZ tMin tMax v α q (fun j ↦ A j ω) k₀) ≤
      Real.exp (constEta c s * z₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hη.le)
  have hmul := mul_le_mul_of_nonneg_right
    (sub_le_sub_right hexp (constExpBoundD c s (constLambda tMin tMax rMax c v α q yMin s)))
    (pow_nonneg hρ_pos.le (k - k₀))
  linarith

/-- Event-localized conditional exponential moment bound given $Z[k_0] = z_0$. -/
theorem condExp_exp_algZ_le_of_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {tMin tMax rMax c v α s : ℝ} {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i)
    {k₀ k : ℕ} (hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k) (z₀ : ℝ) :
    ∀ᵐ ω ∂P, algZ tMin tMax v α q (fun j ↦ A j ω) k₀ = z₀ →
      P[fun ω' ↦ Real.exp (constEta c s * algZ tMin tMax v α q (fun j ↦ A j ω') k) |
          historyMeasurableSpace A k₀] ω ≤
        constExpBoundD c s (constLambda tMin tMax rMax c v α q yMin s) +
          (Real.exp (constEta c s * z₀) -
            constExpBoundD c s (constLambda tMin tMax rMax c v α q yMin s)) *
            (constRho c s) ^ (k - k₀) := by
  filter_upwards [condExp_exp_algZ_le_of_le hn hIID hSlater hv hα hq hk₀ hk z₀] with ω hω heq
  exact hω heq.le

/-! ### Conditional window-average constraint satisfaction and $O(\varepsilon)$ rate -/

/-- Strict positivity $0 < d_0$ and lower bound $c^2 \le v d_0$ under the Slater condition for
$n > 0$. -/
theorem constD0_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {tMin tMax rMax c v α s : ℝ} {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) :
    0 < constD0 tMin tMax rMax c v α q yMin ∧
      c ^ 2 ≤ v * constD0 tMin tMax rMax c v α q yMin := by
  have hc_consts := (isIIDRenewalSeq_iff.mp hIID).1
  rcases isBoundConstants_iff.mp hc_consts with ⟨_, ht, hrMax, _, _, _⟩
  have hβ1 := constBeta1_nonneg hc_consts hq
  have hβ2 := constBeta2_nonneg hc_consts hv hα
  have hterm : 0 ≤ 2 * rMax +
      2 * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α) * (tMax - tMin) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr ht))
  have hd0_ge : c ^ 2 / v ≤ constD0 tMin tMax rMax c v α q yMin := by
    rw [constD0_def]; linarith
  have hc_pos : 0 < c := (half_slater_le_c hIID hn hSlater).2
  have hc2_div_pos : 0 < c ^ 2 / v := div_pos (sq_pos_of_pos hc_pos) hv
  have hmul : c ^ 2 ≤ v * constD0 tMin tMax rMax c v α q yMin := by
    have := mul_le_mul_of_nonneg_left hd0_ge hv.le
    rwa [mul_div_cancel₀ _ hv.ne'] at this
  exact ⟨lt_of_lt_of_le hc2_div_pos hd0_ge, hmul⟩

/-- Under the Slater condition for $n > 0$ and any $v > 0$, $\frac{3 s^2}{4 d_0} \le v$ holds
automatically because $v d_0 \ge c^2 \ge s^2$. -/
theorem three_mul_sq_div_four_constD0_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {tMin tMax rMax c v α s : ℝ} {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) :
    3 * s ^ 2 / (4 * constD0 tMin tMax rMax c v α q yMin) ≤ v := by
  have hs : 0 < s := (slaterCondition_iff.mp hSlater).1
  have hsc : s ≤ c := le_c_of_slaterCondition hIID hn hSlater
  obtain ⟨hd0_pos, hc2_le⟩ := constD0_pos hn hIID hSlater hv hα hq
  have hs2_le : s ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith) hsc
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Whenever $s > 0$, $d_0 > 0$, and $\frac{3 s^2}{4 d_0} \le v$, the drift threshold simplifies
to $\lambda = \frac{v d_0}{s} - \frac{s}{4}$. -/
theorem constLambda_eq_sub {n : ℕ} {tMin tMax rMax c v α s : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {yMin : Fin n → ℝ}
    (hs : 0 < s) (hd₀ : 0 < constD0 tMin tMax rMax c v α q yMin)
    (hv : 3 * s ^ 2 / (4 * constD0 tMin tMax rMax c v α q yMin) ≤ v) :
    constLambda tMin tMax rMax c v α q yMin s =
      v * constD0 tMin tMax rMax c v α q yMin / s - s / 4 := by
  set d₀ := constD0 tMin tMax rMax c v α q yMin
  rw [constLambda_def, max_eq_left_iff]
  have hmul : 3 * s ^ 2 ≤ v * (4 * d₀) := (div_le_iff₀ (by positivity)).mp hv
  have hdiv : 3 * s / 4 ≤ v * d₀ / s := by
    rw [div_le_div_iff₀ (by positivity) hs]; nlinarith
  linarith

/-- For $n > 0$ and $\varepsilon > 0$, setting $v = 1 / \varepsilon$ automatically satisfies
$\max\{1 / \varepsilon, \frac{3 s^2}{4 d_0}\} = 1 / \varepsilon$. -/
theorem max_inv_eps_eq_inv_eps {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {tMin tMax rMax c α s ε : ℝ} {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hα : 0 < α) (hε : 0 < ε) (hq : ∀ i : Fin n, 0 ≤ q i) :
    max (1 / ε) (3 * s ^ 2 / (4 * constD0 tMin tMax rMax c (1 / ε) α q yMin)) = 1 / ε :=
  max_eq_left (three_mul_sq_div_four_constD0_le hn hIID hSlater (one_div_pos.mpr hε) hα hq)

private theorem sum_pow_range_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    (∑ j ∈ Finset.range N, ρ ^ j) ≤ 1 / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  induction N with
  | zero => simp [h1ρ.le]
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have hstep : (∑ x ∈ Finset.range N, ρ ^ (x + 1)) + ρ ^ 0 =
        ρ * (∑ x ∈ Finset.range N, ρ ^ x) + 1 := by
      rw [pow_zero, Finset.mul_sum]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ'])
    rw [hstep]
    have hmul := mul_le_mul_of_nonneg_left ih hρ0
    have hid : ρ * (1 / (1 - ρ)) + 1 = 1 / (1 - ρ) := by field_simp [h1ρ.ne']; ring
    linarith

private theorem exp_mul_queueIndicator_le_exp_algZ {n : ℕ}
    (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n)) (yMax : Fin n → ℝ)
    (a : ℕ → TaskMatrix n) {η : ℝ} (hη : 0 ≤ η) (i : Fin n) (k : ℕ) :
    Real.exp (η * (q i * v - yMax i)) *
        queueIndicator v q yMax (algQ tMin tMax v α q a) i k ≤
      Real.exp (η * algZ tMin tMax v α q a k) := by
  rw [queueIndicator_def]
  split_ifs with hgt
  · rw [mul_one]
    have hQi_le_Z : algQ tMin tMax v α q a k i ≤ algZ tMin tMax v α q a k := by
      rw [algZ_def]
      refine (le_abs_self _).trans ?_
      rw [← Real.sqrt_sq (abs_nonneg _), EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      simpa [Real.norm_eq_abs] using Finset.single_le_sum
        (f := fun j : Fin n ↦ ‖(algQ tMin tMax v α q a k).ofLp j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hgt.le.trans hQi_le_Z) hη)
  · rw [mul_zero]; exact (Real.exp_pos _).le

private theorem norm_uniform_queue_eq {n : ℕ} {q : EuclideanSpace ℝ (Fin n)} {q₁ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq_unif : ∀ i : Fin n, q i = q₁) :
    ‖q‖ = q₁ * Real.sqrt (n : ℝ) := by
  have hrhs_nn : 0 ≤ q₁ * Real.sqrt (n : ℝ) := mul_nonneg hq₁ (Real.sqrt_nonneg _)
  have hsq : ‖q‖ ^ 2 = (q₁ * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hsum : (∑ i : Fin n, ‖q.ofLp i‖ ^ 2) = ∑ _i : Fin n, q₁ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hq_unif i, Real.norm_eq_abs, sq_abs]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  exact le_antisymm (le_of_sq_le_sq hsq.le hrhs_nn) (le_of_sq_le_sq hsq.ge (norm_nonneg q))

private theorem condExp_const_mul_finsetSum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (m : MeasurableSpace Ω) (s : Finset ℕ) (r : ℝ) (f : ℕ → Ω → ℝ)
    (hf : ∀ k ∈ s, Integrable (f k) P) :
    P[fun ω ↦ r * ∑ k ∈ s, f k ω | m] =ᵐ[P] fun ω ↦ r * ∑ k ∈ s, P[f k | m] ω := by
  have heq : (fun ω ↦ r * ∑ k ∈ s, f k ω) = r • ∑ k ∈ s, f k := by
    ext ω; simp [Finset.sum_apply]
  rw [heq]
  filter_upwards [condExp_smul r (∑ k ∈ s, f k) m, condExp_finsetSum hf m] with ω hs_ω hf_ω
  rw [hs_ω, Pi.smul_apply, smul_eq_mul, hf_ω, Finset.sum_apply]

private theorem condExp_windowAvg_alg_vecPen_le_aux {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {tMin tMax rMax c v α s q₁ : ℝ} {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hv : 0 < v) (hα : 0 < α) (hq₁ : 0 ≤ q₁) (hq_unif : ∀ i : Fin n, q i = q₁)
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀)
    (hm : (⌈4 * v * q₁ * Real.sqrt (n : ℝ) / s⌉₊ : ℝ) + v ^ 2 ≤ (m : ℝ))
    (i : Fin n) :
    ∀ᵐ ω ∂P,
      (1 / (m : ℝ)) * ∑ k ∈ Finset.Ico k₀ (k₀ + m),
        P[fun ω' ↦ vecPen (algDecision tMin tMax v α q (fun j ↦ A j ω') k) i |
          historyMeasurableSpace A k₀] ω ≤
        q₁ * v / (m : ℝ) +
          yMax i * (⌈4 * v * q₁ * Real.sqrt (n : ℝ) / s⌉₊ : ℝ) / (m : ℝ) +
          yMax i *
            (Real.exp (constEta c s * (yMax i + c - s / 4)) / (1 - constRho c s)) *
            Real.exp (-(constEta c s * v *
              (q₁ - constD0 tMin tMax rMax c v α q yMin / s))) +
          yMax i * Real.exp (constEta c s * yMax i) / ((1 - constRho c s) * (m : ℝ)) := by
  have hq : ∀ j : Fin n, 0 ≤ q j := fun j ↦ (hq_unif j).symm ▸ hq₁
  have hs : 0 < s := (slaterCondition_iff.mp hSlater).1
  obtain ⟨hsc, hc⟩ := half_slater_le_c hIID hn hSlater
  have hη : 0 < constEta c s := constEta_pos hc hs
  obtain ⟨hρ_pos, hρ_lt1⟩ := constRho_mem_Ioo hs hsc
  have h1ρ_pos : 0 < 1 - constRho c s := sub_pos.mpr hρ_lt1
  obtain ⟨hd₀_pos, _⟩ := constD0_pos hn hIID hSlater hv hα hq
  have hv_d0 := three_mul_sq_div_four_constD0_le hn hIID hSlater hv hα hq
  set d₀ := constD0 tMin tMax rMax c v α q yMin
  set lam := constLambda tMin tMax rMax c v α q yMin s
  set η := constEta c s
  set ρ := constRho c s
  set d := constExpBoundD c s lam
  set k₁ : ℕ := ⌈4 * v * q₁ * Real.sqrt (n : ℝ) / s⌉₊
  have hA_meas := (isIIDRenewalSeq_iff.mp hIID).2.1
  have hHk₀_le : historyMeasurableSpace A k₀ ≤ mΩ := historyMeasurableSpace_le hA_meas k₀
  have hyMax_nn : 0 ≤ yMax i :=
    (isBoundConstants_iff.mp (isIIDRenewalSeq_iff.mp hIID).1).2.2.2.2.2 i
  have hk₁_lt_m : k₁ < m :=
    Nat.cast_lt.mp (by linarith [sq_pos_of_pos hv] : (k₁ : ℝ) < (m : ℝ))
  have hm_pos_nat : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  let Yik : ℕ → Ω → ℝ := fun k ω ↦ vecPen (algDecision tMin tMax v α q (fun j ↦ A j ω) k) i
  let Indk : ℕ → Ω → ℝ := fun k ω ↦
    queueIndicator v q yMax (algQ tMin tMax v α q (fun j ↦ A j ω)) i k
  have hYik_int : ∀ k : ℕ, 1 ≤ k → Integrable (Yik k) P := fun k hk ↦ by
    let Li : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (vecPenCLM n)
    simpa [Li, Yik] using Li.integrable_comp (integrable_of_isDecisionVec hIID hk
      (isDecisionVec_algDecision tMin tMax v α q hA_meas hk))
  have hIndk_int : ∀ k : ℕ, 1 ≤ k → Integrable (Indk k) P := fun k hk ↦ by
    have hQi_m : Measurable fun ω ↦ algQ tMin tMax v α q (fun j ↦ A j ω) k i :=
      ((EuclideanSpace.proj i).continuous.measurable.comp
        (measurable_algQ_history tMin tMax v α q A hk)).mono
        (historyMeasurableSpace_le hA_meas k) le_rfl
    have hm_ind : Measurable (Indk k) := by
      have heq : Indk k = fun ω ↦
          if q i * v - yMax i < algQ tMin tMax v α q (fun j ↦ A j ω) k i then 1 else 0 := by
        ext ω; exact queueIndicator_def _ _ _ _ _ _
      rw [heq]
      exact Measurable.ite (measurableSet_lt measurable_const hQi_m)
        measurable_const measurable_const
    refine Integrable.of_bound hm_ind.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Indk]; rw [queueIndicator_def]; split_ifs <;> simp
  have hsamp : ∀ ω : Ω,
      (1 / (m : ℝ)) * (∑ k ∈ Finset.Ico k₀ (k₀ + m), Yik k ω) ≤
        (q₁ * v / (m : ℝ) + yMax i * (k₁ : ℝ) / (m : ℝ)) +
          (yMax i / (m : ℝ)) * ∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), Indk k ω := fun ω ↦ by
    have hvq := windowAvg_alg_vecPen_sub_queueIndicator_le α (hIID.isBoundedTaskSeq ω)
      (i := i) hk₀ hm_pos_nat hv.le (hq i)
    rw [windowAvg_def, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_unif i]
      at hvq
    have hsplit := (Finset.sum_Ico_consecutive (f := fun k ↦ Indk k ω)
      (show k₀ ≤ k₀ + k₁ by omega) (show k₀ + k₁ ≤ k₀ + m by omega)).symm
    have hhead : (∑ k ∈ Finset.Ico k₀ (k₀ + k₁), Indk k ω) ≤ (k₁ : ℝ) := by
      calc
        _ ≤ ∑ _k ∈ Finset.Ico k₀ (k₀ + k₁), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            dsimp only [Indk]; rw [queueIndicator_def]; split_ifs <;> norm_num
        _ = (k₁ : ℝ) := by simp
    have hmul_head : (∑ k ∈ Finset.Ico k₀ (k₀ + k₁), Indk k ω) * (yMax i / (m : ℝ)) ≤
        yMax i * (k₁ : ℝ) / (m : ℝ) :=
      (mul_le_mul_of_nonneg_right hhead (div_nonneg hyMax_nn hm_pos.le)).trans_eq (by ring)
    have hrew : (m : ℝ)⁻¹ * ((∑ k ∈ Finset.Ico k₀ (k₀ + m), Yik k ω) -
        (∑ k ∈ Finset.Ico k₀ (k₀ + m), Indk k ω) * yMax i) =
        (1 / (m : ℝ)) * (∑ k ∈ Finset.Ico k₀ (k₀ + m), Yik k ω) -
        (∑ k ∈ Finset.Ico k₀ (k₀ + m), Indk k ω) * (yMax i / (m : ℝ)) := by ring
    rw [hrew] at hvq
    have hsplit_mul : (∑ k ∈ Finset.Ico k₀ (k₀ + m), Indk k ω) * (yMax i / (m : ℝ)) =
        (∑ k ∈ Finset.Ico k₀ (k₀ + k₁), Indk k ω) * (yMax i / (m : ℝ)) +
        (yMax i / (m : ℝ)) * ∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), Indk k ω := by
      rw [hsplit]; ring
    linarith
  have hInd_ce : ∀ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), ∀ᵐ ω ∂P,
      Real.exp (η * (q₁ * v - yMax i)) * P[Indk k | historyMeasurableSpace A k₀] ω ≤
        d + Real.exp (η * algZ tMin tMax v α q (fun j ↦ A j ω) k₀) * ρ ^ (k - k₀) :=
    fun k hk_mem ↦ by
      have hk_ge : k₀ ≤ k := by have := (Finset.mem_Ico.mp hk_mem).1; omega
      have hk1 : 1 ≤ k := le_trans hk₀ hk_ge
      have hpt : ∀ ω : Ω, (Real.exp (η * (q₁ * v - yMax i))) • Indk k ω ≤
          Real.exp (η * algZ tMin tMax v α q (fun j ↦ A j ω) k) := fun ω ↦ by
        simpa [smul_eq_mul, hq_unif i] using exp_mul_queueIndicator_le_exp_algZ tMin tMax v α q yMax
          (fun j ↦ A j ω) hη.le i k
      have hexp_int : Integrable
          (fun ω ↦ Real.exp (η * algZ tMin tMax v α q (fun j ↦ A j ω) k)) P := by
        have hm := (measurable_algZ_history tMin tMax v α q A hk1).mono
          (historyMeasurableSpace_le hA_meas k) le_rfl
        refine Integrable.of_bound
          (Real.continuous_exp.comp_aestronglyMeasurable (hm.aestronglyMeasurable.const_mul η))
          (Real.exp (η * (v * ‖q‖))) (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        have hZle : algZ tMin tMax v α q (fun j ↦ A j ω) k ≤ v * ‖q‖ := by
          rw [algZ_def]; exact norm_algQ_le tMin tMax α hv.le hq _ k
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZle hη.le)
      have hmono := condExp_mono (m := historyMeasurableSpace A k₀)
        ((hIndk_int k hk1).smul (Real.exp (η * (q₁ * v - yMax i)))) hexp_int
        (Filter.Eventually.of_forall hpt)
      have hd_pos : 0 < d := constExpBoundD_pos hc hs lam
      filter_upwards [hmono,
        condExp_smul (Real.exp (η * (q₁ * v - yMax i))) (Indk k) (historyMeasurableSpace A k₀),
        condExp_exp_algZ_le hn hIID hSlater hv hα hq hk₀ hk_ge] with ω hm_ω hsm_ω hcor_ω
      have hlhs_eq : P[(Real.exp (η * (q₁ * v - yMax i))) • Indk k |
          historyMeasurableSpace A k₀] ω =
          Real.exp (η * (q₁ * v - yMax i)) * P[Indk k | historyMeasurableSpace A k₀] ω := by
        rw [hsm_ω, Pi.smul_apply, smul_eq_mul]
      have hcor' : P[fun ω' ↦ Real.exp (η * algZ tMin tMax v α q (fun j ↦ A j ω') k) |
          historyMeasurableSpace A k₀] ω ≤
          d + (Real.exp (η * algZ tMin tMax v α q (fun j ↦ A j ω) k₀) - d) * ρ ^ (k - k₀) := hcor_ω
      have hd_drop : 0 ≤ d * ρ ^ (k - k₀) := mul_nonneg hd_pos.le (pow_nonneg hρ_pos.le _)
      linarith
  have hY_sum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Ico k₀ (k₀ + m), Yik k ω) P :=
    integrable_finsetSum _ fun k hk ↦ hYik_int k (le_trans hk₀ (Finset.mem_Ico.mp hk).1)
  have hInd_sum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), Indk k ω) P :=
    integrable_finsetSum _ fun k hk ↦
      hIndk_int k (by have := (Finset.mem_Ico.mp hk).1; omega)
  let c₀ : ℝ := q₁ * v / (m : ℝ) + yMax i * (k₁ : ℝ) / (m : ℝ)
  have hlhs_ce := condExp_const_mul_finsetSum (historyMeasurableSpace A k₀)
    (Finset.Ico k₀ (k₀ + m)) (1 / (m : ℝ)) Yik
    fun k hk ↦ hYik_int k (le_trans hk₀ (Finset.mem_Ico.mp hk).1)
  have htail_ce := condExp_const_mul_finsetSum (historyMeasurableSpace A k₀)
    (Finset.Ico (k₀ + k₁) (k₀ + m)) (yMax i / (m : ℝ)) Indk
    fun k hk ↦ hIndk_int k (by have := (Finset.mem_Ico.mp hk).1; omega)
  have hrhs_ce : P[(fun _ ↦ c₀) +
      fun ω ↦ (yMax i / (m : ℝ)) * ∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), Indk k ω |
        historyMeasurableSpace A k₀] =ᵐ[P]
      fun ω ↦ c₀ + (yMax i / (m : ℝ)) *
        ∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), P[Indk k | historyMeasurableSpace A k₀] ω := by
    filter_upwards [condExp_add (integrable_const c₀) (hInd_sum_int.const_mul (yMax i / (m : ℝ)))
      (historyMeasurableSpace A k₀), htail_ce] with ω ha_ω ht_ω
    rw [ha_ω, Pi.add_apply, condExp_const hHk₀_le, ht_ω]
  have hsamp_ce := condExp_mono (m := historyMeasurableSpace A k₀)
    (hY_sum_int.const_mul (1 / (m : ℝ)))
    ((integrable_const c₀).add (hInd_sum_int.const_mul (yMax i / (m : ℝ))))
    (Filter.Eventually.of_forall hsamp)
  filter_upwards [hlhs_ce, hrhs_ce, hsamp_ce,
    (ae_ball_iff (Finset.countable_toSet _)).mpr hInd_ce] with ω hl_ω hr_ω hm_ω htail_ω
  set z₀ := algZ tMin tMax v α q (fun j ↦ A j ω) k₀
  have hsum_tail : Real.exp (η * (q₁ * v - yMax i)) *
      ((1 / (m : ℝ)) *
        ∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), P[Indk k | historyMeasurableSpace A k₀] ω) ≤
      d + Real.exp (η * z₀) * ρ ^ k₁ / ((1 - ρ) * (m : ℝ)) := by
    have hsum1 : (∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m),
        Real.exp (η * (q₁ * v - yMax i)) * P[Indk k | historyMeasurableSpace A k₀] ω) ≤
        ((m - k₁ : ℕ) : ℝ) * d +
          Real.exp (η * z₀) * ρ ^ k₁ * ∑ j ∈ Finset.range (m - k₁), ρ ^ j := by
      calc
        _ ≤ ∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), (d + Real.exp (η * z₀) * ρ ^ (k - k₀)) :=
            Finset.sum_le_sum fun k hk ↦ htail_ω k hk
        _ = ((m - k₁ : ℕ) : ℝ) * d +
              Real.exp (η * z₀) * ∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), ρ ^ (k - k₀) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, ← Finset.mul_sum,
              nsmul_eq_mul, show k₀ + m - (k₀ + k₁) = m - k₁ by omega]
        _ = ((m - k₁ : ℕ) : ℝ) * d +
              Real.exp (η * z₀) * ρ ^ k₁ * ∑ j ∈ Finset.range (m - k₁), ρ ^ j := by
            have hreidx : (∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), ρ ^ (k - k₀)) =
                ρ ^ k₁ * ∑ j ∈ Finset.range (m - k₁), ρ ^ j := by
              rw [Finset.sum_Ico_eq_sum_range,
                show k₀ + m - (k₀ + k₁) = m - k₁ by omega, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [show k₀ + k₁ + j - k₀ = k₁ + j by omega, pow_add]
            rw [hreidx, mul_assoc]
    have hd_pos : 0 < d := constExpBoundD_pos hc hs lam
    have hcard_le : ((m - k₁ : ℕ) : ℝ) * d ≤ (m : ℝ) * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m k₁) hd_pos.le
    have hgeom := mul_le_mul_of_nonneg_left (sum_pow_range_le_inv_one_sub hρ_pos.le hρ_lt1 (m - k₁))
      (mul_nonneg (Real.exp_pos (η * z₀)).le (pow_nonneg hρ_pos.le k₁))
    have hsum2 : (∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m),
        Real.exp (η * (q₁ * v - yMax i)) * P[Indk k | historyMeasurableSpace A k₀] ω) ≤
        (m : ℝ) * d + Real.exp (η * z₀) * ρ ^ k₁ / (1 - ρ) := by
      rw [mul_one_div] at hgeom; linarith
    have hdiv := mul_le_mul_of_nonneg_left hsum2 (one_div_nonneg.mpr hm_pos.le)
    have hlhs_eq : (1 / (m : ℝ)) * (∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m),
        Real.exp (η * (q₁ * v - yMax i)) * P[Indk k | historyMeasurableSpace A k₀] ω) =
        Real.exp (η * (q₁ * v - yMax i)) * ((1 / (m : ℝ)) *
          ∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), P[Indk k | historyMeasurableSpace A k₀] ω) := by
      rw [← Finset.mul_sum]; ring
    have hrhs_eq : (1 / (m : ℝ)) * ((m : ℝ) * d + Real.exp (η * z₀) * ρ ^ k₁ / (1 - ρ)) =
        d + Real.exp (η * z₀) * ρ ^ k₁ / ((1 - ρ) * (m : ℝ)) := by
      field_simp [hm_pos.ne', h1ρ_pos.ne']
    rwa [hlhs_eq, hrhs_eq] at hdiv
  have havg_ind_le : (1 / (m : ℝ)) *
      (∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), P[Indk k | historyMeasurableSpace A k₀] ω) ≤
      d * Real.exp (-(η * (q₁ * v - yMax i))) +
        Real.exp (-(η * (q₁ * v - yMax i))) *
          (Real.exp (η * z₀) * ρ ^ k₁ / ((1 - ρ) * (m : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_tail (Real.exp_pos (-(η * (q₁ * v - yMax i)))).le
    have hcancel : Real.exp (-(η * (q₁ * v - yMax i))) *
        (Real.exp (η * (q₁ * v - yMax i)) * ((1 / (m : ℝ)) *
          ∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), P[Indk k | historyMeasurableSpace A k₀] ω)) =
        (1 / (m : ℝ)) *
          ∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), P[Indk k | historyMeasurableSpace A k₀] ω := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    linarith [show Real.exp (-(η * (q₁ * v - yMax i))) *
        (d + Real.exp (η * z₀) * ρ ^ k₁ / ((1 - ρ) * (m : ℝ))) =
      d * Real.exp (-(η * (q₁ * v - yMax i))) +
        Real.exp (-(η * (q₁ * v - yMax i))) *
          (Real.exp (η * z₀) * ρ ^ k₁ / ((1 - ρ) * (m : ℝ))) by ring]
  have hsuff2 : d * Real.exp (-(η * (q₁ * v - yMax i))) ≤
      (Real.exp (η * (yMax i + c - s / 4)) / (1 - ρ)) *
        Real.exp (-(η * v * (q₁ - d₀ / s))) := by
    have hd_le : d ≤ Real.exp (η * c) * Real.exp (η * lam) / (1 - ρ) := by
      dsimp only [d]; rw [constExpBoundD_def]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) h1ρ_pos.le
    have hlam_eq : lam = v * d₀ / s - s / 4 := constLambda_eq_sub hs hd₀_pos hv_d0
    calc
      d * Real.exp (-(η * (q₁ * v - yMax i)))
          ≤ (Real.exp (η * c) * Real.exp (η * lam) / (1 - ρ)) *
              Real.exp (-(η * (q₁ * v - yMax i))) :=
            mul_le_mul_of_nonneg_right hd_le (Real.exp_pos _).le
      _ = (Real.exp (η * (yMax i + c - s / 4)) / (1 - ρ)) *
            Real.exp (-(η * v * (q₁ - d₀ / s))) := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add,
              ← Real.exp_add, hlam_eq]
            congr 2; ring
  have hsuff3 : Real.exp (-(η * (q₁ * v - yMax i))) *
      (Real.exp (η * z₀) * ρ ^ k₁ / ((1 - ρ) * (m : ℝ))) ≤
      Real.exp (η * yMax i) / ((1 - ρ) * (m : ℝ)) := by
    have hexp_drop : Real.exp (-(η * (q₁ * v - yMax i))) ≤ Real.exp (η * yMax i) :=
      Real.exp_le_exp.mpr (by linarith [mul_nonneg hη.le (mul_nonneg hq₁ hv.le)])
    have hz₀_le : z₀ ≤ v * q₁ * Real.sqrt (n : ℝ) := by
      have h1 : z₀ ≤ v * ‖q‖ := by
        dsimp only [z₀]; rw [algZ_def]; exact norm_algQ_le tMin tMax α hv.le hq _ k₀
      rw [norm_uniform_queue_eq hq₁ hq_unif] at h1
      linarith
    have hlog_ρ : Real.log ρ ≤ -(η * s / 4) := by
      have h1 := Real.log_le_sub_one_of_pos hρ_pos
      have h2 : ρ = 1 - η * s / 4 := constRho_def c s
      linarith
    have hk₁_ge : 4 * v * q₁ * Real.sqrt (n : ℝ) / s ≤ (k₁ : ℝ) := Nat.le_ceil _
    have hk₁_mul : v * q₁ * Real.sqrt (n : ℝ) ≤ (k₁ : ℝ) * s / 4 := by
      have h := mul_le_mul_of_nonneg_right hk₁_ge (div_nonneg hs.le (by norm_num : (0 : ℝ) ≤ 4))
      have heq : (4 * v * q₁ * Real.sqrt (n : ℝ) / s) * (s / 4) =
          v * q₁ * Real.sqrt (n : ℝ) := by field_simp [hs.ne']
      linarith
    have hexp_prod_le_one : Real.exp (η * z₀) * ρ ^ k₁ ≤ 1 := by
      have hρ_pow : ρ ^ k₁ = Real.exp ((k₁ : ℝ) * Real.log ρ) := by
        calc
          ρ ^ k₁ = (Real.exp (Real.log ρ)) ^ k₁ := by rw [Real.exp_log hρ_pos]
          _ = Real.exp ((k₁ : ℝ) * Real.log ρ) := (Real.exp_nat_mul (Real.log ρ) k₁).symm
      rw [hρ_pow, ← Real.exp_add]
      refine (Real.exp_le_exp.mpr ?_).trans_eq Real.exp_zero
      have hlog_mul : (k₁ : ℝ) * Real.log ρ ≤ -(k₁ : ℝ) * (η * s / 4) := by
        have := mul_le_mul_of_nonneg_left hlog_ρ (Nat.cast_nonneg k₁)
        linarith
      nlinarith
    calc
      Real.exp (-(η * (q₁ * v - yMax i))) *
          (Real.exp (η * z₀) * ρ ^ k₁ / ((1 - ρ) * (m : ℝ)))
          ≤ Real.exp (η * yMax i) * (1 / ((1 - ρ) * (m : ℝ))) :=
            mul_le_mul hexp_drop
              (div_le_div_of_nonneg_right hexp_prod_le_one (by positivity))
              (by positivity) (Real.exp_pos _).le
      _ = Real.exp (η * yMax i) / ((1 - ρ) * (m : ℝ)) := mul_one_div _ _
  have hcomb_ind : (yMax i / (m : ℝ)) *
      (∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), P[Indk k | historyMeasurableSpace A k₀] ω) ≤
      yMax i * (Real.exp (η * (yMax i + c - s / 4)) / (1 - ρ)) *
        Real.exp (-(η * v * (q₁ - d₀ / s))) +
      yMax i * Real.exp (η * yMax i) / ((1 - ρ) * (m : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left (havg_ind_le.trans (add_le_add hsuff2 hsuff3)) hyMax_nn
    have hlhs_rw : yMax i * ((1 / (m : ℝ)) *
        ∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), P[Indk k | historyMeasurableSpace A k₀] ω) =
        (yMax i / (m : ℝ)) *
          ∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), P[Indk k | historyMeasurableSpace A k₀] ω := by ring
    have hrhs_rw : yMax i * ((Real.exp (η * (yMax i + c - s / 4)) / (1 - ρ)) *
          Real.exp (-(η * v * (q₁ - d₀ / s))) +
          Real.exp (η * yMax i) / ((1 - ρ) * (m : ℝ))) =
        yMax i * (Real.exp (η * (yMax i + c - s / 4)) / (1 - ρ)) *
          Real.exp (-(η * v * (q₁ - d₀ / s))) +
          yMax i * Real.exp (η * yMax i) / ((1 - ρ) * (m : ℝ)) := by ring
    linarith
  have hstep_ω : (1 / (m : ℝ)) *
      (∑ k ∈ Finset.Ico k₀ (k₀ + m), P[Yik k | historyMeasurableSpace A k₀] ω) ≤
      c₀ + (yMax i / (m : ℝ)) *
        ∑ k ∈ Finset.Ico (k₀ + k₁) (k₀ + m), P[Indk k | historyMeasurableSpace A k₀] ω := by
    linarith [hl_ω, hr_ω, hm_ω]
  dsimp only [c₀, Yik] at hstep_ω
  exact hstep_ω.trans (by linarith)

/-- Explicit non-asymptotic conditional window-average constraint-violation bound: for $n > 0$,
uniform queue weight $q_i = q_1 \ge 2 d_0 / s$ ($q_1 \ge 0$), $\varepsilon > 0$,
$v = \max\{1 / \varepsilon, \frac{3 s^2}{4 d_0}\}$, $k_0 \ge 1$, and
$m \ge \lceil 4 v q_1 \sqrt{n} / s \rceil + v^2$, the conditional window-average penalty
$\frac{1}{m} \sum_{k=k_0}^{k_0+m-1} \mathbb{E}[Y_i[k] \mid H[k_0]]$ is almost surely bounded by
explicit $O(1 / (v m)) + O(e^{-(\eta d_0 / s) / \varepsilon}) + O(1 / m)$ terms. -/
theorem condExp_windowAvg_alg_vecPen_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {tMin tMax rMax c v α s ε q₁ : ℝ} {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hα : 0 < α) (hε : 0 < ε) (hq₁ : 0 ≤ q₁) (hq_unif : ∀ i : Fin n, q i = q₁)
    (hq₁_ge : 2 * constD0 tMin tMax rMax c v α q yMin / s ≤ q₁)
    (hv : v = max (1 / ε) (3 * s ^ 2 / (4 * constD0 tMin tMax rMax c v α q yMin)))
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀)
    (hm : (⌈4 * v * q₁ * Real.sqrt (n : ℝ) / s⌉₊ : ℝ) + v ^ 2 ≤ (m : ℝ))
    (i : Fin n) :
    ∀ᵐ ω ∂P,
      (1 / (m : ℝ)) * ∑ k ∈ Finset.Ico k₀ (k₀ + m),
        P[fun ω' ↦ vecPen (algDecision tMin tMax v α q (fun j ↦ A j ω') k) i |
          historyMeasurableSpace A k₀] ω ≤
        q₁ * v / (m : ℝ) +
          yMax i * (⌈4 * v * q₁ * Real.sqrt (n : ℝ) / s⌉₊ : ℝ) / (m : ℝ) +
          yMax i *
            (Real.exp (constEta c s * (yMax i + c - s / 4)) / (1 - constRho c s)) *
            Real.exp (-(constEta c s * (constD0 tMin tMax rMax c v α q yMin / s) / ε)) +
          yMax i * Real.exp (constEta c s * yMax i) / ((1 - constRho c s) * (m : ℝ)) := by
  have hv_ge : 1 / ε ≤ v := hv.symm ▸ le_max_left _ _
  have hv_pos : 0 < v := lt_of_lt_of_le (one_div_pos.mpr hε) hv_ge
  have hq : ∀ j : Fin n, 0 ≤ q j := fun j ↦ (hq_unif j).symm ▸ hq₁
  have hs : 0 < s := (slaterCondition_iff.mp hSlater).1
  obtain ⟨hsc, hc⟩ := half_slater_le_c hIID hn hSlater
  have hη : 0 < constEta c s := constEta_pos hc hs
  have hρ_lt1 : constRho c s < 1 := (constRho_mem_Ioo hs hsc).2
  obtain ⟨hd₀_pos, _⟩ := constD0_pos hn hIID hSlater hv_pos hα hq
  have hyMax_nn : 0 ≤ yMax i :=
    (isBoundConstants_iff.mp (isIIDRenewalSeq_iff.mp hIID).1).2.2.2.2.2 i
  set d₀ := constD0 tMin tMax rMax c v α q yMin
  have hdiff_ge : d₀ / s ≤ q₁ - d₀ / s := by
    have h2 : 2 * d₀ / s = 2 * (d₀ / s) := mul_div_assoc 2 d₀ s
    linarith
  have hexp_le : Real.exp (-(constEta c s * v * (q₁ - d₀ / s))) ≤
      Real.exp (-(constEta c s * (d₀ / s) / ε)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have h1 : (1 / ε) * (d₀ / s) ≤ v * (q₁ - d₀ / s) :=
      mul_le_mul hv_ge hdiff_ge (div_pos hd₀_pos hs).le hv_pos.le
    have h2 := mul_le_mul_of_nonneg_left h1 hη.le
    simpa [mul_div_assoc, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h2
  filter_upwards [condExp_windowAvg_alg_vecPen_le_aux hn hIID hSlater hv_pos hα hq₁ hq_unif
    hk₀ hm i] with ω hω
  have hcoeff_nn : 0 ≤ yMax i *
      (Real.exp (constEta c s * (yMax i + c - s / 4)) / (1 - constRho c s)) :=
    mul_nonneg hyMax_nn (div_nonneg (Real.exp_pos _).le (sub_pos.mpr hρ_lt1).le)
  exact hω.trans (by linarith [mul_le_mul_of_nonneg_left hexp_le hcoeff_nn])

/-- Explicit $\varepsilon$-independent linear rate constant $C_{\mathrm{pen}}$ for the conditional
and unconditional window-average constraint violation when $v = 1 / \varepsilon$ with
$\varepsilon \in (0, 1]$ and $q_1 \ge 2 d_0 / s$. -/
def constConstraintCoeff (n : ℕ) (c s q₁ yMax_i : ℝ) : ℝ :=
  q₁ + yMax_i * (4 * q₁ * Real.sqrt (n : ℝ) / s + 1) +
    yMax_i * (Real.exp (constEta c s * (yMax_i + c - s / 4)) / (1 - constRho c s)) *
      (2 / (constEta c s * q₁)) +
    yMax_i * Real.exp (constEta c s * yMax_i) / (1 - constRho c s)

theorem constConstraintCoeff_def (n : ℕ) (c s q₁ yMax_i : ℝ) :
    constConstraintCoeff n c s q₁ yMax_i =
      q₁ + yMax_i * (4 * q₁ * Real.sqrt (n : ℝ) / s + 1) +
        yMax_i * (Real.exp (constEta c s * (yMax_i + c - s / 4)) / (1 - constRho c s)) *
          (2 / (constEta c s * q₁)) +
        yMax_i * Real.exp (constEta c s * yMax_i) / (1 - constRho c s) := by rfl

/-- Explicit linear $O(\varepsilon)$ conditional window-average constraint-violation bound: for
$n > 0$, $\varepsilon \in (0, 1]$, $v = 1 / \varepsilon$ (which automatically satisfies
$v = \max\{1 / \varepsilon, \frac{3 s^2}{4 d_0}\}$), $q_i = q_1 \ge 2 d_0 / s$ ($q_1 \ge 0$),
$k_0 \ge 1$, and $m \ge \lceil 4 v q_1 \sqrt{n} / s \rceil + v^2$,
$\frac{1}{m} \sum_{k=k_0}^{k_0+m-1} \mathbb{E}[Y_i[k] \mid H[k_0]] \le C_{\mathrm{pen}} \varepsilon$
almost surely, where $C_{\mathrm{pen}}$ depends only on $(n, c, s, q_1, y_{i,\max})$. -/
theorem condExp_windowAvg_alg_vecPen_le_mul_eps {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {tMin tMax rMax c α s ε q₁ : ℝ} {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hα : 0 < α) (hε : ε ∈ Set.Ioc 0 1) (hq₁ : 0 ≤ q₁) (hq_unif : ∀ i : Fin n, q i = q₁)
    (hq₁_ge : 2 * constD0 tMin tMax rMax c (1 / ε) α q yMin / s ≤ q₁)
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀)
    (hm : (⌈4 * (1 / ε) * q₁ * Real.sqrt (n : ℝ) / s⌉₊ : ℝ) + (1 / ε) ^ 2 ≤ (m : ℝ))
    (i : Fin n) :
    ∀ᵐ ω ∂P,
      (1 / (m : ℝ)) * ∑ k ∈ Finset.Ico k₀ (k₀ + m),
        P[fun ω' ↦ vecPen (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω') k) i |
          historyMeasurableSpace A k₀] ω ≤
        constConstraintCoeff n c s q₁ (yMax i) * ε := by
  rcases hε with ⟨hε_pos, hε_le1⟩
  set v : ℝ := 1 / ε
  have hv_pos : 0 < v := one_div_pos.mpr hε_pos
  have hv_ge1 : (1 : ℝ) ≤ v := (one_le_div hε_pos).mpr hε_le1
  have hq : ∀ j : Fin n, 0 ≤ q j := fun j ↦ (hq_unif j).symm ▸ hq₁
  have hs : 0 < s := (slaterCondition_iff.mp hSlater).1
  obtain ⟨hsc, hc⟩ := half_slater_le_c hIID hn hSlater
  have hη : 0 < constEta c s := constEta_pos hc hs
  have h1ρ_pos : 0 < 1 - constRho c s := sub_pos.mpr (constRho_mem_Ioo hs hsc).2
  obtain ⟨hd₀_pos, _⟩ := constD0_pos hn hIID hSlater hv_pos hα hq
  have hq₁_pos : 0 < q₁ := lt_of_lt_of_le (div_pos (by positivity) hs) hq₁_ge
  have hyMax_nn : 0 ≤ yMax i :=
    (isBoundConstants_iff.mp (isIIDRenewalSeq_iff.mp hIID).1).2.2.2.2.2 i
  set k₁ : ℕ := ⌈4 * v * q₁ * Real.sqrt (n : ℝ) / s⌉₊
  have hm_ge_v2 : v ^ 2 ≤ (m : ℝ) := by linarith [(Nat.cast_nonneg k₁ : (0 : ℝ) ≤ k₁)]
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos hv_pos
  have hv_inv : 1 / v = ε := by dsimp only [v]; exact one_div_one_div ε
  have ht1 : q₁ * v / (m : ℝ) ≤ q₁ * ε := by
    calc
      q₁ * v / (m : ℝ) ≤ q₁ * v / v ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hq₁ hv_pos.le) hv2_pos hm_ge_v2
      _ = q₁ * (1 / v) := by field_simp [hv_pos.ne']
      _ = q₁ * ε := by rw [hv_inv]
  have ht2 : yMax i * (k₁ : ℝ) / (m : ℝ) ≤
      yMax i * (4 * q₁ * Real.sqrt (n : ℝ) / s + 1) * ε := by
    have hx_nn : 0 ≤ 4 * v * q₁ * Real.sqrt (n : ℝ) / s := by positivity
    have hk₁_le : (k₁ : ℝ) ≤ (4 * q₁ * Real.sqrt (n : ℝ) / s + 1) * v := by
      have hceil : (k₁ : ℝ) ≤ 4 * v * q₁ * Real.sqrt (n : ℝ) / s + 1 :=
        (Nat.ceil_lt_add_one hx_nn).le
      have heq : 4 * v * q₁ * Real.sqrt (n : ℝ) / s + v =
          (4 * q₁ * Real.sqrt (n : ℝ) / s + 1) * v := by ring
      linarith
    calc
      yMax i * (k₁ : ℝ) / (m : ℝ) ≤ yMax i * (k₁ : ℝ) / v ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hyMax_nn (Nat.cast_nonneg k₁)) hv2_pos hm_ge_v2
      _ ≤ yMax i * ((4 * q₁ * Real.sqrt (n : ℝ) / s + 1) * v) / v ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk₁_le hyMax_nn) hv2_pos.le
      _ = yMax i * (4 * q₁ * Real.sqrt (n : ℝ) / s + 1) * (1 / v) := by field_simp [hv_pos.ne']
      _ = yMax i * (4 * q₁ * Real.sqrt (n : ℝ) / s + 1) * ε := by rw [hv_inv]
  have ht3 : yMax i *
      (Real.exp (constEta c s * (yMax i + c - s / 4)) / (1 - constRho c s)) *
      Real.exp (-(constEta c s * v *
        (q₁ - constD0 tMin tMax rMax c v α q yMin / s))) ≤
      yMax i * (Real.exp (constEta c s * (yMax i + c - s / 4)) / (1 - constRho c s)) *
        (2 / (constEta c s * q₁)) * ε := by
    set d₀ := constD0 tMin tMax rMax c v α q yMin
    have hhalf_q1 : q₁ / 2 ≤ q₁ - d₀ / s := by
      have h2 : 2 * d₀ / s = 2 * (d₀ / s) := mul_div_assoc 2 d₀ s
      linarith
    set x : ℝ := constEta c s * v * (q₁ / 2)
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have hexp1 : Real.exp (-(constEta c s * v * (q₁ - d₀ / s))) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hhalf_q1 (by positivity)))
    have hexp2 : Real.exp (-x) ≤ 1 / x := by
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le hx_pos ?_
      linarith [Real.add_one_le_exp x]
    have hinv_x : 1 / x = (2 / (constEta c s * q₁)) * ε := by
      dsimp only [x, v]; field_simp [hη.ne', hq₁_pos.ne', hε_pos.ne']
    have hcoeff_nn : 0 ≤ yMax i *
        (Real.exp (constEta c s * (yMax i + c - s / 4)) / (1 - constRho c s)) :=
      mul_nonneg hyMax_nn (div_nonneg (Real.exp_pos _).le h1ρ_pos.le)
    calc
      _ ≤ yMax i * (Real.exp (constEta c s * (yMax i + c - s / 4)) / (1 - constRho c s)) *
            (1 / x) := mul_le_mul_of_nonneg_left (hexp1.trans hexp2) hcoeff_nn
      _ = _ := by rw [hinv_x]; ring
  have ht4 : yMax i * Real.exp (constEta c s * yMax i) / ((1 - constRho c s) * (m : ℝ)) ≤
      (yMax i * Real.exp (constEta c s * yMax i) / (1 - constRho c s)) * ε := by
    have hε2_le : ε ^ 2 ≤ ε := by nlinarith
    calc
      yMax i * Real.exp (constEta c s * yMax i) / ((1 - constRho c s) * (m : ℝ))
          ≤ yMax i * Real.exp (constEta c s * yMax i) / ((1 - constRho c s) * v ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hyMax_nn (Real.exp_pos _).le) (by positivity)
          (mul_le_mul_of_nonneg_left hm_ge_v2 h1ρ_pos.le)
      _ = (yMax i * Real.exp (constEta c s * yMax i) / (1 - constRho c s)) * ε ^ 2 := by
        dsimp only [v]; field_simp [h1ρ_pos.ne', hε_pos.ne']
      _ ≤ (yMax i * Real.exp (constEta c s * yMax i) / (1 - constRho c s)) * ε :=
        mul_le_mul_of_nonneg_left hε2_le
          (div_nonneg (mul_nonneg hyMax_nn (Real.exp_pos _).le) h1ρ_pos.le)
  filter_upwards [condExp_windowAvg_alg_vecPen_le_aux hn hIID hSlater hv_pos hα hq₁ hq_unif
    hk₀ hm i] with ω hω
  refine hω.trans ?_
  rw [constConstraintCoeff_def, add_mul, add_mul, add_mul]
  linarith

/-- Unconditional expected window-average constraint-violation bound
$\mathbb{E}\bigl[\overline{Y}_i[k_0; m]\bigr] \le C_{\mathrm{pen}} \varepsilon$ obtained by
integrating `condExp_windowAvg_alg_vecPen_le_mul_eps`. -/
theorem integral_windowAvg_alg_vecPen_le_mul_eps {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {tMin tMax rMax c α s ε q₁ : ℝ} {q : EuclideanSpace ℝ (Fin n)} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hα : 0 < α) (hε : ε ∈ Set.Ioc 0 1) (hq₁ : 0 ≤ q₁) (hq_unif : ∀ i : Fin n, q i = q₁)
    (hq₁_ge : 2 * constD0 tMin tMax rMax c (1 / ε) α q yMin / s ≤ q₁)
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀)
    (hm : (⌈4 * (1 / ε) * q₁ * Real.sqrt (n : ℝ) / s⌉₊ : ℝ) + (1 / ε) ^ 2 ≤ (m : ℝ))
    (i : Fin n) :
    (∫ ω, windowAvg
        (fun k ↦ vecPen (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω) k) i) k₀ m ∂P) ≤
      constConstraintCoeff n c s q₁ (yMax i) * ε := by
  have hA_meas := (isIIDRenewalSeq_iff.mp hIID).2.1
  have hHk₀_le : historyMeasurableSpace A k₀ ≤ mΩ := historyMeasurableSpace_le hA_meas k₀
  let Yik : ℕ → Ω → ℝ :=
    fun k ω ↦ vecPen (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω) k) i
  have hYik_int : ∀ k ∈ Finset.Ico k₀ (k₀ + m), Integrable (Yik k) P := fun k hk ↦ by
    let Li : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (vecPenCLM n)
    simpa [Li, Yik] using Li.integrable_comp (integrable_of_isDecisionVec hIID
      (le_trans hk₀ (Finset.mem_Ico.mp hk).1)
      (isDecisionVec_algDecision tMin tMax (1 / ε) α q hA_meas
        (le_trans hk₀ (Finset.mem_Ico.mp hk).1)))
  have hcond := condExp_windowAvg_alg_vecPen_le_mul_eps hn hIID hSlater hα hε hq₁ hq_unif
    hq₁_ge hk₀ hm i
  have hlhs_int : Integrable (fun ω ↦ (1 / (m : ℝ)) *
      ∑ k ∈ Finset.Ico k₀ (k₀ + m), P[Yik k | historyMeasurableSpace A k₀] ω) P :=
    (integrable_finsetSum _ fun k _ ↦ integrable_condExp).const_mul (1 / (m : ℝ))
  have hint_le := integral_mono_ae hlhs_int
    (integrable_const (constConstraintCoeff n c s q₁ (yMax i) * ε)) hcond
  simp only [integral_const, probReal_univ, one_smul] at hint_le
  have hlhs_eq : (∫ ω, windowAvg (fun k ↦ Yik k ω) k₀ m ∂P) =
      ∫ ω, (1 / (m : ℝ)) *
        ∑ k ∈ Finset.Ico k₀ (k₀ + m), P[Yik k | historyMeasurableSpace A k₀] ω ∂P := by
    simp only [windowAvg_def, smul_eq_mul, one_div]
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ hYik_int, integral_finsetSum _ fun k _ ↦ integrable_condExp]
    refine congrArg ((m : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    exact (integral_condExp hHk₀_le).symm
  exact hlhs_eq.trans_le hint_le

/-! ### Unprojected virtual queue dynamics ($q_1 = \infty$) -/

private def unprojectedQueueQAux {n : ℕ}
    (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => 0
  | t + 1 =>
    WithLp.toLp 2 fun i : Fin n ↦
      max (unprojectedQueueQAux dec t i + vecPen (dec (t + 1)) i) 0

/-- Unprojected virtual queue process $Q[k] \in \mathbb{R}^n$ with $Q[1] = 0$ and update
$Q_i[k+1] = \max\{Q_i[k] + Y_i[k], 0\}$ for all $k \ge 1$. -/
def unprojectedQueueQ {n : ℕ} (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  unprojectedQueueQAux dec (k - 1)

@[simp]
theorem unprojectedQueueQ_zero {n : ℕ} (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) :
    unprojectedQueueQ dec 0 = 0 := by rfl

@[simp]
theorem unprojectedQueueQ_one {n : ℕ} (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) :
    unprojectedQueueQ dec 1 = 0 := by rfl

theorem unprojectedQueueQ_succ {n : ℕ} (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2)))
    {k : ℕ} (hk : 1 ≤ k) :
    unprojectedQueueQ dec (k + 1) =
      WithLp.toLp 2 fun i : Fin n ↦
        max (unprojectedQueueQ dec k i + vecPen (dec k) i) 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp [unprojectedQueueQ, unprojectedQueueQAux, add_comm 1 t]

@[simp]
theorem unprojectedQueueQ_succ_apply {n : ℕ} (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2)))
    {k : ℕ} (hk : 1 ≤ k) (i : Fin n) :
    unprojectedQueueQ dec (k + 1) i = max (unprojectedQueueQ dec k i + vecPen (dec k) i) 0 := by
  rw [unprojectedQueueQ_succ dec hk]

theorem unprojectedQueueQ_nonneg {n : ℕ} (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2)))
    (k : ℕ) (i : Fin n) :
    0 ≤ unprojectedQueueQ dec k i := by
  suffices ∀ t : ℕ, 0 ≤ unprojectedQueueQAux dec t i from this (k - 1)
  intro t
  induction t with
  | zero => exact le_rfl
  | succ _ _ => exact le_max_right _ 0

theorem vecPen_le_unprojectedQueueQ_succ_sub {n : ℕ} (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2)))
    {k : ℕ} (hk : 1 ≤ k) (i : Fin n) :
    vecPen (dec k) i ≤ unprojectedQueueQ dec (k + 1) i - unprojectedQueueQ dec k i := by
  rw [unprojectedQueueQ_succ_apply dec hk i]
  linarith [le_max_left (unprojectedQueueQ dec k i + vecPen (dec k) i) 0]

/-- Deterministic window-average penalty bound for the unprojected virtual queue: for all
$k_0 \ge 1$, $m \ge 1$, and $i \in \{1, \ldots, n\}$,
$\frac{1}{m} \sum_{k=k_0}^{k_0+m-1} Y_i[k] \le \frac{Q_i[k_0+m] - Q_i[k_0]}{m}$. -/
theorem windowAvg_vecPen_le_unprojectedQueueQ_sub_div {n : ℕ}
    (dec : ℕ → EuclideanSpace ℝ (Fin (n + 2))) {k₀ m : ℕ}
    (hk₀ : 1 ≤ k₀) (hm : 1 ≤ m) (i : Fin n) :
    windowAvg (fun k ↦ vecPen (dec k) i) k₀ m ≤
      (unprojectedQueueQ dec (k₀ + m) i - unprojectedQueueQ dec k₀ i) / (m : ℝ) := by
  have htel : ∀ t : ℕ,
      (∑ k ∈ Finset.Ico k₀ (k₀ + t),
        (unprojectedQueueQ dec (k + 1) i - unprojectedQueueQ dec k i)) =
        unprojectedQueueQ dec (k₀ + t) i - unprojectedQueueQ dec k₀ i := fun t ↦ by
    induction t with
    | zero => simp
    | succ t iht => rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), iht]; ring
  have hsum : (∑ k ∈ Finset.Ico k₀ (k₀ + m), vecPen (dec k) i) ≤
      unprojectedQueueQ dec (k₀ + m) i - unprojectedQueueQ dec k₀ i :=
    (Finset.sum_le_sum fun k hk ↦
      vecPen_le_unprojectedQueueQ_succ_sub dec (le_trans hk₀ (Finset.mem_Ico.mp hk).1) i).trans_eq
      (htel m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [windowAvg_def, smul_eq_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)

end

end Papers.arxiv_2401_07170
