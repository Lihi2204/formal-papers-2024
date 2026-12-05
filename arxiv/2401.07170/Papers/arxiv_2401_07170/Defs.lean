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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Core Carriers and Stochastic Renewal Optimization Definitions (`arXiv:2401.07170v1`)

This module defines the mathematical carriers, boundedness and i.i.d. stochastic assumptions,
history filtrations, expectation set $\Gamma$, and stochastic and deterministic renewal
optimization problems of Michael J. Neely, *"Adaptive Optimization for Stochastic Renewal
Systems"* (`arXiv:2401.07170v1`, compiled from `adaptive-renewals-v11.tex`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2401_07170.vecDur`, `Papers.arxiv_2401_07170.vecRew`,
  `Papers.arxiv_2401_07170.vecPen`, `Papers.arxiv_2401_07170.mkDecisionVec`: duration, reward,
  and penalty projections and constructor on `EuclideanSpace ℝ (Fin (n + 2))`.
* `Papers.arxiv_2401_07170.TaskMatrix`, `Papers.arxiv_2401_07170.rowSet`: variable-size
  $M[k] \times (n + 2)$ task parameter matrices with rows $(T_r[k], R_r[k], Y_r[k]) \in
  \mathbb{R}^{n+2}$.
* `Papers.arxiv_2401_07170.qualityPenalty`, `Papers.arxiv_2401_07170.powerPenalty`,
  `Papers.arxiv_2401_07170.shiftedReward`: penalty and nonnegative-reward transformations from
  Sections I-A and II-A (`\eqref{eq:Y1}`–`\eqref{eq:Y2}`).
* `Papers.arxiv_2401_07170.IsBoundConstants`, `Papers.arxiv_2401_07170.IsBoundedTaskRow`,
  `Papers.arxiv_2401_07170.IsBoundedTaskMatrix`, `Papers.arxiv_2401_07170.IsBoundedTaskSeq`,
  `Papers.arxiv_2401_07170.IsIIDRenewalSeq`: boundedness `\eqref{eq:bound1}`–`\eqref{eq:bound4}`
  and i.i.d. stochastic renewal assumptions.
* `Papers.arxiv_2401_07170.historyMeasurableSpace`, `Papers.arxiv_2401_07170.historyFiltration`,
  `Papers.arxiv_2401_07170.causalHistoryMeasurableSpace`,
  `Papers.arxiv_2401_07170.causalHistoryFiltration`: history $\sigma$-algebras $H[k]$ and
  $\sigma(U, H[k])$.
* `Papers.arxiv_2401_07170.expectationSet`, `Papers.arxiv_2401_07170.IsStochFeasible`,
  `Papers.arxiv_2401_07170.IsEpsApproxWithConvTime`, `Papers.arxiv_2401_07170.IsDetFeasible`,
  `Papers.arxiv_2401_07170.IsDetOptimal`, `Papers.arxiv_2401_07170.SlaterCondition`:
  expectation region $\Gamma$, optimization problems `\eqref{eq:p1}`–`\eqref{eq:p3}` and
  `\eqref{eq:det1}`–`\eqref{eq:det3}`, and Slater condition `\eqref{eq:Slater}`.

## Source correspondence

* Sections I–II of `adaptive-renewals-v11.tex` (`arXiv:2401.07170v1`), equations
  `\eqref{eq:row-form}`–`\eqref{eq:Slater}`.

## Formalization Notes

In `\eqref{eq:converge1}` (Section I-B, line 186), the maximization optimality-gap criterion is
printed as $\mathbb{E}[\overline{R}[m]] / \mathbb{E}[\overline{T}[m]] \le \theta^* + \varepsilon$
rather than the lower bound $\ge \theta^* - \varepsilon$ proved in `\eqref{eq:reward}` and Section
IV-C; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_07170

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

noncomputable section

/-! ### Decision vectors in $\mathbb{R}^{n+2}$ and variable-row task matrices -/

/-- Duration component $T$ (coordinate $0$) of a task vector in $\mathbb{R}^{n+2}$. -/
def vecDur {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  w ⟨0, by omega⟩

/-- Reward component $R$ (coordinate $1$) of a task vector in $\mathbb{R}^{n+2}$. -/
def vecRew {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  w ⟨1, by omega⟩

/-- Penalty vector $Y \in \mathbb{R}^n$ (coordinates $2, \ldots, n + 1$) of a task vector in
$\mathbb{R}^{n+2}$. -/
def vecPen {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 2))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ w ⟨i.1 + 2, by omega⟩

/-- Construct a task vector $(t, r, y) \in \mathbb{R}^{n+2}$ from duration $t$, reward $r$, and
penalty vector $y \in \mathbb{R}^n$ (`\eqref{eq:row-form}`). -/
def mkDecisionVec {n : ℕ} (t r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 fun j : Fin (n + 2) ↦
    if h0 : j.1 = 0 then t
    else if h1 : j.1 = 1 then r
    else y ⟨j.1 - 2, by omega⟩

theorem vecDur_def {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 2))) :
    vecDur w = w ⟨0, by omega⟩ := by rfl

theorem vecRew_def {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 2))) :
    vecRew w = w ⟨1, by omega⟩ := by rfl

theorem vecPen_def {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 2))) :
    vecPen w = WithLp.toLp 2 fun i : Fin n ↦ w ⟨i.1 + 2, by omega⟩ := by rfl

@[simp]
theorem vecPen_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin n) :
    vecPen w i = w ⟨i.1 + 2, by omega⟩ := by rfl

@[simp]
theorem vecDur_mkDecisionVec {n : ℕ} (t r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    vecDur (mkDecisionVec t r y) = t := by
  simp [vecDur, mkDecisionVec]

@[simp]
theorem vecRew_mkDecisionVec {n : ℕ} (t r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    vecRew (mkDecisionVec t r y) = r := by
  simp [vecRew, mkDecisionVec]

@[simp]
theorem vecPen_mkDecisionVec {n : ℕ} (t r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    vecPen (mkDecisionVec t r y) = y := by
  ext i
  simp [vecPen, mkDecisionVec]

@[simp]
theorem mkDecisionVec_eta {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 2))) :
    mkDecisionVec (vecDur w) (vecRew w) (vecPen w) = w := by
  ext ⟨j, hj⟩
  rcases j with _ | _ | j
  · simp [mkDecisionVec, vecDur]
  · simp [mkDecisionVec, vecRew]
  · simp [mkDecisionVec, vecPen]

@[simp]
theorem vecDur_zero {n : ℕ} : vecDur (0 : EuclideanSpace ℝ (Fin (n + 2))) = 0 := by rfl

@[simp]
theorem vecRew_zero {n : ℕ} : vecRew (0 : EuclideanSpace ℝ (Fin (n + 2))) = 0 := by rfl

@[simp]
theorem vecPen_zero {n : ℕ} : vecPen (0 : EuclideanSpace ℝ (Fin (n + 2))) = 0 := by
  ext i; rfl

@[simp]
theorem vecDur_add {n : ℕ} (u w : EuclideanSpace ℝ (Fin (n + 2))) :
    vecDur (u + w) = vecDur u + vecDur w := by rfl

@[simp]
theorem vecRew_add {n : ℕ} (u w : EuclideanSpace ℝ (Fin (n + 2))) :
    vecRew (u + w) = vecRew u + vecRew w := by rfl

@[simp]
theorem vecPen_add {n : ℕ} (u w : EuclideanSpace ℝ (Fin (n + 2))) :
    vecPen (u + w) = vecPen u + vecPen w := by
  ext i; rfl

@[simp]
theorem vecDur_sub {n : ℕ} (u w : EuclideanSpace ℝ (Fin (n + 2))) :
    vecDur (u - w) = vecDur u - vecDur w := by rfl

@[simp]
theorem vecRew_sub {n : ℕ} (u w : EuclideanSpace ℝ (Fin (n + 2))) :
    vecRew (u - w) = vecRew u - vecRew w := by rfl

@[simp]
theorem vecPen_sub {n : ℕ} (u w : EuclideanSpace ℝ (Fin (n + 2))) :
    vecPen (u - w) = vecPen u - vecPen w := by
  ext i; rfl

@[simp]
theorem vecDur_smul {n : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin (n + 2))) :
    vecDur (c • w) = c * vecDur w := by rfl

@[simp]
theorem vecRew_smul {n : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin (n + 2))) :
    vecRew (c • w) = c * vecRew w := by rfl

@[simp]
theorem vecPen_smul {n : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin (n + 2))) :
    vecPen (c • w) = c • vecPen w := by
  ext i; rfl

/-- Continuous linear map extracting the duration component $T$. -/
def vecDurCLM (n : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ :=
  EuclideanSpace.proj ⟨0, by omega⟩

/-- Continuous linear map extracting the reward component $R$. -/
def vecRewCLM (n : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ :=
  EuclideanSpace.proj ⟨1, by omega⟩

/-- Continuous linear map extracting the penalty vector $Y \in \mathbb{R}^n$. -/
def vecPenCLM (n : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := vecPen
      map_add' := vecPen_add
      map_smul' := vecPen_smul }

@[simp]
theorem vecDurCLM_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 2))) :
    vecDurCLM n w = vecDur w := by rfl

@[simp]
theorem vecRewCLM_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 2))) :
    vecRewCLM n w = vecRew w := by rfl

@[simp]
theorem vecPenCLM_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 2))) :
    vecPenCLM n w = vecPen w := by rfl

theorem continuous_vecDur {n : ℕ} :
    Continuous (vecDur : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) :=
  (vecDurCLM n).continuous

theorem continuous_vecRew {n : ℕ} :
    Continuous (vecRew : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) :=
  (vecRewCLM n).continuous

theorem continuous_vecPen {n : ℕ} :
    Continuous (vecPen : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin n)) :=
  (vecPenCLM n).continuous

theorem measurable_vecDur {n : ℕ} :
    Measurable (vecDur : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) :=
  continuous_vecDur.measurable

theorem measurable_vecRew {n : ℕ} :
    Measurable (vecRew : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) :=
  continuous_vecRew.measurable

theorem measurable_vecPen {n : ℕ} :
    Measurable (vecPen : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin n)) :=
  continuous_vecPen.measurable

/-- Squared Euclidean norm decomposition $\|(T, R, Y)\|^2 = T^2 + R^2 + \|Y\|^2$. -/
theorem norm_sq_eq_dur_rew_pen {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖w‖ ^ 2 = (vecDur w) ^ 2 + (vecRew w) ^ 2 + ‖vecPen w‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hd : w.ofLp 0 = vecDur w := rfl
  have hr : w.ofLp (Fin.succ 0) = vecRew w := rfl
  have hp : (∑ i : Fin n, w.ofLp i.succ.succ ^ 2) = ∑ i : Fin n, (vecPen w).ofLp i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi : i.succ.succ = (⟨i.1 + 2, by omega⟩ : Fin (n + 2)) := by ext; simp [add_assoc]
      rw [hi]; rfl
  rw [hd, hr, hp]
  ring

/-- A task parameter matrix $A[k]$ of size $M[k] \times (n + 2)$ with positive integer row count
$M[k] \ge 1$ and rows in $\mathbb{R}^{n+2}$ (`\eqref{eq:row-form}`). -/
abbrev TaskMatrix (n : ℕ) : Type :=
  Σ M : {M : ℕ // 0 < M}, Fin M.1 → EuclideanSpace ℝ (Fin (n + 2))

/-- Set of rows $\mathrm{Row}(A[k]) \subseteq \mathbb{R}^{n+2}$ of a task matrix $A[k]$. -/
def rowSet {n : ℕ} (M : TaskMatrix n) : Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  Set.range M.2

@[simp]
theorem mem_rowSet_iff {n : ℕ} (M : TaskMatrix n) (w : EuclideanSpace ℝ (Fin (n + 2))) :
    w ∈ rowSet M ↔ ∃ r : Fin M.1.1, M.2 r = w := by rfl

theorem rowSet_nonempty {n : ℕ} (M : TaskMatrix n) : (rowSet M).Nonempty :=
  ⟨M.2 ⟨0, M.1.2⟩, ⟨0, M.1.2⟩, rfl⟩

/-- Number of rows $M[k] \ge 1$ of a task matrix. -/
def numRows {n : ℕ} (M : TaskMatrix n) : ℕ := M.1.1

@[simp]
theorem numRows_def {n : ℕ} (M : TaskMatrix n) : numRows M = M.1.1 := by rfl

theorem numRows_pos {n : ℕ} (M : TaskMatrix n) : 0 < numRows M := M.1.2

/-- Totalized row lookup returning row $r$ for $r < M[k]$ and $0$ otherwise. -/
def rowAt {n : ℕ} (M : TaskMatrix n) (r : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) :=
  if hr : r < M.1.1 then M.2 ⟨r, hr⟩ else 0

@[simp]
theorem rowAt_fin {n : ℕ} (M : TaskMatrix n) (r : Fin M.1.1) :
    rowAt M r.1 = M.2 r := by
  simp [rowAt, r.2]

theorem rowAt_of_lt {n : ℕ} (M : TaskMatrix n) {r : ℕ} (hr : r < numRows M) :
    rowAt M r = M.2 ⟨r, numRows_def M ▸ hr⟩ := by
  have hr' : r < M.1.1 := numRows_def M ▸ hr
  simp [rowAt, hr']

/-- A map out of `TaskMatrix n` is measurable whenever each fixed-row-count slice is measurable. -/
theorem measurable_from_taskMatrix {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f : TaskMatrix n → α}
    (hf : ∀ m : {M : ℕ // 0 < M}, Measurable fun rows ↦ f ⟨m, rows⟩) :
    Measurable f := fun _ hs ↦
  MeasurableSpace.measurableSet_iInf.mpr fun m ↦ hf m hs

theorem measurable_numRows {n : ℕ} : Measurable (numRows (n := n)) :=
  measurable_from_taskMatrix fun _ ↦ by
    dsimp [numRows]
    exact measurable_const

theorem measurable_rowAt {n : ℕ} (r : ℕ) : Measurable fun M : TaskMatrix n ↦ rowAt M r :=
  measurable_from_taskMatrix fun m ↦ by
    by_cases hr : r < m.1
    · have h : (fun rows : Fin m.1 → EuclideanSpace ℝ (Fin (n + 2)) ↦ rowAt ⟨m, rows⟩ r) =
          fun rows ↦ rows ⟨r, hr⟩ := by
        ext rows
        simp [rowAt, hr]
      rw [h]
      exact (continuous_apply (⟨r, hr⟩ : Fin m.1)).measurable
    · simp [rowAt, hr]

/-! ### Empirical averages and penalty / reward transformations (Sections I-A, II-A) -/

/-- Empirical window average $\overline{X}[k_0; m] = \frac{1}{m} \sum_{k=k_0}^{k_0+m-1} X[k]$
over $m$ consecutive tasks starting at task $k_0$ (Section IV-B). -/
def windowAvg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : ℕ → E) (k₀ m : ℕ) : E :=
  ((m : ℝ)⁻¹) • ∑ k ∈ Finset.Ico k₀ (k₀ + m), X k

theorem windowAvg_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : ℕ → E) (k₀ m : ℕ) :
    windowAvg X k₀ m = ((m : ℝ)⁻¹) • ∑ k ∈ Finset.Ico k₀ (k₀ + m), X k := by rfl

/-- Empirical prefix average $\overline{X}[m] = \frac{1}{m} \sum_{k=1}^m X[k]$ over the first $m$
tasks (Section I-A). -/
def prefixAvg {E : Type*} [AddCommMonoid E] [Module ℝ E] (X : ℕ → E) (m : ℕ) : E :=
  windowAvg X 1 m

theorem prefixAvg_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (X : ℕ → E) (m : ℕ) :
    prefixAvg X m = ((m : ℝ)⁻¹) • ∑ k ∈ Finset.Ico 1 (1 + m), X k := by rfl

theorem prefixAvg_eq_windowAvg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : ℕ → E) (m : ℕ) :
    prefixAvg X m = windowAvg X 1 m := by rfl

/-- Per-task quality penalty $Y_1[k] = q_{\mathrm{av}} - \mathrm{Quality}[k]$ (`\eqref{eq:Y1}`). -/
def qualityPenalty (qAv quality : ℝ) : ℝ := qAv - quality

/-- Per-task power penalty $Y_2[k] = \mathrm{Energy}[k] - p_{\mathrm{av}} T[k]$
(`\eqref{eq:Y2}`). -/
def powerPenalty (pAv energy duration : ℝ) : ℝ := energy - pAv * duration

@[simp]
theorem qualityPenalty_apply (qAv quality : ℝ) :
    qualityPenalty qAv quality = qAv - quality := by rfl

@[simp]
theorem powerPenalty_apply (pAv energy duration : ℝ) :
    powerPenalty pAv energy duration = energy - pAv * duration := by rfl

/-- Shifted nonnegative reward $G[k] = R[k] + (r_{\min} / t_{\min}) T[k]$ reducing bounded
rewards $-r_{\min} \le R[k] \le r_{\max}$ to nonnegative rewards (Section II-A). -/
def shiftedReward (rMin tMin t r : ℝ) : ℝ :=
  r + (rMin / tMin) * t

theorem shiftedReward_def (rMin tMin t r : ℝ) :
    shiftedReward rMin tMin t r = r + (rMin / tMin) * t := by rfl

@[simp]
theorem shiftedReward_apply (rMin tMin t r : ℝ) :
    shiftedReward rMin tMin t r = r + (rMin / tMin) * t := by rfl

/-- Nonnegativity and upper bound $0 \le G[k] \le r_{\max} + (r_{\min} / t_{\min}) t_{\max}$
for the shifted reward of Section II-A. -/
theorem shiftedReward_mem_Icc {rMin rMax tMin tMax t r : ℝ}
    (hrMin : 0 < rMin) (htMin : 0 < tMin) (ht : t ∈ Set.Icc tMin tMax)
    (hr : r ∈ Set.Icc (-rMin) rMax) :
    shiftedReward rMin tMin t r ∈ Set.Icc 0 (rMax + (rMin / tMin) * tMax) := by
  rw [shiftedReward_apply]
  have hdiv_pos : 0 < rMin / tMin := div_pos hrMin htMin
  constructor
  · have h1 : rMin ≤ (rMin / tMin) * t := by
      have := mul_le_mul_of_nonneg_left ht.1 hdiv_pos.le
      rwa [div_mul_cancel₀ rMin htMin.ne'] at this
    linarith [hr.1]
  · have h2 : (rMin / tMin) * t ≤ (rMin / tMin) * tMax :=
      mul_le_mul_of_nonneg_left ht.2 hdiv_pos.le
    linarith [hr.2]

/-- Time-average equivalence $\overline{G}[m] / \overline{T}[m] =
\overline{R}[m] / \overline{T}[m] + r_{\min} / t_{\min}$ for positive average duration. -/
theorem windowAvg_shiftedReward_div_eq (rMin tMin : ℝ) (T R : ℕ → ℝ) (k₀ m : ℕ)
    (hT : windowAvg T k₀ m ≠ 0) :
    windowAvg (fun k ↦ shiftedReward rMin tMin (T k) (R k)) k₀ m / windowAvg T k₀ m =
      windowAvg R k₀ m / windowAvg T k₀ m + rMin / tMin := by
  have hlin : windowAvg (fun k ↦ shiftedReward rMin tMin (T k) (R k)) k₀ m =
      windowAvg R k₀ m + (rMin / tMin) * windowAvg T k₀ m := by
    simp only [windowAvg_def, shiftedReward_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  rw [hlin, add_div, mul_div_cancel_right₀ _ hT]

/-! ### Boundedness and stochastic assumptions (Sections II-A, II-B) -/

/-- Standing positivity and nonnegativity conditions on the boundedness constants
$t_{\min}, t_{\max}, r_{\max}, c, y_{i,\min}, y_{i,\max}$ (Section II-A). -/
def IsBoundConstants {n : ℕ} (tMin tMax rMax c : ℝ) (yMin yMax : Fin n → ℝ) : Prop :=
  0 < tMin ∧ tMin ≤ tMax ∧ 0 ≤ rMax ∧ 0 ≤ c ∧ (∀ i, 0 ≤ yMin i) ∧ ∀ i, 0 ≤ yMax i

@[simp]
theorem isBoundConstants_iff {n : ℕ} {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ} :
    IsBoundConstants tMin tMax rMax c yMin yMax ↔
      0 < tMin ∧ tMin ≤ tMax ∧ 0 ≤ rMax ∧ 0 ≤ c ∧ (∀ i, 0 ≤ yMin i) ∧ ∀ i, 0 ≤ yMax i := by
  rfl

/-- Boundedness conditions `\eqref{eq:bound1}`–`\eqref{eq:bound4}` for a task vector
$(T, R, Y) \in \mathbb{R}^{n+2}$. -/
def IsBoundedTaskRow {n : ℕ} (tMin tMax rMax c : ℝ) (yMin yMax : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 2))) : Prop :=
  tMin ≤ vecDur w ∧ vecDur w ≤ tMax ∧
  0 ≤ vecRew w ∧ vecRew w ≤ rMax ∧
  ‖vecPen w‖ ≤ c ∧
  ∀ i : Fin n, -yMin i ≤ vecPen w i ∧ vecPen w i ≤ yMax i

@[simp]
theorem isBoundedTaskRow_iff {n : ℕ} {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ}
    {w : EuclideanSpace ℝ (Fin (n + 2))} :
    IsBoundedTaskRow tMin tMax rMax c yMin yMax w ↔
      tMin ≤ vecDur w ∧ vecDur w ≤ tMax ∧
      0 ≤ vecRew w ∧ vecRew w ≤ rMax ∧
      ‖vecPen w‖ ≤ c ∧
      ∀ i : Fin n, -yMin i ≤ vecPen w i ∧ vecPen w i ≤ yMax i := by rfl

/-- Every row of task matrix $M$ satisfies `\eqref{eq:bound1}`–`\eqref{eq:bound4}`. -/
def IsBoundedTaskMatrix {n : ℕ} (tMin tMax rMax c : ℝ) (yMin yMax : Fin n → ℝ)
    (M : TaskMatrix n) : Prop :=
  ∀ r : Fin M.1.1, IsBoundedTaskRow tMin tMax rMax c yMin yMax (M.2 r)

@[simp]
theorem isBoundedTaskMatrix_iff {n : ℕ} {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ}
    {M : TaskMatrix n} :
    IsBoundedTaskMatrix tMin tMax rMax c yMin yMax M ↔
      ∀ r : Fin M.1.1, IsBoundedTaskRow tMin tMax rMax c yMin yMax (M.2 r) := by rfl

/-- Deterministic sample-path boundedness of a sequence $\{A[k]\}_{k=1}^\infty$ of task matrices
(Section II-A). -/
def IsBoundedTaskSeq {n : ℕ} (tMin tMax rMax c : ℝ) (yMin yMax : Fin n → ℝ)
    (a : ℕ → TaskMatrix n) : Prop :=
  IsBoundConstants tMin tMax rMax c yMin yMax ∧
  ∀ k : ℕ, 1 ≤ k → IsBoundedTaskMatrix tMin tMax rMax c yMin yMax (a k)

@[simp]
theorem isBoundedTaskSeq_iff {n : ℕ} {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ}
    {a : ℕ → TaskMatrix n} :
    IsBoundedTaskSeq tMin tMax rMax c yMin yMax a ↔
      IsBoundConstants tMin tMax rMax c yMin yMax ∧
      ∀ k : ℕ, 1 ≤ k → IsBoundedTaskMatrix tMin tMax rMax c yMin yMax (a k) := by rfl

/-- Norm bound $\|(T, R, Y)\| \le \sqrt{t_{\max}^2 + r_{\max}^2 + c^2}$ for any row satisfying
`\eqref{eq:bound1}`–`\eqref{eq:bound4}`. -/
theorem norm_le_of_isBoundedTaskRow {n : ℕ} {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ}
    {w : EuclideanSpace ℝ (Fin (n + 2))}
    (hc : IsBoundConstants tMin tMax rMax c yMin yMax)
    (hw : IsBoundedTaskRow tMin tMax rMax c yMin yMax w) :
    ‖w‖ ≤ Real.sqrt (tMax ^ 2 + rMax ^ 2 + c ^ 2) := by
  rcases hc with ⟨htMin, _, _, hc0, _, _⟩
  rcases hw with ⟨hd1, hd2, hr1, hr2, hp, _⟩
  rw [← Real.sqrt_sq (norm_nonneg w), norm_sq_eq_dur_rew_pen]
  refine Real.sqrt_le_sqrt ?_
  have h1 : (vecDur w) ^ 2 ≤ tMax ^ 2 :=
    sq_le_sq' (by linarith) hd2
  have h2 : (vecRew w) ^ 2 ≤ rMax ^ 2 :=
    sq_le_sq' (by linarith) hr2
  have h3 : ‖vecPen w‖ ^ 2 ≤ c ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (vecPen w)]) hp
  linarith

/-- Full stochastic renewal assumptions of Sections II-A and II-B: boundedness constants, i.i.d.
random matrices $\{A[k]\}_{k=1}^\infty$ surely satisfying `\eqref{eq:bound1}`–`\eqref{eq:bound4}`,
and an independent random variable $U \sim \mathrm{Unif}[0, 1]$. -/
def IsIIDRenewalSeq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (tMin tMax rMax c : ℝ) (yMin yMax : Fin n → ℝ)
    (A : ℕ → Ω → TaskMatrix n) (U : Ω → ℝ) : Prop :=
  IsBoundConstants tMin tMax rMax c yMin yMax ∧
  (∀ k : ℕ, 1 ≤ k → Measurable (A k)) ∧
  iIndepFun (fun j : ℕ ↦ A (j + 1)) P ∧
  (∀ j : ℕ, IdentDistrib (A (j + 1)) (A 1) P P) ∧
  (∀ k : ℕ, 1 ≤ k → ∀ ω : Ω, IsBoundedTaskMatrix tMin tMax rMax c yMin yMax (A k ω)) ∧
  Measurable U ∧
  MeasureTheory.pdf.IsUniform U (Set.Icc (0 : ℝ) 1) P volume ∧
  IndepFun U (fun ω : Ω ↦ fun j : ℕ ↦ A (j + 1) ω) P

@[simp]
theorem isIIDRenewalSeq_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ} :
    IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U ↔
      IsBoundConstants tMin tMax rMax c yMin yMax ∧
      (∀ k : ℕ, 1 ≤ k → Measurable (A k)) ∧
      iIndepFun (fun j : ℕ ↦ A (j + 1)) P ∧
      (∀ j : ℕ, IdentDistrib (A (j + 1)) (A 1) P P) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ ω : Ω, IsBoundedTaskMatrix tMin tMax rMax c yMin yMax (A k ω)) ∧
      Measurable U ∧
      MeasureTheory.pdf.IsUniform U (Set.Icc (0 : ℝ) 1) P volume ∧
      IndepFun U (fun ω : Ω ↦ fun j : ℕ ↦ A (j + 1) ω) P := by rfl

theorem IsIIDRenewalSeq.isBoundedTaskSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ}
    (h : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U) (ω : Ω) :
    IsBoundedTaskSeq tMin tMax rMax c yMin yMax (fun k ↦ A k ω) :=
  ⟨h.1, fun k hk ↦ h.2.2.2.2.1 k hk ω⟩

/-! ### History $\sigma$-algebras, filtrations, decision vectors, and optimization problems -/

/-- History $\sigma$-algebra $H[k] = \sigma(A[1], \ldots, A[k-1])$ up to task $k$, equal to the
trivial $\sigma$-algebra $\bot$ at $k = 1$ (Section II-C). -/
@[instance_reducible]
def historyMeasurableSpace {Ω : Type*} {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ Finset.Ico 1 k, MeasurableSpace.comap (A j) inferInstance

theorem historyMeasurableSpace_def {Ω : Type*} {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (k : ℕ) :
    historyMeasurableSpace A k =
      ⨆ j ∈ Finset.Ico 1 k, MeasurableSpace.comap (A j) inferInstance := by rfl

@[simp]
theorem historyMeasurableSpace_zero {Ω : Type*} {n : ℕ} (A : ℕ → Ω → TaskMatrix n) :
    historyMeasurableSpace A 0 = ⊥ := by
  simp [historyMeasurableSpace]

@[simp]
theorem historyMeasurableSpace_one {Ω : Type*} {n : ℕ} (A : ℕ → Ω → TaskMatrix n) :
    historyMeasurableSpace A 1 = ⊥ := by
  simp [historyMeasurableSpace]

theorem historyMeasurableSpace_mono {Ω : Type*} {n : ℕ} (A : ℕ → Ω → TaskMatrix n)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    historyMeasurableSpace A k₁ ≤ historyMeasurableSpace A k₂ :=
  biSup_mono (Finset.Ico_subset_Ico_right h)

theorem historyMeasurableSpace_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    {A : ℕ → Ω → TaskMatrix n} (hA : ∀ k : ℕ, 1 ≤ k → Measurable (A k)) (k : ℕ) :
    historyMeasurableSpace A k ≤ mΩ := by
  refine iSup₂_le fun j hj ↦ ?_
  exact (hA j (Finset.mem_Ico.mp hj).1).comap_le

theorem measurable_of_mem_history {Ω : Type*} {n : ℕ} (A : ℕ → Ω → TaskMatrix n)
    {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    Measurable[historyMeasurableSpace A k] (A j) :=
  Measurable.of_comap_le (le_iSup₂_of_le j (Finset.mem_Ico.mpr ⟨hj1, hjk⟩) le_rfl)

/-- Natural filtration $\mathcal{F}_m = H[m+1] = \sigma(A[1], \ldots, A[m])$ indexed by
$m \in \mathbb{N}$. -/
def historyFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (hA : ∀ k : ℕ, 1 ≤ k → Measurable (A k)) :
    Filtration ℕ mΩ where
  seq m := historyMeasurableSpace A (m + 1)
  mono' _ _ h := historyMeasurableSpace_mono A (Nat.add_le_add_right h 1)
  le' m := historyMeasurableSpace_le hA (m + 1)

@[simp]
theorem historyFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (hA : ∀ k : ℕ, 1 ≤ k → Measurable (A k)) (m : ℕ) :
    historyFiltration A hA m = historyMeasurableSpace A (m + 1) := by rfl

/-- Augmented $\sigma$-algebra $\sigma(U, H[k]) = \sigma(U, A[1], \ldots, A[k-1])$ used for
causal randomized policies in Lemma 1(b) and the Appendix. -/
@[instance_reducible]
def causalHistoryMeasurableSpace {Ω : Type*} {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (U : Ω → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap U inferInstance ⊔ historyMeasurableSpace A k

theorem causalHistoryMeasurableSpace_def {Ω : Type*} {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (U : Ω → ℝ) (k : ℕ) :
    causalHistoryMeasurableSpace A U k =
      MeasurableSpace.comap U inferInstance ⊔ historyMeasurableSpace A k := by rfl

theorem historyMeasurableSpace_le_causal {Ω : Type*} {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (U : Ω → ℝ) (k : ℕ) :
    historyMeasurableSpace A k ≤ causalHistoryMeasurableSpace A U k :=
  le_sup_right

theorem measurable_U_causalHistory {Ω : Type*} {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (U : Ω → ℝ) (k : ℕ) :
    @Measurable Ω ℝ (causalHistoryMeasurableSpace A U k) inferInstance U :=
  (Measurable.of_comap_le le_rfl).mono le_sup_left le_rfl

theorem causalHistoryMeasurableSpace_mono {Ω : Type*} {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (U : Ω → ℝ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    causalHistoryMeasurableSpace A U k₁ ≤ causalHistoryMeasurableSpace A U k₂ :=
  sup_le_sup_left (historyMeasurableSpace_mono A h) _

theorem causalHistoryMeasurableSpace_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ}
    (hA : ∀ k : ℕ, 1 ≤ k → Measurable (A k)) (hU : Measurable U) (k : ℕ) :
    causalHistoryMeasurableSpace A U k ≤ mΩ :=
  sup_le hU.comap_le (historyMeasurableSpace_le hA k)

/-- Augmented filtration $\mathcal{F}^U_m = \sigma(U, H[m+1]) = \sigma(U, A[1], \ldots, A[m])$. -/
def causalHistoryFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (U : Ω → ℝ)
    (hA : ∀ k : ℕ, 1 ≤ k → Measurable (A k)) (hU : Measurable U) :
    Filtration ℕ mΩ where
  seq m := causalHistoryMeasurableSpace A U (m + 1)
  mono' _ _ h := causalHistoryMeasurableSpace_mono A U (Nat.add_le_add_right h 1)
  le' m := causalHistoryMeasurableSpace_le hA hU (m + 1)

@[simp]
theorem causalHistoryFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (U : Ω → ℝ)
    (hA : ∀ k : ℕ, 1 ≤ k → Measurable (A k)) (hU : Measurable U) (m : ℕ) :
    causalHistoryFiltration A U hA hU m = causalHistoryMeasurableSpace A U (m + 1) := by rfl

/-- A random vector $V : \Omega \to \mathbb{R}^{n+2}$ is a decision vector for task $k$ if it is
measurable and surely selects a row of $A[k]$ (`(T[k], R[k], Y[k]) ∈ Row(A[k])`, Section II-C). -/
def IsDecisionVec {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (k : ℕ) (V : Ω → EuclideanSpace ℝ (Fin (n + 2))) : Prop :=
  Measurable V ∧ ∀ ω : Ω, V ω ∈ rowSet (A k ω)

@[simp]
theorem isDecisionVec_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : ℕ → Ω → TaskMatrix n} {k : ℕ} {V : Ω → EuclideanSpace ℝ (Fin (n + 2))} :
    IsDecisionVec A k V ↔ Measurable V ∧ ∀ ω : Ω, V ω ∈ rowSet (A k ω) := by rfl

/-- A sequence of decision vectors $\{V[k]\}_{k=1}^\infty$ comes from a causal decision policy if
for each $k \ge 1$, $V[k] \in \mathrm{Row}(A[k])$ is measurable with respect to
$\sigma(U, A[1], \ldots, A[k])$ (Lemma 1(b)). -/
def IsCausalDecisionPolicy {Ω : Type*} {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (U : Ω → ℝ)
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2))) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    @Measurable Ω (EuclideanSpace ℝ (Fin (n + 2)))
      (causalHistoryMeasurableSpace A U (k + 1)) inferInstance (V k) ∧
    ∀ ω : Ω, V k ω ∈ rowSet (A k ω)

@[simp]
theorem isCausalDecisionPolicy_iff {Ω : Type*} {n : ℕ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ}
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2))} :
    IsCausalDecisionPolicy A U V ↔
      ∀ k : ℕ, 1 ≤ k →
        @Measurable Ω (EuclideanSpace ℝ (Fin (n + 2)))
          (causalHistoryMeasurableSpace A U (k + 1)) inferInstance (V k) ∧
        ∀ ω : Ω, V k ω ∈ rowSet (A k ω) := by rfl

/-- Expectation set $\Gamma \subseteq \mathbb{R}^{n+2}$ of all expected decision vectors
$\mathbb{E}[(T[1], R[1], Y[1])]$ (Section II-C). -/
def expectationSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) : Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  { v | ∃ V : Ω → EuclideanSpace ℝ (Fin (n + 2)), IsDecisionVec A 1 V ∧ (∫ ω, V ω ∂P) = v }

@[simp]
theorem mem_expectationSet_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {A : ℕ → Ω → TaskMatrix n} {v : EuclideanSpace ℝ (Fin (n + 2))} :
    v ∈ expectationSet P A ↔
      ∃ V : Ω → EuclideanSpace ℝ (Fin (n + 2)), IsDecisionVec A 1 V ∧ (∫ ω, V ω ∂P) = v := by
  rfl

/-- Feasibility of a decision sequence for the stochastic renewal optimization problem
`\eqref{eq:p1}`–`\eqref{eq:p3}` (Section I-B). -/
def IsStochFeasible {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2))) : Prop :=
  (∀ k : ℕ, 1 ≤ k → IsDecisionVec A k (V k)) ∧
  ∀ i : Fin n,
    Filter.limsup (fun m : ℕ ↦ ∫ ω, prefixAvg (fun k ↦ vecPen (V k ω) i) m ∂P) atTop ≤ 0

@[simp]
theorem isStochFeasible_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {A : ℕ → Ω → TaskMatrix n} {V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2))} :
    IsStochFeasible P A V ↔
      (∀ k : ℕ, 1 ≤ k → IsDecisionVec A k (V k)) ∧
      ∀ i : Fin n,
        Filter.limsup (fun m : ℕ ↦ ∫ ω, prefixAvg (fun k ↦ vecPen (V k ω) i) m ∂P) atTop ≤ 0 := by
  rfl

/-- An $\varepsilon$-approximation policy with convergence time $d$ for the maximization problem
`\eqref{eq:p1}`–`\eqref{eq:p3}` (`\eqref{eq:converge1}`–`\eqref{eq:converge2}` with the repaired
maximization lower bound $\ge \theta^* - \varepsilon$). -/
def IsEpsApproxWithConvTime {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (A : ℕ → Ω → TaskMatrix n) (V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2)))
    (θStar ε : ℝ) (d : ℕ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → IsDecisionVec A k (V k)) ∧
  (∀ m : ℕ, d ≤ m →
    θStar - ε ≤
      (∫ ω, prefixAvg (fun k ↦ vecRew (V k ω)) m ∂P) /
      (∫ ω, prefixAvg (fun k ↦ vecDur (V k ω)) m ∂P)) ∧
  ∀ i : Fin n, ∀ m : ℕ, d ≤ m →
    (∫ ω, prefixAvg (fun k ↦ vecPen (V k ω) i) m ∂P) ≤ ε

@[simp]
theorem isEpsApproxWithConvTime_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {A : ℕ → Ω → TaskMatrix n} {V : ℕ → Ω → EuclideanSpace ℝ (Fin (n + 2))}
    {θStar ε : ℝ} {d : ℕ} :
    IsEpsApproxWithConvTime P A V θStar ε d ↔
      (∀ k : ℕ, 1 ≤ k → IsDecisionVec A k (V k)) ∧
      (∀ m : ℕ, d ≤ m →
        θStar - ε ≤
          (∫ ω, prefixAvg (fun k ↦ vecRew (V k ω)) m ∂P) /
          (∫ ω, prefixAvg (fun k ↦ vecDur (V k ω)) m ∂P)) ∧
      ∀ i : Fin n, ∀ m : ℕ, d ≤ m →
        (∫ ω, prefixAvg (fun k ↦ vecPen (V k ω) i) m ∂P) ≤ ε := by rfl

/-- Feasibility of $(t, r, y) \in \mathbb{R}^{n+2}$ for the deterministic problem
`\eqref{eq:det1}`–`\eqref{eq:det3}` (Section II-D). -/
def IsDetFeasible {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin (n + 2))))
    (w : EuclideanSpace ℝ (Fin (n + 2))) : Prop :=
  w ∈ closure Γ ∧ ∀ i : Fin n, vecPen w i ≤ 0

@[simp]
theorem isDetFeasible_iff {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    {w : EuclideanSpace ℝ (Fin (n + 2))} :
    IsDetFeasible Γ w ↔ w ∈ closure Γ ∧ ∀ i : Fin n, vecPen w i ≤ 0 := by rfl

/-- Optimality of $w^* = (t^*, r^*, y^*)$ for the deterministic problem
`\eqref{eq:det1}`–`\eqref{eq:det3}` (Section II-D). -/
def IsDetOptimal {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin (n + 2))))
    (wStar : EuclideanSpace ℝ (Fin (n + 2))) : Prop :=
  IsDetFeasible Γ wStar ∧
  ∀ w : EuclideanSpace ℝ (Fin (n + 2)), IsDetFeasible Γ w →
    vecRew w / vecDur w ≤ vecRew wStar / vecDur wStar

@[simp]
theorem isDetOptimal_iff {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} :
    IsDetOptimal Γ wStar ↔
      IsDetFeasible Γ wStar ∧
      ∀ w : EuclideanSpace ℝ (Fin (n + 2)), IsDetFeasible Γ w →
        vecRew w / vecDur w ≤ vecRew wStar / vecDur wStar := by rfl

/-- Slater condition `\eqref{eq:Slater}` (Section II-D): $s > 0$,
$w^s = (t^s, r^s, y^s) \in \overline{\Gamma}$, and $y_i^s \le -s$ for all
$i \in \{1, \ldots, n\}$. -/
def SlaterCondition {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin (n + 2))))
    (s : ℝ) (wSlater : EuclideanSpace ℝ (Fin (n + 2))) : Prop :=
  0 < s ∧ wSlater ∈ closure Γ ∧ ∀ i : Fin n, vecPen wSlater i ≤ -s

@[simp]
theorem slaterCondition_iff {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    {s : ℝ} {wSlater : EuclideanSpace ℝ (Fin (n + 2))} :
    SlaterCondition Γ s wSlater ↔
      0 < s ∧ wSlater ∈ closure Γ ∧ ∀ i : Fin n, vecPen wSlater i ≤ -s := by rfl

end

end Papers.arxiv_2401_07170
