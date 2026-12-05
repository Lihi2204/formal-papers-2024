module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Garg, Albert S. Berahas, Michał
   Dereziński, "Second-order Information Promotes Mini-Batch Robustness in Variance-Reduced
   Gradients", arXiv:2404.14758, https://arxiv.org/abs/2404.14758. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14758.Submartingale
public import Papers.arxiv_2404_14758.StoppingTimes

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Clamped Log-Error Supermartingale Setup on `epochFiltration` (`arxiv-2404.14758`)

Constructs the deterministic-time supermartingale `logErrorProcess` (Lemma 9,
`\ref{submartingale_setup}` of `arXiv:2404.14758`) gated on the `epochFiltration`-predictable event
`L_i ≤ k < T_i` with ratio clamping and drift compensation `stepDrift`:

1. `stepCondMean`, `clampedRatio`, `stepDrift`, `stepActive`, `logStepInc`, `logErrorProcess`:
   exact clamped log-ratio supermartingale on `(epochFiltration n b tMax, epochMeasure n b tMax)`.
2. `supermartingale_logErrorProcess`: `MeasureTheory.Supermartingale` property proved via an
   elementary `Real.log_le_sub_one_of_pos` Jensen argument on the finite probability space
   `Batch n b` using `lemma8_high_prob`.
3. `predictableQuadVariation_logErrorProcess_le`: uniform deterministic bound
   `predictableQuadVariation ≤ 11 / (40 * L)` from `lemma7_quadratic_bound` and `stepDrift`.
4. `logErrorProcess_telescoping`: exact pathwise telescoping lower bound relating
   `logErrorProcess` at `m ∈ [L_i, T_i]` to `Real.log (‖Δ_m‖_H / ‖Δ_{L_i}‖_H)` on good
   gradient-noise trajectories.
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2404_14758

section ClampedSupermartingale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

/-- One-step conditional expectation of `‖svrnStep - xStar‖_H` given the current point `x`. -/
noncomputable def stepCondMean (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) (b : ℕ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∫ β0 : Batch n b, P.localNorm xStar (svrnStep P Hhat eta xtilde β0 x - xStar)
    ∂(uniformBatch n b)

/-- Definitional unfolding of `stepCondMean`. -/
theorem stepCondMean_def (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) (b : ℕ)
    (x : EuclideanSpace ℝ ι) :
    stepCondMean P xStar Hhat eta xtilde b x =
      ∫ β0 : Batch n b, P.localNorm xStar (svrnStep P Hhat eta xtilde β0 x - xStar)
        ∂(uniformBatch n b) := rfl

/-- Nonnegativity of `stepCondMean`. -/
lemma stepCondMean_nonneg (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) (b : ℕ)
    (x : EuclideanSpace ℝ ι) :
    0 ≤ stepCondMean P xStar Hhat eta xtilde b x :=
  integral_nonneg fun _ ↦ Optimization.hessianLocalNorm_nonneg P.obj xStar _

private lemma continuous_localNorm_svrnStep (P : FiniteSumProblem ι n)
    (xStar : EuclideanSpace ℝ ι) (Hhat : Matrix ι ι ℝ) (eta : ℝ)
    (xtilde : EuclideanSpace ℝ ι) {b : ℕ} (β0 : Batch n b) :
    Continuous (fun x : EuclideanSpace ℝ ι ↦
      P.localNorm xStar (svrnStep P Hhat eta xtilde β0 x - xStar)) :=
  (continuous_localNorm_sub P xStar).comp (continuous_svrnStep P Hhat eta xtilde β0)

/-- Continuity of `stepCondMean` as a function of the current iterate. -/
lemma continuous_stepCondMean (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) (b : ℕ) :
    Continuous (stepCondMean P xStar Hhat eta xtilde b) := by
  have hrew : stepCondMean P xStar Hhat eta xtilde b = fun x ↦
      ∑ β0 : Batch n b, (uniformBatch n b).real {β0} *
        P.localNorm xStar (svrnStep P Hhat eta xtilde β0 x - xStar) := by
    ext x
    rw [stepCondMean_def, MeasureTheory.integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun β0 _ ↦ ?_
    rw [smul_eq_mul]
  rw [hrew]
  refine continuous_finsetSum Finset.univ fun β0 _ ↦ continuous_const.mul ?_
  exact continuous_localNorm_svrnStep P xStar Hhat eta xtilde β0

/-- Clamped ratio $\min(1+s, \max((1+s)^{-1}, x / E))$. -/
noncomputable def clampedRatio (s E x : ℝ) : ℝ :=
  max ((1 + s)⁻¹) (min (1 + s) (x / E))

/-- Lower clamping bound `(1 + s)⁻¹ ≤ clampedRatio s E x`. -/
lemma clampedRatio_inv_le {s : ℝ} (E x : ℝ) :
    (1 + s)⁻¹ ≤ clampedRatio s E x :=
  le_max_left _ _

/-- Upper clamping bound `clampedRatio s E x ≤ 1 + s` for `0 ≤ s`. -/
lemma clampedRatio_le {s : ℝ} (hs : 0 ≤ s) (E x : ℝ) :
    clampedRatio s E x ≤ 1 + s := by
  have hinv : (1 + s)⁻¹ ≤ 1 + s := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  exact max_le hinv (min_le_left _ _)

/-- Strict positivity of `clampedRatio s E x` for `0 ≤ s`. -/
lemma clampedRatio_pos {s : ℝ} (hs : 0 ≤ s) (E x : ℝ) :
    0 < clampedRatio s E x :=
  lt_of_lt_of_le (inv_pos.mpr (by linarith)) (clampedRatio_inv_le E x)

/-- Equality `clampedRatio s E x = x / E` whenever `x / E` lies in `[(1 + s)⁻¹, 1 + s]`. -/
lemma clampedRatio_eq_div {s E x : ℝ} (hE : 0 < E)
    (hlo : (1 + s)⁻¹ * E ≤ x) (hhi : x ≤ (1 + s) * E) :
    clampedRatio s E x = x / E := by
  have hlo' : (1 + s)⁻¹ ≤ x / E := (le_div_iff₀ hE).mpr hlo
  have hhi' : x / E ≤ 1 + s := (div_le_iff₀ hE).mpr hhi
  dsimp [clampedRatio]
  rw [min_eq_right hhi', max_eq_right hlo']

/-- Clamping shrinks distance to `1`: `|clampedRatio s E x - 1| ≤ |x / E - 1|`. -/
lemma clampedRatio_sub_one_abs_le {s : ℝ} (hs : 0 ≤ s) (E x : ℝ) :
    |clampedRatio s E x - 1| ≤ |x / E - 1| := by
  have hinv : (1 + s)⁻¹ ≤ 1 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hhi : 1 ≤ 1 + s := by linarith
  dsimp [clampedRatio]
  rcases le_total (x / E) (1 + s) with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total ((1 + s)⁻¹) (x / E) with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, abs_of_nonpos (sub_nonpos.mpr hinv),
        abs_of_nonpos (sub_nonpos.mpr (h2.trans hinv))]
      linarith
  · rw [min_eq_left h1, max_eq_right (hinv.trans hhi),
      abs_of_nonneg (sub_nonneg.mpr hhi), abs_of_nonneg (sub_nonneg.mpr (hhi.trans h1))]
    linarith

/-- Elementary quadratic bound `(ln u)^2 ≤ 4 (u - 1)^2` for `u ≥ 1 / 2`. -/
lemma sq_log_le_four_sq_sub_one {u : ℝ} (hu : 1 / 2 ≤ u) :
    Real.log u ^ 2 ≤ 4 * (u - 1) ^ 2 := by
  have hu_pos : 0 < u := by linarith
  rcases le_or_gt 1 u with h1 | h1
  · have hnn : 0 ≤ Real.log u := Real.log_nonneg h1
    have hle : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have hsq : Real.log u ^ 2 ≤ (u - 1) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr h1)]; exact hle)
    nlinarith [sq_nonneg (u - 1)]
  · have hnp : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le h1.le
    have hlog_inv : -Real.log u ≤ u⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    have hinv_le : u⁻¹ - 1 ≤ 2 * (1 - u) := by
      have heq : u⁻¹ - 1 = (1 - u) * u⁻¹ := by
        field_simp [hu_pos.ne']
      have huinv_le : u⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hu_pos).mpr (by linarith)
      rw [heq]
      nlinarith [sub_nonneg.mpr h1.le]
    have habs : -Real.log u ≤ 2 * (1 - u) := hlog_inv.trans hinv_le
    have hsq : Real.log u ^ 2 ≤ (2 * (1 - u)) ^ 2 := by
      rw [← neg_sq (Real.log u)]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (neg_nonneg.mpr hnp), abs_of_nonneg (by linarith)]
        exact habs)
    linarith [show (2 * (1 - u)) ^ 2 = 4 * (u - 1) ^ 2 by ring]

/-- Symmetric logarithmic bound `|ln (clampedRatio s E x)| ≤ ln (1 + s)` for `0 ≤ s`. -/
lemma abs_log_clampedRatio_le {s : ℝ} (hs : 0 ≤ s) (E x : ℝ) :
    |Real.log (clampedRatio s E x)| ≤ Real.log (1 + s) := by
  have h1s_pos : 0 < 1 + s := by linarith
  have hlo : -Real.log (1 + s) ≤ Real.log (clampedRatio s E x) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr h1s_pos) (clampedRatio_inv_le E x)
  have hhi : Real.log (clampedRatio s E x) ≤ Real.log (1 + s) :=
    Real.log_le_log (clampedRatio_pos hs E x) (clampedRatio_le hs E x)
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Compensating per-step drift `2 δ (b / n)^2` ensuring the clamped log-ratio process is a
supermartingale on `epochFiltration`. -/
noncomputable def stepDrift (n b : ℕ) (delta : ℝ) : ℝ :=
  2 * delta * ((b : ℝ) / (n : ℝ)) ^ 2

/-- Definitional unfolding of `stepDrift`. -/
theorem stepDrift_def (n b : ℕ) (delta : ℝ) :
    stepDrift n b delta = 2 * delta * ((b : ℝ) / (n : ℝ)) ^ 2 := rfl

/-- Nonnegativity of `stepDrift` when `0 ≤ delta`. -/
lemma stepDrift_nonneg (n b : ℕ) {delta : ℝ} (hδ : 0 ≤ delta) :
    0 ≤ stepDrift n b delta := by
  dsimp [stepDrift]
  positivity

/-- Filtration-predictable event `k < tMax ∧ L_i ≤ k < T_i ∧ 0 < E_k` on `epochFiltration k`. -/
noncomputable def stepActive (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (alpha gamma : ℝ) (i k : ℕ) (ω : EpochSample n b tMax) : Prop :=
  k < tMax ∧
    resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤ k ∧
    k < stoppingTime P xStar Hhat eta xtilde alpha gamma ω i ∧
    0 < stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k)

/-- Characterization of `stepActive`. -/
theorem stepActive_iff (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (alpha gamma : ℝ) (i k : ℕ) (ω : EpochSample n b tMax) :
    stepActive P xStar Hhat eta xtilde alpha gamma i k ω ↔
      k < tMax ∧
        resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤ k ∧
        k < stoppingTime P xStar Hhat eta xtilde alpha gamma ω i ∧
        0 < stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k) :=
  Iff.rfl

/-- `stepActive` is measurable with respect to `epochFiltration n b tMax k`. -/
lemma measurableSet_stepActive (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (alpha gamma : ℝ) (i k : ℕ) :
    MeasurableSet[epochFiltration n b tMax k]
      {ω : EpochSample n b tMax |
        stepActive P xStar Hhat eta xtilde alpha gamma i k ω} := by
  let _ : MeasurableSpace (EpochSample n b tMax) := epochFiltration n b tMax k
  by_cases hk : k < tMax
  · have hL : MeasurableSet
        {ω : EpochSample n b tMax |
          resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤ k} :=
      (measurableSet_resumeTime_and_stoppingTime P xStar Hhat eta xtilde alpha gamma i).1 k
    have hT : MeasurableSet
        {ω : EpochSample n b tMax |
          k < stoppingTime P xStar Hhat eta xtilde alpha gamma ω i} := by
      have hc : {ω : EpochSample n b tMax |
            k < stoppingTime P xStar Hhat eta xtilde alpha gamma ω i} =
          ({ω : EpochSample n b tMax |
            stoppingTime P xStar Hhat eta xtilde alpha gamma ω i ≤ k})ᶜ := by
        ext ω; simp [not_le]
      rw [hc]
      exact ((measurableSet_resumeTime_and_stoppingTime P xStar Hhat eta xtilde alpha gamma i).2
        k).compl
    have hE_meas : Measurable[epochFiltration n b tMax k]
        (fun ω : EpochSample n b tMax ↦
          stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k)) :=
      ((continuous_stepCondMean P xStar Hhat eta xtilde b).comp_stronglyMeasurable
        (stronglyMeasurable_innerIterate P Hhat eta xtilde b tMax k)).measurable
    have hE : MeasurableSet
        {ω : EpochSample n b tMax |
          0 < stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k)} :=
      hE_meas measurableSet_Ioi
    have heq : {ω : EpochSample n b tMax |
          stepActive P xStar Hhat eta xtilde alpha gamma i k ω} =
        {ω | resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤ k} ∩
          ({ω | k < stoppingTime P xStar Hhat eta xtilde alpha gamma ω i} ∩
            {ω | 0 < stepCondMean P xStar Hhat eta xtilde b
              (innerIterate P Hhat eta xtilde ω k)}) := by
      ext ω
      simp [stepActive, hk]
    rw [heq]
    exact hL.inter (hT.inter hE)
  · have hemp : {ω : EpochSample n b tMax |
        stepActive P xStar Hhat eta xtilde alpha gamma i k ω} = ∅ := by
      ext ω; simp [stepActive, hk]
    rw [hemp]
    exact MeasurableSet.empty

/-- One-step increment of the clamped log-error supermartingale. -/
noncomputable def logStepInc (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (alpha gamma delta s : ℝ) (i k : ℕ) (ω : EpochSample n b tMax) : ℝ := by
  classical
  exact if stepActive P xStar Hhat eta xtilde alpha gamma i k ω then
    let Ek := stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k)
    let normNext := P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar)
    Real.log (clampedRatio s Ek normNext) - stepDrift n b delta
  else 0

/-- Deterministic-time clamped log-error supermartingale starting at `0` (`M_0^i = 0`) and
accumulating `logStepInc` across `[L_i, T_i)`. -/
noncomputable def logErrorProcess (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (alpha gamma delta s : ℝ) (i : ℕ) : ℕ → EpochSample n b tMax → ℝ
  | 0, _ => 0
  | m + 1, ω =>
      logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i m ω +
        logStepInc P xStar Hhat eta xtilde alpha gamma delta s i m ω

/-- Initial value `logErrorProcess ... 0 ω = 0`. -/
@[simp]
theorem logErrorProcess_zero (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (alpha gamma delta s : ℝ) (i : ℕ) (ω : EpochSample n b tMax) :
    logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i 0 ω = 0 := rfl

/-- Step recurrence `M_{m+1} = M_m + logStepInc_m` for `logErrorProcess`. -/
theorem logErrorProcess_succ (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (alpha gamma delta s : ℝ) (i m : ℕ) (ω : EpochSample n b tMax) :
    logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i (m + 1) ω =
      logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i m ω +
        logStepInc P xStar Hhat eta xtilde alpha gamma delta s i m ω := rfl

/-- `logErrorProcess` vanishes identically at all times `m ≤ resumeTime ... ω i`. -/
lemma logErrorProcess_eq_zero_of_le_resumeTime (P : FiniteSumProblem ι n)
    (xStar : EuclideanSpace ℝ ι) (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma delta s : ℝ) (i m : ℕ) (ω : EpochSample n b tMax)
    (hm : m ≤ resumeTime P xStar Hhat eta xtilde alpha gamma ω i) :
    logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i m ω = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < resumeTime P xStar Hhat eta xtilde alpha gamma ω i := hm
    have ihk := ih hk_lt.le
    have hnot : ¬ stepActive P xStar Hhat eta xtilde alpha gamma i k ω := by
      intro hact
      exact absurd hact.2.1 (not_le_of_gt hk_lt)
    have hstep0 : logStepInc P xStar Hhat eta xtilde alpha gamma delta s i k ω = 0 := by
      simp [logStepInc, hnot]
    rw [logErrorProcess_succ, ihk, zero_add, hstep0]

/-- Upper increment bound `M_{k+1} - M_k ≤ ln(1 + s)` for `logErrorProcess`. -/
lemma logErrorProcess_sub_prev_le (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (alpha gamma delta s : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ delta) (i k : ℕ)
    (ω : EpochSample n b tMax) :
    logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i (k + 1) ω -
        logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω ≤
      Real.log (1 + s) := by
  classical
  rw [logErrorProcess_succ, add_sub_cancel_left, logStepInc]
  split_ifs
  · dsimp only
    have hlog := Real.log_le_log
      (clampedRatio_pos hs
        (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k))
        (P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar)))
      (clampedRatio_le hs
        (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k))
        (P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar)))
    have hdr : 0 ≤ stepDrift n b delta := stepDrift_nonneg n b hδ
    linarith
  · exact Real.log_nonneg (by linarith)

/-- Absolute increment bound `|M_{k+1} - M_k| ≤ ln(1 + s) + stepDrift n b δ`. -/
lemma abs_logErrorProcess_sub_prev_le (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (alpha gamma delta s : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ delta) (i k : ℕ)
    (ω : EpochSample n b tMax) :
    |logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i (k + 1) ω -
        logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω| ≤
      Real.log (1 + s) + stepDrift n b delta := by
  classical
  rw [logErrorProcess_succ, add_sub_cancel_left, logStepInc]
  split_ifs
  · dsimp only
    have h1 := abs_log_clampedRatio_le hs
      (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k))
      (P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar))
    have h2 : |Real.log (clampedRatio s
          (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k))
          (P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar))) -
          stepDrift n b delta| ≤
        |Real.log (clampedRatio s
          (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k))
          (P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar)))| +
          |stepDrift n b delta| := abs_sub _ _
    have h3 : |stepDrift n b delta| = stepDrift n b delta :=
      abs_of_nonneg (stepDrift_nonneg n b hδ)
    linarith
  · rw [abs_zero]
    exact add_nonneg (Real.log_nonneg (by linarith)) (stepDrift_nonneg n b hδ)

/-- `logStepInc ... i k` is strongly measurable with respect to `epochFiltration n b tMax (k + 1)`.
-/
lemma stronglyMeasurable_logStepInc (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (alpha gamma delta s : ℝ) (i k : ℕ) :
    StronglyMeasurable[epochFiltration n b tMax (k + 1)]
      (logStepInc P xStar Hhat eta xtilde alpha gamma delta s i k) := by
  classical
  have hact_k : MeasurableSet[epochFiltration n b tMax k]
      {ω : EpochSample n b tMax |
        stepActive P xStar Hhat eta xtilde alpha gamma i k ω} :=
    measurableSet_stepActive P xStar Hhat eta xtilde alpha gamma i k
  have hact : MeasurableSet[epochFiltration n b tMax (k + 1)]
      {ω : EpochSample n b tMax |
        stepActive P xStar Hhat eta xtilde alpha gamma i k ω} :=
    (epochFiltration n b tMax).mono (Nat.le_succ k) _ hact_k
  have hEk : StronglyMeasurable[epochFiltration n b tMax (k + 1)]
      (fun ω : EpochSample n b tMax ↦
        stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k)) :=
    ((continuous_stepCondMean P xStar Hhat eta xtilde b).comp_stronglyMeasurable
      (stronglyMeasurable_innerIterate P Hhat eta xtilde b tMax k)).mono
      ((epochFiltration n b tMax).mono (Nat.le_succ k))
  have hnorm_cont : Continuous (fun x : EuclideanSpace ℝ ι ↦ P.localNorm xStar (x - xStar)) := by
    have hrew : (fun x : EuclideanSpace ℝ ι ↦ P.localNorm xStar (x - xStar)) =
        fun x ↦ Real.sqrt ((x - xStar).ofLp ⬝ᵥ (P.hess xStar *ᵥ (x - xStar).ofLp)) := by
      ext x; rfl
    rw [hrew]
    have hdiff : Continuous (fun x : EuclideanSpace ℝ ι ↦ (x - xStar).ofLp) :=
      (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_id.sub continuous_const)
    have hlin : Continuous (fun v : ι → ℝ ↦ P.hess xStar *ᵥ v) :=
      Matrix.toLin' (P.hess xStar) |>.continuous_of_finiteDimensional
    exact (hdiff.dotProduct (hlin.comp hdiff)).sqrt
  have hnext : StronglyMeasurable[epochFiltration n b tMax (k + 1)]
      (fun ω : EpochSample n b tMax ↦
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar)) :=
    hnorm_cont.comp_stronglyMeasurable
      (stronglyMeasurable_innerIterate P Hhat eta xtilde b tMax (k + 1))
  let _ : MeasurableSpace (EpochSample n b tMax) := epochFiltration n b tMax (k + 1)
  have hmeas_body : Measurable
      (fun ω : EpochSample n b tMax ↦
        Real.log (clampedRatio s
          (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k))
          (P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar))) -
          stepDrift n b delta) := by
    have hdiv : Measurable (fun ω ↦
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar) /
          stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k)) :=
      hnext.measurable.div hEk.measurable
    have hclamp : Measurable (fun ω ↦ clampedRatio s
        (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k))
        (P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar))) :=
      (measurable_const.max (measurable_const.min hdiv))
    exact (Real.measurable_log.comp hclamp).sub measurable_const
  have hsm_body : StronglyMeasurable[epochFiltration n b tMax (k + 1)]
      (fun ω ↦ Real.log (clampedRatio s
          (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k))
          (P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar))) -
          stepDrift n b delta) :=
    hmeas_body.stronglyMeasurable
  have heq : logStepInc P xStar Hhat eta xtilde alpha gamma delta s i k =
      {ω : EpochSample n b tMax |
          stepActive P xStar Hhat eta xtilde alpha gamma i k ω}.indicator
        (fun ω : EpochSample n b tMax ↦ Real.log (clampedRatio s
            (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k))
            (P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar))) -
          stepDrift n b delta) := by
    ext ω
    classical
    by_cases h : stepActive P xStar Hhat eta xtilde alpha gamma i k ω
    · simp [logStepInc, h]
    · simp [logStepInc, h]
  rw [heq]
  exact hsm_body.indicator hact

/-- `logErrorProcess` is strongly adapted to `epochFiltration n b tMax`. -/
lemma stronglyAdapted_logErrorProcess (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (alpha gamma delta s : ℝ) (i : ℕ) :
    StronglyAdapted (epochFiltration n b tMax)
      (logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i) := fun m ↦ by
  induction m with
  | zero => exact stronglyMeasurable_zero
  | succ k ih =>
    have h1 := ih.mono ((epochFiltration n b tMax).mono (Nat.le_succ k))
    have h2 := stronglyMeasurable_logStepInc P xStar Hhat eta xtilde (b := b) (tMax := tMax)
      alpha gamma delta s i k
    have heq : logErrorProcess P xStar Hhat eta xtilde (b := b) (tMax := tMax) alpha gamma delta s
          i (k + 1) =
        fun ω ↦ logErrorProcess P xStar Hhat eta xtilde (b := b) (tMax := tMax) alpha gamma delta
            s i k ω +
          logStepInc P xStar Hhat eta xtilde (b := b) (tMax := tMax) alpha gamma delta s i k ω := by
      ext ω; exact logErrorProcess_succ _ _ _ _ _ _ _ _ _ _ _ _
    rw [heq]
    exact h1.add h2

/-- Pathwise sandwich `(κ α² γ / n) ‖Δ̃‖_H² ≤ ‖Δ_k‖_H² ≤ e² ‖Δ̃‖_H²` whenever `L_i ≤ k < T_i`. -/
lemma stepActive_bounds (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (alpha gamma : ℝ) (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    {i k : ℕ} {ω : EpochSample n b tMax}
    (hact : stepActive P xStar Hhat eta xtilde alpha gamma i k ω) :
    P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 ≤
        Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 ∧
      (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 := by
  set Lk := resumeTime P xStar Hhat eta xtilde alpha gamma ω i
  set Tk := stoppingTime P xStar Hhat eta xtilde alpha gamma ω i
  have hLk_le : Lk ≤ k := hact.2.1
  have hk_lt_T : k < Tk := hact.2.2.1
  rcases eq_or_lt_of_le hLk_le with hLk_eq | hLk_lt
  · rw [← hLk_eq]
    cases i with
    | zero =>
      dsimp only [Lk]
      rw [resumeTime_zero, innerIterate_zero]
      have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      have hsq_nn : 0 ≤ P.localNorm xStar (xtilde - xStar) ^ 2 := sq_nonneg _
      refine ⟨?_, ?_⟩
      · nlinarith
      · nlinarith
    | succ j =>
      have hres_lt : resumeTime P xStar Hhat eta xtilde alpha gamma ω (j + 1) < tMax := by
        dsimp only [Lk] at hLk_eq
        rw [hLk_eq]
        exact lt_of_lt_of_le hk_lt_T (stoppingTime_le _ _ _ _ _ _ _ _ _)
      have hrp := resumePred_of_resumeTime_succ_lt P xStar Hhat eta xtilde alpha gamma ω j hres_lt
      exact ⟨hrp.2, hrp.1⟩
  · have hns := not_stopPred_between P xStar Hhat eta xtilde alpha gamma ω i k hLk_lt hk_lt_T
    rw [stopPred_iff] at hns
    push Not at hns
    exact ⟨hns.1, hns.2⟩

/-- The clamped log-error process `logErrorProcess` is a genuine `MeasureTheory.Supermartingale`
on `(epochFiltration n b tMax, epochMeasure n b tMax)`. -/
theorem supermartingale_logErrorProcess (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b)
    {alpha beta gamma eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma)
    (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hn_cond : (96 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 2 *
      P.kappa / gamma < (n : ℝ))
    (hb_cond : (b : ℝ) < gamma * (n : ℝ) /
      ((96 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 2))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta)) (i : ℕ) :
    let ω_bv := Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma))
    let s := 96 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b *
      Real.log ((n : ℝ) / ((b : ℝ) * delta))
    Supermartingale (logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i)
      (epochFiltration n b tMax) (epochMeasure n b tMax) := by
  intro ω_bv s
  have hadp := stronglyAdapted_logErrorProcess P xStar Hhat eta xtilde (b := b) (tMax := tMax)
    alpha gamma delta s i
  refine supermartingale_nat hadp (fun _ ↦ Integrable.of_finite) fun k ↦ ?_
  have hM_eq :
      logErrorProcess P xStar Hhat eta xtilde (b := b) (tMax := tMax)
          alpha gamma delta s i (k + 1) =
        logErrorProcess P xStar Hhat eta xtilde (b := b) (tMax := tMax)
            alpha gamma delta s i k +
          logStepInc P xStar Hhat eta xtilde (b := b) (tMax := tMax) alpha gamma delta s i k := by
    ext ω
    exact logErrorProcess_succ _ _ _ _ _ _ _ _ _ _ _ _
  have hce_add : (epochMeasure n b tMax)[
        logErrorProcess P xStar Hhat eta xtilde (b := b) (tMax := tMax) alpha gamma delta s i
          (k + 1) |
          epochFiltration n b tMax k] =ᵐ[epochMeasure n b tMax]
      logErrorProcess P xStar Hhat eta xtilde (b := b) (tMax := tMax) alpha gamma delta s i k +
        (epochMeasure n b tMax)[
          logStepInc P xStar Hhat eta xtilde (b := b) (tMax := tMax) alpha gamma delta s i k |
            epochFiltration n b tMax k] := by
    rw [hM_eq]
    have h1 := condExp_add (μ := epochMeasure n b tMax) (m := epochFiltration n b tMax k)
      (Integrable.of_finite (f := logErrorProcess P xStar Hhat eta xtilde (b := b) (tMax := tMax)
        alpha gamma delta s i k))
      (Integrable.of_finite (f := logStepInc P xStar Hhat eta xtilde (b := b) (tMax := tMax)
        alpha gamma delta s i k))
    have h2 : (epochMeasure n b tMax)[
          logErrorProcess P xStar Hhat eta xtilde (b := b) (tMax := tMax) alpha gamma delta s i k |
            epochFiltration n b tMax k] =
        logErrorProcess P xStar Hhat eta xtilde (b := b) (tMax := tMax) alpha gamma delta s i k :=
      condExp_of_stronglyMeasurable ((epochFiltration n b tMax).le k) (hadp k) Integrable.of_finite
    exact h1.trans (by rw [h2])
  by_cases hk : k < tMax
  · classical
    let Φ : EpochSample n b tMax → Batch n b → ℝ := fun ω β0 ↦
      if stepActive P xStar Hhat eta xtilde alpha gamma i k ω then
        let xk := innerIterate P Hhat eta xtilde ω k
        let Ek := stepCondMean P xStar Hhat eta xtilde b xk
        let normNext := P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar)
        Real.log (clampedRatio s Ek normNext) - stepDrift n b delta
      else 0
    have hΦ_meas : ∀ β0 : Batch n b,
        StronglyMeasurable[epochFiltration n b tMax k] (fun ω ↦ Φ ω β0) := fun β0 ↦ by
      let _ : MeasurableSpace (EpochSample n b tMax) := epochFiltration n b tMax k
      have hact : MeasurableSet
          {ω : EpochSample n b tMax |
            stepActive P xStar Hhat eta xtilde alpha gamma i k ω} :=
        measurableSet_stepActive P xStar Hhat eta xtilde alpha gamma i k
      have hxk : StronglyMeasurable[epochFiltration n b tMax k]
          (fun ω : EpochSample n b tMax ↦ innerIterate P Hhat eta xtilde ω k) :=
        stronglyMeasurable_innerIterate P Hhat eta xtilde b tMax k
      have hEk : StronglyMeasurable[epochFiltration n b tMax k]
          (fun ω : EpochSample n b tMax ↦
            stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k)) :=
        (continuous_stepCondMean P xStar Hhat eta xtilde b).comp_stronglyMeasurable hxk
      have hnext : StronglyMeasurable[epochFiltration n b tMax k]
          (fun ω : EpochSample n b tMax ↦
            P.localNorm xStar (svrnStep P Hhat eta xtilde β0
              (innerIterate P Hhat eta xtilde ω k) - xStar)) :=
        (continuous_localNorm_svrnStep P xStar Hhat eta xtilde β0).comp_stronglyMeasurable hxk
      have hmeas_body : Measurable
          (fun ω : EpochSample n b tMax ↦
            Real.log (clampedRatio s
              (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k))
              (P.localNorm xStar (svrnStep P Hhat eta xtilde β0
                (innerIterate P Hhat eta xtilde ω k) - xStar))) - stepDrift n b delta) :=
        (Real.measurable_log.comp
          (measurable_const.max (measurable_const.min (hnext.measurable.div hEk.measurable)))).sub
          measurable_const
      have heq : (fun ω ↦ Φ ω β0) =
          {ω | stepActive P xStar Hhat eta xtilde alpha gamma i k ω}.indicator
            (fun ω ↦ Real.log (clampedRatio s
              (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k))
              (P.localNorm xStar (svrnStep P Hhat eta xtilde β0
                (innerIterate P Hhat eta xtilde ω k) - xStar))) - stepDrift n b delta) := by
        ext ω
        by_cases h : stepActive P xStar Hhat eta xtilde alpha gamma i k ω
        · simp [Φ, h]
        · simp [Φ, h]
      rw [heq]
      exact hmeas_body.stronglyMeasurable.indicator hact
    have hce := condExp_epochFiltration_step hk Φ hΦ_meas
    have hsplit : (fun ω : EpochSample n b tMax ↦ Φ ω (ω ⟨k, hk⟩)) =
        logStepInc P xStar Hhat eta xtilde alpha gamma delta s i k := by
      ext ω
      dsimp [Φ, logStepInc]
      rw [innerIterate_succ_of_lt _ _ _ _ _ hk]
    rw [hsplit] at hce
    filter_upwards [hce_add, hce] with ω hadd hω
    change (epochMeasure n b tMax)[logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i
        (k + 1) | epochFiltration n b tMax k] ω ≤
      logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω
    rw [hadd]
    change logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω +
        (epochMeasure n b tMax)[logStepInc P xStar Hhat eta xtilde alpha gamma delta s i k |
          epochFiltration n b tMax k] ω ≤
      logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω
    suffices hinc : (epochMeasure n b tMax)[logStepInc P xStar Hhat eta xtilde alpha gamma delta s i
        k | epochFiltration n b tMax k] ω ≤ 0 by linarith
    rw [hω]
    by_cases hact : stepActive P xStar Hhat eta xtilde alpha gamma i k ω
    · simp only [Φ, hact, ↓reduceIte]
      set xk := innerIterate P Hhat eta xtilde ω k
      set Ek := stepCondMean P xStar Hhat eta xtilde b xk
      have hEk_pos : 0 < Ek := hact.2.2.2
      obtain ⟨hxt_hi, hxt_lo⟩ := stepActive_bounds P xStar Hhat eta xtilde alpha gamma hn_kap hact
      obtain ⟨⟨hs0, hs1⟩, _⟩ := lemma8_high_prob_pointwise P hxStar hb hH heps0 heps heta0 heta1
        hη_eq hbeta hγ hlog hn_cond hb_cond hxtilde hxt_hi hxt_lo
      have hlma8 := lemma8_high_prob P hxStar hb hH heps0 heps heta0 heta1 hη_eq hbeta hγ
        hδ0 hδ1 hlog hn_cond hb_cond hxtilde hxt_hi hxt_lo
      let u : Batch n b → ℝ := fun β0 ↦
        clampedRatio s Ek (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar))
      let r : Batch n b → ℝ := fun β0 ↦
        P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar) / Ek
      have hr_int : ∫ β0 : Batch n b, r β0 ∂(uniformBatch n b) = 1 := by
        dsimp [r]
        rw [integral_div]
        change Ek / Ek = 1
        exact div_self hEk_pos.ne'
      let G : Set (Batch n b) := {β0 : Batch n b |
        (1 + s)⁻¹ * Ek ≤ P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar) ∧
          P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar) ≤ (1 + s) * Ek}
      have hG_compl : (uniformBatch n b).real Gᶜ ≤ delta * ((b : ℝ) / (n : ℝ)) ^ 2 := by
        change 1 - delta * ((b : ℝ) / (n : ℝ)) ^ 2 ≤ (uniformBatch n b).real G at hlma8
        rw [measureReal_compl (MeasurableSet.of_discrete), probReal_univ]
        linarith [hlma8]
      have hu_diff : ∀ β0 : Batch n b, u β0 - r β0 ≤ Gᶜ.indicator (fun _ ↦ (2 : ℝ)) β0 := by
        intro β0
        by_cases hβ0 : β0 ∈ G
        · have hu_eq : u β0 = r β0 := clampedRatio_eq_div hEk_pos hβ0.1 hβ0.2
          rw [hu_eq, sub_self, Set.indicator_of_notMem (by simpa using hβ0)]
        · have hu_le : u β0 ≤ 2 := (clampedRatio_le hs0 _ _).trans (by linarith)
          have hr_nn : 0 ≤ r β0 :=
            div_nonneg (Optimization.hessianLocalNorm_nonneg _ _ _) hEk_pos.le
          rw [Set.indicator_of_mem hβ0]
          linarith
      have hEu_le : ∫ β0 : Batch n b, u β0 ∂(uniformBatch n b) ≤ 1 + stepDrift n b delta := by
        have hmono := integral_mono (Integrable.of_finite (μ := uniformBatch n b))
          (Integrable.of_finite (μ := uniformBatch n b)) hu_diff
        rw [integral_sub Integrable.of_finite Integrable.of_finite, hr_int,
          integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul] at hmono
        change (∫ β0, u β0 ∂(uniformBatch n b)) - 1 ≤ (uniformBatch n b).real Gᶜ * 2 at hmono
        dsimp [stepDrift]
        linarith [hG_compl]
      set Eu := ∫ β0 : Batch n b, u β0 ∂(uniformBatch n b)
      have hEu_pos : 0 < Eu := by
        have h1 : (1 + s)⁻¹ ≤ Eu := by
          have hm := integral_mono (integrable_const ((1 + s)⁻¹) (μ := uniformBatch n b))
            (Integrable.of_finite (μ := uniformBatch n b))
            (fun β0 ↦ clampedRatio_inv_le Ek
              (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar)))
          rwa [integral_const, probReal_univ, one_smul] at hm
        exact lt_of_lt_of_le (inv_pos.mpr (by linarith)) h1
      have hlog_pt : ∀ β0 : Batch n b, Real.log (u β0) - Real.log Eu ≤ u β0 / Eu - 1 := by
        intro β0
        have hu_pos : 0 < u β0 := clampedRatio_pos hs0 _ _
        rw [← Real.log_div hu_pos.ne' hEu_pos.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hu_pos hEu_pos)
      have hjensen : ∫ β0 : Batch n b, Real.log (u β0) ∂(uniformBatch n b) ≤ Real.log Eu := by
        have hm := integral_mono (Integrable.of_finite (μ := uniformBatch n b))
          (Integrable.of_finite (μ := uniformBatch n b)) hlog_pt
        rw [integral_sub Integrable.of_finite (integrable_const _),
          integral_sub Integrable.of_finite (integrable_const _), integral_div] at hm
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
        change (∫ β0 : Batch n b, Real.log (u β0) ∂(uniformBatch n b)) - Real.log Eu ≤
            Eu / Eu - 1 at hm
        rw [div_self hEu_pos.ne', sub_self] at hm
        linarith
      have hlog_Eu : Real.log Eu ≤ stepDrift n b delta := by
        have h1 : Real.log Eu ≤ Real.log (1 + stepDrift n b delta) :=
          Real.log_le_log hEu_pos hEu_le
        have hdr : 0 ≤ stepDrift n b delta := stepDrift_nonneg n b hδ0.le
        have h2 : Real.log (1 + stepDrift n b delta) ≤ stepDrift n b delta := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + stepDrift n b delta)
          linarith
        exact h1.trans h2
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
        probReal_univ, one_smul]
      linarith [hjensen, hlog_Eu]
    · simp only [Φ, hact, ↓reduceIte, integral_zero, le_refl]
  · have hzero :
        logStepInc P xStar Hhat eta xtilde (b := b) (tMax := tMax) alpha gamma delta s i k =
          0 := by
      ext ω
      simp [logStepInc, stepActive, hk]
    filter_upwards [hce_add] with ω hadd
    change (epochMeasure n b tMax)[logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i
        (k + 1) | epochFiltration n b tMax k] ω ≤
      logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω
    rw [hadd, hzero, condExp_zero]
    simp

private lemma exp_neg_le_two_div_27_mul_of_four_le {L : ℝ} (hL : 4 ≤ L) :
    Real.exp (-L) ≤ 2 / (27 * L) := by
  have he1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have he4 : (54 : ℝ) < Real.exp 4 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have h2_gt : (7.38 : ℝ) < Real.exp 2 := by
      rw [h2]
      nlinarith
    have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    rw [h4]
    nlinarith
  have hL4 : L / 4 ≤ Real.exp (L - 4) := by
    have h1 := Real.add_one_le_exp (L - 4)
    linarith
  have hprod : (27 / 2 : ℝ) * L ≤ Real.exp L := by
    have heq : Real.exp L = Real.exp 4 * Real.exp (L - 4) := by
      rw [← Real.exp_add, add_sub_cancel]
    rw [heq]
    have hm := mul_le_mul he4.le hL4 (by positivity) (by positivity)
    linarith
  rw [Real.exp_neg]
  exact (inv_le_inv₀ (Real.exp_pos L) (by positivity)).mpr hprod |>.trans_eq (by ring)

private lemma s_le_three_div_25L (P : FiniteSumProblem ι n) {b : ℕ} (hb : 0 < b)
    {alpha beta gamma eta delta : ℝ} (hα : 1 ≤ alpha)
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma) (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hn_freedman : (800 : ℝ) ^ 2 * beta ^ 2 *
      (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4 * P.kappa / gamma ≤ (n : ℝ))
    (hb_freedman : (b : ℝ) ≤ gamma * (n : ℝ) /
      ((800 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4)) :
    let ω_bv := Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma))
    let L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
    let s := 96 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L
    s ≤ 3 / (25 * L) := by
  intro ω_bv L s
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := P.n_pos
  have hL_pos : 0 < L := by linarith
  have hM_nn : 0 ≤ noiseParamM P b := by
    have hκ_nn : 0 ≤ P.kappa := P.kappa_pos.le
    rw [noiseParamM_def]
    split_ifs <;> positivity
  have hs_nn : 0 ≤ s := by
    dsimp [s, ω_bv]
    have hη_nn : 0 ≤ eta := by rw [hη_eq]; positivity
    positivity
  have hcoeff_pos : 0 < P.kappa * alpha ^ 2 * gamma := by
    have hκ_pos : 0 < P.kappa := P.kappa_pos
    positivity
  have hsq_eq : s ^ 2 =
      (96 * beta * L) ^ 2 *
        (((b : ℝ) ^ 2 * noiseParamM P b ^ 2) / (P.kappa * (n : ℝ) * gamma)) := by
    dsimp [s, ω_bv]
    have hsqα : Real.sqrt alpha ^ 2 = alpha := Real.sq_sqrt (by linarith)
    rw [hη_eq, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg hn_pos.le hcoeff_pos.le), hsqα]
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hα0 : alpha ≠ 0 := by linarith
    have hκ0 : P.kappa ≠ 0 := P.kappa_pos.ne'
    have hγ0 : gamma ≠ 0 := hγ.ne'
    field_simp
    rw [hsqα]
  have hsq_le : s ^ 2 ≤ (3 / (25 * L)) ^ 2 := by
    rw [hsq_eq]
    by_cases hcase : (b : ℝ) < (8 / 9 : ℝ) * P.kappa
    · have hM : noiseParamM P b = P.kappa / (b : ℝ) := by rw [noiseParamM_def]; simp [hcase]
      rw [hM, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hb_pos.ne')]
      have h1 : (800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 * P.kappa ≤ gamma * (n : ℝ) := by
        dsimp [L]
        linarith [(div_le_iff₀ hγ).mp hn_freedman]
      have hκ_pos : 0 < P.kappa := P.kappa_pos
      have hnum_le : ((96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 * P.kappa) / (gamma * (n : ℝ)) ≤
          (3 / (25 * L)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          ((96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 * P.kappa) * (25 * L) ^ 2
              = 9 * ((800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 * P.kappa) := by ring
          _ ≤ 9 * (gamma * (n : ℝ)) := by gcongr
          _ = 3 ^ 2 * (gamma * (n : ℝ)) := by ring
      refine le_trans (le_of_eq ?_) hnum_le
      have hκ0 : P.kappa ≠ 0 := hκ_pos.ne'
      field_simp
    · have hM : noiseParamM P b = Real.sqrt (P.kappa / (b : ℝ)) := by
        rw [noiseParamM_def]; simp [hcase]
      rw [hM, Real.sq_sqrt (div_nonneg P.kappa_pos.le hb_pos.le)]
      have h1 : (b : ℝ) * ((800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4) ≤ gamma * (n : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hb_freedman
      have hκ_pos : 0 < P.kappa := P.kappa_pos
      have hnum_le : ((b : ℝ) * ((96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2)) / (gamma * (n : ℝ)) ≤
          (3 / (25 * L)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          ((b : ℝ) * ((96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2)) * (25 * L) ^ 2
              = 9 * ((b : ℝ) * ((800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4)) := by ring
          _ ≤ 9 * (gamma * (n : ℝ)) := by gcongr
          _ = 3 ^ 2 * (gamma * (n : ℝ)) := by ring
      refine le_trans (le_of_eq ?_) hnum_le
      have hκ0 : P.kappa ≠ 0 := hκ_pos.ne'
      have hb0 : (b : ℝ) ≠ 0 := hb_pos.ne'
      field_simp
  rw [← Real.sqrt_sq hs_nn, ← Real.sqrt_sq (by positivity : 0 ≤ 3 / (25 * L))]
  exact Real.sqrt_le_sqrt hsq_le

private lemma log_clampedRatio_sub_sq_le {s Ek y d : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hEk : 0 < Ek) (hd : 0 ≤ d) :
    (Real.log (clampedRatio s Ek y) - d) ^ 2 ≤
      4 * (y - Ek) ^ 2 / Ek ^ 2 + (2 * s * d + d ^ 2) := by
  set u := clampedRatio s Ek y
  have hu_ge_half : (1 / 2 : ℝ) ≤ u := by
    have h12 : (1 / 2 : ℝ) ≤ (1 + s)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by linarith)]
      linarith
    exact h12.trans (clampedRatio_inv_le Ek y)
  have hlog_sq : Real.log u ^ 2 ≤ 4 * (u - 1) ^ 2 := sq_log_le_four_sq_sub_one hu_ge_half
  have hclamp_diff : (u - 1) ^ 2 ≤ (y / Ek - 1) ^ 2 := by
    rw [← sq_abs (u - 1), ← sq_abs (y / Ek - 1)]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_abs]; exact clampedRatio_sub_one_abs_le hs0 Ek y)
  have hy_diff : (y / Ek - 1) ^ 2 = (y - Ek) ^ 2 / Ek ^ 2 := by
    have hE0 : Ek ≠ 0 := hEk.ne'
    field_simp
  have hlog_abs : |Real.log u| ≤ s := by
    have h1 := abs_log_clampedRatio_le hs0 Ek y
    have h2 : Real.log (1 + s) ≤ s := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + s)
      linarith
    exact h1.trans h2
  have hneg : -Real.log u ≤ s := (neg_le_abs _).trans hlog_abs
  have hcross : -(2 * Real.log u * d) ≤ 2 * s * d := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hneg (by norm_num : (0 : ℝ) ≤ 2)) hd
    linarith [hm]
  have h4sq : 4 * (u - 1) ^ 2 ≤ 4 * (y - Ek) ^ 2 / Ek ^ 2 := by
    rw [mul_div_assoc, ← hy_diff]
    linarith [hclamp_diff]
  calc
    (Real.log u - d) ^ 2 = Real.log u ^ 2 + -(2 * Real.log u * d) + d ^ 2 := by ring
    _ ≤ 4 * (u - 1) ^ 2 + 2 * s * d + d ^ 2 := add_le_add (add_le_add hlog_sq hcross) le_rfl
    _ ≤ 4 * (y - Ek) ^ 2 / Ek ^ 2 + (2 * s * d + d ^ 2) := by linarith [h4sq]

private lemma stepDrift_pqv_rem_le {n b : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ)) (hb : 0 < b)
    (hbn : b ≤ n) {delta s L : ℝ} (hδ0 : 0 < delta) (hlog : 4 ≤ L)
    (hL_eq : L = Real.log ((n : ℝ) / ((b : ℝ) * delta))) (hs_le : s ≤ 3 / (25 * L)) :
    2 * s * stepDrift n b delta + stepDrift n b delta ^ 2 ≤
      (1 / (40 * L)) * ((b : ℝ) / (n : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hL_pos : 0 < L := by linarith
  have hs_le_small : s ≤ 3 / 100 := by
    have h1 : 3 / (25 * L) ≤ 3 / (25 * 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hbn_nn : 0 ≤ (b : ℝ) / (n : ℝ) := by positivity
  have hbn_le : (b : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hbn) hn_pos.le
  have hexp_L : delta * ((b : ℝ) / (n : ℝ)) = Real.exp (-L) := by
    have hratio : 0 < (n : ℝ) / ((b : ℝ) * delta) := div_pos hn_pos (mul_pos hb_pos hδ0)
    rw [hL_eq, Real.exp_neg, Real.exp_log hratio, inv_div]
    ring
  have hδbn_leL : delta * ((b : ℝ) / (n : ℝ)) ≤ 2 / (27 * L) := by
    rw [hexp_L]
    exact exp_neg_le_two_div_27_mul_of_four_le hlog
  have hδbn_le1 : delta * ((b : ℝ) / (n : ℝ)) ≤ 1 / 54 := by
    have h1 : 2 / (27 * L) ≤ 2 / (27 * 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  set d := stepDrift n b delta
  have hd_nn : 0 ≤ d := stepDrift_nonneg n b hδ0.le
  have hd_le1 : d ≤ 1 / 27 := by
    have hsq : ((b : ℝ) / (n : ℝ)) ^ 2 ≤ (b : ℝ) / (n : ℝ) := by
      rw [sq]
      exact mul_le_of_le_one_right hbn_nn hbn_le
    have h2 : d ≤ 2 * (delta * ((b : ℝ) / (n : ℝ))) := by
      dsimp [d, stepDrift]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hδ0.le) (by norm_num)
    linarith
  have hd_leL : d ≤ (4 / (27 * L)) * ((b : ℝ) / (n : ℝ)) := by
    dsimp [d, stepDrift]
    calc
      2 * delta * ((b : ℝ) / (n : ℝ)) ^ 2
          = 2 * (delta * ((b : ℝ) / (n : ℝ))) * ((b : ℝ) / (n : ℝ)) := by ring
      _ ≤ 2 * (2 / (27 * L)) * ((b : ℝ) / (n : ℝ)) := by gcongr
      _ = (4 / (27 * L)) * ((b : ℝ) / (n : ℝ)) := by ring
  have hsum_le : 2 * s + d ≤ 1 / 10 := by linarith
  calc
    2 * s * d + d ^ 2 = (2 * s + d) * d := by ring
    _ ≤ (1 / 10 : ℝ) * ((4 / (27 * L)) * ((b : ℝ) / (n : ℝ))) :=
        mul_le_mul hsum_le hd_leL hd_nn (by norm_num)
    _ = (2 / (135 * L)) * ((b : ℝ) / (n : ℝ)) := by ring
    _ ≤ (1 / (40 * L)) * ((b : ℝ) / (n : ℝ)) := by
        have h1 : 2 / (135 * L) ≤ 1 / (40 * L) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        exact mul_le_mul_of_nonneg_right h1 hbn_nn

private lemma step_sq_condExp_le (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (hbn : b ≤ n)
    {alpha beta gamma eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hγ : 0 < gamma) (hδ0 : 0 < delta)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hγ_lower : 1280 * beta ^ 2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)) ≤ gamma)
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    {s : ℝ} (hs_nn : 0 ≤ s) (hs_le : s ≤ 3 / (25 * Real.log ((n : ℝ) / ((b : ℝ) * delta))))
    (i k : ℕ) (hk : k < tMax) (ω' : EpochSample n b tMax) :
    (epochMeasure n b tMax)[fun ω'' ↦
        ‖logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i (k + 1) ω'' -
          logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω''‖ ^ 2 |
        epochFiltration n b tMax k] ω' ≤
      (11 / (40 * Real.log ((n : ℝ) / ((b : ℝ) * delta)))) * ((b : ℝ) / (n : ℝ)) := by
  set L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
  have hL_pos : 0 < L := by linarith
  have hs1 : s ≤ 1 := by
    have h1 : 3 / (25 * L) ≤ 3 / (25 * 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  revert ω'
  rw [← ae_iff_forall_epochMeasure]
  have hdiff_eq : (fun ω'' : EpochSample n b tMax ↦
        ‖logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i (k + 1) ω'' -
          logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω''‖ ^ 2) =
      fun ω'' ↦ logStepInc P xStar Hhat eta xtilde alpha gamma delta s i k ω'' ^ 2 := by
    ext ω''
    rw [logErrorProcess_succ, add_sub_cancel_left, Real.norm_eq_abs, sq_abs]
  rw [hdiff_eq]
  classical
  let Ψ : EpochSample n b tMax → Batch n b → ℝ := fun ω'' β0 ↦
    if stepActive P xStar Hhat eta xtilde alpha gamma i k ω'' then
      let xk := innerIterate P Hhat eta xtilde ω'' k
      let Ek := stepCondMean P xStar Hhat eta xtilde b xk
      let normNext := P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar)
      (Real.log (clampedRatio s Ek normNext) - stepDrift n b delta) ^ 2
    else 0
  have hΨ_meas : ∀ β0 : Batch n b,
      StronglyMeasurable[epochFiltration n b tMax k] (fun ω'' ↦ Ψ ω'' β0) := fun β0 ↦ by
    let _ : MeasurableSpace (EpochSample n b tMax) := epochFiltration n b tMax k
    have hact : MeasurableSet
        {ω'' : EpochSample n b tMax |
          stepActive P xStar Hhat eta xtilde alpha gamma i k ω''} :=
      measurableSet_stepActive P xStar Hhat eta xtilde alpha gamma i k
    have hxk : StronglyMeasurable[epochFiltration n b tMax k]
        (fun ω'' : EpochSample n b tMax ↦ innerIterate P Hhat eta xtilde ω'' k) :=
      stronglyMeasurable_innerIterate P Hhat eta xtilde b tMax k
    have hEk : StronglyMeasurable[epochFiltration n b tMax k]
        (fun ω'' : EpochSample n b tMax ↦
          stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω'' k)) :=
      (continuous_stepCondMean P xStar Hhat eta xtilde b).comp_stronglyMeasurable hxk
    have hnext : StronglyMeasurable[epochFiltration n b tMax k]
        (fun ω'' : EpochSample n b tMax ↦
          P.localNorm xStar (svrnStep P Hhat eta xtilde β0
            (innerIterate P Hhat eta xtilde ω'' k) - xStar)) :=
      (continuous_localNorm_svrnStep P xStar Hhat eta xtilde β0).comp_stronglyMeasurable hxk
    have hmeas_body : Measurable
        (fun ω'' : EpochSample n b tMax ↦
          (Real.log (clampedRatio s
            (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω'' k))
            (P.localNorm xStar (svrnStep P Hhat eta xtilde β0
              (innerIterate P Hhat eta xtilde ω'' k) - xStar))) - stepDrift n b delta) ^ 2) :=
      ((Real.measurable_log.comp
        (measurable_const.max (measurable_const.min (hnext.measurable.div hEk.measurable)))).sub
        measurable_const).pow_const 2
    have heq : (fun ω'' ↦ Ψ ω'' β0) =
        {ω'' : EpochSample n b tMax |
            stepActive P xStar Hhat eta xtilde alpha gamma i k ω''}.indicator
          (fun ω'' : EpochSample n b tMax ↦ (Real.log (clampedRatio s
            (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω'' k))
            (P.localNorm xStar (svrnStep P Hhat eta xtilde β0
              (innerIterate P Hhat eta xtilde ω'' k) - xStar))) -
            stepDrift n b delta) ^ 2) := by
      ext ω''
      by_cases h : stepActive P xStar Hhat eta xtilde alpha gamma i k ω''
      · simp [Ψ, h]
      · simp [Ψ, h]
    rw [heq]
    exact hmeas_body.stronglyMeasurable.indicator hact
  have hce := condExp_epochFiltration_step hk Ψ hΨ_meas
  have hsplit : (fun ω'' : EpochSample n b tMax ↦ Ψ ω'' (ω'' ⟨k, hk⟩)) =
      fun ω'' ↦ logStepInc P xStar Hhat eta xtilde alpha gamma delta s i k ω'' ^ 2 := by
    ext ω''
    dsimp [Ψ, logStepInc]
    rw [innerIterate_succ_of_lt _ _ _ _ _ hk]
    split_ifs <;> simp
  rw [hsplit] at hce
  filter_upwards [hce] with ω'' hω''
  rw [hω'']
  by_cases hact : stepActive P xStar Hhat eta xtilde alpha gamma i k ω''
  · simp only [Ψ, hact, ↓reduceIte]
    set xk := innerIterate P Hhat eta xtilde ω'' k
    set Ek := stepCondMean P xStar Hhat eta xtilde b xk
    have hEk_pos : 0 < Ek := hact.2.2.2
    obtain ⟨hxt_hi, hxt_lo⟩ := stepActive_bounds P xStar Hhat eta xtilde alpha gamma hn_kap hact
    have hqb := lemma7_quadratic_bound P hxStar hb hH heps0 heps heta0 heta1 hη_eq hγ
      hxtilde hxt_hi hxt_lo
    change ∫ β0 : Batch n b,
        (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar) - Ek) ^ 2
          ∂(uniformBatch n b) ≤ 80 * eta * (beta / (gamma * Real.sqrt alpha)) * Ek ^ 2 at hqb
    set d := stepDrift n b delta
    have hd_nn : 0 ≤ d := stepDrift_nonneg n b hδ0.le
    have hpt_sq : ∀ β0 : Batch n b,
        (Real.log (clampedRatio s Ek (P.localNorm xStar
            (svrnStep P Hhat eta xtilde β0 xk - xStar))) - d) ^ 2 ≤
          4 * (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar) - Ek) ^ 2 /
              Ek ^ 2 +
            (2 * s * d + d ^ 2) := fun β0 ↦
      log_clampedRatio_sub_sq_le hs_nn hs1 hEk_pos hd_nn
    have hm := integral_mono (Integrable.of_finite (μ := uniformBatch n b))
      (Integrable.of_finite (μ := uniformBatch n b)) hpt_sq
    rw [integral_add Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      one_smul] at hm
    have hdiv_int : ∫ β0 : Batch n b,
        4 * (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar) - Ek) ^ 2 /
          Ek ^ 2 ∂(uniformBatch n b) =
        (4 / Ek ^ 2) * ∫ β0 : Batch n b,
          (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar) - Ek) ^ 2
            ∂(uniformBatch n b) := by
      have hrew : (fun β0 : Batch n b ↦
          4 * (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar) - Ek) ^ 2 /
            Ek ^ 2) =
          fun β0 ↦ (4 / Ek ^ 2) *
            (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar) - Ek) ^ 2 := by
        ext β0; ring
      rw [hrew, integral_const_mul]
    have hqb_div : (4 / Ek ^ 2) * ∫ β0 : Batch n b,
          (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar) - Ek) ^ 2
            ∂(uniformBatch n b) ≤
        4 * (80 * eta * (beta / (gamma * Real.sqrt alpha))) := by
      have hm1 := mul_le_mul_of_nonneg_left hqb (by positivity : 0 ≤ 4 / Ek ^ 2)
      refine hm1.trans_eq ?_
      have hE0 : Ek ≠ 0 := hEk_pos.ne'
      field_simp
    have h320_le : 4 * (80 * eta * (beta / (gamma * Real.sqrt alpha))) ≤
        (1 / (4 * L)) * ((b : ℝ) / (n : ℝ)) := by
      have hα : 1 ≤ alpha := hH.1
      have hsα : Real.sqrt alpha ≠ 0 := (by positivity : 0 < Real.sqrt alpha).ne'
      have h_eq : 4 * (80 * eta * (beta / (gamma * Real.sqrt alpha))) =
          (320 * beta ^ 2 / gamma) * ((b : ℝ) / (n : ℝ)) := by
        rw [hη_eq]
        field_simp
        ring
      rw [h_eq]
      have hcoeff : 320 * beta ^ 2 / gamma ≤ 1 / (4 * L) := by
        rw [div_le_div_iff₀ hγ (by positivity)]
        change 320 * beta ^ 2 * (4 * L) ≤ 1 * gamma
        linarith [hγ_lower]
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hdrift_le := stepDrift_pqv_rem_le P.n_pos hb hbn hδ0 hlog rfl hs_le
    rw [hdiv_int] at hm
    have hmain : ∫ β0 : Batch n b,
        (Real.log (clampedRatio s Ek (P.localNorm xStar
          (svrnStep P Hhat eta xtilde β0 xk - xStar))) - d) ^ 2 ∂(uniformBatch n b) ≤
        (1 / (4 * L)) * ((b : ℝ) / (n : ℝ)) + (1 / (40 * L)) * ((b : ℝ) / (n : ℝ)) :=
      hm.trans (add_le_add (hqb_div.trans h320_le) hdrift_le)
    refine hmain.trans_eq ?_
    ring
  · simp only [Ψ, hact, ↓reduceIte, integral_zero]
    positivity

/-- Uniform deterministic bound `predictableQuadVariation ≤ 11 / (40 * L)` on `logErrorProcess`
across all time horizons `m : ℕ` and all trajectories `ω`. -/
theorem predictableQuadVariation_logErrorProcess_le (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (hbn : b ≤ n) (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ))
    {alpha beta gamma eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma) (hδ0 : 0 < delta)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hγ_lower : 1280 * beta ^ 2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)) ≤ gamma)
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hn_freedman : (800 : ℝ) ^ 2 * beta ^ 2 *
      (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4 * P.kappa / gamma ≤ (n : ℝ))
    (hb_freedman : (b : ℝ) ≤ gamma * (n : ℝ) /
      ((800 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (i m : ℕ) (ω : EpochSample n b tMax) :
    let ω_bv := Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma))
    let L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
    let s := 96 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L
    s ≤ 3 / (25 * L) ∧
      predictableQuadVariation
          (logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i)
          (epochFiltration n b tMax) (epochMeasure n b tMax) m ω ≤ 11 / (40 * L) := by
  intro ω_bv L s
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := P.n_pos
  have hα : 1 ≤ alpha := hH.1
  have hL_pos : 0 < L := by linarith
  have hM_nn : 0 ≤ noiseParamM P b := by
    have hκ_nn : 0 ≤ P.kappa := P.kappa_pos.le
    rw [noiseParamM_def]
    split_ifs <;> positivity
  have hs_nn : 0 ≤ s := by
    dsimp [s, ω_bv]
    positivity
  have hs_le : s ≤ 3 / (25 * L) :=
    s_le_three_div_25L P hb hα hη_eq hbeta hγ hlog hn_freedman hb_freedman
  refine ⟨hs_le, ?_⟩
  have hsum_pqv :
      predictableQuadVariation
          (logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i)
          (epochFiltration n b tMax) (epochMeasure n b tMax) m ω ≤
        ∑ _k ∈ Finset.range (min m tMax), (11 / (40 * L)) * ((b : ℝ) / (n : ℝ)) := by
    rw [predictableQuadVariation_def]
    have hsplit : (Finset.range m) =
        (Finset.range (min m tMax)) ∪ (Finset.Ico (min m tMax) m) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (min m tMax)) (Finset.Ico (min m tMax) m) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ k ∈ Finset.Ico (min m tMax) m,
        (epochMeasure n b tMax)[fun ω'' ↦
          ‖logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i (k + 1) ω'' -
            logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω''‖ ^ 2 |
          epochFiltration n b tMax k] ω = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_ge : tMax ≤ k := by
        simp only [Finset.mem_Ico] at hk
        omega
      have hzero : (fun ω'' : EpochSample n b tMax ↦
            ‖logErrorProcess P xStar Hhat eta xtilde (b := b) (tMax := tMax)
                alpha gamma delta s i (k + 1) ω'' -
              logErrorProcess P xStar Hhat eta xtilde (b := b) (tMax := tMax)
                alpha gamma delta s i k ω''‖ ^ 2) = 0 := by
        ext ω''
        rw [logErrorProcess_succ, add_sub_cancel_left]
        have hstep0 : logStepInc P xStar Hhat eta xtilde alpha gamma delta s i k ω'' = 0 := by
          simp [logStepInc, stepActive, not_lt.mpr hk_ge]
        simp [hstep0]
      rw [hzero, condExp_zero]
      rfl
    rw [htail, add_zero]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < tMax := lt_of_lt_of_le (Finset.mem_range.mp hk) (min_le_right _ _)
    exact step_sq_condExp_le P hxStar hb hbn hH heps0 heps heta0 heta1 hη_eq hγ hδ0 hlog
      hγ_lower hn_kap hxtilde hs_nn hs_le i k hk_lt ω
  have hcard : ∑ _k ∈ Finset.range (min m tMax), (11 / (40 * L)) * ((b : ℝ) / (n : ℝ)) ≤
      11 / (40 * L) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmin_le : ((min m tMax : ℕ) : ℝ) ≤ (tMax : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    have hratio : ((min m tMax : ℕ) : ℝ) * ((b : ℝ) / (n : ℝ)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hn_pos]
      exact (mul_le_mul_of_nonneg_right hmin_le hb_pos.le).trans htMax
    calc
      ((min m tMax : ℕ) : ℝ) * ((11 / (40 * L)) * ((b : ℝ) / (n : ℝ)))
          = (11 / (40 * L)) * (((min m tMax : ℕ) : ℝ) * ((b : ℝ) / (n : ℝ))) := by ring
      _ ≤ (11 / (40 * L)) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 11 / (40 * L) := mul_one _
  exact hsum_pqv.trans hcard

/-- Exact pathwise telescoping lower bound relating `logErrorProcess` at `m ∈ [L_i, T_i]` to
`Real.log (‖Δ_m‖_H / ‖Δ_{L_i}‖_H)` on trajectories where the one-step good-ratio condition holds.
-/
theorem logErrorProcess_telescoping (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b)
    {alpha beta gamma eps0 eta delta s rho : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (heta2 : eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hγ : 0 < gamma) (hbg_ratio : 3 * beta / gamma < 1 / 16)
    (hs0 : 0 ≤ s)
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hρ_eq : rho = eta / (32 * Real.sqrt alpha))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxtilde_ne : xtilde ≠ xStar)
    {i m : ℕ} {ω : EpochSample n b tMax}
    (hLi_le : resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤ m)
    (hm_le : m ≤ stoppingTime P xStar Hhat eta xtilde alpha gamma ω i)
    (hgood : ∀ k < tMax,
      resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤ k →
      k < stoppingTime P xStar Hhat eta xtilde alpha gamma ω i →
      let xk := innerIterate P Hhat eta xtilde ω k
      let Ek := stepCondMean P xStar Hhat eta xtilde b xk
      let xnext := innerIterate P Hhat eta xtilde ω (k + 1)
      (1 + s)⁻¹ * Ek ≤ P.localNorm xStar (xnext - xStar) ∧
        P.localNorm xStar (xnext - xStar) ≤ (1 + s) * Ek) :
    Real.log (P.localNorm xStar (innerIterate P Hhat eta xtilde ω m - xStar) /
        P.localNorm xStar
          (innerIterate P Hhat eta xtilde ω
            (resumeTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar)) +
        ((m - resumeTime P xStar Hhat eta xtilde alpha gamma ω i : ℕ) : ℝ) *
          Real.log (1 / (1 - rho)) -
        ((m - resumeTime P xStar Hhat eta xtilde alpha gamma ω i : ℕ) : ℝ) *
          stepDrift n b delta ≤
      logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i m ω := by
  set Li := resumeTime P xStar Hhat eta xtilde alpha gamma ω i
  set Ti := stoppingTime P xStar Hhat eta xtilde alpha gamma ω i
  have hTi_le : Ti ≤ tMax := stoppingTime_le P xStar Hhat eta xtilde alpha gamma ω i
  have hΔtilde_pos : 0 < P.localNorm xStar (xtilde - xStar) := by
    by_contra h
    have h0 : P.localNorm xStar (xtilde - xStar) = 0 :=
      le_antisymm (not_lt.mp h) (Optimization.hessianLocalNorm_nonneg _ _ _)
    have hdiff0 : xtilde - xStar = 0 :=
      (Optimization.hessianLocalNorm_eq_zero_iff (P.posDef_hess xStar) _).mp h0
    exact hxtilde_ne (sub_eq_zero.mp hdiff0)
  have hκ_pos : 0 < P.kappa := P.kappa_pos
  have hn_pos : 0 < (n : ℝ) := P.n_pos
  have hα : 1 ≤ alpha := hH.1
  have hcoeff_pos : 0 < P.kappa * alpha ^ 2 * gamma / (n : ℝ) := by positivity
  have h1ρ_pos : 0 < 1 - rho := by
    have hsα : 1 ≤ Real.sqrt alpha := by simpa using Real.sqrt_le_sqrt hα
    have hρ1 : rho < 1 / 128 := by
      rw [hρ_eq, div_lt_iff₀ (by positivity)]
      have hdiv : 1 / (4 * Real.sqrt alpha) ≤ (1 / 128 : ℝ) * (32 * Real.sqrt alpha) := by
        have hmul : 1 ≤ Real.sqrt alpha * Real.sqrt alpha := by nlinarith
        rw [show (1 / 128 : ℝ) * (32 * Real.sqrt alpha) = Real.sqrt alpha / 4 by ring,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith [heta1]
    linarith
  have hstep_norm_pos : ∀ k, Li ≤ k → k < Ti →
      0 < P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ∧
        0 < stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k) := by
    intro k hLik hkTi
    have hktMax : k < tMax := lt_of_lt_of_le hkTi hTi_le
    have hbounds : P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 ≤
          Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 ∧
        (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤
          P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 := by
      rcases eq_or_lt_of_le hLik with hEq | hLt
      · rw [← hEq]
        cases i with
        | zero =>
          dsimp only [Li]
          rw [resumeTime_zero, innerIterate_zero]
          have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
          refine ⟨by nlinarith [sq_nonneg (P.localNorm xStar (xtilde - xStar))],
            by nlinarith [sq_nonneg (P.localNorm xStar (xtilde - xStar))]⟩
        | succ j =>
          have hres_lt : resumeTime P xStar Hhat eta xtilde alpha gamma ω (j + 1) < tMax := by
            dsimp only [Li] at hEq
            rw [hEq]
            exact lt_of_lt_of_le hkTi hTi_le
          have hrp := resumePred_of_resumeTime_succ_lt P xStar Hhat eta xtilde alpha gamma ω j
            hres_lt
          exact ⟨hrp.2, hrp.1⟩
      · have hns := not_stopPred_between P xStar Hhat eta xtilde alpha gamma ω i k hLt hkTi
        rw [stopPred_iff] at hns
        push Not at hns
        exact hns
    have hsq_pos : 0 < P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 :=
      lt_of_lt_of_le (mul_pos hcoeff_pos (sq_pos_of_pos hΔtilde_pos)) hbounds.2
    have hk_pos : 0 < P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) :=
      (sq_pos_iff.mp hsq_pos |> fun hne ↦
        lt_of_le_of_ne (Optimization.hessianLocalNorm_nonneg _ _ _) hne.symm)
    have hbv := lemma6_bounded_variation P hxStar hb hH
      (by linarith [Real.exp_pos 2] : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
      (heps0 := heps0) (heta0 := heta0) (heta := heta1.le) hγ hxtilde hbounds.1 hbounds.2
    have hEk_pos : 0 < stepCondMean P xStar Hhat eta xtilde b
        (innerIterate P Hhat eta xtilde ω k) :=
      lt_of_lt_of_le (mul_pos (by norm_num) hk_pos) hbv.1
    exact ⟨hk_pos, hEk_pos⟩
  have hstep_good : ∀ k, Li ≤ k → k < Ti →
      Real.log (P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar)) -
          Real.log (P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar)) +
          Real.log (1 / (1 - rho)) - stepDrift n b delta ≤
        logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i (k + 1) ω -
          logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω := by
    intro k hLik hkTi
    have hktMax : k < tMax := lt_of_lt_of_le hkTi hTi_le
    obtain ⟨hk_pos, hEk_pos⟩ := hstep_norm_pos k hLik hkTi
    have hact : stepActive P xStar Hhat eta xtilde alpha gamma i k ω :=
      ⟨hktMax, hLik, hkTi, hEk_pos⟩
    have hg := hgood k hktMax hLik hkTi
    have hnext_pos : 0 < P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar) :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr (by linarith)) hEk_pos) hg.1
    have hclamp : clampedRatio s
        (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k))
        (P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar)) =
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar) /
          stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k) :=
      clampedRatio_eq_div hEk_pos hg.1 hg.2
    have hbounds := stepActive_bounds P xStar Hhat eta xtilde alpha gamma hn_kap hact
    have hxt_mem : innerIterate P Hhat eta xtilde ω k ∈
        localNeighborhood P xStar (Real.exp 2 * eps0 * eta) :=
      mem_localNeighborhood_exp_two_of_sq_le P heps0 heta0 hxtilde hbounds.1
    have hlower : P.localNorm xStar (xtilde - xStar) ^ 2 ≤
        ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma)) *
          P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hbounds.2
        (div_nonneg (Nat.cast_nonneg n) (by positivity : 0 ≤ P.kappa * alpha ^ 2 * gamma))
      refine le_trans (le_of_eq ?_) h1
      have hn0 : (n : ℝ) ≠ 0 := P.n_pos.ne'
      have hc0 : P.kappa * alpha ^ 2 * gamma ≠ 0 := by positivity
      rw [← mul_assoc]
      field_simp
    have hl5 := lemma5_submartingale_prop P hxStar hb hH heps0 heps heta0 heta1 heta2 hη_eq hγ
      hbg_ratio hxtilde hxt_mem hlower
    have hint_eq : ∫ β0 : Batch n b,
          P.localNorm xStar (svrnStep P Hhat eta xtilde β0
            (innerIterate P Hhat eta xtilde ω k) - xStar) ∂(uniformBatch n b) =
        stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k) := rfl
    rw [hint_eq, ← hρ_eq] at hl5
    have hratio_le : 1 / (1 - rho) ≤
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) /
          stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k) := by
      rw [div_le_div_iff₀ h1ρ_pos hEk_pos, one_mul]
      linarith
    have hlog_rho : Real.log (1 / (1 - rho)) ≤
        Real.log (P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar)) -
          Real.log (stepCondMean P xStar Hhat eta xtilde b
            (innerIterate P Hhat eta xtilde ω k)) := by
      rw [← Real.log_div hk_pos.ne' hEk_pos.ne']
      exact Real.log_le_log (one_div_pos.mpr h1ρ_pos) hratio_le
    rw [logErrorProcess_succ, add_sub_cancel_left]
    classical
    rw [logStepInc]
    split_ifs
    dsimp only
    rw [hclamp, Real.log_div hnext_pos.ne' hEk_pos.ne']
    linarith
  have hind : ∀ m', Li ≤ m' → m' ≤ Ti →
      Real.log (P.localNorm xStar (innerIterate P Hhat eta xtilde ω m' - xStar) /
          P.localNorm xStar (innerIterate P Hhat eta xtilde ω Li - xStar)) +
          ((m' - Li : ℕ) : ℝ) * Real.log (1 / (1 - rho)) -
          ((m' - Li : ℕ) : ℝ) * stepDrift n b delta ≤
        logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i m' ω := by
    intro m' hLim' hm'Ti
    induction m', hLim' using Nat.le_induction with
    | base =>
      have hzero : logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i Li ω = 0 :=
        logErrorProcess_eq_zero_of_le_resumeTime P xStar Hhat eta xtilde alpha gamma delta s i Li
          ω le_rfl
      rw [hzero, Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul, add_zero, sub_zero]
      by_cases hx : P.localNorm xStar (innerIterate P Hhat eta xtilde ω Li - xStar) = 0
      · simp [hx]
      · simp [div_self hx]
    | succ k hLik ih =>
      have hkTi : k < Ti := hm'Ti
      have ihk := ih hkTi.le
      have hktMax : k < tMax := lt_of_lt_of_le hkTi hTi_le
      obtain ⟨hk_pos, hEk_pos⟩ := hstep_norm_pos k hLik hkTi
      have hLi_pos : 0 < P.localNorm xStar (innerIterate P Hhat eta xtilde ω Li - xStar) :=
        (hstep_norm_pos Li le_rfl (lt_of_le_of_lt hLik hkTi)).1
      have hg := hgood k hktMax hLik hkTi
      have hnext_pos : 0 < P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar) :=
        lt_of_lt_of_le (mul_pos (inv_pos.mpr (by linarith)) hEk_pos) hg.1
      have hstep := hstep_good k hLik hkTi
      rw [Real.log_div hnext_pos.ne' hLi_pos.ne']
      rw [Real.log_div hk_pos.ne' hLi_pos.ne'] at ihk
      have hcast : (((k + 1 - Li : ℕ) : ℝ)) = ((k - Li : ℕ) : ℝ) + 1 := by
        rw [Nat.sub_add_comm hLik, Nat.cast_add, Nat.cast_one]
      rw [hcast]
      linarith
  exact hind m hLi_le hm_le

end ClampedSupermartingale

end Papers.arxiv_2404_14758
