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
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Sequences

/-!
# Conditional Expected Drift-Plus-Penalty Bounds (`arXiv:2401.07170v1`)

This module formalizes Section III-H (Lemma 5) of Michael J. Neely,
*"Adaptive Optimization for Stochastic Renewal Systems"* (`arXiv:2401.07170v1`, compiled from
`adaptive-renewals-v11.tex`), together with the measurability and integrability lemmas needed for
the finite-window and sample-path reward guarantees, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_07170.condExp_alg_drift_plus_penalty_le_of_mem_expectationSet`,
  `Papers.arxiv_2401_07170.condExp_alg_drift_plus_penalty_le_of_mem_closure_expectationSet`,
  `Papers.arxiv_2401_07170.condExp_alg_drift_plus_penalty_le_of_isDetFeasible`,
  `Papers.arxiv_2401_07170.condExp_alg_drift_plus_penalty_le`: conditional expected
  drift-plus-penalty bounds given $H[k]$.

## Source correspondence

* Section III-H Lemma 5 (`\label{eq:DPP}`, `\eqref{eq:cond-exp}`–`\eqref{eq:goalRHS2}`), lines
  587–626 of `adaptive-renewals-v11.tex`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2401_07170

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

noncomputable section

/-! ### Shared arithmetic, measurability, and integrability lemmas -/

lemma sum_Ico_succ_sub_rg (f : ℕ → ℝ) (k₀ m : ℕ) :
    (∑ k ∈ Finset.Ico k₀ (k₀ + m), (f (k + 1) - f k)) = f (k₀ + m) - f k₀ := by
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih]; ring

lemma sum_Ico_shift_one (f : ℕ → ℝ) (k₀ m : ℕ) :
    (∑ k ∈ Finset.Ico (k₀ + 1) (k₀ + 1 + m), f k) =
      ∑ j ∈ Finset.Ico k₀ (k₀ + m), f (j + 1) :=
  Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ by have := Finset.mem_Ico.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega)
    (fun j hj ↦ ⟨j + 1, by
      have := Finset.mem_Ico.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun k hk ↦ by have := (Finset.mem_Ico.mp hk).1; congr 1; omega)

lemma inv_mem_gamma_Icc {tMin tMax t : ℝ} (htMin : 0 < tMin)
    (ht : t ∈ Set.Icc tMin tMax) :
    1 / t ∈ Set.Icc (gammaMin tMax) (gammaMax tMin) := by
  rw [gammaMin_def, gammaMax_def]
  exact ⟨one_div_le_one_div_of_le (lt_of_lt_of_le htMin ht.1) ht.2,
    one_div_le_one_div_of_le htMin ht.1⟩

lemma sq_sub_le_gamma_span {tMin tMax x y : ℝ}
    (hx : x ∈ Set.Icc (gammaMin tMax) (gammaMax tMin))
    (hy : y ∈ Set.Icc (gammaMin tMax) (gammaMax tMin)) :
    (x - y) ^ 2 ≤ (gammaMax tMin - gammaMin tMax) ^ 2 := by
  have habs : |x - y| ≤ gammaMax tMin - gammaMin tMax :=
    abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  rw [← sq_abs (x - y)]
  exact sq_le_sq' (by linarith [abs_nonneg (x - y)]) habs

lemma windowAvg_mem_Icc {X : ℕ → ℝ} {lo hi : ℝ} {k₀ m : ℕ} (hm : 1 ≤ m)
    (hX : ∀ k ∈ Finset.Ico k₀ (k₀ + m), X k ∈ Set.Icc lo hi) :
    windowAvg X k₀ m ∈ Set.Icc lo hi := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcard : ((Finset.Ico k₀ (k₀ + m)).card : ℝ) = m := by simp
  rw [windowAvg_def, smul_eq_mul]
  refine ⟨(le_inv_mul_iff₀ hm_pos).mpr ?_, (inv_mul_le_iff₀ hm_pos).mpr ?_⟩ <;>
    rw [← hcard, ← nsmul_eq_mul]
  · exact Finset.card_nsmul_le_sum _ _ _ fun k hk ↦ (hX k hk).1
  · exact Finset.sum_le_card_nsmul _ _ _ fun k hk ↦ (hX k hk).2

section StochasticDrift

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
  {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ} {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ}

lemma integrable_of_measurable_bdd [IsFiniteMeasure P] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f : Ω → E}
    (hf : Measurable f) {B : ℝ} (hB : ∀ ω : Ω, ‖f ω‖ ≤ B) : Integrable f P :=
  Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable B
    (Filter.Eventually.of_forall hB)

omit mΩ in
lemma stronglyMeasurable_algLyapunovL_history
    (v α : ℝ) (q : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    StronglyMeasurable[historyMeasurableSpace A k]
      (fun ω ↦ lyapunovL (algQ tMin tMax v α q (fun j ↦ A j ω))
        (algJ tMin tMax v α q (fun j ↦ A j ω)) k) := by
  have hJ := (measurable_algJ_history tMin tMax v α q A hk).stronglyMeasurable
  have hQ := (measurable_algQ_history tMin tMax v α q A hk).stronglyMeasurable
  have heq : (fun ω ↦ lyapunovL (algQ tMin tMax v α q (fun j ↦ A j ω))
      (algJ tMin tMax v α q (fun j ↦ A j ω)) k) =
      fun ω ↦ (1 / 2) * (algJ tMin tMax v α q (fun j ↦ A j ω) k) ^ 2 +
        (1 / 2) * ‖algQ tMin tMax v α q (fun j ↦ A j ω) k‖ ^ 2 :=
    funext fun ω ↦ lyapunovL_def _ _ k
  rw [heq]
  exact ((hJ.pow 2).const_mul (1 / 2)).add ((hQ.norm.pow 2).const_mul (1 / 2))

lemma integrable_algLyapunovL [IsProbabilityMeasure P]
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {v α : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ lyapunovL (algQ tMin tMax v α q (fun j ↦ A j ω))
      (algJ tMin tMax v α q (fun j ↦ A j ω)) k) P := by
  have hA := (isIIDRenewalSeq_iff.mp hIID).2.1
  have hm := ((stronglyMeasurable_algLyapunovL_history (tMin := tMin) (tMax := tMax)
    (A := A) v α q hk).mono (historyMeasurableSpace_le hA k)).measurable
  refine integrable_of_measurable_bdd hm
    (B := (1 / 2) * (v * ‖q‖) ^ 2 +
      (1 / 2) * (v * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α)) ^ 2) fun ω ↦ ?_
  rw [Real.norm_of_nonneg (lyapunovL_nonneg _ _ k)]
  exact lyapunovL_alg_le (hIID.isBoundedTaskSeq ω) hv hα hq k

lemma integrable_algLyapunovDrift [IsProbabilityMeasure P]
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {v α : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ lyapunovDrift (algQ tMin tMax v α q (fun j ↦ A j ω))
      (algJ tMin tMax v α q (fun j ↦ A j ω)) k) P := by
  have heq : (fun ω ↦ lyapunovDrift (algQ tMin tMax v α q (fun j ↦ A j ω))
      (algJ tMin tMax v α q (fun j ↦ A j ω)) k) =
      fun ω ↦ lyapunovL (algQ tMin tMax v α q (fun j ↦ A j ω))
          (algJ tMin tMax v α q (fun j ↦ A j ω)) (k + 1) -
        lyapunovL (algQ tMin tMax v α q (fun j ↦ A j ω))
          (algJ tMin tMax v α q (fun j ↦ A j ω)) k :=
    funext fun _ ↦ lyapunovDrift_def _ _ k
  rw [heq]
  exact (integrable_algLyapunovL hIID hv hα hq (by omega)).sub
    (integrable_algLyapunovL hIID hv hα hq hk)

lemma integrable_algVecRew [IsProbabilityMeasure P]
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (v α : ℝ) (q : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ vecRew (algDecision tMin tMax v α q (fun j ↦ A j ω) k)) P := by
  have hA := (isIIDRenewalSeq_iff.mp hIID).2.1
  simpa only [vecRewCLM_apply] using (vecRewCLM n).integrable_comp
    (integrable_of_isDecisionVec hIID hk (isDecisionVec_algDecision tMin tMax v α q hA hk))

lemma integrable_algVecDur [IsProbabilityMeasure P]
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (v α : ℝ) (q : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ vecDur (algDecision tMin tMax v α q (fun j ↦ A j ω) k)) P := by
  have hA := (isIIDRenewalSeq_iff.mp hIID).2.1
  simpa only [vecDurCLM_apply] using (vecDurCLM n).integrable_comp
    (integrable_of_isDecisionVec hIID hk (isDecisionVec_algDecision tMin tMax v α q hA hk))

lemma integrable_algGamma [IsProbabilityMeasure P]
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (v α : ℝ) (q : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Integrable (fun ω ↦ algGamma tMin tMax v α q (fun j ↦ A j ω) t) P := by
  have hA := (isIIDRenewalSeq_iff.mp hIID).2.1
  rcases isBoundConstants_iff.mp (isIIDRenewalSeq_iff.mp hIID).1 with ⟨htMin, ht, _, _, _, _⟩
  have hm := (measurable_algGamma_history tMin tMax v α q A t).mono
    (historyMeasurableSpace_le hA (t + 1)) le_rfl
  refine integrable_of_measurable_bdd hm (B := gammaMax tMin) fun ω ↦ ?_
  have hmem := algGamma_mem_Icc htMin ht v α q (fun j ↦ A j ω) t
  have hpos := lt_of_lt_of_le (gammaMin_pos (lt_of_lt_of_le htMin ht)) hmem.1
  rw [Real.norm_of_nonneg hpos.le]
  exact hmem.2

lemma integrable_algGamma_sq [IsProbabilityMeasure P]
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (v α : ℝ) (q : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Integrable (fun ω ↦ (algGamma tMin tMax v α q (fun j ↦ A j ω) t) ^ 2) P := by
  have hA := (isIIDRenewalSeq_iff.mp hIID).2.1
  rcases isBoundConstants_iff.mp (isIIDRenewalSeq_iff.mp hIID).1 with ⟨htMin, ht, _, _, _, _⟩
  have hm := ((measurable_algGamma_history tMin tMax v α q A t).mono
    (historyMeasurableSpace_le hA (t + 1)) le_rfl).pow_const 2
  refine integrable_of_measurable_bdd hm (B := (gammaMax tMin) ^ 2) fun ω ↦ ?_
  have hmem := algGamma_mem_Icc htMin ht v α q (fun j ↦ A j ω) t
  have hpos := lt_of_lt_of_le (gammaMin_pos (lt_of_lt_of_le htMin ht)) hmem.1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith [hmem.2, gammaMax_pos htMin]) hmem.2

lemma integrable_algGamma_quad_diff [IsProbabilityMeasure P]
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (v α : ℝ) (q : EuclideanSpace ℝ (Fin n)) (x : ℝ) (k : ℕ) :
    Integrable (fun ω ↦
      (x - algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1)) ^ 2 -
      (x - algGamma tMin tMax v α q (fun j ↦ A j ω) k) ^ 2) P := by
  have heq : (fun ω ↦
      (x - algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1)) ^ 2 -
      (x - algGamma tMin tMax v α q (fun j ↦ A j ω) k) ^ 2) =
      fun ω ↦ (2 * x) * (algGamma tMin tMax v α q (fun j ↦ A j ω) k -
          algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1)) +
        ((algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1)) ^ 2 -
          (algGamma tMin tMax v α q (fun j ↦ A j ω) k) ^ 2) :=
    funext fun _ ↦ by ring
  rw [heq]
  exact (((integrable_algGamma hIID v α q k).sub
    (integrable_algGamma hIID v α q (k - 1))).const_mul (2 * x)).add
    ((integrable_algGamma_sq hIID v α q (k - 1)).sub (integrable_algGamma_sq hIID v α q k))

lemma integrable_algJ [IsProbabilityMeasure P]
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {v α : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) (k : ℕ) :
    Integrable (fun ω ↦ algJ tMin tMax v α q (fun j ↦ A j ω) k) P := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have h0 : (fun ω ↦ algJ tMin tMax v α q (fun j ↦ A j ω) 0) = fun _ ↦ 0 :=
      funext fun ω ↦ by rw [algJ_eq_virtualQueueJ, virtualQueueJ_zero]
    rw [h0]; exact integrable_const 0
  · have hA := (isIIDRenewalSeq_iff.mp hIID).2.1
    have hk : 1 ≤ k := by omega
    have hm := (measurable_algJ_history tMin tMax v α q A hk).mono
      (historyMeasurableSpace_le hA k) le_rfl
    refine integrable_of_measurable_bdd hm
      (B := v * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α)) fun ω ↦ ?_
    have hmem := algJ_mem_Icc (hIID.isBoundedTaskSeq ω) hv hα hq k
    rw [Real.norm_of_nonneg hmem.1]; exact hmem.2

lemma dpp_tail_le_constD1_mul_tMin
    (hc : IsBoundConstants tMin tMax rMax c yMin yMax)
    {v α : ℝ} {q : EuclideanSpace ℝ (Fin n)} (hv : 0 < v) (hα : 0 < α)
    (hq : ∀ i : Fin n, 0 ≤ q i) {J : ℝ}
    (hJ : J ∈ Set.Icc 0 (v * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α))) :
    driftConstB tMin tMax c +
        (v * rMax + c * v * ‖q‖ + (tMax - tMin) * |J|) ^ 2 /
          (2 * (gammaMin tMax) ^ 2 * α * v ^ 2) ≤
      constD1 tMin tMax rMax c v α q yMin * tMin := by
  rcases isBoundConstants_iff.mp hc with ⟨htMin, ht, hrMax, hc0, _, _⟩
  have hβ1 := constBeta1_nonneg hc hq
  have hβ2 := constBeta2_nonneg hc hv hα
  have hJabs : |J| ≤ v * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α) := by
    rw [abs_of_nonneg hJ.1]; exact hJ.2
  have hnum_nn : 0 ≤ v * rMax + c * v * ‖q‖ + (tMax - tMin) * |J| := by
    have := sub_nonneg.mpr ht; positivity
  have hnum_le : v * rMax + c * v * ‖q‖ + (tMax - tMin) * |J| ≤
      v * (rMax + c * ‖q‖ +
        (tMax - tMin) * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α)) := by
    have hmul := mul_le_mul_of_nonneg_left hJabs (sub_nonneg.mpr ht)
    linarith
  have hsq : (v * rMax + c * v * ‖q‖ + (tMax - tMin) * |J|) ^ 2 ≤
      (v * (rMax + c * ‖q‖ +
        (tMax - tMin) * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α))) ^ 2 :=
    sq_le_sq' (by linarith) hnum_le
  have hγMin : 0 < gammaMin tMax := gammaMin_pos (lt_of_lt_of_le htMin ht)
  have hdiv : (v * rMax + c * v * ‖q‖ + (tMax - tMin) * |J|) ^ 2 /
        (2 * (gammaMin tMax) ^ 2 * α * v ^ 2) ≤
      (1 / (2 * (gammaMin tMax) ^ 2 * α)) *
        (rMax + c * ‖q‖ +
          (tMax - tMin) * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α)) ^ 2 := by
    refine (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq ?_
    have hv_ne : v ≠ 0 := hv.ne'
    have hγ_ne : gammaMin tMax ≠ 0 := hγMin.ne'
    field_simp [hv_ne, hγ_ne, hα.ne']
  rw [constD1_def, div_mul_cancel₀ _ htMin.ne']
  linarith

/-! ### Expected drift-plus-penalty bounds -/

/-- Conditional expected drift-plus-penalty bound given $H[k]$ compared against any point
$w = (t, r, y) \in \Gamma$ at task $k \ge 1$. -/
theorem condExp_alg_drift_plus_penalty_le_of_mem_expectationSet [IsProbabilityMeasure P]
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {v α : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 1 ≤ k)
    {w : EuclideanSpace ℝ (Fin (n + 2))} (hw : w ∈ expectationSet P A) :
    P[fun ω ↦
        lyapunovDrift (algQ tMin tMax v α q (fun j ↦ A j ω))
          (algJ tMin tMax v α q (fun j ↦ A j ω)) k -
        v * vecRew (algDecision tMin tMax v α q (fun j ↦ A j ω) k) |
      historyMeasurableSpace A k] ≤ᵐ[P]
      fun ω ↦
        driftConstB tMin tMax c +
        ((1 / vecDur w) / algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1)) *
          (-v * vecRew w + ⟪algQ tMin tMax v α q (fun j ↦ A j ω) k, vecPen w⟫) +
        (α * v ^ 2 / 2) *
          P[fun ω' ↦
            (1 / vecDur w - algGamma tMin tMax v α q (fun j ↦ A j ω') (k - 1)) ^ 2 -
            (1 / vecDur w - algGamma tMin tMax v α q (fun j ↦ A j ω') k) ^ 2 |
            historyMeasurableSpace A k] ω +
        (v * rMax + c * v * ‖q‖ +
          (tMax - tMin) * |algJ tMin tMax v α q (fun j ↦ A j ω) k|) ^ 2 /
          (2 * (gammaMin tMax) ^ 2 * α * v ^ 2) := by
  have hc := (isIIDRenewalSeq_iff.mp hIID).1
  have hA := (isIIDRenewalSeq_iff.mp hIID).2.1
  rcases isBoundConstants_iff.mp hc with ⟨htMin, ht, _, _, _, _⟩
  obtain ⟨VStar, hV_dec, _, _, _, hV_ce⟩ := exists_indep_decisionVec_condExp_eq hIID hw hk
  have hw_dur := vecDur_mem_Icc_of_mem_closure_expectationSet hIID (subset_closure hw)
  have hγStar := inv_mem_gamma_Icc htMin hw_dur
  have hV_int := integrable_of_isDecisionVec hIID hk hV_dec
  have hm_le : historyMeasurableSpace A k ≤ mΩ := historyMeasurableSpace_le hA k
  set Qk : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ algQ tMin tMax v α q (fun j ↦ A j ω) k
  set Jk : Ω → ℝ := fun ω ↦ algJ tMin tMax v α q (fun j ↦ A j ω) k
  set γPrev : Ω → ℝ := fun ω ↦ algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1)
  set γk : Ω → ℝ := fun ω ↦ algGamma tMin tMax v α q (fun j ↦ A j ω) k
  have hQk_sm : StronglyMeasurable[historyMeasurableSpace A k] Qk :=
    (measurable_algQ_history tMin tMax v α q A hk).stronglyMeasurable
  have hJk_sm : StronglyMeasurable[historyMeasurableSpace A k] Jk :=
    (measurable_algJ_history tMin tMax v α q A hk).stronglyMeasurable
  have hγPrev_sm : StronglyMeasurable[historyMeasurableSpace A k] γPrev := by
    have hmγ := measurable_algGamma_history tMin tMax v α q A (k - 1)
    rw [show k - 1 + 1 = k by omega] at hmγ
    exact hmγ.stronglyMeasurable
  have hratio_sm : StronglyMeasurable[historyMeasurableSpace A k]
      (fun ω ↦ (1 / vecDur w) / γPrev ω) :=
    stronglyMeasurable_const.div hγPrev_sm
  have htail_sm : StronglyMeasurable[historyMeasurableSpace A k]
      (fun ω ↦ driftConstB tMin tMax c +
        (v * rMax + c * v * ‖q‖ + (tMax - tMin) * |Jk ω|) ^ 2 /
          (2 * (gammaMin tMax) ^ 2 * α * v ^ 2)) :=
    stronglyMeasurable_const.add (((stronglyMeasurable_const.add
      ((continuous_abs.comp_stronglyMeasurable hJk_sm).const_mul (tMax - tMin))).pow 2).div
      stronglyMeasurable_const)
  have htail_int : Integrable (fun ω ↦ driftConstB tMin tMax c +
      (v * rMax + c * v * ‖q‖ + (tMax - tMin) * |Jk ω|) ^ 2 /
        (2 * (gammaMin tMax) ^ 2 * α * v ^ 2)) P := by
    refine integrable_of_measurable_bdd (htail_sm.mono hm_le).measurable
      (B := |constD1 tMin tMax rMax c v α q yMin * tMin|) fun ω ↦ ?_
    have hle := dpp_tail_le_constD1_mul_tMin hc hv hα hq
      (algJ_mem_Icc (hIID.isBoundedTaskSeq ω) hv hα hq k)
    have hnn : 0 ≤ driftConstB tMin tMax c +
        (v * rMax + c * v * ‖q‖ + (tMax - tMin) * |Jk ω|) ^ 2 /
          (2 * (gammaMin tMax) ^ 2 * α * v ^ 2) :=
      add_nonneg (driftConstB_nonneg tMin tMax c) (by positivity)
    rw [Real.norm_of_nonneg hnn]
    exact hle.trans (le_abs_self _)
  let midTerm : Ω → ℝ := fun ω ↦ ((1 / vecDur w) / γPrev ω) *
    (-v * vecRew (VStar ω) + Jk ω * (vecDur (VStar ω) - vecDur w) + ⟪Qk ω, vecPen (VStar ω)⟫)
  let scoreV : Ω → ℝ := fun ω ↦
    -v * vecRew (VStar ω) + Jk ω * (vecDur (VStar ω) - vecDur w) + ⟪Qk ω, vecPen (VStar ω)⟫
  have hγPrev_bdd : ∀ ω : Ω, |(1 / vecDur w) / γPrev ω| ≤
      (1 / tMin) / gammaMin tMax := fun ω ↦ by
    have hγm := algGamma_mem_Icc htMin ht v α q (fun j ↦ A j ω) (k - 1)
    have hγMin_pos := gammaMin_pos (lt_of_lt_of_le htMin ht)
    have hw_pos : 0 < vecDur w := lt_of_lt_of_le htMin hw_dur.1
    rw [abs_of_nonneg (div_nonneg (by positivity) (lt_of_lt_of_le hγMin_pos hγm.1).le)]
    exact div_le_div₀ (by positivity) (one_div_le_one_div_of_le htMin hw_dur.1) hγMin_pos hγm.1
  have hrew_V_int : Integrable (fun ω ↦ vecRew (VStar ω)) P := by
    simpa only [vecRewCLM_apply] using (vecRewCLM n).integrable_comp hV_int
  have hdur_V_int : Integrable (fun ω ↦ vecDur (VStar ω)) P := by
    simpa only [vecDurCLM_apply] using (vecDurCLM n).integrable_comp hV_int
  have hpen_V_int : Integrable (fun ω ↦ vecPen (VStar ω)) P := by
    simpa only [vecPenCLM_apply] using (vecPenCLM n).integrable_comp hV_int
  have hrew_int : Integrable (fun ω ↦ -v * vecRew (VStar ω)) P := hrew_V_int.const_mul (-v)
  have hdur_diff_int : Integrable (fun ω ↦ vecDur (VStar ω) - vecDur w) P :=
    hdur_V_int.sub (integrable_const (vecDur w))
  have hJdur_int : Integrable (fun ω ↦ Jk ω * (vecDur (VStar ω) - vecDur w)) P := by
    refine hdur_diff_int.bdd_mul
      (c := v * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α))
      (hJk_sm.mono hm_le).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hJm := algJ_mem_Icc (hIID.isBoundedTaskSeq ω) hv hα hq k
    rw [Real.norm_of_nonneg hJm.1]; exact hJm.2
  have hQpen_int : Integrable (fun ω ↦ ⟪Qk ω, vecPen (VStar ω)⟫) P := by
    refine Integrable.mono' (hpen_V_int.norm.const_mul (v * ‖q‖))
      ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).measurable.comp
        ((hQk_sm.mono hm_le).measurable.prodMk
          (measurable_vecPen.comp (isDecisionVec_iff.mp hV_dec).1))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_algQ_le tMin tMax α hv.le hq _ k) (norm_nonneg _))
  have hscore_int : Integrable scoreV P := (hrew_int.add hJdur_int).add hQpen_int
  have hmid_int : Integrable midTerm P :=
    hscore_int.bdd_mul (hratio_sm.mono hm_le).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hγPrev_bdd ω)
  have hquad_int : Integrable (fun ω ↦
      (1 / vecDur w - γPrev ω) ^ 2 - (1 / vecDur w - γk ω) ^ 2) P :=
    integrable_algGamma_quad_diff hIID v α q (1 / vecDur w) k
  have hlhs_int : Integrable (fun ω ↦
      lyapunovDrift (algQ tMin tMax v α q (fun j ↦ A j ω))
        (algJ tMin tMax v α q (fun j ↦ A j ω)) k -
      v * vecRew (algDecision tMin tMax v α q (fun j ↦ A j ω) k)) P :=
    (integrable_algLyapunovDrift hIID hv hα hq hk).sub
      ((integrable_algVecRew hIID v α q hk).const_mul v)
  let rhsPt : Ω → ℝ := fun ω ↦
    (driftConstB tMin tMax c +
      (v * rMax + c * v * ‖q‖ + (tMax - tMin) * |Jk ω|) ^ 2 /
        (2 * (gammaMin tMax) ^ 2 * α * v ^ 2)) +
    midTerm ω +
    (α * v ^ 2 / 2) * ((1 / vecDur w - γPrev ω) ^ 2 - (1 / vecDur w - γk ω) ^ 2)
  have hrhs_int : Integrable rhsPt P :=
    (htail_int.add hmid_int).add (hquad_int.const_mul (α * v ^ 2 / 2))
  have hpt : ∀ ω : Ω,
      lyapunovDrift (algQ tMin tMax v α q (fun j ↦ A j ω))
        (algJ tMin tMax v α q (fun j ↦ A j ω)) k -
      v * vecRew (algDecision tMin tMax v α q (fun j ↦ A j ω) k) ≤ rhsPt ω := fun ω ↦ by
    have h1 := alg_drift_plus_penalty_le (hIID.isBoundedTaskSeq ω) hv hα hq hk
      ((isDecisionVec_iff.mp hV_dec).2 ω) hγStar
    rw [one_div_one_div] at h1
    dsimp only [rhsPt, midTerm, Qk, Jk, γPrev, γk]
    linarith
  have hce_mono := condExp_mono (m := historyMeasurableSpace A k) hlhs_int hrhs_int
    (Filter.Eventually.of_forall hpt)
  have hce_dur : P[fun ω ↦ vecDur (VStar ω) | historyMeasurableSpace A k] =ᵐ[P]
      fun _ ↦ vecDur w := by
    have h := ((vecDurCLM n).comp_condExp_comm (m := historyMeasurableSpace A k) hV_int).symm
    filter_upwards [h, hV_ce] with ω h1 h2
    change P[(vecDurCLM n) ∘ VStar | historyMeasurableSpace A k] ω =
        (vecDurCLM n) (P[VStar | historyMeasurableSpace A k] ω) at h1
    simpa only [Function.comp_def, vecDurCLM_apply, h2] using h1
  have hce_rew : P[fun ω ↦ vecRew (VStar ω) | historyMeasurableSpace A k] =ᵐ[P]
      fun _ ↦ vecRew w := by
    have h := ((vecRewCLM n).comp_condExp_comm (m := historyMeasurableSpace A k) hV_int).symm
    filter_upwards [h, hV_ce] with ω h1 h2
    change P[(vecRewCLM n) ∘ VStar | historyMeasurableSpace A k] ω =
        (vecRewCLM n) (P[VStar | historyMeasurableSpace A k] ω) at h1
    simpa only [Function.comp_def, vecRewCLM_apply, h2] using h1
  have hce_pen : P[fun ω ↦ vecPen (VStar ω) | historyMeasurableSpace A k] =ᵐ[P]
      fun _ ↦ vecPen w := by
    have h := ((vecPenCLM n).comp_condExp_comm (m := historyMeasurableSpace A k) hV_int).symm
    filter_upwards [h, hV_ce] with ω h1 h2
    change P[(vecPenCLM n) ∘ VStar | historyMeasurableSpace A k] ω =
        (vecPenCLM n) (P[VStar | historyMeasurableSpace A k] ω) at h1
    simpa only [Function.comp_def, vecPenCLM_apply, h2] using h1
  have hce_inner : P[fun ω ↦ ⟪Qk ω, vecPen (VStar ω)⟫ | historyMeasurableSpace A k] =ᵐ[P]
      fun ω ↦ ⟪Qk ω, vecPen w⟫ := by
    have hp := condExp_bilin_of_stronglyMeasurable_left
      (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      hQk_sm hQpen_int hpen_V_int
    filter_upwards [hp, hce_pen] with ω h1 h2
    change P[fun ω' ↦ ⟪Qk ω', vecPen (VStar ω')⟫ | historyMeasurableSpace A k] ω =
      ⟪Qk ω, P[fun ω' ↦ vecPen (VStar ω') | historyMeasurableSpace A k] ω⟫ at h1
    rw [h1, h2]
  have hce_Jdur : P[fun ω ↦ Jk ω * (vecDur (VStar ω) - vecDur w) | historyMeasurableSpace A k] =ᵐ[P]
      fun _ ↦ 0 := by
    have hp := condExp_mul_of_stronglyMeasurable_left hJk_sm hJdur_int hdur_diff_int
    have hsub := condExp_sub hdur_V_int (integrable_const (vecDur w)) (historyMeasurableSpace A k)
    have hcst : P[fun _ : Ω ↦ vecDur w | historyMeasurableSpace A k] = fun _ ↦ vecDur w :=
      condExp_const hm_le (vecDur w)
    filter_upwards [hp, hsub, hce_dur] with ω h1 h2 h3
    change P[fun ω' ↦ Jk ω' * (vecDur (VStar ω') - vecDur w) | historyMeasurableSpace A k] ω =
        Jk ω * P[fun ω' ↦ vecDur (VStar ω') - vecDur w | historyMeasurableSpace A k] ω at h1
    change P[fun ω' ↦ vecDur (VStar ω') - vecDur w | historyMeasurableSpace A k] ω =
        P[fun ω' ↦ vecDur (VStar ω') | historyMeasurableSpace A k] ω -
          P[fun _ : Ω ↦ vecDur w | historyMeasurableSpace A k] ω at h2
    rw [h1, h2, h3, hcst]; ring
  have hce_rew_s : P[fun ω ↦ -v * vecRew (VStar ω) | historyMeasurableSpace A k] =ᵐ[P]
      fun _ ↦ -v * vecRew w := by
    have hfun : (fun ω ↦ -v * vecRew (VStar ω)) = (-v) • fun ω ↦ vecRew (VStar ω) := by
      ext ω; exact smul_eq_mul (-v) _
    filter_upwards [condExp_smul (-v) (fun ω ↦ vecRew (VStar ω)) (historyMeasurableSpace A k),
      hce_rew] with ω h1 h2
    have h1' : P[fun ω' ↦ -v * vecRew (VStar ω') | historyMeasurableSpace A k] ω =
        -v * P[fun ω' ↦ vecRew (VStar ω') | historyMeasurableSpace A k] ω := by
      simpa only [hfun, Pi.smul_apply, smul_eq_mul] using h1
    rw [h1', h2]
  have hce_score : P[scoreV | historyMeasurableSpace A k] =ᵐ[P]
      fun ω ↦ -v * vecRew w + ⟪Qk ω, vecPen w⟫ := by
    have hsEq : scoreV = ((fun ω ↦ -v * vecRew (VStar ω)) +
        fun ω ↦ Jk ω * (vecDur (VStar ω) - vecDur w)) +
        fun ω ↦ ⟪Qk ω, vecPen (VStar ω)⟫ := by
      ext ω; rfl
    have ha1 := condExp_add (hrew_int.add hJdur_int) hQpen_int (historyMeasurableSpace A k)
    have ha2 := condExp_add hrew_int hJdur_int (historyMeasurableSpace A k)
    filter_upwards [ha1, ha2, hce_rew_s, hce_Jdur, hce_inner] with ω h1 h2 h3 h4 h5
    rw [hsEq, h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5]; ring
  have hce_mid : P[midTerm | historyMeasurableSpace A k] =ᵐ[P]
      fun ω ↦ ((1 / vecDur w) / γPrev ω) * (-v * vecRew w + ⟪Qk ω, vecPen w⟫) := by
    have hp := condExp_mul_of_stronglyMeasurable_left hratio_sm hmid_int hscore_int
    filter_upwards [hp, hce_score] with ω h1 h2
    change P[midTerm | historyMeasurableSpace A k] ω =
      ((1 / vecDur w) / γPrev ω) * P[scoreV | historyMeasurableSpace A k] ω at h1
    rw [h1, h2]
  have hce_tail : P[fun ω ↦ driftConstB tMin tMax c +
      (v * rMax + c * v * ‖q‖ + (tMax - tMin) * |Jk ω|) ^ 2 /
        (2 * (gammaMin tMax) ^ 2 * α * v ^ 2) | historyMeasurableSpace A k] =
      fun ω ↦ driftConstB tMin tMax c +
        (v * rMax + c * v * ‖q‖ + (tMax - tMin) * |Jk ω|) ^ 2 /
          (2 * (gammaMin tMax) ^ 2 * α * v ^ 2) :=
    condExp_of_stronglyMeasurable hm_le htail_sm htail_int
  have hce_quad : P[fun ω ↦ (α * v ^ 2 / 2) *
      ((1 / vecDur w - γPrev ω) ^ 2 - (1 / vecDur w - γk ω) ^ 2) | historyMeasurableSpace A k] =ᵐ[P]
      fun ω ↦ (α * v ^ 2 / 2) * P[fun ω' ↦ (1 / vecDur w - γPrev ω') ^ 2 -
        (1 / vecDur w - γk ω') ^ 2 | historyMeasurableSpace A k] ω := by
    have hfun : (fun ω ↦ (α * v ^ 2 / 2) *
        ((1 / vecDur w - γPrev ω) ^ 2 - (1 / vecDur w - γk ω) ^ 2)) =
        (α * v ^ 2 / 2) • fun ω ↦ (1 / vecDur w - γPrev ω) ^ 2 - (1 / vecDur w - γk ω) ^ 2 := by
      ext ω; exact smul_eq_mul _ _
    filter_upwards [condExp_smul (α * v ^ 2 / 2)
        (fun ω ↦ (1 / vecDur w - γPrev ω) ^ 2 - (1 / vecDur w - γk ω) ^ 2)
        (historyMeasurableSpace A k)] with ω h1
    simpa only [hfun, Pi.smul_apply, smul_eq_mul] using h1
  have ha_rhs1 := condExp_add (htail_int.add hmid_int) (hquad_int.const_mul (α * v ^ 2 / 2))
    (historyMeasurableSpace A k)
  have ha_rhs2 := condExp_add htail_int hmid_int (historyMeasurableSpace A k)
  filter_upwards [hce_mono, ha_rhs1, ha_rhs2, hce_mid, hce_quad] with ω hm1 ha1 ha2 hmid hquad
  change P[rhsPt | historyMeasurableSpace A k] ω = _ at ha1
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hce_tail, hmid, hquad] at hm1
  dsimp only [Qk, Jk, γPrev, γk] at hm1
  linarith [hm1]

/-- Conditional expected drift-plus-penalty bound given $H[k]$ compared against any closure point
$w^* = (t^*, r^*, y^*) \in \overline{\Gamma}$ at task $k \ge 1$. -/
theorem condExp_alg_drift_plus_penalty_le_of_mem_closure_expectationSet [IsProbabilityMeasure P]
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {v α : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 1 ≤ k)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hwStar : wStar ∈ closure (expectationSet P A)) :
    P[fun ω ↦
        lyapunovDrift (algQ tMin tMax v α q (fun j ↦ A j ω))
          (algJ tMin tMax v α q (fun j ↦ A j ω)) k -
        v * vecRew (algDecision tMin tMax v α q (fun j ↦ A j ω) k) |
      historyMeasurableSpace A k] ≤ᵐ[P]
      fun ω ↦
        driftConstB tMin tMax c +
        ((1 / vecDur wStar) / algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1)) *
          (-v * vecRew wStar + ⟪algQ tMin tMax v α q (fun j ↦ A j ω) k, vecPen wStar⟫) +
        (α * v ^ 2 / 2) *
          P[fun ω' ↦
            (1 / vecDur wStar - algGamma tMin tMax v α q (fun j ↦ A j ω') (k - 1)) ^ 2 -
            (1 / vecDur wStar - algGamma tMin tMax v α q (fun j ↦ A j ω') k) ^ 2 |
            historyMeasurableSpace A k] ω +
        (v * rMax + c * v * ‖q‖ +
          (tMax - tMin) * |algJ tMin tMax v α q (fun j ↦ A j ω) k|) ^ 2 /
          (2 * (gammaMin tMax) ^ 2 * α * v ^ 2) := by
  rcases isBoundConstants_iff.mp (isIIDRenewalSeq_iff.mp hIID).1 with ⟨htMin, _, _, _, _, _⟩
  obtain ⟨wSeq, hwSeq_mem, hwSeq_lim⟩ := mem_closure_iff_seq_limit.mp hwStar
  set γPrev : Ω → ℝ := fun ω ↦ algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1)
  set γk : Ω → ℝ := fun ω ↦ algGamma tMin tMax v α q (fun j ↦ A j ω) k
  have hdiff_int : Integrable (fun ω ↦ γk ω - γPrev ω) P :=
    (integrable_algGamma hIID v α q k).sub (integrable_algGamma hIID v α q (k - 1))
  have hsq_int : Integrable (fun ω ↦ γPrev ω ^ 2 - γk ω ^ 2) P :=
    (integrable_algGamma_sq hIID v α q (k - 1)).sub (integrable_algGamma_sq hIID v α q k)
  have hexpand : ∀ x : ℝ,
      P[fun ω' ↦ (x - γPrev ω') ^ 2 - (x - γk ω') ^ 2 | historyMeasurableSpace A k] =ᵐ[P]
        fun ω ↦ (2 * x) * P[fun ω' ↦ γk ω' - γPrev ω' | historyMeasurableSpace A k] ω +
          P[fun ω' ↦ γPrev ω' ^ 2 - γk ω' ^ 2 | historyMeasurableSpace A k] ω := fun x ↦ by
    have hfun : (fun ω' ↦ (x - γPrev ω') ^ 2 - (x - γk ω') ^ 2) =
        (2 * x) • (fun ω' ↦ γk ω' - γPrev ω') + fun ω' ↦ γPrev ω' ^ 2 - γk ω' ^ 2 := by
      ext ω'; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun]
    filter_upwards [condExp_add (hdiff_int.smul (2 * x)) hsq_int (historyMeasurableSpace A k),
      condExp_smul (2 * x) (fun ω' ↦ γk ω' - γPrev ω') (historyMeasurableSpace A k)] with
      ω ha hm
    change P[((2 * x) • fun ω' ↦ γk ω' - γPrev ω') + fun ω' ↦ γPrev ω' ^ 2 - γk ω' ^ 2 |
        historyMeasurableSpace A k] ω =
        P[(2 * x) • fun ω' ↦ γk ω' - γPrev ω' | historyMeasurableSpace A k] ω +
          P[fun ω' ↦ γPrev ω' ^ 2 - γk ω' ^ 2 | historyMeasurableSpace A k] ω at ha
    change P[(2 * x) • fun ω' ↦ γk ω' - γPrev ω' | historyMeasurableSpace A k] ω =
        (2 * x) * P[fun ω' ↦ γk ω' - γPrev ω' | historyMeasurableSpace A k] ω at hm
    rw [ha, hm]
  filter_upwards [ae_all_iff.mpr fun j ↦
      condExp_alg_drift_plus_penalty_le_of_mem_expectationSet hIID hv hα hq hk (hwSeq_mem j),
    ae_all_iff.mpr fun j ↦ hexpand (1 / vecDur (wSeq j)),
    hexpand (1 / vecDur wStar)] with ω hle hex_j hex_star
  have hdur_ne : vecDur wStar ≠ 0 :=
    (lt_of_lt_of_le htMin (vecDur_mem_Icc_of_mem_closure_expectationSet hIID hwStar).1).ne'
  set d1 := P[fun ω' ↦ γk ω' - γPrev ω' | historyMeasurableSpace A k] ω
  set d2 := P[fun ω' ↦ γPrev ω' ^ 2 - γk ω' ^ 2 | historyMeasurableSpace A k] ω
  set Qk := algQ tMin tMax v α q (fun j ↦ A j ω) k
  set tail := (v * rMax + c * v * ‖q‖ +
      (tMax - tMin) * |algJ tMin tMax v α q (fun j ↦ A j ω) k|) ^ 2 /
      (2 * (gammaMin tMax) ^ 2 * α * v ^ 2)
  let F : EuclideanSpace ℝ (Fin (n + 2)) → ℝ := fun z ↦
    driftConstB tMin tMax c +
      ((1 / vecDur z) / γPrev ω) * (-v * vecRew z + ⟪Qk, vecPen z⟫) +
      (α * v ^ 2 / 2) * ((2 * (1 / vecDur z)) * d1 + d2) + tail
  have hinv_tendsto : Tendsto (fun j ↦ 1 / vecDur (wSeq j)) atTop (𝓝 (1 / vecDur wStar)) :=
    tendsto_const_nhds.div ((continuous_vecDur.tendsto wStar).comp hwSeq_lim) hdur_ne
  have hF_tendsto : Tendsto (fun j ↦ F (wSeq j)) atTop (𝓝 (F wStar)) := by
    have hscore_t : Tendsto (fun j ↦ -v * vecRew (wSeq j) + ⟪Qk, vecPen (wSeq j)⟫) atTop
        (𝓝 (-v * vecRew wStar + ⟪Qk, vecPen wStar⟫)) :=
      (tendsto_const_nhds.mul ((continuous_vecRew.tendsto wStar).comp hwSeq_lim)).add
        ((continuous_const.inner continuous_vecPen).tendsto wStar |>.comp hwSeq_lim)
    have hmid_t := (hinv_tendsto.div_const (γPrev ω)).mul hscore_t
    have hquad_t : Tendsto (fun j ↦ (α * v ^ 2 / 2) * ((2 * (1 / vecDur (wSeq j))) * d1 + d2))
        atTop (𝓝 ((α * v ^ 2 / 2) * ((2 * (1 / vecDur wStar)) * d1 + d2))) :=
      tendsto_const_nhds.mul
        (((tendsto_const_nhds.mul hinv_tendsto).mul_const d1).add tendsto_const_nhds)
    exact ((tendsto_const_nhds.add hmid_t).add hquad_t).add tendsto_const_nhds
  have hle_F : ∀ j : ℕ, P[fun ω' ↦
      lyapunovDrift (algQ tMin tMax v α q (fun i ↦ A i ω'))
        (algJ tMin tMax v α q (fun i ↦ A i ω')) k -
      v * vecRew (algDecision tMin tMax v α q (fun i ↦ A i ω') k) |
        historyMeasurableSpace A k] ω ≤ F (wSeq j) :=
    fun j ↦ (hle j).trans_eq (by dsimp only [F, Qk, tail, γPrev, γk, d1, d2]; rw [hex_j j])
  exact (ge_of_tendsto hF_tendsto (Filter.Eventually.of_forall hle_F)).trans_eq
    (by dsimp only [F, Qk, tail, γPrev, γk, d1, d2]; rw [hex_star])

/-- Conditional expected drift-plus-penalty bound given $H[k]$ for any feasible solution
$w^* = (t^*, r^*, y^*) \in \overline{\Gamma}$ with $y_i^* \le 0$ at task $k \ge 1$. -/
theorem condExp_alg_drift_plus_penalty_le_of_isDetFeasible [IsProbabilityMeasure P]
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hFeas : IsDetFeasible (expectationSet P A) wStar)
    {v α : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 1 ≤ k) :
    P[fun ω ↦
        lyapunovDrift (algQ tMin tMax v α q (fun j ↦ A j ω))
          (algJ tMin tMax v α q (fun j ↦ A j ω)) k -
        v * vecRew (algDecision tMin tMax v α q (fun j ↦ A j ω) k) |
      historyMeasurableSpace A k] ≤ᵐ[P]
      fun ω ↦
        driftConstB tMin tMax c +
        (-v * (vecRew wStar / vecDur wStar)) /
          algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1) +
        (α * v ^ 2 / 2) *
          P[fun ω' ↦
            (1 / vecDur wStar - algGamma tMin tMax v α q (fun j ↦ A j ω') (k - 1)) ^ 2 -
            (1 / vecDur wStar - algGamma tMin tMax v α q (fun j ↦ A j ω') k) ^ 2 |
            historyMeasurableSpace A k] ω +
        (v * rMax + c * v * ‖q‖ +
          (tMax - tMin) * |algJ tMin tMax v α q (fun j ↦ A j ω) k|) ^ 2 /
          (2 * (gammaMin tMax) ^ 2 * α * v ^ 2) := by
  rcases isDetFeasible_iff.mp hFeas with ⟨hw_cl, hw_pen⟩
  rcases isBoundConstants_iff.mp (isIIDRenewalSeq_iff.mp hIID).1 with ⟨htMin, ht, _, _, _, _⟩
  have hdur_pos : 0 < vecDur wStar :=
    lt_of_lt_of_le htMin (vecDur_mem_Icc_of_mem_closure_expectationSet hIID hw_cl).1
  filter_upwards [condExp_alg_drift_plus_penalty_le_of_mem_closure_expectationSet
    hIID hv hα hq hk hw_cl] with ω hω
  have hγ_pos : 0 < algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1) :=
    lt_of_lt_of_le (gammaMin_pos (lt_of_lt_of_le htMin ht))
      (algGamma_mem_Icc htMin ht v α q (fun j ↦ A j ω) (k - 1)).1
  have hinner_le : ⟪algQ tMin tMax v α q (fun j ↦ A j ω) k, vecPen wStar⟫ ≤ 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hQi := (algQ_mem_Icc tMin tMax α (fun j ↦ A j ω) (mul_nonneg (hq i) hv.le) k).1
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_nonpos_of_nonpos_of_nonneg (hw_pen i) hQi
  have hcoeff_nn : 0 ≤ (1 / vecDur wStar) / algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1) :=
    div_nonneg (by positivity) hγ_pos.le
  have hterm_le :
      ((1 / vecDur wStar) / algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1)) *
        (-v * vecRew wStar + ⟪algQ tMin tMax v α q (fun j ↦ A j ω) k, vecPen wStar⟫) ≤
      (-v * (vecRew wStar / vecDur wStar)) /
        algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1) := by
    have hlin : -v * vecRew wStar + ⟪algQ tMin tMax v α q (fun j ↦ A j ω) k, vecPen wStar⟫ ≤
        -v * vecRew wStar := by linarith
    refine (mul_le_mul_of_nonneg_left hlin hcoeff_nn).trans_eq ?_
    have hdur_ne : vecDur wStar ≠ 0 := hdur_pos.ne'
    field_simp [hdur_ne]
  linarith

/-- Conditional expected drift-plus-penalty bound given $H[k]$ for an optimal solution
$w^* = (t^*, r^*, y^*) \in \overline{\Gamma}$ with optimal objective value
$\theta^* = r^* / t^*$ at task $k \ge 1$. -/
theorem condExp_alg_drift_plus_penalty_le [IsProbabilityMeasure P]
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hOpt : IsDetOptimal (expectationSet P A) wStar)
    {v α : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 1 ≤ k) :
    P[fun ω ↦
        lyapunovDrift (algQ tMin tMax v α q (fun j ↦ A j ω))
          (algJ tMin tMax v α q (fun j ↦ A j ω)) k -
        v * vecRew (algDecision tMin tMax v α q (fun j ↦ A j ω) k) |
      historyMeasurableSpace A k] ≤ᵐ[P]
      fun ω ↦
        driftConstB tMin tMax c +
        (-v * (vecRew wStar / vecDur wStar)) /
          algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1) +
        (α * v ^ 2 / 2) *
          P[fun ω' ↦
            (1 / vecDur wStar - algGamma tMin tMax v α q (fun j ↦ A j ω') (k - 1)) ^ 2 -
            (1 / vecDur wStar - algGamma tMin tMax v α q (fun j ↦ A j ω') k) ^ 2 |
            historyMeasurableSpace A k] ω +
        (v * rMax + c * v * ‖q‖ +
          (tMax - tMin) * |algJ tMin tMax v α q (fun j ↦ A j ω) k|) ^ 2 /
          (2 * (gammaMin tMax) ^ 2 * α * v ^ 2) :=
  condExp_alg_drift_plus_penalty_le_of_isDetFeasible hIID (isDetOptimal_iff.mp hOpt).1 hv hα hq hk

end StochasticDrift

end

end Papers.arxiv_2401_07170
