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

public import Papers.arxiv_2401_07170.ExpectedDrift
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

/-!
# Sample-Path Almost-Sure Reward Guarantee (`arXiv:2401.07170v1`)

This module formalizes Section IV-D (Lemma 7) of Michael J. Neely, *"Adaptive Optimization for
Stochastic Renewal Systems"* (`arXiv:2401.07170v1`, compiled from `adaptive-renewals-v11.tex`),
proving via a bounded martingale-difference strong law of large numbers that the sample-path
reward-per-unit-time ratio almost surely satisfies
$\liminf_{m \to \infty} \overline{R}[m] / \overline{T}[m] \ge r^* / t^* - d_1 / v$, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2401_07170.ae_liminf_alg_reward_ratio_ge_of_isDetFeasible`,
  `Papers.arxiv_2401_07170.ae_liminf_alg_reward_ratio_ge`: almost-sure sample-path $\liminf$
  reward-per-unit-time lower bound.

## Source correspondence

* Section IV-D Lemma 7 (`\eqref{eq:martingale}`–`\eqref{eq:G2sure}`), lines 820–896 of
  `adaptive-renewals-v11.tex`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2401_07170

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

noncomputable section

section SamplePathLimit

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
  {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ} {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ}

/-- Almost-sure sample-path lower bound
$\liminf_{m \to \infty} \overline{R}[m] / \overline{T}[m] \ge r^* / t^* - d_1 / v$ for any
feasible deterministic solution $w^* = (t^*, r^*, y^*) \in \overline{\Gamma}$. -/
theorem ae_liminf_alg_reward_ratio_ge_of_isDetFeasible [IsProbabilityMeasure P]
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hFeas : IsDetFeasible (expectationSet P A) wStar)
    {v α : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) :
    ∀ᵐ ω ∂P,
      vecRew wStar / vecDur wStar - constD1 tMin tMax rMax c v α q yMin / v ≤
        Filter.liminf (fun m : ℕ ↦
          prefixAvg (fun k ↦ vecRew (algDecision tMin tMax v α q (fun j ↦ A j ω) k)) m /
          prefixAvg (fun k ↦ vecDur (algDecision tMin tMax v α q (fun j ↦ A j ω) k)) m) atTop := by
  have hc := (isIIDRenewalSeq_iff.mp hIID).1
  have hA := (isIIDRenewalSeq_iff.mp hIID).2.1
  rcases isBoundConstants_iff.mp hc with ⟨htMin, ht, hrMax, _, _, _⟩
  rcases isDetFeasible_iff.mp hFeas with ⟨hw_cl, _⟩
  set θStar := vecRew wStar / vecDur wStar
  set tStar := vecDur wStar
  set β := constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α
  have hβ_nn : 0 ≤ β := add_nonneg (constBeta1_nonneg hc hq) (constBeta2_nonneg hc hv hα)
  have hθ_nn : 0 ≤ θStar :=
    div_nonneg (vecRew_mem_Icc_of_mem_closure_expectationSet hIID hw_cl).1
      (lt_of_lt_of_le htMin (vecDur_mem_Icc_of_mem_closure_expectationSet hIID hw_cl).1).le
  have hγStar_mem := inv_mem_gamma_Icc htMin
    (vecDur_mem_Icc_of_mem_closure_expectationSet hIID hw_cl)
  let ℱ := historyFiltration A hA
  let X : ℕ → Ω → ℝ := fun k ω ↦
    lyapunovDrift (algQ tMin tMax v α q (fun i ↦ A i ω))
      (algJ tMin tMax v α q (fun i ↦ A i ω)) k -
    v * vecRew (algDecision tMin tMax v α q (fun i ↦ A i ω) k) -
    (α * v ^ 2 / 2) *
      ((1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) (k - 1)) ^ 2 -
        (1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) k) ^ 2)
  set BL := (1 / 2) * (v * ‖q‖) ^ 2 + (1 / 2) * (v * β) ^ 2
  set BG := (α * v ^ 2 / 2) * (gammaMax tMin - gammaMin tMax) ^ 2
  set BX := BL + v * rMax + BG
  have hX_sm : ∀ j : ℕ, StronglyMeasurable[ℱ (j + 1)] (X (j + 1)) := fun j ↦ by
    rw [historyFiltration_apply, show j + 1 + 1 = j + 2 by omega]
    have hL1 := (stronglyMeasurable_algLyapunovL_history (tMin := tMin) (tMax := tMax)
      (A := A) v α q (k := j + 1) (by omega)).mono
      (historyMeasurableSpace_mono A (by omega : j + 1 ≤ j + 2))
    have hL2 := stronglyMeasurable_algLyapunovL_history (tMin := tMin) (tMax := tMax)
      (A := A) v α q (k := j + 2) (by omega)
    have hdrift : StronglyMeasurable[historyMeasurableSpace A (j + 2)]
        (fun ω ↦ lyapunovDrift (algQ tMin tMax v α q (fun i ↦ A i ω))
          (algJ tMin tMax v α q (fun i ↦ A i ω)) (j + 1)) := by
      have heq : (fun ω ↦ lyapunovDrift (algQ tMin tMax v α q (fun i ↦ A i ω))
            (algJ tMin tMax v α q (fun i ↦ A i ω)) (j + 1)) =
          fun ω ↦ lyapunovL (algQ tMin tMax v α q (fun i ↦ A i ω))
              (algJ tMin tMax v α q (fun i ↦ A i ω)) (j + 2) -
            lyapunovL (algQ tMin tMax v α q (fun i ↦ A i ω))
              (algJ tMin tMax v α q (fun i ↦ A i ω)) (j + 1) :=
        funext fun _ ↦ lyapunovDrift_def _ _ (j + 1)
      rw [heq]
      exact hL2.sub hL1
    have hrew : StronglyMeasurable[historyMeasurableSpace A (j + 2)]
        (fun ω ↦ v * vecRew (algDecision tMin tMax v α q (fun i ↦ A i ω) (j + 1))) :=
      (measurable_vecRew.comp
        (measurable_algDecision_history tMin tMax v α q A
          (k := j + 1) (by omega))).stronglyMeasurable.const_mul v
    have hγ0 := ((measurable_algGamma_history tMin tMax v α q A j).mono
      (historyMeasurableSpace_mono A (by omega : j + 1 ≤ j + 2)) le_rfl).stronglyMeasurable
    have hγ1 := (measurable_algGamma_history tMin tMax v α q A (j + 1)).stronglyMeasurable
    have hcst : StronglyMeasurable[historyMeasurableSpace A (j + 2)]
        (fun _ : Ω ↦ 1 / tStar) := stronglyMeasurable_const
    have hquad : StronglyMeasurable[historyMeasurableSpace A (j + 2)]
        (fun ω ↦ (α * v ^ 2 / 2) *
          ((1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) j) ^ 2 -
            (1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) (j + 1)) ^ 2)) :=
      (((hcst.sub hγ0).pow 2).sub ((hcst.sub hγ1).pow 2)).const_mul (α * v ^ 2 / 2)
    have hXeq : X (j + 1) = fun ω ↦
        (lyapunovDrift (algQ tMin tMax v α q (fun i ↦ A i ω))
          (algJ tMin tMax v α q (fun i ↦ A i ω)) (j + 1) -
        v * vecRew (algDecision tMin tMax v α q (fun i ↦ A i ω) (j + 1))) -
        (α * v ^ 2 / 2) *
          ((1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) j) ^ 2 -
            (1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) (j + 1)) ^ 2) := by
      funext ω; dsimp only [X]; simp only [Nat.add_sub_cancel]
    rw [hXeq]
    exact (hdrift.sub hrew).sub hquad
  have hX_bdd : ∀ j : ℕ, ∀ ω : Ω, ‖X (j + 1) ω‖ ≤ BX := fun j ω ↦ by
    have hL_hi1 := lyapunovL_alg_le (hIID.isBoundedTaskSeq ω) hv hα hq (j + 2)
    have hL_hi0 := lyapunovL_alg_le (hIID.isBoundedTaskSeq ω) hv hα hq (j + 1)
    have hL_lo1 := lyapunovL_nonneg (algQ tMin tMax v α q (fun i ↦ A i ω))
      (algJ tMin tMax v α q (fun i ↦ A i ω)) (j + 2)
    have hL_lo0 := lyapunovL_nonneg (algQ tMin tMax v α q (fun i ↦ A i ω))
      (algJ tMin tMax v α q (fun i ↦ A i ω)) (j + 1)
    have hdr_abs : |lyapunovDrift (algQ tMin tMax v α q (fun i ↦ A i ω))
        (algJ tMin tMax v α q (fun i ↦ A i ω)) (j + 1)| ≤ BL := by
      rw [lyapunovDrift_def, show j + 1 + 1 = j + 2 by omega]
      refine abs_le.mpr ⟨?_, ?_⟩ <;> dsimp only [BL, β] <;> linarith
    rcases isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision v α q
      (hIID.isBoundedTaskSeq ω) (by omega : 1 ≤ j + 1)) with ⟨_, _, hr1, hr2, _⟩
    have hr_abs : |v * vecRew (algDecision tMin tMax v α q (fun i ↦ A i ω) (j + 1))| ≤
        v * rMax := by
      rw [abs_of_nonneg (mul_nonneg hv.le hr1)]; exact mul_le_mul_of_nonneg_left hr2 hv.le
    have hsq0 := sq_sub_le_gamma_span hγStar_mem
      (algGamma_mem_Icc htMin ht v α q (fun i ↦ A i ω) j)
    have hsq1 := sq_sub_le_gamma_span hγStar_mem
      (algGamma_mem_Icc htMin ht v α q (fun i ↦ A i ω) (j + 1))
    have hq_abs : |(α * v ^ 2 / 2) *
        ((1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) j) ^ 2 -
          (1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) (j + 1)) ^ 2)| ≤ BG := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < α * v ^ 2 / 2)]
      have h0nn : 0 ≤ (1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) j) ^ 2 := sq_nonneg _
      have h1nn : 0 ≤ (1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) (j + 1)) ^ 2 :=
        sq_nonneg _
      have hd_abs : |(1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) j) ^ 2 -
          (1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) (j + 1)) ^ 2| ≤
          (gammaMax tMin - gammaMin tMax) ^ 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_left hd_abs (by positivity)
    rw [Real.norm_eq_abs]; dsimp only [X]; simp only [Nat.add_sub_cancel]
    have ht1 := abs_sub (lyapunovDrift (algQ tMin tMax v α q (fun i ↦ A i ω))
        (algJ tMin tMax v α q (fun i ↦ A i ω)) (j + 1) -
      v * vecRew (algDecision tMin tMax v α q (fun i ↦ A i ω) (j + 1)))
      ((α * v ^ 2 / 2) * ((1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) j) ^ 2 -
        (1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) (j + 1)) ^ 2))
    have ht2 := abs_sub (lyapunovDrift (algQ tMin tMax v α q (fun i ↦ A i ω))
        (algJ tMin tMax v α q (fun i ↦ A i ω)) (j + 1))
      (v * vecRew (algDecision tMin tMax v α q (fun i ↦ A i ω) (j + 1)))
    dsimp only [BX]; linarith
  have hX_int : ∀ j : ℕ, Integrable (X (j + 1)) P := fun j ↦
    integrable_of_measurable_bdd ((hX_sm j).mono (ℱ.le (j + 1))).measurable (hX_bdd j)
  let d : ℕ → Ω → ℝ := fun j ω ↦ P[X (j + 1) | ℱ j] ω - X (j + 1) ω
  have hd_sm : ∀ j : ℕ, StronglyMeasurable[ℱ (j + 1)] (d j) := fun j ↦
    (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ j))).sub (hX_sm j)
  have hd_bdd : ∀ j : ℕ, ∀ᵐ ω ∂P, ‖d j ω‖ ≤ 2 * BX := fun j ↦ by
    filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm
      (Filter.Eventually.of_forall (hX_bdd j))] with ω hcω
    exact (norm_sub_le _ _).trans (by linarith [hX_bdd j ω])
  have hd_L2 : ∀ j : ℕ, MemLp (d j) 2 P := fun j ↦
    MemLp.of_bound ((hd_sm j).mono (ℱ.le (j + 1))).aestronglyMeasurable (2 * BX) (hd_bdd j)
  have hd_md : IsMartingaleDifference d ℱ P := isMartingaleDifference_iff.mpr
    ⟨hd_sm, fun j ↦ (hd_L2 j).integrable one_le_two, fun j ↦ by
      refine (condExp_sub integrable_condExp (hX_int j) (ℱ j)).trans ?_
      rw [condExp_of_stronglyMeasurable (ℱ.le j) stronglyMeasurable_condExp integrable_condExp]
      exact Filter.Eventually.of_forall fun _ ↦ sub_self _⟩
  have hd_sq_bdd : ∃ C : ℝ, ∀ j : ℕ, ∫ ω, ‖d j ω‖ ^ 2 ∂P ≤ C := ⟨(2 * BX) ^ 2, fun j ↦ by
    simpa using integral_mono_ae (hd_L2 j).integrable_norm_pow' (integrable_const ((2 * BX) ^ 2))
      ((hd_bdd j).mono fun ω hω ↦ sq_le_sq' (by linarith [norm_nonneg (d j ω)]) hω)⟩
  have hcond_step : ∀ j : ℕ, 1 ≤ j → ∀ᵐ ω ∂P,
      P[X (j + 1) | ℱ j] ω ≤ constD1 tMin tMax rMax c v α q yMin * tMin -
        v * θStar * vecDur (algDecision tMin tMax v α q (fun i ↦ A i ω) j) +
        v * θStar * (algJ tMin tMax v α q (fun i ↦ A i ω) (j + 1) -
          algJ tMin tMax v α q (fun i ↦ A i ω) j) := fun j hj ↦ by
    rw [historyFiltration_apply]
    let f1 : Ω → ℝ := fun ω ↦
      lyapunovDrift (algQ tMin tMax v α q (fun i ↦ A i ω))
        (algJ tMin tMax v α q (fun i ↦ A i ω)) (j + 1) -
      v * vecRew (algDecision tMin tMax v α q (fun i ↦ A i ω) (j + 1))
    let f2 : Ω → ℝ := fun ω ↦
      (1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) j) ^ 2 -
      (1 / tStar - algGamma tMin tMax v α q (fun i ↦ A i ω) (j + 1)) ^ 2
    have hdr_int : Integrable f1 P :=
      (integrable_algLyapunovDrift hIID hv hα hq (by omega)).sub
        ((integrable_algVecRew hIID v α q (by omega)).const_mul v)
    have hq_int : Integrable f2 P := by
      simpa only [f2, Nat.add_sub_cancel] using
        integrable_algGamma_quad_diff hIID v α q (1 / tStar) (j + 1)
    have hX_eq : X (j + 1) = f1 - (α * v ^ 2 / 2) • f2 := by
      funext ω'
      simp only [X, f1, f2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel]
    have hf1_sub := condExp_sub hdr_int (hq_int.smul (α * v ^ 2 / 2))
      (historyMeasurableSpace A (j + 1))
    have hf2_sm := condExp_smul (μ := P) (α * v ^ 2 / 2) f2 (historyMeasurableSpace A (j + 1))
    filter_upwards [hf1_sub, hf2_sm,
      condExp_alg_drift_plus_penalty_le_of_isDetFeasible hIID hFeas hv hα hq
        (k := j + 1) (by omega)] with ω hsub hcm hdpp
    have hsub' : P[X (j + 1) | historyMeasurableSpace A (j + 1)] ω =
        P[f1 | historyMeasurableSpace A (j + 1)] ω -
          (α * v ^ 2 / 2) * P[f2 | historyMeasurableSpace A (j + 1)] ω := by
      rw [hX_eq, hsub, Pi.sub_apply, hcm, Pi.smul_apply, smul_eq_mul]
    rw [hsub']
    simp only [Nat.add_sub_cancel] at hdpp
    have htail := dpp_tail_le_constD1_mul_tMin hc hv hα hq
      (algJ_mem_Icc (hIID.isBoundedTaskSeq ω) hv hα hq (j + 1))
    have hJinc := mul_le_mul_of_nonneg_left
      (sub_le_algJ_succ_sub tMin tMax v α q (fun i ↦ A i ω) hj) (mul_nonneg hv.le hθ_nn)
    have hinv_eq : (-v * θStar) / algGamma tMin tMax v α q (fun i ↦ A i ω) j =
        -v * θStar * vecDur (algDecision tMin tMax v α q (fun i ↦ A i ω) j) +
          v * θStar * (vecDur (algDecision tMin tMax v α q (fun i ↦ A i ω) j) -
            1 / algGamma tMin tMax v α q (fun i ↦ A i ω) j) := by ring
    change P[f1 | historyMeasurableSpace A (j + 1)] ω -
        (α * v ^ 2 / 2) * P[f2 | historyMeasurableSpace A (j + 1)] ω ≤ _
    dsimp only [f1, f2, tStar] at hdpp ⊢
    linarith
  filter_upwards [hd_md.ae_tendsto_inv_succ_smul_martingaleSum_zero hd_L2 hd_sq_bdd,
    ae_all_iff.mpr fun j : ℕ ↦ hcond_step (j + 1) (by omega)] with ω hω_slln hω_cond
  have hcond_j : ∀ j : ℕ, 1 ≤ j → P[X (j + 1) | ℱ j] ω ≤
      constD1 tMin tMax rMax c v α q yMin * tMin -
      v * θStar * vecDur (algDecision tMin tMax v α q (fun i ↦ A i ω) j) +
      v * θStar * (algJ tMin tMax v α q (fun i ↦ A i ω) (j + 1) -
        algJ tMin tMax v α q (fun i ↦ A i ω) j) := fun j hj ↦ by
    simpa [show j - 1 + 1 = j by omega] using hω_cond (j - 1)
  have hW_tendsto : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * martingaleSum d m ω) atTop (𝓝 0) := by
    have hscale : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 + (m : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hmul := hscale.mul (by simpa only [smul_eq_mul] using hω_slln)
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  let Rseq : ℕ → ℝ := fun k ↦ vecRew (algDecision tMin tMax v α q (fun j ↦ A j ω) k)
  let Tseq : ℕ → ℝ := fun k ↦ vecDur (algDecision tMin tMax v α q (fun j ↦ A j ω) k)
  let Lseq : ℕ → ℝ := fun k ↦
    lyapunovL (algQ tMin tMax v α q (fun j ↦ A j ω)) (algJ tMin tMax v α q (fun j ↦ A j ω)) k
  let Jseq : ℕ → ℝ := fun k ↦ algJ tMin tMax v α q (fun j ↦ A j ω) k
  let γseq : ℕ → ℝ := fun k ↦ algGamma tMin tMax v α q (fun j ↦ A j ω) k
  let G1 : ℕ → ℝ := fun m ↦ (m : ℝ)⁻¹ *
    (Lseq (1 + m) - Lseq 1 - (α * v ^ 2 / 2) * ((1 / tStar - γseq 0) ^ 2 -
      (1 / tStar - γseq m) ^ 2))
  let G2 : ℕ → ℝ := fun m ↦ (m : ℝ)⁻¹ *
    (P[X 1 | ℱ 0] ω + v * θStar * Tseq m + v * θStar * Jseq m)
  have hG1_zero : Tendsto G1 atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := BL + BG)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
    have hbd1 : |Lseq (1 + m) - Lseq 1 - (α * v ^ 2 / 2) *
        ((1 / tStar - γseq 0) ^ 2 - (1 / tStar - γseq m) ^ 2)| ≤ BL + BG := by
      have hL1 : Lseq (1 + m) ≤ BL :=
        (lyapunovL_alg_le (hIID.isBoundedTaskSeq ω) hv hα hq (1 + m)).trans_eq rfl
      have hL0 : Lseq 1 = 0 := by simp [Lseq, lyapunovL_def]
      have hLl : 0 ≤ Lseq (1 + m) :=
        lyapunovL_nonneg (algQ tMin tMax v α q (fun j ↦ A j ω))
          (algJ tMin tMax v α q (fun j ↦ A j ω)) (1 + m)
      have hsq0 := sq_sub_le_gamma_span hγStar_mem
        (algGamma_mem_Icc htMin ht v α q (fun j ↦ A j ω) 0)
      have hsqm := sq_sub_le_gamma_span hγStar_mem
        (algGamma_mem_Icc htMin ht v α q (fun j ↦ A j ω) m)
      have hLabs : |Lseq (1 + m) - Lseq 1| ≤ BL := abs_le.mpr ⟨by linarith, by linarith⟩
      have hGabs : |(α * v ^ 2 / 2) * ((1 / tStar - γseq 0) ^ 2 - (1 / tStar - γseq m) ^ 2)| ≤
          BG := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < α * v ^ 2 / 2)]
        exact mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith [sq_nonneg (1 / tStar - γseq 0)],
            by linarith [sq_nonneg (1 / tStar - γseq m)]⟩) (by positivity)
      linarith [abs_sub (Lseq (1 + m) - Lseq 1)
        ((α * v ^ 2 / 2) * ((1 / tStar - γseq 0) ^ 2 - (1 / tStar - γseq m) ^ 2))]
    exact (mul_le_mul_of_nonneg_left hbd1 (inv_nonneg.mpr hm_pos.le)).trans_eq (by ring)
  have hG2_zero : Tendsto G2 atTop (𝓝 0) := by
    set B2 := |P[X 1 | ℱ 0] ω| + v * θStar * tMax + v * θStar * (v * β)
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := B2)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hm_pos), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm_pos.le)
    rcases isBoundedTaskRow_iff.mp
      (isBoundedTaskRow_algDecision v α q (hIID.isBoundedTaskSeq ω) hm) with ⟨hd1, hd2, _⟩
    have hJm := algJ_mem_Icc (hIID.isBoundedTaskSeq ω) hv hα hq m
    have hTm_abs : |v * θStar * Tseq m| ≤ v * θStar * tMax := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hv.le hθ_nn) (htMin.le.trans hd1))]
      exact mul_le_mul_of_nonneg_left hd2 (mul_nonneg hv.le hθ_nn)
    have hJm_abs : |v * θStar * Jseq m| ≤ v * θStar * (v * β) := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hv.le hθ_nn) hJm.1)]
      exact mul_le_mul_of_nonneg_left hJm.2 (mul_nonneg hv.le hθ_nn)
    have ht1 := abs_add_le (P[X 1 | ℱ 0] ω + v * θStar * Tseq m) (v * θStar * Jseq m)
    have ht2 := abs_add_le (P[X 1 | ℱ 0] ω) (v * θStar * Tseq m)
    dsimp only [B2]; linarith
  let ratioSeq : ℕ → ℝ := fun m ↦ prefixAvg Rseq m / prefixAvg Tseq m
  have hratio_Icc : ∀ m : ℕ, 1 ≤ m → ratioSeq m ∈ Set.Icc 0 (rMax / tMin) := fun m hm ↦ by
    have hR_Icc : prefixAvg Rseq m ∈ Set.Icc 0 rMax := by
      rw [prefixAvg_eq_windowAvg]
      exact windowAvg_mem_Icc hm fun k hk ↦ by
        rcases isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision v α q
          (hIID.isBoundedTaskSeq ω) (Finset.mem_Ico.mp hk).1) with ⟨_, _, hr1, hr2, _⟩
        exact ⟨hr1, hr2⟩
    have hT_Icc : prefixAvg Tseq m ∈ Set.Icc tMin tMax := by
      rw [prefixAvg_eq_windowAvg]
      exact windowAvg_mem_Icc hm fun k hk ↦ by
        rcases isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision v α q
          (hIID.isBoundedTaskSeq ω) (Finset.mem_Ico.mp hk).1) with ⟨hd1, hd2, _⟩
        exact ⟨hd1, hd2⟩
    exact ⟨div_nonneg hR_Icc.1 (htMin.le.trans hT_Icc.1),
      (div_le_div_of_nonneg_left hR_Icc.1 htMin hT_Icc.1).trans
        (div_le_div_of_nonneg_right hR_Icc.2 htMin.le)⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop ratioSeq :=
    (isBoundedUnder_of_eventually_le <| eventually_atTop.mpr
      ⟨1, fun m hm ↦ (hratio_Icc m hm).2⟩).isCoboundedUnder_flip
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop ratioSeq :=
    ⟨0, eventually_map.mpr <| eventually_atTop.mpr ⟨1, fun m hm ↦ (hratio_Icc m hm).1⟩⟩
  let errSeq : ℕ → ℝ := fun m ↦
    |((m : ℝ)⁻¹ * martingaleSum d m ω) + G1 m - G2 m| / (v * tMin)
  have herr_zero : Tendsto errSeq atTop (𝓝 0) := by
    have hsum0 := ((hW_tendsto.add hG1_zero).sub hG2_zero).abs.div_const (v * tMin)
    simpa using hsum0
  let lbSeq : ℕ → ℝ := fun m ↦
    θStar - constD1 tMin tMax rMax c v α q yMin / v - errSeq m
  have hlb_tendsto : Tendsto lbSeq atTop
      (𝓝 (θStar - constD1 tMin tMax rMax c v α q yMin / v)) := by
    simpa using tendsto_const_nhds.sub herr_zero
  have hpt_ratio : ∀ m : ℕ, 1 ≤ m → lbSeq m ≤ ratioSeq m := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hX_avg : (m : ℝ)⁻¹ * (∑ j ∈ Finset.range m, X (j + 1) ω) =
        -v * prefixAvg Rseq m + G1 m := by
      have hterm : ∀ k : ℕ, X k ω = (Lseq (k + 1) - Lseq k) - v * Rseq k +
          (α * v ^ 2 / 2) * ((1 / tStar - γseq k) ^ 2 - (1 / tStar - γseq (k - 1)) ^ 2) :=
        fun k ↦ by dsimp only [X, Lseq, Rseq, γseq]; rw [lyapunovDrift_def]; ring
      have hG_tel : (∑ j ∈ Finset.range m,
          ((1 / tStar - γseq (j + 1)) ^ 2 - (1 / tStar - γseq j) ^ 2)) =
          (1 / tStar - γseq m) ^ 2 - (1 / tStar - γseq 0) ^ 2 := by
        rw [← Nat.Ico_zero_eq_range]
        simpa using sum_Ico_succ_sub_rg (fun j ↦ (1 / tStar - γseq j) ^ 2) 0 m
      have hsumX : (∑ j ∈ Finset.range m, X (j + 1) ω) =
          (Lseq (1 + m) - Lseq 1) - v * (∑ k ∈ Finset.Ico 1 (1 + m), Rseq k) +
          (α * v ^ 2 / 2) * ((1 / tStar - γseq m) ^ 2 - (1 / tStar - γseq 0) ^ 2) := by
        have hstep : ∀ j ∈ Finset.range m, X (j + 1) ω =
            (Lseq (j + 2) - Lseq (j + 1)) - v * Rseq (j + 1) +
              (α * v ^ 2 / 2) * ((1 / tStar - γseq (j + 1)) ^ 2 - (1 / tStar - γseq j) ^ 2) :=
          fun j _ ↦ by simpa only [Nat.add_sub_cancel] using hterm (j + 1)
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hG_tel]
        have hL_tel : (∑ j ∈ Finset.range m, (Lseq (j + 2) - Lseq (j + 1))) =
            Lseq (1 + m) - Lseq 1 := by
          have hL_eq : (∑ j ∈ Finset.range m, (Lseq (j + 2) - Lseq (j + 1))) =
              ∑ j ∈ Finset.Ico 0 (0 + m), (Lseq (j + 1 + 1) - Lseq (j + 1)) := by
            rw [Nat.zero_add, ← Nat.Ico_zero_eq_range]
          rw [hL_eq, sum_Ico_succ_sub_rg (fun j ↦ Lseq (j + 1)) 0 m, Nat.zero_add,
            Nat.add_comm m 1]
        have hR_re : (∑ j ∈ Finset.range m, Rseq (j + 1)) =
            ∑ k ∈ Finset.Ico 1 (1 + m), Rseq k := by
          simpa using (sum_Ico_shift_one Rseq 0 m).symm
        rw [hL_tel, hR_re]
      rw [hsumX]
      dsimp only [G1]
      rw [prefixAvg_def, smul_eq_mul]
      ring
    have hd1_nn : 0 ≤ constD1 tMin tMax rMax c v α q yMin * tMin := by
      rw [constD1_def, div_mul_cancel₀ _ htMin.ne']
      exact add_nonneg (driftConstB_nonneg tMin tMax c) (by positivity)
    have hce_avg : (m : ℝ)⁻¹ * (∑ j ∈ Finset.range m, P[X (j + 1) | ℱ j] ω) ≤
        -v * θStar * prefixAvg Tseq m + constD1 tMin tMax rMax c v α q yMin * tMin + G2 m := by
      rw [← Nat.Ico_zero_eq_range,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m) (fun j ↦ P[X (j + 1) | ℱ j] ω),
        show (0 + 1 : ℕ) = 1 by rfl]
      have hIco_le : (∑ j ∈ Finset.Ico 1 m, P[X (j + 1) | ℱ j] ω) ≤
          (m : ℝ) * (constD1 tMin tMax rMax c v α q yMin * tMin) -
          v * θStar * ((∑ k ∈ Finset.Ico 1 (1 + m), Tseq k) - Tseq m) +
          v * θStar * Jseq m := by
        calc (∑ j ∈ Finset.Ico 1 m, P[X (j + 1) | ℱ j] ω)
            ≤ ∑ j ∈ Finset.Ico 1 m, (constD1 tMin tMax rMax c v α q yMin * tMin -
                v * θStar * Tseq j + v * θStar * (Jseq (j + 1) - Jseq j)) :=
              Finset.sum_le_sum fun j hj ↦ hcond_j j (Finset.mem_Ico.mp hj).1
          _ = ((m - 1 : ℕ) : ℝ) * (constD1 tMin tMax rMax c v α q yMin * tMin) -
              v * θStar * (∑ j ∈ Finset.Ico 1 m, Tseq j) +
              v * θStar * (Jseq m - Jseq 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
                nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
              have hJ_tel : (∑ j ∈ Finset.Ico 1 m, (Jseq (j + 1) - Jseq j)) = Jseq m - Jseq 1 := by
                have := sum_Ico_succ_sub_rg Jseq 1 (m - 1)
                rwa [show 1 + (m - 1) = m by omega] at this
              rw [hJ_tel]
          _ ≤ (m : ℝ) * (constD1 tMin tMax rMax c v α q yMin * tMin) -
              v * θStar * ((∑ k ∈ Finset.Ico 1 (1 + m), Tseq k) - Tseq m) +
              v * θStar * Jseq m := by
              have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
              have hd_le := mul_le_mul_of_nonneg_right hm1_le hd1_nn
              have hT_top := Finset.sum_Ico_succ_top hm Tseq
              rw [show m + 1 = 1 + m by omega] at hT_top
              have hT_eq : (∑ k ∈ Finset.Ico 1 (1 + m), Tseq k) - Tseq m =
                  ∑ j ∈ Finset.Ico 1 m, Tseq j := by linarith
              have hJ1 : Jseq 1 = 0 := by simp [Jseq]
              rw [hT_eq, hJ1, sub_zero]
              linarith
      have hadd : P[X 1 | ℱ 0] ω + ∑ j ∈ Finset.Ico 1 m, P[X (j + 1) | ℱ j] ω ≤
          P[X 1 | ℱ 0] ω +
            ((m : ℝ) * (constD1 tMin tMax rMax c v α q yMin * tMin) -
              v * θStar * ((∑ k ∈ Finset.Ico 1 (1 + m), Tseq k) - Tseq m) +
              v * θStar * Jseq m) := by linarith [hIco_le]
      have hmul := mul_le_mul_of_nonneg_left hadd (inv_nonneg.mpr hm_pos.le)
      refine hmul.trans_eq ?_
      dsimp only [G2]
      rw [prefixAvg_def, smul_eq_mul]
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      field_simp [hm_ne]; ring
    have hW_eq : (m : ℝ)⁻¹ * martingaleSum d m ω =
        (m : ℝ)⁻¹ * (∑ j ∈ Finset.range m, P[X (j + 1) | ℱ j] ω) -
        (m : ℝ)⁻¹ * (∑ j ∈ Finset.range m, X (j + 1) ω) := by
      rw [martingaleSum_def]; dsimp only [d]; rw [Finset.sum_sub_distrib, mul_sub]
    have hT_ge : tMin ≤ prefixAvg Tseq m := by
      rw [prefixAvg_eq_windowAvg]
      exact (windowAvg_mem_Icc hm fun k hk ↦ by
        rcases isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision v α q
          (hIID.isBoundedTaskSeq ω) (Finset.mem_Ico.mp hk).1) with ⟨hd1, hd2, _⟩
        exact ⟨hd1, hd2⟩).1
    have hT_pos : 0 < prefixAvg Tseq m := lt_of_lt_of_le htMin hT_ge
    have hv_lin : -constD1 tMin tMax rMax c v α q yMin * tMin +
        (((m : ℝ)⁻¹ * martingaleSum d m ω) + G1 m - G2 m) ≤
        v * (prefixAvg Rseq m - θStar * prefixAvg Tseq m) := by
      linarith [hW_eq, hX_avg, hce_avg]
    have hdiv := div_le_div_of_nonneg_right hv_lin (mul_pos hv hT_pos).le
    have hrhs_div : (v * (prefixAvg Rseq m - θStar * prefixAvg Tseq m)) /
        (v * prefixAvg Tseq m) = ratioSeq m - θStar := by
      dsimp only [ratioSeq]
      have hv_ne : v ≠ 0 := hv.ne'
      have hT_ne : prefixAvg Tseq m ≠ 0 := hT_pos.ne'
      field_simp [hv_ne, hT_ne]
    have hd1_div : (constD1 tMin tMax rMax c v α q yMin * tMin) / (v * prefixAvg Tseq m) ≤
        constD1 tMin tMax rMax c v α q yMin / v :=
      (div_le_div_of_nonneg_left hd1_nn (mul_pos hv htMin)
        (mul_le_mul_of_nonneg_left hT_ge hv.le)).trans_eq
        (by have := hv.ne'; have := htMin.ne'; field_simp)
    have herr_div : -errSeq m ≤
        (((m : ℝ)⁻¹ * martingaleSum d m ω) + G1 m - G2 m) / (v * prefixAvg Tseq m) := by
      set u := ((m : ℝ)⁻¹ * martingaleSum d m ω) + G1 m - G2 m
      have hle1 : -(|u| / (v * prefixAvg Tseq m)) ≤ u / (v * prefixAvg Tseq m) := by
        have := div_le_div_of_nonneg_right (neg_abs_le u) (mul_pos hv hT_pos).le
        rwa [neg_div] at this
      have hle2 : |u| / (v * prefixAvg Tseq m) ≤ errSeq m :=
        div_le_div_of_nonneg_left (abs_nonneg u) (mul_pos hv htMin)
          (mul_le_mul_of_nonneg_left hT_ge hv.le)
      linarith
    have hlhs_split : (-constD1 tMin tMax rMax c v α q yMin * tMin +
        (((m : ℝ)⁻¹ * martingaleSum d m ω) + G1 m - G2 m)) / (v * prefixAvg Tseq m) =
        -((constD1 tMin tMax rMax c v α q yMin * tMin) / (v * prefixAvg Tseq m)) +
        (((m : ℝ)⁻¹ * martingaleSum d m ω) + G1 m - G2 m) / (v * prefixAvg Tseq m) := by
      ring
    dsimp only [lbSeq]
    linarith [hdiv, hrhs_div, hlhs_split, hd1_div, herr_div]
  rw [Filter.le_liminf_iff hcobdd hbdd_below]
  intro y hy
  filter_upwards [(tendsto_order.mp hlb_tendsto).1 y hy, eventually_ge_atTop 1] with m hlt hm1
  exact hlt.trans_le (hpt_ratio m hm1)

/-- Almost-sure sample-path lower bound
$\liminf_{m \to \infty} \overline{R}[m] / \overline{T}[m] \ge \theta^* - d_1 / v$ for an optimal
deterministic solution $w^* = (t^*, r^*, y^*) \in \overline{\Gamma}$ with optimal objective value
$\theta^* = r^* / t^*$. -/
theorem ae_liminf_alg_reward_ratio_ge [IsProbabilityMeasure P]
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hOpt : IsDetOptimal (expectationSet P A) wStar)
    {v α : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) :
    ∀ᵐ ω ∂P,
      vecRew wStar / vecDur wStar - constD1 tMin tMax rMax c v α q yMin / v ≤
        Filter.liminf (fun m : ℕ ↦
          prefixAvg (fun k ↦ vecRew (algDecision tMin tMax v α q (fun j ↦ A j ω) k)) m /
          prefixAvg (fun k ↦ vecDur (algDecision tMin tMax v α q (fun j ↦ A j ω) k)) m) atTop :=
  ae_liminf_alg_reward_ratio_ge_of_isDetFeasible hIID (isDetOptimal_iff.mp hOpt).1 hv hα hq

end SamplePathLimit

end

end Papers.arxiv_2401_07170
