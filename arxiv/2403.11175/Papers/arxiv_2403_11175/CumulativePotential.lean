module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, Zhi-Quan Luo, "Prior-dependent
   analysis of posterior sampling reinforcement learning with function approximation",
   arXiv:2403.11175 (v1), https://arxiv.org/abs/2403.11175v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11175.MDP
public import Papers.arxiv_2403_11175.PosteriorVariance
public import Papers.arxiv_2403_11175.AnalysisTools
public import Papers.arxiv_2403_11175.CondIndep
public import Papers.arxiv_2403_11175.PSRLProcess
public import Papers.arxiv_2403_11175.PSRLCondIndep
public import Papers.arxiv_2403_11175.PSRLPosteriorVar

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Cumulative Potential Bound and Bounded-Norm Prior Covariance Facts

Formalization in Lean with standard axioms of the cumulative potential bound via conditional
backward induction
(`prop_cumulative_potential_cond`), the bounded-norm prior assumption
(, `AsmpBoundedNorm`), the prior covariance Loewner upper bound
(, `fact_bounded`), and the prior-free log-determinant bound
(`potentialLogDet_le_priorFree`) from Yingru Li and Zhi-Quan Luo, *"Prior-dependent analysis of
posterior sampling reinforcement learning with function approximation"* (`arXiv:2403.11175v1`).

## Main declarations

- `Papers.arxiv_2403_11175.prop_cumulative_potential_cond`,
  `Papers.arxiv_2403_11175.prop_cumulative_potential`: conditional and unconditional cumulative
  potential bounds.
- `Papers.arxiv_2403_11175.AsmpBoundedNorm`,
  `Papers.arxiv_2403_11175.asmpBoundedNorm_def`,
  `Papers.arxiv_2403_11175.asmpBoundedNorm_iff`,
  `memLp_of_asmpBoundedNorm`: bounded-norm parameter assumption and square-integrability
  implication.
- `Papers.arxiv_2403_11175.priorCov_posSemidef`,
  `Papers.arxiv_2403_11175.fact_bounded`: Loewner upper bounds and centered second-moment
  identity for the prior covariance under `AsmpBoundedNorm`.
- `Papers.arxiv_2403_11175.potentialLogDet_le_priorFree`: prior-free scalar log-determinant
  bound `potentialLogDet M c ≤ d * Real.log (1 + c * B2)`.

## Source correspondence

- `sections/sketch.tex`:  (lines 71–80), prior-free
  log-determinant bound (line 83).
- `sections/statement.tex`:  (lines 16–19),
  (lines 22–30),  (line 50).
- `appendix/addtional_prop_proof.tex`:  (lines 55–122).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11175

open Filter MeasureTheory ProbabilityTheory Matrix Set WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace MatrixOrder

section PotentialHelpers

private lemma potentialLogDet_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    potentialLogDet M 0 = 0 := by
  rw [potentialLogDet_def, zero_smul, add_zero, Matrix.det_one, Real.log_one]

private lemma potentialLogDet_mono_right {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    potentialLogDet M x ≤ potentialLogDet M y := by
  have h1_pd : (1 + x • M).PosDef := Matrix.PosDef.one.add_posSemidef (hM.smul hx)
  have hle : 1 + x • M ≤ 1 + y • M := by
    rw [Matrix.le_iff, add_sub_add_left_eq_sub, ← sub_smul]
    exact hM.smul (sub_nonneg.mpr hxy)
  rw [potentialLogDet_def, potentialLogDet_def]
  exact Real.log_le_log h1_pd.det_pos (h1_pd.posSemidef.det_le_det hle)

private lemma stageHist_le_augHist_succ {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (h : Fin (H + 1)) :
    stageHist s a π Vhat ℓ h ≤ augHist s a π Vhat ℓ.succ :=
  (stageHist_mono s a π Vhat ℓ (Fin.le_last h)).trans_eq (stageHist_last s a π Vhat ℓ)

private lemma measurable_of_eval_matrix_m {Ω ι κ : Type*} {m : MeasurableSpace Ω}
    {M : Ω → Matrix ι κ ℝ} (h : ∀ i j, Measurable[m] (fun ω ↦ M ω i j)) :
    Measurable[m] M := by
  let : MeasurableSpace Ω := m
  exact Measurable.of_eval_matrix _ h

private lemma measurable_potentialLogDet_m {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable[m] M) (c : ℝ) :
    Measurable[m] (fun ω ↦ potentialLogDet (M ω) c) := by
  let : MeasurableSpace Ω := m
  have h1cM : Measurable (fun ω ↦ 1 + c • M ω) :=
    Measurable.of_eval_matrix _ fun i j ↦
      measurable_const.add (((Matrix.measurable_apply (i := i) (j := j)).comp hM).const_smul c)
  exact (Real.measurable_log.comp continuous_id.matrix_det.measurable).comp h1cM

private lemma measurable_quadForm_m {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {x : Ω → EuclideanSpace ℝ (Fin d)} {Γ : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hx : Measurable[m] x) (hΓ : Measurable[m] Γ) :
    Measurable[m] (fun ω ↦ (x ω).ofLp ⬝ᵥ (Γ ω *ᵥ (x ω).ofLp)) := by
  let : MeasurableSpace Ω := m
  have hx_coord (i : Fin d) : Measurable (fun ω ↦ (x ω).ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hx
  have hΓ_entry (i j : Fin d) : Measurable (fun ω ↦ Γ ω i j) :=
    (Matrix.measurable_apply (i := i) (j := j)).comp hΓ
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum _ fun i _ ↦ (hx_coord i).mul
    (Finset.measurable_sum _ fun j _ ↦ (hΓ_entry i j).mul (hx_coord j))

private lemma measurable_min_one_div_m {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ min 1 (f ω / g ω)) := by
  let : MeasurableSpace Ω := m
  exact measurable_const.min (hf.div hg)

private lemma measurable_max_const_m {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable[m] f) (c : ℝ) : Measurable[m] (fun ω ↦ max (f ω) c) := by
  let : MeasurableSpace Ω := m
  exact hf.max measurable_const

private lemma measurable_postCov {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (k : Fin (L + 1)) (h : Fin H) :
    Measurable[augHist s a π Vhat k] (postCov P θStar s a π Vhat k h) :=
  measurable_of_eval_matrix_m fun _ _ ↦
    (stronglyMeasurable_condExp (m := augHist s a π Vhat k)).measurable

private lemma measurable_potentialLogDet_postCov {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [m₀ : MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (k : Fin (L + 1)) (h : Fin H) (c : ℝ) :
    Measurable[augHist s a π Vhat k]
      (fun ω ↦ potentialLogDet (postCov P θStar s a π Vhat k h ω) c) :=
  measurable_potentialLogDet_m (measurable_postCov P θStar s a π Vhat k h) c

private lemma integrable_potentialLogDet_postCov {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [m₀ : MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {P : Measure Ω} {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {s : Fin L → Fin (H + 1) → Ω → S} {a : Fin L → Fin H → Ω → A}
    {π : Fin L → Ω → Pol} {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {k : Fin (L + 1)} {h : Fin H}
    (hk_le : augHist s a π Vhat k ≤ m₀) (hθ_lp : MemLp (θStar h) 2 P)
    {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun ω ↦ potentialLogDet (postCov P θStar s a π Vhat k h ω) c) P := by
  have hM_psd : ∀ᵐ ω ∂P, (postCov P θStar s a π Vhat k h ω).PosSemidef :=
    posSemidef_condCovMatrix_ae hθ_lp
  have hpot_meas : Measurable (fun ω ↦ potentialLogDet (postCov P θStar s a π Vhat k h ω) c) :=
    (measurable_potentialLogDet_postCov P θStar s a π Vhat k h c).mono hk_le le_rfl
  have hub : Integrable (fun ω ↦ c * ∑ i : Fin d, ‖postCov P θStar s a π Vhat k h ω i i‖) P := by
    refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul c
    change Integrable (fun ω ↦ ‖condCovMatrix P (augHist s a π Vhat k) (θStar h) (θStar h) ω i i‖) P
    simp_rw [condCovMatrix_apply]
    exact integrable_condExp.norm
  refine hub.mono' hpot_meas.aestronglyMeasurable ?_
  filter_upwards [hM_psd] with ω hMω
  have hpd : (1 + c • postCov P θStar s a π Vhat k h ω).PosDef :=
    Matrix.PosDef.one.add_posSemidef (hMω.smul hc)
  have hle := Matrix.log_det_le_trace_sub_card hpd
  have htr : (1 + c • postCov P θStar s a π Vhat k h ω).trace - (Fintype.card (Fin d) : ℝ) =
      c * ∑ i : Fin d, postCov P θStar s a π Vhat k h ω i i := by
    simp [Matrix.trace, Matrix.diag_apply, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Real.norm_of_nonneg (potentialLogDet_nonneg hc hMω)]
  calc potentialLogDet (postCov P θStar s a π Vhat k h ω) c
      ≤ c * ∑ i : Fin d, postCov P θStar s a π Vhat k h ω i i := by
        rw [potentialLogDet_def]; linarith
    _ ≤ c * ∑ i : Fin d, ‖postCov P θStar s a π Vhat k h ω i i‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Real.le_norm_self _) hc

section PSRLPotentialHelpers

variable {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
  [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ} {ν : Measure S}
  {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
  {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
  {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P] {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} {U : Fin L → Ω → 𝒰}
  {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)} {π : Fin L → Ω → Pol}
  {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱} {s : Fin L → Fin (H + 1) → Ω → S}
  {a : Fin L → Fin H → Ω → A}

private lemma measurable_potentialTerm_stageHist [SFinite ν]
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (σMin : ℝ) (ℓ : Fin L) (h : Fin H) :
    Measurable[stageHist s a π Vhat ℓ h.castSucc]
      (fun ω ↦ min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp ⬝ᵥ
          ((postCov P θStar s a π Vhat ℓ.castSucc h ω) *ᵥ
            (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp)) /
        clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω)) :=
  measurable_min_one_div_m
    (measurable_quadForm_m (measurable_valueCorFeatHist hPSRL ℓ h)
      ((measurable_postCov P θStar s a π Vhat ℓ.castSucc h).mono
        (augHist_le_stageHist s a π Vhat ℓ h.castSucc) le_rfl))
    (measurable_max_const_m
      (stronglyMeasurable_condExp (m := stageHist s a π Vhat ℓ h.castSucc)).measurable (σMin ^ 2))

private lemma integrable_potentialTerm [SFinite ν]
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    {σMin : ℝ} (hσMin : 0 < σMin) (ℓ : Fin L) (h : Fin H) (hθ_lp : MemLp (θStar h) 2 P) :
    Integrable (fun ω ↦ min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp ⬝ᵥ
        ((postCov P θStar s a π Vhat ℓ.castSucc h ω) *ᵥ
          (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp)) /
      clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω)) P := by
  have hmeas : Measurable (fun ω ↦ min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp ⬝ᵥ
      ((postCov P θStar s a π Vhat ℓ.castSucc h ω) *ᵥ
        (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp)) /
      clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω)) :=
    (measurable_potentialTerm_stageHist hPSRL σMin ℓ h).mono
      (hPSRL.stageHist_le ℓ h.castSucc) le_rfl
  refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [posSemidef_condCovMatrix_ae (m := augHist s a π Vhat ℓ.castSucc) hθ_lp] with ω hΓ
  have hs2_pos : 0 < clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω :=
    lt_of_lt_of_le (sq_pos_of_pos hσMin) (le_max_right _ _)
  have hquad_nn : 0 ≤ (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp ⬝ᵥ
      ((postCov P θStar s a π Vhat ℓ.castSucc h ω) *ᵥ
        (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp) := by
    rw [postCov_def]
    simpa only [star_trivial] using hΓ.dotProduct_mulVec_nonneg
      (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp
  have hnn : 0 ≤ min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp ⬝ᵥ
      ((postCov P θStar s a π Vhat ℓ.castSucc h ω) *ᵥ
        (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp)) /
      clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω) :=
    le_min zero_le_one (div_nonneg hquad_nn hs2_pos.le)
  rw [Real.norm_of_nonneg hnn]
  exact min_le_left _ _

private lemma norm_smul_inv_clippedStageStd_sq_le
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hfeat : AsmpFeature ν φ) {σMin : ℝ} (hσMin : 0 < σMin) (ℓ : Fin L) (h : Fin H) (ω : Ω) :
    let s₁ := clippedStageStd P θStar evalVal Vhat π s a σMin ℓ h ω
    let x := (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp
    (s₁⁻¹ • x) ⬝ᵥ (s₁⁻¹ • x) ≤ (H : ℝ) ^ 2 / σMin ^ 2 := by
  intro s₁ x
  let s₂ := clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω
  have hs₂_ge : σMin ^ 2 ≤ s₂ := le_max_right _ _
  have hinv_sq : s₁⁻¹ * s₁⁻¹ = s₂⁻¹ := by
    rw [← mul_inv, ← sq]; congr 1
    exact Real.sq_sqrt (lt_of_lt_of_le (sq_pos_of_pos hσMin) hs₂_ge).le
  have hx_sq : x ⬝ᵥ x ≤ (H : ℝ) ^ 2 := by
    have hnorm_sq : ‖valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [← hnorm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_valueCorFeatHist_le hPSRL hfeat ℓ h ω) 2
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hinv_sq,
    mul_comm, ← div_eq_mul_inv]
  exact div_le_div₀ (sq_nonneg (H : ℝ)) hx_sq (sq_pos_of_pos hσMin) hs₂_ge

end PSRLPotentialHelpers

end PotentialHelpers

/-! ### 1. Cumulative Potential Bounds -/

section CumulativePotential

variable {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
  [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ} {ν : Measure S}
  {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
  {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
  {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P] {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} {U : Fin L → Ω → 𝒰}
  {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)} {π : Fin L → Ω → Pol}
  {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱} {s : Fin L → Fin (H + 1) → Ω → S}
  {a : Fin L → Fin H → Ω → A}

private lemma cond_potential_step
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hfeat : AsmpFeature ν φ) (hIndep : AsmpMutualIndependence P θStar)
    (hθ_lp : ∀ j, MemLp (θStar j) 2 P) {σMin : ℝ} (hσMin : 0 < σMin) (h : Fin H)
    (ℓ : Fin L) (n : ℕ)
    (ih : ∀ᵐ ω ∂P,
      P[fun ω' ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ ℓ.1 + 1 ≤ j.1),
          min 1 (((valueCorFeatHist ν φ evalVal Vhat s a j h ω').ofLp ⬝ᵥ
              ((postCov P θStar s a π Vhat j.castSucc h ω').mulVec
                (valueCorFeatHist ν φ evalVal Vhat s a j h ω').ofLp)) /
            clippedStageStdSq P θStar evalVal Vhat π s a σMin j h ω') |
        augHist s a π Vhat ℓ.succ] ω ≤
      2 * potentialLogDet (postCov P θStar s a π Vhat ℓ.succ h ω)
        ((n : ℝ) * (H : ℝ) ^ 2 / σMin ^ 2)) :
    ∀ᵐ ω ∂P,
      P[fun ω' ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ ℓ.1 ≤ j.1),
          min 1 (((valueCorFeatHist ν φ evalVal Vhat s a j h ω').ofLp ⬝ᵥ
              ((postCov P θStar s a π Vhat j.castSucc h ω').mulVec
                (valueCorFeatHist ν φ evalVal Vhat s a j h ω').ofLp)) /
            clippedStageStdSq P θStar evalVal Vhat π s a σMin j h ω') |
        augHist s a π Vhat ℓ.castSucc] ω ≤
      2 * potentialLogDet (postCov P θStar s a π Vhat ℓ.castSucc h ω)
        (((n + 1 : ℕ) : ℝ) * (H : ℝ) ^ 2 / σMin ^ 2) := by
  let term : Fin L → Ω → ℝ := fun j ω ↦
    min 1 (((valueCorFeatHist ν φ evalVal Vhat s a j h ω).ofLp ⬝ᵥ
        ((postCov P θStar s a π Vhat j.castSucc h ω).mulVec
          (valueCorFeatHist ν φ evalVal Vhat s a j h ω).ofLp)) /
      clippedStageStdSq P θStar evalVal Vhat π s a σMin j h ω)
  let tail : Ω → ℝ := fun ω ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ ℓ.1 + 1 ≤ j.1), term j ω
  let c : ℝ := (n : ℝ) * (H : ℝ) ^ 2 / σMin ^ 2
  let cNext : ℝ := ((n + 1 : ℕ) : ℝ) * (H : ℝ) ^ 2 / σMin ^ 2
  have hc_nn : 0 ≤ c := by positivity
  have hcNext_nn : 0 ≤ cNext := by positivity
  let mAug : Unit → MeasurableSpace Ω := fun _ ↦ augHist s a π Vhat ℓ.castSucc
  let mStage : Unit → MeasurableSpace Ω := fun _ ↦ stageHist s a π Vhat ℓ h.castSucc
  let mSucc : Unit → MeasurableSpace Ω := fun _ ↦ augHist s a π Vhat ℓ.succ
  have hmAug : mAug () ≤ m₀ := hPSRL.augHist_le ℓ.castSucc
  have hmStage : mStage () ≤ m₀ := hPSRL.stageHist_le ℓ h.castSucc
  have hmSucc : mSucc () ≤ m₀ := hPSRL.augHist_le ℓ.succ
  have hmAug_Stage : mAug () ≤ mStage () := augHist_le_stageHist s a π Vhat ℓ h.castSucc
  have hmStage_Succ : mStage () ≤ mSucc () := stageHist_le_augHist_succ s a π Vhat ℓ h.castSucc
  have hpot_succ_int :
      Integrable (fun ω ↦ potentialLogDet (postCov P θStar s a π Vhat ℓ.succ h ω) c) P :=
    integrable_potentialLogDet_postCov hmSucc (hθ_lp h) hc_nn
  have hpot_curr_int :
      Integrable (fun ω ↦ potentialLogDet (postCov P θStar s a π Vhat ℓ.castSucc h ω) cNext) P :=
    integrable_potentialLogDet_postCov hmAug (hθ_lp h) hcNext_nn
  have hih_mono : P[P[tail | mSucc ()] | mStage ()] ≤ᵐ[P]
      P[fun ω ↦ 2 * potentialLogDet (postCov P θStar s a π Vhat ℓ.succ h ω) c | mStage ()] :=
    condExp_mono integrable_condExp (hpot_succ_int.const_mul 2) ih
  have htower_tail : P[P[tail | mSucc ()] | mStage ()] =ᵐ[P] P[tail | mStage ()] :=
    condExp_condExp_of_le hmStage_Succ hmSucc
  have hjensen := condExp_potentialLogDet_le hmStage hc_nn
    (posSemidef_condCovMatrix_ae (m := mSucc ()) (hθ_lp h))
    (fun _ _ ↦ integrable_condExp) hpot_succ_int
  have hvr := psrl_posterior_variance_reduction_clipped_of_asmpFeature hPSRL hfeat hIndep hσMin
    ℓ h hθ_lp
  have hce_psd : ∀ᵐ ω ∂P,
      (condExpMatrix P (mStage ()) (postCov P θStar s a π Vhat ℓ.succ h) ω).PosSemidef :=
    posSemidef_condExpMatrix_ae (posSemidef_condCovMatrix_ae (m := mSucc ()) (hθ_lp h))
      fun _ _ ↦ integrable_condExp
  have hterm_int : Integrable (term ℓ) P := integrable_potentialTerm hPSRL hσMin ℓ h (hθ_lp h)
  have htail_int : Integrable tail P :=
    integrable_finsetSum _ fun j _ ↦ integrable_potentialTerm hPSRL hσMin j h (hθ_lp h)
  have hterm_ce : P[term ℓ | mStage ()] = term ℓ :=
    condExp_of_stronglyMeasurable hmStage
      (measurable_potentialTerm_stageHist hPSRL σMin ℓ h).stronglyMeasurable hterm_int
  have hsum_split : (fun ω ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ ℓ.1 ≤ j.1), term j ω) =
      term ℓ + tail := by
    have hfil : Finset.univ.filter (fun j : Fin L ↦ ℓ.1 ≤ j.1) =
        insert ℓ (Finset.univ.filter (fun j : Fin L ↦ ℓ.1 + 1 ≤ j.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : ℓ ∉ Finset.univ.filter (fun j : Fin L ↦ ℓ.1 + 1 ≤ j.1) := by simp
    ext ω
    dsimp only [tail, Pi.add_apply]
    rw [hfil, Finset.sum_insert hnot]
  have hstage_le : P[term ℓ + tail | mStage ()] ≤ᵐ[P]
      fun ω ↦ 2 * potentialLogDet (postCov P θStar s a π Vhat ℓ.castSucc h ω) cNext := by
    have hsmul : P[fun ω ↦ 2 * potentialLogDet (postCov P θStar s a π Vhat ℓ.succ h ω) c |
          mStage ()] =ᵐ[P]
        fun ω ↦ 2 * P[fun ω' ↦ potentialLogDet (postCov P θStar s a π Vhat ℓ.succ h ω') c |
          mStage ()] ω :=
      condExp_smul (2 : ℝ) (fun ω ↦ potentialLogDet (postCov P θStar s a π Vhat ℓ.succ h ω) c)
        (mStage ())
    have hadd := condExp_add hterm_int htail_int (mStage ())
    filter_upwards [hih_mono, htower_tail, hsmul, hjensen, hvr, hce_psd, hadd,
      posSemidef_condCovMatrix_ae (m := mAug ()) (hθ_lp h)] with
      ω h1 h2 h3 h4 h5 h6 h7 hΓ_psd_raw
    have htail_le : P[tail | mStage ()] ω ≤
        2 * potentialLogDet
          (condExpMatrix P (mStage ()) (postCov P θStar s a π Vhat ℓ.succ h) ω) c := by
      calc P[tail | mStage ()] ω = P[P[tail | mSucc ()] | mStage ()] ω := h2.symm
        _ ≤ P[fun ω' ↦ 2 * potentialLogDet (postCov P θStar s a π Vhat ℓ.succ h ω') c |
              mStage ()] ω := h1
        _ = 2 * P[fun ω' ↦ potentialLogDet (postCov P θStar s a π Vhat ℓ.succ h ω') c |
              mStage ()] ω := h3
        _ ≤ 2 * potentialLogDet
              (condExpMatrix P (mStage ()) (postCov P θStar s a π Vhat ℓ.succ h) ω) c :=
            mul_le_mul_of_nonneg_left h4 (by norm_num)
    let Γ := postCov P θStar s a π Vhat ℓ.castSucc h ω
    have hΓ_psd : Γ.PosSemidef := by
      dsimp only [Γ]
      rw [postCov_def]
      exact hΓ_psd_raw
    let x := (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp
    let s₂ := clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω
    let s₁ := clippedStageStd P θStar evalVal Vhat π s a σMin ℓ h ω
    have hmono_det : potentialLogDet
          (condExpMatrix P (mStage ()) (postCov P θStar s a π Vhat ℓ.succ h) ω) c ≤
        potentialLogDet (rankOneUpdate Γ (s₁⁻¹ • x)) c :=
      potentialLogDet_mono hc_nn h6 h5
    have hs₂_pos : 0 < s₂ := lt_of_lt_of_le (sq_pos_of_pos hσMin) (le_max_right _ _)
    have hs₁_sq : s₁ ^ 2 = s₂ := Real.sq_sqrt hs₂_pos.le
    have hinv_sq : s₁⁻¹ * s₁⁻¹ = s₂⁻¹ := by rw [← mul_inv, ← sq, hs₁_sq]
    have hquad_eq : (s₁⁻¹ • x) ⬝ᵥ (Γ *ᵥ (s₁⁻¹ • x)) = (x ⬝ᵥ (Γ *ᵥ x)) / s₂ := by
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [← mul_assoc, hinv_sq, mul_comm, div_eq_mul_inv]
    have hquad_nn : 0 ≤ (s₁⁻¹ • x) ⬝ᵥ (Γ *ᵥ (s₁⁻¹ • x)) := by
      rw [hquad_eq]
      refine div_nonneg ?_ hs₂_pos.le
      simpa only [star_trivial] using hΓ_psd.dotProduct_mulVec_nonneg x
    have hmin_le : term ℓ ω ≤ 2 * Real.log (1 + (s₁⁻¹ • x) ⬝ᵥ (Γ *ᵥ (s₁⁻¹ • x))) := by
      dsimp only [term]
      rw [← hquad_eq]
      exact min_one_le_two_mul_log_one_add hquad_nn
    have hpot_step := potential_lemma hΓ_psd hc_nn (s₁⁻¹ • x)
    have hnorm_sq : (s₁⁻¹ • x) ⬝ᵥ (s₁⁻¹ • x) ≤ (H : ℝ) ^ 2 / σMin ^ 2 :=
      norm_smul_inv_clippedStageStd_sq_le hPSRL hfeat hσMin ℓ h ω
    have hc_le : c + (s₁⁻¹ • x) ⬝ᵥ (s₁⁻¹ • x) ≤ cNext := by
      have hc_eq : c + (H : ℝ) ^ 2 / σMin ^ 2 = cNext := by
        dsimp only [c, cNext]
        push_cast
        ring
      linarith
    have hdot_nn : 0 ≤ (s₁⁻¹ • x) ⬝ᵥ (s₁⁻¹ • x) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hpot_mono := potentialLogDet_mono_right hΓ_psd (add_nonneg hc_nn hdot_nn) hc_le
    have hadd_eval : P[term ℓ + tail | mStage ()] ω = term ℓ ω + P[tail | mStage ()] ω := by
      have h7' : P[term ℓ + tail | mStage ()] ω =
          (P[term ℓ | mStage ()] + P[tail | mStage ()]) ω := h7
      rw [h7', Pi.add_apply, hterm_ce]
    rw [hadd_eval]
    linarith
  have hRHS_ce :
      P[fun ω ↦ 2 * potentialLogDet (postCov P θStar s a π Vhat ℓ.castSucc h ω) cNext |
          mAug ()] =
        fun ω ↦ 2 * potentialLogDet (postCov P θStar s a π Vhat ℓ.castSucc h ω) cNext :=
    condExp_of_stronglyMeasurable hmAug
      ((measurable_const.mul (measurable_potentialLogDet_postCov P θStar s a π Vhat
        ℓ.castSucc h cNext)).stronglyMeasurable)
      (hpot_curr_int.const_mul 2)
  have houter :=
    condExp_mono (m := mAug ()) integrable_condExp (hpot_curr_int.const_mul 2) hstage_le
  have htower_full : P[P[term ℓ + tail | mStage ()] | mAug ()] =ᵐ[P] P[term ℓ + tail | mAug ()] :=
    condExp_condExp_of_le hmAug_Stage hmStage
  rw [hsum_split]
  filter_upwards [htower_full, houter] with ω htw ho
  rw [← htw]
  exact ho.trans_eq (congrFun hRHS_ce ω)

/-- **Conditional cumulative potential bound** for backward induction: conditioned on
$\mathcal{H}_k$ for $k \le L$, the expected remaining clipped potential sum from episode `k` to
`L - 1` is at most $2 \log \det(\mathbf{I} + \frac{(L - k) H^2}{\sigma_{\min}^2}
\boldsymbol{\Gamma}_{k, h})$ almost surely. -/
theorem prop_cumulative_potential_cond
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hfeat : AsmpFeature ν φ) (hIndep : AsmpMutualIndependence P θStar)
    (hθ_lp : ∀ j, MemLp (θStar j) 2 P) {σMin : ℝ} (hσMin : 0 < σMin) (h : Fin H)
    (k : ℕ) (hk : k ≤ L) :
    ∀ᵐ ω ∂P,
      P[fun ω' ↦ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ k ≤ ℓ.1),
          min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp ⬝ᵥ
              ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
                (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp)) /
            clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω') |
        augHist s a π Vhat ⟨k, Nat.lt_succ_of_le hk⟩] ω ≤
      2 * potentialLogDet (postCov P θStar s a π Vhat ⟨k, Nat.lt_succ_of_le hk⟩ h ω)
        (((L - k : ℕ) : ℝ) * (H : ℝ) ^ 2 / σMin ^ 2) := by
  have hback : ∀ (n k : ℕ) (hk : k ≤ L), L - k = n →
      ∀ᵐ ω ∂P,
        P[fun ω' ↦ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ k ≤ ℓ.1),
            min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp ⬝ᵥ
                ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
                  (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp)) /
              clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω') |
          augHist s a π Vhat ⟨k, Nat.lt_succ_of_le hk⟩] ω ≤
        2 * potentialLogDet (postCov P θStar s a π Vhat ⟨k, Nat.lt_succ_of_le hk⟩ h ω)
          ((n : ℝ) * (H : ℝ) ^ 2 / σMin ^ 2) := by
    intro n
    induction n with
    | zero =>
      intro k hk hn
      have hkL : k = L := by omega
      have hfil : Finset.univ.filter (fun ℓ : Fin L ↦ k ≤ ℓ.1) = ∅ := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_le]
        omega
      have hzero : (fun ω' ↦ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ k ≤ ℓ.1),
          min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp ⬝ᵥ
              ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
                (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp)) /
            clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω')) = 0 := by
        rw [hfil]; ext ω'; simp
      rw [hzero, condExp_zero]
      refine Eventually.of_forall fun ω ↦ ?_
      simp [potentialLogDet_zero]
    | succ n ih =>
      intro k hk hn
      have hk_lt : k < L := by omega
      let ℓ : Fin L := ⟨k, hk_lt⟩
      have ih_succ := ih (k + 1) (by omega) (by omega)
      have hcast : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (L + 1)) = ℓ.castSucc := rfl
      have hsucc : (⟨k + 1, Nat.lt_succ_of_le (by omega)⟩ : Fin (L + 1)) = ℓ.succ := rfl
      rw [hsucc] at ih_succ
      rw [hcast]
      exact cond_potential_step hPSRL hfeat hIndep hθ_lp hσMin h ℓ n ih_succ
  exact hback (L - k) k hk rfl

/-- **Cumulative potential bound**: for any stage
`h : Fin H` and $0 < \sigma_{\min}$,
$\mathbb{E}[\sum_{\ell=0}^{L-1} (1 \wedge \Vert X_{\ell, h} / \bar{\sigma}_{\ell, h}
\Vert_{\boldsymbol{\Gamma}_{\ell, h}}^2)] \le 2 \log \det(\mathbf{I} + \frac{L H^2}
{\sigma_{\min}^2} \boldsymbol{\Gamma}_{1, h})$. -/
theorem prop_cumulative_potential
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hfeat : AsmpFeature ν φ) (hIndep : AsmpMutualIndependence P θStar)
    (hθ_lp : ∀ j, MemLp (θStar j) 2 P) {σMin : ℝ} (hσMin : 0 < σMin) (h : Fin H) :
    ∫ ω, ∑ ℓ : Fin L,
        min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp ⬝ᵥ
            ((postCov P θStar s a π Vhat ℓ.castSucc h ω).mulVec
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp)) /
          clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω) ∂P ≤
      2 * potentialLogDet (priorCov P θStar h) ((L : ℝ) * (H : ℝ) ^ 2 / σMin ^ 2) := by
  have hcond := prop_cumulative_potential_cond hPSRL hfeat hIndep hθ_lp hσMin h 0 (Nat.zero_le L)
  have hfil : Finset.univ.filter (fun ℓ : Fin L ↦ 0 ≤ ℓ.1) = Finset.univ := by
    ext ℓ; simp
  have hk0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le L)⟩ : Fin (L + 1)) = 0 := rfl
  simp only [hfil, hk0, Nat.sub_zero] at hcond
  have hprior := postCov_zero_ae_eq_priorCov P θStar s a π Vhat h (hPSRL.measurable_θStar h)
  have hcond_prior :
      P[fun ω' ↦ ∑ ℓ : Fin L,
          min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp ⬝ᵥ
              ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
                (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp)) /
            clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω') |
        augHist s a π Vhat 0] ≤ᵐ[P]
      fun _ ↦ 2 * potentialLogDet (priorCov P θStar h) ((L : ℝ) * (H : ℝ) ^ 2 / σMin ^ 2) := by
    filter_upwards [hcond, hprior] with ω h1 h2
    rwa [h2] at h1
  have hint_ce := integral_mono_ae integrable_condExp (integrable_const _) hcond_prior
  rw [integral_condExp (hPSRL.augHist_le 0), integral_const, probReal_univ, one_smul] at hint_ce
  exact hint_ce

end CumulativePotential

/-! ### 2. Bounded-Norm Assumption and Prior Covariance Facts -/

section BoundedNormAndPrior

/-- Bounded-norm prior assumption: every true stage parameter
$\theta^*_h$ satisfies $\|\theta^*_h\|_2 \le B$ almost surely under `P`. -/
@[expose]
def AsmpBoundedNorm {Ω : Type*} [MeasurableSpace Ω] {H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)) (B : ℝ) : Prop :=
  ∀ h : Fin H, ∀ᵐ ω ∂P, ‖θStar h ω‖ ≤ B

/-- Definitional unfolding of `AsmpBoundedNorm`. -/
lemma asmpBoundedNorm_def {Ω : Type*} [MeasurableSpace Ω] {H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)) (B : ℝ) :
    AsmpBoundedNorm P θStar B = (∀ h : Fin H, ∀ᵐ ω ∂P, ‖θStar h ω‖ ≤ B) := rfl

/-- Characterization of `AsmpBoundedNorm`. -/
@[simp, grind =]
lemma asmpBoundedNorm_iff {Ω : Type*} [MeasurableSpace Ω] {H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)) (B : ℝ) :
    AsmpBoundedNorm P θStar B ↔ ∀ h : Fin H, ∀ᵐ ω ∂P, ‖θStar h ω‖ ≤ B := Iff.rfl

/-- Under `AsmpBoundedNorm P θStar B`, measurable stage parameters are square-integrable. -/
lemma memLp_of_asmpBoundedNorm {Ω : Type*} [MeasurableSpace Ω] {H d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hmeas : ∀ h, Measurable (θStar h)) (hbdd : AsmpBoundedNorm P θStar B) :
    ∀ h, MemLp (θStar h) 2 P :=
  fun h ↦ MemLp.of_bound (hmeas h).aestronglyMeasurable B (hbdd h)

private lemma priorCov_eq_secondMomentMatrix_sub_mean {Ω : Type*} [MeasurableSpace Ω] {H d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} (h : Fin H) (hθ : MemLp (θStar h) 2 P) :
    priorCov P θStar h =
      secondMomentMatrix P (fun ω ↦ θStar h ω - ∫ ω', θStar h ω' ∂P) := by
  have hθ_int : Integrable (θStar h) P := hθ.integrable one_le_two
  have hcov : priorCov P θStar h = crossCovMatrix P (θStar h) (θStar h) := by
    rw [priorCov_def, crossCovMatrix_self_eq_covMatrix_map hθ.aestronglyMeasurable.aemeasurable]
  rw [hcov]
  ext i j
  have hcoord (k : Fin d) :
      (∫ ω', θStar h ω' ∂P) k = ∫ ω', θStar h ω' k ∂P := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hθ_int).symm
  rw [crossCovMatrix_apply, covariance, secondMomentMatrix_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp only [PiLp.sub_apply, hcoord]

/-- Prior covariance matrix of a square-integrable parameter vector is positive semidefinite. -/
lemma priorCov_posSemidef {Ω : Type*} [MeasurableSpace Ω] {H d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} (h : Fin H) (hθ : MemLp (θStar h) 2 P) :
    (priorCov P θStar h).PosSemidef := by
  rw [priorCov_eq_secondMomentMatrix_sub_mean h hθ]
  exact posSemidef_secondMomentMatrix (hθ.sub (memLp_const _))

/-- Bounded-norm prior covariance facts: under `AsmpBoundedNorm P θStar B`,
for every stage `h : Fin H`, the prior covariance $\boldsymbol{\Gamma}_{1, h}$ is positive
semidefinite and satisfies $\boldsymbol{\Gamma}_{1, h} \preceq \mathbb{E}[\|\theta^*_h -
\mathbb{E}[\theta^*_h]\|_2^2] \mathbf{I} = (\mathbb{E}[\|\theta^*_h\|_2^2] -
\|\mathbb{E}[\theta^*_h]\|_2^2) \mathbf{I} \preceq B^2 \mathbf{I}$. -/
theorem fact_bounded {Ω : Type*} [MeasurableSpace Ω] {H d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hmeas : ∀ j, Measurable (θStar j)) (hbdd : AsmpBoundedNorm P θStar B) (h : Fin H) :
    (priorCov P θStar h).PosSemidef ∧
      priorCov P θStar h ≤
        (∫ ω, ‖θStar h ω - ∫ ω', θStar h ω' ∂P‖ ^ 2 ∂P) •
          (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      ∫ ω, ‖θStar h ω - ∫ ω', θStar h ω' ∂P‖ ^ 2 ∂P =
        (∫ ω, ‖θStar h ω‖ ^ 2 ∂P) - ‖∫ ω, θStar h ω ∂P‖ ^ 2 ∧
      priorCov P θStar h ≤ (B ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hθ_lp : MemLp (θStar h) 2 P := memLp_of_asmpBoundedNorm hmeas hbdd h
  have hcov_psd : (priorCov P θStar h).PosSemidef := priorCov_posSemidef h hθ_lp
  let μ : EuclideanSpace ℝ (Fin d) := ∫ ω', θStar h ω' ∂P
  let X' : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ θStar h ω - μ
  have hX'_lp : MemLp X' 2 P := hθ_lp.sub (memLp_const μ)
  let c : ℝ := ∫ ω, ‖X' ω‖ ^ 2 ∂P
  have hcov_eq : priorCov P θStar h = secondMomentMatrix P X' :=
    priorCov_eq_secondMomentMatrix_sub_mean h hθ_lp
  have hcov_le_c : priorCov P θStar h ≤ c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all c)).sub hcov_psd.isHermitian) fun u ↦ ?_
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    rw [hcov_eq, dotProduct_secondMomentMatrix_mulVec hX'_lp u]
    have hu_sq : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_abs, sq]
    have hpt (ω : Ω) : (u ⬝ᵥ (X' ω).ofLp) ^ 2 ≤ ‖X' ω‖ ^ 2 * (u ⬝ᵥ u) := by
      have hinner : u ⬝ᵥ (X' ω).ofLp = ⟪X' ω, WithLp.toLp 2 u⟫ := by
        simp [PiLp.inner_apply, dotProduct]
      rw [hinner, ← hu_sq, ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (X' ω) (WithLp.toLp 2 u)) 2
    have hlhs_lp : MemLp (fun ω ↦ u ⬝ᵥ (X' ω).ofLp) 2 P := by
      have hlin := (innerSL ℝ (WithLp.toLp 2 u)).comp_memLp' hX'_lp
      rwa [show (⇑(innerSL ℝ (WithLp.toLp 2 u)) ∘ X') = fun ω ↦ u ⬝ᵥ (X' ω).ofLp from
        funext fun ω ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm]] at hlin
    have hint_rhs : Integrable (fun ω ↦ ‖X' ω‖ ^ 2 * (u ⬝ᵥ u)) P :=
      hX'_lp.norm.integrable_sq.mul_const (u ⬝ᵥ u)
    calc ∫ ω, (u ⬝ᵥ (X' ω).ofLp) ^ 2 ∂P
        ≤ ∫ ω, ‖X' ω‖ ^ 2 * (u ⬝ᵥ u) ∂P :=
          integral_mono hlhs_lp.integrable_sq hint_rhs hpt
      _ = c * (u ⬝ᵥ u) := integral_mul_const _ _
  have hsteiner : c = (∫ ω, ‖θStar h ω‖ ^ 2 ∂P) - ‖μ‖ ^ 2 := by
    have hid := integral_norm_sub_sq_eq_norm_integral_sub_sq_add_centered hθ_lp
      (memLp_const (0 : EuclideanSpace ℝ (Fin d)))
    simp only [sub_zero, integral_zero] at hid
    change ∫ ω, ‖θStar h ω‖ ^ 2 ∂P = ‖μ‖ ^ 2 + c at hid
    linarith
  have hB_nn : 0 ≤ B := by
    obtain ⟨ω₀, hω₀⟩ := (hbdd h).exists
    exact (norm_nonneg (θStar h ω₀)).trans hω₀
  have hc_le_B2 : c ≤ B ^ 2 := by
    have hsq_ae : (fun ω ↦ ‖θStar h ω‖ ^ 2) ≤ᵐ[P] fun _ ↦ B ^ 2 :=
      (hbdd h).mono fun ω hω ↦ pow_le_pow_left₀ (norm_nonneg _) hω 2
    have hint_le : ∫ ω, ‖θStar h ω‖ ^ 2 ∂P ≤ B ^ 2 := by
      simpa using integral_mono_ae hθ_lp.norm.integrable_sq (integrable_const (B ^ 2)) hsq_ae
    linarith [sq_nonneg ‖μ‖]
  have hcov_le_B2 : priorCov P θStar h ≤ (B ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine hcov_le_c.trans ?_
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hc_le_B2)
  exact ⟨hcov_psd, hcov_le_c, hsteiner, hcov_le_B2⟩

/-- Prior-free log-determinant upper bound: for any `M.PosSemidef` with `0 ≤ c`, `0 ≤ B2`, and
`M ≤ B2 • 1`, `potentialLogDet M c ≤ d * Real.log (1 + c * B2)`. -/
theorem potentialLogDet_le_priorFree {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {c B2 : ℝ}
    (hM : M.PosSemidef) (hc : 0 ≤ c) (hB2 : 0 ≤ B2)
    (hMB : M ≤ B2 • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    potentialLogDet M c ≤ (d : ℝ) * Real.log (1 + c * B2) := by
  have hmono := potentialLogDet_mono hc hM hMB
  have hmat : 1 + c • (B2 • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (1 + c * B2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [smul_smul, add_smul, one_smul]
  have hdet : (1 + c • (B2 • (1 : Matrix (Fin d) (Fin d) ℝ))).det = (1 + c * B2) ^ d := by
    rw [hmat, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hpos : 0 < 1 + c * B2 := by positivity
  calc potentialLogDet M c
      ≤ potentialLogDet (B2 • (1 : Matrix (Fin d) (Fin d) ℝ)) c := hmono
    _ = Real.log ((1 + c * B2) ^ d) := by rw [potentialLogDet_def, hdet]
    _ = (d : ℝ) * Real.log (1 + c * B2) := Real.log_pow (1 + c * B2) d

end BoundedNormAndPrior

end Papers.arxiv_2403_11175

end
end
