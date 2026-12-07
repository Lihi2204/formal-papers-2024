module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimal Communication-Cost Statistical Learning", arXiv:2406.08193 (v1),
   https://arxiv.org/abs/2406.08193v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2406_08193.OneShotCovering

/-!
# One-Shot Performance: Theorem 2 Empirical Risk and Generalization Guarantees

This module completes Section III (Theorem 2, lines 198–228) and Section V
(Proof of Theorem 2, lines 354–358) of `arXiv:2406.08193v1`, combining the VQ covering bounds
from `OneShotCovering` with finite-codebook sub-Gaussian concentration to prove Theorem 2:

* **Theorem 2 Part i**: `empiricalRisk_decodeModel_vqEncoder_le` and
  `thm2_part_i_empiricalRisk` (Eq. (8)).
* **Theorem 2 Part ii**: `hoeffding_genError_sampleMeasure`,
  `prob_exists_codeword_genError_gt_le`, and `thm2_part_ii_genError` (Eq. (9)).
* **Combined Theorem 2 & non-vacuity witness**: `theorem_one_shot` and
  `exists_nonvacuous_one_shot_witness` instantiated on `twoPointMeasure` and `sampleMeanKernel`.

## Main declarations

* `Papers.arxiv_2406_08193.empiricalRisk_decodeModel_vqEncoder_le`
* `Papers.arxiv_2406_08193.thm2_part_i_empiricalRisk`
* `Papers.arxiv_2406_08193.hoeffding_genError_sampleMeasure`
* `Papers.arxiv_2406_08193.prob_exists_codeword_genError_gt_le`
* `Papers.arxiv_2406_08193.thm2_part_ii_genError`
* `Papers.arxiv_2406_08193.theorem_one_shot`
* `Papers.arxiv_2406_08193.exists_nonvacuous_one_shot_witness`

## Source correspondence

* `main.tex`, Section III Theorem 2 (lines 198–228, Eqs. (8)–(9)) and Section V
  (Proof of Theorem 2, lines 354–358).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_08193

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2406_08193

/-! ### Theorem 2: One-Shot Empirical Risk and Generalization Bounds -/

section TheoremTwo

variable {Z W : Type*} [NormedAddCommGroup W]

/-- Pointwise empirical risk bound for the vector quantizer encoder whenever $\|w -
\tilde{W}_{\mathbf{U}}[\mathcal{E}_{\mathrm{VQ}}(w, \mathbf{U})]\| \le \epsilon$ (`main.tex`,
Theorem 2 Part i, Eq. (8), line 202). -/
theorem empiricalRisk_decodeModel_vqEncoder_le {n N : ℕ} [NeZero N] {ℓ : Z → W → ℝ} {L : ℝ}
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    {W_eps : W → (Fin N → W) → Fin N → W} (hW_eps : IsValidPrecision W_eps)
    (s : Fin n → Z) (w : W) (c : Fin N → W) {ε : ℝ} (hdist : ‖w - c (vqEncoder w c)‖ ≤ ε) :
    empiricalRisk ℓ s (decodeModel c (vqEncoder w c) (W_eps w c (vqEncoder w c))) ≤
      empiricalRisk ℓ s w +
        2 * L * (ε - precisionGain w c (vqEncoder w c) (W_eps w c (vqEncoder w c))) := by
  set k := vqEncoder w c; set w_e := W_eps w c k
  have h1 := empiricalRisk_decodeModel_le hL hL_nn s w c k w_e
  have h_gain_le : precisionGain w c k w_e ≤ ε :=
    (precisionGain_le_norm w c k w_e).trans ((isValidPrecision_iff.mp hW_eps w c k).1.trans hdist)
  have h_sub_nn : 0 ≤ ε - precisionGain w c k w_e := sub_nonneg.mpr h_gain_le
  have h2 : L * (‖w - c k‖ - precisionGain w c k w_e) ≤ L * (ε - precisionGain w c k w_e) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hdist _) hL_nn
  nlinarith

private theorem joint_vqFailure_eq_preimage (n N : ℕ) [NeZero N] (ε : ℝ) :
    {p : ((Fin n → Z) × W) × (Fin N → W) | ε < ‖p.1.2 - p.2 (vqEncoder p.1.2 p.2)‖} =
      (fun p : ((Fin n → Z) × W) × (Fin N → W) ↦ (p.1.2, p.2)) ⁻¹'
        {q : W × (Fin N → W) | ∀ i : Fin N, (q.1, q.2 i) ∉ distortionBall ε} := by
  ext p; exact lt_norm_sub_vqEncoder_iff p.1.2 p.2 ε

variable [MeasurableSpace Z] [SecondCountableTopology W]
  [MeasurableSpace W] [OpensMeasurableSpace W]

private theorem measurableSet_joint_vqFailureSet (n N : ℕ) [NeZero N] (ε : ℝ) : MeasurableSet
      {p : ((Fin n → Z) × W) × (Fin N → W) | ε < ‖p.1.2 - p.2 (vqEncoder p.1.2 p.2)‖} := by
  rw [joint_vqFailure_eq_preimage n N ε]
  exact ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    (measurableSet_vqFailureSet N ε)

private theorem jointSampleModel_prob_vqEncoder_gt_le (μ : Measure Z) [IsProbabilityMeasure μ]
    (n : ℕ) (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] (Q : Measure W)
    [IsProbabilityMeasure Q] (N : ℕ) [NeZero N] (ε : ℝ) (hadm : ∃ P_W_hat N₁ N₂ γ,
      IsAdmissibleOneShotParam (marginalModelMeasure μ n P_W_S) Q N ε P_W_hat N₁ N₂ γ) :
    ((jointSampleModelMeasure μ n P_W_S).prod (codebookMeasure Q N)).real
        {p : ((Fin n → Z) × W) × (Fin N → W) | ε < ‖p.1.2 - p.2 (vqEncoder p.1.2 p.2)‖} ≤
      oneShotFailureProb (marginalModelMeasure μ n P_W_S) Q N ε := by
  set F : Set (W × (Fin N → W)) := {q | ∀ i : Fin N, (q.1, q.2 i) ∉ distortionBall ε}
  have hF_meas : MeasurableSet F := measurableSet_vqFailureSet N ε
  have hm : Measurable (fun p : ((Fin n → Z) × W) × (Fin N → W) ↦ (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h_eq_measure : ((jointSampleModelMeasure μ n P_W_S).prod (codebookMeasure Q N))
        ((fun p : ((Fin n → Z) × W) × (Fin N → W) ↦ (p.1.2, p.2)) ⁻¹' F) =
      ((marginalModelMeasure μ n P_W_S).prod (codebookMeasure Q N)) F := by
    rw [Measure.prod_apply (hm hF_meas), Measure.prod_apply hF_meas,
      ← snd_jointSampleModelMeasure μ n P_W_S, Measure.snd,
      lintegral_map (measurable_measure_prodMk_left hF_meas) measurable_snd]; rfl
  rw [joint_vqFailure_eq_preimage n N ε, measureReal_def, h_eq_measure, ← measureReal_def,
    show F = {q : W × (Fin N → W) | ε < ‖q.1 - q.2 (vqEncoder q.1 q.2)‖} by
      ext q; exact (lt_norm_sub_vqEncoder_iff q.1 q.2 ε).symm]
  exact prob_vqEncoder_gt_le_oneShotFailureProb (marginalModelMeasure μ n P_W_S) Q N ε hadm

/-- **Theorem 2, Part i (Empirical risk)** (`main.tex`, Eq. (8), lines 200–218 and 333–354). -/
theorem thm2_part_i_empiricalRisk (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ)
    (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] (Q : Measure W) [IsProbabilityMeasure Q]
    (N : ℕ) [NeZero N] {ℓ : Z → W → ℝ} {L : ℝ} (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    {W_eps : W → (Fin N → W) → Fin N → W} (hW_eps : IsValidPrecision W_eps) (ε : ℝ)
    (hadm : ∃ P_W_hat N₁ N₂ γ,
      IsAdmissibleOneShotParam (marginalModelMeasure μ n P_W_S) Q N ε P_W_hat N₁ N₂ γ) :
    1 - oneShotFailureProb (marginalModelMeasure μ n P_W_S) Q N ε ≤
      ((jointSampleModelMeasure μ n P_W_S).prod (codebookMeasure Q N)).real
        {p : ((Fin n → Z) × W) × (Fin N → W) | empiricalRisk ℓ p.1.1
            (decodeModel p.2 (vqEncoder p.1.2 p.2) (W_eps p.1.2 p.2 (vqEncoder p.1.2 p.2))) ≤
          empiricalRisk ℓ p.1.1 p.1.2 + 2 * L * (ε - precisionGain p.1.2 p.2 (vqEncoder p.1.2 p.2)
              (W_eps p.1.2 p.2 (vqEncoder p.1.2 p.2)))} := by
  set M := (jointSampleModelMeasure μ n P_W_S).prod (codebookMeasure Q N)
  have : IsProbabilityMeasure M := inferInstance
  set E_fail : Set (((Fin n → Z) × W) × (Fin N → W)) :=
    {p | ε < ‖p.1.2 - p.2 (vqEncoder p.1.2 p.2)‖}
  have h_sub : E_failᶜ ⊆ {p : ((Fin n → Z) × W) × (Fin N → W) | empiricalRisk ℓ p.1.1
        (decodeModel p.2 (vqEncoder p.1.2 p.2) (W_eps p.1.2 p.2 (vqEncoder p.1.2 p.2))) ≤
      empiricalRisk ℓ p.1.1 p.1.2 + 2 * L * (ε - precisionGain p.1.2 p.2 (vqEncoder p.1.2 p.2)
        (W_eps p.1.2 p.2 (vqEncoder p.1.2 p.2)))} := fun p hp ↦
    empiricalRisk_decodeModel_vqEncoder_le hL hL_nn hW_eps p.1.1 p.1.2 p.2 (not_lt.mp hp)
  calc 1 - oneShotFailureProb (marginalModelMeasure μ n P_W_S) Q N ε ≤ 1 - M.real E_fail :=
        sub_le_sub_left (jointSampleModel_prob_vqEncoder_gt_le μ n P_W_S Q N ε hadm) 1
    _ = M.real E_failᶜ := (probReal_compl_eq_one_sub (measurableSet_joint_vqFailureSet n N ε)).symm
    _ ≤ _ := measureReal_mono h_sub

omit [NormedAddCommGroup W] [SecondCountableTopology W]
  [MeasurableSpace W] [OpensMeasurableSpace W] in
/-- **Hoeffding's inequality for the generalization error** of a fixed hypothesis $w \in
\mathcal{W}$ under $S \sim \mu^{\otimes n}$ ($n \ge 1$) for a $[0, 1]$-bounded loss $\ell$: for all
$t \ge 0$, $\mathbb{P}_S(\mathrm{gen}(S, w) \ge t) \le \exp(-2 n t^2)$. -/
theorem hoeffding_genError_sampleMeasure (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 1 ≤ n) {ℓ : Z → W → ℝ} (hℓ : IsUnitBoundedLoss ℓ) (w : W)
    (hm : Measurable (fun z ↦ ℓ z w)) {t : ℝ} (ht : 0 ≤ t) :
    (sampleMeasure μ n).real {s : Fin n → Z | t ≤ genError μ ℓ s w} ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set g : Z → ℝ := fun z ↦ populationRisk μ ℓ w - ℓ z w
  have hg_meas : Measurable g := measurable_const.sub hm
  have hg_int : ∫ z, g z ∂μ = 0 := by
    dsimp [g]; rw [integral_sub (integrable_const _) (hℓ.integrable hm.aestronglyMeasurable),
      integral_const, probReal_univ, one_smul, populationRisk_def, sub_self]
  have hlen : (‖populationRisk μ ℓ w - (populationRisk μ ℓ w - 1)‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
    ext; push_cast; rw [sub_sub_cancel, norm_one]; norm_num
  have hsubG_one : HasSubgaussianMGF g (1 / 4 : ℝ≥0) μ := by
    rw [← hlen]; exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hg_meas.aemeasurable
      (ae_of_all μ fun z ↦ ⟨by linarith [(isUnitBoundedLoss_iff.mp hℓ z w).2],
        by linarith [(isUnitBoundedLoss_iff.mp hℓ z w).1]⟩) hg_int
  have hsubG_coord : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (fun s : Fin n → Z ↦ g (s i)) (1 / 4 : ℝ≥0) (sampleMeasure μ n) := by
    intro i _; rw [sampleMeasure_def]
    have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i
    exact HasSubgaussianMGF.of_map (X := g) (Y := fun s : Fin n → Z ↦ s i)
      (measurable_pi_apply i).aemeasurable (by rwa [hpres.map_eq])
  have hindep : iIndepFun (fun i (s : Fin n → Z) ↦ g (s i)) (sampleMeasure μ n) := by
    rw [sampleMeasure_def]; exact iIndepFun_pi fun _ ↦ hg_meas.aemeasurable
  have hset : {s : Fin n → Z | t ≤ genError μ ℓ s w} =
      {s : Fin n → Z | (n : ℝ) * t ≤ ∑ i : Fin n, g (s i)} := by
    ext s; change t ≤ genError μ ℓ s w ↔ (n : ℝ) * t ≤ ∑ i : Fin n, g (s i)
    rw [genError_eq_inv_mul_sum hn μ ℓ s w, ← div_eq_inv_mul, le_div_iff₀' hn_pos]
  rw [hset]; refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG_coord
    (mul_nonneg hn_pos.le ht)).trans_eq ?_
  congr 1; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp [hn_ne]; ring

omit [SecondCountableTopology W] in
private theorem measurable_genError (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ}
    {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ) (hL : IsHypothesisLipschitzLoss ℓ L)
    (hL_nn : 0 ≤ L) (hℓ_meas : Measurable (Function.uncurry ℓ)) :
    Measurable (fun p : (Fin n → Z) × W ↦ genError μ ℓ p.1 p.2) := by
  have hint : ∀ w : W, Integrable (fun z ↦ ℓ z w) μ := fun w ↦
    hℓ.integrable (hℓ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hlip : LipschitzWith (Real.toNNReal L) (populationRisk μ ℓ) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro w w'
    simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL_nn] using
      hL.abs_populationRisk_sub_le (hint w) (hint w')
  have hgen_eq : (fun p : (Fin n → Z) × W ↦ genError μ ℓ p.1 p.2) =
      fun p ↦ populationRisk μ ℓ p.2 - (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (p.1 i) p.2 := by
    ext p; rw [genError_def, empiricalRisk_def]
  rw [hgen_eq]
  refine (hlip.continuous.measurable.comp measurable_snd).sub ?_
  exact Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦
    hℓ_meas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)) _

/-- Finite-codebook union bound over $i \in [N]$ integrated over the independent codebook
$\mathbf{U} \sim Q^{\otimes N}$. -/
theorem prob_exists_codeword_genError_gt_le (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 1 ≤ n) (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] (Q : Measure W)
    [IsProbabilityMeasure Q] (N : ℕ) [NeZero N] {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L) (hℓ_meas : Measurable (Function.uncurry ℓ))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ((jointSampleModelMeasure μ n P_W_S).prod (codebookMeasure Q N)).real
        {p : ((Fin n → Z) × W) × (Fin N → W) | ∃ i : Fin N,
            Real.sqrt ((Real.log (N : ℝ) + Real.log (1 / δ)) / (2 * (n : ℝ))) <
              genError μ ℓ p.1.1 (p.2 i)} ≤ δ := by
  set M := (jointSampleModelMeasure μ n P_W_S).prod (codebookMeasure Q N)
  have : IsProbabilityMeasure M := inferInstance
  set t := Real.sqrt ((Real.log (N : ℝ) + Real.log (1 / δ)) / (2 * (n : ℝ)))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (NeZero.pos N)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (N : ℝ) + Real.log (1 / δ) :=
    add_nonneg (Real.log_nonneg hN_one) (Real.log_nonneg (one_le_div hδ₀ |>.mpr hδ₁))
  set B : Fin N → Set (((Fin n → Z) × W) × (Fin N → W)) :=
    fun i ↦ {p | t ≤ genError μ ℓ p.1.1 (p.2 i)}
  have hB_meas : ∀ i : Fin N, MeasurableSet (B i) := fun i ↦
    measurableSet_le measurable_const
      ((measurable_genError μ hℓ hL hL_nn hℓ_meas).comp
        (f := fun p : ((Fin n → Z) × W) × (Fin N → W) ↦ (p.1.1, p.2 i))
        ((measurable_fst.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have h_sub : {p : ((Fin n → Z) × W) × (Fin N → W) | ∃ i : Fin N, t < genError μ ℓ p.1.1 (p.2 i)} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin N)), B i :=
    fun _ ⟨i, hi⟩ ↦ mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi.le⟩
  have hB_le : ∀ i : Fin N, M.real (B i) ≤ Real.exp (-2 * (n : ℝ) * t ^ 2) := fun i ↦ by
    rw [measureReal_def, Measure.prod_apply_symm (hB_meas i)]
    have h_slice : ∀ c : Fin N → W,
        (jointSampleModelMeasure μ n P_W_S) ((fun q : (Fin n → Z) × W ↦ (q, c)) ⁻¹' B i) ≤
          ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * t ^ 2)) := fun c ↦ by
      have hm_s : MeasurableSet {s : Fin n → Z | t ≤ genError μ ℓ s (c i)} :=
        measurableSet_le measurable_const ((measurable_genError μ hℓ hL hL_nn hℓ_meas).comp
          (measurable_id.prodMk measurable_const))
      have h_fst : (jointSampleModelMeasure μ n P_W_S)
          ((fun q : (Fin n → Z) × W ↦ (q, c)) ⁻¹' B i) =
          (sampleMeasure μ n) {s : Fin n → Z | t ≤ genError μ ℓ s (c i)} := by
        change (jointSampleModelMeasure μ n P_W_S)
            (Prod.fst ⁻¹' {s : Fin n → Z | t ≤ genError μ ℓ s (c i)}) = _
        rw [jointSampleModelMeasure_def, ← Measure.fst_apply hm_s, Measure.fst_compProd]
      rw [h_fst, ← ENNReal.ofReal_toReal (measure_ne_top (sampleMeasure μ n) _)]
      exact ENNReal.ofReal_le_ofReal (hoeffding_genError_sampleMeasure μ hn hℓ (c i)
        (hℓ_meas.comp (measurable_id.prodMk measurable_const)) (Real.sqrt_nonneg _))
    exact (ENNReal.toReal_mono (by simp) (lintegral_mono h_slice)).trans_eq
      (by simp [ENNReal.toReal_ofReal (Real.exp_nonneg _)])
  have hexp_eq : (N : ℝ) * Real.exp (-2 * (n : ℝ) * t ^ 2) = δ := by
    have ht_sq : t ^ 2 = (Real.log (N : ℝ) + Real.log (1 / δ)) / (2 * (n : ℝ)) :=
      Real.sq_sqrt (div_nonneg hlog_nn (by positivity))
    have h_arg : -2 * (n : ℝ) * t ^ 2 = -(Real.log (N : ℝ) + Real.log (1 / δ)) := by
      rw [ht_sq]; have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp [hn_ne]
    rw [h_arg, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hN_pos,
      Real.exp_neg, Real.exp_log (div_pos one_pos hδ₀), one_div, inv_inv]; field_simp [hN_pos.ne']
  calc M.real {p | ∃ i : Fin N, t < genError μ ℓ p.1.1 (p.2 i)}
      ≤ M.real (⋃ i ∈ (Finset.univ : Finset (Fin N)), B i) :=
        measureReal_mono h_sub (measure_ne_top M _)
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)), M.real (B i) :=
        measureReal_biUnion_finset_le Finset.univ B
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin N)), Real.exp (-2 * (n : ℝ) * t ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hB_le i
    _ = (N : ℝ) * Real.exp (-2 * (n : ℝ) * t ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = δ := hexp_eq

/-- **Theorem 2, Part ii (Generalization error)** (`main.tex`, Eq. (9), lines 221–225 and
356–357). -/
theorem thm2_part_ii_genError (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] (Q : Measure W) [IsProbabilityMeasure Q]
    (N : ℕ) [NeZero N] {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L) (hℓ_meas : Measurable (Function.uncurry ℓ))
    {W_eps : W → (Fin N → W) → Fin N → W} (hW_eps : IsValidPrecision W_eps)
    (ε : ℝ) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hadm : ∃ P_W_hat N₁ N₂ γ,
      IsAdmissibleOneShotParam (marginalModelMeasure μ n P_W_S) Q N ε P_W_hat N₁ N₂ γ) :
    1 - δ - oneShotFailureProb (marginalModelMeasure μ n P_W_S) Q N ε ≤
      ((jointSampleModelMeasure μ n P_W_S).prod (codebookMeasure Q N)).real
        {p : ((Fin n → Z) × W) × (Fin N → W) | genError μ ℓ p.1.1
            (decodeModel p.2 (vqEncoder p.1.2 p.2) (W_eps p.1.2 p.2 (vqEncoder p.1.2 p.2))) ≤
          Real.sqrt ((Real.log (N : ℝ) + Real.log (1 / δ)) / (2 * (n : ℝ))) + 2 * L * ε} := by
  set M := (jointSampleModelMeasure μ n P_W_S).prod (codebookMeasure Q N)
  have : IsProbabilityMeasure M := inferInstance
  set t := Real.sqrt ((Real.log (N : ℝ) + Real.log (1 / δ)) / (2 * (n : ℝ)))
  set E₁ : Set (((Fin n → Z) × W) × (Fin N → W)) := {p | ε < ‖p.1.2 - p.2 (vqEncoder p.1.2 p.2)‖}
  set E₂ : Set (((Fin n → Z) × W) × (Fin N → W)) := {p | ∃ i, t < genError μ ℓ p.1.1 (p.2 i)}
  have hE₁ : MeasurableSet E₁ := measurableSet_joint_vqFailureSet n N ε
  have hE₂ : MeasurableSet E₂ := by
    rw [show E₂ = ⋃ i : Fin N, {p | t < genError μ ℓ p.1.1 (p.2 i)} by ext p; simp [E₂]]
    exact MeasurableSet.iUnion fun i ↦
      measurableSet_lt measurable_const
        ((measurable_genError μ hℓ hL hL_nn hℓ_meas).comp
          (f := fun p : ((Fin n → Z) × W) × (Fin N → W) ↦ (p.1.1, p.2 i))
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd)))
  have h_sub : (E₁ ∪ E₂)ᶜ ⊆ {p : ((Fin n → Z) × W) × (Fin N → W) | genError μ ℓ p.1.1
        (decodeModel p.2 (vqEncoder p.1.2 p.2) (W_eps p.1.2 p.2 (vqEncoder p.1.2 p.2))) ≤
      t + 2 * L * ε} := fun p hp ↦ by
    change genError μ ℓ p.1.1 (decodeModel p.2 (vqEncoder p.1.2 p.2)
          (W_eps p.1.2 p.2 (vqEncoder p.1.2 p.2))) ≤ t + 2 * L * ε
    have hp₁ : ‖p.1.2 - p.2 (vqEncoder p.1.2 p.2)‖ ≤ ε := not_lt.mp fun h ↦ hp (Or.inl h)
    have hp₂ : ∀ i : Fin N, genError μ ℓ p.1.1 (p.2 i) ≤ t :=
      fun i ↦ not_lt.mp fun h ↦ hp (Or.inr ⟨i, h⟩)
    set k := vqEncoder p.1.2 p.2; set w_e := W_eps p.1.2 p.2 k
    have hint : ∀ w : W, Integrable (fun z ↦ ℓ z w) μ := fun w ↦
      hℓ.integrable (hℓ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have h_diff := (abs_le.mp (abs_genError_decodeModel_sub_le hL hL_nn p.1.1 p.2 k w_e
      (hint (decodeModel p.2 k w_e)) (hint (p.2 k)))).2
    have h_mul : 2 * L * ‖w_e‖ ≤ 2 * L * ε :=
      mul_le_mul_of_nonneg_left ((isValidPrecision_iff.mp hW_eps p.1.2 p.2 k).1.trans hp₁)
        (by positivity)
    linarith [hp₂ k]
  have h1 := jointSampleModel_prob_vqEncoder_gt_le μ n P_W_S Q N ε hadm
  have h2 := prob_exists_codeword_genError_gt_le μ hn P_W_S Q N hℓ hL hL_nn hℓ_meas hδ₀ hδ₁
  have h_u : M.real (E₁ ∪ E₂) ≤ δ + oneShotFailureProb (marginalModelMeasure μ n P_W_S) Q N ε := by
    linarith [measureReal_union_le (μ := M) E₁ E₂]
  calc 1 - δ - oneShotFailureProb (marginalModelMeasure μ n P_W_S) Q N ε
      = 1 - (δ + oneShotFailureProb (marginalModelMeasure μ n P_W_S) Q N ε) := by ring
    _ ≤ 1 - M.real (E₁ ∪ E₂) := sub_le_sub_left h_u 1
    _ = M.real (E₁ ∪ E₂)ᶜ := (probReal_compl_eq_one_sub (hE₁.union hE₂)).symm
    _ ≤ _ := measureReal_mono h_sub (measure_ne_top M _)

/-- **Combined Theorem 2 (`main.tex`, lines 198–225)**. -/
theorem theorem_one_shot (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] (Q : Measure W) [IsProbabilityMeasure Q]
    (N : ℕ) [NeZero N] {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L) (hℓ_meas : Measurable (Function.uncurry ℓ))
    {W_eps : W → (Fin N → W) → Fin N → W} (hW_eps : IsValidPrecision W_eps)
    (ε : ℝ) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hadm : ∃ P_W_hat N₁ N₂ γ,
      IsAdmissibleOneShotParam (marginalModelMeasure μ n P_W_S) Q N ε P_W_hat N₁ N₂ γ) :
    (1 - oneShotFailureProb (marginalModelMeasure μ n P_W_S) Q N ε ≤
      ((jointSampleModelMeasure μ n P_W_S).prod (codebookMeasure Q N)).real
        {p : ((Fin n → Z) × W) × (Fin N → W) | empiricalRisk ℓ p.1.1
            (decodeModel p.2 (vqEncoder p.1.2 p.2) (W_eps p.1.2 p.2 (vqEncoder p.1.2 p.2))) ≤
          empiricalRisk ℓ p.1.1 p.1.2 + 2 * L * (ε - precisionGain p.1.2 p.2 (vqEncoder p.1.2 p.2)
              (W_eps p.1.2 p.2 (vqEncoder p.1.2 p.2)))}) ∧
    (1 - δ - oneShotFailureProb (marginalModelMeasure μ n P_W_S) Q N ε ≤
      ((jointSampleModelMeasure μ n P_W_S).prod (codebookMeasure Q N)).real
        {p : ((Fin n → Z) × W) × (Fin N → W) | genError μ ℓ p.1.1
            (decodeModel p.2 (vqEncoder p.1.2 p.2) (W_eps p.1.2 p.2 (vqEncoder p.1.2 p.2))) ≤
          Real.sqrt ((Real.log (N : ℝ) + Real.log (1 / δ)) / (2 * (n : ℝ))) + 2 * L * ε}) :=
  ⟨thm2_part_i_empiricalRisk μ n P_W_S Q N hL hL_nn hW_eps ε hadm,
   thm2_part_ii_genError μ hn P_W_S Q N hℓ hL hL_nn hℓ_meas hW_eps ε hδ₀ hδ₁ hadm⟩

private theorem four_le_log_two_five_six : (4 : ℝ) ≤ Real.log (256 : ℝ) := by
  have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have h2 : Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hh : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
  have h1e : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (1 / 2)]
  have h2e : Real.exp 2 ≤ 16 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have h4e : Real.exp 4 ≤ 256 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 2]
  rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) h4e

private theorem dirac_zero_eq_withDensity_twoPoint :
    Measure.dirac (0 : ℝ) =
      twoPointMeasure.withDensity (Set.indicator {(0 : ℝ)} (fun _ ↦ 2)) := by
  ext s hs
  have hm : Measurable (s.indicator (Set.indicator {(0 : ℝ)} (fun _ : ℝ ↦ (2 : ℝ≥0∞)))) :=
    (measurable_const.indicator (measurableSet_singleton 0)).indicator hs
  rw [twoPointMeasure_def, withDensity_add_measure, withDensity_smul_measure,
    withDensity_smul_measure, add_apply, smul_apply, smul_apply,
    withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    ← lintegral_indicator hs, lintegral_dirac' 0 hm, lintegral_dirac' 1 hm,
    Measure.dirac_apply' 0 hs]
  by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;>
    simp [h0, h1, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private theorem rnDeriv_dirac_zero_twoPoint :
    ((Measure.dirac (0 : ℝ)).rnDeriv twoPointMeasure 0).toReal = 2 := by
  let g : ℝ → ℝ≥0∞ := Set.indicator {(0 : ℝ)} (fun _ ↦ 2)
  have hae : (Measure.dirac (0 : ℝ)).rnDeriv twoPointMeasure =ᵐ[twoPointMeasure] g := by
    rw [dirac_zero_eq_withDensity_twoPoint]
    exact Measure.rnDeriv_withDensity twoPointMeasure
      (measurable_const.indicator (measurableSet_singleton 0))
  have h0_eq : (Measure.dirac (0 : ℝ)).rnDeriv twoPointMeasure 0 = g 0 := by
    by_contra hne
    have hsub : {(0 : ℝ)} ⊆ {x | (Measure.dirac (0 : ℝ)).rnDeriv twoPointMeasure x ≠ g x} :=
      fun x hx ↦ by rwa [mem_singleton_iff.mp hx]
    have hzero : twoPointMeasure {(0 : ℝ)} = 0 := measure_mono_null hsub (ae_iff.mp hae)
    rw [twoPointMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' 0 (measurableSet_singleton 0),
      Measure.dirac_apply' 1 (measurableSet_singleton 0)] at hzero
    simp at hzero
  rw [h0_eq]; simp [g]

private theorem ae_marginal_twoPoint_mem_Icc :
    ∀ᵐ w ∂marginalModelMeasure twoPointMeasure 2 sampleMeanKernel, w ∈ Icc (0 : ℝ) 1 := by
  have h2 : ∀ᵐ z ∂twoPointMeasure, z ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff, twoPointMeasure_def]
    change ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ))
      (Icc (0 : ℝ) 1)ᶜ = 0
    simp [add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Icc.compl]
  have h0 : ∀ᵐ s : Fin 2 → ℝ ∂sampleMeasure twoPointMeasure 2, s 0 ∈ Icc (0 : ℝ) 1 := by
    rw [sampleMeasure_def]
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin 2 ↦ twoPointMeasure) 0).quasiMeasurePreserving.ae h2
  have h1 : ∀ᵐ s : Fin 2 → ℝ ∂sampleMeasure twoPointMeasure 2, s 1 ∈ Icc (0 : ℝ) 1 := by
    rw [sampleMeasure_def]
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin 2 ↦ twoPointMeasure) 1).quasiMeasurePreserving.ae h2
  have hs : ∀ᵐ s ∂sampleMeasure twoPointMeasure 2,
      sampleMeanKernel s (Icc (0 : ℝ) 1)ᶜ = 0 := by
    filter_upwards [h0, h1] with s hs0 hs1
    rw [sampleMeanKernel_apply, Measure.dirac_apply' _ measurableSet_Icc.compl,
      indicator_of_notMem (by rw [mem_compl_iff, not_not, mem_Icc]; exact
        ⟨by linarith [hs0.1, hs1.1], by linarith [hs0.2, hs1.2]⟩)]
  rw [ae_iff, marginalModelMeasure_def]
  change (sampleMeanKernel ∘ₘ sampleMeasure twoPointMeasure 2) (Icc (0 : ℝ) 1)ᶜ = 0
  rw [Measure.bind_apply measurableSet_Icc.compl (Kernel.aemeasurable _)]
  exact (lintegral_eq_zero_iff (Kernel.measurable_coe _ measurableSet_Icc.compl)).mpr hs

/-- Concrete non-degenerate joint non-vacuity witness on $Z = \mathbb{R}$ and $W = \mathbb{R}$ with
$n = 2 \ge 2$, non-Dirac `twoPointMeasure`, data-dependent `sampleMeanKernel`, and non-constant
$1$-Lipschitz `clippedDistLoss`, showing all hypotheses of Theorem 2 hold with
$1 - \delta - \tau_\epsilon > 0$. -/
theorem exists_nonvacuous_one_shot_witness :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (n : ℕ) (_ : 2 ≤ n)
      (P_W_S : Kernel (Fin n → ℝ) ℝ) (_ : IsMarkovKernel P_W_S)
      (Q : Measure ℝ) (_ : IsProbabilityMeasure Q) (N N₁ N₂ : ℕ) (_ : NeZero N)
      (P_W_hat : Kernel ℝ ℝ) (ℓ : ℝ → ℝ → ℝ) (L ε δ γ : ℝ),
      (∀ a, μ ≠ Measure.dirac a) ∧ (∀ a, Q ≠ Measure.dirac a) ∧
      P_W_S (fun _ ↦ 0) ≠ P_W_S (fun _ ↦ 1) ∧
      IsUnitBoundedLoss ℓ ∧ IsHypothesisLipschitzLoss ℓ L ∧ ℓ 0 0 ≠ ℓ 0 1 ∧
      0 < L ∧ 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ Measurable (Function.uncurry ℓ) ∧
      IsAdmissibleOneShotParam (marginalModelMeasure μ n P_W_S) Q N ε P_W_hat N₁ N₂ γ ∧
      0 < 1 - δ - oneShotFailureProb (marginalModelMeasure μ n P_W_S) Q N ε := by
  let δ0 : Measure ℝ := Measure.dirac 0
  set P_W := marginalModelMeasure twoPointMeasure 2 sampleMeanKernel
  set P_hat := Kernel.const ℝ δ0
  have hac0 : δ0 ≪ twoPointMeasure := by
    dsimp [δ0]; rw [dirac_zero_eq_withDensity_twoPoint]; exact withDensity_absolutelyContinuous _ _
  have hF : ∀ {w : ℝ}, w ∈ Icc (0 : ℝ) 1 →
      δ0.real {w' : ℝ | (w, w') ∉ distortionBall (1 : ℝ)} = 0 := fun {w} hw ↦ by
    dsimp [δ0]
    rw [Measure.dirac_real_apply, indicator_of_notMem]; simp only [mem_ofPred_eq, not_not,
      mem_distortionBall_iff, sub_zero, Real.norm_eq_abs, abs_of_nonneg hw.1]; exact hw.2
  have hFI : ∀ {w : ℝ}, w ∈ Icc (0 : ℝ) 1 → δ0.real {w' : ℝ | (w, w') ∉
      distortionBall (1 : ℝ) ∩ infoSublevelSet P_hat twoPointMeasure 256 1} = 0 := fun {w} hw ↦ by
    dsimp [δ0]
    rw [Measure.dirac_real_apply, indicator_of_notMem]
    change ¬¬((w, (0 : ℝ)) ∈ distortionBall (1 : ℝ) ∧
      (w, (0 : ℝ)) ∈ infoSublevelSet P_hat twoPointMeasure 256 1)
    rw [not_not]; refine ⟨?_, ?_⟩
    · simp only [mem_distortionBall_iff, sub_zero, Real.norm_eq_abs, abs_of_nonneg hw.1]; exact hw.2
    · rw [mem_infoSublevelSet_iff, Kernel.const_apply, rnDeriv_dirac_zero_twoPoint,
        show ((256 : ℕ) : ℝ) = 256 by norm_num]
      linarith [four_le_log_two_five_six]
  have hI : ∀ {w : ℝ}, w ∈ Icc (0 : ℝ) 1 →
      δ0.real {w' : ℝ | (w, w') ∉ infoSublevelSet P_hat twoPointMeasure 256 1} = 0 :=
    fun {w} hw ↦ by
      have hsub : {w' : ℝ | (w, w') ∉ infoSublevelSet P_hat twoPointMeasure 256 1} ⊆
          {w' : ℝ | (w, w') ∉
            distortionBall (1 : ℝ) ∩ infoSublevelSet P_hat twoPointMeasure 256 1} :=
        fun _ hw' h ↦ hw' h.2
      exact le_antisymm ((measureReal_mono hsub).trans_eq (hFI hw)) measureReal_nonneg
  have hae := ae_marginal_twoPoint_mem_Icc
  have hdist_ae : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[P_W]
      fun w ↦ ((P_hat w).real {w' : ℝ | (w, w') ∉ distortionBall (1 : ℝ)}) ^ 2 :=
    hae.mono fun w hw ↦ by simp only [P_hat, Kernel.const_apply, hF hw]; norm_num
  have hinfo_ae : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[P_W]
      fun w ↦ (P_hat w).real {w' : ℝ | (w, w') ∉ infoSublevelSet P_hat twoPointMeasure 256 1} :=
    hae.mono fun w hw ↦ by simp only [P_hat, Kernel.const_apply, hI hw]
  have hadm : IsAdmissibleOneShotParam P_W twoPointMeasure 512 1 P_hat 256 2 1 :=
    ⟨inferInstance, ae_of_all _ fun _ ↦ hac0, by decide, by decide, zero_lt_one, by decide,
      hae.mono fun w hw ↦ by simp only [P_hat, Kernel.const_apply, hF hw]; norm_num,
      hae.mono fun w hw ↦ by
        simp only [P_hat, Kernel.const_apply, hFI hw, zero_add]
        exact Real.exp_le_one_iff.mpr (by linarith [Real.exp_pos (-1 : ℝ)]),
      (integrable_const (0 : ℝ)).congr hdist_ae,
      (integrable_const (0 : ℝ)).congr hinfo_ae⟩
  have hprob_le :
      oneShotFailureProb P_W twoPointMeasure 512 1 ≤ (2 : ℝ) * Real.exp (-Real.exp 1) := by
    calc oneShotFailureProb P_W twoPointMeasure 512 1
        ≤ oneShotFailureTerm P_W twoPointMeasure 1 P_hat 256 2 1 := by
          rw [oneShotFailureProb_def]
          refine csInf_le ⟨0, ?_⟩ ⟨P_hat, 256, 2, 1, hadm, rfl⟩
          rintro t ⟨_, _, _, _, _, rfl⟩
          exact oneShotFailureTerm_nonneg _ _ _ _ _ _ _
      _ = (2 : ℝ) * Real.exp (-Real.exp 1) := by
          rw [oneShotFailureTerm_def, ← integral_congr_ae hdist_ae, ← integral_congr_ae hinfo_ae]
          simp
  have hee1 : (3 : ℝ) ≤ Real.exp (Real.exp 1) := by
    linarith [Real.add_one_le_exp 1, Real.add_one_le_exp (Real.exp 1)]
  have hexp_neg : Real.exp (-Real.exp 1) ≤ 1 / 3 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hee1
  exact ⟨twoPointMeasure, inferInstance, 2, le_rfl, sampleMeanKernel, inferInstance,
    twoPointMeasure, inferInstance, 512, 256, 2, inferInstance, P_hat, clippedDistLoss,
    1, 1, 1 / 10, 1, twoPointMeasure_ne_dirac, twoPointMeasure_ne_dirac,
    sampleMeanKernel_zero_ne_one, isUnitBoundedLoss_clippedDistLoss,
    isHypothesisLipschitzLoss_clippedDistLoss, clippedDistLoss_zero_zero_ne_zero_one, zero_lt_one,
    zero_lt_one, by norm_num, by norm_num, measurable_uncurry_clippedDistLoss_real, hadm,
    by linarith⟩

end TheoremTwo

end Papers.arxiv_2406_08193
