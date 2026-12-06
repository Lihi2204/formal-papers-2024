/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqing Wang, Yuan Zhou, "A quantitative
   second order Sobolev regularity for (inhmogeneous) normalized $p(\cdot)$-Laplace equations",
   arXiv:2403.03784v1, https://arxiv.org/abs/2403.03784. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NormalizedPLaplace.Defs
public import PaperLib.Analysis.PDE.NormalizedPLaplace.WeakJacobian
public import Papers.arxiv_2403_03784.Caccioppoli
public import Papers.arxiv_2403_03784.Defs

import PaperLib.Analysis.PDE.NormalizedPLaplace.SobolevPoincare
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Sobolev
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion

/-!
# Concentric-Ball Higher-Integrability Bootstrap for Normalized $p(\cdot)$-Laplace Equations

Quantitative concentric-ball Sobolev–Poincaré and Gehring higher-integrability bootstrap
(`exists_higherIntegrability_of_caccioppoli_ball`) and explicit parameter-only higher-integrability
API (`higherIntegrabilityDelta`, `higherIntegrabilityConst`, and
`higherIntegrability_of_unnormalized_caccioppoli`) for Section 4 of Wang–Zhou
(`arXiv:2403.03784v1`).

## Main declarations

* `Papers.arxiv_2403_03784.exists_higherIntegrability_of_caccioppoli_ball`,
  `Papers.arxiv_2403_03784.higherIntegrabilityDelta`,
  `Papers.arxiv_2403_03784.higherIntegrabilityConst`,
  `Papers.arxiv_2403_03784.instFactOneLeOfRealTwoAddHigherIntegrabilityDelta`,
  `Papers.arxiv_2403_03784.higherIntegrability_of_unnormalized_caccioppoli`.

## Source correspondence

* Section 4, proof of Lemma 4.1 (`\label{lem4-2}`, `\eqref{xxx1}`, `main.tex` L1701–1766) of
  `arXiv:2403.03784v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03784

open Filter InnerProductSpace MeasureTheory Metric Module NormalizedPLaplace PaperLib
  PaperLib.Curvilinear PaperLib.NormalizedPLaplace Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal Gradient Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace
  Topology

noncomputable section

section HigherIntegrabilityBootstrap

private lemma aestronglyMeasurable_rpow_of_nonneg_on {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) {φ : α → ℝ}
    (hφ : AEStronglyMeasurable φ (μ.restrict S)) (hnn : ∀ x ∈ S, 0 ≤ φ x) {p : ℝ} (hp : 0 ≤ p) :
    AEStronglyMeasurable (fun x ↦ φ x ^ p) (μ.restrict S) := by
  refine (((Real.continuous_rpow_const hp).comp
    (continuous_id.max (continuous_const (y := (0 : ℝ))))).comp_aestronglyMeasurable hφ).congr ?_
  filter_upwards [ae_restrict_mem hS] with x hx; simp [max_eq_left (hnn x hx)]

private lemma setAverage_nonneg_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {φ : α → ℝ} (hnn : ∀ᵐ x ∂μ.restrict S, 0 ≤ φ x) : 0 ≤ ⨍ x in S, φ x ∂μ := by
  rw [setAverage_eq]
  exact smul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg_of_ae hnn)

private lemma setLAverage_ofReal_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) {φ : α → ℝ} (hInt : IntegrableOn φ S μ)
    (hnn : ∀ x ∈ S, 0 ≤ φ x) :
    ⨍⁻ x in S, ENNReal.ofReal (φ x) ∂μ = ENNReal.ofReal (⨍ x in S, φ x ∂μ) := by
  rw [setLAverage_eq, ofReal_setAverage hInt (ae_restrict_of_forall_mem hS hnn)]

private lemma fact_one_le_ofReal_of_one_le {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩

private lemma aestronglyMeasurable_weakJacobianMatrix {n : ℕ} {q : ℝ≥0∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ q F) :
    AEStronglyMeasurable (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x))
      (volume.restrict U) := by
  obtain ⟨D, hD⟩ := exists_hasWeakFDerivOn_of_memW1pLoc hU hF
  have hproj : ∀ i : Fin n, Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) := fun i ↦ by
    simpa [EuclideanSpace.inner_single_left] using
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).continuous
  have hcont : Continuous
      (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        √(∑ i : Fin n, ∑ j : Fin n, ((T (EuclideanSpace.single j (1 : ℝ))) i) ^ 2)) :=
    Real.continuous_sqrt.comp <| continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        ((hproj i).comp (continuous_id.clm_apply continuous_const)).pow 2
  refine (hcont.comp_aestronglyMeasurable hD.locallyIntegrableOn_deriv.aestronglyMeasurable).congr
    ?_
  filter_upwards [weakJacobianMatrix_ae_eq hU hD] with x hx
  rw [frobeniusNorm_eq_sqrt_sum, hx]; rfl

private lemma measureReal_ball_eq_pow_mul {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) :
    volume.real (ball z r) = r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume z hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def]

private lemma setAverage_ball_le_mul_of_le {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hInt : IntegrableOn φ (ball y r₂) volume) (hnn : ∀ x ∈ ball y r₂, 0 ≤ φ x) :
    ⨍ x in ball y r₁, φ x ∂volume ≤ (r₂ / r₁) ^ n * ⨍ x in ball y r₂, φ x ∂volume := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  have hω : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hrat : (volume.real (ball y r₁))⁻¹ = (r₂ / r₁) ^ n * (volume.real (ball y r₂))⁻¹ := by
    rw [measureReal_ball_eq_pow_mul y hr₁, measureReal_ball_eq_pow_mul y hr₂, div_pow]
    field_simp [hr₁.ne', hr₂.ne', hω.ne']
  have hmono := setIntegral_mono_set hInt (ae_restrict_of_forall_mem measurableSet_ball hnn)
    (ball_subset_ball hr₁₂).eventuallySubset
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hrat, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr measureReal_nonneg)) (by positivity)

private lemma integrableOn_abs_rpow_of_ae_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : μ S ≠ ∞) {G : α → ℝ} (hG : AEStronglyMeasurable G (μ.restrict S))
    (hbdd : ∃ M : ℝ, ∀ᵐ x ∂μ.restrict S, |G x| ≤ M) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun x ↦ |G x| ^ p) S μ := by
  obtain ⟨M, hM⟩ := hbdd
  refine (integrableOn_const (C := max M 0 ^ p) hS).mono'
    (((Real.continuous_rpow_const hp.le).comp continuous_abs).comp_aestronglyMeasurable hG) ?_
  filter_upwards [hM] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  exact Real.rpow_le_rpow (abs_nonneg _) (hx.trans (le_max_left M 0)) hp.le

private lemma rpow_setAverage_sq_le_rpow_setAverage_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) (hSfin : μ S ≠ ∞) {G : α → ℝ}
    (hG : AEStronglyMeasurable G (μ.restrict S))
    (hbdd : ∃ M : ℝ, ∀ᵐ x ∂μ.restrict S, |G x| ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    (⨍ x in S, G x ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤
      (⨍ x in S, |G x| ^ (2 + δ) ∂μ) ^ (1 / (2 + δ)) := by
  have hp_pos : 0 < 2 + δ := by linarith
  have hInt2 : IntegrableOn (fun x ↦ G x ^ 2) S μ :=
    (integrableOn_abs_rpow_of_ae_bdd hSfin hG hbdd two_pos).congr_fun
      (fun x _ ↦ by dsimp only; rw [Real.rpow_two, sq_abs]) hS
  have hInt_p := integrableOn_abs_rpow_of_ae_bdd hSfin hG hbdd hp_pos
  let q : ℝ := (2 + δ) / 2
  have hjensen := TauCeti.rpow_laverage_le_laverage_rpow (μ := μ.restrict S)
    (u := fun x ↦ ENNReal.ofReal (G x ^ 2)) (by dsimp [q]; linarith : 1 ≤ q)
  have hu_q : ∀ x, (ENNReal.ofReal (G x ^ 2)) ^ q = ENNReal.ofReal (|G x| ^ (2 + δ)) := fun x ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity), ← sq_abs (G x),
      ← Real.rpow_natCast |G x| 2, ← Real.rpow_mul (abs_nonneg _)]; congr 2; dsimp [q]; ring
  simp_rw [hu_q] at hjensen
  change (⨍⁻ x in S, ENNReal.ofReal (G x ^ 2) ∂μ) ^ q ≤
    ⨍⁻ x in S, ENNReal.ofReal (|G x| ^ (2 + δ)) ∂μ at hjensen
  have havg2_nn : 0 ≤ ⨍ x in S, G x ^ 2 ∂μ :=
    setAverage_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have havgp_nn : 0 ≤ ⨍ x in S, |G x| ^ (2 + δ) ∂μ :=
    setAverage_nonneg_of_ae (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  rw [setLAverage_ofReal_eq hS hInt2 (fun _ _ ↦ sq_nonneg _),
    setLAverage_ofReal_eq hS hInt_p (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg havg2_nn (by positivity)] at hjensen
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg havg2_nn q)
    ((ENNReal.ofReal_le_ofReal_iff havgp_nn).mp hjensen) (one_div_nonneg.mpr hp_pos.le)
  rwa [← Real.rpow_mul havg2_nn,
    show q * (1 / (2 + δ)) = 1 / 2 by dsimp [q]; field_simp [hp_pos.ne']] at hr

private lemma memLp_restrict_iff_lintegral_lt_top {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {S : Set α} {p : ℝ} (hp : 0 < p) {f : α → E}
    (hf : AEStronglyMeasurable f (μ.restrict S)) :
    MemLp f (ENNReal.ofReal p) (μ.restrict S) ↔ ∫⁻ x in S, ‖f x‖ₑ ^ p ∂μ < ∞ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le, one_div]
  refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hp.le) h.ne⟩
  have hpow := ENNReal.rpow_lt_top_of_nonneg hp.le h.ne
  rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at hpow

private lemma memW1pLoc_of_quarter_ball_integrableOn {n : ℕ} (hn : 2 ≤ n)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / (n : ℝ))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F)
    (hDF_loc : ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R → closedBall z R ⊆ U →
      IntegrableOn (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ))
        (ball z ((1 / 4 : ℝ) * R)) volume) :
    MemW1pLoc volume ⟨U, hU⟩ (ENNReal.ofReal (2 + δ)) F := by
  classical
  let q_real : ℝ := 2 + δ
  have hq_pos : 0 < q_real := by dsimp [q_real]; linarith
  let q : ℝ≥0∞ := ENNReal.ofReal q_real
  have : Fact (1 ≤ q) := fact_one_le_ofReal_of_one_le (by dsimp [q_real]; linarith)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  rw [memW1pLoc_iff_forall_w1pVec]
  intro V hVc hVU
  obtain ⟨w₂_vec, hw₂_vec⟩ := (memW1pLoc_iff_forall_w1pVec.mp hF) V hVc hVU
  have hcover_ex : ∀ z : closure (V : Set (EuclideanSpace ℝ (Fin n))),
      ∃ R : ℝ, 0 < R ∧ closedBall z.1 R ⊆ U := fun z ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z.1 (hVU z.2)
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (by linarith)).trans hball⟩
  choose R_z hR_pos hR_sub using hcover_ex
  let B_z : closure (V : Set (EuclideanSpace ℝ (Fin n))) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun z ↦ ball z.1 ((1 / 4 : ℝ) * R_z z)
  obtain ⟨S, hS_cov⟩ := hVc.elim_finite_subcover B_z (fun _ ↦ isOpen_ball) fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by linarith [hR_pos ⟨x, hx⟩])⟩
  have hV_cov : (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ z ∈ S, B_z z :=
    subset_closure.trans hS_cov
  have hcoord : ∀ i : Fin n, ∃ w_q : W1p volume V q,
      W1p.value w_q =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ F x i := by
    intro i
    let w₂ : W1p volume V 2 := w₂_vec i
    have hw₂ : W1p.value w₂ =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ F x i := by
      filter_upwards [W1pVec.value_apply_ae w₂_vec, hw₂_vec] with x hx1 hx2
      exact (hx1 i).symm.trans (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hx2)
    have hweak_V : HasWeakFDerivOn volume V (fun x ↦ F x i)
        (fun x ↦ innerSL ℝ (W1p.gradient w₂ x)) := (W1p.hasWeakFDerivOn w₂).congr_ae hw₂
    have hFi_B : ∀ z ∈ S, ∫⁻ x in B_z z, ‖F x i‖ₑ ^ q_real ∂volume < ∞ := by
      intro z _
      let O_z : Opens (EuclideanSpace ℝ (Fin n)) := ⟨B_z z, isOpen_ball⟩
      have hOz_U : closure (O_z : Set (EuclideanSpace ℝ (Fin n))) ⊆ U :=
        closure_ball_subset_closedBall.trans
          ((closedBall_subset_closedBall (by linarith [hR_pos z])).trans (hR_sub z))
      obtain ⟨u_vec, hu_vec⟩ :=
        (memW1pLoc_iff_forall_w1pVec.mp hF) O_z isBounded_ball.isCompact_closure hOz_U
      let u_z : W1p volume O_z 2 := u_vec i
      have hu_z : W1p.value u_z =ᵐ[volume.restrict (O_z : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ F x i := by
        filter_upwards [W1pVec.value_apply_ae u_vec, hu_vec] with x hx1 hx2
        exact (hx1 i).symm.trans (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hx2)
      let q_nn : ℝ≥0 := q_real.toNNReal
      have hq_nn_coe : (q_nn : ℝ) = q_real := Real.coe_toNNReal q_real hq_pos.le
      have hpq : (2 : ℝ≥0∞) ≤ (q_nn : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, hq_nn_coe]
        simpa [q_real] using ENNReal.ofReal_le_ofReal (by linarith : (2 : ℝ) ≤ 2 + δ)
      let δ_sp : ℝ := (2 : ℝ)⁻¹ - (q_nn : ℝ)⁻¹
      have hδ_sp_lt : δ_sp < (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)⁻¹ := by
        rw [finrank_euclideanSpace_fin]; dsimp [δ_sp]; rw [hq_nn_coe]
        have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        rw [show (2 : ℝ)⁻¹ - (2 + δ)⁻¹ = δ / (2 * (2 + δ)) by field_simp [hq_pos.ne']; ring,
          div_lt_iff₀ (by positivity)]
        calc δ ≤ 1 / (n : ℝ) := hδ_le
          _ = (n : ℝ)⁻¹ * 1 := by rw [one_div, mul_one]
          _ < (n : ℝ)⁻¹ * (2 * (2 + δ)) := by gcongr; linarith
      have hsp := W1p.setLAverage_rpow_enorm_value_sub_setAverage_le_of_ball_subset
        (mu := volume) (Omega := O_z) (p₀ := 2) (p := 2) (q := q_nn) (δ := δ_sp)
        ENNReal.ofNat_ne_top le_rfl (by linarith [hR_pos z]) subset_rfl hpq (by simp [δ_sp])
        hδ_sp_lt u_z
      have hgrad_lt_top : (⨍⁻ x in B_z z, ‖W1p.gradient u_z x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume) ^
          (2 : ℝ≥0∞).toReal⁻¹ < ∞ := by
        rw [ENNReal.toReal_ofNat, setLAverage_eq]
        have heq : ∀ x, ‖W1p.gradient u_z x‖ₑ ^ (2 : ℝ) = ‖‖W1p.gradient u_z x‖ ^ 2‖ₑ :=
          fun x ↦ by
            rw [Real.eNorm_eq_ofReal (sq_nonneg _), ← ofReal_norm,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
        simp_rw [heq]
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
          (ENNReal.div_lt_top (Lp.memLp (W1p.gradient u_z)).norm.integrable_sq.2.ne
            (measure_ball_pos volume z.1 (by linarith [hR_pos z])).ne').ne
      have hlhs_lt := hsp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgrad_lt_top)
      have hlhs_avg_lt : ⨍⁻ x in B_z z,
          ‖W1p.value u_z x - ⨍ y in B_z z, W1p.value u_z y ∂volume‖ₑ ^ q_real ∂volume < ∞ := by
        have hpow := ENNReal.rpow_lt_top_of_nonneg hq_pos.le hlhs_lt.ne
        rwa [← ENNReal.rpow_mul, hq_nn_coe, inv_mul_cancel₀ hq_pos.ne', ENNReal.rpow_one] at hpow
      let m_avg := ⨍ y in B_z z, W1p.value u_z y ∂volume
      have hsub_int : ∫⁻ x in B_z z, ‖F x i - m_avg‖ₑ ^ q_real ∂volume < ∞ := by
        have hae : ∀ᵐ x ∂volume.restrict (B_z z),
            ‖F x i - m_avg‖ₑ ^ q_real = ‖W1p.value u_z x - m_avg‖ₑ ^ q_real := by
          filter_upwards [hu_z] with x hx; rw [hx]
        rw [lintegral_congr_ae hae, ← measure_mul_setLAverage _ measure_ball_lt_top.ne]
        exact ENNReal.mul_lt_top measure_ball_lt_top hlhs_avg_lt
      have hmem_sub : MemLp (fun x ↦ F x i - m_avg) q (volume.restrict (B_z z)) :=
        (memLp_restrict_iff_lintegral_lt_top hq_pos
          (((Lp.aestronglyMeasurable (W1p.value u_z)).congr hu_z).sub
            aestronglyMeasurable_const)).mpr hsub_int
      have : IsFiniteMeasure (volume.restrict (B_z z)) :=
        isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
      have hmem_Fi : MemLp (fun x ↦ F x i) q (volume.restrict (B_z z)) :=
        (hmem_sub.add (memLp_const m_avg)).ae_eq
          (Eventually.of_forall fun x ↦ sub_add_cancel (F x i) m_avg)
      exact (memLp_restrict_iff_lintegral_lt_top hq_pos hmem_Fi.aestronglyMeasurable).mp hmem_Fi
    have hFi_memLp_V : MemLp (fun x ↦ F x i) q (volume.restrict V) :=
      (memLp_restrict_iff_lintegral_lt_top hq_pos
        ((Lp.aestronglyMeasurable (W1p.value w₂)).congr hw₂)).mpr
        ((lintegral_mono_set hV_cov).trans_lt
          ((TauCeti.lintegral_biUnion_finset_le S B_z _).trans_lt (ENNReal.sum_lt_top.mpr hFi_B)))
    have hgrad_memLp_V :
        MemLp (fun x ↦ innerSL ℝ (W1p.gradient w₂ x)) q (volume.restrict V) := by
      refine (memLp_restrict_iff_lintegral_lt_top hq_pos
        ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (W1p.gradient w₂)))).mpr ?_
      have hbound_ae : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))),
          ‖innerSL ℝ (W1p.gradient w₂ x)‖ₑ ^ q_real ≤
            ENNReal.ofReal (frobeniusNorm (weakJacobianMatrix U F x) ^ q_real) := by
        filter_upwards [gradient_ae_eq_weakJacobianMatrix_of_memW1pLoc hU hF
            (subset_closure.trans hVU) i hw₂] with x hx
        rw [← ofReal_norm, innerSL_apply_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ hq_pos.le)
        have hsq : ‖W1p.gradient w₂ x‖ ^ 2 ≤ frobeniusNorm (weakJacobianMatrix U F x) ^ 2 := by
          rw [frobeniusNorm_sq, EuclideanSpace.norm_sq_eq,
            Finset.sum_congr rfl fun j _ ↦ by rw [hx j, Real.norm_eq_abs, sq_abs]]
          exact Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ i)
        have hfrob_nn : 0 ≤ frobeniusNorm (weakJacobianMatrix U F x) := frobeniusNorm_nonneg _
        nlinarith [norm_nonneg (W1p.gradient w₂ x)]
      have hB_fin : ∀ z ∈ S, ∫⁻ x in B_z z,
          ENNReal.ofReal (frobeniusNorm (weakJacobianMatrix U F x) ^ q_real) ∂volume < ∞ := by
        intro z _
        have heq : ∀ x, ENNReal.ofReal (frobeniusNorm (weakJacobianMatrix U F x) ^ q_real) =
            ‖frobeniusNorm (weakJacobianMatrix U F x) ^ q_real‖ₑ := fun x ↦ by
          have hnn : 0 ≤ frobeniusNorm (weakJacobianMatrix U F x) := frobeniusNorm_nonneg _
          rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hnn _)]
        simp_rw [heq]; exact (hDF_loc z.1 (R_z z) (hR_pos z) (hR_sub z)).2
      exact (lintegral_mono_ae hbound_ae).trans_lt ((lintegral_mono_set hV_cov).trans_lt
        ((TauCeti.lintegral_biUnion_finset_le S B_z _).trans_lt (ENNReal.sum_lt_top.mpr hB_fin)))
    obtain ⟨w_q, hw_q, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hFi_memLp_V hgrad_memLp_V hweak_V
    exact ⟨w_q, hw_q⟩
  choose w_vec hw_vec using hcoord
  let v : W1pVec volume V q n := WithLp.toLp 2 w_vec
  refine ⟨v, ?_⟩
  have hval : ∀ i : Fin n,
      (fun x ↦ W1pVec.value v x i) =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ F x i := fun i ↦ by
    filter_upwards [W1pVec.value_apply_ae v, hw_vec i] with x hx1 hx2
    rw [hx1 i]
    dsimp only [v]
    rw [PiLp.toLp_apply]
    exact hx2
  filter_upwards [ae_all_iff.mpr hval] with x hx
  exact PiLp.ext hx

/-- Quantitative concentric-ball Sobolev–Poincaré and Gehring higher-integrability bootstrap on
$\mathbb{R}^n$ ($n \ge 2$) upgrading $F \in W^{1, 2}_{\mathrm{loc}}(U)$ to
$W^{1, 2 + \delta}_{\mathrm{loc}}(U)$ with uniform $\frac{1}{4} B$ vs. $\frac{3}{4} B$ reverse
Hölder control. -/
theorem exists_higherIntegrability_of_caccioppoli_ball {n : ℕ} (hn : 2 ≤ n) {C_0 : ℝ}
    (hC0 : 0 ≤ C_0) :
    ∃ (δ : ℝ) (_ : 0 < δ), ∃ C ≥ 1, δ ≤ 1 / (n : ℝ) ∧
      ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U),
      ∀ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (G : EuclideanSpace ℝ (Fin n) → ℝ),
        MemW1pLoc volume ⟨U, hU⟩ 2 F → AEStronglyMeasurable G (volume.restrict U) →
        (∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R → closedBall z R ⊆ U →
          (∃ M : ℝ, ∀ᵐ x ∂volume.restrict (ball z R), |G x| ≤ M) ∧
          ∀ (c : EuclideanSpace ℝ (Fin n)),
            (⨍ x in ball z ((1 / 2 : ℝ) * R),
              frobeniusNorm (weakJacobianMatrix U F x) ^ 2 ∂volume) ^ (1 / 2 : ℝ) ≤
            C_0 * (1 / R * (⨍ x in ball z ((3 / 4 : ℝ) * R),
                ‖F x - c‖ ^ 2 ∂volume) ^ (1 / 2 : ℝ) +
              (⨍ x in ball z ((3 / 4 : ℝ) * R), G x ^ 2 ∂volume) ^ (1 / 2 : ℝ))) →
        MemW1pLoc volume ⟨U, hU⟩ (ENNReal.ofReal (2 + δ)) F ∧
        ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (c : EuclideanSpace ℝ (Fin n)),
          0 < R → closedBall z R ⊆ U →
            IntegrableOn (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ))
              (ball z ((1 / 4 : ℝ) * R)) volume ∧
            (⨍ x in ball z ((1 / 4 : ℝ) * R),
              frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ) ∂volume) ^ (1 / (2 + δ)) ≤
            C * (1 / R * (⨍ x in ball z ((3 / 4 : ℝ) * R), ‖F x - c‖ ^ 2 ∂volume) ^ (1 / 2 : ℝ) +
              (⨍ x in ball z ((3 / 4 : ℝ) * R), |G x| ^ (2 + δ) ∂volume) ^ (1 / (2 + δ))) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  let p_sp : ℝ := 2 * (n : ℝ) / ((n : ℝ) + 1); let r_exp : ℝ := ((n : ℝ) + 1) / (n : ℝ)
  let s_exp : ℝ := r_exp + 1 / (2 * (n : ℝ))
  have hp_gt1 : 1 < p_sp := by dsimp [p_sp]; rw [one_lt_div (by positivity)]; linarith
  have hp_pos : 0 < p_sp := zero_lt_one.trans hp_gt1
  have hp_lt2 : p_sp < 2 := by dsimp [p_sp]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hr_gt1 : 1 < r_exp := by dsimp [r_exp]; rw [one_lt_div hn_pos]; linarith
  have hrs : r_exp < s_exp := by dsimp [s_exp]; linarith [show 0 < 1 / (2 * (n : ℝ)) by positivity]
  have hpr : p_sp * r_exp = 2 := by dsimp [p_sp, r_exp]; field_simp [hn_pos.ne']
  let K_rh : ℝ := max 1 (2 * C_0 ^ 2 * (4 / 3 : ℝ) ^ n * max (sobolevPoincareVecConst n) 1)
  obtain ⟨δ_g, hδ_g_mem, C_g, hC_g1, hGehring⟩ :=
    gehring_reverseHolder_ball (n := n) (by omega) hr_gt1 hrs (le_max_left _ _ : 1 ≤ K_rh)
  have hδ_g_pos : 0 < δ_g := hδ_g_mem.1
  have hδ_g_lt : δ_g < 1 / (2 * (n : ℝ)) := by have := hδ_g_mem.2; dsimp [s_exp] at this; linarith
  let δ : ℝ := p_sp * δ_g; have hδ_pos : 0 < δ := mul_pos hp_pos hδ_g_pos
  have hδ_le : δ ≤ 1 / (n : ℝ) :=
    (mul_le_mul hp_lt2.le hδ_g_lt.le hδ_g_pos.le zero_le_two).trans_eq (by field_simp [hn_pos.ne'])
  have h2δ_eq : p_sp * (r_exp + δ_g) = 2 + δ := by dsimp [δ]; rw [mul_add, hpr]
  have h2δ_pos : 0 < 2 + δ := by linarith
  let C_1 : ℝ := C_g ^ (1 / p_sp); let C : ℝ := max 1 (C_1 * (C_0 + (3 / 2 : ℝ) ^ n))
  have hC_1_ge1 : 1 ≤ C_1 := Real.one_le_rpow hC_g1 (one_div_nonneg.mpr hp_pos.le)
  refine ⟨δ, hδ_pos, C, le_max_left _ _, hδ_le, fun U hU F G hF hG_meas hCacc ↦ ?_⟩
  let f_geh := fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ p_sp
  let g_geh := fun x ↦ |G x| ^ p_sp
  have hf_nn : ∀ x, 0 ≤ frobeniusNorm (weakJacobianMatrix U F x) := fun _ ↦
    frobeniusNorm_nonneg _
  have hf_geh_nn : ∀ x ∈ U, 0 ≤ f_geh x := fun x _ ↦ Real.rpow_nonneg (hf_nn x) _
  have hg_geh_nn : ∀ x ∈ U, 0 ≤ g_geh x := fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hf_geh_meas : AEStronglyMeasurable f_geh (volume.restrict U) :=
    aestronglyMeasurable_rpow_of_nonneg_on hU.measurableSet
      (aestronglyMeasurable_weakJacobianMatrix hU hF) (fun x _ ↦ hf_nn x) hp_pos.le
  have hg_geh_meas : AEStronglyMeasurable g_geh (volume.restrict U) :=
    ((Real.continuous_rpow_const hp_pos.le).comp continuous_abs).comp_aestronglyMeasurable hG_meas
  have hf_r_eq : ∀ x, f_geh x ^ r_exp = frobeniusNorm (weakJacobianMatrix U F x) ^ 2 :=
    fun x ↦ by dsimp [f_geh]; rw [← Real.rpow_mul (hf_nn x), hpr, Real.rpow_two]
  have hg_r_eq : ∀ x, g_geh x ^ r_exp = G x ^ 2 := fun x ↦ by
    dsimp [g_geh]; rw [← Real.rpow_mul (abs_nonneg _), hpr, Real.rpow_two, sq_abs]
  have hf_rδ_eq : ∀ x, f_geh x ^ (r_exp + δ_g) =
      frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ) := fun x ↦ by
    dsimp [f_geh]; rw [← Real.rpow_mul (hf_nn x), h2δ_eq]
  have hg_rδ_eq : ∀ x, g_geh x ^ (r_exp + δ_g) = |G x| ^ (2 + δ) := fun x ↦ by
    dsimp [g_geh]; rw [← Real.rpow_mul (abs_nonneg _), h2δ_eq]
  have hRH_balls : ∀ (y : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), 0 < ρ → closedBall y (2 * ρ) ⊆ U →
      IntegrableOn (fun x ↦ f_geh x ^ r_exp) (ball y (2 * ρ)) volume ∧
      IntegrableOn (fun x ↦ g_geh x ^ s_exp) (ball y (2 * ρ)) volume ∧
      ⨍ x in ball y ρ, f_geh x ^ r_exp ∂volume ≤
        K_rh * (⨍ x in ball y (2 * ρ), f_geh x ∂volume) ^ r_exp +
        K_rh * ⨍ x in ball y (2 * ρ), g_geh x ^ r_exp ∂volume := by
    intro y ρ hρ hB2yU
    let B_2y := ball y (2 * ρ); let B_32 := ball y ((3 / 2 : ℝ) * ρ)
    have h2ρ : 0 < 2 * ρ := by positivity
    obtain ⟨_, hF_sub_int, _, hfrobSq_int, _, hSP_ineq⟩ :=
      setAverage_norm_sub_setAverage_le_sobolevPoincare hn hU hF h2ρ hB2yU
    obtain ⟨hG_bdd, hCacc_y⟩ := hCacc y (2 * ρ) h2ρ hB2yU
    have hInt_fr : IntegrableOn (fun x ↦ f_geh x ^ r_exp) B_2y volume := by
      simp_rw [hf_r_eq]; exact hfrobSq_int
    have hG_meas_B2 : AEStronglyMeasurable G (volume.restrict B_2y) :=
      hG_meas.mono_measure (Measure.restrict_mono (ball_subset_closedBall.trans hB2yU) le_rfl)
    have hps_pos : 0 < p_sp * s_exp := mul_pos hp_pos (zero_lt_one.trans (hr_gt1.trans hrs))
    have hInt_gs : IntegrableOn (fun x ↦ g_geh x ^ s_exp) B_2y volume :=
      (integrableOn_abs_rpow_of_ae_bdd measure_ball_lt_top.ne hG_meas_B2 hG_bdd hps_pos).congr_fun
        (fun x _ ↦ by dsimp only [g_geh]; rw [← Real.rpow_mul (abs_nonneg _)]) measurableSet_ball
    have hInt_G2 : IntegrableOn (fun x ↦ G x ^ 2) B_2y volume :=
      (integrableOn_abs_rpow_of_ae_bdd measure_ball_lt_top.ne hG_meas_B2 hG_bdd two_pos).congr_fun
        (fun x _ ↦ by dsimp only; rw [Real.rpow_two, sq_abs]) measurableSet_ball
    refine ⟨hInt_fr, hInt_gs, ?_⟩
    let c_avg := ⨍ z in B_2y, F z ∂volume
    have hcacc_step := hCacc_y c_avg
    rw [show (1 / 2 : ℝ) * (2 * ρ) = ρ by ring,
      show (3 / 4 : ℝ) * (2 * ρ) = (3 / 2 : ℝ) * ρ by ring] at hcacc_step
    have hlhs_nn : 0 ≤ ⨍ x in ball y ρ, frobeniusNorm (weakJacobianMatrix U F x) ^ 2 ∂volume :=
      setAverage_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hlhs_nn _) hcacc_step 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlhs_nn,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
    let X := 1 / (2 * ρ) * (⨍ x in B_32, ‖F x - c_avg‖ ^ 2 ∂volume) ^ (1 / 2 : ℝ)
    let Y := (⨍ x in B_32, G x ^ 2 ∂volume) ^ (1 / 2 : ℝ)
    have hX_sq : X ^ 2 = 1 / (2 * ρ) ^ 2 * ⨍ x in B_32, ‖F x - c_avg‖ ^ 2 ∂volume := by
      dsimp [X]; rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul (setAverage_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, one_div_pow]
    have hY_sq : Y ^ 2 = ⨍ x in B_32, G x ^ 2 ∂volume := by
      dsimp [Y]; rw [← Real.rpow_natCast,
        ← Real.rpow_mul (setAverage_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _))]
      norm_num
    have hrat_32 : (2 * ρ) / ((3 / 2 : ℝ) * ρ) = 4 / 3 := by field_simp [hρ.ne']; ring
    have hB32_F : ⨍ x in B_32, ‖F x - c_avg‖ ^ 2 ∂volume ≤
        (4 / 3 : ℝ) ^ n * ⨍ x in B_2y, ‖F x - c_avg‖ ^ 2 ∂volume := by
      rw [← hrat_32]; exact setAverage_ball_le_mul_of_le (by positivity) (by linarith) hF_sub_int
        (fun _ _ ↦ sq_nonneg _)
    have hB32_G : ⨍ x in B_32, G x ^ 2 ∂volume ≤
        (4 / 3 : ℝ) ^ n * ⨍ x in B_2y, G x ^ 2 ∂volume := by
      rw [← hrat_32]; exact setAverage_ball_le_mul_of_le (by positivity) (by linarith) hInt_G2
        (fun _ _ ↦ sq_nonneg _)
    have hF_term : 1 / (2 * ρ) ^ 2 * ⨍ x in B_32, ‖F x - c_avg‖ ^ 2 ∂volume ≤
        (4 / 3 : ℝ) ^ n * sobolevPoincareVecConst n *
          (⨍ x in B_2y, f_geh x ∂volume) ^ r_exp := by
      calc 1 / (2 * ρ) ^ 2 * ⨍ x in B_32, ‖F x - c_avg‖ ^ 2 ∂volume
          ≤ 1 / (2 * ρ) ^ 2 * ((4 / 3 : ℝ) ^ n * ⨍ x in B_2y, ‖F x - c_avg‖ ^ 2 ∂volume) :=
            mul_le_mul_of_nonneg_left hB32_F (by positivity)
        _ = (4 / 3 : ℝ) ^ n * (1 / (2 * ρ) ^ 2 * ⨍ x in B_2y, ‖F x - c_avg‖ ^ 2 ∂volume) := by ring
        _ ≤ (4 / 3 : ℝ) ^ n * (sobolevPoincareVecConst n *
              (⨍ x in B_2y, f_geh x ∂volume) ^ r_exp) :=
            mul_le_mul_of_nonneg_left hSP_ineq (by positivity)
        _ = _ := by ring
    simp_rw [hf_r_eq, hg_r_eq]
    have hf_avg_nn : 0 ≤ (⨍ x in B_2y, f_geh x ∂volume) ^ r_exp :=
      Real.rpow_nonneg (setAverage_nonneg_of_ae
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf_nn x) _)) _
    have hg_avg_nn : 0 ≤ ⨍ x in B_2y, G x ^ 2 ∂volume :=
      setAverage_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hcoef1 : 2 * C_0 ^ 2 * ((4 / 3 : ℝ) ^ n * sobolevPoincareVecConst n) ≤ K_rh := by
      calc 2 * C_0 ^ 2 * ((4 / 3 : ℝ) ^ n * sobolevPoincareVecConst n)
          = 2 * C_0 ^ 2 * (4 / 3 : ℝ) ^ n * sobolevPoincareVecConst n := by ring
        _ ≤ 2 * C_0 ^ 2 * (4 / 3 : ℝ) ^ n * max (sobolevPoincareVecConst n) 1 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ ≤ K_rh := le_max_right _ _
    have hcoef2 : 2 * C_0 ^ 2 * (4 / 3 : ℝ) ^ n ≤ K_rh :=
      (le_mul_of_one_le_right (by positivity) (le_max_right _ _)).trans (le_max_right _ _)
    calc ⨍ x in ball y ρ, frobeniusNorm (weakJacobianMatrix U F x) ^ 2 ∂volume
        ≤ 2 * C_0 ^ 2 * (X ^ 2 + Y ^ 2) :=
          hsq.trans (by nlinarith [sq_nonneg (X - Y), sq_nonneg C_0])
      _ ≤ (2 * C_0 ^ 2 * ((4 / 3 : ℝ) ^ n * sobolevPoincareVecConst n)) *
            (⨍ x in B_2y, f_geh x ∂volume) ^ r_exp +
          (2 * C_0 ^ 2 * (4 / 3 : ℝ) ^ n) * ⨍ x in B_2y, G x ^ 2 ∂volume := by
          rw [hX_sq, hY_sq]
          exact (mul_le_mul_of_nonneg_left (add_le_add hF_term hB32_G) (by positivity)).trans_eq
            (by ring)
      _ ≤ K_rh * (⨍ x in B_2y, f_geh x ∂volume) ^ r_exp +
            K_rh * ⨍ x in B_2y, G x ^ 2 ∂volume :=
          add_le_add (mul_le_mul_of_nonneg_right hcoef1 hf_avg_nn)
            (mul_le_mul_of_nonneg_right hcoef2 hg_avg_nn)
  have hball_boot : ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (c : EuclideanSpace ℝ (Fin n)),
      0 < R → closedBall z R ⊆ U →
        IntegrableOn (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ))
          (ball z ((1 / 4 : ℝ) * R)) volume ∧
        (⨍ x in ball z ((1 / 4 : ℝ) * R),
          frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ) ∂volume) ^ (1 / (2 + δ)) ≤
        C * (1 / R * (⨍ x in ball z ((3 / 4 : ℝ) * R), ‖F x - c‖ ^ 2 ∂volume) ^ (1 / 2 : ℝ) +
          (⨍ x in ball z ((3 / 4 : ℝ) * R), |G x| ^ (2 + δ) ∂volume) ^ (1 / (2 + δ))) := by
    intro z R c hR hBR_U
    have htwo_R4 : 2 * ((1 / 4 : ℝ) * R) = (1 / 2 : ℝ) * R := by ring
    have hB2_sub : closedBall z (2 * ((1 / 4 : ℝ) * R)) ⊆ U := by
      rw [htwo_R4]; exact (closedBall_subset_closedBall (by linarith)).trans hBR_U
    obtain ⟨hInt_rδ, hGeh_z⟩ := hGehring U hU f_geh g_geh hf_geh_meas hg_geh_meas
      hf_geh_nn hg_geh_nn hRH_balls z ((1 / 4 : ℝ) * R) (by positivity) hB2_sub
    rw [htwo_R4] at hGeh_z
    simp_rw [hf_rδ_eq, hf_r_eq, hg_rδ_eq] at hInt_rδ hGeh_z
    refine ⟨hInt_rδ, ?_⟩
    let B_14 := ball z ((1 / 4 : ℝ) * R); let B_12 := ball z ((1 / 2 : ℝ) * R)
    let B_34 := ball z ((3 / 4 : ℝ) * R)
    have hA_14_nn : 0 ≤ ⨍ x in B_14, frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ) ∂volume :=
      setAverage_nonneg_of_ae (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf_nn x) _)
    have hA_12_nn : 0 ≤ ⨍ x in B_12, frobeniusNorm (weakJacobianMatrix U F x) ^ 2 ∂volume :=
      setAverage_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hG_12_nn : 0 ≤ ⨍ x in B_12, |G x| ^ (2 + δ) ∂volume :=
      setAverage_nonneg_of_ae (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hG_34_nn : 0 ≤ ⨍ x in B_34, |G x| ^ (2 + δ) ∂volume :=
      setAverage_nonneg_of_ae (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hrpow_p := Real.rpow_le_rpow
      (Real.rpow_nonneg hA_14_nn _) hGeh_z (one_div_nonneg.mpr hp_pos.le)
    have hsubadd := Real.rpow_add_le_add_rpow
      (mul_nonneg (zero_le_one.trans hC_g1) (Real.rpow_nonneg hA_12_nn (1 / r_exp)))
      (mul_nonneg (zero_le_one.trans hC_g1) (Real.rpow_nonneg hG_12_nn (1 / (r_exp + δ_g))))
      (one_div_nonneg.mpr hp_pos.le) ((div_le_one hp_pos).mpr hp_gt1.le)
    have hexp_14 : (1 / (r_exp + δ_g)) * (1 / p_sp) = 1 / (2 + δ) := by
      rw [one_div_mul_one_div, mul_comm, h2δ_eq]
    have hexp_12 : (1 / r_exp) * (1 / p_sp) = 1 / 2 := by
      rw [one_div_mul_one_div, mul_comm r_exp p_sp, hpr]
    rw [← Real.rpow_mul hA_14_nn, hexp_14] at hrpow_p
    rw [Real.mul_rpow (zero_le_one.trans hC_g1) (Real.rpow_nonneg hA_12_nn _),
      Real.mul_rpow (zero_le_one.trans hC_g1) (Real.rpow_nonneg hG_12_nn _),
      ← Real.rpow_mul hA_12_nn, hexp_12, ← Real.rpow_mul hG_12_nn, hexp_14] at hsubadd
    have hstep1 : (⨍ x in B_14,
        frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ) ∂volume) ^ (1 / (2 + δ)) ≤
        C_1 * (⨍ x in B_12, frobeniusNorm (weakJacobianMatrix U F x) ^ 2 ∂volume) ^ (1 / 2 : ℝ) +
        C_1 * (⨍ x in B_12, |G x| ^ (2 + δ) ∂volume) ^ (1 / (2 + δ)) := hrpow_p.trans hsubadd
    obtain ⟨hG_bdd_R, hCacc_R⟩ := hCacc z R hR hBR_U
    have hG_bdd_34 : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict B_34, |G x| ≤ M :=
      let ⟨M, hM⟩ := hG_bdd_R
      ⟨M, ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hM⟩
    have hG_meas_34 : AEStronglyMeasurable G (volume.restrict B_34) :=
      hG_meas.mono_measure (Measure.restrict_mono
        ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hBR_U)) le_rfl)
    have hG_jensen := rpow_setAverage_sq_le_rpow_setAverage_rpow measurableSet_ball
      measure_ball_lt_top.ne hG_meas_34 hG_bdd_34 hδ_pos
    have hInt_Gp_34 := integrableOn_abs_rpow_of_ae_bdd measure_ball_lt_top.ne hG_meas_34
      hG_bdd_34 h2δ_pos
    have hG_enlarge : (⨍ x in B_12, |G x| ^ (2 + δ) ∂volume) ^ (1 / (2 + δ)) ≤
        (3 / 2 : ℝ) ^ n * (⨍ x in B_34, |G x| ^ (2 + δ) ∂volume) ^ (1 / (2 + δ)) := by
      have havg_le : ⨍ x in B_12, |G x| ^ (2 + δ) ∂volume ≤
          (3 / 2 : ℝ) ^ n * ⨍ x in B_34, |G x| ^ (2 + δ) ∂volume := by
        rw [← show ((3 / 4 : ℝ) * R) / ((1 / 2 : ℝ) * R) = 3 / 2 by field_simp [hR.ne']; ring]
        exact setAverage_ball_le_mul_of_le (by positivity) (by linarith) hInt_Gp_34
          (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      have hr := Real.rpow_le_rpow hG_12_nn havg_le (one_div_nonneg.mpr h2δ_pos.le)
      rw [Real.mul_rpow (by positivity) hG_34_nn] at hr
      exact hr.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (one_le_pow₀ (by norm_num))
          ((one_div_le h2δ_pos one_pos).mpr (by linarith)))
        (Real.rpow_nonneg hG_34_nn _))
    let term_F := 1 / R * (⨍ x in B_34, ‖F x - c‖ ^ 2 ∂volume) ^ (1 / 2 : ℝ)
    let term_G := (⨍ x in B_34, |G x| ^ (2 + δ) ∂volume) ^ (1 / (2 + δ))
    have hterm_F_nn : 0 ≤ term_F := mul_nonneg (by positivity)
      (Real.rpow_nonneg (setAverage_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)) _)
    have hterm_G_nn : 0 ≤ term_G := Real.rpow_nonneg hG_34_nn _
    have hcacc_c : (⨍ x in B_12, frobeniusNorm (weakJacobianMatrix U F x) ^ 2 ∂volume) ^
        (1 / 2 : ℝ) ≤ C_0 * term_F + C_0 * term_G :=
      (hCacc_R c).trans
        ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hG_jensen) hC0).trans_eq (by ring))
    have hC_coef1 : C_1 * C_0 ≤ C :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (zero_le_one.trans hC_1_ge1)).trans (le_max_right _ _)
    have hC_coef2 : C_1 * (C_0 + (3 / 2 : ℝ) ^ n) ≤ C := le_max_right _ _
    calc (⨍ x in B_14, frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ) ∂volume) ^
          (1 / (2 + δ))
        ≤ (C_1 * C_0) * term_F + (C_1 * (C_0 + (3 / 2 : ℝ) ^ n)) * term_G :=
          (hstep1.trans (add_le_add
            (mul_le_mul_of_nonneg_left hcacc_c (zero_le_one.trans hC_1_ge1))
            (mul_le_mul_of_nonneg_left hG_enlarge (zero_le_one.trans hC_1_ge1)))).trans_eq (by ring)
      _ ≤ C * (term_F + term_G) :=
          (add_le_add (mul_le_mul_of_nonneg_right hC_coef1 hterm_F_nn)
            (mul_le_mul_of_nonneg_right hC_coef2 hterm_G_nn)).trans_eq (by ring)
  exact ⟨memW1pLoc_of_quarter_ball_integrableOn hn hδ_pos hδ_le hU hF
    (fun z R hR hBR ↦ (hball_boot z R 0 hR hBR).1), hball_boot⟩

end HigherIntegrabilityBootstrap

section ParameterHigherIntegrability

private lemma caccioppoliBallAvgConst_nonneg (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    0 ≤ (3 / 2 : ℝ) ^ n * (2 ^ 6 * caccioppoliConst t_minus t_plus n β) := by
  have := caccioppoliConst_pos t_minus t_plus n β; positivity

/-- Quantitative higher-integrability exponent increment $\delta(t_-, t_+, n, \beta) > 0$
associated with `caccioppoliConst t_minus t_plus n β` (defaulting to $1$ when $n < 2$). -/
def higherIntegrabilityDelta (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  if hn : 2 ≤ n then (exists_higherIntegrability_of_caccioppoli_ball hn
    (caccioppoliBallAvgConst_nonneg t_minus t_plus n β)).choose else 1

/-- Strict positivity of `higherIntegrabilityDelta`. -/
theorem higherIntegrabilityDelta_pos (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    0 < higherIntegrabilityDelta t_minus t_plus n β := by
  rw [higherIntegrabilityDelta]; split_ifs with hn
  · exact (exists_higherIntegrability_of_caccioppoli_ball hn
      (caccioppoliBallAvgConst_nonneg t_minus t_plus n β)).choose_spec.choose
  · exact one_pos

/-- For $n \ge 2$, `higherIntegrabilityDelta t_minus t_plus n β` is at most $1 / n$. -/
theorem higherIntegrabilityDelta_le_one_div (t_minus t_plus : ℝ) {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    higherIntegrabilityDelta t_minus t_plus n β ≤ 1 / (n : ℝ) := by
  rw [higherIntegrabilityDelta]; split_ifs
  exact (exists_higherIntegrability_of_caccioppoli_ball hn
    (caccioppoliBallAvgConst_nonneg t_minus t_plus n β)).choose_spec.choose_spec.choose_spec.2.1

/-- Quantitative constant $C(t_-, t_+, n, \beta) \ge 1$ in the $\frac{1}{4} B$ vs. $\frac{3}{4} B$
reverse Hölder estimate for `higherIntegrabilityDelta` (defaulting to $1$ when $n < 2$). -/
def higherIntegrabilityConst (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  if hn : 2 ≤ n then (exists_higherIntegrability_of_caccioppoli_ball hn
    (caccioppoliBallAvgConst_nonneg t_minus t_plus n β)).choose_spec.choose_spec.choose else 1

/-- `higherIntegrabilityConst` is at least $1$. -/
theorem one_le_higherIntegrabilityConst (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    1 ≤ higherIntegrabilityConst t_minus t_plus n β := by
  rw [higherIntegrabilityConst]; split_ifs with hn
  · exact (exists_higherIntegrability_of_caccioppoli_ball hn
      (caccioppoliBallAvgConst_nonneg t_minus t_plus n β)).choose_spec.choose_spec.choose_spec.1
  · exact le_rfl

/-- Strict positivity of `higherIntegrabilityConst`. -/
@[simp] theorem higherIntegrabilityConst_pos (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    0 < higherIntegrabilityConst t_minus t_plus n β :=
  zero_lt_one.trans_le (one_le_higherIntegrabilityConst t_minus t_plus n β)

/-- Typeclass instance witnessing $1 \le 2 + \delta(t_-, t_+, n, \beta)$ in `ℝ≥0∞`. -/
scoped instance instFactOneLeOfRealTwoAddHigherIntegrabilityDelta
    (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    Fact (1 ≤ ENNReal.ofReal (2 + higherIntegrabilityDelta t_minus t_plus n β)) :=
  ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (by linarith [higherIntegrabilityDelta_pos t_minus t_plus n β])⟩

private lemma rpow_half_setAverage_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {φ : α → ℝ} (hI : 0 ≤ ∫ x in S, φ x ∂μ) :
    (⨍ x in S, φ x ∂μ) ^ (1 / 2 : ℝ) =
      (μ.real S)⁻¹ ^ (1 / 2 : ℝ) * (∫ x in S, φ x ∂μ) ^ (1 / 2 : ℝ) := by
  rw [setAverage_eq, smul_eq_mul, Real.mul_rpow (inv_nonneg.mpr measureReal_nonneg) hI]

private lemma rpow_half_setIntegral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : 0 < μ.real S) {φ : α → ℝ} (hI : 0 ≤ ∫ x in S, φ x ∂μ) :
    (∫ x in S, φ x ∂μ) ^ (1 / 2 : ℝ) =
      (μ.real S) ^ (1 / 2 : ℝ) * (⨍ x in S, φ x ∂μ) ^ (1 / 2 : ℝ) := by
  have havg_nn : 0 ≤ ⨍ x in S, φ x ∂μ := by
    rw [setAverage_eq, smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr hS.le) hI
  have heq : ∫ x in S, φ x ∂μ = μ.real S * ⨍ x in S, φ x ∂μ := by
    rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]
  rw [heq, Real.mul_rpow hS.le havg_nn]

/-- Quantitative $W^{1, 2 + \delta}_{\mathrm{loc}}$ higher-integrability bootstrap from an
unnormalized concentric-ball $L^2$ Caccioppoli inequality with constant
`2 ^ 6 * caccioppoliConst t_minus t_plus n β`. -/
theorem higherIntegrability_of_unnormalized_caccioppoli {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F) (hG_meas : AEStronglyMeasurable G (volume.restrict U))
    (hG_bdd : ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R → closedBall z R ⊆ U →
      ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (ball z R), |G x| ≤ M) {t_minus t_plus β : ℝ}
    (hCacc : ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (c : EuclideanSpace ℝ (Fin n)),
      0 < R → closedBall z R ⊆ U →
        (∫ x in ball z ((1 / 2 : ℝ) * R),
          frobeniusNorm (weakJacobianMatrix U F x) ^ 2) ^ (1 / 2 : ℝ) ≤
        2 ^ 6 * caccioppoliConst t_minus t_plus n β *
          (1 / R * (∫ x in ball z ((3 / 4 : ℝ) * R), ‖F x - c‖ ^ 2) ^ (1 / 2 : ℝ) +
            (∫ x in ball z ((3 / 4 : ℝ) * R), G x ^ 2) ^ (1 / 2 : ℝ))) :
    MemW1pLoc volume ⟨U, hU⟩
        (ENNReal.ofReal (2 + higherIntegrabilityDelta t_minus t_plus n β)) F ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (c : EuclideanSpace ℝ (Fin n)),
        0 < R → closedBall z R ⊆ U →
          IntegrableOn (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^
              (2 + higherIntegrabilityDelta t_minus t_plus n β))
            (ball z ((1 / 4 : ℝ) * R)) volume ∧
          (⨍ x in ball z ((1 / 4 : ℝ) * R), frobeniusNorm (weakJacobianMatrix U F x) ^
              (2 + higherIntegrabilityDelta t_minus t_plus n β) ∂volume) ^
              (1 / (2 + higherIntegrabilityDelta t_minus t_plus n β)) ≤
          higherIntegrabilityConst t_minus t_plus n β *
            (1 / R * (⨍ x in ball z ((3 / 4 : ℝ) * R), ‖F x - c‖ ^ 2 ∂volume) ^ (1 / 2 : ℝ) +
              (⨍ x in ball z ((3 / 4 : ℝ) * R),
                |G x| ^ (2 + higherIntegrabilityDelta t_minus t_plus n β) ∂volume) ^
                (1 / (2 + higherIntegrabilityDelta t_minus t_plus n β))) := by
  let hex := exists_higherIntegrability_of_caccioppoli_ball hn
    (caccioppoliBallAvgConst_nonneg t_minus t_plus n β)
  have hboot := hex.choose_spec.choose_spec.choose_spec.2.2 U hU F G hF hG_meas
  have hδ_eq : hex.choose = higherIntegrabilityDelta t_minus t_plus n β := by
    rw [higherIntegrabilityDelta]; split_ifs; rfl
  have hC_eq : hex.choose_spec.choose_spec.choose =
      higherIntegrabilityConst t_minus t_plus n β := by
    rw [higherIntegrabilityConst]; split_ifs; rfl
  have hCacc_avg : ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R → closedBall z R ⊆ U →
      (∃ M : ℝ, ∀ᵐ x ∂volume.restrict (ball z R), |G x| ≤ M) ∧
      ∀ (c : EuclideanSpace ℝ (Fin n)),
        (⨍ x in ball z ((1 / 2 : ℝ) * R),
          frobeniusNorm (weakJacobianMatrix U F x) ^ 2 ∂volume) ^ (1 / 2 : ℝ) ≤
        ((3 / 2 : ℝ) ^ n * (2 ^ 6 * caccioppoliConst t_minus t_plus n β)) *
          (1 / R * (⨍ x in ball z ((3 / 4 : ℝ) * R), ‖F x - c‖ ^ 2 ∂volume) ^ (1 / 2 : ℝ) +
            (⨍ x in ball z ((3 / 4 : ℝ) * R), G x ^ 2 ∂volume) ^ (1 / 2 : ℝ)) := by
    intro z R hR hBR
    refine ⟨hG_bdd z R hR hBR, fun c ↦ ?_⟩
    set B₁₂ := ball z ((1 / 2 : ℝ) * R); set B₃₄ := ball z ((3 / 4 : ℝ) * R)
    have hR₁₂ : 0 < (1 / 2 : ℝ) * R := by positivity
    have hR₃₄ : 0 < (3 / 4 : ℝ) * R := by positivity
    have hω_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
    have hV₁₂_pos : 0 < volume.real B₁₂ :=
      ENNReal.toReal_pos (measure_ball_pos volume z hR₁₂).ne' measure_ball_lt_top.ne
    have hV₃₄_pos : 0 < volume.real B₃₄ :=
      ENNReal.toReal_pos (measure_ball_pos volume z hR₃₄).ne' measure_ball_lt_top.ne
    have hV_ratio : volume.real B₃₄ / volume.real B₁₂ = (3 / 2 : ℝ) ^ n := by
      rw [measureReal_ball_eq_pow_mul z hR₃₄, measureReal_ball_eq_pow_mul z hR₁₂,
        show (3 / 4 : ℝ) * R = (3 / 2 : ℝ) * ((1 / 2 : ℝ) * R) by ring, mul_pow]
      field_simp [hR₁₂.ne', hω_pos.ne']
    have hI_DF : 0 ≤ ∫ x in B₁₂, frobeniusNorm (weakJacobianMatrix U F x) ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    have hI_F : 0 ≤ ∫ x in B₃₄, ‖F x - c‖ ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    have hI_G : 0 ≤ ∫ x in B₃₄, G x ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    have hcacc_z := hCacc z R c hR hBR
    rw [rpow_half_setIntegral_eq hV₃₄_pos hI_F,
      rpow_half_setIntegral_eq hV₃₄_pos hI_G] at hcacc_z
    let C_u := 2 ^ 6 * caccioppoliConst t_minus t_plus n β
    have hCu_nn : 0 ≤ C_u := by have := caccioppoliConst_pos t_minus t_plus n β; positivity
    let A_F := 1 / R * (⨍ x in B₃₄, ‖F x - c‖ ^ 2 ∂volume) ^ (1 / 2 : ℝ)
    let A_G := (⨍ x in B₃₄, G x ^ 2 ∂volume) ^ (1 / 2 : ℝ)
    have hAF_nn : 0 ≤ A_F := mul_nonneg (by positivity)
      (Real.rpow_nonneg (setAverage_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)) _)
    have hAG_nn : 0 ≤ A_G :=
      Real.rpow_nonneg (setAverage_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)) _
    have hcacc_fact : (∫ x in B₁₂, frobeniusNorm (weakJacobianMatrix U F x) ^ 2) ^ (1 / 2 : ℝ) ≤
        (volume.real B₃₄) ^ (1 / 2 : ℝ) * C_u * (A_F + A_G) :=
      hcacc_z.trans_eq (by dsimp [A_F]; ring)
    have hvol_le : (volume.real B₁₂)⁻¹ ^ (1 / 2 : ℝ) * (volume.real B₃₄) ^ (1 / 2 : ℝ) ≤
        (3 / 2 : ℝ) ^ n := by
      rw [← Real.mul_rpow (inv_nonneg.mpr hV₁₂_pos.le) hV₃₄_pos.le, inv_mul_eq_div, hV_ratio]
      exact Real.rpow_le_self_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num)
    rw [rpow_half_setAverage_eq hI_DF]
    calc (volume.real B₁₂)⁻¹ ^ (1 / 2 : ℝ) *
          (∫ x in B₁₂, frobeniusNorm (weakJacobianMatrix U F x) ^ 2) ^ (1 / 2 : ℝ)
        ≤ ((volume.real B₁₂)⁻¹ ^ (1 / 2 : ℝ) * (volume.real B₃₄) ^ (1 / 2 : ℝ)) *
            (C_u * (A_F + A_G)) :=
          (mul_le_mul_of_nonneg_left hcacc_fact
            (Real.rpow_nonneg (inv_nonneg.mpr hV₁₂_pos.le) _)).trans_eq (by ring)
      _ ≤ ((3 / 2 : ℝ) ^ n * C_u) * (A_F + A_G) :=
          (mul_le_mul_of_nonneg_right hvol_le
            (mul_nonneg hCu_nn (add_nonneg hAF_nn hAG_nn))).trans_eq (by ring)
  obtain ⟨hMem, hEst⟩ := hboot hCacc_avg
  refine ⟨by rw [← hδ_eq]; exact hMem, fun z R c hR hBR ↦ ?_⟩
  have h := hEst z R c hR hBR; rwa [hC_eq, hδ_eq] at h

end ParameterHigherIntegrability

end

end Papers.arxiv_2403_03784
