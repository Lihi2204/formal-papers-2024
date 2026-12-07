module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikrant Malik, Taylan Kargin, Victoria
   Kostina, Babak Hassibi, "A Distributionally Robust Approach to Shannon Limits using the
   Wasserstein Distance", arXiv:2405.06528 (v2), https://arxiv.org/abs/2405.06528. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06528.RateDistortionGapStructure

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Compactly Supported Continuous-Density Perturbation for Vector Compound RDF

This module constructs the compactly supported truncated-Gaussian perturbations $Q_R$ around an
interior covariance $S'$ and establishes the 2-Wasserstein convergence and Radon–Nikodym weighted
distortion bounds needed to refute strong minimax equality for `primalCompoundRDF` in dimension
$d = 2$ (`arXiv:2405.06528v2`):

- `perturbedMeasure`, `isProbabilityMeasure_perturbedMeasure`, `memLp_perturbedMeasure`,
  `perturbedMeasure_wassersteinEDist_tendsto_zero`: normalized continuous cutoff $Q_R$ of
  $\mathcal{N}(0, S')$ with all $L^p$ moments finite and $W_2(Q_R, \mathcal{N}(0, S')) \to 0$.
- `wFn`, `integral_wFn_mul_dist_sq_le_one`, `integral_wFn_on_gaussian_joint_eq_and_tendsto`:
  Radon–Nikodym density ratio $w_R = dQ_R / dP^*$, lower semicontinuity / Fatou transfer of the
  uniform distortion constraint to the limiting coupling $\rho^*$, and exact limiting weighted
  distortion exceeding $1$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2405_06528

private abbrev V (ι : Type*) := EuclideanSpace ℝ ι

/-! ### Compactly Supported Continuous-Density Perturbation $Q_R$ -/

private noncomputable def cutoffChi (R : ℝ) (x : V (Fin 2)) : ℝ := max 0 (min 1 (R + 1 - ‖x‖))

private lemma cutoffChi_nonneg (R : ℝ) (x : V (Fin 2)) : 0 ≤ cutoffChi R x := le_max_left _ _

private lemma cutoffChi_le_one (R : ℝ) (x : V (Fin 2)) : cutoffChi R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma cutoffChi_eq_zero_of_lt {R : ℝ} {x : V (Fin 2)} (hx : R + 1 < ‖x‖) :
    cutoffChi R x = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

private lemma cutoffChi_eq_one_of_le {R : ℝ} {x : V (Fin 2)} (hx : ‖x‖ ≤ R) :
    cutoffChi R x = 1 := by
  simp [cutoffChi, min_eq_left (by linarith : 1 ≤ R + 1 - ‖x‖)]

private lemma continuous_cutoffChi (R : ℝ) : Continuous (cutoffChi R) := by
  unfold cutoffChi; fun_prop

private lemma multivariateGaussian_measure_pos_of_isOpen {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {s : Set (V (Fin 2))} (hs_open : IsOpen s) (hs_ne : s.Nonempty) :
    0 < (multivariateGaussian 0 S) s := by
  rw [multivariateGaussian_eq_withDensity hS 0]
  by_contra h0
  have hle : (volume.withDensity (multivariateGaussianPDF 0 S)) s = 0 :=
    le_antisymm (not_lt.mp h0) bot_le
  rw [withDensity_apply _ hs_open.measurableSet,
    setLIntegral_eq_zero_iff hs_open.measurableSet (measurable_multivariateGaussianPDF 0 S)] at hle
  have hpos : ∀ x, multivariateGaussianPDF 0 S x ≠ 0 := fun x ↦
    (multivariateGaussianPDF_pos hS.det_pos 0 x).ne'
  have hae : ∀ᵐ x ∂volume, x ∉ s := hle.mono fun x hx hxs ↦ hpos x (hx hxs)
  exact (hs_open.measure_pos volume hs_ne).ne' (by simpa [ae_iff] using hae)

private noncomputable def cutoffZ (S' : Matrix (Fin 2) (Fin 2) ℝ) (R : ℝ) : ℝ :=
  ∫ x, cutoffChi R x ∂(multivariateGaussian 0 S')

private lemma cutoffZ_pos {S' : Matrix (Fin 2) (Fin 2) ℝ} (hS' : S'.PosDef)
    {R : ℝ} (hR : 0 ≤ R) : 0 < cutoffZ S' R := by
  let P' : Measure (V (Fin 2)) := multivariateGaussian 0 S'
  have hint : Integrable (cutoffChi R) P' :=
    Integrable.of_bound (continuous_cutoffChi R).aestronglyMeasurable 1
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (cutoffChi_nonneg R x)]; exact cutoffChi_le_one R x)
  let s : Set (V (Fin 2)) := Metric.ball 0 2⁻¹
  have hs_pos : 0 < P'.real s :=
    ENNReal.toReal_pos (multivariateGaussian_measure_pos_of_isOpen hS' Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self (by norm_num)⟩).ne' (measure_ne_top P' s)
  have hle : s.indicator (fun _ ↦ (2⁻¹ : ℝ)) ≤ cutoffChi R := fun x ↦ by
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]; simp only [s, Metric.mem_ball, dist_zero_right] at hx
      exact le_max_of_le_right (le_min (by norm_num) (by linarith))
    · rw [Set.indicator_of_notMem hx]; exact cutoffChi_nonneg R x
  have hint_ind : Integrable (s.indicator fun _ ↦ (2⁻¹ : ℝ)) P' :=
    (integrableOn_const (hs := measure_ne_top P' s)).integrable_indicator
      Metric.isOpen_ball.measurableSet
  have hmono := integral_mono hint_ind hint hle
  rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul] at hmono
  exact lt_of_lt_of_le (mul_pos hs_pos (by norm_num)) hmono

private lemma cutoffZ_tendsto_one {S' : Matrix (Fin 2) (Fin 2) ℝ} :
    Tendsto (cutoffZ S') atTop (𝓝 1) := by
  let P' : Measure (V (Fin 2)) := multivariateGaussian 0 S'
  have hlim : Tendsto (fun R : ℝ ↦ ∫ x, cutoffChi R x ∂P') atTop (𝓝 (∫ _, (1 : ℝ) ∂P')) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ))
      (.of_forall fun R ↦ (continuous_cutoffChi R).aestronglyMeasurable)
      (.of_forall fun R ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (cutoffChi_nonneg R x)]; exact cutoffChi_le_one R x)
      (integrable_const 1)
      (.of_forall fun x ↦ tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨‖x‖, fun R hR ↦ (cutoffChi_eq_one_of_le hR).symm⟩))
  change Tendsto (fun R : ℝ ↦ ∫ x, cutoffChi R x ∂P') atTop (𝓝 1)
  simpa only [integral_const, probReal_univ, one_smul] using hlim

/-- Compactly supported normalized continuous-density perturbation $Q_R$ of the centered Gaussian
$\mathcal{N}(0, S')$ on $\mathbb{R}^2$. -/
def perturbedMeasure (S' : Matrix (Fin 2) (Fin 2) ℝ) (R : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (multivariateGaussian 0 S').withDensity fun x ↦ ENNReal.ofReal (cutoffChi R x / cutoffZ S' R)

/-- For any $S' \succ 0$ and $R \ge 0$, `perturbedMeasure S' R` is a probability measure. -/
theorem isProbabilityMeasure_perturbedMeasure {S' : Matrix (Fin 2) (Fin 2) ℝ}
    (hS' : S'.PosDef) {R : ℝ} (hR : 0 ≤ R) :
    IsProbabilityMeasure (perturbedMeasure S' R) := by
  let P' : Measure (V (Fin 2)) := multivariateGaussian 0 S'
  have hZ_pos := cutoffZ_pos hS' hR
  refine ⟨?_⟩
  rw [perturbedMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (fun x ↦ cutoffChi R x / cutoffZ S' R) P' :=
    Integrable.of_bound ((continuous_cutoffChi R).div_const _).aestronglyMeasurable
      (cutoffZ S' R)⁻¹ (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (cutoffChi_nonneg R x) hZ_pos.le)]
        exact (div_le_div_of_nonneg_right (cutoffChi_le_one R x) hZ_pos.le).trans_eq (one_div _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦
    div_nonneg (cutoffChi_nonneg R x) hZ_pos.le), integral_div,
    show ∫ x, cutoffChi R x ∂P' = cutoffZ S' R from rfl, div_self hZ_pos.ne', ENNReal.ofReal_one]

/-- Because `perturbedMeasure S' R` is supported inside the closed ball of radius $R + 1$, its
identity map lies in $L^p$ for every $p \in [1, \infty]$. -/
theorem memLp_perturbedMeasure {S' : Matrix (Fin 2) (Fin 2) ℝ} (hS' : S'.PosDef)
    {R : ℝ} (hR : 0 ≤ R) (p : ℝ≥0∞) :
    MemLp id p (perturbedMeasure S' R) := by
  have := isProbabilityMeasure_perturbedMeasure hS' hR
  refine MemLp.of_bound aestronglyMeasurable_id (R + 1) ?_
  rw [perturbedMeasure, ae_withDensity_iff
    (((continuous_cutoffChi R).div_const _).measurable.ennreal_ofReal)]
  refine .of_forall fun x hx ↦ ?_
  by_contra hlt
  rw [not_le, id_eq] at hlt
  exact hx (by rw [cutoffChi_eq_zero_of_lt hlt, zero_div, ENNReal.ofReal_zero])

/-- As the cutoff radius $R \to \infty$, `perturbedMeasure S' R` converges to
$\mathcal{N}(0, S')$ in quadratic Wasserstein distance. -/
theorem perturbedMeasure_wassersteinEDist_tendsto_zero {S' : Matrix (Fin 2) (Fin 2) ℝ}
    (hS' : S'.PosDef) :
    Tendsto (fun R : ℝ ↦ TauCeti.wassersteinEDist 2 (perturbedMeasure S' R)
      (multivariateGaussian 0 S')) atTop (𝓝 0) := by
  let P' : Measure (V (Fin 2)) := multivariateGaussian 0 S'
  have hP'_mem : MemLp id 2 P' := IsGaussian.memLp_two_id
  have hP'_int : Integrable (fun x : V (Fin 2) ↦ ‖x‖ ^ 2) P' := hP'_mem.norm.integrable_sq
  have hW_bound : ∀ R : ℝ, 0 ≤ R →
      TauCeti.wassersteinEDist 2 (perturbedMeasure S' R) P' ≤
        ENNReal.ofReal (Real.sqrt (2 * ((1 - cutoffZ S' R) / cutoffZ S' R) * S'.trace +
          2 * ∫ y, (1 - cutoffChi R y) * ‖y‖ ^ 2 ∂P')) := fun R hR ↦ by
    have hZ_pos := cutoffZ_pos hS' hR
    let Z_R := cutoffZ S' R
    let Q_R := perturbedMeasure S' R
    have : IsProbabilityMeasure Q_R := isProbabilityMeasure_perturbedMeasure hS' hR
    have hint1 : Integrable (cutoffChi R) P' :=
      Integrable.of_bound (continuous_cutoffChi R).aestronglyMeasurable 1
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (cutoffChi_nonneg R x)]; exact cutoffChi_le_one R x)
    have hZ_le1 : Z_R ≤ 1 := by
      calc Z_R = ∫ x, cutoffChi R x ∂P' := rfl
        _ ≤ ∫ _, (1 : ℝ) ∂P' := integral_mono hint1 (integrable_const 1) (cutoffChi_le_one R)
        _ = 1 := by simp
    have hZ_sub_nn : 0 ≤ 1 - Z_R := sub_nonneg.mpr hZ_le1
    let r_R : Measure (V (Fin 2)) := P'.withDensity fun y ↦ ENNReal.ofReal (1 - cutoffChi R y)
    have hint_sub : Integrable (fun y ↦ 1 - cutoffChi R y) P' := (integrable_const 1).sub hint1
    have hr_univ : r_R univ = ENNReal.ofReal (1 - Z_R) := by
      dsimp only [r_R]
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint_sub
          (.of_forall fun y ↦ sub_nonneg.mpr (cutoffChi_le_one R y)),
        integral_sub (integrable_const 1) hint1, integral_const, probReal_univ, one_smul]
      rfl
    let γ : Measure (V (Fin 2) × V (Fin 2)) :=
      (ENNReal.ofReal Z_R • Q_R).map (fun x ↦ (x, x)) + Q_R.prod r_R
    have hsmul_Q : ENNReal.ofReal Z_R • Q_R =
        P'.withDensity fun x ↦ ENNReal.ofReal (cutoffChi R x) := by
      dsimp only [Q_R]
      rw [perturbedMeasure, ← withDensity_smul _
        (((continuous_cutoffChi R).div_const _).measurable.ennreal_ofReal)]
      refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
      rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hZ_pos.le]
      congr 1; field_simp
    have hprod_fst : (Q_R.prod r_R).fst = ENNReal.ofReal (1 - Z_R) • Q_R := by
      ext s hs
      rw [Measure.fst_apply hs, ← Set.prod_univ, Measure.prod_prod, hr_univ, mul_comm,
        smul_apply, smul_eq_mul]
    have hcoup : TauCeti.IsCoupling γ Q_R P' := by
      have hdiag_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, x)) := by fun_prop
      constructor
      · dsimp only [γ]
        rw [Measure.fst, Measure.map_add _ _ measurable_fst,
          Measure.map_map measurable_fst hdiag_meas,
          show Prod.fst ∘ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, x)) = id from rfl,
          Measure.map_smul _ measurable_id.aemeasurable, Measure.map_id,
          ← Measure.fst, hprod_fst, ← add_smul,
          ← ENNReal.ofReal_add hZ_pos.le hZ_sub_nn, add_sub_cancel, ENNReal.ofReal_one, one_smul]
      · dsimp only [γ]
        rw [Measure.snd, Measure.map_add _ _ measurable_snd,
          Measure.map_map measurable_snd hdiag_meas,
          show Prod.snd ∘ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, x)) = id from rfl,
          Measure.map_smul _ measurable_id.aemeasurable, Measure.map_id,
          ← Measure.snd, Measure.snd_prod, hsmul_Q]
        dsimp only [r_R]
        rw [← withDensity_add_left ((continuous_cutoffChi R).measurable.ennreal_ofReal)]
        have hsum1 : (fun x ↦ ENNReal.ofReal (cutoffChi R x)) +
            (fun y ↦ ENNReal.ofReal (1 - cutoffChi R y)) = 1 := by
          funext x
          simp only [Pi.add_apply, Pi.one_apply,
            ← ENNReal.ofReal_add (cutoffChi_nonneg R x) (sub_nonneg.mpr (cutoffChi_le_one R x)),
            add_sub_cancel, ENNReal.ofReal_one]
        rw [hsum1, withDensity_one]
    have hlint_le : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ ≤
        ENNReal.ofReal (2 * ((1 - Z_R) / Z_R) * S'.trace +
          2 * ∫ y, (1 - cutoffChi R y) * ‖y‖ ^ 2 ∂P') := by
      have hdiag0 : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂((ENNReal.ofReal Z_R • Q_R).map
          (fun x ↦ (x, x))) = 0 := by
        rw [lintegral_map (measurable_edist.pow_const _) (by fun_prop)]; simp [edist_self]
      have hpt : ∀ z : V (Fin 2) × V (Fin 2), edist z.1 z.2 ^ (2 : ℝ) ≤
          ENNReal.ofReal (2 * ‖z.1‖ ^ 2) + ENNReal.ofReal (2 * ‖z.2‖ ^ 2) := fun z ↦ by
        rw [eDist_eq_eNorm_sub, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z.1 z.2) 2
        nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]
      have hmeas2 : Measurable (fun x : V (Fin 2) ↦ ENNReal.ofReal (2 * ‖x‖ ^ 2)) :=
        ((continuous_norm.pow 2).const_mul 2).measurable.ennreal_ofReal
      have hprod_le : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(Q_R.prod r_R) ≤
          ENNReal.ofReal (1 - Z_R) * (∫⁻ x, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂Q_R) +
            (∫⁻ y, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂r_R) := by
        refine (lintegral_mono hpt).trans_eq ?_
        have h1_ae : AEMeasurable
            (fun z : EuclideanSpace ℝ (Fin 2) × V (Fin 2) ↦ ENNReal.ofReal (2 * ‖z.1‖ ^ 2))
            (Q_R.prod r_R) := (hmeas2.comp measurable_fst).aemeasurable
        have h2_ae : AEMeasurable
            (fun z : EuclideanSpace ℝ (Fin 2) × V (Fin 2) ↦ ENNReal.ofReal (2 * ‖z.2‖ ^ 2))
            (Q_R.prod r_R) := (hmeas2.comp measurable_snd).aemeasurable
        rw [lintegral_add_left
            (f := fun z : EuclideanSpace ℝ (Fin 2) × V (Fin 2) ↦ ENNReal.ofReal (2 * ‖z.1‖ ^ 2))
            (hmeas2.comp measurable_fst),
          lintegral_prod_symm _ h1_ae, lintegral_prod _ h2_ae]
        simp only [lintegral_const, hr_univ, measure_univ, mul_one,
          mul_comm _ (ENNReal.ofReal (1 - Z_R))]
      have hterm1 : ENNReal.ofReal (1 - Z_R) * ∫⁻ x, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂Q_R ≤
          ENNReal.ofReal (2 * ((1 - Z_R) / Z_R) * S'.trace) := by
        dsimp only [Q_R]
        have hchi_meas : Measurable (fun x ↦ ENNReal.ofReal (cutoffChi R x / Z_R)) :=
          ((continuous_cutoffChi R).div_const _).measurable.ennreal_ofReal
        rw [perturbedMeasure, lintegral_withDensity_eq_lintegral_mul P' hchi_meas hmeas2,
          ← lintegral_const_mul _ (hchi_meas.mul hmeas2)]
        have hle_pt : ∀ x : V (Fin 2), ENNReal.ofReal (1 - Z_R) *
            (ENNReal.ofReal (cutoffChi R x / Z_R) * ENNReal.ofReal (2 * ‖x‖ ^ 2)) ≤
            ENNReal.ofReal (2 * ((1 - Z_R) / Z_R)) * ENNReal.ofReal (‖x‖ ^ 2) := fun x ↦ by
          rw [← ENNReal.ofReal_mul (div_nonneg (cutoffChi_nonneg R x) hZ_pos.le),
            ← ENNReal.ofReal_mul hZ_sub_nn, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hchi : cutoffChi R x ≤ 1 := cutoffChi_le_one R x
          have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
          have hd : 0 ≤ (1 - Z_R) / Z_R := div_nonneg hZ_sub_nn hZ_pos.le
          calc (1 - Z_R) * (cutoffChi R x / Z_R * (2 * ‖x‖ ^ 2))
              = 2 * (((1 - Z_R) / Z_R) * cutoffChi R x) * ‖x‖ ^ 2 := by ring
            _ ≤ 2 * (((1 - Z_R) / Z_R) * 1) * ‖x‖ ^ 2 := by gcongr
            _ = 2 * ((1 - Z_R) / Z_R) * ‖x‖ ^ 2 := by ring
        refine (lintegral_mono hle_pt).trans_eq ?_
        rw [lintegral_const_mul _ (by fun_prop),
          ← ofReal_integral_eq_lintegral_ofReal hP'_int (.of_forall fun _ ↦ sq_nonneg _),
          integral_norm_sq_eq_trace_covMatrix_add_norm_integral_sq hP'_mem,
          covMatrix_multivariateGaussian 0 hS'.posSemidef, integral_id_multivariateGaussian,
          norm_zero, zero_pow two_ne_zero, add_zero, ← ENNReal.ofReal_mul (by positivity)]
      have hterm2 : ∫⁻ y, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂r_R =
          ENNReal.ofReal (2 * ∫ y, (1 - cutoffChi R y) * ‖y‖ ^ 2 ∂P') := by
        dsimp only [r_R]
        have hr_meas : Measurable (fun y : V (Fin 2) ↦ ENNReal.ofReal (1 - cutoffChi R y)) :=
          (continuous_const.sub (continuous_cutoffChi R)).measurable.ennreal_ofReal
        rw [lintegral_withDensity_eq_lintegral_mul P' hr_meas hmeas2]
        have heq_pt : ((fun y : V (Fin 2) ↦ ENNReal.ofReal (1 - cutoffChi R y)) *
            (fun x : V (Fin 2) ↦ ENNReal.ofReal (2 * ‖x‖ ^ 2))) =
            fun y ↦ ENNReal.ofReal (2 * ((1 - cutoffChi R y) * ‖y‖ ^ 2)) := by
          funext y
          rw [Pi.mul_apply, ← ENNReal.ofReal_mul (sub_nonneg.mpr (cutoffChi_le_one R y))]
          congr 1; ring
        have hint_y : Integrable (fun y : V (Fin 2) ↦ 2 * ((1 - cutoffChi R y) * ‖y‖ ^ 2)) P' :=
          (hP'_int.bdd_mul ((continuous_const.sub (continuous_cutoffChi R)).aestronglyMeasurable)
            (.of_forall fun y ↦ by
              change ‖1 - cutoffChi R y‖ ≤ 1
              rw [Real.norm_of_nonneg (sub_nonneg.mpr (cutoffChi_le_one R y))]
              linarith [cutoffChi_nonneg R y])).const_mul 2
        rw [lintegral_congr (congrFun heq_pt),
          ← ofReal_integral_eq_lintegral_ofReal hint_y (.of_forall fun y ↦
            mul_nonneg zero_le_two
              (mul_nonneg (sub_nonneg.mpr (cutoffChi_le_one R y)) (sq_nonneg _))),
          integral_const_mul]
      dsimp only [γ]
      rw [lintegral_add_measure, hdiag0, zero_add]
      calc ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(Q_R.prod r_R)
          ≤ ENNReal.ofReal (1 - Z_R) * (∫⁻ x, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂Q_R) +
              (∫⁻ y, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂r_R) := hprod_le
        _ ≤ ENNReal.ofReal (2 * ((1 - Z_R) / Z_R) * S'.trace) +
              ENNReal.ofReal (2 * ∫ y, (1 - cutoffChi R y) * ‖y‖ ^ 2 ∂P') :=
                add_le_add hterm1 hterm2.le
        _ = ENNReal.ofReal (2 * ((1 - Z_R) / Z_R) * S'.trace +
              2 * ∫ y, (1 - cutoffChi R y) * ‖y‖ ^ 2 ∂P') :=
            (ENNReal.ofReal_add
              (mul_nonneg (mul_nonneg zero_le_two (div_nonneg hZ_sub_nn hZ_pos.le))
                hS'.posSemidef.trace_nonneg)
              (mul_nonneg zero_le_two (integral_nonneg fun y ↦
                mul_nonneg (sub_nonneg.mpr (cutoffChi_le_one R y)) (sq_nonneg _)))).symm
    have hnn_rhs : 0 ≤ 2 * ((1 - Z_R) / Z_R) * S'.trace +
        2 * ∫ y, (1 - cutoffChi R y) * ‖y‖ ^ 2 ∂P' :=
      add_nonneg (mul_nonneg (mul_nonneg zero_le_two (div_nonneg hZ_sub_nn hZ_pos.le))
        hS'.posSemidef.trace_nonneg)
        (mul_nonneg zero_le_two (integral_nonneg fun y ↦
          mul_nonneg (sub_nonneg.mpr (cutoffChi_le_one R y)) (sq_nonneg _)))
    calc TauCeti.wassersteinEDist 2 Q_R P'
        ≤ eLpNorm (fun z : V (Fin 2) × V (Fin 2) ↦ edist z.1 z.2) 2 γ :=
          TauCeti.wassersteinEDist_le hcoup 2
      _ = (eLpNorm (fun z : V (Fin 2) × V (Fin 2) ↦ edist z.1 z.2) 2 γ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ = (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.toReal_ofNat 2, TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero
            ENNReal.ofNat_ne_top measurable_edist.aemeasurable, ENNReal.toReal_ofNat]
      _ ≤ ENNReal.ofReal (2 * ((1 - Z_R) / Z_R) * S'.trace +
            2 * ∫ y, (1 - cutoffChi R y) * ‖y‖ ^ 2 ∂P') ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hlint_le (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt (2 * ((1 - Z_R) / Z_R) * S'.trace +
            2 * ∫ y, (1 - cutoffChi R y) * ‖y‖ ^ 2 ∂P')) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hnn_rhs (by norm_num), ← Real.sqrt_eq_rpow]
  have ht1 : Tendsto (fun R : ℝ ↦ 2 * ((1 - cutoffZ S' R) / cutoffZ S' R) * S'.trace) atTop
      (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (cutoffZ_tendsto_one (S' := S'))).div
      (cutoffZ_tendsto_one (S' := S')) one_ne_zero).const_mul (2 : ℝ) |>.mul_const S'.trace
    simpa [mul_assoc] using h
  have ht2 : Tendsto (fun R : ℝ ↦ 2 * ∫ y, (1 - cutoffChi R y) * ‖y‖ ^ 2 ∂P') atTop (𝓝 0) := by
    have hdom : Tendsto (fun R : ℝ ↦ ∫ y, (1 - cutoffChi R y) * ‖y‖ ^ 2 ∂P') atTop
        (𝓝 (∫ y, (0 : ℝ) ∂P')) := by
      refine tendsto_integral_filter_of_dominated_convergence (bound := fun y ↦ ‖y‖ ^ 2)
        (.of_forall fun R ↦ ((continuous_const.sub (continuous_cutoffChi R)).mul
          (continuous_norm.pow 2)).aestronglyMeasurable)
        (.of_forall fun R ↦ .of_forall fun y ↦ by
          have h01 : 0 ≤ 1 - cutoffChi R y := sub_nonneg.mpr (cutoffChi_le_one R y)
          have hle1 : 1 - cutoffChi R y ≤ 1 := by linarith [cutoffChi_nonneg R y]
          rw [Real.norm_of_nonneg (mul_nonneg h01 (sq_nonneg _))]
          exact mul_le_of_le_one_left (sq_nonneg _) hle1)
        hP'_int
        (.of_forall fun y ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨‖y‖, fun R hR ↦ by
          dsimp only; rw [cutoffChi_eq_one_of_le hR, sub_self, zero_mul]⟩))
    simpa using hdom.const_mul 2
  have hsqrt_tend : Tendsto (fun R : ℝ ↦ Real.sqrt (2 * ((1 - cutoffZ S' R) / cutoffZ S' R) *
      S'.trace + 2 * ∫ y, (1 - cutoffChi R y) * ‖y‖ ^ 2 ∂P')) atTop (𝓝 0) := by
    simpa using (ht1.add ht2).sqrt
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact .of_forall fun _ ↦ le_top
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hsqrt_tend.eventually (gt_mem_nhds hε_pos)] with R hR hlt
  exact (hW_bound R hR).trans
    ((ENNReal.ofReal_le_ofReal hlt.le).trans (ENNReal.ofReal_toReal hε_top).le)

private lemma continuous_multivariateGaussianPDFReal (m : V (Fin 2))
    (S : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (multivariateGaussianPDFReal m S) := by
  have h : (multivariateGaussianPDFReal m S) = fun x ↦
      (2 * π) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) :=
    multivariateGaussianPDFReal_def m S
  rw [h]; fun_prop

/-- Radon–Nikodym density ratio $w_R = dQ_R / dP^*$ between `perturbedMeasure S' R` and
$\mathcal{N}(0, S^*)$ on $\mathbb{R}^2$. -/
def wFn (Sstar S' : Matrix (Fin 2) (Fin 2) ℝ) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  cutoffChi R x * multivariateGaussianPDFReal 0 S' x /
    (cutoffZ S' R * multivariateGaussianPDFReal 0 Sstar x)

private lemma wFn_nonneg {Sstar S' : Matrix (Fin 2) (Fin 2) ℝ} (hS' : S'.PosDef)
    {R : ℝ} (hR : 0 ≤ R) (x : V (Fin 2)) : 0 ≤ wFn Sstar S' R x :=
  div_nonneg (mul_nonneg (cutoffChi_nonneg R x) (multivariateGaussianPDFReal_nonneg _ _ _))
    (mul_nonneg (cutoffZ_pos hS' hR).le (multivariateGaussianPDFReal_nonneg _ _ _))

private lemma continuous_wFn {Sstar S' : Matrix (Fin 2) (Fin 2) ℝ} (hSstar : Sstar.PosDef)
    (hS' : S'.PosDef) {R : ℝ} (hR : 0 ≤ R) : Continuous (wFn Sstar S' R) := by
  have hZ_ne : cutoffZ S' R ≠ 0 := (cutoffZ_pos hS' hR).ne'
  unfold wFn
  exact ((continuous_cutoffChi R).mul (continuous_multivariateGaussianPDFReal 0 S')).div
    (continuous_const.mul (continuous_multivariateGaussianPDFReal 0 Sstar))
    fun x ↦ mul_ne_zero hZ_ne (multivariateGaussianPDFReal_pos hSstar.det_pos 0 x).ne'

private lemma perturbedMeasure_eq_withDensity_wFn {Sstar S' : Matrix (Fin 2) (Fin 2) ℝ}
    (hSstar : Sstar.PosDef) (hS' : S'.PosDef) {R : ℝ} (hR : 0 ≤ R) :
    perturbedMeasure S' R =
      (multivariateGaussian 0 Sstar).withDensity fun x ↦ ENNReal.ofReal (wFn Sstar S' R x) := by
  rw [perturbedMeasure, multivariateGaussian_eq_withDensity hS' 0,
    multivariateGaussian_eq_withDensity hSstar 0,
    ← withDensity_mul volume (measurable_multivariateGaussianPDF 0 S')
      (((continuous_cutoffChi R).div_const _).measurable.ennreal_ofReal),
    ← withDensity_mul volume (measurable_multivariateGaussianPDF 0 Sstar)
      ((continuous_wFn hSstar hS' hR).measurable.ennreal_ofReal)]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  have hZ_pos := cutoffZ_pos hS' hR
  have hp_pos := multivariateGaussianPDFReal_pos hSstar.det_pos 0 x
  simp only [Pi.mul_apply, multivariateGaussianPDF_def,
    ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _)]
  refine congrArg ENNReal.ofReal ?_
  dsimp only [wFn]
  field_simp [hZ_pos.ne', hp_pos.ne']

private lemma integral_min_wFn_le_one {Sstar S' : Matrix (Fin 2) (Fin 2) ℝ}
    (hSstar : Sstar.PosDef) (hS' : S'.PosDef) {R : ℝ} (hR : 0 ≤ R)
    (κ : Kernel (V (Fin 2)) (V (Fin 2))) [IsMarkovKernel κ]
    (hint_n : Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2) (perturbedMeasure S' R ⊗ₘ κ))
    (hdist_n : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(perturbedMeasure S' R ⊗ₘ κ) ≤ 1)
    (M : ℕ) :
    ∫ z : V (Fin 2) × V (Fin 2), min (wFn Sstar S' R z.1 * ‖z.1 - z.2‖ ^ 2) (M : ℝ)
      ∂((multivariateGaussian 0 Sstar) ⊗ₘ κ) ≤ 1 := by
  have hw_meas : Measurable (fun z : V (Fin 2) × V (Fin 2) ↦ wFn Sstar S' R z.1) :=
    ((continuous_wFn hSstar hS' hR).comp continuous_fst).measurable
  have hcomp : perturbedMeasure S' R ⊗ₘ κ =
      ((multivariateGaussian 0 Sstar) ⊗ₘ κ).withDensity
        fun z ↦ ENNReal.ofReal (wFn Sstar S' R z.1) := by
    rw [perturbedMeasure_eq_withDensity_wFn hSstar hS' hR,
      Measure.withDensity_compProd ((continuous_wFn hSstar hS' hR).measurable.ennreal_ofReal)]
  rw [hcomp, TauCeti.Probability.integrable_withDensity_ofReal_iff hw_meas.aemeasurable
    (.of_forall fun z ↦ wFn_nonneg hS' hR z.1)] at hint_n
  rw [hcomp, TauCeti.Probability.integral_withDensity_ofReal hw_meas.aemeasurable
    (.of_forall fun z ↦ wFn_nonneg hS' hR z.1)] at hdist_n
  have hfM_cont : Continuous (fun z : V (Fin 2) × V (Fin 2) ↦
      min (wFn Sstar S' R z.1 * ‖z.1 - z.2‖ ^ 2) (M : ℝ)) :=
    (((continuous_wFn hSstar hS' hR).comp continuous_fst).mul
      ((continuous_fst.sub continuous_snd).norm.pow 2)).min continuous_const
  have hfM_int : Integrable (fun z : V (Fin 2) × V (Fin 2) ↦
      min (wFn Sstar S' R z.1 * ‖z.1 - z.2‖ ^ 2) (M : ℝ)) ((multivariateGaussian 0 Sstar) ⊗ₘ κ) :=
    Integrable.of_bound hfM_cont.aestronglyMeasurable M (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (le_min (mul_nonneg (wFn_nonneg hS' hR z.1) (sq_nonneg _))
        (Nat.cast_nonneg M))]
      exact min_le_right _ _)
  exact (integral_mono hfM_int hint_n fun z ↦ min_le_left _ _).trans hdist_n

/-- If a sequence of Markov kernels $\kappa_n$ satisfies MSE $\le 1$ under $Q_R$ and the
couplings $\mathcal{N}(0, S^*) \otimes_m \kappa_n$ converge weakly to $\rho^*$, then the
$w_R$-weighted distortion under $\rho^*$ is integrable and at most $1$. -/
theorem integral_wFn_mul_dist_sq_le_one {Sstar S' : Matrix (Fin 2) (Fin 2) ℝ}
    (hSstar : Sstar.PosDef) (hS' : S'.PosDef) {R : ℝ} (hR : 0 ≤ R)
    (κ : ℕ → Kernel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    [∀ n, IsMarkovKernel (κ n)]
    (hfeas : ∀ n, Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2) (perturbedMeasure S' R ⊗ₘ κ n) ∧
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(perturbedMeasure S' R ⊗ₘ κ n) ≤ 1)
    {ρstar : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure ρstar]
    (htend : Tendsto (fun n ↦ ((multivariateGaussian 0 Sstar) ⊗ₘ κ n).toProbabilityMeasure)
      atTop (𝓝 ρstar.toProbabilityMeasure)) :
    Integrable
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          wFn Sstar S' R z.1 * ‖z.1 - z.2‖ ^ 2) ρstar ∧
      ∫ z, wFn Sstar S' R z.1 * ‖z.1 - z.2‖ ^ 2 ∂ρstar ≤ 1 := by
  let g : V (Fin 2) × V (Fin 2) → ℝ := fun z ↦ wFn Sstar S' R z.1 * ‖z.1 - z.2‖ ^ 2
  have hg_cont : Continuous g :=
    ((continuous_wFn hSstar hS' hR).comp continuous_fst).mul
      ((continuous_fst.sub continuous_snd).norm.pow 2)
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ mul_nonneg (wFn_nonneg hS' hR z.1) (sq_nonneg _)
  have hM_le : ∀ M : ℕ, ∫ z, min (g z) (M : ℝ) ∂ρstar ≤ 1 := fun M ↦ by
    have hfM_cont : Continuous (fun z ↦ min (g z) (M : ℝ)) := hg_cont.min continuous_const
    let fM : BoundedContinuousFunction (V (Fin 2) × V (Fin 2)) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ min (g z) (M : ℝ)) hfM_cont (M : ℝ)
        fun z ↦ by
          rw [Real.norm_of_nonneg (le_min (hg_nn z) (Nat.cast_nonneg M))]; exact min_le_right _ _
    have ht_int := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) fM
    exact le_of_tendsto ht_int (.of_forall fun n ↦
      integral_min_wFn_le_one hSstar hS' hR (κ n) (hfeas n).1 (hfeas n).2 M)
  have hlint_le : ∫⁻ z, ENNReal.ofReal (g z) ∂ρstar ≤ 1 := by
    have hsup : (fun z ↦ ⨆ M : ℕ, ENNReal.ofReal (min (g z) (M : ℝ))) =
        fun z ↦ ENNReal.ofReal (g z) := by
      funext z
      refine le_antisymm (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      obtain ⟨M, hM⟩ := exists_nat_ge (g z)
      exact le_iSup_of_le M (ENNReal.ofReal_le_ofReal (le_min le_rfl hM))
    have hmono : Monotone fun M : ℕ ↦ fun z ↦ ENNReal.ofReal (min (g z) (M : ℝ)) :=
      fun M N hMN z ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hMN))
    rw [← hsup, lintegral_iSup (fun M ↦ ((hg_cont.min continuous_const).measurable.ennreal_ofReal))
      hmono]
    refine iSup_le fun M ↦ ?_
    have hfM_int : Integrable (fun z ↦ min (g z) (M : ℝ)) ρstar :=
      Integrable.of_bound (hg_cont.min continuous_const).aestronglyMeasurable M
        (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (le_min (hg_nn z) (Nat.cast_nonneg M))]
          exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hfM_int
      (.of_forall fun z ↦ le_min (hg_nn z) (Nat.cast_nonneg M))]
    exact ENNReal.ofReal_le_one.mpr (hM_le M)
  have hg_int : Integrable g ρstar := by
    refine ⟨hg_cont.aestronglyMeasurable, ?_⟩
    have hfin : (∫⁻ z, ‖g z‖ₑ ∂ρstar) = ∫⁻ z, ENNReal.ofReal (g z) ∂ρstar :=
      lintegral_congr fun z ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hg_nn z)]
    rw [hasFiniteIntegral_iff_eNorm, hfin]
    exact lt_of_le_of_lt hlint_le ENNReal.one_lt_top
  refine ⟨hg_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nn)] at hlint_le
  exact ENNReal.ofReal_le_one.mp hlint_le

/-- On the optimal linear-Gaussian forward test channel $\rho^*$ for $S^* = \mathrm{diag}((a^*)^2,
(b^*)^2)$, the $w_R$-weighted quadratic distortion converges as $R \to \infty$ to
$1 + \tfrac{1}{4}\bigl((a')^2/(a^*)^4 + (b')^2/(b^*)^4 - 1/(a^*)^2 - 1/(b^*)^2\bigr)$. -/
theorem integral_wFn_on_gaussian_joint_eq_and_tendsto
    {aStar bStar a' b' : ℝ} (ha : 0 < aStar) (hb : 0 < bStar)
    (ha' : 0 < a') (hb' : 0 < b') (ha2 : 2⁻¹ < aStar ^ 2) (hb2 : 2⁻¹ < bStar ^ 2) :
    let Sstar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![aStar ^ 2, bStar ^ 2]
    let S' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a' ^ 2, b' ^ 2]
    let Pstar : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 Sstar
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1 - (2⁻¹ : ℝ) • Sstar⁻¹
    let SZ : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • A
    let ρstar : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      additiveChannelJoint A Pstar (multivariateGaussian 0 SZ)
    Tendsto (fun R : ℝ ↦ ∫ z, wFn Sstar S' R z.1 * ‖z.1 - z.2‖ ^ 2 ∂ρstar) atTop
      (𝓝 (1 + 4⁻¹ * (a' ^ 2 / aStar ^ 4 + b' ^ 2 / bStar ^ 4 -
        (1 / aStar ^ 2 + 1 / bStar ^ 2)))) := by
  intro Sstar S' Pstar A SZ ρstar
  have hSstar : Sstar.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i
    · exact sq_pos_of_pos ha
    · exact sq_pos_of_pos hb
  have hS' : S'.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i
    · exact sq_pos_of_pos ha'
    · exact sq_pos_of_pos hb'
  have hSstar_inv : Sstar⁻¹ = Matrix.diagonal ![(aStar ^ 2)⁻¹, (bStar ^ 2)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Sstar] <;> field_simp
  have hSZ_diag : SZ = Matrix.diagonal ![2⁻¹ * (1 - (2 * aStar ^ 2)⁻¹),
      2⁻¹ * (1 - (2 * bStar ^ 2)⁻¹)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [SZ, A, hSstar_inv] <;> ring
  have hSZ : SZ.PosSemidef := by
    rw [hSZ_diag]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    have hinv1 : (2 * aStar ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hinv2 : (2 * bStar ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    fin_cases i <;> dsimp <;> linarith
  let M_e : Matrix (Fin 2) (Fin 2) ℝ :=
    ((2⁻¹ : ℝ) • Sstar⁻¹)ᵀ * ((2⁻¹ : ℝ) • Sstar⁻¹)
  have hMe_diag : M_e = Matrix.diagonal ![(4 * aStar ^ 4)⁻¹, (4 * bStar ^ 4)⁻¹] := by
    rw [show M_e = ((2⁻¹ : ℝ) • Sstar⁻¹)ᵀ * ((2⁻¹ : ℝ) • Sstar⁻¹) from rfl, hSstar_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  have hMe_herm : M_e.IsHermitian := by
    rw [hMe_diag]; exact Matrix.isHermitian_diagonal _
  have hquad : ∀ x : V (Fin 2),
      ⟪x, M_e.toEuclideanLin x⟫ = ‖((2⁻¹ : ℝ) • Sstar⁻¹).toEuclideanLin x‖ ^ 2 := fun x ↦ by
    have hadj : ((2⁻¹ : ℝ) • Sstar⁻¹)ᵀ.toEuclideanLin =
        LinearMap.adjoint ((2⁻¹ : ℝ) • Sstar⁻¹).toEuclideanLin := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← hadj]
    simp only [M_e, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  let eFn : V (Fin 2) → ℝ := fun x ↦ SZ.trace + ⟪x, M_e.toEuclideanLin x⟫
  have heFn_nn : ∀ x : V (Fin 2), 0 ≤ eFn x := fun x ↦ by
    dsimp only [eFn]
    have h1 := hSZ.trace_nonneg
    have h2 : 0 ≤ ⟪x, M_e.toEuclideanLin x⟫ := by rw [hquad x]; exact sq_nonneg _
    linarith
  have heFn_cont : Continuous eFn := by unfold eFn; fun_prop
  let P' : Measure (V (Fin 2)) := multivariateGaussian 0 S'
  have heFn_int' : Integrable eFn P' := by
    have hmem : MemLp id 2 P' := IsGaussian.memLp_two_id
    exact (integrable_const _).add (by
      simpa [sub_zero] using integrable_inner_toEuclideanLin_sub_of_memLp_two hmem M_e 0)
  let T : V (Fin 2) →L[ℝ] V (Fin 2) := ((2⁻¹ : ℝ) • Sstar⁻¹).toEuclideanLin.toContinuousLinearMap
  have hinner_id : ∀ u : V (Fin 2),
      ∫ z, ‖u - z‖ ^ 2 ∂(multivariateGaussian 0 SZ) = SZ.trace + ‖u‖ ^ 2 := fun u ↦ by
    let Z_law : Measure (V (Fin 2)) := multivariateGaussian 0 SZ
    have hZ_mem : MemLp id 2 Z_law := IsGaussian.memLp_two_id
    have h1 : Integrable (fun _ : V (Fin 2) ↦ ‖u‖ ^ 2) Z_law := integrable_const _
    have h2 : Integrable (fun z : V (Fin 2) ↦ 2 * ⟪u, z⟫) Z_law :=
      ((innerSL ℝ u).integrable_comp (hZ_mem.integrable one_le_two)).const_mul 2
    have h3 : Integrable (fun z : V (Fin 2) ↦ ‖z‖ ^ 2) Z_law := hZ_mem.norm.integrable_sq
    have hexp : (fun z : V (Fin 2) ↦ ‖u - z‖ ^ 2) =
        fun z ↦ (‖u‖ ^ 2 - 2 * ⟪u, z⟫) + ‖z‖ ^ 2 := funext fun z ↦ by
      rw [norm_sub_sq_real]
    have hmean0 : ∫ z, ⟪u, z⟫ ∂Z_law = 0 := by
      change ∫ z, (innerSL ℝ u) z ∂Z_law = 0
      rw [ContinuousLinearMap.integral_comp_id_comm (hZ_mem.integrable one_le_two) (innerSL ℝ u),
        integral_id_multivariateGaussian, map_zero]
    have hsq_val : ∫ z, ‖z‖ ^ 2 ∂Z_law = SZ.trace := by
      rw [integral_norm_sq_eq_trace_covMatrix_add_norm_integral_sq hZ_mem,
        covMatrix_multivariateGaussian 0 hSZ, integral_id_multivariateGaussian, norm_zero,
        zero_pow two_ne_zero, add_zero]
    have h12 : Integrable (fun z : V (Fin 2) ↦ ‖u‖ ^ 2 - 2 * ⟪u, z⟫) Z_law := h1.sub h2
    change ∫ z, ‖u - z‖ ^ 2 ∂Z_law = SZ.trace + ‖u‖ ^ 2
    rw [hexp, integral_add h12 h3, integral_sub h1 h2, integral_const, probReal_univ,
      one_smul, integral_const_mul, hmean0, mul_zero, sub_zero, hsq_val]
    ring
  have heq_on_R : ∀ᶠ R : ℝ in atTop,
      ∫ z, wFn Sstar S' R z.1 * ‖z.1 - z.2‖ ^ 2 ∂ρstar =
        (cutoffZ S' R)⁻¹ * ∫ x, cutoffChi R x * eFn x ∂P' := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hZ_pos := cutoffZ_pos hS' hR
    have hw_bnd : ∃ B : ℝ, ∀ x, wFn Sstar S' R x ≤ B := by
      have hcont := continuous_wFn hSstar hS' hR
      obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : V (Fin 2)) (R + 1)).image_of_continuousOn
        hcont.continuousOn).bddAbove
      refine ⟨max B 0, fun x ↦ ?_⟩
      by_cases hx : ‖x‖ ≤ R + 1
      · exact (hB ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩).trans (le_max_left _ _)
      · rw [not_le] at hx
        have h0 : wFn Sstar S' R x = 0 := by simp [wFn, cutoffChi_eq_zero_of_lt hx]
        rw [h0]; exact le_max_right _ _
    obtain ⟨B, hB⟩ := hw_bnd
    have hint_prod : Integrable (fun p : V (Fin 2) × V (Fin 2) ↦
        wFn Sstar S' R p.1 * ‖p.1 - (A.toEuclideanLin p.1 + p.2)‖ ^ 2)
        (Pstar.prod (multivariateGaussian 0 SZ)) := by
      let μ := Pstar.prod (multivariateGaussian 0 SZ)
      have h1 : MemLp Prod.fst 2 μ :=
        (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
          (by rw [← Measure.fst, Measure.fst_prod]; exact IsGaussian.memLp_two_id)
      have h2 : MemLp Prod.snd 2 μ :=
        (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp
          (by rw [← Measure.snd, Measure.snd_prod]; exact IsGaussian.memLp_two_id)
      have hdom_int : Integrable (fun p : V (Fin 2) × V (Fin 2) ↦
          max B 0 * (2 * ‖T‖ ^ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)) μ :=
        (((h1.norm.integrable_sq.const_mul (2 * ‖T‖ ^ 2)).add
          (h2.norm.integrable_sq.const_mul 2)).const_mul (max B 0))
      have hmeas : AEStronglyMeasurable (fun p : V (Fin 2) × V (Fin 2) ↦
          wFn Sstar S' R p.1 * ‖p.1 - (A.toEuclideanLin p.1 + p.2)‖ ^ 2) μ :=
        (((continuous_wFn hSstar hS' hR).comp continuous_fst).mul
          ((continuous_fst.sub ((A.toEuclideanLin.toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (V (Fin 2)) (V (Fin 2)))).continuous.add
            continuous_snd)).norm.pow 2)).aestronglyMeasurable
      refine hdom_int.mono' hmeas (.of_forall fun p ↦ ?_)
      have hT : p.1 - (A.toEuclideanLin p.1 + p.2) = T p.1 - p.2 := by
        have h1' : T p.1 = p.1 - A.toEuclideanLin p.1 := by
          simp only [T, A, LinearMap.coe_toContinuousLinearMap', map_sub,
            Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.sub_apply,
            LinearMap.id_apply, sub_sub_cancel]
        rw [h1', sub_add_eq_sub_sub]
      have hnn : 0 ≤ wFn Sstar S' R p.1 * ‖p.1 - (A.toEuclideanLin p.1 + p.2)‖ ^ 2 :=
        mul_nonneg (wFn_nonneg hS' hR p.1) (sq_nonneg _)
      rw [Real.norm_of_nonneg hnn, hT]
      have htri : ‖T p.1 - p.2‖ ^ 2 ≤ 2 * ‖T‖ ^ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
        have hle := (norm_sub_le (T p.1) p.2).trans (add_le_add (T.le_opNorm p.1) le_rfl)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
        have hop : (‖T‖ * ‖p.1‖ + ‖p.2‖) ^ 2 ≤ 2 * (‖T‖ * ‖p.1‖) ^ 2 + 2 * ‖p.2‖ ^ 2 := by
          nlinarith [sq_nonneg (‖T‖ * ‖p.1‖ - ‖p.2‖)]
        calc ‖T p.1 - p.2‖ ^ 2 ≤ (‖T‖ * ‖p.1‖ + ‖p.2‖) ^ 2 := hsq
          _ ≤ 2 * (‖T‖ * ‖p.1‖) ^ 2 + 2 * ‖p.2‖ ^ 2 := hop
          _ = 2 * ‖T‖ ^ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by ring
      exact mul_le_mul ((hB p.1).trans (le_max_left _ _)) htri (sq_nonneg _) (le_max_right _ _)
    have hmap_meas : AEMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (p.1, A.toEuclideanLin p.1 + p.2))
        (Pstar.prod (multivariateGaussian 0 SZ)) :=
      (measurable_fst.prodMk
        ((A.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_fst).add
          continuous_snd).measurable).aemeasurable
    have hint_ae : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          wFn Sstar S' R z.1 * ‖z.1 - z.2‖ ^ 2)
        ((Pstar.prod (multivariateGaussian 0 SZ)).map
          fun p ↦ (p.1, A.toEuclideanLin p.1 + p.2)) :=
      (((continuous_wFn hSstar hS' hR).comp continuous_fst).mul
        ((continuous_fst.sub continuous_snd).norm.pow 2)).aestronglyMeasurable
    rw [show ρstar = (Pstar.prod (multivariateGaussian 0 SZ)).map
        (fun p ↦ (p.1, A.toEuclideanLin p.1 + p.2)) from additiveChannelJoint_def _ _ _,
      integral_map hmap_meas hint_ae, integral_prod _ hint_prod]
    have hstep1 : ∫ x, ∫ z, wFn Sstar S' R x * ‖x - (A.toEuclideanLin x + z)‖ ^ 2
        ∂(multivariateGaussian 0 SZ) ∂Pstar = ∫ x, wFn Sstar S' R x * eFn x ∂Pstar := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [integral_const_mul]
      have hdiff_eq : (fun z : V (Fin 2) ↦ ‖x - (A.toEuclideanLin x + z)‖ ^ 2) =
          fun z ↦ ‖T x - z‖ ^ 2 := funext fun z ↦ by
        have hT : T x = x - A.toEuclideanLin x := by
          simp only [T, A, LinearMap.coe_toContinuousLinearMap', map_sub,
            Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.sub_apply,
            LinearMap.id_apply, sub_sub_cancel]
        rw [hT, sub_add_eq_sub_sub]
      rw [hdiff_eq, hinner_id (T x)]
      congr 1
      dsimp only [eFn]
      rw [hquad x]; rfl
    rw [hstep1, show (fun x ↦ wFn Sstar S' R x * eFn x) =
        fun x ↦ wFn Sstar S' R x • eFn x from rfl,
      ← TauCeti.Probability.integral_withDensity_ofReal
        (continuous_wFn hSstar hS' hR).aemeasurable (.of_forall fun x ↦ wFn_nonneg hS' hR x),
      ← perturbedMeasure_eq_withDensity_wFn hSstar hS' hR, perturbedMeasure,
      TauCeti.Probability.integral_withDensity_ofReal
        ((continuous_cutoffChi R).div_const _).aemeasurable
        (.of_forall fun x ↦ div_nonneg (cutoffChi_nonneg R x) hZ_pos.le),
      show (fun x ↦ (cutoffChi R x / cutoffZ S' R) • eFn x) =
        fun x ↦ (cutoffChi R x * eFn x) / cutoffZ S' R from funext fun x ↦ by
        simp only [smul_eq_mul]; ring,
      integral_div, div_eq_inv_mul]
  have hlim_chi : Tendsto (fun R : ℝ ↦ ∫ x, cutoffChi R x * eFn x ∂P') atTop
      (𝓝 (∫ x, eFn x ∂P')) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := eFn)
      (.of_forall fun R ↦ ((continuous_cutoffChi R).mul heFn_cont).aestronglyMeasurable)
      (.of_forall fun R ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (cutoffChi_nonneg R x) (heFn_nn x))]
        exact mul_le_of_le_one_left (heFn_nn x) (cutoffChi_le_one R x))
      heFn_int'
      (.of_forall fun x ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨‖x‖, fun R hR ↦ by
        dsimp only; rw [cutoffChi_eq_one_of_le hR, one_mul]⟩))
  have hP'_val : ∫ x, eFn x ∂P' = 1 + 4⁻¹ * (a' ^ 2 / aStar ^ 4 + b' ^ 2 / bStar ^ 4 -
      (1 / aStar ^ 2 + 1 / bStar ^ 2)) := by
    have hmem' : MemLp id 2 P' := IsGaussian.memLp_two_id
    have hquad_int' : Integrable (fun x : V (Fin 2) ↦ ⟪x, M_e.toEuclideanLin x⟫) P' := by
      simpa [sub_zero] using integrable_inner_toEuclideanLin_sub_of_memLp_two hmem' M_e 0
    have hquad_val' : ∫ x, ⟪x, M_e.toEuclideanLin x⟫ ∂P' = (M_e * S').trace := by
      have h := integral_inner_toEuclideanLin_sub_eq_trace_add hmem' hMe_herm 0
      rw [covMatrix_multivariateGaussian 0 hS'.posSemidef, integral_id_multivariateGaussian] at h
      simpa only [sub_zero, map_zero, inner_zero_right, add_zero] using h
    have htr1 : SZ.trace = 1 - 4⁻¹ * (1 / aStar ^ 2 + 1 / bStar ^ 2) := by
      rw [hSZ_diag, Matrix.trace_diagonal, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have htr2 : (M_e * S').trace = 4⁻¹ * (a' ^ 2 / aStar ^ 4 + b' ^ 2 / bStar ^ 4) := by
      rw [hMe_diag, show S' = Matrix.diagonal ![a' ^ 2, b' ^ 2] from rfl,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    dsimp only [eFn]
    rw [integral_add (integrable_const _) hquad_int', integral_const, probReal_univ, one_smul,
      hquad_val', htr1, htr2]
    ring
  have htend := ((cutoffZ_tendsto_one.inv₀ one_ne_zero).mul hlim_chi).congr'
    (heq_on_R.mono fun _ h ↦ h.symm)
  rwa [inv_one, one_mul, hP'_val] at htend

end Papers.arxiv_2405_06528

end

end
