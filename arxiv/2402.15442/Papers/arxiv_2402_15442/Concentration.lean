module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Cholaquidis, Emilien Joly,
   Leonardo Moreno, "GROS: A General Robust Aggregation Strategy", arXiv:2402.15442,
   https://arxiv.org/abs/2402.15442. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15442.Core
public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.IdentDistrib

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# General Robust Aggregation Strategy (GROS): Concentration Bounds and Sample Splitting

This module formalizes the probabilistic concentration theory of the General Robust Aggregation
Strategy (GROS) in Lean with standard axioms, building on `Papers.arxiv-2402.15442.Core`:
binomial/Hoeffding exceedance tail bounds (`⌈K / 2⌉` and `⌊K / 2⌋` forms), variance-controlled
sub-Gaussian deviation inequalities for unbalanced and i.i.d. group estimators, i.i.d.
block-splitting independence and identical-distribution lifting, and a concrete non-degenerate
Bernoulli product-measure witness.

## Main declarations

- `Papers.arxiv_2402_15442.measureReal_gt_two_mul_le_exp_ceil_of_isGrosMinimizer`,
  `Papers.arxiv_2402_15442.measureReal_gt_two_mul_le_exp_floor_of_isGrosMinimizer`,
  `Papers.arxiv_2402_15442.measureReal_gt_two_mul_le_exp_of_le_half`: Hoeffding exceedance
  tail bounds for independent group estimators.
- `Papers.arxiv_2402_15442.iIndepFun_sampleBlock`,
  `Papers.arxiv_2402_15442.identDistrib_sampleBlock`,
  `Papers.arxiv_2402_15442.iIndepFun_blockEstimator`,
  `Papers.arxiv_2402_15442.identDistrib_blockEstimator`: mutual independence and identical
  distribution of disjoint `ℓ`-blocks and block estimators extracted from an i.i.d. sample.
- `Papers.arxiv_2402_15442.gros_concentration_unbalanced`,
  `Papers.arxiv_2402_15442.gros_concentration_unbalanced_ceil`,
  `Papers.arxiv_2402_15442.gros_concentration_iid_estimators`,
  `Papers.arxiv_2402_15442.gros_concentration_theoretical`,
  `Papers.arxiv_2402_15442.exists_nontrivial_gros_concentration_witness`: sub-Gaussian
  concentration inequalities (`(concentration)`, `(concentration2)`) and concrete Bernoulli product
  witness.

## Source correspondence

From `manuscript.tex` (Section 2, lines 185–210):

- Binomial concentration (`\eqref{boundbinom}`, lines 185–195):
  `measureReal_gt_two_mul_le_exp_ceil_of_isGrosMinimizer`,
  `measureReal_gt_two_mul_le_exp_floor_of_isGrosMinimizer`.
- Main concentration theorem (`\label{thm:aggregation_theoretical}`, `\eqref{concentration}`,
  lines 197–203): `iIndepFun_blockEstimator`, `identDistrib_blockEstimator`,
  `gros_concentration_iid_estimators`, `gros_concentration_theoretical`.
- Unbalanced group-estimator concentration remark (`\eqref{concentration2}`, lines 205–209):
  `gros_concentration_unbalanced`, `gros_concentration_unbalanced_ceil`.
-/

@[expose] public section

open MeasureTheory Metric ProbabilityTheory Real Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_15442

section Concentration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Sharp binomial / Hoeffding concentration bound for GROS (`⌈K / 2⌉` form)**. -/
theorem measureReal_gt_two_mul_le_exp_ceil_of_isGrosMinimizer [IsProbabilityMeasure P]
    {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {K : ℕ} [NeZero K] {μ_grp : Fin K → Ω → M} {μ : M} {μ_star : Ω → M} {t p : ℝ}
    (hmin : ∀ ω, IsGrosMinimizer (fun j ↦ μ_grp j ω) (μ_star ω))
    (hIndep : iIndepFun μ_grp P)
    (hMeas : ∀ j, AEMeasurable (μ_grp j) P)
    (hp : ∀ j, P.real {ω | t < dist (μ_grp j ω) μ} ≤ p)
    (hp_le : (K : ℝ) * p ≤ (((K + 1) / 2 : ℕ) : ℝ)) :
    P.real {ω | 2 * t < dist (μ_star ω) μ} ≤
      Real.exp (-2 * ((((K + 1) / 2 : ℕ) : ℝ) - (K : ℝ) * p) ^ 2 / (K : ℝ)) := by
  have hdist_meas : Measurable (fun x : M ↦ dist x μ) :=
    (continuous_id.dist continuous_const).measurable
  let g : M → ℝ := fun x ↦ if t < dist x μ then 1 else 0
  have hg_meas : Measurable g :=
    Measurable.ite (hdist_meas measurableSet_Ioi) measurable_const measurable_const
  let Z : Fin K → Ω → ℝ := fun j ω ↦ g (μ_grp j ω)
  have hZ_meas : ∀ j, AEMeasurable (Z j) P := fun j ↦ hg_meas.comp_aemeasurable (hMeas j)
  have hZ_indep : iIndepFun Z P := hIndep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hZ_Icc : ∀ j, ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ae_of_all P fun ω ↦ by dsimp only [Z, g]; split_ifs <;> norm_num
  have hZ_int : ∀ j, ∫ ω, Z j ω ∂P ≤ p := fun j ↦ by
    have hint_eq : ∫ ω, Z j ω ∂P = P.real {ω | t < dist (μ_grp j ω) μ} := by
      have hset_eq : Z j = {ω | t < dist (μ_grp j ω) μ}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp only [Z, g, Set.indicator_apply, Set.mem_ofPred_eq]
      have hnull : NullMeasurableSet {ω | t < dist (μ_grp j ω) μ} P :=
        (hMeas j).nullMeasurable (hdist_meas measurableSet_Ioi)
      rw [hset_eq, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]
    exact hint_eq.symm ▸ hp j
  let W : Fin K → Ω → ℝ := fun j ω ↦ Z j ω - P[Z j]
  have hW_indep : iIndepFun W P := by
    change iIndepFun (fun j ω ↦ (fun x : ℝ ↦ x - P[Z j]) (Z j ω)) P
    exact hZ_indep.comp (fun j (x : ℝ) ↦ x - P[Z j]) (fun _ ↦ measurable_id.sub measurable_const)
  have hW_subG : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      HasSubgaussianMGF (W j) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := fun j _ ↦
    hasSubgaussianMGF_of_mem_Icc (hZ_meas j) (hZ_Icc j)
  let ε : ℝ := (((K + 1) / 2 : ℕ) : ℝ) - (K : ℝ) * p
  have hε_nonneg : 0 ≤ ε := sub_nonneg.mpr hp_le
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hsub : {ω | 2 * t < dist (μ_star ω) μ} ⊆ {ω | ε ≤ ∑ j : Fin K, W j ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hcard : (((K + 1) / 2 : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j ω) μ).card : ℝ) := by
      exact_mod_cast half_succ_le_card_gt_of_lt_dist_isGrosMinimizer (hmin ω) hω
    have hsumZ : ((Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j ω) μ).card : ℝ) =
        ∑ j : Fin K, Z j ω := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Z, g]; split_ifs <;> simp
    have hsum_int : ∑ j : Fin K, P[Z j] ≤ (K : ℝ) * p :=
      (Finset.sum_le_sum fun j _ ↦ hZ_int j).trans (by simp)
    have hsumW : ∑ j : Fin K, W j ω = ∑ j : Fin K, Z j ω - ∑ j : Fin K, P[Z j] := by
      simp only [W, Finset.sum_sub_distrib]
    dsimp only [ε]; linarith
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hW_indep (s := Finset.univ)
    (c := fun _ ↦ ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2)) hW_subG hε_nonneg
  have hexp_eq : -ε ^ 2 /
      (2 * ((∑ _j : Fin K, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ≥0) : ℝ)) =
      -2 * ε ^ 2 / (K : ℝ) := by
    have hconst : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
      simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]; norm_num
    rw [NNReal.coe_sum]; simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hK_pos.ne']; ring
  rw [hexp_eq] at hhoeff
  exact (measureReal_mono hsub (measure_ne_top P _)).trans hhoeff

/-- **Relaxed binomial / Hoeffding concentration bound (`⌊K / 2⌋` form of `(boundbinom)`)**. -/
theorem measureReal_gt_two_mul_le_exp_floor_of_isGrosMinimizer [IsProbabilityMeasure P]
    {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {K : ℕ} [NeZero K] {μ_grp : Fin K → Ω → M} {μ : M} {μ_star : Ω → M} {t p : ℝ}
    (hmin : ∀ ω, IsGrosMinimizer (fun j ↦ μ_grp j ω) (μ_star ω))
    (hIndep : iIndepFun μ_grp P)
    (hMeas : ∀ j, AEMeasurable (μ_grp j) P)
    (hp : ∀ j, P.real {ω | t < dist (μ_grp j ω) μ} ≤ p)
    (hp_le : (K : ℝ) * p ≤ ((K / 2 : ℕ) : ℝ)) :
    P.real {ω | 2 * t < dist (μ_star ω) μ} ≤
      Real.exp (-2 * (((K / 2 : ℕ) : ℝ) - (K : ℝ) * p) ^ 2 / (K : ℝ)) := by
  have hfloor_le_ceil : ((K / 2 : ℕ) : ℝ) ≤ (((K + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show K / 2 ≤ (K + 1) / 2 by omega)
  have hceil := measureReal_gt_two_mul_le_exp_ceil_of_isGrosMinimizer hmin hIndep hMeas hp
    (hp_le.trans hfloor_le_ceil)
  refine hceil.trans (Real.exp_le_exp.mpr ?_)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hdiff_nonneg : 0 ≤ ((K / 2 : ℕ) : ℝ) - (K : ℝ) * p := sub_nonneg.mpr hp_le
  have hsq : (((K / 2 : ℕ) : ℝ) - (K : ℝ) * p) ^ 2 ≤
      ((((K + 1) / 2 : ℕ) : ℝ) - (K : ℝ) * p) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_right (by linarith) hK_pos.le

/-- Dimension-free Hoeffding corollary for `p ≤ 1 / 2`. -/
theorem measureReal_gt_two_mul_le_exp_of_le_half [IsProbabilityMeasure P]
    {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {K : ℕ} [NeZero K] {μ_grp : Fin K → Ω → M} {μ : M} {μ_star : Ω → M} {t p : ℝ}
    (hmin : ∀ ω, IsGrosMinimizer (fun j ↦ μ_grp j ω) (μ_star ω))
    (hIndep : iIndepFun μ_grp P)
    (hMeas : ∀ j, AEMeasurable (μ_grp j) P)
    (hp : ∀ j, P.real {ω | t < dist (μ_grp j ω) μ} ≤ p)
    (hp_le : p ≤ 1 / 2) :
    P.real {ω | 2 * t < dist (μ_star ω) μ} ≤
      Real.exp (-2 * (K : ℝ) * (1 / 2 - p) ^ 2) := by
  have hhalf_le_ceil : (K : ℝ) / 2 ≤ (((K + 1) / 2 : ℕ) : ℝ) := by
    have hnat : (K : ℝ) ≤ 2 * (((K + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : K ≤ 2 * ((K + 1) / 2))
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hceil := measureReal_gt_two_mul_le_exp_ceil_of_isGrosMinimizer hmin hIndep hMeas hp
    (by nlinarith)
  refine hceil.trans (Real.exp_le_exp.mpr ?_)
  have hsub_ge : (K : ℝ) * (1 / 2 - p) ≤ (((K + 1) / 2 : ℕ) : ℝ) - (K : ℝ) * p := by linarith
  have hsub_nonneg : 0 ≤ (K : ℝ) * (1 / 2 - p) := mul_nonneg hK_pos.le (by linarith)
  have hsq : ((K : ℝ) * (1 / 2 - p)) ^ 2 ≤ ((((K + 1) / 2 : ℕ) : ℝ) - (K : ℝ) * p) ^ 2 := by
    nlinarith
  have hdiv : -2 * ((((K + 1) / 2 : ℕ) : ℝ) - (K : ℝ) * p) ^ 2 / (K : ℝ) ≤
      -2 * ((K : ℝ) * (1 / 2 - p)) ^ 2 / (K : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hK_pos.le
  refine hdiv.trans_eq ?_
  field_simp [hK_pos.ne']

private lemma measureReal_dist_gt_two_mul_sqrt_le_quarter [IsFiniteMeasure P]
    {M : Type*} [PseudoMetricSpace M] {Y : Ω → M} {μ : M} {v : ℝ}
    (hInt : Integrable (fun ω ↦ dist (Y ω) μ ^ 2) P)
    (hv : ∫ ω, dist (Y ω) μ ^ 2 ∂P ≤ v) :
    P.real {ω | 2 * Real.sqrt v < dist (Y ω) μ} ≤ 1 / 4 := by
  have hint_nonneg : 0 ≤ ∫ ω, dist (Y ω) μ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hv_nonneg : 0 ≤ v := hint_nonneg.trans hv
  rcases eq_or_lt_of_le hv_nonneg with rfl | hv_pos
  · have hint_zero : ∫ ω, dist (Y ω) μ ^ 2 ∂P = 0 := le_antisymm hv hint_nonneg
    have hae_zero : (fun ω ↦ dist (Y ω) μ ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _) hInt).mp hint_zero
    have hnull : P {ω | 2 * Real.sqrt 0 < dist (Y ω) μ} = 0 := by
      refine measure_mono_null_ae ?_ (ae_iff.mp hae_zero)
      filter_upwards [hae_zero] with ω hω hlt
      simp only [Pi.zero_apply, sq_eq_zero_iff] at hω; simp [hω] at hlt
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; norm_num
  · have hsub : {ω | 2 * Real.sqrt v < dist (Y ω) μ} ⊆
        {ω | 4 * v ≤ dist (Y ω) μ ^ 2} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hpos : 0 ≤ 2 * Real.sqrt v := by positivity
      have hsq : (2 * Real.sqrt v) ^ 2 < dist (Y ω) μ ^ 2 := by nlinarith
      have h4v : (2 * Real.sqrt v) ^ 2 = 4 * v := by
        calc (2 * Real.sqrt v) ^ 2 = 4 * Real.sqrt v ^ 2 := by ring
        _ = 4 * v := by rw [Real.sq_sqrt hv_pos.le]
      linarith
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun _ ↦ sq_nonneg _) hInt (4 * v)
    have hle : (4 * v) * P.real {ω | 2 * Real.sqrt v < dist (Y ω) μ} ≤ v := by
      calc
        (4 * v) * P.real {ω | 2 * Real.sqrt v < dist (Y ω) μ} ≤
            (4 * v) * P.real {ω | 4 * v ≤ dist (Y ω) μ ^ 2} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _)) (by positivity)
        _ ≤ ∫ ω, dist (Y ω) μ ^ 2 ∂P := hmarkov
        _ ≤ v := hv
    nlinarith

/-- **Sub-Gaussian concentration for general independent group estimators (`(concentration2)`)**. -/
theorem gros_concentration_unbalanced [IsProbabilityMeasure P]
    {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {K : ℕ} [NeZero K] {μ_grp : Fin K → Ω → M} {μ : M} {μ_star : Ω → M} {δ : ℝ}
    (hmin : ∀ ω, IsGrosMinimizer (fun j ↦ μ_grp j ω) (μ_star ω))
    (hIndep : iIndepFun μ_grp P)
    (hMeas : ∀ j, AEMeasurable (μ_grp j) P)
    (hInt : ∀ j, Integrable (fun ω ↦ dist (μ_grp j ω) μ ^ 2) P)
    (hδ : 0 < δ) (hK : 8 * Real.log (δ⁻¹) ≤ (K : ℝ)) :
    P.real {ω |
      4 * Real.sqrt (Finset.univ.sup' Finset.univ_nonempty
        fun j ↦ ∫ ω', dist (μ_grp j ω') μ ^ 2 ∂P) < dist (μ_star ω) μ} ≤ δ := by
  let v : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∫ ω', dist (μ_grp j ω') μ ^ 2 ∂P
  let t : ℝ := 2 * Real.sqrt v
  have hp : ∀ j, P.real {ω | t < dist (μ_grp j ω) μ} ≤ 1 / 4 := fun j ↦
    measureReal_dist_gt_two_mul_sqrt_le_quarter (hInt j)
      (Finset.le_sup' (fun i ↦ ∫ ω', dist (μ_grp i ω') μ ^ 2 ∂P) (Finset.mem_univ j))
  have h2t : 4 * Real.sqrt v = 2 * t := by dsimp only [t]; ring
  rw [h2t]
  have hhoeff := measureReal_gt_two_mul_le_exp_of_le_half hmin hIndep hMeas hp (by norm_num)
  refine hhoeff.trans ?_
  have hexp_simp : -2 * (K : ℝ) * (1 / 2 - (1 / 4 : ℝ)) ^ 2 = -(K : ℝ) / 8 := by ring
  rw [hexp_simp]
  have hle_log : -(K : ℝ) / 8 ≤ Real.log δ := by rw [Real.log_inv] at hK; linarith
  exact (Real.exp_le_exp.mpr hle_log).trans_eq (Real.exp_log hδ)

/-- Specialization of `gros_concentration_unbalanced` to `K = Nat.ceil (8 * Real.log (δ⁻¹))` for
`δ ∈ Set.Ioo 0 1`. -/
theorem gros_concentration_unbalanced_ceil [IsProbabilityMeasure P]
    {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    {μ_grp : Fin (Nat.ceil (8 * Real.log (δ⁻¹))) → Ω → M}
    {μ : M} {μ_star : Ω → M}
    (hmin : ∀ ω,
      let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) :=
        ⟨(Nat.ceil_pos.mpr
          (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))).ne'⟩
      IsGrosMinimizer (fun j ↦ μ_grp j ω) (μ_star ω))
    (hIndep : iIndepFun μ_grp P)
    (hMeas : ∀ j, AEMeasurable (μ_grp j) P)
    (hInt : ∀ j, Integrable (fun ω ↦ dist (μ_grp j ω) μ ^ 2) P) :
    let hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
      Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
    P.real {ω |
      4 * Real.sqrt ((@Finset.univ (Fin (Nat.ceil (8 * Real.log (δ⁻¹)))) _).sup'
        ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩
        fun j ↦ ∫ ω', dist (μ_grp j ω') μ ^ 2 ∂P) < dist (μ_star ω) μ} ≤ δ := by
  have hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
    Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
  let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) := ⟨hK_pos.ne'⟩
  exact gros_concentration_unbalanced hmin hIndep hMeas hInt hδ.1 (Nat.le_ceil _)

/-- **Balanced sub-Gaussian concentration for i.i.d. group estimators**. -/
theorem gros_concentration_iid_estimators [IsProbabilityMeasure P]
    {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {K : ℕ} [NeZero K] {μ_grp : Fin K → Ω → M} {μ : M} {μ_star : Ω → M} {δ : ℝ}
    (j₀ : Fin K)
    (hmin : ∀ ω, IsGrosMinimizer (fun j ↦ μ_grp j ω) (μ_star ω))
    (hIndep : iIndepFun μ_grp P)
    (hIdent : ∀ j, IdentDistrib (μ_grp j) (μ_grp j₀) P P)
    (hInt₀ : Integrable (fun ω ↦ dist (μ_grp j₀ ω) μ ^ 2) P)
    (hδ : 0 < δ) (hK : 8 * Real.log (δ⁻¹) ≤ (K : ℝ)) :
    P.real {ω | 4 * Real.sqrt (∫ ω', dist (μ_grp j₀ ω') μ ^ 2 ∂P) < dist (μ_star ω) μ} ≤ δ := by
  have hphi_meas : Measurable (fun x : M ↦ dist x μ ^ 2) :=
    ((continuous_id.dist continuous_const).pow 2).measurable
  have hIdent_sq : ∀ j,
      IdentDistrib (fun ω ↦ dist (μ_grp j ω) μ ^ 2) (fun ω ↦ dist (μ_grp j₀ ω) μ ^ 2) P P :=
    fun j ↦ (hIdent j).comp hphi_meas
  have hInt : ∀ j, Integrable (fun ω ↦ dist (μ_grp j ω) μ ^ 2) P :=
    fun j ↦ (hIdent_sq j).symm.integrable_snd hInt₀
  have hMeas : ∀ j, AEMeasurable (μ_grp j) P := fun j ↦ (hIdent j).aemeasurable_fst
  have hsup_eq :
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∫ ω', dist (μ_grp j ω') μ ^ 2 ∂P) =
        ∫ ω', dist (μ_grp j₀ ω') μ ^ 2 ∂P := by
    refine le_antisymm ?_
      (Finset.le_sup' (fun j ↦ ∫ ω', dist (μ_grp j ω') μ ^ 2 ∂P) (Finset.mem_univ j₀))
    rw [Finset.sup'_le_iff]
    exact fun j _ ↦ (hIdent_sq j).integral_eq.le
  rw [← hsup_eq]
  exact gros_concentration_unbalanced hmin hIndep hMeas hInt hδ hK

/-- Mutual independence of the `K` disjoint block tuples extracted from an independent sample. -/
theorem iIndepFun_sampleBlock [IsProbabilityMeasure P]
    {𝒳 : Type*} [MeasurableSpace 𝒳] {K ℓ : ℕ}
    {X : Fin (K * ℓ) → Ω → 𝒳}
    (hIndep : iIndepFun X P) (hMeas : ∀ i, AEMeasurable (X i) P) :
    iIndepFun (fun (j : Fin K) ω ↦ sampleBlock (fun i ↦ X i ω) j) P := by
  have hreidx : iIndepFun (fun (p : Fin K × Fin ℓ) ω ↦ X (finProdFinEquiv p) ω) P :=
    hIndep.precomp finProdFinEquiv.injective
  have hm_reidx : ∀ p : Fin K × Fin ℓ, AEMeasurable (X (finProdFinEquiv p)) P :=
    fun p ↦ hMeas (finProdFinEquiv p)
  have hmap_prod :
      P.map (fun ω (p : Fin K × Fin ℓ) ↦ X (finProdFinEquiv p) ω) =
        Measure.infinitePi (fun p : Fin K × Fin ℓ ↦ P.map (X (finProdFinEquiv p))) :=
    hreidx.map_fun_eq_infinitePi_map₀' hm_reidx
  have hm_blocks : ∀ j : Fin K, AEMeasurable (fun ω ↦ sampleBlock (fun i ↦ X i ω) j) P :=
    fun j ↦ aemeasurable_pi_iff.mpr fun r ↦ hMeas (finProdFinEquiv (j, r))
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' hm_blocks]
  have hcurry_comp :
      (fun ω (j : Fin K) ↦ sampleBlock (fun i ↦ X i ω) j) =
        (MeasurableEquiv.curry (Fin K) (Fin ℓ) 𝒳) ∘
          (fun ω (p : Fin K × Fin ℓ) ↦ X (finProdFinEquiv p) ω) := by
    ext ω j r; rfl
  have hm_curry : Measurable (MeasurableEquiv.curry (Fin K) (Fin ℓ) 𝒳) := by fun_prop
  rw [hcurry_comp, ← AEMeasurable.map_map_of_aemeasurable hm_curry.aemeasurable
      (aemeasurable_pi_iff.mpr hm_reidx),
    hmap_prod, Measure.infinitePi_map_curry (fun j r ↦ P.map (X (finProdFinEquiv (j, r))))]
  congr 1; ext j : 1
  have hindep_j : iIndepFun (fun (r : Fin ℓ) ω ↦ X (finProdFinEquiv (j, r)) ω) P :=
    hIndep.precomp (fun r₁ r₂ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2)
  rw [← hindep_j.map_fun_eq_infinitePi_map₀' (fun r ↦ hMeas (finProdFinEquiv (j, r)))]
  rfl

/-- Identical distribution of the `K` disjoint block tuples extracted from an i.i.d. sample. -/
theorem identDistrib_sampleBlock
    {𝒳 : Type*} [MeasurableSpace 𝒳] {K ℓ : ℕ}
    {X : Fin (K * ℓ) → Ω → 𝒳}
    (hIndep : iIndepFun X P)
    (hIdent : ∀ i i', IdentDistrib (X i) (X i') P P)
    (hMeas : ∀ i, AEMeasurable (X i) P) (j₁ j₂ : Fin K) :
    IdentDistrib
      (fun ω ↦ sampleBlock (fun i ↦ X i ω) j₁)
      (fun ω ↦ sampleBlock (fun i ↦ X i ω) j₂) P P := by
  have hm₁ : AEMeasurable (fun ω ↦ sampleBlock (fun i ↦ X i ω) j₁) P :=
    aemeasurable_pi_iff.mpr fun r ↦ hMeas (finProdFinEquiv (j₁, r))
  have hm₂ : AEMeasurable (fun ω ↦ sampleBlock (fun i ↦ X i ω) j₂) P :=
    aemeasurable_pi_iff.mpr fun r ↦ hMeas (finProdFinEquiv (j₂, r))
  refine ⟨hm₁, hm₂, ?_⟩
  have hind₁ : iIndepFun (fun (r : Fin ℓ) ω ↦ X (finProdFinEquiv (j₁, r)) ω) P :=
    hIndep.precomp (fun r₁ r₂ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2)
  have hind₂ : iIndepFun (fun (r : Fin ℓ) ω ↦ X (finProdFinEquiv (j₂, r)) ω) P :=
    hIndep.precomp (fun r₁ r₂ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2)
  change P.map (fun ω (r : Fin ℓ) ↦ X (finProdFinEquiv (j₁, r)) ω) =
    P.map (fun ω (r : Fin ℓ) ↦ X (finProdFinEquiv (j₂, r)) ω)
  rw [hind₁.map_fun_eq_pi_map (fun r ↦ hMeas (finProdFinEquiv (j₁, r))),
    hind₂.map_fun_eq_pi_map (fun r ↦ hMeas (finProdFinEquiv (j₂, r)))]
  congr 1; ext r : 1
  exact (hIdent (finProdFinEquiv (j₁, r)) (finProdFinEquiv (j₂, r))).map_eq

/-- Mutual independence of the `K` block estimators `ω ↦ est (sampleBlock (X · ω) j)`. -/
theorem iIndepFun_blockEstimator [IsProbabilityMeasure P]
    {𝒳 M : Type*} [MeasurableSpace 𝒳] [MeasurableSpace M] {K ℓ : ℕ}
    {X : Fin (K * ℓ) → Ω → 𝒳} {est : (Fin ℓ → 𝒳) → M}
    (hIndep : iIndepFun X P) (hMeas : ∀ i, AEMeasurable (X i) P) (hest : Measurable est) :
    iIndepFun (fun (j : Fin K) ω ↦ est (sampleBlock (fun i ↦ X i ω) j)) P :=
  (iIndepFun_sampleBlock hIndep hMeas).comp (fun _ ↦ est) (fun _ ↦ hest)

/-- Identical distribution of the `K` block estimators on an i.i.d. sample. -/
theorem identDistrib_blockEstimator
    {𝒳 M : Type*} [MeasurableSpace 𝒳] [MeasurableSpace M] {K ℓ : ℕ}
    {X : Fin (K * ℓ) → Ω → 𝒳} {est : (Fin ℓ → 𝒳) → M}
    (hIndep : iIndepFun X P)
    (hIdent : ∀ i i', IdentDistrib (X i) (X i') P P)
    (hMeas : ∀ i, AEMeasurable (X i) P) (hest : Measurable est) (j₁ j₂ : Fin K) :
    IdentDistrib
      (fun ω ↦ est (sampleBlock (fun i ↦ X i ω) j₁))
      (fun ω ↦ est (sampleBlock (fun i ↦ X i ω) j₂)) P P :=
  (identDistrib_sampleBlock hIndep hIdent hMeas j₁ j₂).comp hest

/-- **Main theoretical sub-Gaussian concentration bound for GROS on an i.i.d. sample split
(`(concentration)`)**. -/
theorem gros_concentration_theoretical [IsProbabilityMeasure P]
    {𝒳 M : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M]
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {ℓ : ℕ}
    {X : Fin (Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ) → Ω → 𝒳}
    {est : (Fin ℓ → 𝒳) → M} {μ : M} {μ_star : Ω → M}
    (hIndep : iIndepFun X P)
    (hIdent : ∀ i i', IdentDistrib (X i) (X i') P P)
    (hMeas : ∀ i, AEMeasurable (X i) P)
    (hest : Measurable est)
    (hInt₀ : Integrable (fun ω ↦
      dist (est (sampleBlock (fun i ↦ X i ω)
        ⟨0, Nat.ceil_pos.mpr
          (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))⟩)) μ ^ 2) P)
    (hmin : ∀ ω,
      let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) :=
        ⟨(Nat.ceil_pos.mpr
          (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))).ne'⟩
      IsGrosMinimizer (fun j ↦ est (sampleBlock (fun i ↦ X i ω) j)) (μ_star ω)) :
    let hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
      Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
    P.real {ω |
      4 * Real.sqrt (∫ ω',
        dist (est (sampleBlock (fun i ↦ X i ω') ⟨0, hK_pos⟩)) μ ^ 2 ∂P) <
        dist (μ_star ω) μ} ≤ δ := by
  have hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
    Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
  let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) := ⟨hK_pos.ne'⟩
  let j₀ : Fin (Nat.ceil (8 * Real.log (δ⁻¹))) := ⟨0, hK_pos⟩
  exact gros_concentration_iid_estimators j₀ hmin
    (iIndepFun_blockEstimator hIndep hMeas hest)
    (fun j ↦ identDistrib_blockEstimator hIndep hIdent hMeas hest j j₀)
    hInt₀ hδ.1 (Nat.le_ceil _)

/-- **Concrete non-degenerate intended-domain witness**: fair Bernoulli product measure on
`Fin (K * 2) → ℕ` with `δ = 1 / 2`, `est = ProbabilityTheory.sampleMean`, and `μ = 1 / 2`. -/
theorem exists_nontrivial_gros_concentration_witness :
    let δ : ℝ := 1 / 2
    let K : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let P : Measure (Fin (K * 2) → ℕ) :=
      Measure.pi fun _ : Fin (K * 2) ↦ Ber((1 : ℕ), 0, p)
    let X : Fin (K * 2) → (Fin (K * 2) → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
    let hK_pos : 0 < K :=
      Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < (1 / 2)⁻¹)))
    let _ : NeZero K := ⟨hK_pos.ne'⟩
    let μ_star : (Fin (K * 2) → ℕ) → ℝ := fun ω ↦
      blockPartitionEstimator ProbabilityTheory.sampleMean (fun i ↦ X i ω)
    Nontrivial (Fin (K * 2) → ℕ) ∧
      δ ∈ Set.Ioo 0 1 ∧
      IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ i i', IdentDistrib (X i) (X i') P P) ∧
      Integrable (fun ω ↦
        dist (ProbabilityTheory.sampleMean
          (sampleBlock (fun i ↦ X i ω) ⟨0, hK_pos⟩)) (1 / 2 : ℝ) ^ 2) P ∧
      (∀ ω, IsGrosMinimizer
        (fun j ↦ ProbabilityTheory.sampleMean (sampleBlock (fun i ↦ X i ω) j))
        (μ_star ω)) ∧
      P.real {ω |
        4 * Real.sqrt (∫ ω',
          dist (ProbabilityTheory.sampleMean
            (sampleBlock (fun i ↦ X i ω') ⟨0, hK_pos⟩)) (1 / 2 : ℝ) ^ 2 ∂P) <
          dist (μ_star ω) (1 / 2 : ℝ)} ≤ δ := by
  let δ : ℝ := 1 / 2
  have hδ : δ ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  let K : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
  have hK_pos : 0 < K :=
    Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < δ⁻¹)))
  let _ : NeZero K := ⟨hK_pos.ne'⟩
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure (Fin (K * 2) → ℕ) :=
    Measure.pi fun _ : Fin (K * 2) ↦ Ber((1 : ℕ), 0, p)
  have : IsProbabilityMeasure P := inferInstance
  let X : Fin (K * 2) → (Fin (K * 2) → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
  have hindep_nat : iIndepFun (fun (i : Fin (K * 2)) (ω : Fin (K * 2) → ℕ) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hindep : iIndepFun X P :=
    hindep_nat.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hlaw_nat : ∀ i : Fin (K * 2), HasLaw (fun ω : Fin (K * 2) → ℕ ↦ ω i) Ber((1 : ℕ), 0, p) P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin (K * 2) ↦ Ber((1 : ℕ), 0, p)) i).hasLaw
  have hident : ∀ i i' : Fin (K * 2), IdentDistrib (X i) (X i') P P := fun i i' ↦
    ((hlaw_nat i).identDistrib (hlaw_nat i')).comp (Measurable.of_discrete : Measurable Nat.cast)
  have hmeas : ∀ i : Fin (K * 2), AEMeasurable (X i) P := fun i ↦
    (Measurable.of_discrete.comp (measurable_pi_apply i)).aemeasurable
  have hest : Measurable (ProbabilityTheory.sampleMean : (Fin 2 → ℝ) → ℝ) := by
    have hrepr : (ProbabilityTheory.sampleMean : (Fin 2 → ℝ) → ℝ) =
        fun z ↦ (∑ r : Fin 2, z r) / (2 : ℝ) := by
      ext z; simp [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
    rw [hrepr]
    exact (Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r).div_const (2 : ℝ)
  have hae_01 : ∀ i : Fin (K * 2), ∀ᵐ ω ∂P, ω i = 0 ∨ ω i = 1 := fun i ↦ by
    rw [(hlaw_nat i).ae_iff (Measurable.of_discrete : Measurable fun n : ℕ ↦ n = 0 ∨ n = 1),
      ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem (x := (1 : ℕ)) (y := (0 : ℕ)) p
      MeasurableSet.of_discrete (by simp) (by simp)
  let i₀ : Fin (K * 2) := finProdFinEquiv (⟨0, hK_pos⟩, (0 : Fin 2))
  let i₁ : Fin (K * 2) := finProdFinEquiv (⟨0, hK_pos⟩, (1 : Fin 2))
  have hInt₀ : Integrable (fun ω ↦
      dist (ProbabilityTheory.sampleMean
        (sampleBlock (fun i ↦ X i ω) ⟨0, hK_pos⟩)) (1 / 2 : ℝ) ^ 2) P := by
    have hf_meas : AEStronglyMeasurable (fun ω ↦
        dist (ProbabilityTheory.sampleMean
          (sampleBlock (fun i ↦ X i ω) ⟨0, hK_pos⟩)) (1 / 2 : ℝ) ^ 2) P := by
      have hb_meas : Measurable (fun ω : Fin (K * 2) → ℕ ↦
          sampleBlock (fun i ↦ X i ω) ⟨0, hK_pos⟩) :=
        measurable_pi_iff.mpr fun r ↦
          (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
            (measurable_pi_apply (finProdFinEquiv (⟨0, hK_pos⟩, r)))
      exact (((continuous_id.dist continuous_const).pow 2).measurable.comp
        (hest.comp hb_meas)).aestronglyMeasurable
    refine Integrable.of_bound hf_meas 1 ?_
    filter_upwards [hae_01 i₀, hae_01 i₁] with ω h0 h1
    have hmean_val : ProbabilityTheory.sampleMean (sampleBlock (fun i ↦ X i ω) ⟨0, hK_pos⟩) =
        ((ω i₀ : ℝ) + (ω i₁ : ℝ)) / 2 := by
      rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, Fin.sum_univ_two]; rfl
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.dist_eq, hmean_val]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [h0, h1] <;> norm_num
  let μ_star : (Fin (K * 2) → ℕ) → ℝ := fun ω ↦
    blockPartitionEstimator ProbabilityTheory.sampleMean (fun i ↦ X i ω)
  have hmin : ∀ ω, IsGrosMinimizer
      (fun j ↦ ProbabilityTheory.sampleMean (sampleBlock (fun i ↦ X i ω) j)) (μ_star ω) :=
    fun ω ↦ isGrosMinimizer_grosEstimator _
  have hconc := gros_concentration_theoretical hδ hindep hident hmeas hest hInt₀ hmin
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by
      have := congrFun h ⟨0, Nat.mul_pos hK_pos (by decide)⟩; simp at this⟩,
    hδ, inferInstance, hindep, hident, hInt₀, hmin, hconc⟩

end Concentration

end Papers.arxiv_2402_15442
