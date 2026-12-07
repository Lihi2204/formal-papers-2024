module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v4),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00140.TwoGroupCounterexampleBase

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Boundary Non-Interiority Counterexample for Optimal-Transport Asymptotic Normality

This module constructs a genuine-carrier counterexample demonstrating that parameter interiority
`θ₀ ∈ interior Θ` is necessary for the root-`n` asymptotic normality of optimal-transport
estimators in `\label{prop:ot_asympt_norm}` of Polina Arsenteva, Mohamed Amine Benadjaoud, and
Hervé Cardot, *"Bootstrap inference for linear regression between variables that are never jointly
observed: application in in vivo experiments"*, `arXiv:2403.00140v4`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00140.exists_ot_asympt_norm_boundary_counterexample`: when the true
  parameter `(β, Var[ε; P])` lies on the boundary of a compact feasible set `Θ`, no measurable
  `IsOtEstimator` sequence converges at rate `√n` to a multivariate Gaussian distribution.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v4`).

- `\label{prop:ot_asympt_norm}` (`Vivo_LR_11-24.tex:272-281, 662`):
  `exists_ot_asympt_norm_boundary_counterexample`.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section OTBoundaryCounterexample

private noncomputable def eps4aMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 4 : ℝ≥0) • Measure.dirac (√2) +
    (1 / 4 : ℝ≥0) • Measure.dirac (-√2)

private lemma eps4aMeasure_def : eps4aMeasure =
    (1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 4 : ℝ≥0) • Measure.dirac (√2) +
      (1 / 4 : ℝ≥0) • Measure.dirac (-√2) := by rfl

private instance instIsProbabilityMeasureEps4aMeasure : IsProbabilityMeasure eps4aMeasure := by
  refine ⟨?_⟩; rw [eps4aMeasure_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one, ENNReal.smul_def]
  have h : ((1 / 2 : ℝ≥0) + (1 / 4 : ℝ≥0) + (1 / 4 : ℝ≥0) : ℝ≥0) = 1 := by norm_num
  simpa only [← ENNReal.coe_add, h] using ENNReal.coe_one

private lemma integrable_eps4a {f : ℝ → ℝ} (hf : StronglyMeasurable f) :
    Integrable f eps4aMeasure := by
  rw [eps4aMeasure_def]
  exact (((integrable_dirac' hf (by simp)).smul_measure ENNReal.coe_ne_top).add_measure
    ((integrable_dirac' hf (by simp)).smul_measure ENNReal.coe_ne_top)).add_measure
    ((integrable_dirac' hf (by simp)).smul_measure ENNReal.coe_ne_top)

private lemma integral_eps4a {f : ℝ → ℝ} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂eps4aMeasure =
      (1 / 2 : ℝ) * f 0 + (1 / 4 : ℝ) * f (√2) + (1 / 4 : ℝ) * f (-√2) := by
  have hi (c : ℝ≥0) (a : ℝ) : Integrable f (c • Measure.dirac a) :=
    (integrable_dirac' hf (by simp)).smul_measure ENNReal.coe_ne_top
  rw [eps4aMeasure_def, integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp only [ENNReal.smul_def, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  rw [integral_dirac' _ _ hf, integral_dirac' _ _ hf, integral_dirac' _ _ hf]; norm_num

private lemma memLp_id_eps4a (p : ℝ≥0∞) : MemLp (id : ℝ → ℝ) p eps4aMeasure := by
  refine MemLp.of_bound aestronglyMeasurable_id (√2) ?_
  rw [ae_iff, eps4aMeasure_def]
  have hs (a : ℝ) (ha : ‖a‖ ≤ √2) : Measure.dirac a {x : ℝ | ¬ ‖id x‖ ≤ √2} = 0 := by
    change Measure.dirac a ({x : ℝ | ‖x‖ ≤ √2}ᶜ) = 0
    rw [Measure.dirac_apply' _ (measurableSet_le measurable_norm measurable_const).compl]
    simpa [Real.norm_eq_abs] using ha
  have h0 : ‖(0 : ℝ)‖ ≤ √2 := by norm_num
  have hsq : ‖√2‖ ≤ √2 := by rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have hnsq : ‖-√2‖ ≤ √2 := by rwa [norm_neg]
  rw [show {a : ℝ | ¬ ‖id a‖ ≤ √2} = {x : ℝ | ¬ ‖id x‖ ≤ √2} from rfl]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply]
  rw [hs 0 h0, hs (√2) hsq, hs (-√2) hnsq]; simp

private lemma var_id_eps4a : Var[id; eps4aMeasure] = 1 := by
  rw [variance_eq_sub (memLp_id_eps4a 2)]
  change ∫ x, x ^ 2 ∂eps4aMeasure - (∫ x, x ∂eps4aMeasure) ^ 2 = 1
  have h1 := integral_eps4a measurable_id.stronglyMeasurable
  have h2 := integral_eps4a (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  dsimp only [id] at h1; simp only [zero_pow two_ne_zero, mul_zero, zero_add, neg_sq] at h2
  rw [h1, h2]; norm_num

private lemma var_sq_eps4a : Var[fun x : ℝ ↦ x ^ 2; eps4aMeasure] = 1 := by
  have hLp : MemLp (fun x : ℝ ↦ x ^ 2) 2 eps4aMeasure :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (integrable_eps4a (f := fun x : ℝ ↦ (x ^ 2) ^ 2) (by fun_prop))
  rw [variance_eq_sub hLp]
  change ∫ x, (x ^ 2) ^ 2 ∂eps4aMeasure - (∫ x, x ^ 2 ∂eps4aMeasure) ^ 2 = 1
  have h2 := integral_eps4a (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  have h4 := integral_eps4a (f := fun x : ℝ ↦ (x ^ 2) ^ 2) (by fun_prop)
  simp only [zero_pow two_ne_zero, mul_zero, zero_add, neg_sq] at h2 h4
  have hs4 : (√2 ^ 2) ^ 2 = (4 : ℝ) := by rw [Real.sq_sqrt zero_le_two]; norm_num
  rw [h2, h4, hs4]; norm_num

private noncomputable def otBdryG (μX : Fin 2 → ℝ)
    (p : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 0) ⊕ (Σ _ : Fin 2, Fin 2)) ×
      ((Fin 2 → ℝ) × (Fin 2 → ℝ))) : ℝ :=
  let r (k : Fin 2) := (p.1 (Sum.inr ⟨k, 1⟩) - p.1 (Sum.inr ⟨k, 0⟩) * (p.2.1 k - μX k)) /
    (max 0 (p.2.2 k) + 1)
  ((max 0 (p.2.2 0) + max 0 (p.2.2 1)) / 2 + 1) * (r 0 + r 1) / 2

private lemma continuous_otBdryG (μX : Fin 2 → ℝ) : Continuous (otBdryG μX) := by
  let ι := (Σ _ : Fin 2, Fin 0) ⊕ (Σ _ : Fin 2, Fin 2)
  let P2 := EuclideanSpace ℝ ι × ((Fin 2 → ℝ) × (Fin 2 → ℝ))
  have hden (k : Fin 2) : Continuous (fun p : P2 ↦ max 0 (p.2.2 k) + 1) :=
    (continuous_const.max ((continuous_apply k).comp (continuous_snd.comp continuous_snd))).add
      continuous_const
  have hc (k j : Fin 2) : Continuous (fun p : P2 ↦ p.1 (Sum.inr ⟨k, j⟩)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr ⟨k, j⟩ : ι)).continuous.comp continuous_fst
  have hm (k : Fin 2) : Continuous (fun p : P2 ↦ p.2.1 k - μX k) :=
    ((continuous_apply k).comp (continuous_fst.comp continuous_snd)).sub continuous_const
  have hr (k : Fin 2) : Continuous (fun p : P2 ↦
      (p.1 (Sum.inr ⟨k, 1⟩) - p.1 (Sum.inr ⟨k, 0⟩) * (p.2.1 k - μX k)) /
        (max 0 (p.2.2 k) + 1)) :=
    ((hc k 1).sub ((hc k 0).mul (hm k))).div (hden k) fun _ ↦ by positivity
  exact (((((continuous_const.max ((continuous_apply 0).comp (continuous_snd.comp
    continuous_snd))).add (continuous_const.max ((continuous_apply 1).comp
    (continuous_snd.comp continuous_snd)))).div_const 2).add continuous_const).mul
    ((hr 0).add (hr 1))).div_const 2

private lemma otBdryG_eq (μX : Fin 2 → ℝ) (n : ℕ) (yS : (k : Fin 2) → Fin (n + 1) → ℝ) :
    otBdryG μX
        (WithLp.toLp 2 (Sum.elim (fun _ : Σ _ : Fin 2, Fin 0 ↦ (0 : ℝ))
          fun q : Σ _ : Fin 2, Fin 2 ↦
          √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦
            WithLp.toLp 2 ![yS q.1 i - μX q.1, (yS q.1 i - μX q.1) ^ 2]) q.2 -
            (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) q.2)),
          (sampleGroupMeanY yS, sampleGroupStdY yS)) =
      √((n : ℝ) + 1) * (((sampleGroupStdY yS 0 + sampleGroupStdY yS 1) / 2) ^ 2 - 1) := by
  have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hd_eq (k : Fin 2) :
      √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦
          WithLp.toLp 2 ![yS k i - μX k, (yS k i - μX k) ^ 2]) 1 - 1) -
        √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦
          WithLp.toLp 2 ![yS k i - μX k, (yS k i - μX k) ^ 2]) 0 - 0) *
          (sampleGroupMeanY yS k - μX k) =
      √((n : ℝ) + 1) * (sampleGroupStdY yS k ^ 2 - 1) := by
    have hvar_sq : sampleGroupStdY yS k ^ 2 = sampleGroupVarY yS k := by
      rw [sampleGroupStdY_apply, Real.sq_sqrt (sampleGroupVarY_nonneg _ _)]
    have hmean_sum : ∑ i : Fin (n + 1), yS k i = ((n : ℝ) + 1) * sampleGroupMeanY yS k := by
      rw [sampleGroupMeanY_apply]; push_cast; field_simp [hn0]
    have hsum_c : ∑ i : Fin (n + 1), (yS k i - sampleGroupMeanY yS k) = 0 := by
      rw [Finset.sum_sub_distrib, hmean_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; push_cast; ring
    have hdiff_sq : ∑ i : Fin (n + 1), (yS k i - μX k) ^ 2 =
        ∑ i : Fin (n + 1), (yS k i - sampleGroupMeanY yS k) ^ 2 +
        ((n : ℝ) + 1) * (sampleGroupMeanY yS k - μX k) ^ 2 := by
      calc ∑ i : Fin (n + 1), (yS k i - μX k) ^ 2
          = ∑ i : Fin (n + 1), ((yS k i - sampleGroupMeanY yS k) ^ 2 +
              2 * (sampleGroupMeanY yS k - μX k) * (yS k i - sampleGroupMeanY yS k) +
              (sampleGroupMeanY yS k - μX k) ^ 2) := Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_c,
              mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; push_cast; ring
    have he0 : TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦
        WithLp.toLp 2 ![yS k i - μX k, (yS k i - μX k) ^ 2]) 0 = sampleGroupMeanY yS k - μX k := by
      rw [finiteMean_apply, Fintype.card_fin]
      simp only [Matrix.cons_val_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hmean_sum]
      push_cast; field_simp [hn0]
    have he1 : TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦
        WithLp.toLp 2 ![yS k i - μX k, (yS k i - μX k) ^ 2]) 1 =
        ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), (yS k i - μX k) ^ 2 := by
      rw [finiteMean_apply, Fintype.card_fin]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast; rfl
    rw [hvar_sq, sampleGroupVarY_eq_sq_sub, he0, he1, hdiff_sq]; push_cast; field_simp [hn0]; ring
  have hnn (k : Fin 2) : 0 ≤ sampleGroupStdY yS k := by rw [sampleGroupStdY_apply]; positivity
  have hmax (k : Fin 2) : max 0 (sampleGroupStdY yS k) = sampleGroupStdY yS k :=
    max_eq_right (hnn k)
  have hr (k : Fin 2) : (sampleGroupStdY yS k ^ 2 - 1) / (sampleGroupStdY yS k + 1) =
      sampleGroupStdY yS k - 1 := by
    have hpos : sampleGroupStdY yS k + 1 ≠ 0 := by linarith [hnn k]
    field_simp [hpos]; ring
  simp only [otBdryG, Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue]
  rw [hmax 0, hmax 1, hd_eq 0, hd_eq 1, mul_div_assoc (√_), mul_div_assoc (√_), hr 0, hr 1]; ring

private lemma tendsto_probMeasure_of_hasLaw {Ωs Ω' E : Type*} [MeasurableSpace Ωs]
    [MeasurableSpace Ω'] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ps : Measure Ωs} {P' : Measure Ω'} [IsProbabilityMeasure Ps] [IsProbabilityMeasure P']
    {X : ℕ → Ωs → E} {Z : Ω' → E} {μ : Measure E} [IsProbabilityMeasure μ]
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ Ps) P') (hZ : HasLaw Z μ P') :
    Tendsto (fun n ↦ @Measure.toProbabilityMeasure E _ (Ps.map (X n))
      ((Measure.isProbabilityMeasure_map_iff (hX.forall_aemeasurable n)).mpr inferInstance))
      atTop (𝓝 μ.toProbabilityMeasure) := by
  have heq : (P'.map Z).toProbabilityMeasure = μ.toProbabilityMeasure := Subtype.ext hZ.map_eq
  exact heq ▸ hX.tendsto

private noncomputable def otBdryFY (μX : Fin 2 → ℝ) (k : Fin 2) (y : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![y - μX k, (y - μX k) ^ 2]

private lemma measurable_otBdryFY (μX : Fin 2 → ℝ) (k : Fin 2) : Measurable (otBdryFY μX k) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ by
    fin_cases i <;> fun_prop)

private lemma otBdryFY_memLp (k : Fin 2) :
    MemLp (fun ω ↦ otBdryFY ![0, 1] k (twoGroupY ![0, 1] 0 1 ω)) 2
      ((twoGroupMeasure (Measure.dirac 0) eps4aMeasure)[|twoGroupG ⁻¹' {k}]) := by
  let P := twoGroupMeasure (Measure.dirac 0) eps4aMeasure
  have hε_mean : ∫ x : ℝ, x ∂eps4aMeasure = 0 := by
    have h := integral_eps4a measurable_id.stronglyMeasurable
    dsimp only [id] at h; rw [h]; norm_num
  obtain ⟨hmodel, hX4, _, _, _, _, _, _, _⟩ := twoGroup_dirac_setup ![0, 1] (by simp)
    0 1 (by norm_num) (memLp_id_eps4a 4) hε_mean
  have hmY := measurable_twoGroupY ![0, 1] 0 1
  have hprob := isProbabilityMeasure_cond_group hmodel k
  have h1 : MemLp (fun ω ↦ twoGroupY ![0, 1] 0 1 ω - ![0, 1] k) 2 (P[|twoGroupG ⁻¹' {k}]) :=
    (memLp_Y_cond hmodel (hX4.mono_exponent (by norm_num)) k).sub (memLp_const _)
  have h2 : MemLp (fun ω ↦ (twoGroupY ![0, 1] 0 1 ω - ![0, 1] k) ^ 2) 2
      (P[|twoGroupG ⁻¹' {k}]) := by
    rw [memLp_two_iff_integrable_sq ((hmY.sub_const _).pow_const 2).aestronglyMeasurable]
    change Integrable ((fun y : ℝ ↦ ((y - ![0, 1] k) ^ 2) ^ 2) ∘ twoGroupY ![0, 1] 0 1)
      (P[|twoGroupG ⁻¹' {k}])
    rw [← integrable_map_measure (by fun_prop) hmY.aemeasurable,
      twoGroup_cond_map_Y_dirac_zero (Pε := eps4aMeasure) ![0, 1] 0 1 k,
      integrable_map_measure (by fun_prop) (by fun_prop)]
    have hfn : ((fun y : ℝ ↦ ((y - ![0, 1] k) ^ 2) ^ 2) ∘ fun e ↦ (0 + 1 * ![0, 1] k) + e) =
        fun x : ℝ ↦ (x ^ 2) ^ 2 := funext fun e ↦ by simp
    rw [hfn]; exact integrable_eps4a (f := fun x : ℝ ↦ (x ^ 2) ^ 2) (by fun_prop)
  let e0 := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  let e1 := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have heq : (fun ω ↦ otBdryFY ![0, 1] k (twoGroupY ![0, 1] 0 1 ω)) =
      fun ω ↦ e0 (twoGroupY ![0, 1] 0 1 ω - ![0, 1] k) +
        e1 ((twoGroupY ![0, 1] 0 1 ω - ![0, 1] k) ^ 2) := by
    ext ω i; fin_cases i <;> simp [otBdryFY, e0, e1]
  rw [heq]; exact (e0.comp_memLp' h1).add (e1.comp_memLp' h2)

private noncomputable def otBdryCovY (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.covMatrix (((twoGroupMeasure (Measure.dirac 0) eps4aMeasure)[|twoGroupG ⁻¹' {k}]).map
    fun ω ↦ otBdryFY ![0, 1] k (twoGroupY ![0, 1] 0 1 ω))

private noncomputable def otBdryS :
    Matrix ((Σ _ : Fin 2, Fin 0) ⊕ (Σ _ : Fin 2, Fin 2))
      ((Σ _ : Fin 2, Fin 0) ⊕ (Σ _ : Fin 2, Fin 2)) ℝ :=
  Matrix.fromBlocks 0 0 0 (Matrix.blockDiagonal' otBdryCovY)

private lemma otBdry_covY_11 (k : Fin 2) : otBdryCovY k 1 1 = 1 := by
  let P := twoGroupMeasure (Measure.dirac 0) eps4aMeasure
  have hε_mean : ∫ x : ℝ, x ∂eps4aMeasure = 0 := by
    have h := integral_eps4a measurable_id.stronglyMeasurable
    dsimp only [id] at h; rw [h]; norm_num
  obtain ⟨hmodel, _, _, _, _, _, _, _, _⟩ := twoGroup_dirac_setup ![0, 1] (by simp)
    0 1 (by norm_num) (memLp_id_eps4a 4) hε_mean
  have := isProbabilityMeasure_cond_group hmodel k
  have hmY := measurable_twoGroupY ![0, 1] 0 1
  have hfY_m : Measurable (fun ω ↦ otBdryFY ![0, 1] k (twoGroupY ![0, 1] 0 1 ω)) :=
    (measurable_otBdryFY ![0, 1] k).comp hmY
  have hproj_m : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable
  rw [otBdryCovY, TauCeti.covMatrix_apply,
    covariance_map hproj_m.aestronglyMeasurable hproj_m.aestronglyMeasurable hfY_m.aemeasurable,
    covariance_self (hproj_m.comp hfY_m).aemeasurable]
  have hfm : Measurable (fun y : ℝ ↦ otBdryFY ![0, 1] k y 1) :=
    hproj_m.comp (measurable_otBdryFY ![0, 1] k)
  change Var[(fun y : ℝ ↦ otBdryFY ![0, 1] k y 1) ∘ twoGroupY ![0, 1] 0 1;
    P[|twoGroupG ⁻¹' {k}]] = 1
  rw [← variance_map hfm.aemeasurable hmY.aemeasurable,
    twoGroup_cond_map_Y_dirac_zero (Pε := eps4aMeasure) ![0, 1] 0 1 k,
    variance_map hfm.aemeasurable (by fun_prop)]
  have hfn : ((fun y : ℝ ↦ otBdryFY ![0, 1] k y 1) ∘ fun e ↦ (0 + 1 * ![0, 1] k) + e) =
      fun x : ℝ ↦ x ^ 2 := funext fun e ↦ by simp [otBdryFY]
  rw [hfn]; exact var_sq_eps4a

private lemma otBdryS_posSemidef : otBdryS.PosSemidef :=
  posSemidef_fromBlocks_zero Matrix.PosSemidef.zero
    (posSemidef_blockDiagonal' fun k ↦ posSemidef_covMatrix_map (otBdryFY_memLp k))

private lemma otBoundary_U_tendsto {Ωs : Type*} [MeasurableSpace Ωs] {Ps : Measure Ωs}
    [IsProbabilityMeasure Ps] {Xs : Fin 2 → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)}
    {Ys : Fin 2 → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample (twoGroupMeasure (Measure.dirac 0) eps4aMeasure) Ps
      (twoGroupX ![0, 1]) (twoGroupY ![0, 1] 0 1) twoGroupG Xs Ys) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) *
        (((sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω) 0 +
          sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω) 1) / 2) ^ 2 - 1))
      atTop (id : ℝ → ℝ) (fun _ ↦ Ps) (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  let P := twoGroupMeasure (Measure.dirac 0) eps4aMeasure
  let X := twoGroupX ![0, 1]; let Y := twoGroupY ![0, 1] 0 1
  have hε_mean : ∫ x : ℝ, x ∂eps4aMeasure = 0 := by
    have h := integral_eps4a measurable_id.stronglyMeasurable
    dsimp only [id] at h; rw [h]; norm_num
  obtain ⟨hmodel, hX4, _, _, _, _, hmeanY, _, _⟩ := twoGroup_dirac_setup ![0, 1] (by simp)
    0 1 (by norm_num) (memLp_id_eps4a 4) hε_mean
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  have hmY := measurable_twoGroupY ![0, 1] 0 1
  let fX : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) := fun _ _ ↦ 0
  have hfX_Lp (k : Fin 2) : MemLp (fun ω ↦ fX k (X ω)) 2 (P[|twoGroupG ⁻¹' {k}]) := by
    have := isProbabilityMeasure_cond_group hmodel k; exact memLp_const _
  have hblock0 : (Matrix.blockDiagonal' fun k : Fin 2 ↦
      TauCeti.covMatrix ((P[|twoGroupG ⁻¹' {k}]).map fun ω ↦ fX k (X ω))) = 0 := by
    ext ⟨_, i⟩ _; exact i.elim0
  have hS_eq : Matrix.fromBlocks
      (Matrix.blockDiagonal' fun k ↦ TauCeti.covMatrix ((P[|twoGroupG ⁻¹' {k}]).map
        fun ω ↦ fX k (X ω))) 0 0
      (Matrix.blockDiagonal' fun k ↦ TauCeti.covMatrix ((P[|twoGroupG ⁻¹' {k}]).map
        fun ω ↦ otBdryFY ![0, 1] k (Y ω))) = otBdryS := by
    rw [hblock0]; rfl
  have hclt := tendstoInDistribution_twoCohort_groupStat_multivariateGaussian
    (measurable_twoGroupX ![0, 1]) hmY hsamp (fun _ ↦ measurable_const)
    (measurable_otBdryFY ![0, 1]) hfX_Lp otBdryFY_memLp
    (⟨aemeasurable_id, by rw [Measure.map_id, hS_eq]⟩ :
      HasLaw id (Matrix.fromBlocks
        (Matrix.blockDiagonal' fun k ↦ TauCeti.covMatrix ((P[|twoGroupG ⁻¹' {k}]).map
          fun ω ↦ fX k (X ω))) 0 0
        (Matrix.blockDiagonal' fun k ↦ TauCeti.covMatrix ((P[|twoGroupG ⁻¹' {k}]).map
          fun ω ↦ otBdryFY ![0, 1] k (Y ω))) |> multivariateGaussian 0)
        (multivariateGaussian 0 otBdryS))
  let W : ℕ → Ωs → (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun n ω ↦
    (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω),
      sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω))
  let cW : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (condMeanY P Y twoGroupG, condStdY P Y twoGroupG)
  have hmin : Tendsto (fun n : ℕ ↦ minSampleSize (fun _ : Fin 2 ↦ n + 1) (fun _ ↦ n + 1))
      atTop atTop := by
    simp_rw [show ∀ n : ℕ, minSampleSize (fun _ : Fin 2 ↦ n + 1) (fun _ ↦ n + 1) = n + 1 from
      fun n ↦ by simp [minSampleSize_def]]
    exact tendsto_add_atTop_nat 1
  have hWc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ Ps.real {ω | ε ≤ dist (W n ω) cW}) atTop (𝓝 0) := by
    intro ε hε
    have hm1 := (tendstoInMeasure_sampleGroupMeanY hmodel (hX2.integrable one_le_two) hsamp hmin)
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    have hm2 := (tendstoInMeasure_sampleGroupStdY hmodel hX2 hsamp hmin)
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    have htr := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm1).add
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm2)
    rw [ENNReal.toReal_zero, zero_add] at htr
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) htr
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_union, Set.mem_ofPred_eq, edist_dist,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg]
    simpa only [Set.mem_ofPred_eq, Prod.dist_eq, le_max_iff] using hω
  have hs := isTwoCohortSample_def P Ps X Y twoGroupG Xs Ys ▸ hsamp
  have hU_clt0 := hclt.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (continuous_otBdryG ![0, 1]) (fun n ↦ ((measurable_sampleGroupMeanY_prefix hs.2.1 _).prodMk
      (measurable_sampleGroupStdY_prefix hs.2.1 _)).aemeasurable) hWc
  have hint_k (k : Fin 2) :
      ∫ ω', otBdryFY ![0, 1] k (Y ω') ∂(P[|twoGroupG ⁻¹' {k}]) = WithLp.toLp 2 ![0, 1] := by
    have := isProbabilityMeasure_cond_group hmodel k
    ext i; rw [eval_integral_piLp ((otBdryFY_memLp k).integrable one_le_two).eval_piLp i]
    have hm_i : Measurable fun y : ℝ ↦ otBdryFY ![0, 1] k y i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (measurable_otBdryFY ![0, 1] k)
    rw [show ∫ ω', otBdryFY ![0, 1] k (Y ω') i ∂(P[|twoGroupG ⁻¹' {k}]) =
        ∫ e, otBdryFY ![0, 1] k ((0 + 1 * ![0, 1] k) + e) i ∂eps4aMeasure from by
      change ∫ ω', (fun y ↦ otBdryFY ![0, 1] k y i) (Y ω') ∂(P[|twoGroupG ⁻¹' {k}]) = _
      rw [← integral_map hmY.aemeasurable hm_i.aestronglyMeasurable,
        twoGroup_cond_map_Y_dirac_zero (Pε := eps4aMeasure) ![0, 1] 0 1 k,
        integral_map (by fun_prop) hm_i.aestronglyMeasurable]]
    fin_cases i
    · have hfn : (fun e : ℝ ↦ otBdryFY ![0, 1] k ((0 + 1 * ![0, 1] k) + e) 0) = id :=
        funext fun e ↦ by simp [otBdryFY]
      have h0 := integral_eps4a measurable_id.stronglyMeasurable
      change ∫ e, otBdryFY ![0, 1] k ((0 + 1 * ![0, 1] k) + e) 0 ∂eps4aMeasure = 0
      rw [hfn, h0]; norm_num
    · have hfn : (fun e : ℝ ↦ otBdryFY ![0, 1] k ((0 + 1 * ![0, 1] k) + e) 1) =
          fun x : ℝ ↦ x ^ 2 := funext fun e ↦ by simp [otBdryFY]
      have h2 := integral_eps4a (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
      simp only [zero_pow two_ne_zero, mul_zero, zero_add, neg_sq] at h2
      change ∫ e, otBdryFY ![0, 1] k ((0 + 1 * ![0, 1] k) + e) 1 ∂eps4aMeasure = 1
      rw [hfn, h2]; norm_num
  have hU_lhs : (fun (n : ℕ) ω ↦ otBdryG ![0, 1] (WithLp.toLp 2 (Sum.elim
      (fun p : Σ _ : Fin 2, Fin 0 ↦ √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ
        (fun i : Fin (n + 1) ↦ fX p.1 (Xs p.1 i.1 ω)) p.2 -
          (∫ ω', fX p.1 (X ω') ∂(P[|twoGroupG ⁻¹' {p.1}])) p.2))
      (fun q : Σ _ : Fin 2, Fin 2 ↦ √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ
        (fun i : Fin (n + 1) ↦ otBdryFY ![0, 1] q.1 (Ys q.1 i.1 ω)) q.2 -
          (∫ ω', otBdryFY ![0, 1] q.1 (Y ω') ∂(P[|twoGroupG ⁻¹' {q.1}])) q.2))), W n ω)) =
      fun (n : ℕ) ω ↦ √((n : ℝ) + 1) *
        (((sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω) 0 +
          sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω) 1) / 2) ^ 2 - 1) := by
    ext n ω
    have h0_eq : (fun p : Σ _ : Fin 2, Fin 0 ↦ √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ
        (fun i : Fin (n + 1) ↦ fX p.1 (Xs p.1 i.1 ω)) p.2 -
          (∫ ω', fX p.1 (X ω') ∂(P[|twoGroupG ⁻¹' {p.1}])) p.2)) = fun _ ↦ 0 :=
      funext fun ⟨_, j⟩ ↦ j.elim0
    simp_rw [h0_eq, hint_k]
    simpa [otBdryFY] using otBdryG_eq ![0, 1] n (prefixY Ys (fun _ ↦ n + 1) ω)
  let u_lim : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 0) ⊕ (Σ _ : Fin 2, Fin 2)) :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) fun q : Σ _ : Fin 2, Fin 2 ↦
      if q.2 = 1 then (1 / 2 : ℝ) else 0)
  have hcW_eq : (fun z ↦ otBdryG ![0, 1] (z, cW)) = fun z ↦ ⟪z, u_lim⟫_ℝ := funext fun z ↦ by
    have hc1 (k : Fin 2) : cW.1 k = ![0, 1] k := by dsimp [cW]; rw [hmeanY k]; ring
    have hc2 (k : Fin 2) : cW.2 k = 1 := by
      change condStdY (twoGroupMeasure (Measure.dirac 0) eps4aMeasure) (twoGroupY ![0, 1] 0 1)
        twoGroupG k = 1
      rw [condStdY_apply, condVarY_dirac_zero ![0, 1] 0 1 (memLp_id_eps4a 2) hε_mean k,
        var_id_eps4a, Real.sqrt_one]
    dsimp only [otBdryG]; rw [hc1 0, hc1 1, hc2 0, hc2 1]
    simp only [sub_self, mul_zero, sub_zero, show max (0 : ℝ) 1 = 1 by norm_num,
      PiLp.inner_apply, Fintype.sum_sum_type, RCLike.inner_apply, conj_trivial, u_lim,
      Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num; ring
  have hU_law : HasLaw (fun z ↦ ⟪z, u_lim⟫_ℝ) (gaussianReal 0 (1 / 2 : ℝ≥0))
      (multivariateGaussian 0 otBdryS) := by
    have h := hasLaw_inner_right_multivariateGaussian otBdryS_posSemidef
      (HasLaw.id (μ := multivariateGaussian 0 otBdryS)) u_lim
    have hquad : u_lim.ofLp ⬝ᵥ otBdryS.mulVec u_lim.ofLp = 1 / 2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, otBdryS,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, u_lim,
        Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
        Fintype.sum_sigma, Matrix.blockDiagonal'_apply]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [otBdry_covY_11 0, otBdry_covY_11 1]; norm_num
    have hv : (⟨u_lim.ofLp ⬝ᵥ otBdryS.mulVec u_lim.ofLp,
        otBdryS_posSemidef.dotProduct_mulVec_nonneg u_lim.ofLp⟩ : ℝ≥0) = (1 / 2 : ℝ≥0) := by
      ext; exact hquad
    rwa [inner_zero_left, hv] at h
  have hmap_eq : (multivariateGaussian 0 otBdryS).map (fun z ↦ otBdryG ![0, 1] (id z, cW)) =
      (gaussianReal 0 (1 / 2 : ℝ≥0)).map id := by
    change (multivariateGaussian 0 otBdryS).map (fun z ↦ otBdryG ![0, 1] (z, cW)) = _
    rw [hcW_eq, hU_law.map_eq, Measure.map_id]
  have hlim_eq : (⟨(multivariateGaussian 0 otBdryS).map fun z ↦ otBdryG ![0, 1] (id z, cW),
      (Measure.isProbabilityMeasure_map_iff hU_clt0.aemeasurable_limit).mpr inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 (1 / 2 : ℝ≥0)).map id, inferInstance⟩ :=
    Subtype.ext hmap_eq
  have ht : TendstoInDistribution (fun (n : ℕ) ω ↦ otBdryG ![0, 1] (WithLp.toLp 2 (Sum.elim
      (fun p : Σ _ : Fin 2, Fin 0 ↦ √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ
        (fun i : Fin (n + 1) ↦ fX p.1 (Xs p.1 i.1 ω)) p.2 -
          (∫ ω', fX p.1 (X ω') ∂(P[|twoGroupG ⁻¹' {p.1}])) p.2))
      (fun q : Σ _ : Fin 2, Fin 2 ↦ √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ
        (fun i : Fin (n + 1) ↦ otBdryFY ![0, 1] q.1 (Ys q.1 i.1 ω)) q.2 -
          (∫ ω', otBdryFY ![0, 1] q.1 (Y ω') ∂(P[|twoGroupG ⁻¹' {q.1}])) q.2))), W n ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ Ps) (gaussianReal 0 (1 / 2 : ℝ≥0)) :=
    ⟨hU_clt0.forall_aemeasurable, aemeasurable_id, hlim_eq ▸ hU_clt0.tendsto⟩
  rwa [hU_lhs] at ht

private lemma otBoundary_portmanteau_contra {Ωs Ω' : Type*} [MeasurableSpace Ωs]
    [MeasurableSpace Ω'] {Ps : Measure Ωs} {P' : Measure Ω'} [IsProbabilityMeasure Ps]
    [IsProbabilityMeasure P'] {T U : ℕ → Ωs → ℝ} {Z2 : Ω' → ℝ} {μ₀ : ℝ} {v₀ : ℝ≥0}
    (hT_lim : TendstoInDistribution T atTop Z2 (fun _ ↦ Ps) P')
    (hZ2 : HasLaw Z2 (gaussianReal μ₀ v₀) P')
    (hU_lim : TendstoInDistribution U atTop (id : ℝ → ℝ) (fun _ ↦ Ps)
      (gaussianReal 0 (1 / 2 : ℝ≥0)))
    (hae : ∀ n, ∀ᵐ ω ∂Ps, 0 ≤ T n ω ∧ (U n ω < 0 → T n ω ≤ 0) ∧ (1 < U n ω → 1 ≤ T n ω)) :
    False := by
  have hT_pm := tendsto_probMeasure_of_hasLaw hT_lim hZ2
  have hU_pm :=
    tendsto_probMeasure_of_hasLaw hU_lim (HasLaw.id (μ := gaussianReal 0 (1 / 2 : ℝ≥0)))
  by_cases hv0 : v₀ = 0
  · subst hv0
    have hdir0 : (gaussianReal μ₀ (0 : ℝ≥0)).toProbabilityMeasure =
        (Measure.dirac μ₀).toProbabilityMeasure := Subtype.ext (gaussianReal_zero_var μ₀)
    have hT_pm' : Tendsto (fun n ↦ @Measure.toProbabilityMeasure ℝ _ (Ps.map (T n))
        ((Measure.isProbabilityMeasure_map_iff (hT_lim.forall_aemeasurable n)).mpr inferInstance))
        atTop (𝓝 (Measure.dirac μ₀).toProbabilityMeasure) := hdir0 ▸ hT_pm
    by_cases hμ1 : μ₀ < 1
    · have hclosed := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hT_pm'
        (isClosed_Ici (a := (1 : ℝ)))
      have hdir : (Measure.dirac μ₀ : Measure ℝ) (Set.Ici 1) = 0 := by
        rw [Measure.dirac_apply' _ measurableSet_Ici]; simp [hμ1.not_ge]
      have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hU_pm
        (isOpen_Ioi (a := (1 : ℝ)))
      have hle_n (n : ℕ) : Ps.map (U n) (Set.Ioi 1) ≤ Ps.map (T n) (Set.Ici 1) := by
        rw [Measure.map_apply_of_aemeasurable (hU_lim.forall_aemeasurable n) measurableSet_Ioi,
          Measure.map_apply_of_aemeasurable (hT_lim.forall_aemeasurable n) measurableSet_Ici]
        exact measure_mono_ae ((hae n).mono fun ω hω h ↦ hω.2.2 h)
      have hpos : (0 : ℝ≥0∞) < gaussianReal 0 (1 / 2 : ℝ≥0) (Set.Ioi 1) := by
        have hr : 0 < (gaussianReal 0 (1 / 2 : ℝ≥0)).real (Set.Ioi 1) := by
          rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 (by norm_num)]
          exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
        exact (ENNReal.ofReal_pos.mpr hr).trans_le ENNReal.ofReal_toReal_le
      exact (not_le_of_gt hpos) (hopen.trans ((Filter.liminf_le_liminf
        (Eventually.of_forall hle_n)).trans (le_trans liminf_le_limsup (hclosed.trans hdir.le))))
    · have hclosed := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hT_pm'
        (isClosed_Iic (a := (0 : ℝ)))
      have hdir : (Measure.dirac μ₀ : Measure ℝ) (Set.Iic 0) = 0 := by
        rw [Measure.dirac_apply' _ measurableSet_Iic]; simp [show ¬ μ₀ ≤ 0 by linarith]
      have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hU_pm
        (isOpen_Iio (a := (0 : ℝ)))
      have hle_n (n : ℕ) : Ps.map (U n) (Set.Iio 0) ≤ Ps.map (T n) (Set.Iic 0) := by
        rw [Measure.map_apply_of_aemeasurable (hU_lim.forall_aemeasurable n) measurableSet_Iio,
          Measure.map_apply_of_aemeasurable (hT_lim.forall_aemeasurable n) measurableSet_Iic]
        exact measure_mono_ae ((hae n).mono fun ω hω h ↦ hω.2.1 h)
      have hpos : (0 : ℝ≥0∞) < gaussianReal 0 (1 / 2 : ℝ≥0) (Set.Iio 0) := by
        have hlt : 0 < ENNReal.ofReal (cdf (gaussianReal 0 (1 / 2 : ℝ≥0)) (-1)) :=
          ENNReal.ofReal_pos.mpr (TauCeti.Probability.cdf_gaussianReal_pos 0 (by norm_num) (-1))
        rw [ofReal_cdf] at hlt
        exact hlt.trans_le (measure_mono fun x hx ↦ lt_of_le_of_lt hx (by norm_num))
      exact (not_le_of_gt hpos) (hopen.trans ((Filter.liminf_le_liminf
        (Eventually.of_forall hle_n)).trans (le_trans liminf_le_limsup (hclosed.trans hdir.le))))
  · have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hT_pm
      (isOpen_Iio (a := (0 : ℝ)))
    have hpos : (0 : ℝ≥0∞) < gaussianReal μ₀ v₀ (Set.Iio 0) := by
      have hlt : 0 < ENNReal.ofReal (cdf (gaussianReal μ₀ v₀) (-1)) :=
        ENNReal.ofReal_pos.mpr (TauCeti.Probability.cdf_gaussianReal_pos μ₀ hv0 (-1))
      rw [ofReal_cdf] at hlt
      exact hlt.trans_le (measure_mono fun x hx ↦ lt_of_le_of_lt hx (by norm_num))
    have hT_neg0 (n : ℕ) : Ps.map (T n) (Set.Iio 0) = 0 := by
      rw [Measure.map_apply_of_aemeasurable (hT_lim.forall_aemeasurable n) measurableSet_Iio,
        ← le_zero_iff]
      exact (measure_mono_ae ((hae n).mono fun ω hω h ↦
        absurd h (not_lt.mpr hω.1))).trans_eq measure_empty
    simp only [Measure.coe_toProbabilityMeasure, hT_neg0, Filter.liminf_const] at hopen
    exact (not_le_of_gt hpos) hopen

/-- **Boundary non-interiority counterexample to `\label{prop:ot_asympt_norm}`**:
for a two-group model with `PX = Measure.dirac 0`, `μX = ![0, 1]`, `β = (0, 1)`, symmetric
discrete noise `Pε = (1/2)δ₀ + (1/4)δ_{√2} + (1/4)δ_{-√2}` (which satisfies `MemLp id 4 Pε`,
`Var[ε; P] = 1`, and `Var[e²; Pε] = 1 > 0`), and `Θ = affineBox (-1) 1 0 2 1 2`, all standing
moment, rank, compactness, non-zero, and variance non-degeneracy hypotheses hold, yet `θ₀` lies on
the boundary of `Θ`, and no optimal-transport minimizer converges at rate `√n` to a multivariate
Gaussian limit. -/
theorem exists_ot_asympt_norm_boundary_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ωs : Type) (_ : MeasurableSpace Ωs) (Ps : Measure Ωs) (_ : IsProbabilityMeasure Ps)
      (X : Ω → EuclideanSpace ℝ (Fin 1)) (Y : Ω → ℝ) (G : Ω → Fin 2) (ε : Ω → ℝ)
      (β : EuclideanSpace ℝ (Fin 2)) (π : Fin 2 → ℝ)
      (Xs : Fin 2 → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)) (Ys : Fin 2 → ℕ → Ωs → ℝ)
      (Θ : Set (EuclideanSpace ℝ (Fin 3))),
      IsGroupedLinearModel P X Y G ε β ∧
      MemLp X 4 P ∧ MemLp Y 4 P ∧ 0 < Var[ε; P] ∧
      HasFullDesignRank (condMeanX P X G) ∧
      (∀ k : Fin 2, 0 < Var[fun ω ↦ (Y ω - condMeanY P Y G k) ^ 2; P[|G ⁻¹' {k}]]) ∧
      IsProbabilityWeights π ∧ (∀ k : Fin 2, 0 < π k) ∧
      IsCompact Θ ∧ (interior Θ).Nonempty ∧ 0 ∉ Θ ∧ Θ ⊆ {θ | 0 ≤ paramSigmaSq θ} ∧
      joinParam β (Var[ε; P]) ∈ Θ ∧ joinParam β (Var[ε; P]) ∉ interior Θ ∧
      IsTwoCohortSample P Ps X Y G Xs Ys ∧
      (∃ θHat : ℕ → Ωs → EuclideanSpace ℝ (Fin 3),
        (∀ n, Measurable (θHat n)) ∧
        ∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
          (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω)) ∧
      ∀ θHat : ℕ → Ωs → EuclideanSpace ℝ (Fin 3),
        (∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
          (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω)) →
        ¬ ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
            (_ : IsProbabilityMeasure P') (m : EuclideanSpace ℝ (Fin 3))
            (S : Matrix (Fin 3) (Fin 3) ℝ) (Z : Ω' → EuclideanSpace ℝ (Fin 3)),
            S.PosSemidef ∧ HasLaw Z (multivariateGaussian m S) P' ∧
            TendstoInDistribution
              (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) • (θHat n ω - joinParam β (Var[ε; P])))
              atTop Z (fun _ ↦ Ps) P' := by
  let μX : Fin 2 → ℝ := ![0, 1]
  let P := twoGroupMeasure (Measure.dirac 0) eps4aMeasure
  let X := twoGroupX μX; let Y := twoGroupY μX 0 1; let β := joinBeta 0 (WithLp.toLp 2 ![1])
  let π : Fin 2 → ℝ := uniformGroupWeights 2
  let Θ : Set (EuclideanSpace ℝ (Fin 3)) := affineBox (-1) 1 0 2 1 2
  have hε_mean : ∫ x : ℝ, x ∂eps4aMeasure = 0 := by
    have h := integral_eps4a measurable_id.stronglyMeasurable
    dsimp only [id] at h; rw [h]; norm_num
  obtain ⟨hmodel, hX4, hY4, hvar_eq, _, hRank, hmeanY, _, _⟩ := twoGroup_dirac_setup μX
    (by simp [μX]) 0 1 (by norm_num) (memLp_id_eps4a 4) hε_mean
  have hvar : Var[twoGroupEps; P] = 1 := hvar_eq.trans var_id_eps4a
  have hπ := uniformGroupWeights_two_isProb
  have hmY_k (k : Fin 2) : condMeanY P Y twoGroupG k = μX k := by
    change condMeanY (twoGroupMeasure (Measure.dirac 0) eps4aMeasure) (twoGroupY μX 0 1)
      twoGroupG k = μX k; rw [hmeanY k]; ring
  have hmapY (k : Fin 2) :
      (P[|twoGroupG ⁻¹' {k}]).map Y = eps4aMeasure.map (fun e ↦ μX k + e) := by
    simpa [P, Y] using twoGroup_cond_map_Y_dirac_zero (Pε := eps4aMeasure) μX 0 1 k
  have hvar4_k (k : Fin 2) :
      0 < Var[fun ω ↦ (Y ω - condMeanY P Y twoGroupG k) ^ 2; P[|twoGroupG ⁻¹' {k}]] := by
    rw [hmY_k k, show (fun ω ↦ (Y ω - μX k) ^ 2) = (fun y : ℝ ↦ (y - μX k) ^ 2) ∘ Y from rfl,
      ← variance_map (by fun_prop) (measurable_twoGroupY μX 0 1).aemeasurable, hmapY k,
      variance_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, add_sub_cancel_left]; rw [var_sq_eps4a]; exact zero_lt_one
  let θ₀ := joinParam β (Var[twoGroupEps; P])
  have hθ₀_0 : θ₀ 0 = 0 := by
    change joinParam β (Var[twoGroupEps; P]) (0 : Fin 2).castSucc = 0
    rw [joinParam_castSucc, joinBeta_zero]
  have hθ₀_1 : θ₀ 1 = 1 := by
    change joinParam β (Var[twoGroupEps; P]) (1 : Fin 2).castSucc = 1
    rw [joinParam_castSucc, show (1 : Fin 2) = (0 : Fin 1).succ from rfl, joinBeta_succ]; rfl
  have hθ₀_2 : θ₀ (Fin.last 2) = 1 := by
    change joinParam β (Var[twoGroupEps; P]) (Fin.last 2) = 1; rw [joinParam_last, hvar]
  have hθ₀_mem : θ₀ ∈ Θ := mem_affineBox_iff.mpr
    ⟨by rw [hθ₀_0]; norm_num, by rw [hθ₀_0, hθ₀_1]; norm_num, by rw [hθ₀_2]; norm_num⟩
  have hθ₀_nint : θ₀ ∉ interior Θ := fun hmem ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hmem)
    let θ' := θ₀ - (r / 2) • EuclideanSpace.single (Fin.last 2) (1 : ℝ)
    have hdist : dist θ' θ₀ < r := by
      rw [dist_eq_norm, show θ' - θ₀ = (-(r / 2)) • EuclideanSpace.single (Fin.last 2) (1 : ℝ) by
          dsimp [θ']; rw [sub_sub_cancel_left, neg_smul],
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr),
        show ‖EuclideanSpace.single (Fin.last 2) (1 : ℝ)‖ = 1 by simp]; linarith
    have h2 : 1 ≤ θ' (Fin.last 2) := (mem_affineBox_iff.mp (interior_subset (hball hdist))).2.2.1
    have h2eq : θ' (Fin.last 2) = 1 - r / 2 := by
      simp [θ', EuclideanSpace.single, show θ₀ 2 = 1 from hθ₀_2]
    linarith
  obtain ⟨Ωs, mΩs, Ps, Xs, Ys, hPs_prob, hsamp⟩ :=
    exists_isTwoCohortSample P X Y twoGroupG twoGroupEps β hmodel
  have hs := isTwoCohortSample_def P Ps X Y twoGroupG Xs Ys ▸ hsamp
  refine ⟨(Fin 2 × ℝ) × ℝ, inferInstance, P, inferInstance, Ωs, mΩs, Ps, hPs_prob,
    X, Y, twoGroupG, twoGroupEps, β, π, Xs, Ys, Θ, hmodel, hX4, hY4, hvar ▸ zero_lt_one, hRank,
    hvar4_k, hπ, (isProbabilityWeights_iff.mp hπ).1, isCompact_affineBox _ _ _ _ _ _,
    ⟨WithLp.toLp 2 ![0, 1, 3 / 2],
      mem_interior_affineBox (by norm_num) (by norm_num) (by norm_num)⟩,
    fun h ↦ by
      have h' := (mem_affineBox_iff.mp h).2.2.1; simp at h'; linarith,
    fun θ h ↦ by
      rw [Set.mem_ofPred_eq, paramSigmaSq_apply]; linarith [(mem_affineBox_iff.mp h).2.2.1],
    hθ₀_mem, hθ₀_nint, hsamp, ⟨fun n ω ↦ affineBoxOpt (-1) 1 0 2 1 2
      (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω))
      (sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω)),
      fun n ↦ measurable_affineBoxOpt _ _ _ _ _ _ hs.2.1 _, fun n ↦ by
        filter_upwards [ae_sampleGroupMeanX_and_covX_dirac_zero μX hsamp] with ω hX_c
        obtain ⟨hmX, hGx⟩ := hX_c (fun _ ↦ n + 1) fun _ ↦ Nat.succ_pos n
        exact (affineBox_ot_properties (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hmX hGx).1⟩, ?_⟩
  rintro θHat hθHat ⟨Ω', mΩ', P', hP', m, S, Z, hS, hZ, hlim⟩
  let T : ℕ → Ωs → ℝ := fun n ω ↦ √((n : ℝ) + 1) * (θHat n ω (Fin.last 2) - 1)
  have hT_lim : TendstoInDistribution T atTop (fun ω' ↦ Z ω' (Fin.last 2)) (fun _ ↦ Ps) P' := by
    have hp := hlim.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin 3) ↦ z (Fin.last 2))
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 2)).continuous
    rwa [show (fun (n : ℕ) ↦ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z (Fin.last 2)) ∘ fun ω ↦
        √((n : ℝ) + 1) • (θHat n ω - θ₀)) = T from funext fun n ↦ funext fun ω ↦ by
      change √((n : ℝ) + 1) * (θHat n ω (Fin.last 2) - θ₀ (Fin.last 2)) = T n ω; rw [hθ₀_2]] at hp
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (Fin.last 2) (1 : ℝ)
  have hZ2 := hasLaw_inner_right_multivariateGaussian hS hZ e₂
  have he₂_eq : (fun ω' ↦ ⟪Z ω', e₂⟫_ℝ) = fun ω' ↦ Z ω' (Fin.last 2) := funext fun ω' ↦ by
    simp [e₂, PiLp.inner_apply]
  rw [he₂_eq] at hZ2
  let U : ℕ → Ωs → ℝ := fun n ω ↦ √((n : ℝ) + 1) *
    (((sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω) 0 +
      sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω) 1) / 2) ^ 2 - 1)
  have hae_rel (n : ℕ) : ∀ᵐ ω ∂Ps,
      0 ≤ T n ω ∧ (U n ω < 0 → T n ω ≤ 0) ∧ (1 < U n ω → 1 ≤ T n ω) := by
    filter_upwards [hθHat n, ae_sampleGroupMeanX_and_covX_dirac_zero μX hsamp] with ω hEst hX_c
    obtain ⟨hmX, hGx⟩ := hX_c (fun _ ↦ n + 1) fun _ ↦ Nat.succ_pos n
    have h2 := (affineBox_ot_properties (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hmX hGx).2 (θHat n ω) hEst
    have hc : 1 ≤ √((n : ℝ) + 1) := by simp
    have hc_pos : 0 < √((n : ℝ) + 1) := by positivity
    let z := ((sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω) 0 +
      sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω) 1) / 2) ^ 2
    have hT_eq : T n ω = √((n : ℝ) + 1) * (max 1 (min 2 z) - 1) := by
      dsimp [T]; rw [show (2 : Fin 3) = Fin.last 2 from rfl, h2]
    refine ⟨by rw [hT_eq]; exact mul_nonneg hc_pos.le (sub_nonneg.mpr (le_max_left _ _)),
      fun hu ↦ ?_, fun hu ↦ ?_⟩
    · rw [show U n ω = √((n : ℝ) + 1) * (z - 1) from rfl] at hu
      rw [hT_eq, max_eq_left (min_le_of_right_le (by nlinarith : z ≤ 1)), sub_self, mul_zero]
    · rw [show U n ω = √((n : ℝ) + 1) * (z - 1) from rfl] at hu
      have hz1 : 1 < z := by nlinarith
      rw [hT_eq]
      rcases le_or_gt z 2 with hz2 | hz2
      · rw [min_eq_right hz2, max_eq_right hz1.le]; exact hu.le
      · rw [min_eq_left hz2.le, max_eq_right (by norm_num)]; linarith
  exact otBoundary_portmanteau_contra hT_lim hZ2 (otBoundary_U_tendsto hsamp) hae_rel

end OTBoundaryCounterexample

end Papers.arxiv_2403_00140
