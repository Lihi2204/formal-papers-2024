module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.EllipticalQuadForm

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Intended-Domain Witnesses, Non-Parametric Radial Sums, and Moment-Ratio Counterexample

Constructs concrete product-measure triangular arrays satisfying `IsEllipticalNullArray` across
both asymptotic `stableRank` regimes with strictly positive fourth-moment parameter `τ = 2`,
establishes the Rosenthal-based non-parametric sufficient condition for squared radial variables
formed as sums of independent nonnegative variables, and constructs a strictly positive radial
counterexample to the shifted index `r_{l - 1}` in `\eqref{eqn:firstrk}` (`lem:moment`) of
`arXiv:2408.05514`.

## Main declarations

* `exists_isEllipticalNullArray_correlated_smallRank`: concrete Gaussian-radial elliptical null
  array (`τ = 2`) with non-diagonal equicorrelated unit-diagonal scatter `S_k` satisfying
  `stableRank (S_k) ≤ 4 * √p_k`.
* `exists_isEllipticalNullArray_identity_largeRank`: concrete Gaussian-radial elliptical null
  array (`τ = 2`) with identity scatter `S_k = I_{p_k}` satisfying `stableRank (S_k) / √p_k → ∞`.
* `tendsto_radial_sum_indep_nonneg`: non-parametric sufficient condition verifying the radial
  regularity requirements (`L¹⁶` integrability of `√(∑ η_j)`, mean `p`, limiting standardized
  variance `τ`, and `o(p^{1/4})` eighth norm) for sums of independent nonnegative variables via
  the linear-constant Rosenthal inequality.
* `ellipticalRatioInt`, `ellipticalRatioInt_def`, `ellipticalRatioInt_natCast`: integer-order
  extension `r_m = E[ξ ^ (2m)] / E[‖z‖ ^ (2m)]` (`m : ℤ`) via real powers, agreeing with
  `ellipticalRatio` on `ℕ` for nonnegative radial variables.
* `exists_isEllipticalNullArray_counterexample_firstrk_shift`: genuine `IsEllipticalNullArray`
  model (`τ = 0`) with strictly positive radial variables `0 < ξ` and integrable `-2`-moments for
  which the literal `r_{l - 1}` sum in `\eqref{eqn:firstrk}` fails to be `o(1 / p)`.

## Source correspondence

Supports Assumption 1 non-vacuity across small and large stable
rank regimes, formalizes the Section 3 non-parametric independent-sum radial class
(`JASA_resubmit.tex` lines 343–350), and provides the formal counterexample for the `r_{l - 1}`
vs. `r_l` indexing note on Lemma B.7 (`\label{lem:moment}`, `\eqref{eqn:firstrk}`,
`JASA_resubmit.tex` line 1962) of `arXiv:2408.05514`.

## Formalization Notes

Documents and disproves the shifted index `r_{l - 1}` at `l = 0` in `\eqref{eqn:firstrk}` of
`JASA_resubmit.tex` line 1962 under the integer-order moment-ratio extension `ellipticalRatioInt`
on a strictly positive `IsEllipticalNullArray` model with finite negative second moments.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

/-! ### 1. Product-Space Triangular Array Builder -/

section ProductArrayBuilder

private def nullDim (k : ℕ) : ℕ := 2 * (k + 2)
private lemma nullDim_ge_four (k : ℕ) : 4 ≤ nullDim k := by dsimp only [nullDim]; omega
private lemma nullDim_pos (k : ℕ) : 0 < nullDim k := by have := nullDim_ge_four k; omega
private lemma nullDim_even (k : ℕ) : Even (nullDim k) := ⟨k + 2, by dsimp only [nullDim]; ring⟩
private lemma tendsto_nullDim_atTop : Tendsto nullDim atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a hab ↦ by dsimp only [nullDim]; omega⟩
private lemma tendsto_cast_nullDim_atTop : Tendsto (fun k ↦ (nullDim k : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_nullDim_atTop

private abbrev NullSphere (k : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (nullDim k))) 1
private abbrev NullSampleSpace (k : ℕ) : Type := Fin (nullDim k) → NullSphere k × ℝ
private def nullCellMeasure (μ_ξ : ℕ → Measure ℝ) (k : ℕ) : Measure (NullSphere k × ℝ) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (nullDim k)))).prod (μ_ξ k)
private def nullRowMeasure (μ_ξ : ℕ → Measure ℝ) (k : ℕ) : Measure (NullSampleSpace k) :=
  Measure.pi fun _ : Fin (nullDim k) ↦ nullCellMeasure μ_ξ k
private def nullDir (k : ℕ) (i : Fin (nullDim k)) (ω : NullSampleSpace k) : NullSphere k := (ω i).1
private def nullRad (c : ℕ → ℝ) (k : ℕ) (i : Fin (nullDim k)) (ω : NullSampleSpace k) : ℝ :=
  max (c k) (ω i).2

private lemma isProb_uniformSphere_nullDim (k : ℕ) :
    IsProbabilityMeasure
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (nullDim k)))) := by
  have : Nonempty (Fin (nullDim k)) := ⟨⟨0, nullDim_pos k⟩⟩
  exact TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure

private lemma isProb_nullCell {μ_ξ : ℕ → Measure ℝ} (hprob : ∀ k, IsProbabilityMeasure (μ_ξ k))
    (k : ℕ) : IsProbabilityMeasure (nullCellMeasure μ_ξ k) := by
  have := isProb_uniformSphere_nullDim k; have := hprob k
  dsimp only [nullCellMeasure]; infer_instance

private lemma isProb_nullRow {μ_ξ : ℕ → Measure ℝ} (hprob : ∀ k, IsProbabilityMeasure (μ_ξ k))
    (k : ℕ) : IsProbabilityMeasure (nullRowMeasure μ_ξ k) := by
  have : ∀ _ : Fin (nullDim k), IsProbabilityMeasure (nullCellMeasure μ_ξ k) :=
    fun _ ↦ isProb_nullCell hprob k
  dsimp only [nullRowMeasure]; infer_instance

private lemma measurePreserving_eval_nullRow {μ_ξ : ℕ → Measure ℝ}
    (hprob : ∀ k, IsProbabilityMeasure (μ_ξ k)) (k : ℕ) (i : Fin (nullDim k)) :
    MeasurePreserving (Function.eval i) (nullRowMeasure μ_ξ k) (nullCellMeasure μ_ξ k) := by
  have hinst : ∀ _ : Fin (nullDim k), IsProbabilityMeasure (nullCellMeasure μ_ξ k) :=
    fun _ ↦ isProb_nullCell hprob k
  exact @measurePreserving_eval _ _ _ _ (fun _ ↦ nullCellMeasure μ_ξ k) hinst i

private lemma measurable_nullDir (k : ℕ) (i : Fin (nullDim k)) : Measurable (nullDir k i) :=
  measurable_fst.comp (measurable_pi_apply i)
private lemma measurable_nullRad (c : ℕ → ℝ) (k : ℕ) (i : Fin (nullDim k)) :
    Measurable (nullRad c k i) := (measurable_const.max measurable_snd).comp (measurable_pi_apply i)
private lemma map_max_eq_self {μ : Measure ℝ} {c : ℝ} (hae : ∀ᵐ r ∂μ, c ≤ r) :
    μ.map (fun r ↦ max c r) = μ := by
  rw [Measure.map_congr (hae.mono fun r hr ↦ max_eq_right hr), Measure.map_id']

private lemma identDistrib_nullRad_id {μ_ξ : ℕ → Measure ℝ} {c : ℕ → ℝ}
    (hprob : ∀ k, IsProbabilityMeasure (μ_ξ k)) (hae : ∀ k, ∀ᵐ r ∂(μ_ξ k), c k ≤ r)
    (k : ℕ) (i : Fin (nullDim k)) :
    IdentDistrib (nullRad c k i) id (nullRowMeasure μ_ξ k) (μ_ξ k) := by
  have := isProb_uniformSphere_nullDim k; have := hprob k
  have hmp_snd : MeasurePreserving Prod.snd (nullCellMeasure μ_ξ k) (μ_ξ k) := measurePreserving_snd
  have hmp := hmp_snd.comp (measurePreserving_eval_nullRow hprob k i)
  refine ⟨(measurable_nullRad c k i).aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hmax : Measurable (fun r : ℝ ↦ max (c k) r) := by fun_prop
  have hcomp : nullRad c k i = (fun r : ℝ ↦ max (c k) r) ∘ (Prod.snd ∘ Function.eval i) := rfl
  rw [hcomp, ← Measure.map_map hmax (measurable_snd.comp (measurable_pi_apply i)), hmp.map_eq,
    map_max_eq_self (hae k), Measure.map_id]

private lemma isEllipticalNullArray_nullRowMeasure {μ_ξ : ℕ → Measure ℝ} {c : ℕ → ℝ}
    {S : ∀ k, Matrix (Fin (nullDim k)) (Fin (nullDim k)) ℝ} {τ : ℝ}
    (hprob : ∀ k, IsProbabilityMeasure (μ_ξ k)) (hc_nn : ∀ k, 0 ≤ c k)
    (hae : ∀ k, ∀ᵐ r ∂(μ_ξ k), c k ≤ r) (hS_psd : ∀ k, (S k).PosSemidef)
    (hS_diag : ∀ k (j : Fin (nullDim k)), 0 < S k j j)
    (h_memLp : ∀ k, MemLp (id : ℝ → ℝ) 16 (μ_ξ k))
    (h_sq : ∀ k, ∫ r : ℝ, r ^ 2 ∂(μ_ξ k) = (nullDim k : ℝ)) (hτ : 0 ≤ τ)
    (h_var : Tendsto (fun k ↦
      Var[fun r : ℝ ↦ (r ^ 2 - (nullDim k : ℝ)) / √(nullDim k : ℝ); μ_ξ k]) atTop (𝓝 τ))
    (h_eighth : Tendsto (fun k ↦
      (eLpNorm (fun r : ℝ ↦ (r ^ 2 - (nullDim k : ℝ)) / √(nullDim k : ℝ)) 8 (μ_ξ k)).toReal /
        (nullDim k : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0)) :
    IsEllipticalNullArray nullDim nullDim (nullRowMeasure μ_ξ) S nullDir (nullRad c) τ where
  isProbabilityMeasure := isProb_nullRow hprob
  n_even := nullDim_even; n_pos := nullDim_pos; n_tendsto := tendsto_nullDim_atTop
  p_pos := nullDim_pos; p_asymp_n := ⟨1, one_pos, 1, one_pos, Eventually.of_forall fun _ ↦ by simp⟩
  sigma_posSemidef := hS_psd; sigma_diag_pos := hS_diag
  pair_iIndep k := by
    have hinst : ∀ _ : Fin (nullDim k), IsProbabilityMeasure (nullCellMeasure μ_ξ k) :=
      fun _ ↦ isProb_nullCell hprob k
    have hφ : Measurable (fun q : NullSphere k × ℝ ↦ (q.1, max (c k) q.2)) :=
      measurable_fst.prodMk (measurable_const.max measurable_snd)
    exact @iIndepFun_pi _ _ _ _ (fun _ ↦ nullCellMeasure μ_ξ k) hinst _ _ _ fun _ ↦ hφ.aemeasurable
  pair_identDistrib k i := by
    let i₀ : Fin (nullDim k) := ⟨0, nullDim_pos k⟩
    have hid_eval : IdentDistrib (Function.eval i) (Function.eval i₀)
        (nullRowMeasure μ_ξ k) (nullRowMeasure μ_ξ k) :=
      ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply i₀).aemeasurable,
        (measurePreserving_eval_nullRow hprob k i).map_eq.trans
          (measurePreserving_eval_nullRow hprob k i₀).map_eq.symm⟩
    exact hid_eval.comp (measurable_fst.prodMk (measurable_const.max measurable_snd))
  u_hasLaw k := by
    have := isProb_uniformSphere_nullDim k; have := hprob k
    let i₀ : Fin (nullDim k) := ⟨0, nullDim_pos k⟩
    have hmp_fst : MeasurePreserving Prod.fst (nullCellMeasure μ_ξ k)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (nullDim k)))) :=
      measurePreserving_fst
    exact ⟨(measurable_nullDir k i₀).aemeasurable,
      (hmp_fst.comp (measurePreserving_eval_nullRow hprob k i₀)).map_eq⟩
  u_indep_xi k := by
    have := isProb_uniformSphere_nullDim k; have := hprob k
    have : IsProbabilityMeasure (nullRowMeasure μ_ξ k) := isProb_nullRow hprob k
    let i₀ : Fin (nullDim k) := ⟨0, nullDim_pos k⟩
    have hmp_eval := measurePreserving_eval_nullRow hprob k i₀
    have hmp_fst : MeasurePreserving Prod.fst (nullCellMeasure μ_ξ k)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (nullDim k)))) :=
      measurePreserving_fst
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_nullDir k i₀).aemeasurable
      (measurable_nullRad c k i₀).aemeasurable]
    have hmax : Measurable (fun r : ℝ ↦ max (c k) r) := by fun_prop
    let φ : NullSphere k × ℝ → NullSphere k × ℝ := Prod.map id (fun r ↦ max (c k) r)
    have hcomp : (fun ω : NullSampleSpace k ↦ (nullDir k i₀ ω, nullRad c k i₀ ω)) =
        φ ∘ Function.eval i₀ := rfl
    have hdir_map : (nullRowMeasure μ_ξ k).map (nullDir k i₀) =
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (nullDim k))) :=
      (hmp_fst.comp hmp_eval).map_eq
    have hrad_map : (nullRowMeasure μ_ξ k).map (nullRad c k i₀) = μ_ξ k := by
      simpa only [Measure.map_id] using (identDistrib_nullRad_id hprob hae k i₀).map_eq
    rw [hcomp, ← Measure.map_map (measurable_id.prodMap hmax) (measurable_pi_apply i₀),
      hmp_eval.map_eq, hdir_map, hrad_map]
    dsimp only [nullCellMeasure, φ]
    rw [← Measure.map_prod_map _ _ measurable_id hmax, Measure.map_id, map_max_eq_self (hae k)]
  xi_nonneg k _ _ := (hc_nn k).trans (le_max_left _ _)
  xi_memLp k := (identDistrib_nullRad_id hprob hae k ⟨0, nullDim_pos k⟩).symm.memLp_snd (h_memLp k)
  xi_sq_integral k := ((identDistrib_nullRad_id hprob hae k ⟨0, nullDim_pos k⟩).comp
    (measurable_id.pow_const 2)).integral_eq.trans (h_sq k)
  tau_nonneg := hτ
  xi_std_var_tendsto := h_var.congr' (Eventually.of_forall fun k ↦ by
    have hg : Measurable (fun r : ℝ ↦ (r ^ 2 - (nullDim k : ℝ)) / √(nullDim k : ℝ)) := by fun_prop
    exact ((identDistrib_nullRad_id hprob hae k ⟨0, nullDim_pos k⟩).comp hg).variance_eq.symm)
  xi_std_eighth_tendsto := h_eighth.congr' (Eventually.of_forall fun k ↦ by
    let g : ℝ → ℝ := fun r ↦ (r ^ 2 - (nullDim k : ℝ)) / √(nullDim k : ℝ)
    have hg : Measurable g := by fun_prop
    have heq := ((identDistrib_nullRad_id hprob hae k ⟨0, nullDim_pos k⟩).comp hg).eLpNorm_eq 8
    dsimp only [Function.comp_def, id_eq, g] at heq; rw [← heq])

end ProductArrayBuilder

/-! ### 2. Intended-Domain Witnesses with `τ = 2` across Both `stableRank` Regimes -/

section GaussianRadialWitnesses

private def gaussRadMeasure (k : ℕ) : Measure ℝ :=
  (stdGaussian (EuclideanSpace ℝ (Fin (nullDim k)))).map (fun z ↦ ‖z‖)
private lemma identDistrib_gaussRadMeasure (k : ℕ) :
    IdentDistrib (id : ℝ → ℝ) (fun z : EuclideanSpace ℝ (Fin (nullDim k)) ↦ ‖z‖)
      (gaussRadMeasure k) (stdGaussian (EuclideanSpace ℝ (Fin (nullDim k)))) :=
  ⟨measurable_id.aemeasurable, measurable_norm.aemeasurable, Measure.map_id⟩
private lemma isProb_gaussRadMeasure (k : ℕ) : IsProbabilityMeasure (gaussRadMeasure k) :=
  (Measure.isProbabilityMeasure_map_iff measurable_norm.aemeasurable).mpr inferInstance
private lemma ae_nonneg_gaussRadMeasure (k : ℕ) : ∀ᵐ r ∂(gaussRadMeasure k), (0 : ℝ) ≤ r := by
  dsimp only [gaussRadMeasure]
  rw [ae_map_iff measurable_norm.aemeasurable (measurableSet_Ici (a := (0 : ℝ)))]
  exact Eventually.of_forall fun z ↦ norm_nonneg z
private lemma memLp_gaussRadMeasure (k : ℕ) : MemLp (id : ℝ → ℝ) 16 (gaussRadMeasure k) :=
  (identDistrib_gaussRadMeasure k).symm.memLp_snd
    ((IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin (nullDim k)))) 16
      (by norm_num)).norm)

private lemma integral_sq_gaussRadMeasure (k : ℕ) :
    ∫ r : ℝ, r ^ 2 ∂(gaussRadMeasure k) = (nullDim k : ℝ) := by
  have h := ((identDistrib_gaussRadMeasure k).comp (measurable_id.pow_const 2)).integral_eq
  dsimp only [Function.comp_def, id_eq] at h
  rw [h, show (2 : ℕ) = 2 * 1 by rfl, integral_norm_pow_two_mul_stdGaussian (nullDim_pos k) 1]; simp

private lemma variance_std_gaussRadMeasure (k : ℕ) :
    Var[fun r : ℝ ↦ (r ^ 2 - (nullDim k : ℝ)) / √(nullDim k : ℝ); gaussRadMeasure k] = 2 := by
  have hvar_eq := ((identDistrib_gaussRadMeasure k).comp
    (by fun_prop : Measurable fun r : ℝ ↦ (r ^ 2 - (nullDim k : ℝ)) / √(nullDim k : ℝ))).variance_eq
  dsimp only [Function.comp_def, id_eq] at hvar_eq; rw [hvar_eq]
  set p := nullDim k; have hp_nat : 0 < p := nullDim_pos k
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp_nat
  set E := EuclideanSpace ℝ (Fin p); set μ := stdGaussian E
  have hint2 : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ :=
    (IsGaussian.memLp_id μ (2 : ℕ) (by norm_num)).integrable_norm_pow (by positivity)
  have hint4 : Integrable (fun z : E ↦ ‖z‖ ^ 4) μ :=
    (IsGaussian.memLp_id μ (4 : ℕ) (by norm_num)).integrable_norm_pow (by positivity)
  have hint_diff : Integrable (fun z : E ↦ ‖z‖ ^ 4 - 2 * (p : ℝ) * ‖z‖ ^ 2) μ :=
    hint4.sub (hint2.const_mul (2 * (p : ℝ)))
  have hmean0 : ∫ z : E, (‖z‖ ^ 2 - (p : ℝ)) / √(p : ℝ) ∂μ = 0 := by
    rw [integral_div, integral_sub hint2 (integrable_const _),
      show (2 : ℕ) = 2 * 1 by rfl, integral_norm_pow_two_mul_stdGaussian hp_nat 1]; simp
  rw [variance_of_integral_eq_zero (by fun_prop) hmean0]
  have hsq_expand : (fun z : E ↦ ((‖z‖ ^ 2 - (p : ℝ)) / √(p : ℝ)) ^ 2) =
      fun z ↦ (‖z‖ ^ 4 - 2 * (p : ℝ) * ‖z‖ ^ 2 + (p : ℝ) ^ 2) / (p : ℝ) := by
    ext z; rw [div_pow, Real.sq_sqrt hp_pos.le]; ring
  rw [hsq_expand, integral_div, integral_add hint_diff (integrable_const _),
    integral_sub hint4 (hint2.const_mul (2 * (p : ℝ))), integral_const_mul,
    show (4 : ℕ) = 2 * 2 by rfl, integral_norm_pow_two_mul_stdGaussian hp_nat 2,
    show (2 : ℕ) = 2 * 1 by rfl, integral_norm_pow_two_mul_stdGaussian hp_nat 1]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, mul_zero, add_zero,
    one_mul, Nat.cast_one, mul_one, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul]; field_simp [hp_pos.ne']; ring

private lemma tendsto_eighth_gaussRadMeasure :
    Tendsto (fun k ↦
      (eLpNorm (fun r : ℝ ↦ (r ^ 2 - (nullDim k : ℝ)) / √(nullDim k : ℝ)) 8
        (gaussRadMeasure k)).toReal / (nullDim k : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := eLpNorm_inner_sub_trace_stdGaussian_le (q := 8) (by norm_num)
  have h8 : ENNReal.ofReal (8 : ℝ) = 8 := by norm_num
  have hbound : ∀ k : ℕ,
      (eLpNorm (fun r : ℝ ↦ (r ^ 2 - (nullDim k : ℝ)) / √(nullDim k : ℝ)) 8
        (gaussRadMeasure k)).toReal / (nullDim k : ℝ) ^ (1 / 4 : ℝ) ≤
        C * (nullDim k : ℝ) ^ (-(1 / 4 : ℝ)) := fun k ↦ by
    have heq := ((identDistrib_gaussRadMeasure k).comp
      (by fun_prop : Measurable fun r : ℝ ↦
        (r ^ 2 - (nullDim k : ℝ)) / √(nullDim k : ℝ))).eLpNorm_eq 8
    dsimp only [Function.comp_def, id_eq] at heq; rw [heq]; set p := nullDim k
    have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr (nullDim_pos k)
    have hsqrt_pos : 0 < √(p : ℝ) := Real.sqrt_pos.mpr hp_pos
    let E := EuclideanSpace ℝ (Fin p)
    have hsmul : (fun z : E ↦ (‖z‖ ^ 2 - (p : ℝ)) / √(p : ℝ)) =
        (√(p : ℝ))⁻¹ • fun z : E ↦ ⟪z, (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin z⟫_ℝ -
          (1 : Matrix (Fin p) (Fin p) ℝ).trace := by ext z; simp [div_eq_inv_mul]
    rw [hsmul, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hsqrt_pos)]
    have hM := hC (1 : Matrix (Fin p) (Fin p) ℝ)
    rw [h8, show ((1 : Matrix (Fin p) (Fin p) ℝ) * (1 : Matrix (Fin p) (Fin p) ℝ)ᵀ).trace =
      (p : ℝ) by simp] at hM
    have hleC : (√(p : ℝ))⁻¹ *
        (eLpNorm (fun z : E ↦ ⟪z, (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin z⟫_ℝ -
          (1 : Matrix (Fin p) (Fin p) ℝ).trace) 8 (stdGaussian E)).toReal ≤ C :=
      (mul_le_mul_of_nonneg_left hM (inv_nonneg.mpr hsqrt_pos.le)).trans_eq
        (by field_simp [hsqrt_pos.ne'])
    calc _ / (p : ℝ) ^ (1 / 4 : ℝ) ≤ C / (p : ℝ) ^ (1 / 4 : ℝ) :=
          div_le_div_of_nonneg_right hleC (Real.rpow_nonneg hp_pos.le _)
      _ = C * (p : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [div_eq_mul_inv, Real.rpow_neg hp_pos.le]
  have htend : Tendsto (fun k ↦ C * (nullDim k : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_cast_nullDim_atTop).const_mul C
  exact squeeze_zero (fun _ ↦ div_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hbound htend

private lemma isEllipticalNullArray_gaussRad {S : ∀ k, Matrix (Fin (nullDim k)) (Fin (nullDim k)) ℝ}
    (hS_psd : ∀ k, (S k).PosSemidef) (hS_diag : ∀ k (j : Fin (nullDim k)), 0 < S k j j) :
    IsEllipticalNullArray nullDim nullDim (nullRowMeasure gaussRadMeasure) S nullDir
      (nullRad fun _ ↦ 0) 2 :=
  isEllipticalNullArray_nullRowMeasure isProb_gaussRadMeasure (fun _ ↦ le_rfl)
    ae_nonneg_gaussRadMeasure hS_psd hS_diag memLp_gaussRadMeasure integral_sq_gaussRadMeasure
    zero_le_two (Tendsto.congr (fun k ↦ (variance_std_gaussRadMeasure k).symm) tendsto_const_nhds)
    tendsto_eighth_gaussRadMeasure

private def equicorrScatter (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) +
    (1 / 2 : ℝ) • Matrix.of (fun _ _ : Fin p ↦ (1 : ℝ))
private lemma posSemidef_equicorrScatter (p : ℕ) : (equicorrScatter p).PosSemidef := by
  have hsymm : (equicorrScatter p).IsHermitian := by
    ext i j; simp [equicorrScatter, Matrix.one_apply, eq_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨hsymm, fun x ↦ ?_⟩
  have hcalc : star x ⬝ᵥ (equicorrScatter p *ᵥ x) =
      (1 / 2 : ℝ) * (∑ i : Fin p, x i ^ 2) + (1 / 2 : ℝ) * (∑ i : Fin p, x i) ^ 2 := by
    simp only [equicorrScatter, star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    · congr 1; simp only [dotProduct, sq]
    · congr 1; simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, Finset.mul_sum, sq,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcalc]; exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (by norm_num) (sq_nonneg _))
private lemma equicorrScatter_diag (p : ℕ) (j : Fin p) : equicorrScatter p j j = 1 := by
  simp only [equicorrScatter, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.of_apply, smul_eq_mul]; norm_num

private lemma stableRank_equicorrScatter_le {p : ℕ} (hp : 1 ≤ p) :
    stableRank (equicorrScatter p) ≤ 4 * √(p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hsymm : (equicorrScatter p).IsSymm := (posSemidef_equicorrScatter p).isHermitian.isSymm
  have hnu1 : nu (equicorrScatter p) 1 = (p : ℝ) := by
    rw [nu_one, Matrix.trace]; simp [equicorrScatter_diag]
  have hentry : ∀ i j : Fin p, (1 / 2 : ℝ) ≤ equicorrScatter p i j := fun i j ↦ by
    simp only [equicorrScatter, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.one_apply]; split_ifs <;> norm_num
  have hnu2_ge : (p : ℝ) ^ 2 / 4 ≤ nu (equicorrScatter p) 2 := by
    rw [nu_two_eq_matEntryL2Sq hsymm, matEntryL2Sq_def]
    calc (p : ℝ) ^ 2 / 4 = ∑ _i : Fin p, ∑ _j : Fin p, (1 / 4 : ℝ) := by simp [sq]; ring
      _ ≤ ∑ i : Fin p, ∑ j : Fin p, equicorrScatter p i j ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by nlinarith [hentry i j]
  have hnu2_pos : 0 < nu (equicorrScatter p) 2 := lt_of_lt_of_le (by positivity) hnu2_ge
  have hsr_le_four : stableRank (equicorrScatter p) ≤ 4 := by
    rw [stableRank_def, divOne_of_ne_zero hnu2_pos.ne', hnu1, div_le_iff₀ hnu2_pos]; linarith
  have hone_le_sqrt : (1 : ℝ) ≤ √(p : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hp)
  linarith

/-- Intended-domain witness in the small-stable-rank regime with `τ = 2`: there exists a product
probability space carrying a Gaussian-radial `IsEllipticalNullArray` with non-diagonal
equicorrelated unit-diagonal scatter `S_k` satisfying `stableRank (S_k) ≤ 4 * √p_k`. -/
theorem exists_isEllipticalNullArray_correlated_smallRank :
    ∃ (n p : ℕ → ℕ) (Ω : ℕ → Type) (_ : ∀ k, MeasurableSpace (Ω k))
      (P : ∀ k, Measure (Ω k)) (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
      (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
      (ξ : ∀ k, Fin (n k) → Ω k → ℝ) (hp : ∀ k, 2 ≤ p k),
      IsEllipticalNullArray n p P S u ξ 2 ∧
        (∀ k (j : Fin (p k)), S k j j = 1) ∧
        (∀ k, S k ⟨0, lt_trans Nat.zero_lt_one (hp k)⟩ ⟨1, hp k⟩ ≠ 0) ∧
        (∀ k, stableRank (S k) ≤ 4 * √(p k : ℝ)) := by
  have hp2 : ∀ k, 2 ≤ nullDim k := fun k ↦ le_trans (by decide : 2 ≤ 4) (nullDim_ge_four k)
  refine ⟨nullDim, nullDim, NullSampleSpace, inferInstance, nullRowMeasure gaussRadMeasure,
    fun k ↦ equicorrScatter (nullDim k), nullDir, nullRad (fun _ ↦ 0), hp2,
    isEllipticalNullArray_gaussRad (fun k ↦ posSemidef_equicorrScatter (nullDim k))
      (fun _ _ ↦ by rw [equicorrScatter_diag]; exact one_pos),
    fun k j ↦ equicorrScatter_diag (nullDim k) j, ?_,
    fun k ↦ stableRank_equicorrScatter_le (le_trans (by decide : 1 ≤ 2) (hp2 k))⟩
  intro k
  have hne : (⟨0, lt_trans Nat.zero_lt_one (hp2 k)⟩ : Fin (nullDim k)) ≠ ⟨1, hp2 k⟩ := by simp
  simp only [equicorrScatter, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
    Matrix.of_apply, smul_eq_mul]; norm_num

/-- Intended-domain witness in the diverging-stable-rank regime with `τ = 2`: there exists a
product probability space carrying a Gaussian-radial `IsEllipticalNullArray` with identity scatter
`S_k = 1` such that `stableRank (S_k) / √p_k → ∞`. -/
theorem exists_isEllipticalNullArray_identity_largeRank :
    ∃ (n p : ℕ → ℕ) (Ω : ℕ → Type) (_ : ∀ k, MeasurableSpace (Ω k))
      (P : ∀ k, Measure (Ω k)) (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
      (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
      (ξ : ∀ k, Fin (n k) → Ω k → ℝ),
      IsEllipticalNullArray n p P S u ξ 2 ∧
        (∀ k (j : Fin (p k)), S k j j = 1) ∧
        Tendsto (fun k ↦ stableRank (S k) / √(p k : ℝ)) atTop atTop := by
  refine ⟨nullDim, nullDim, NullSampleSpace, inferInstance, nullRowMeasure gaussRadMeasure,
    fun k ↦ (1 : Matrix (Fin (nullDim k)) (Fin (nullDim k)) ℝ), nullDir, nullRad (fun _ ↦ 0),
    isEllipticalNullArray_gaussRad (fun _ ↦ Matrix.PosSemidef.one) (fun _ _ ↦ by simp),
    fun _ _ ↦ by simp, ?_⟩
  have hsr : ∀ k,
      stableRank (1 : Matrix (Fin (nullDim k)) (Fin (nullDim k)) ℝ) / √(nullDim k : ℝ) =
        √(nullDim k : ℝ) := fun k ↦ by
    have hp_pos : (0 : ℝ) < nullDim k := Nat.cast_pos.mpr (nullDim_pos k)
    have hsqrt_pos : 0 < √(nullDim k : ℝ) := Real.sqrt_pos.mpr hp_pos
    rw [stableRank_def, show nu (1 : Matrix (Fin (nullDim k)) (Fin (nullDim k)) ℝ) 1 =
      (nullDim k : ℝ) by simp [nu_def],
      show nu (1 : Matrix (Fin (nullDim k)) (Fin (nullDim k)) ℝ) 2 =
        (nullDim k : ℝ) by simp [nu_def], divOne_of_ne_zero hp_pos.ne']
    calc (nullDim k : ℝ) ^ 2 / (nullDim k : ℝ) / √(nullDim k : ℝ)
        = (nullDim k : ℝ) / √(nullDim k : ℝ) := by field_simp [hp_pos.ne']
      _ = √(nullDim k : ℝ) := by
          nth_rw 1 [← Real.mul_self_sqrt hp_pos.le]; field_simp [hsqrt_pos.ne']
  simp_rw [hsr]; exact Real.tendsto_sqrt_atTop.comp tendsto_cast_nullDim_atTop

end GaussianRadialWitnesses

/-! ### 3. Non-Parametric Independent-Sum Radial Sufficient Condition -/

section NonparametricRadialSum

private lemma memLp_sqrt_sixteen_of_memLp_eight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf : MemLp f 8 P) : MemLp (fun ω ↦ √(f ω)) 16 P := by
  have hsqrt_meas : AEStronglyMeasurable (fun ω ↦ √(f ω)) P :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hf_lt : (∫⁻ ω, ‖f ω‖ₑ ^ (8 : ℝ) ∂P) < ∞ := by
    have h := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
      ENNReal.toReal_ofNat] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp h
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hsqrt_meas,
    ENNReal.toReal_ofNat]
  have hl_eq : (∫⁻ ω, ‖√(f ω)‖ₑ ^ (16 : ℝ) ∂P) = ∫⁻ ω, ‖f ω‖ₑ ^ (8 : ℝ) ∂P :=
    lintegral_congr fun ω ↦ by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast, ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (hf_nn ω),
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (hf_nn ω),
        show √(f ω) ^ 16 = (√(f ω) ^ 2) ^ 8 by ring, Real.sq_sqrt (hf_nn ω)]
  rw [hl_eq]; exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mpr hf_lt

private lemma eLpNorm_even_rpow_eq_ofReal_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {m : ℕ} (hm : 0 < m) (heven : Even m)
    (hX : MemLp X (m : ℝ≥0∞) P) :
    (eLpNorm X (m : ℝ≥0∞) P) ^ (m : ℝ) = ENNReal.ofReal (∫ ω, X ω ^ m ∂P) := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  have hm_real : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hint : Integrable (fun ω ↦ X ω ^ m) P :=
    (hX.integrable_norm_pow hm.ne').congr (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs, heven.pow_abs])
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 (ENNReal.natCast_ne_top m)
    hX.aestronglyMeasurable, ENNReal.toReal_natCast, ← ENNReal.rpow_mul,
    one_div_mul_cancel hm_real, ENNReal.rpow_one,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ heven.pow_nonneg _)]
  exact lintegral_congr fun ω ↦ by
    rw [ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      heven.pow_abs]

private lemma eLpNorm_two_eq_ofReal_sqrt_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) (hmean : ∫ ω, Y ω ∂P = 0) :
    eLpNorm Y 2 P = ENNReal.ofReal √(Var[Y; P]) := by
  have hsq : (eLpNorm Y 2 P) ^ (2 : ℝ) = ENNReal.ofReal (Var[Y; P]) := by
    simpa only [Nat.cast_ofNat, variance_of_integral_eq_zero hY.aemeasurable hmean] using
      eLpNorm_even_rpow_eq_ofReal_integral (by decide : 0 < 2) (by decide : Even 2) hY
  have hrpow := congrArg (fun x : ℝ≥0∞ ↦ x ^ (1 / 2 : ℝ)) hsq
  rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (variance_nonneg Y P) (by norm_num),
    ← Real.sqrt_eq_rpow] at hrpow; exact hrpow

private lemma eLpNorm_centered_eight_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 8 P) :
    (eLpNorm (fun ω ↦ X ω - ∫ ω', X ω' ∂P) 8 P) ^ (8 : ℝ) ≤
      ENNReal.ofReal (256 * ∫ ω, X ω ^ 8 ∂P) := by
  set m := ∫ ω', X ω' ∂P
  have hconst : eLpNorm (fun _ : Ω ↦ m) 8 P ≤ eLpNorm X 8 P := by
    rw [eLpNorm_const m (by norm_num) (IsProbabilityMeasure.ne_zero P), measure_univ,
      ENNReal.one_rpow, mul_one]
    exact (eNorm_integral_le_lintegral_eNorm X).trans
      ((eLpNorm_one_eq_lintegral_eNorm hX.aestronglyMeasurable).symm.trans_le
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 8)))
  have hle2 : eLpNorm (fun ω ↦ X ω - m) 8 P ≤ 2 * eLpNorm X 8 P :=
    calc eLpNorm (fun ω ↦ X ω - m) 8 P = eLpNorm (X - fun _ ↦ m) 8 P := rfl
      _ ≤ eLpNorm X 8 P + eLpNorm (fun _ ↦ m) 8 P := eLpNorm_sub_le (by norm_num)
      _ ≤ eLpNorm X 8 P + eLpNorm X 8 P := by gcongr
      _ = 2 * eLpNorm X 8 P := (two_mul _).symm
  have hrpow := ENNReal.rpow_le_rpow hle2 (by norm_num : (0 : ℝ) ≤ 8)
  have h8 := eLpNorm_even_rpow_eq_ofReal_integral (by decide : 0 < 8) (by decide : Even 8) hX
  simp only [Nat.cast_ofNat] at h8
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h8,
    show (2 : ℝ≥0∞) ^ (8 : ℝ) = ENNReal.ofReal 256 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)] at hrpow; exact hrpow

/-- Non-parametric sufficient condition for the radial distribution in high-dimensional elliptical
models: if `η_{k, 1}, ..., η_{k, p_k} ≥ 0` are independent random variables in `L⁸(P_k)` with
`(p_k)⁻¹ ∑_j E[η_{k, j}] = 1`, `(p_k)⁻¹ ∑_j Var(η_{k, j}) → τ`, and
`max_j E[η_{k, j}^8] / p_k^5 → 0` as `p_k → ∞`, then `ξ_k := √(∑_j η_{k, j})` satisfies
`ξ_k^2 = ∑_j η_{k, j}`, `ξ_k ∈ L¹⁶(P_k)`, `E[∑_j η_{k, j}] = p_k`,
`Var((∑_j η_{k, j} - p_k) / √p_k) → τ`, and
`‖(∑_j η_{k, j} - p_k) / √p_k‖_{L⁸} / p_k^{1/4} → 0`. -/
theorem tendsto_radial_sum_indep_nonneg {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)] {p : ℕ → ℕ}
    (hp : ∀ k, 0 < p k) (hp_tendsto : Tendsto p atTop atTop)
    {η : ∀ k, Fin (p k) → Ω k → ℝ} (h_indep : ∀ k, iIndepFun (η k) (P k))
    (h_nonneg : ∀ k (j : Fin (p k)) (ω : Ω k), 0 ≤ η k j ω)
    (h_memLp : ∀ k (j : Fin (p k)), MemLp (η k j) 8 (P k))
    (h_mean : ∀ k, (p k : ℝ)⁻¹ * ∑ j : Fin (p k), ∫ ω, η k j ω ∂P k = 1) {τ : ℝ}
    (h_var : Tendsto (fun k ↦ (p k : ℝ)⁻¹ * ∑ j : Fin (p k), Var[η k j; P k]) atTop (𝓝 τ))
    (h_eighth : Tendsto (fun k ↦
      (Finset.univ.sup' ⟨⟨0, hp k⟩, Finset.mem_univ _⟩
        fun j : Fin (p k) ↦ ∫ ω, η k j ω ^ 8 ∂P k) / (p k : ℝ) ^ 5) atTop (𝓝 0)) :
    (∀ k (ω : Ω k), √(∑ j : Fin (p k), η k j ω) ^ 2 = ∑ j : Fin (p k), η k j ω) ∧
      (∀ k, MemLp (fun ω ↦ √(∑ j : Fin (p k), η k j ω)) 16 (P k)) ∧
      (∀ k, ∫ ω, (∑ j : Fin (p k), η k j ω) ∂P k = (p k : ℝ)) ∧
      Tendsto (fun k ↦
        Var[fun ω ↦ ((∑ j : Fin (p k), η k j ω) - (p k : ℝ)) / √(p k : ℝ); P k]) atTop (𝓝 τ) ∧
      Tendsto (fun k ↦
        (eLpNorm (fun ω ↦ ((∑ j : Fin (p k), η k j ω) - (p k : ℝ)) / √(p k : ℝ)) 8 (P k)).toReal /
          (p k : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  have hsum_nn : ∀ k (ω : Ω k), 0 ≤ ∑ j : Fin (p k), η k j ω :=
    fun k ω ↦ Finset.sum_nonneg fun j _ ↦ h_nonneg k j ω
  have hsum_L8 : ∀ k, MemLp (fun ω ↦ ∑ j : Fin (p k), η k j ω) 8 (P k) :=
    fun k ↦ memLp_finsetSum Finset.univ fun j _ ↦ h_memLp k j
  have hsum_L2 : ∀ k, MemLp (fun ω ↦ ∑ j : Fin (p k), η k j ω) 2 (P k) :=
    fun k ↦ (hsum_L8 k).mono_exponent (by norm_num)
  have hsum_int_eq : ∀ k, ∑ j : Fin (p k), ∫ ω, η k j ω ∂P k = (p k : ℝ) := fun k ↦ by
    have hm := h_mean k; field_simp [Nat.cast_ne_zero.mpr (hp k).ne'] at hm; exact hm
  have hint_sum : ∀ k, ∫ ω, (∑ j : Fin (p k), η k j ω) ∂P k = (p k : ℝ) := fun k ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦ (h_memLp k j).integrable (by norm_num),
      hsum_int_eq k]
  have hvar_sum : ∀ k,
      Var[fun ω ↦ ∑ j : Fin (p k), η k j ω; P k] = ∑ j : Fin (p k), Var[η k j; P k] := fun k ↦ by
    rw [show (fun ω ↦ ∑ j : Fin (p k), η k j ω) = ∑ j : Fin (p k), η k j by ext; simp]
    exact IndepFun.variance_sum (fun j _ ↦ (h_memLp k j).mono_exponent (by norm_num))
      fun i _ j _ hij ↦ (h_indep k).indepFun hij
  have hvar_std : ∀ k,
      Var[fun ω ↦ ((∑ j : Fin (p k), η k j ω) - (p k : ℝ)) / √(p k : ℝ); P k] =
        (p k : ℝ)⁻¹ * ∑ j : Fin (p k), Var[η k j; P k] := fun k ↦ by
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (hp k)
    have hfun : (fun ω ↦ ((∑ j : Fin (p k), η k j ω) - (p k : ℝ)) / √(p k : ℝ)) =
        fun ω ↦ (√(p k : ℝ))⁻¹ * ((∑ j : Fin (p k), η k j ω) - (p k : ℝ)) := by ext ω; ring
    rw [hfun, variance_const_mul, variance_sub_const (hsum_L2 k).aestronglyMeasurable,
      inv_pow, Real.sq_sqrt hp_pos.le, hvar_sum k]
  refine ⟨fun k ω ↦ Real.sq_sqrt (hsum_nn k ω),
    fun k ↦ memLp_sqrt_sixteen_of_memLp_eight (hsum_nn k) (hsum_L8 k),
    hint_sum, h_var.congr (fun k ↦ (hvar_std k).symm), ?_⟩
  let C : ℝ := rosenthalExplicitConst * 8
  have hC_nn : 0 ≤ C := mul_nonneg rosenthalExplicitConst_pos.le (by norm_num)
  let M : ℕ → ℝ := fun k ↦
    Finset.univ.sup' ⟨⟨0, hp k⟩, Finset.mem_univ _⟩ fun j : Fin (p k) ↦ ∫ ω, η k j ω ^ 8 ∂P k
  let U : ℕ → ℝ := fun k ↦
    C * (√((p k : ℝ)⁻¹ * ∑ j : Fin (p k), Var[η k j; P k]) * (p k : ℝ) ^ (-(1 / 4 : ℝ)) +
      (256 * (M k / (p k : ℝ) ^ 5)) ^ (1 / 8 : ℝ))
  have hbound : ∀ k : ℕ,
      (eLpNorm (fun ω ↦ ((∑ j : Fin (p k), η k j ω) - (p k : ℝ)) / √(p k : ℝ)) 8 (P k)).toReal /
        (p k : ℝ) ^ (1 / 4 : ℝ) ≤ U k := fun k ↦ by
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (hp k)
    have hsqrt_pos : 0 < √(p k : ℝ) := Real.sqrt_pos.mpr hp_pos
    let v : Fin (p k) → Ω k → ℝ := fun j ω ↦ η k j ω - ∫ ω', η k j ω' ∂P k
    have hv_indep : iIndepFun v (P k) :=
      (h_indep k).comp (fun j x ↦ x - ∫ ω', η k j ω' ∂P k) fun _ ↦ measurable_id.sub_const _
    have hv_mean : ∀ j ∈ (Finset.univ : Finset (Fin (p k))), ∫ ω, v j ω ∂P k = 0 := fun j _ ↦ by
      dsimp only [v]; rw [integral_sub ((h_memLp k j).integrable (by norm_num))
        (integrable_const _), integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_smul, sub_self]
    have h8_eq : ENNReal.ofReal (8 : ℝ) = 8 := by norm_num
    have hv_L8 : ∀ j ∈ (Finset.univ : Finset (Fin (p k))),
        MemLp (v j) (ENNReal.ofReal 8) (P k) := fun j _ ↦
      h8_eq ▸ (h_memLp k j).sub (memLp_const _)
    have hv_sum : (fun ω ↦ ∑ j : Fin (p k), v j ω) =
        fun ω ↦ (∑ j : Fin (p k), η k j ω) - (p k : ℝ) := by
      ext ω; simp only [v, Finset.sum_sub_distrib, hsum_int_eq k]
    have hros := eLpNorm_sum_le_rosenthal_linear (s := Finset.univ) (r := 8) (by norm_num)
      hv_indep hv_mean hv_L8; rw [h8_eq, hv_sum] at hros
    have hY_L2 : MemLp (fun ω ↦ (∑ j : Fin (p k), η k j ω) - (p k : ℝ)) 2 (P k) :=
      ((hsum_L8 k).sub (memLp_const _)).mono_exponent (by norm_num)
    have hY_mean : ∫ ω, ((∑ j : Fin (p k), η k j ω) - (p k : ℝ)) ∂P k = 0 := by
      rw [integral_sub ((hsum_L8 k).integrable (by norm_num)) (integrable_const _), hint_sum k,
        integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, sub_self]
    let Vsum : ℝ := ∑ j : Fin (p k), Var[η k j; P k]
    have hL2_eq : eLpNorm (fun ω ↦ (∑ j : Fin (p k), η k j ω) - (p k : ℝ)) 2 (P k) =
        ENNReal.ofReal √Vsum := by
      rw [eLpNorm_two_eq_ofReal_sqrt_variance hY_L2 hY_mean,
        variance_sub_const (hsum_L2 k).aestronglyMeasurable, hvar_sum k]
    have hM_nn : 0 ≤ M k := le_trans (integral_nonneg fun _ ↦ by positivity)
      (Finset.le_sup' (fun j : Fin (p k) ↦ ∫ ω, η k j ω ^ 8 ∂P k) (Finset.mem_univ ⟨0, hp k⟩))
    have hL8_sum_le : (∑ j : Fin (p k), (eLpNorm (v j) 8 (P k)) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤
        ENNReal.ofReal ((256 * (p k : ℝ) * M k) ^ (1 / 8 : ℝ)) := by
      have hterm_le : ∀ j : Fin (p k),
          (eLpNorm (v j) 8 (P k)) ^ (8 : ℝ) ≤ ENNReal.ofReal (256 * M k) := fun j ↦
        (eLpNorm_centered_eight_rpow_le (h_memLp k j)).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i : Fin (p k) ↦ ∫ ω, η k i ω ^ 8 ∂P k)
            (Finset.mem_univ j)) (by norm_num)))
      have hsum_le : ∑ j : Fin (p k), (eLpNorm (v j) 8 (P k)) ^ (8 : ℝ) ≤
          ENNReal.ofReal (256 * (p k : ℝ) * M k) :=
        calc ∑ j : Fin (p k), (eLpNorm (v j) 8 (P k)) ^ (8 : ℝ)
            ≤ ∑ _j : Fin (p k), ENNReal.ofReal (256 * M k) := Finset.sum_le_sum fun j _ ↦ hterm_le j
          _ = ENNReal.ofReal (p k : ℝ) * ENNReal.ofReal (256 * M k) := by
              simp [ENNReal.ofReal_natCast]
          _ = ENNReal.ofReal (256 * (p k : ℝ) * M k) := by
              rw [← ENNReal.ofReal_mul hp_pos.le]; ring_nf
      exact (ENNReal.rpow_le_rpow hsum_le (by norm_num)).trans_eq
        (ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 8))
    have hmax_le :
        max (eLpNorm (fun ω ↦ (∑ j : Fin (p k), η k j ω) - (p k : ℝ)) 2 (P k))
          ((∑ j : Fin (p k), (eLpNorm (v j) 8 (P k)) ^ (8 : ℝ)) ^ (1 / 8 : ℝ)) ≤
        ENNReal.ofReal (√Vsum + (256 * (p k : ℝ) * M k) ^ (1 / 8 : ℝ)) := by
      rw [hL2_eq]; exact max_le (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity)))
        (hL8_sum_le.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (Real.sqrt_nonneg _))))
    have hY_norm_le :
        (eLpNorm (fun ω ↦ (∑ j : Fin (p k), η k j ω) - (p k : ℝ)) 8 (P k)).toReal ≤
          C * (√Vsum + (256 * (p k : ℝ) * M k) ^ (1 / 8 : ℝ)) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hros.trans (mul_le_mul_of_nonneg_left hmax_le
        bot_le)).trans_eq (ENNReal.ofReal_mul hC_nn).symm)).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hC_nn (by positivity)))
    have hsmul : (fun ω ↦ ((∑ j : Fin (p k), η k j ω) - (p k : ℝ)) / √(p k : ℝ)) =
        (√(p k : ℝ))⁻¹ • fun ω ↦ (∑ j : Fin (p k), η k j ω) - (p k : ℝ) := by
      ext ω; simp [div_eq_inv_mul]
    rw [hsmul, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hsqrt_pos)]
    have hscale1 : √Vsum / (√(p k : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ)) =
        √((p k : ℝ)⁻¹ * Vsum) * (p k : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_mul (inv_nonneg.mpr hp_pos.le), Real.sqrt_inv,
        div_mul_eq_div_div, div_eq_inv_mul, div_eq_mul_inv, Real.rpow_neg hp_pos.le]; ring
    have hden_rpow : √(p k : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ) = ((p k : ℝ) ^ 6) ^ (1 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos, ← Real.rpow_natCast (p k : ℝ) 6,
        ← Real.rpow_mul hp_pos.le]; norm_num
    have hscale2 : (256 * (p k : ℝ) * M k) ^ (1 / 8 : ℝ) /
        (√(p k : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ)) = (256 * (M k / (p k : ℝ) ^ 5)) ^ (1 / 8 : ℝ) := by
      rw [hden_rpow, ← Real.div_rpow (by positivity) (by positivity)]
      congr 1; field_simp [hp_pos.ne']
    calc (√(p k : ℝ))⁻¹ *
            (eLpNorm (fun ω ↦ (∑ j : Fin (p k), η k j ω) - (p k : ℝ)) 8 (P k)).toReal /
            (p k : ℝ) ^ (1 / 4 : ℝ)
        ≤ (√(p k : ℝ))⁻¹ * (C * (√Vsum + (256 * (p k : ℝ) * M k) ^ (1 / 8 : ℝ))) /
            (p k : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = C * (√Vsum / (√(p k : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ)) +
            (256 * (p k : ℝ) * M k) ^ (1 / 8 : ℝ) / (√(p k : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ))) := by
          field_simp [hsqrt_pos.ne', (Real.rpow_pos_of_pos hp_pos (1 / 4 : ℝ)).ne']
      _ = U k := by rw [hscale1, hscale2]
  have hp_cast_tendsto : Tendsto (fun k ↦ (p k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp_tendsto
  have htend1 : Tendsto (fun k ↦
      √((p k : ℝ)⁻¹ * ∑ j : Fin (p k), Var[η k j; P k]) * (p k : ℝ) ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp h_var).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hp_cast_tendsto)
  have htend2 : Tendsto (fun k ↦ (256 * (M k / (p k : ℝ) ^ 5)) ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
    have h256 : Tendsto (fun k ↦ 256 * (M k / (p k : ℝ) ^ 5)) atTop (𝓝 0) := by
      simpa only [mul_zero] using h_eighth.const_mul 256
    simpa [Function.comp_def] using
      (Real.continuousAt_rpow_const 0 (1 / 8 : ℝ) (Or.inr (by norm_num))).tendsto.comp h256
  have htendU : Tendsto U atTop (𝓝 0) := by
    simpa only [U, add_zero, mul_zero] using (htend1.add htend2).const_mul C
  exact squeeze_zero (fun _ ↦ div_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hbound htendU

end NonparametricRadialSum

/-! ### 4. Integer-Order Moment Ratios and Counterexample to Shifted `r_{l - 1}` -/

section ShiftedMomentRatioCounterexample

/-- Extended moment ratio `r_m = E[ξ ^ (2m)] / E[‖z‖ ^ (2m)]` for all integer orders `m : ℤ` and
`z ~ N(0, I_p)`, defined via real powers `Real.rpow`. -/
def ellipticalRatioInt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℕ) (ξ : Ω → ℝ)
    (m : ℤ) : ℝ :=
  (∫ ω, (ξ ω) ^ (2 * (m : ℝ)) ∂P) /
    (∫ z : EuclideanSpace ℝ (Fin p), ‖z‖ ^ (2 * (m : ℝ)) ∂stdGaussian (EuclideanSpace ℝ (Fin p)))

theorem ellipticalRatioInt_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℕ)
    (ξ : Ω → ℝ) (m : ℤ) :
    ellipticalRatioInt P p ξ m = (∫ ω, (ξ ω) ^ (2 * (m : ℝ)) ∂P) /
      (∫ z : EuclideanSpace ℝ (Fin p),
        ‖z‖ ^ (2 * (m : ℝ)) ∂stdGaussian (EuclideanSpace ℝ (Fin p))) := by rfl

/-- For nonnegative radial variables and natural orders `m : ℕ`, `ellipticalRatioInt P p ξ (m : ℤ)`
agrees with `ellipticalRatio P p ξ m`. -/
theorem ellipticalRatioInt_natCast {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℕ)
    {ξ : Ω → ℝ} (hξ : ∀ ω, 0 ≤ ξ ω) (m : ℕ) :
    ellipticalRatioInt P p ξ (m : ℤ) = ellipticalRatio P p ξ m := by
  rw [ellipticalRatioInt_def, ellipticalRatio_def,
    show (2 : ℝ) * ((m : ℤ) : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring]
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      have := hξ ω; exact Real.rpow_natCast (ξ ω) (2 * m))
  · exact integral_congr_ae (Eventually.of_forall fun z ↦ Real.rpow_natCast ‖z‖ (2 * m))

private lemma integrable_and_integral_norm_rpow_neg_two_stdGaussian {p : ℕ} (hp : 4 ≤ p) :
    Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ ‖z‖ ^ (-2 : ℝ))
        (stdGaussian (EuclideanSpace ℝ (Fin p))) ∧
      ∫ z : EuclideanSpace ℝ (Fin p), ‖z‖ ^ (-2 : ℝ)
          ∂stdGaussian (EuclideanSpace ℝ (Fin p)) = 1 / ((p : ℝ) - 2) := by
  set E := EuclideanSpace ℝ (Fin p)
  have hp_real : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hq_gt : -((p : ℝ) / 2) < (-1 : ℝ) := by linarith
  have hmap := TauCeti.Probability.stdGaussian_map_norm_sq E
  rw [show (Module.finrank ℝ E : ℝ) = p by simp [E]] at hmap
  have hchi_int : Integrable (fun x : ℝ ↦ x ^ (-1 : ℝ)) (TauCeti.Probability.chiSquaredMeasure p) :=
    (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hp_pos (-1)).mpr hq_gt
  have hnorm_sq_meas : Measurable (fun z : E ↦ ‖z‖ ^ 2) := by fun_prop
  have hrpow_meas : Measurable (fun x : ℝ ↦ x ^ (-1 : ℝ)) := measurable_id.pow_const (-1 : ℝ)
  have hfun_eq : (fun z : E ↦ ‖z‖ ^ (-2 : ℝ)) = fun z : E ↦ (‖z‖ ^ 2) ^ (-1 : ℝ) := by
    ext z; rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg z)]; norm_num
  have hint_gauss : Integrable (fun z : E ↦ ‖z‖ ^ (-2 : ℝ)) (stdGaussian E) := by
    rw [hfun_eq]; rw [← hmap] at hchi_int
    exact (integrable_map_measure hrpow_meas.aestronglyMeasurable hnorm_sq_meas.aemeasurable).mp
      hchi_int
  refine ⟨hint_gauss, ?_⟩
  rw [hfun_eq, ← integral_map hnorm_sq_meas.aemeasurable hrpow_meas.aestronglyMeasurable, hmap,
    TauCeti.Probability.integral_rpow_chiSquaredMeasure hp_pos hq_gt]
  have harg_pos : 0 < (p : ℝ) / 2 - 1 := by linarith
  have hgam_pos : 0 < Real.Gamma ((p : ℝ) / 2 - 1) := Real.Gamma_pos_of_pos harg_pos
  have hgam_step : Real.Gamma ((p : ℝ) / 2) =
      ((p : ℝ) / 2 - 1) * Real.Gamma ((p : ℝ) / 2 - 1) := by
    conv_lhs => rw [show (p : ℝ) / 2 = ((p : ℝ) / 2 - 1) + 1 by ring,
      Real.Gamma_add_one harg_pos.ne']
  rw [show (p : ℝ) / 2 + (-1 : ℝ) = (p : ℝ) / 2 - 1 by ring, hgam_step,
    show (2 : ℝ) ^ (-1 : ℝ) = (1 / 2 : ℝ) by norm_num,
    div_eq_div_iff (mul_ne_zero harg_pos.ne' hgam_pos.ne') (by linarith : (p : ℝ) - 2 ≠ 0)]; ring

private def twoPointWeight (k : ℕ) : ℝ := ((nullDim k : ℝ) ^ 3)⁻¹
private def twoPointSmall (k : ℕ) : ℝ := ((nullDim k : ℝ) ^ 5)⁻¹
private def twoPointLarge (k : ℕ) : ℝ :=
  √(((nullDim k : ℝ) - twoPointWeight k * twoPointSmall k ^ 2) / (1 - twoPointWeight k))
private def twoPointRadMeasure (k : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - twoPointWeight k) • Measure.dirac (twoPointLarge k) +
    ENNReal.ofReal (twoPointWeight k) • Measure.dirac (twoPointSmall k)

private lemma twoPoint_basic_bounds (k : ℕ) :
    (4 : ℝ) ≤ (nullDim k : ℝ) ∧ 0 < twoPointWeight k ∧ twoPointWeight k ≤ 1 / 64 ∧
      1 / 2 ≤ 1 - twoPointWeight k ∧ 0 < twoPointSmall k ∧ twoPointSmall k < 1 ∧
      1 < twoPointLarge k ∧ twoPointSmall k ≤ twoPointLarge k := by
  have hp4 : (4 : ℝ) ≤ (nullDim k : ℝ) := Nat.ofNat_le_cast.mpr (nullDim_ge_four k)
  have hw_pos : 0 < twoPointWeight k := by dsimp only [twoPointWeight]; positivity
  have hw_le : twoPointWeight k ≤ 1 / 64 := by
    dsimp only [twoPointWeight]; rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
      ((by norm_num : (64 : ℝ) = (4 : ℝ) ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) hp4 3))
  have h1w : 1 / 2 ≤ 1 - twoPointWeight k := by linarith
  have hb_pos : 0 < twoPointSmall k := by dsimp only [twoPointSmall]; positivity
  have hb_lt : twoPointSmall k < 1 := by
    dsimp only [twoPointSmall]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith : (1 : ℝ) < (nullDim k : ℝ))
      (by decide : 5 ≠ 0))
  have ha_sq_gt :
      1 < ((nullDim k : ℝ) - twoPointWeight k * twoPointSmall k ^ 2) / (1 - twoPointWeight k) := by
    rw [one_lt_div (by linarith)]; have : twoPointSmall k ^ 2 < 1 := by nlinarith
    nlinarith
  have ha_gt : 1 < twoPointLarge k :=
    (Real.lt_sqrt zero_le_one).mpr (by simpa only [one_pow] using ha_sq_gt)
  exact ⟨hp4, hw_pos, hw_le, h1w, hb_pos, hb_lt, ha_gt, le_of_lt (hb_lt.trans ha_gt)⟩

private lemma twoPointLarge_sq (k : ℕ) :
    twoPointLarge k ^ 2 =
      ((nullDim k : ℝ) - twoPointWeight k * twoPointSmall k ^ 2) / (1 - twoPointWeight k) := by
  obtain ⟨hp4, hw_pos, hw_le, _, _, hb_lt, _, _⟩ := twoPoint_basic_bounds k
  have hnum_nn : 0 ≤ (nullDim k : ℝ) - twoPointWeight k * twoPointSmall k ^ 2 := by
    have : twoPointSmall k ^ 2 < 1 := by nlinarith
    nlinarith
  exact Real.sq_sqrt (div_nonneg hnum_nn (by linarith))

private lemma twoPointLarge_sq_sub_le (k : ℕ) :
    0 ≤ twoPointLarge k ^ 2 - (nullDim k : ℝ) ∧
      twoPointLarge k ^ 2 - (nullDim k : ℝ) ≤ 2 / (nullDim k : ℝ) ^ 2 := by
  obtain ⟨hp4, hw_pos, _, h1w, hb_pos, hb_lt, _, _⟩ := twoPoint_basic_bounds k
  have h1w_pos : 0 < 1 - twoPointWeight k := by linarith
  have hdiff : twoPointLarge k ^ 2 - (nullDim k : ℝ) =
      twoPointWeight k * ((nullDim k : ℝ) - twoPointSmall k ^ 2) / (1 - twoPointWeight k) := by
    rw [twoPointLarge_sq k]; field_simp [h1w_pos.ne']; ring
  set p : ℝ := (nullDim k : ℝ); rw [hdiff]
  refine ⟨div_nonneg (mul_nonneg hw_pos.le (sub_nonneg.mpr (by nlinarith))) h1w_pos.le, ?_⟩
  have hdiv_le : twoPointWeight k * (p - twoPointSmall k ^ 2) / (1 - twoPointWeight k) ≤
      2 * (twoPointWeight k * p) := by
    rw [div_le_iff₀ h1w_pos]
    have hwp_nn : 0 ≤ twoPointWeight k * p := mul_nonneg hw_pos.le (by linarith)
    nlinarith [sq_nonneg (twoPointSmall k), mul_le_mul_of_nonneg_left h1w hwp_nn]
  refine hdiv_le.trans_eq ?_; have hp_ne : p ≠ 0 := by linarith
  rw [show twoPointWeight k = (p ^ 3)⁻¹ from rfl]; field_simp [hp_ne]

private lemma isProb_twoPointRadMeasure (k : ℕ) : IsProbabilityMeasure (twoPointRadMeasure k) := by
  obtain ⟨_, hw_pos, hw_le, _, _, _, _, _⟩ := twoPoint_basic_bounds k
  have h1w_nn : 0 ≤ 1 - twoPointWeight k := by linarith
  refine ⟨?_⟩; simp only [twoPointRadMeasure, add_apply, smul_apply, Measure.dirac_apply' _
    MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add h1w_nn hw_pos.le]; norm_num
private lemma ae_ge_small_twoPointRadMeasure (k : ℕ) :
    ∀ᵐ r ∂(twoPointRadMeasure k), twoPointSmall k ≤ r := by
  obtain ⟨_, _, _, _, _, _, _, hba⟩ := twoPoint_basic_bounds k
  rw [Filter.Eventually, mem_ae_iff]; simp [twoPointRadMeasure, hba]
private lemma integrable_twoPointRadMeasure (f : ℝ → ℝ) (k : ℕ) :
    Integrable f (twoPointRadMeasure k) :=
  ((integrable_dirac (a := twoPointLarge k) eNorm_lt_top).smul_measure
    ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (a := twoPointSmall k) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_twoPointRadMeasure (f : ℝ → ℝ) (k : ℕ) :
    ∫ r : ℝ, f r ∂(twoPointRadMeasure k) =
      (1 - twoPointWeight k) * f (twoPointLarge k) + twoPointWeight k * f (twoPointSmall k) := by
  obtain ⟨_, hw_pos, hw_le, _, _, _, _, _⟩ := twoPoint_basic_bounds k
  have h1w_nn : 0 ≤ 1 - twoPointWeight k := by linarith
  have hi_a := (integrable_dirac (a := twoPointLarge k) (f := f) eNorm_lt_top).smul_measure
    (c := ENNReal.ofReal (1 - twoPointWeight k)) ENNReal.ofReal_ne_top
  have hi_b := (integrable_dirac (a := twoPointSmall k) (f := f) eNorm_lt_top).smul_measure
    (c := ENNReal.ofReal (twoPointWeight k)) ENNReal.ofReal_ne_top
  dsimp only [twoPointRadMeasure]
  rw [integral_add_measure hi_a hi_b, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal h1w_nn, ENNReal.toReal_ofReal hw_pos.le,
    smul_eq_mul, smul_eq_mul]

private lemma lintegral_enorm_pow_twoPoint {f : ℝ → ℝ} {m : ℕ} (k : ℕ) :
    ∫⁻ r, ‖f r‖ₑ ^ (m : ℝ) ∂(twoPointRadMeasure k) =
      ENNReal.ofReal ((1 - twoPointWeight k) * |f (twoPointLarge k)| ^ m +
        twoPointWeight k * |f (twoPointSmall k)| ^ m) := by
  obtain ⟨_, hw_pos, hw_le, _, _, _, _, _⟩ := twoPoint_basic_bounds k
  have h1w_nn : 0 ≤ 1 - twoPointWeight k := by linarith
  have heq : (fun r : ℝ ↦ ‖f r‖ₑ ^ (m : ℝ)) = fun r ↦ ENNReal.ofReal (|f r| ^ m) := by
    ext r; rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_pow (abs_nonneg _)]
  rw [heq]; dsimp only [twoPointRadMeasure]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac]; simp only [smul_eq_mul]
  rw [← ENNReal.ofReal_mul h1w_nn, ← ENNReal.ofReal_mul hw_pos.le,
    ← ENNReal.ofReal_add (mul_nonneg h1w_nn (pow_nonneg (abs_nonneg _) m))
      (mul_nonneg hw_pos.le (pow_nonneg (abs_nonneg _) m))]

private lemma memLp_nat_twoPointRadMeasure {f : ℝ → ℝ} (hf : Measurable f) {m : ℕ} (hm : 0 < m)
    (k : ℕ) : MemLp f (m : ℝ≥0∞) (twoPointRadMeasure k) := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 (ENNReal.natCast_ne_top m)
    hf.aestronglyMeasurable, ENNReal.toReal_natCast, lintegral_enorm_pow_twoPoint]
  exact ENNReal.rpow_lt_top_iff_of_pos (by positivity) |>.mpr ENNReal.ofReal_lt_top
private lemma eLpNorm_nat_twoPointRadMeasure {f : ℝ → ℝ} (hf : Measurable f) {m : ℕ} (hm : 0 < m)
    (k : ℕ) : (eLpNorm f (m : ℝ≥0∞) (twoPointRadMeasure k)).toReal =
      ((1 - twoPointWeight k) * |f (twoPointLarge k)| ^ m +
        twoPointWeight k * |f (twoPointSmall k)| ^ m) ^ (1 / (m : ℝ)) := by
  obtain ⟨_, hw_pos, hw_le, _, _, _, _, _⟩ := twoPoint_basic_bounds k
  have h1w_nn : 0 ≤ 1 - twoPointWeight k := by linarith
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 (ENNReal.natCast_ne_top m)
    hf.aestronglyMeasurable, ENNReal.toReal_natCast, lintegral_enorm_pow_twoPoint,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (add_nonneg
      (mul_nonneg h1w_nn (pow_nonneg (abs_nonneg _) m))
      (mul_nonneg hw_pos.le (pow_nonneg (abs_nonneg _) m)))]
private lemma integral_sq_twoPointRadMeasure (k : ℕ) :
    ∫ r : ℝ, r ^ 2 ∂(twoPointRadMeasure k) = (nullDim k : ℝ) := by
  obtain ⟨_, _, hw_le, _, _, _, _, _⟩ := twoPoint_basic_bounds k
  have h1w_ne : 1 - twoPointWeight k ≠ 0 := by linarith
  rw [integral_twoPointRadMeasure (fun r ↦ r ^ 2) k, twoPointLarge_sq k]; field_simp [h1w_ne]; ring

private lemma tendsto_var_twoPointRadMeasure :
    Tendsto (fun k ↦
      Var[fun r : ℝ ↦ (r ^ 2 - (nullDim k : ℝ)) / √(nullDim k : ℝ); twoPointRadMeasure k])
      atTop (𝓝 0) := by
  have hbound : ∀ k : ℕ,
      Var[fun r : ℝ ↦ (r ^ 2 - (nullDim k : ℝ)) / √(nullDim k : ℝ); twoPointRadMeasure k] ≤
        2 * (nullDim k : ℝ) ^ (-2 : ℝ) := fun k ↦ by
    obtain ⟨hp4, hw_pos, hw_le, _, _, hb_lt, _, _⟩ := twoPoint_basic_bounds k
    obtain ⟨ha_nn, ha_le⟩ := twoPointLarge_sq_sub_le k
    have hprob := isProb_twoPointRadMeasure k; set p : ℝ := (nullDim k : ℝ)
    have hp_pos : 0 < p := by linarith
    have h1w_nn : 0 ≤ 1 - twoPointWeight k := by linarith
    have h1w_le : 1 - twoPointWeight k ≤ 1 := by linarith
    let g : ℝ → ℝ := fun r ↦ (r ^ 2 - p) / √p
    have hmean0 : ∫ r : ℝ, g r ∂(twoPointRadMeasure k) = 0 := by
      dsimp only [g]; rw [integral_div, integral_sub
        (integrable_twoPointRadMeasure (fun r ↦ r ^ 2) k) (integrable_const _),
        integral_sq_twoPointRadMeasure k, show (nullDim k : ℝ) = p from rfl]; simp
    rw [variance_of_integral_eq_zero (by fun_prop) hmean0,
      integral_twoPointRadMeasure (fun r ↦ g r ^ 2) k]
    dsimp only [g]; rw [div_pow, div_pow, Real.sq_sqrt hp_pos.le]
    have ha_sq_le : (twoPointLarge k ^ 2 - p) ^ 2 ≤ 4 / p ^ 4 :=
      (pow_le_pow_left₀ ha_nn ha_le 2).trans_eq (by ring)
    have hb_sq_le : (twoPointSmall k ^ 2 - p) ^ 2 ≤ p ^ 2 := by
      rw [sq_le_sq, abs_of_pos hp_pos, abs_le]
      exact ⟨by nlinarith [sq_nonneg (twoPointSmall k)], by nlinarith⟩
    have hterm1 : (1 - twoPointWeight k) * ((twoPointLarge k ^ 2 - p) ^ 2 / p) ≤ 1 / p ^ 2 := by
      have hp3 : 4 * p ^ 2 ≤ p ^ 5 :=
        (mul_le_mul_of_nonneg_right hp4 (sq_nonneg p)).trans
          ((by ring : p * p ^ 2 = p ^ 3).le.trans (pow_le_pow_right₀ (by linarith) (by decide)))
      calc (1 - twoPointWeight k) * ((twoPointLarge k ^ 2 - p) ^ 2 / p)
          ≤ 1 * ((4 / p ^ 4) / p) := by gcongr
        _ = 4 / p ^ 5 := by ring
        _ ≤ 1 / p ^ 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hterm2 : twoPointWeight k * ((twoPointSmall k ^ 2 - p) ^ 2 / p) ≤ 1 / p ^ 2 :=
      calc twoPointWeight k * ((twoPointSmall k ^ 2 - p) ^ 2 / p)
          ≤ twoPointWeight k * (p ^ 2 / p) := by gcongr
        _ = 1 / p ^ 2 := by rw [show twoPointWeight k = (p ^ 3)⁻¹ from rfl]; field_simp [hp_pos.ne']
    refine (add_le_add hterm1 hterm2).trans_eq ?_
    rw [show 1 / p ^ 2 + 1 / p ^ 2 = 2 / p ^ 2 by ring, div_eq_mul_inv, ← Real.rpow_two,
      ← Real.rpow_neg hp_pos.le]
  have htend : Tendsto (fun k ↦ 2 * (nullDim k : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
        tendsto_cast_nullDim_atTop).const_mul 2
  exact squeeze_zero (fun _ ↦ variance_nonneg _ _) hbound htend

private lemma tendsto_eighth_twoPointRadMeasure :
    Tendsto (fun k ↦
      (eLpNorm (fun r : ℝ ↦ (r ^ 2 - (nullDim k : ℝ)) / √(nullDim k : ℝ)) 8
        (twoPointRadMeasure k)).toReal / (nullDim k : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  have hbound : ∀ k : ℕ,
      (eLpNorm (fun r : ℝ ↦ (r ^ 2 - (nullDim k : ℝ)) / √(nullDim k : ℝ)) 8
        (twoPointRadMeasure k)).toReal / (nullDim k : ℝ) ^ (1 / 4 : ℝ) ≤
        (2 : ℝ) ^ (1 / 8 : ℝ) * (nullDim k : ℝ) ^ (-(1 / 8 : ℝ)) := fun k ↦ by
    obtain ⟨hp4, hw_pos, _, _, _, hb_lt, _, _⟩ := twoPoint_basic_bounds k
    obtain ⟨ha_nn, ha_le⟩ := twoPointLarge_sq_sub_le k
    set p : ℝ := (nullDim k : ℝ); have hp_pos : 0 < p := by linarith
    have hsqrt_pos : 0 < √p := Real.sqrt_pos.mpr hp_pos
    have hsqrt_ge1 : 1 ≤ √p := Real.one_le_sqrt.mpr (by linarith)
    have h1w_le : 1 - twoPointWeight k ≤ 1 := by linarith
    let g : ℝ → ℝ := fun r ↦ (r ^ 2 - p) / √p
    have he8 := eLpNorm_nat_twoPointRadMeasure (f := g) (by fun_prop) (by decide : 0 < 8) k
    simp only [Nat.cast_ofNat] at he8; rw [he8]
    have hga_le1 : |g (twoPointLarge k)| ≤ 1 := by
      dsimp only [g]; rw [abs_div, abs_of_nonneg ha_nn, abs_of_pos hsqrt_pos, div_le_one hsqrt_pos]
      have h2p2 : 2 / p ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    have hgb_le : |g (twoPointSmall k)| ≤ √p := by
      dsimp only [g]; rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos,
        Real.mul_self_sqrt hp_pos.le, abs_le]
      exact ⟨by nlinarith [sq_nonneg (twoPointSmall k)], by nlinarith⟩
    have hgb8 : |g (twoPointSmall k)| ^ 8 ≤ p ^ 4 :=
      (pow_le_pow_left₀ (abs_nonneg _) hgb_le 8).trans_eq
        (by rw [show (√p) ^ 8 = ((√p) ^ 2) ^ 4 by ring, Real.sq_sqrt hp_pos.le])
    have hsum_le : (1 - twoPointWeight k) * |g (twoPointLarge k)| ^ 8 +
        twoPointWeight k * |g (twoPointSmall k)| ^ 8 ≤ 2 * p := by
      have ht1 : (1 - twoPointWeight k) * |g (twoPointLarge k)| ^ 8 ≤ 1 :=
        (mul_le_mul h1w_le (pow_le_one₀ (abs_nonneg _) hga_le1)
          (pow_nonneg (abs_nonneg _) 8) zero_le_one).trans_eq (mul_one 1)
      have ht2 : twoPointWeight k * |g (twoPointSmall k)| ^ 8 ≤ p :=
        (mul_le_mul_of_nonneg_left hgb8 hw_pos.le).trans_eq
          (by rw [show twoPointWeight k = (p ^ 3)⁻¹ from rfl]; field_simp [hp_pos.ne'])
      linarith
    have h1w_nn : 0 ≤ 1 - twoPointWeight k := by linarith
    have hrpow_le : ((1 - twoPointWeight k) * |g (twoPointLarge k)| ^ 8 +
        twoPointWeight k * |g (twoPointSmall k)| ^ 8) ^ (1 / 8 : ℝ) ≤
          (2 : ℝ) ^ (1 / 8 : ℝ) * p ^ (1 / 8 : ℝ) :=
      (Real.rpow_le_rpow (by positivity) hsum_le (by norm_num)).trans_eq
        (Real.mul_rpow zero_le_two hp_pos.le)
    calc _ / p ^ (1 / 4 : ℝ)
        ≤ ((2 : ℝ) ^ (1 / 8 : ℝ) * p ^ (1 / 8 : ℝ)) / p ^ (1 / 4 : ℝ) :=
          div_le_div_of_nonneg_right hrpow_le (Real.rpow_nonneg hp_pos.le _)
      _ = (2 : ℝ) ^ (1 / 8 : ℝ) * (p ^ (1 / 8 : ℝ) * p ^ (-(1 / 4 : ℝ))) := by
          rw [div_eq_mul_inv, mul_assoc, Real.rpow_neg hp_pos.le]
      _ = (2 : ℝ) ^ (1 / 8 : ℝ) * p ^ (-(1 / 8 : ℝ)) := by rw [← Real.rpow_add hp_pos]; norm_num
  have htend : Tendsto (fun k ↦ (2 : ℝ) ^ (1 / 8 : ℝ) * (nullDim k : ℝ) ^ (-(1 / 8 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        tendsto_cast_nullDim_atTop).const_mul ((2 : ℝ) ^ (1 / 8 : ℝ))
  exact squeeze_zero (fun _ ↦ div_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hbound htend

private lemma twoPoint_ratio_nat_bounds (k m : ℕ) :
    let rInt := ellipticalRatioInt (nullRowMeasure twoPointRadMeasure k) (nullDim k)
      (nullRad twoPointSmall k ⟨0, nullDim_pos k⟩)
    0 ≤ rInt (m : ℤ) ∧ rInt (m : ℤ) ≤ (2 : ℝ) ^ m := by
  intro rInt; obtain ⟨hp4, hw_pos, hw_le, _, hb_pos, hb_lt, _, _⟩ := twoPoint_basic_bounds k
  obtain ⟨_, ha_le⟩ := twoPointLarge_sq_sub_le k
  have h1w_nn : 0 ≤ 1 - twoPointWeight k := by linarith
  have hnn : ∀ ω, 0 ≤ nullRad twoPointSmall k ⟨0, nullDim_pos k⟩ ω :=
    fun _ ↦ hb_pos.le.trans (le_max_left _ _)
  dsimp only [rInt]; rw [ellipticalRatioInt_natCast _ _ hnn m]
  refine ⟨ellipticalRatio_nonneg _ _ _ m, ?_⟩; rw [ellipticalRatio_def]
  have hid := (identDistrib_nullRad_id isProb_twoPointRadMeasure
    ae_ge_small_twoPointRadMeasure k ⟨0, nullDim_pos k⟩).comp (measurable_id.pow_const (2 * m))
  have hnum_eq : ∫ ω, nullRad twoPointSmall k ⟨0, nullDim_pos k⟩ ω ^ (2 * m)
      ∂nullRowMeasure twoPointRadMeasure k = (1 - twoPointWeight k) * (twoPointLarge k ^ 2) ^ m +
        twoPointWeight k * (twoPointSmall k ^ 2) ^ m := by
    have hid_int := hid.integral_eq; dsimp only [Function.comp_def, id_eq] at hid_int
    rw [hid_int, integral_twoPointRadMeasure (fun r ↦ r ^ (2 * m)) k, pow_mul, pow_mul]
  set p : ℝ := (nullDim k : ℝ)
  have ha2_le : twoPointLarge k ^ 2 ≤ 2 * p := by
    have : 2 / p ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have ha2m : (twoPointLarge k ^ 2) ^ m ≤ (2 * p) ^ m := pow_le_pow_left₀ (sq_nonneg _) ha2_le m
  have hb2m : (twoPointSmall k ^ 2) ^ m ≤ (2 * p) ^ m :=
    pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) m
  have hnum_le : ∫ ω, nullRad twoPointSmall k ⟨0, nullDim_pos k⟩ ω ^ (2 * m)
      ∂nullRowMeasure twoPointRadMeasure k ≤ (2 : ℝ) ^ m * p ^ m := by
    rw [hnum_eq]; exact (add_le_add (mul_le_mul_of_nonneg_left ha2m h1w_nn)
      (mul_le_mul_of_nonneg_left hb2m hw_pos.le)).trans_eq (by rw [← mul_pow]; ring)
  rw [div_le_iff₀ (integral_norm_pow_two_mul_stdGaussian_pos (nullDim_pos k) m)]
  exact hnum_le.trans (mul_le_mul_of_nonneg_left
    (card_pow_le_integral_norm_pow_two_mul_stdGaussian (nullDim_pos k) m) (by positivity))

private lemma twoPoint_ratio_neg_one_ge (k : ℕ) :
    (nullDim k : ℝ) ^ 7 * ((nullDim k : ℝ) - 2) ≤
      ellipticalRatioInt (nullRowMeasure twoPointRadMeasure k) (nullDim k)
        (nullRad twoPointSmall k ⟨0, nullDim_pos k⟩) (-1) := by
  obtain ⟨hp4, hw_pos, hw_le, _, _, _, ha_gt, _⟩ := twoPoint_basic_bounds k
  obtain ⟨_, hden_eq⟩ := integrable_and_integral_norm_rpow_neg_two_stdGaussian (nullDim_ge_four k)
  rw [ellipticalRatioInt_def, show (2 : ℝ) * ((-1 : ℤ) : ℝ) = -2 by norm_num, hden_eq]
  have hid := (identDistrib_nullRad_id isProb_twoPointRadMeasure
    ae_ge_small_twoPointRadMeasure k ⟨0, nullDim_pos k⟩).comp (measurable_id.pow_const (-2 : ℝ))
  have hnum_eq : ∫ ω, nullRad twoPointSmall k ⟨0, nullDim_pos k⟩ ω ^ (-2 : ℝ)
      ∂nullRowMeasure twoPointRadMeasure k = (1 - twoPointWeight k) * twoPointLarge k ^ (-2 : ℝ) +
        twoPointWeight k * twoPointSmall k ^ (-2 : ℝ) := by
    have hid_int := hid.integral_eq; dsimp only [Function.comp_def, id_eq] at hid_int
    rw [hid_int, integral_twoPointRadMeasure (fun r ↦ r ^ (-2 : ℝ)) k]
  set p : ℝ := (nullDim k : ℝ); have hp_pos : 0 < p := by linarith
  have hp2_pos : 0 < p - 2 := by linarith
  have h1w_nn : 0 ≤ 1 - twoPointWeight k := by linarith
  have hnum_ge : p ^ 7 ≤ ∫ ω, nullRad twoPointSmall k ⟨0, nullDim_pos k⟩ ω ^ (-2 : ℝ)
      ∂nullRowMeasure twoPointRadMeasure k := by
    rw [hnum_eq]
    have ht1_nn : 0 ≤ (1 - twoPointWeight k) * twoPointLarge k ^ (-2 : ℝ) :=
      mul_nonneg h1w_nn (Real.rpow_nonneg (by linarith) _)
    have hb_rpow : twoPointSmall k ^ (-2 : ℝ) = p ^ 10 := by
      rw [show twoPointSmall k = (p ^ 5)⁻¹ from rfl, Real.inv_rpow (by positivity),
        ← Real.rpow_natCast p 5, ← Real.rpow_mul hp_pos.le, ← Real.rpow_neg hp_pos.le]; norm_num
    have ht2_eq : twoPointWeight k * twoPointSmall k ^ (-2 : ℝ) = p ^ 7 := by
      rw [hb_rpow, show twoPointWeight k = (p ^ 3)⁻¹ from rfl]; field_simp [hp_pos.ne']
    linarith
  calc p ^ 7 * (p - 2) = p ^ 7 / (1 / (p - 2)) := by field_simp [hp2_pos.ne']
    _ ≤ _ / (1 / (p - 2)) := div_le_div_of_nonneg_right hnum_ge (div_nonneg zero_le_one hp2_pos.le)

/-- Counterexample to the shifted index `r_{l - 1}` in the binomial moment-ratio sum: under the
real-power extension `ellipticalRatioInt` of `r_m` to `m : ℤ`, there exists an
`IsEllipticalNullArray` (`τ = 0`) whose radial variables are strictly positive everywhere and
possess finite `-2`-moments (alongside `‖z‖ ^ (-2)` under `stdGaussian`), yet the difference
between `r_4 - 4 r_3 - r_2^2 + 8 r_2 - 4` and `∑_{l = 0}^4 (-1)^l C(4, l) r_{l - 1}` fails to be
`o(1 / p)`. -/
theorem exists_isEllipticalNullArray_counterexample_firstrk_shift :
    ∃ (n p : ℕ → ℕ) (Ω : ℕ → Type) (_ : ∀ k, MeasurableSpace (Ω k))
      (P : ∀ k, Measure (Ω k)) (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
      (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
      (ξ : ∀ k, Fin (n k) → Ω k → ℝ) (hn : ∀ k, 0 < n k),
      IsEllipticalNullArray n p P S u ξ 0 ∧
        (∀ k (i : Fin (n k)) (ω : Ω k), 0 < ξ k i ω) ∧
        (∀ k, Integrable (fun ω ↦ (ξ k ⟨0, hn k⟩ ω) ^ (-2 : ℝ)) (P k)) ∧
        (∀ k, Integrable (fun z : EuclideanSpace ℝ (Fin (p k)) ↦ ‖z‖ ^ (-2 : ℝ))
          (stdGaussian (EuclideanSpace ℝ (Fin (p k))))) ∧
        (∀ k, 0 < ∫ z : EuclideanSpace ℝ (Fin (p k)), ‖z‖ ^ (-2 : ℝ)
          ∂stdGaussian (EuclideanSpace ℝ (Fin (p k)))) ∧
        ¬ Tendsto (fun k ↦
          let rInt := ellipticalRatioInt (P k) (p k) (ξ k ⟨0, hn k⟩)
          (p k : ℝ) * ((rInt 4 - 4 * rInt 3 - rInt 2 ^ 2 + 8 * rInt 2 - 4) -
            ∑ l ∈ Finset.range 5, (-1 : ℝ) ^ l * (Nat.choose 4 l : ℝ) * rInt ((l : ℤ) - 1)))
          atTop (𝓝 0) := by
  refine ⟨nullDim, nullDim, NullSampleSpace, inferInstance, nullRowMeasure twoPointRadMeasure,
    fun k ↦ (1 : Matrix (Fin (nullDim k)) (Fin (nullDim k)) ℝ), nullDir, nullRad twoPointSmall,
    nullDim_pos, isEllipticalNullArray_nullRowMeasure isProb_twoPointRadMeasure
      (fun k ↦ (twoPoint_basic_bounds k).2.2.2.2.1.le) ae_ge_small_twoPointRadMeasure
      (fun _ ↦ Matrix.PosSemidef.one) (fun _ _ ↦ by simp)
      (fun k ↦ memLp_nat_twoPointRadMeasure measurable_id (by decide : 0 < 16) k)
      integral_sq_twoPointRadMeasure le_rfl tendsto_var_twoPointRadMeasure
      tendsto_eighth_twoPointRadMeasure,
    fun k _ _ ↦ lt_of_lt_of_le (twoPoint_basic_bounds k).2.2.2.2.1 (le_max_left _ _), ?_,
    fun k ↦ (integrable_and_integral_norm_rpow_neg_two_stdGaussian (nullDim_ge_four k)).1, ?_, ?_⟩
  · intro k; exact ((identDistrib_nullRad_id isProb_twoPointRadMeasure
      ae_ge_small_twoPointRadMeasure k ⟨0, nullDim_pos k⟩).comp
      (measurable_id.pow_const (-2 : ℝ))).symm.integrable_snd (integrable_twoPointRadMeasure _ k)
  · intro k; rw [(integrable_and_integral_norm_rpow_neg_two_stdGaussian (nullDim_ge_four k)).2]
    have hp4 : (4 : ℝ) ≤ nullDim k := by exact_mod_cast nullDim_ge_four k
    exact div_pos one_pos (by linarith)
  · intro htend
    have hle_neg_one : ∀ k : ℕ,
        (let rInt := ellipticalRatioInt (nullRowMeasure twoPointRadMeasure k) (nullDim k)
          (nullRad twoPointSmall k ⟨0, nullDim_pos k⟩)
        (nullDim k : ℝ) * ((rInt 4 - 4 * rInt 3 - rInt 2 ^ 2 + 8 * rInt 2 - 4) -
          ∑ l ∈ Finset.range 5, (-1 : ℝ) ^ l * (Nat.choose 4 l : ℝ) * rInt ((l : ℤ) - 1))) ≤
          -1 := fun k ↦ by
      dsimp only; set rInt := ellipticalRatioInt (nullRowMeasure twoPointRadMeasure k) (nullDim k)
        (nullRad twoPointSmall k ⟨0, nullDim_pos k⟩)
      obtain ⟨hr0_nn, hr0_le⟩ := twoPoint_ratio_nat_bounds k 0
      obtain ⟨hr1_nn, hr1_le⟩ := twoPoint_ratio_nat_bounds k 1
      obtain ⟨hr2_nn, hr2_le⟩ := twoPoint_ratio_nat_bounds k 2
      obtain ⟨hr3_nn, hr3_le⟩ := twoPoint_ratio_nat_bounds k 3
      obtain ⟨hr4_nn, hr4_le⟩ := twoPoint_ratio_nat_bounds k 4
      have hrm1 := twoPoint_ratio_neg_one_ge k
      have hp4 : (4 : ℝ) ≤ (nullDim k : ℝ) := Nat.ofNat_le_cast.mpr (nullDim_ge_four k)
      have hrm1_big : 100 ≤ rInt (-1) := by
        have hmono : (4 : ℝ) ^ 7 * ((4 : ℝ) - 2) ≤
            (nullDim k : ℝ) ^ 7 * ((nullDim k : ℝ) - 2) :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) hp4 7) (by linarith)
            (by norm_num) (by positivity)
        linarith [(by norm_num : (100 : ℝ) ≤ (4 : ℝ) ^ 7 * ((4 : ℝ) - 2))]
      have hsum_expand : (∑ l ∈ Finset.range 5,
          (-1 : ℝ) ^ l * (Nat.choose 4 l : ℝ) * rInt ((l : ℤ) - 1)) =
            rInt (-1) - 4 * rInt 0 + 6 * rInt 1 - 4 * rInt 2 + rInt 3 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]; norm_num; ring
      rw [hsum_expand]
      norm_num at hr0_nn hr0_le hr1_nn hr1_le hr2_nn hr2_le hr3_nn hr3_le hr4_nn hr4_le
      nlinarith [sq_nonneg (rInt 2)]
    obtain ⟨k, hk⟩ := (htend.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))).exists
    linarith [hle_neg_one k]

end ShiftedMomentRatioCounterexample

end Papers.arxiv_2408_05514
