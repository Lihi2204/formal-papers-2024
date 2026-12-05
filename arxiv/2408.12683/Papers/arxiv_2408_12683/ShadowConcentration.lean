module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Wojciech Szpankowski, "New
   Bounds on Quantum Sample Complexity of Measurement Classes", arXiv:2408.12683 (v1),
   https://arxiv.org/abs/2408.12683v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2408_12683.ClassicalShadow
import Papers.arxiv_2408_12683.BoundedVariances
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Classical Shadow Variance Bounds and Empirical-Mean Concentration

Single-shadow variance bound, total-variance bound for `singleShadowLoss`, centered operator-norm
range, single-observable tail bounds, and uniform multi-observable sample-complexity inequalities
in `arXiv:2408.12683v1`, proved completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_12683.variance_re_trace_classicalShadow_le_shadowNormSq` and
  `Papers.arxiv_2408_12683.variance_singleShadowLoss_le`: single-shadow variance bound
  `Var(Re(tr(O ρ̂))) ≤ ‖O - (tr(O) / |d|) I‖_shadow²` and total-variance bound for
  `singleShadowLoss` under `jointShadowSampleMeasure`.
- `Papers.arxiv_2408_12683.shadowCenteredRange` and
  `Papers.arxiv_2408_12683.abs_re_trace_classicalShadow_sub_le`: centered operator-norm range
  `2 ‖Γ_S⁻¹(tracelessPart O)‖` and pointwise deviation bound.
- `Papers.arxiv_2408_12683.shadowEmpiricalMean_abs_sub_gt_le_four_mul_var` and
  `Papers.arxiv_2408_12683.shadowEmpiricalMean_abs_sub_gt_le_bernstein`: single-observable
  small-deviation (`4 * v`) and Bernstein empirical-mean concentration bounds.
- `Papers.arxiv_2408_12683.maxTracelessShadowNormSq`,
  `Papers.arxiv_2408_12683.maxShadowCenteredRange`,
  `Papers.arxiv_2408_12683.shadow_empirical_estimator_bernstein`,
  `Papers.arxiv_2408_12683.shadow_empirical_estimator_bernstein_forall_le`,
  `Papers.arxiv_2408_12683.shadow_empirical_estimator_small_deviation`, and
  `Papers.arxiv_2408_12683.shadow_empirical_estimator_small_deviation_forall_le`: uniform
  multi-observable sample-complexity bounds.

## Source correspondence

- Section III.B (`arXiv:2408.12683v1`,
  `main.tex:359–367`): Proposition 1 (`shadow_empirical_estimator_bernstein`,
  `shadow_empirical_estimator_small_deviation`).
- Section IV.A (`arXiv:2408.12683v1`, `main.tex:471–502`): Corollary 2
  (`shadowEmpiricalMean_abs_sub_gt_le_four_mul_var`,
  `shadowEmpiricalMean_abs_sub_gt_le_bernstein`), single-shadow variance bound
  `variance_re_trace_classicalShadow_le_shadowNormSq` (`[Huang2020, Lemma 1]`), and proof of
  Proposition 1.

## Formalization Notes

1. Corollary 2 (`main.tex:471–476`) requires positive variance `0 < v` and `ε ≤ 2 v / B` from
   Lemma 1 (`main.tex:468`), whereas unrestricted `ε > 0` in Proposition 1 (`main.tex:359–362,
   489–502`) includes the Bernstein range term `2 B ε / 3` alongside `2 V`.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory QuantumInformation

namespace Papers.arxiv_2408_12683

section Helpers

private lemma continuous_ofMatrix {m n : Type*} [Finite m] [Finite n] :
    Continuous (CStarMatrix.ofMatrix : Matrix m n ℂ → CStarMatrix m n ℂ) := by
  cases nonempty_fintype m; cases nonempty_fintype n
  rw [CStarMatrix.ofMatrix_eq_ofMatrixL (m := m) (n := n) (A := ℂ)]
  exact CStarMatrix.ofMatrixL.continuous

private lemma cstarMatrix_norm_of_mem_unitaryGroup {d : Type*} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) : ‖CStarMatrix.ofMatrix U‖ ≤ 1 := by
  let u : CStarMatrix d d ℂ := CStarMatrix.ofMatrix U
  change ‖u‖ ≤ 1
  rcases subsingleton_or_nontrivial (CStarMatrix d d ℂ) with hsub | hnt
  · rw [Subsingleton.elim u 0, norm_zero]; exact zero_le_one
  · have hstar : star u * u = 1 := by
      apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star, Equiv.symm_apply_apply]
      change Uᴴ * U = 1
      simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
    have hsq : ‖u‖ * ‖u‖ = 1 := by rw [← CStarRing.norm_star_mul_self, hstar, norm_one]
    nlinarith [norm_nonneg u]

private lemma abs_singleShadowLoss_le_sum {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d]
    (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) (y : Y) (ω : ShadowOutcome d S) :
    |singleShadowLoss S hS l M y ω| ≤
      ∑ y' : Y, ∑ ω' : ShadowOutcome d S, |singleShadowLoss S hS l M y' ω'| :=
  (Finset.single_le_sum (f := fun ω' ↦ |singleShadowLoss S hS l M y ω'|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ω)).trans
    (Finset.single_le_sum (f := fun y' ↦ ∑ ω', |singleShadowLoss S hS l M y' ω'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y))

private lemma measurable_singleShadowLoss_joint {d Y : Type*} [Fintype d] [Fintype Y]
    [DecidableEq d] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) :
    Measurable fun p : (Matrix d d ℂ × Y) × ShadowOutcome d S ↦
      singleShadowLoss S hS l M p.1.2 p.2 :=
  (measurable_of_finite fun q : Y × ShadowOutcome d S ↦ singleShadowLoss S hS l M q.1 q.2).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

end Helpers

/-! ### 1. Single-Shadow Variance Bound & Total-Variance Bound -/

section ShadowVariance

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Single-shadow variance bound `Var(Re(tr(O ρ̂))) ≤ shadowNormSq S hS (tracelessPart O)`. -/
theorem variance_re_trace_classicalShadow_le_shadowNormSq (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    Var[fun ω : ShadowOutcome d S ↦ (O * classicalShadow S hS ω).trace.re;
      shadowOutcomeMeasure S hS ρ hρ] ≤ shadowNormSq S hS (tracelessPart O) := by
  let X₀ : ShadowOutcome d S → ℝ := fun ω ↦ (tracelessPart O * classicalShadow S hS ω).trace.re
  let m₀ : ℝ := (tracelessPart O * ρ).trace.re
  let p : ShadowOutcome d S → ℝ :=
    bornProb (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix ρ)
  have hcstar : CStarMatrix.IsDensityMatrix (CStarMatrix.ofMatrix ρ) := by
    rwa [CStarMatrix.isDensityMatrix_def, Equiv.symm_apply_apply]
  have hp1 : ∑ ω : ShadowOutcome d S, p ω = 1 :=
    sum_bornProb_eq_one (shadowSampleObservable S hS.nonempty hS.unitary) hcstar
  have hpm₀ : ∑ ω : ShadowOutcome d S, p ω * X₀ ω = m₀ :=
    sum_bornProb_mul_re_trace_classicalShadow S hS (tracelessPart O) hρ.isHermitian
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable,
    integral_re_trace_classicalShadow S hS O ρ hρ, integral_shadowOutcomeMeasure]
  have hshift : (∑ ω : ShadowOutcome d S,
      p ω • ((O * classicalShadow S hS ω).trace.re - (O * ρ).trace.re) ^ 2) =
      ∑ ω : ShadowOutcome d S, p ω * (X₀ ω - m₀) ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [smul_eq_mul, re_trace_classicalShadow_sub_eq_tracelessPart S hS O hρ ω]
  rw [hshift]
  have hexpand : (∑ ω : ShadowOutcome d S, p ω * (X₀ ω - m₀) ^ 2) =
      (∑ ω : ShadowOutcome d S, p ω * (X₀ ω) ^ 2) - m₀ ^ 2 := by
    have hlin : ∀ ω : ShadowOutcome d S,
        p ω * (X₀ ω - m₀) ^ 2 = p ω * (X₀ ω) ^ 2 - 2 * m₀ * (p ω * X₀ ω) + m₀ ^ 2 * p ω :=
      fun _ ↦ by ring
    simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hpm₀, hp1]
    ring
  have hsecond : (∑ ω : ShadowOutcome d S, p ω * (X₀ ω) ^ 2) =
      Matrix.empiricalShadowThirdMoment S ρ (shadowChannelInv S hS (tracelessPart O)) := by
    have hterm : ∀ ω : ShadowOutcome d S, p ω * (X₀ ω) ^ 2 =
        (S.card : ℝ)⁻¹ * (((ω.unitary.1ᴴ * ρ * ω.unitary.1) ω.basisIdx ω.basisIdx).re *
          (((ω.unitary.1ᴴ * shadowChannelInv S hS (tracelessPart O) *
            ω.unitary.1) ω.basisIdx ω.basisIdx).re) ^ 2) := fun ω ↦ by
      dsimp only [p, X₀]
      rw [bornProb_shadowSampleObservable, re_trace_mul_classicalShadow, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_shadowOutcome S (fun V j ↦ ((Vᴴ * ρ * V) j j).re *
      (((Vᴴ * shadowChannelInv S hS (tracelessPart O) * V) j j).re) ^ 2),
      Matrix.empiricalShadowThirdMoment_def]
  rw [hexpand, hsecond]
  linarith [sq_nonneg m₀, le_shadowNormSq_of_isDensityMatrix S hS (tracelessPart O) hρ]

/-- Total-variance bound for `singleShadowLoss` under `jointShadowSampleMeasure S hS D` for a
`[0, B_l]`-bounded loss function `l`. -/
theorem variance_singleShadowLoss_le {Y : Type*} [Fintype Y] [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D)
    {l : Y → Y → ℝ} {B_l : ℝ} (hl : IsBoundedLoss l B_l) (M : QuantumObservable d Y) :
    Var[fun p : (Matrix d d ℂ × Y) × ShadowOutcome d S ↦ singleShadowLoss S hS l M p.1.2 p.2;
      jointShadowSampleMeasure S hS D] ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun y : Y ↦
          shadowNormSq S hS (tracelessPart (CStarMatrix.ofMatrix.symm (condLossOp l M y)))) +
        B_l ^ 2 / 4 := by
  have := hD.isProbabilityMeasure
  have := isProbabilityMeasure_jointShadowSampleMeasure S hS hD
  let Z : (Matrix d d ℂ × Y) × ShadowOutcome d S → ℝ :=
    fun p ↦ singleShadowLoss S hS l M p.1.2 p.2
  let g : ℝ := genLoss D l M
  let Vmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun y : Y ↦ shadowNormSq S hS (tracelessPart (CStarMatrix.ofMatrix.symm (condLossOp l M y))))
  let C : ℝ := ∑ y' : Y, ∑ ω' : ShadowOutcome d S, |singleShadowLoss S hS l M y' ω'|
  have hZ_meas : Measurable Z := measurable_singleShadowLoss_joint S hS l M
  have hZ_sq_meas : Measurable (fun p ↦ (Z p - g) ^ 2) :=
    (hZ_meas.sub measurable_const).pow_const 2
  have hZ_sq_bdd : ∀ p, |(Z p - g) ^ 2| ≤ (C + |g|) ^ 2 := fun p ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    have habs : |Z p - g| ≤ C + |g| :=
      (abs_sub _ _).trans (add_le_add (abs_singleShadowLoss_le_sum S hS l M p.1.2 p.2) le_rfl)
    exact sq_le_sq.mpr (habs.trans (le_abs_self _))
  rw [variance_eq_integral hZ_meas.aemeasurable,
    integral_singleShadowLoss_eq_genLoss S hS hD l M,
    integral_jointShadowSampleMeasure_of_bound S hS hD hZ_sq_meas hZ_sq_bdd]
  have hfiber_le : ∀ᵐ s ∂D,
      (∑ ω : ShadowOutcome d S,
        bornProb (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix s.1) ω *
          (Z (s, ω) - g) ^ 2) ≤ Vmax + (sampleLoss l M s - g) ^ 2 := by
    filter_upwards [hD.ae_isDensityMatrix] with s hs
    let p := bornProb (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix s.1)
    have hcstar : CStarMatrix.IsDensityMatrix (CStarMatrix.ofMatrix s.1) := by
      rwa [CStarMatrix.isDensityMatrix_def, Equiv.symm_apply_apply]
    have hp1 : ∑ ω : ShadowOutcome d S, p ω = 1 :=
      sum_bornProb_eq_one (shadowSampleObservable S hS.nonempty hS.unitary) hcstar
    have hpm : ∑ ω : ShadowOutcome d S, p ω * Z (s, ω) = sampleLoss l M s :=
      sum_bornProb_mul_singleShadowLoss S hS l M hs.isHermitian s.2
    have horth : (∑ ω : ShadowOutcome d S, p ω * (Z (s, ω) - g) ^ 2) =
        (∑ ω : ShadowOutcome d S, p ω * (Z (s, ω) - sampleLoss l M s) ^ 2) +
          (sampleLoss l M s - g) ^ 2 := by
      have hpt : ∀ ω : ShadowOutcome d S, p ω * (Z (s, ω) - g) ^ 2 =
          p ω * (Z (s, ω) - sampleLoss l M s) ^ 2 +
            2 * (sampleLoss l M s - g) * (p ω * Z (s, ω)) +
            ((sampleLoss l M s - g) ^ 2 - 2 * (sampleLoss l M s - g) * sampleLoss l M s) * p ω :=
        fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hpm, hp1]; ring
    have hcond_var : (∑ ω : ShadowOutcome d S, p ω * (Z (s, ω) - sampleLoss l M s) ^ 2) =
        Var[fun ω : ShadowOutcome d S ↦
          (CStarMatrix.ofMatrix.symm (condLossOp l M s.2) * classicalShadow S hS ω).trace.re;
          shadowOutcomeMeasure S hS s.1 hs] := by
      rw [variance_eq_integral Measurable.of_discrete.aemeasurable,
        integral_re_trace_classicalShadow S hS _ s.1 hs, integral_shadowOutcomeMeasure]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp only [Z, p]
      rw [smul_eq_mul, singleShadowLoss_eq_re_trace_condLossOp,
        sampleLoss_eq_re_trace_condLossOp_mul, RCLike.re_eq_complex_re]
    rw [horth, hcond_var]
    have hvle := (variance_re_trace_classicalShadow_le_shadowNormSq S hS
      (CStarMatrix.ofMatrix.symm (condLossOp l M s.2)) hs).trans
      (Finset.le_sup' (fun y : Y ↦
        shadowNormSq S hS (tracelessPart (CStarMatrix.ofMatrix.symm (condLossOp l M y))))
        (Finset.mem_univ s.2))
    linarith
  have hint_lhs : Integrable (fun s ↦ ∑ ω : ShadowOutcome d S,
      bornProb (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix s.1) ω *
        (Z (s, ω) - g) ^ 2) D := by
    refine integrable_finsetSum Finset.univ fun ω _ ↦ ?_
    have hm : Measurable fun s : Matrix d d ℂ × Y ↦
        bornProb (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix s.1) ω *
          (Z (s, ω) - g) ^ 2 :=
      (((continuous_bornProb _ ω).comp continuous_ofMatrix).measurable.comp measurable_fst).mul
        (hZ_sq_meas.comp (measurable_id.prodMk measurable_const))
    refine Integrable.of_bound hm.aestronglyMeasurable ((C + |g|) ^ 2) ?_
    filter_upwards [hD.ae_cstarIsDensityMatrix] with s hcstar
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bornProb_nonneg _ hcstar ω)]
    exact (mul_le_mul (bornProb_le_one _ hcstar ω) (hZ_sq_bdd (s, ω))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hm_int : Integrable (sampleLoss l M) D := integrable_sampleLoss hD l M
  have hm_sq_int : Integrable (fun s ↦ (sampleLoss l M s - g) ^ 2) D := by
    refine Integrable.of_bound
      (((measurable_sampleLoss l M).sub measurable_const).pow_const 2).aestronglyMeasurable
      ((|B_l| + |g|) ^ 2) ?_
    filter_upwards [hD.ae_isDensityMatrix] with s hs
    rcases sampleLoss_mem_Icc hl M hs with ⟨h0, hB⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have habs : |sampleLoss l M s - g| ≤ |B_l| + |g| :=
      (abs_sub _ _).trans (add_le_add ((abs_of_nonneg h0).trans_le (hB.trans (le_abs_self _)))
        le_rfl)
    exact sq_le_sq.mpr (habs.trans (le_abs_self _))
  have hstep1 : (∫ s, ∑ ω : ShadowOutcome d S,
        bornProb (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix s.1) ω *
          (Z (s, ω) - g) ^ 2 ∂D) ≤
      Vmax + ∫ s, (sampleLoss l M s - g) ^ 2 ∂D := by
    refine (integral_mono_ae hint_lhs ((integrable_const Vmax).add hm_sq_int) hfiber_le).trans_eq ?_
    change ∫ s, (Vmax + (sampleLoss l M s - g) ^ 2) ∂D = _
    rw [integral_add (integrable_const Vmax) hm_sq_int, integral_const, probReal_univ, one_smul]
  have hm_half_int : Integrable (fun s ↦ (sampleLoss l M s - B_l / 2) ^ 2) D := by
    refine Integrable.of_bound
      (((measurable_sampleLoss l M).sub measurable_const).pow_const 2).aestronglyMeasurable
      (B_l ^ 2 / 4) ?_
    filter_upwards [hD.ae_isDensityMatrix] with s hs
    rcases sampleLoss_mem_Icc hl M hs with ⟨h0, hB⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith
  have hmin_mean : ∫ s, (sampleLoss l M s - g) ^ 2 ∂D ≤
      ∫ s, (sampleLoss l M s - B_l / 2) ^ 2 ∂D := by
    have hlin_int : Integrable (fun s ↦ 2 * (g - B_l / 2) * (sampleLoss l M s - g)) D :=
      (hm_int.sub (integrable_const g)).const_mul _
    have hzero : ∫ s, (sampleLoss l M s - g) ∂D = 0 := by
      rw [integral_sub hm_int (integrable_const g), integral_const, probReal_univ, one_smul,
        ← genLoss_apply, sub_self]
    have hid : (∫ s, (sampleLoss l M s - B_l / 2) ^ 2 ∂D) =
        (∫ s, (sampleLoss l M s - g) ^ 2 ∂D) +
          (∫ s, (2 * (g - B_l / 2) * (sampleLoss l M s - g) + (g - B_l / 2) ^ 2) ∂D) := by
      calc (∫ s, (sampleLoss l M s - B_l / 2) ^ 2 ∂D)
          = ∫ s, ((sampleLoss l M s - g) ^ 2 +
              (2 * (g - B_l / 2) * (sampleLoss l M s - g) + (g - B_l / 2) ^ 2)) ∂D := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
        _ = (∫ s, (sampleLoss l M s - g) ^ 2 ∂D) +
              (∫ s, (2 * (g - B_l / 2) * (sampleLoss l M s - g) + (g - B_l / 2) ^ 2) ∂D) :=
            integral_add hm_sq_int (hlin_int.add (integrable_const _))
    rw [hid, integral_add hlin_int (integrable_const ((g - B_l / 2) ^ 2)), integral_const_mul,
      hzero, mul_zero, zero_add, integral_const, probReal_univ, one_smul]
    linarith [sq_nonneg (g - B_l / 2)]
  have hae_quarter : ∀ᵐ s ∂D, (sampleLoss l M s - B_l / 2) ^ 2 ≤ B_l ^ 2 / 4 := by
    filter_upwards [hD.ae_isDensityMatrix] with s hs
    rcases sampleLoss_mem_Icc hl M hs with ⟨h0, hB⟩; nlinarith
  have hm_pop : ∫ s, (sampleLoss l M s - g) ^ 2 ∂D ≤ B_l ^ 2 / 4 := by
    refine hmin_mean.trans ((integral_mono_ae hm_half_int (integrable_const (B_l ^ 2 / 4))
      hae_quarter).trans_eq ?_)
    rw [integral_const, probReal_univ, one_smul]
  change _ ≤ Vmax + B_l ^ 2 / 4
  exact hstep1.trans (add_le_add le_rfl hm_pop)

end ShadowVariance

/-! ### 2. Centered Range, Single-Observable Tail & Multi-Observable Sample Complexity -/

section ShadowConcentration

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Centered single-shadow operator-norm range `2 ‖Γ_S⁻¹(tracelessPart O)‖`. -/
def shadowCenteredRange (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (O : Matrix d d ℂ) : ℝ :=
  2 * ‖CStarMatrix.ofMatrix (shadowChannelInv S hS (tracelessPart O))‖

/-- Definitional expansion of `shadowCenteredRange S hS O`. -/
theorem shadowCenteredRange_def (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (O : Matrix d d ℂ) : shadowCenteredRange S hS O =
      2 * ‖CStarMatrix.ofMatrix (shadowChannelInv S hS (tracelessPart O))‖ := by rfl

/-- Simp-normalized expansion of `shadowCenteredRange S hS O`. -/
@[simp, grind =] theorem shadowCenteredRange_apply (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ) : shadowCenteredRange S hS O =
      2 * ‖CStarMatrix.ofMatrix (shadowChannelInv S hS (tracelessPart O))‖ := by rfl

/-- Nonnegativity of `shadowCenteredRange S hS O`. -/
theorem shadowCenteredRange_nonneg (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ) : 0 ≤ shadowCenteredRange S hS O := by
  rw [shadowCenteredRange_apply]; positivity

private lemma abs_re_trace_classicalShadow_le_opNorm (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (B : Matrix d d ℂ) (ω : ShadowOutcome d S) :
    |(B * classicalShadow S hS ω).trace.re| ≤
      ‖CStarMatrix.ofMatrix (shadowChannelInv S hS B)‖ := by
  let A := shadowChannelInv S hS B
  let u := CStarMatrix.ofMatrix ω.unitary.1
  let a := CStarMatrix.ofMatrix A
  have hu : ‖u‖ ≤ 1 := cstarMatrix_norm_of_mem_unitaryGroup (hS.unitary ω.unitary.1 ω.unitary.2)
  have hconj : CStarMatrix.ofMatrix (ω.unitary.1ᴴ * A * ω.unitary.1) = star u * a * u := by
    apply CStarMatrix.ofMatrix.symm.injective
    simp [u, a, CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
  rw [re_trace_mul_classicalShadow]
  calc |((ω.unitary.1ᴴ * A * ω.unitary.1) ω.basisIdx ω.basisIdx).re|
      ≤ ‖(ω.unitary.1ᴴ * A * ω.unitary.1) ω.basisIdx ω.basisIdx‖ := Complex.abs_re_le_norm _
    _ ≤ ‖CStarMatrix.ofMatrix (ω.unitary.1ᴴ * A * ω.unitary.1)‖ := CStarMatrix.norm_entry_le_norm
    _ = ‖star u * a * u‖ := by rw [hconj]
    _ ≤ ‖star u * a‖ * ‖u‖ := norm_mul_le _ _
    _ ≤ (‖star u‖ * ‖a‖) * 1 := mul_le_mul (norm_mul_le _ _) hu (norm_nonneg _) (by positivity)
    _ ≤ (1 * ‖a‖) * 1 := by
        have hsu : ‖star u‖ ≤ 1 := by
          have hmem : ω.unitary.1ᴴ ∈ Matrix.unitaryGroup d ℂ := by
            simpa [Matrix.star_eq_conjTranspose] using
              Unitary.star_mem (hS.unitary ω.unitary.1 ω.unitary.2)
          have hstar_eq : star u = CStarMatrix.ofMatrix ω.unitary.1ᴴ :=
            CStarMatrix.ofMatrix.symm.injective (by simp [u, CStarMatrix.ofMatrix_symm_star])
          rw [hstar_eq]; exact cstarMatrix_norm_of_mem_unitaryGroup hmem
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsu (norm_nonneg a)) zero_le_one
    _ = ‖a‖ := by ring

/-- Pointwise centered range bound `|Re(tr(O ρ̂)) - Re(tr(O ρ))| ≤ shadowCenteredRange S hS O`. -/
theorem abs_re_trace_classicalShadow_sub_le (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (ω : ShadowOutcome d S) :
    |(O * classicalShadow S hS ω).trace.re - (O * ρ).trace.re| ≤ shadowCenteredRange S hS O := by
  let O₀ := tracelessPart O
  let M := ‖CStarMatrix.ofMatrix (shadowChannelInv S hS O₀)‖
  have hω : |(O₀ * classicalShadow S hS ω).trace.re| ≤ M :=
    abs_re_trace_classicalShadow_le_opNorm S hS O₀ ω
  have hcstar : CStarMatrix.IsDensityMatrix (CStarMatrix.ofMatrix ρ) := by
    rwa [CStarMatrix.isDensityMatrix_def, Equiv.symm_apply_apply]
  let obs := shadowSampleObservable S hS.nonempty hS.unitary
  have hmean : |(O₀ * ρ).trace.re| ≤ M := by
    rw [← sum_bornProb_mul_re_trace_classicalShadow S hS O₀ hρ.isHermitian]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun ω' _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, sum_bornProb_eq_one obs hcstar, one_mul]))
    rw [abs_mul, abs_of_nonneg (bornProb_nonneg obs hcstar ω')]
    exact mul_le_mul_of_nonneg_left (abs_re_trace_classicalShadow_le_opNorm S hS O₀ ω')
      (bornProb_nonneg obs hcstar ω')
  rw [re_trace_classicalShadow_sub_eq_tracelessPart S hS O hρ ω, shadowCenteredRange_apply]
  exact (abs_sub _ _).trans (by dsimp only [O₀, M] at hω hmean; linarith)

/-- Bernstein concentration tail for the `n`-copy classical-shadow empirical mean of `O`. -/
theorem shadowEmpiricalMean_abs_sub_gt_le_bernstein {n : ℕ} (hn : 0 < n)
    (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (O : Matrix d d ℂ) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    {B v ε : ℝ} (hB0 : 0 ≤ B) (hv0 : 0 ≤ v) (hε : 0 ≤ ε) (hden : 0 < v + B * ε / 3)
    (hB : shadowCenteredRange S hS O ≤ B)
    (hv : Var[fun ω : ShadowOutcome d S ↦ (O * classicalShadow S hS ω).trace.re;
      shadowOutcomeMeasure S hS ρ hρ] ≤ v) :
    (Measure.pi (fun _ : Fin n ↦ shadowOutcomeMeasure S hS ρ hρ)).real
      {ωs | ε < |(n : ℝ)⁻¹ * (∑ i : Fin n, (O * classicalShadow S hS (ωs i)).trace.re) -
        (O * ρ).trace.re|} ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * (v + B * ε / 3))) := by
  let μ : Fin n → Measure (ShadowOutcome d S) := fun _ ↦ shadowOutcomeMeasure S hS ρ hρ
  let g : (i : Fin n) → ShadowOutcome d S → ℝ := fun _ ω ↦ (O * classicalShadow S hS ω).trace.re
  have hmean_sum : (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ ω, g i ω ∂μ i) = (O * ρ).trace.re := by
    have heach : ∀ i : Fin n, ∫ ω, g i ω ∂μ i = (O * ρ).trace.re :=
      fun _ ↦ integral_re_trace_classicalShadow S hS O ρ hρ
    simp_rw [heach]; simp [Nat.cast_ne_zero.mpr hn.ne']
  have hset : {ωs : Fin n → ShadowOutcome d S |
      ε < |(n : ℝ)⁻¹ * (∑ i : Fin n, (O * classicalShadow S hS (ωs i)).trace.re) -
        (O * ρ).trace.re|} =
      {ωs | ε < |(n : ℝ)⁻¹ * (∑ i : Fin n, g i (ωs i)) -
        (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ ω, g i ω ∂μ i)|} := by rw [hmean_sum]
  rw [hset]
  refine empiricalMean_abs_sub_gt_le_bernstein hn μ (fun _ ↦ Measurable.of_discrete)
    hB0 hv0 hε hden (fun _ ↦ Filter.Eventually.of_forall fun ω ↦ ?_) (fun _ ↦ hv)
  dsimp only [g, μ]; rw [integral_re_trace_classicalShadow S hS O ρ hρ]
  exact (abs_re_trace_classicalShadow_sub_le S hS O hρ ω).trans hB

/-- Small-deviation concentration tail (`2 exp(-n ε² / (4 v))`) for the `n`-copy classical-shadow
empirical mean of `O` when `0 ≤ ε ≤ 2 * v / B`. -/
theorem shadowEmpiricalMean_abs_sub_gt_le_four_mul_var {n : ℕ} (hn : 0 < n)
    (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (O : Matrix d d ℂ) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    {B ε : ℝ} (hB_pos : 0 < B) (hB : shadowCenteredRange S hS O ≤ B)
    (hv_pos : 0 < Var[fun ω : ShadowOutcome d S ↦ (O * classicalShadow S hS ω).trace.re;
      shadowOutcomeMeasure S hS ρ hρ])
    (hε : 0 ≤ ε)
    (hε_le : ε ≤ 2 * Var[fun ω : ShadowOutcome d S ↦ (O * classicalShadow S hS ω).trace.re;
      shadowOutcomeMeasure S hS ρ hρ] / B) :
    (Measure.pi (fun _ : Fin n ↦ shadowOutcomeMeasure S hS ρ hρ)).real
      {ωs | ε < |(n : ℝ)⁻¹ * (∑ i : Fin n, (O * classicalShadow S hS (ωs i)).trace.re) -
        (O * ρ).trace.re|} ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2 /
        (4 * Var[fun ω : ShadowOutcome d S ↦ (O * classicalShadow S hS ω).trace.re;
          shadowOutcomeMeasure S hS ρ hρ])) := by
  let v := Var[fun ω : ShadowOutcome d S ↦ (O * classicalShadow S hS ω).trace.re;
    shadowOutcomeMeasure S hS ρ hρ]
  have hden : 0 < v + B * ε / 3 := by positivity
  refine (shadowEmpiricalMean_abs_sub_gt_le_bernstein hn S hS O hρ hB_pos.le hv_pos.le hε hden
    hB le_rfl).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hBε : B * ε ≤ 2 * v := by have h := (le_div_iff₀ hB_pos).mp hε_le; linarith
  have hdiv : (n : ℝ) * ε ^ 2 / (4 * v) ≤ (n : ℝ) * ε ^ 2 / (2 * (v + B * ε / 3)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hneg1 : -(n : ℝ) * ε ^ 2 / (2 * (v + B * ε / 3)) =
      -((n : ℝ) * ε ^ 2 / (2 * (v + B * ε / 3))) := by ring
  have hneg2 : -(n : ℝ) * ε ^ 2 / (4 * v) = -((n : ℝ) * ε ^ 2 / (4 * v)) := by ring
  linarith

/-- Maximum squared traceless shadow norm across a finite observable family `O : J → Matrix d d ℂ`.
-/
abbrev maxTracelessShadowNormSq {J : Type*} [Fintype J] [Nonempty J]
    (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S) (O : J → Matrix d d ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : J ↦ shadowNormSq S hS (tracelessPart (O j)))

/-- Maximum centered single-shadow range across a finite observable family `O : J → Matrix d d ℂ`.
-/
abbrev maxShadowCenteredRange {J : Type*} [Fintype J] [Nonempty J]
    (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S) (O : J → Matrix d d ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : J ↦ shadowCenteredRange S hS (O j))

/-- Uniform multi-observable Bernstein sample-complexity bound for classical-shadow empirical
averages over `O : J → Matrix d d ℂ`. -/
theorem shadow_empirical_estimator_bernstein {J : Type*} [Fintype J] [Nonempty J]
    {n : ℕ} (hn : 0 < n) (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (O : J → Matrix d d ℂ) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hn_ge : ((2 * maxTracelessShadowNormSq S hS O +
      2 * maxShadowCenteredRange S hS O * ε / 3) / ε ^ 2) *
        Real.log (2 * (Fintype.card J : ℝ) / δ) ≤ (n : ℝ)) :
    (Measure.pi (fun _ : Fin n ↦ shadowOutcomeMeasure S hS ρ hρ)).real
      {ωs | ∃ j : J, ε ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, (O j * classicalShadow S hS (ωs i)).trace.re) -
        (O j * ρ).trace.re|} ≤ δ := by
  let μ : Fin n → Measure (ShadowOutcome d S) := fun _ ↦ shadowOutcomeMeasure S hS ρ hρ
  let g : J → (i : Fin n) → ShadowOutcome d S → ℝ :=
    fun j _ ω ↦ (O j * classicalShadow S hS ω).trace.re
  have j₀ : J := Classical.arbitrary J
  have hV0 : 0 ≤ maxTracelessShadowNormSq S hS O := (shadowNormSq_nonneg S hS _).trans
    (Finset.le_sup' (fun j : J ↦ shadowNormSq S hS (tracelessPart (O j))) (Finset.mem_univ j₀))
  have hB0 : 0 ≤ maxShadowCenteredRange S hS O := (shadowCenteredRange_nonneg S hS _).trans
    (Finset.le_sup' (fun j : J ↦ shadowCenteredRange S hS (O j)) (Finset.mem_univ j₀))
  have hmean : ∀ j : J, (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ ω, g j i ω ∂μ i) = (O j * ρ).trace.re :=
    fun j ↦ by
      have heach : ∀ i : Fin n, ∫ ω, g j i ω ∂μ i = (O j * ρ).trace.re :=
        fun _ ↦ integral_re_trace_classicalShadow S hS (O j) ρ hρ
      simp_rw [heach]; simp [Nat.cast_ne_zero.mpr hn.ne']
  have hset : {ωs : Fin n → ShadowOutcome d S |
      ∃ j : J, ε ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, (O j * classicalShadow S hS (ωs i)).trace.re) -
        (O j * ρ).trace.re|} =
      {ωs | ∃ j : J, ε ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, g j i (ωs i)) -
        (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ ω, g j i ω ∂μ i)|} := by
    ext ωs; simp_rw [hmean]; rfl
  rw [hset]
  refine empiricalMean_union_bound_sample_complexity Fintype.card_pos hn μ
    (fun _ _ ↦ Measurable.of_discrete) hB0 hV0 hε hδ
    (fun j _ ↦ Filter.Eventually.of_forall fun ω ↦ ?_) (fun j _ ↦ ?_) hn_ge
  · dsimp only [g, μ]; rw [integral_re_trace_classicalShadow S hS (O j) ρ hρ]
    exact (abs_re_trace_classicalShadow_sub_le S hS (O j) hρ ω).trans
      (Finset.le_sup' (fun k : J ↦ shadowCenteredRange S hS (O k)) (Finset.mem_univ j))
  · exact (variance_re_trace_classicalShadow_le_shadowNormSq S hS (O j) hρ).trans
      (Finset.le_sup' (fun k : J ↦ shadowNormSq S hS (tracelessPart (O k))) (Finset.mem_univ j))

/-- Confidence-event form `1 - δ ≤ ℙ(∀ j, |ô_j - Re(tr(O_j ρ))| ≤ ε)` of the multi-observable
Bernstein classical-shadow bound. -/
theorem shadow_empirical_estimator_bernstein_forall_le {J : Type*} [Fintype J] [Nonempty J]
    {n : ℕ} (hn : 0 < n) (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (O : J → Matrix d d ℂ) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hn_ge : ((2 * maxTracelessShadowNormSq S hS O +
      2 * maxShadowCenteredRange S hS O * ε / 3) / ε ^ 2) *
        Real.log (2 * (Fintype.card J : ℝ) / δ) ≤ (n : ℝ)) :
    1 - δ ≤ (Measure.pi (fun _ : Fin n ↦ shadowOutcomeMeasure S hS ρ hρ)).real
      {ωs | ∀ j : J,
        |(n : ℝ)⁻¹ * (∑ i : Fin n, (O j * classicalShadow S hS (ωs i)).trace.re) -
          (O j * ρ).trace.re| ≤ ε} := by
  let P := Measure.pi (fun _ : Fin n ↦ shadowOutcomeMeasure S hS ρ hρ)
  let E : Set (Fin n → ShadowOutcome d S) :=
    {ωs | ∃ j : J, ε ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, (O j * classicalShadow S hS (ωs i)).trace.re) -
      (O j * ρ).trace.re|}
  let F : Set (Fin n → ShadowOutcome d S) :=
    {ωs | ∀ j : J, |(n : ℝ)⁻¹ * (∑ i : Fin n, (O j * classicalShadow S hS (ωs i)).trace.re) -
      (O j * ρ).trace.re| ≤ ε}
  have hcov : Set.univ ⊆ E ∪ F := fun ωs _ ↦ by
    by_cases h : ωs ∈ E
    · exact Or.inl h
    · refine Or.inr fun j ↦ ?_
      rw [Set.mem_ofPred_eq] at h; push Not at h; exact (h j).le
  have h1 : 1 ≤ P.real E + P.real F :=
    probReal_univ.symm.trans_le ((measureReal_mono hcov).trans (measureReal_union_le E F))
  linarith [shadow_empirical_estimator_bernstein hn S hS O hρ hε hδ hn_ge]

/-- Uniform multi-observable small-deviation (`4 * V`) sample-complexity bound for classical-shadow
empirical averages when `0 < ε ≤ 2 * V / B`. -/
theorem shadow_empirical_estimator_small_deviation {J : Type*} [Fintype J] [Nonempty J]
    {n : ℕ} (hn : 0 < n) (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (O : J → Matrix d d ℂ) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hB_pos : 0 < maxShadowCenteredRange S hS O)
    (hV_pos : 0 < maxTracelessShadowNormSq S hS O)
    (hε_le : ε ≤ 2 * maxTracelessShadowNormSq S hS O / maxShadowCenteredRange S hS O)
    (hn_ge : (4 * maxTracelessShadowNormSq S hS O / ε ^ 2) *
      Real.log (2 * (Fintype.card J : ℝ) / δ) ≤ (n : ℝ)) :
    (Measure.pi (fun _ : Fin n ↦ shadowOutcomeMeasure S hS ρ hρ)).real
      {ωs | ∃ j : J, ε ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, (O j * classicalShadow S hS (ωs i)).trace.re) -
        (O j * ρ).trace.re|} ≤ δ := by
  let μ : Fin n → Measure (ShadowOutcome d S) := fun _ ↦ shadowOutcomeMeasure S hS ρ hρ
  let g : J → (i : Fin n) → ShadowOutcome d S → ℝ :=
    fun j _ ω ↦ (O j * classicalShadow S hS ω).trace.re
  have hmean : ∀ j : J, (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ ω, g j i ω ∂μ i) = (O j * ρ).trace.re :=
    fun j ↦ by
      have heach : ∀ i : Fin n, ∫ ω, g j i ω ∂μ i = (O j * ρ).trace.re :=
        fun _ ↦ integral_re_trace_classicalShadow S hS (O j) ρ hρ
      simp_rw [heach]; simp [Nat.cast_ne_zero.mpr hn.ne']
  have hset : {ωs : Fin n → ShadowOutcome d S |
      ∃ j : J, ε ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, (O j * classicalShadow S hS (ωs i)).trace.re) -
        (O j * ρ).trace.re|} =
      {ωs | ∃ j : J, ε ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, g j i (ωs i)) -
        (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ ω, g j i ω ∂μ i)|} := by
    ext ωs; simp_rw [hmean]; rfl
  rw [hset]
  refine empiricalMean_union_bound_sample_complexity_four_mul_var Fintype.card_pos hn μ
    (fun _ _ ↦ Measurable.of_discrete) hB_pos hV_pos hε hε_le hδ
    (fun j _ ↦ Filter.Eventually.of_forall fun ω ↦ ?_) (fun j _ ↦ ?_) hn_ge
  · dsimp only [g, μ]; rw [integral_re_trace_classicalShadow S hS (O j) ρ hρ]
    exact (abs_re_trace_classicalShadow_sub_le S hS (O j) hρ ω).trans
      (Finset.le_sup' (fun k : J ↦ shadowCenteredRange S hS (O k)) (Finset.mem_univ j))
  · exact (variance_re_trace_classicalShadow_le_shadowNormSq S hS (O j) hρ).trans
      (Finset.le_sup' (fun k : J ↦ shadowNormSq S hS (tracelessPart (O k))) (Finset.mem_univ j))

/-- Confidence-event form `1 - δ ≤ ℙ(∀ j, |ô_j - Re(tr(O_j ρ))| ≤ ε)` of the small-deviation
multi-observable classical-shadow bound. -/
theorem shadow_empirical_estimator_small_deviation_forall_le {J : Type*} [Fintype J] [Nonempty J]
    {n : ℕ} (hn : 0 < n) (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (O : J → Matrix d d ℂ) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hB_pos : 0 < maxShadowCenteredRange S hS O)
    (hV_pos : 0 < maxTracelessShadowNormSq S hS O)
    (hε_le : ε ≤ 2 * maxTracelessShadowNormSq S hS O / maxShadowCenteredRange S hS O)
    (hn_ge : (4 * maxTracelessShadowNormSq S hS O / ε ^ 2) *
      Real.log (2 * (Fintype.card J : ℝ) / δ) ≤ (n : ℝ)) :
    1 - δ ≤ (Measure.pi (fun _ : Fin n ↦ shadowOutcomeMeasure S hS ρ hρ)).real
      {ωs | ∀ j : J,
        |(n : ℝ)⁻¹ * (∑ i : Fin n, (O j * classicalShadow S hS (ωs i)).trace.re) -
          (O j * ρ).trace.re| ≤ ε} := by
  let P := Measure.pi (fun _ : Fin n ↦ shadowOutcomeMeasure S hS ρ hρ)
  let E : Set (Fin n → ShadowOutcome d S) :=
    {ωs | ∃ j : J, ε ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, (O j * classicalShadow S hS (ωs i)).trace.re) -
      (O j * ρ).trace.re|}
  let F : Set (Fin n → ShadowOutcome d S) :=
    {ωs | ∀ j : J, |(n : ℝ)⁻¹ * (∑ i : Fin n, (O j * classicalShadow S hS (ωs i)).trace.re) -
      (O j * ρ).trace.re| ≤ ε}
  have hcov : Set.univ ⊆ E ∪ F := fun ωs _ ↦ by
    by_cases h : ωs ∈ E
    · exact Or.inl h
    · refine Or.inr fun j ↦ ?_
      rw [Set.mem_ofPred_eq] at h; push Not at h; exact (h j).le
  have h1 : 1 ≤ P.real E + P.real F :=
    probReal_univ.symm.trans_le ((measureReal_mono hcov).trans (measureReal_union_le E F))
  linarith [shadow_empirical_estimator_small_deviation hn S hS O hρ hε hδ hB_pos hV_pos hε_le hn_ge]

end ShadowConcentration

end Papers.arxiv_2408_12683
