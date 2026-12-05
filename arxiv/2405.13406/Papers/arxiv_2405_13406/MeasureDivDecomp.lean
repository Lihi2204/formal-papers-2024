module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Rodríguez-Arenas, Jochen
   Wengenroth, "Smirnov-decompositions of vector fields", arXiv:2405.13406,
   https://arxiv.org/abs/2405.13406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13406.CurveStrip
public import Papers.arxiv_2405_13406.DivFreeDecomp

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Smirnov Decompositions of Vector Fields: Charges Whose Divergence is a Measure

Proof of Theorem 2.2 of `arXiv:2405.13406` (Alberto Rodríguez-Arenas and
Jochen Wengenroth, *Smirnov-decompositions of vector fields*), characterizing $n$-dimensional
charges admitting a Smirnov curve decomposition as those whose distributional divergence is a finite
real signed Borel measure, together with variation saturation, support concentration, and length
saturation ($\mathrm{var}([\gamma]) = L(\gamma)$), proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2405_13406.hasSignedMeasureDiv_of_isCurveDecomp` /
  `Papers.arxiv_2405_13406.isMeasureDiv_of_isCurveDecomp`: necessity direction showing that any
  weakly curve-decomposable charge has finite signed-measure divergence
  $\int_{K_\ell} (\delta_{\gamma(0)} - \delta_{\gamma(\ell)})\,d\nu(\gamma)$.
* `Papers.arxiv_2405_13406.exists_smirnov_decomp_of_hasSignedMeasureDiv` /
  `Papers.arxiv_2405_13406.exists_smirnov_decomp_of_isMeasureDiv`: sufficiency direction via the
  lifted divergence-free charge $\mu^+$ on $\mathbb{R}^{n+1}$, vertical strip analysis, and
  projection onto the base hyperplane $\mathbb{R}^n \times \{0\}$.
* `Papers.arxiv_2405_13406.isMeasureDiv_iff_exists_curveDecomp` /
  `Papers.arxiv_2405_13406.isMeasureDiv_iff_forall_curveDecomp`: full Theorem 2.2
  equivalences across all $\ell > 0$.

## Source correspondence

* Section 2 (`SmirnovDecomposition-arxiv.tex`, lines 375–380): statement of Theorem 2.2.
* Section 4 (`SmirnovDecomposition-arxiv.tex`, lines 1171–1336): proof of necessity and
  sufficiency via $\mu^+$, Hahn sets $E_\pm$ for $-\mathrm{div}(\mu)$, vertical strip slopes,
  clamped projection onto $\mathbb{R}^n \times \{0\}$, variation saturation, and support inclusion.

## Formalization Notes

None.
-/

public section

open scoped BoundedContinuousFunction Distributions ENNReal Filter InnerProductSpace
  MeasureTheory NNReal Topology
open Filter Function MeasureTheory Metric Set

namespace Papers.arxiv_2405_13406

/-! ### Local Measurability and Variation Measure Helpers -/

section Helpers

private lemma isBounded_of_norm_le {α E : Type*} [SeminormedAddCommGroup E]
    {f : α → E} (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : Bornology.IsBounded (Set.range f) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC x

private lemma isBounded_testFunction {n : ℕ} (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) :
    Bornology.IsBounded (Set.range (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  exact isBounded_of_norm_le C hC

private lemma continuous_euclidGradient_test {n : ℕ} (ψ : 𝓓(RnOpen n, ℝ)) :
    Continuous (euclidGradient ψ) := by
  have heq : euclidGradient ψ = WithLp.toLp 2 ∘ fun x j ↦
      fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j (1 : ℝ)) := by
    ext x j; simp
  rw [heq]
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun j ↦ (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)

private lemma hasCompactSupport_euclidGradient_test {n : ℕ} (ψ : 𝓓(RnOpen n, ℝ)) :
    HasCompactSupport (euclidGradient ψ) := by
  refine ψ.hasCompactSupport.mono' fun x hx ↦ ?_
  by_contra hxψ
  exact hx (by
    ext j; simp only [euclidGradient_apply, PiLp.zero_apply]
    rw [(notMem_tsupport_iff_eventuallyEq.mp hxψ).fderiv_eq]; simp)

private lemma integrable_of_bounded_finite {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsFiniteMeasure m] {g : α → ℝ}
    (hgm : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) : Integrable g m :=
  Integrable.of_bound hgm.aestronglyMeasurable C (Eventually.of_forall hC)

private lemma continuous_eval_curve {n : ℕ} {ℓ : ℝ} (t : Icc (0 : ℝ) ℓ) :
    Continuous (fun γ : CurveSpace n ℓ ↦ γ.1 t) :=
  (continuous_eval_const t).comp continuous_subtype_val

private lemma measurable_eval_curve {n : ℕ} {ℓ : ℝ} (t : Icc (0 : ℝ) ℓ) :
    Measurable (fun γ : CurveSpace n ℓ ↦ γ.1 t) :=
  (continuous_eval_curve t).measurable

private lemma continuous_curveExt_eval {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℝ) :
    Continuous (fun γ : CurveSpace n ℓ ↦ curveExt hℓ γ s) := by
  have h : (fun γ : CurveSpace n ℓ ↦ curveExt hℓ γ s) =
      fun γ ↦ γ.1 ⟨max 0 (min s ℓ), ⟨le_max_left 0 _, max_le hℓ.le (min_le_right s ℓ)⟩⟩ := by
    ext γ; rw [curveExt_def]
  rw [h]
  exact continuous_eval_curve _

private lemma measurable_curveLength {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Measurable (curveLength (n := n) hℓ) := by
  let G : ℕ → CurveSpace n ℓ → ℝ → ℝ := fun k γ t ↦
    ((k : ℝ) + 1) * ‖curveExt hℓ γ (t + 1 / ((k : ℝ) + 1)) - curveExt hℓ γ t‖
  have hG_bd : ∀ k γ t, ‖G k γ t‖ ≤ 1 := fun k γ t ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk.le (norm_nonneg _))]
    have hlip := lipschitzWith_iff_dist_le_mul.mp (curveExt_lipschitzWith hℓ γ)
      (t + 1 / ((k : ℝ) + 1)) t
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs] at hlip
    have hinv : |1 / ((k : ℝ) + 1)| = 1 / ((k : ℝ) + 1) := abs_of_pos (div_pos one_pos hk)
    rw [hinv] at hlip
    calc ((k : ℝ) + 1) * ‖curveExt hℓ γ (t + 1 / ((k : ℝ) + 1)) - curveExt hℓ γ t‖
      _ ≤ ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hlip hk.le
      _ = 1 := by field_simp [hk.ne']
  have hFk_cont : ∀ k : ℕ,
      Continuous (fun γ : CurveSpace n ℓ ↦ ∫ t in Icc (0 : ℝ) ℓ, G k γ t) := fun k ↦ by
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun γ ↦ ?_) (fun γ ↦ Eventually.of_forall (hG_bd k γ))
      (integrableOn_const (by simp)) (Eventually.of_forall fun t ↦ ?_)
    · have hc : Continuous (fun t ↦ G k γ t) :=
        continuous_const.mul
          (((curveExt_lipschitzWith hℓ γ).continuous.comp
            (continuous_id.add continuous_const)).sub
            (curveExt_lipschitzWith hℓ γ).continuous).norm
      exact hc.aestronglyMeasurable.restrict
    · exact continuous_const.mul
        ((continuous_curveExt_eval hℓ _).sub (continuous_curveExt_eval hℓ t)).norm
  refine measurable_of_tendsto_metrizable
    (f := fun k (γ : CurveSpace n ℓ) ↦ ∫ t in Icc (0 : ℝ) ℓ, G k γ t)
    (fun k ↦ (hFk_cont k).measurable) (tendsto_pi_nhds.mpr fun γ ↦ ?_)
  rw [curveLength_def, intervalIntegral.integral_of_le hℓ.le, ← integral_Icc_eq_integral_Ioc]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun k ↦ ((continuous_const.mul
      (((curveExt_lipschitzWith hℓ γ).continuous.comp
        (continuous_id.add continuous_const)).sub
        (curveExt_lipschitzWith hℓ γ).continuous).norm)).aestronglyMeasurable.restrict)
    (integrableOn_const (by simp))
    (fun k ↦ Eventually.of_forall (hG_bd k γ)) ?_
  filter_upwards [ae_restrict_of_ae (curveExt_lipschitzWith hℓ γ).ae_differentiableAt] with t ht
  have hstep : Tendsto (fun k : ℕ ↦ t + 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun k ↦ ?_)
    · simpa using (tendsto_const_nhds (x := t)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ne_of_gt (lt_add_of_pos_right t hpos)
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) •
      (curveExt hℓ γ (t + 1 / ((k : ℝ) + 1)) - curveExt hℓ γ t))
      atTop (𝓝 (deriv (curveExt hℓ γ) t)) := by
    have hcomp := (hasDerivAt_iff_tendsto_slope.mp ht.hasDerivAt).comp hstep
    refine hcomp.congr fun k ↦ ?_
    simp [slope_def_module]
  have hnorm_lim := hlim.norm
  refine hnorm_lim.congr fun k ↦ ?_
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  simp [G, norm_smul, Real.norm_eq_abs, abs_of_pos hk]

private lemma curveCharge_variation_le_ofReal_length {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (γ : CurveSpace n ℓ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    (curveCharge hℓ γ).variation A ≤ ENNReal.ofReal ℓ := by
  calc (curveCharge hℓ γ).variation A
    _ ≤ (curveCharge hℓ γ).variation univ := measure_mono (subset_univ _)
    _ = ENNReal.ofReal (totalVar (curveCharge hℓ γ)) := by
        rw [totalVar_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (curveLength hℓ γ) :=
        ENNReal.ofReal_le_ofReal (totalVar_curveCharge_le_curveLength hℓ γ)
    _ ≤ ENNReal.ofReal ℓ := ENNReal.ofReal_le_ofReal (curveLength_le hℓ γ)

private lemma variationMeasure_of_curves {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ν : Measure (CurveSpace n ℓ)) [IsFiniteMeasure ν] :
    ∃ ρ : Measure (EuclideanSpace ℝ (Fin n)), IsFiniteMeasure ρ ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
        ρ A = ∫⁻ γ, (curveCharge hℓ γ).variation A ∂ν := by
  let m : (A : Set (EuclideanSpace ℝ (Fin n))) → MeasurableSet A → ℝ≥0∞ :=
    fun A _ ↦ ∫⁻ γ, (curveCharge hℓ γ).variation A ∂ν
  have hm0 : m ∅ MeasurableSet.empty = 0 := by simp [m]
  have hm_union : ∀ (f : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (hf : ∀ i, MeasurableSet (f i)), Pairwise (Disjoint on f) →
      m (⋃ i, f i) (MeasurableSet.iUnion hf) = ∑' i, m (f i) (hf i) := by
    intro f hf hd
    simp only [m]
    have hpt : ∀ γ : CurveSpace n ℓ,
        (curveCharge hℓ γ).variation (⋃ i, f i) = ∑' i, (curveCharge hℓ γ).variation (f i) :=
      fun γ ↦ measure_iUnion hd hf
    simp_rw [hpt]
    exact lintegral_tsum fun i ↦ (measurable_curveCharge_variation hℓ (hf i)).aemeasurable
  let ρ := Measure.ofMeasurable m hm0 hm_union
  have hρ_apply : ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
      ρ A = ∫⁻ γ, (curveCharge hℓ γ).variation A ∂ν := fun A hA ↦
    Measure.ofMeasurable_apply A hA
  have hρ_fin : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [hρ_apply univ MeasurableSet.univ]
    calc ∫⁻ γ, (curveCharge hℓ γ).variation univ ∂ν
      _ ≤ ∫⁻ _γ, ENNReal.ofReal ℓ ∂ν :=
          lintegral_mono fun γ ↦ curveCharge_variation_le_ofReal_length hℓ γ univ
      _ = ENNReal.ofReal ℓ * ν univ := by simp
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)
  exact ⟨ρ, hρ_fin, hρ_apply⟩

private lemma open_variation_le_of_isCurveDecomp {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {μ : Charge n} {ν : Measure (CurveSpace n ℓ)} (hdec : IsCurveDecomp hℓ μ ν)
    (ρ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ρ]
    (hρ : ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
      ρ A = ∫⁻ γ, (curveCharge hℓ γ).variation A ∂ν)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E) :
    μ.variation E ≤ ρ E := by
  have : IsFiniteMeasure ν := ((isCurveDecomp_iff hℓ μ ν).mp hdec).1
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ.variation E),
    ← ENNReal.ofReal_toReal (measure_ne_top ρ E)]
  refine ENNReal.ofReal_le_ofReal ?_
  change μ.variation.real E ≤ ρ.real E
  rw [variation_real_open_eq_sSup μ hE]
  refine csSup_le ⟨0, 0, by simp, fun _ ↦ by simp, chargeTestPair_zero_right μ⟩ ?_
  rintro r ⟨φ, hφ_supp, hφ_norm, rfl⟩
  rw [((isCurveDecomp_iff hℓ μ ν).mp hdec).2 φ]
  have hvar_int : Integrable (fun γ : CurveSpace n ℓ ↦ (curveCharge hℓ γ).variation.real E) ν :=
    integrable_of_bounded_finite ν
      (measurable_curveCharge_variation_real hℓ hE.measurableSet) ℓ fun γ ↦ by
        rw [abs_of_nonneg measureReal_nonneg]
        calc (curveCharge hℓ γ).variation.real E
          _ ≤ (curveCharge hℓ γ).variation.real univ := measureReal_mono (subset_univ _)
          _ = totalVar (curveCharge hℓ γ) := (totalVar_def _).symm
          _ ≤ curveLength hℓ γ := totalVar_curveCharge_le_curveLength hℓ γ
          _ ≤ ℓ := curveLength_le hℓ γ
  have hpair_int : Integrable (fun γ : CurveSpace n ℓ ↦
      chargeTestPair (curveCharge hℓ γ) φ) ν := by
    have hbd := isBounded_testFunction φ
    obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    exact integrable_of_bounded_finite ν
      (by simpa only [chargeTestPair_def] using
        measurable_curveCharge_pair hℓ φ.continuous.measurable hbd)
      (ℓ * max C 0) fun γ ↦ by
        rw [chargeTestPair_def]
        exact abs_chargePair_curveCharge_le hℓ γ φ.continuous.measurable hC
  have hpt : ∀ γ : CurveSpace n ℓ,
      chargeTestPair (curveCharge hℓ γ) φ ≤ (curveCharge hℓ γ).variation.real E := fun γ ↦ by
    have hnorm_le : ∀ x, ‖φ x‖ ≤ E.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      by_cases hx : x ∈ E
      · simp [hx, hφ_norm x]
      · simp [hx, image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hφ_supp hmem)]
    calc chargeTestPair (curveCharge hℓ γ) φ
      _ = chargePair (curveCharge hℓ γ) φ := chargeTestPair_def _ _
      _ ≤ |chargePair (curveCharge hℓ γ) φ| := le_abs_self _
      _ ≤ ∫ x, ‖φ x‖ ∂(curveCharge hℓ γ).variation :=
        abs_chargePair_le (curveCharge hℓ γ) φ.continuous.measurable (isBounded_testFunction φ)
      _ ≤ ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x ∂(curveCharge hℓ γ).variation :=
        integral_mono (integrable_of_bounded_finite _ φ.continuous.measurable.norm 1 fun x ↦ by
            simpa using hφ_norm x)
          ((integrableOn_const (measure_ne_top _ E)).integrable_indicator hE.measurableSet)
          hnorm_le
      _ = (curveCharge hℓ γ).variation.real E := by
          rw [integral_indicator hE.measurableSet]; simp [smul_eq_mul]
  have hρ_eq : ∫ γ, (curveCharge hℓ γ).variation.real E ∂ν = ρ.real E := by
    have hofReal : ENNReal.ofReal (∫ γ, (curveCharge hℓ γ).variation.real E ∂ν) =
        ∫⁻ γ, (curveCharge hℓ γ).variation E ∂ν := by
      rw [ofReal_integral_eq_lintegral_ofReal hvar_int
        (Eventually.of_forall fun _ ↦ measureReal_nonneg)]
      refine lintegral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
      simp [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ E)]
    rw [measureReal_def, hρ E hE.measurableSet, ← hofReal,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  rw [← hρ_eq]
  exact integral_mono hpair_int hvar_int hpt

end Helpers

/-! ### Necessity: Curve Decompositions Have Finite Signed-Measure Divergence -/

section Necessity

/-- If an $n$-dimensional charge $\mu$ admits a Smirnov decomposition $\mu = \int_{K_\ell}
[\gamma]\,d\nu(\gamma)$ ($\ell > 0$), then its distributional divergence equals the signed
endpoint difference $(e_0)_{\#}\nu - (e_\ell)_{\#}\nu$. -/
theorem hasSignedMeasureDiv_of_isCurveDecomp {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {μ : Charge n} {ν : Measure (CurveSpace n ℓ)} [IsFiniteMeasure ν]
    (hdec : IsCurveDecomp hℓ μ ν) :
    HasSignedMeasureDiv μ
      ((ν.map (fun γ ↦ γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩)).toSignedMeasure -
        (ν.map (fun γ ↦ γ.1 ⟨ℓ, right_mem_Icc.mpr hℓ.le⟩)).toSignedMeasure) := by
  let eval₀ : CurveSpace n ℓ → EuclideanSpace ℝ (Fin n) :=
    fun γ ↦ γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩
  let evalℓ : CurveSpace n ℓ → EuclideanSpace ℝ (Fin n) :=
    fun γ ↦ γ.1 ⟨ℓ, right_mem_Icc.mpr hℓ.le⟩
  change HasSignedMeasureDiv μ ((ν.map eval₀).toSignedMeasure - (ν.map evalℓ).toSignedMeasure)
  have heval₀_m : Measurable eval₀ := measurable_eval_curve ⟨0, left_mem_Icc.mpr hℓ.le⟩
  have hevalℓ_m : Measurable evalℓ := measurable_eval_curve ⟨ℓ, right_mem_Icc.mpr hℓ.le⟩
  rw [hasSignedMeasureDiv_iff]
  intro ψ
  obtain ⟨Cψ, hCψ⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  have hψ_bd : Bornology.IsBounded (Set.range (ψ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    isBounded_of_norm_le Cψ hCψ
  have hs₀ : signedIntegral (ν.map eval₀).toSignedMeasure ψ = ∫ γ, ψ (eval₀ γ) ∂ν := by
    rw [signedIntegral_eq_sub_of_eq_sub (ν.map eval₀).toSignedMeasure (ν.map eval₀) 0
        (by simp) ψ.continuous.measurable hψ_bd,
      integral_zero_measure, sub_zero,
      integral_map heval₀_m.aemeasurable ψ.continuous.aestronglyMeasurable]
  have hsℓ : signedIntegral (ν.map evalℓ).toSignedMeasure ψ = ∫ γ, ψ (evalℓ γ) ∂ν := by
    rw [signedIntegral_eq_sub_of_eq_sub (ν.map evalℓ).toSignedMeasure (ν.map evalℓ) 0
        (by simp) ψ.continuous.measurable hψ_bd,
      integral_zero_measure, sub_zero,
      integral_map hevalℓ_m.aemeasurable ψ.continuous.aestronglyMeasurable]
  rw [signedIntegral_sub_left _ _ ψ.continuous.measurable hψ_bd, hs₀, hsℓ]
  have hgrad_cont := continuous_euclidGradient_test ψ
  obtain ⟨Cg, hCg⟩ := hgrad_cont.bounded_above_of_compact_support
    (hasCompactSupport_euclidGradient_test ψ)
  rw [hdec.chargePair_eq_integral hgrad_cont.measurable (isBounded_of_norm_le Cg hCg)]
  have hcurve_grad : (fun γ : CurveSpace n ℓ ↦ chargePair (curveCharge hℓ γ) (euclidGradient ψ)) =
      fun γ ↦ ψ (evalℓ γ) - ψ (eval₀ γ) := by
    ext γ
    exact curveCharge_grad_pair hℓ γ ψ
  have hintℓ : Integrable (fun γ : CurveSpace n ℓ ↦ ψ (evalℓ γ)) ν :=
    integrable_of_bounded_finite ν (ψ.continuous.measurable.comp hevalℓ_m) Cψ fun _ ↦ hCψ _
  have hint₀ : Integrable (fun γ : CurveSpace n ℓ ↦ ψ (eval₀ γ)) ν :=
    integrable_of_bounded_finite ν (ψ.continuous.measurable.comp heval₀_m) Cψ fun _ ↦ hCψ _
  rw [hcurve_grad, integral_sub hintℓ hint₀]
  ring

/-- If an $n$-dimensional charge $\mu$ admits a Smirnov decomposition for some $\ell > 0$, then
$\mathrm{div}(\mu)$ is a real signed Borel measure. -/
theorem isMeasureDiv_of_isCurveDecomp {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {μ : Charge n} {ν : Measure (CurveSpace n ℓ)} (hdec : IsCurveDecomp hℓ μ ν) :
    IsMeasureDiv μ := by
  have : IsFiniteMeasure ν := ((isCurveDecomp_iff hℓ μ ν).mp hdec).1
  exact (isMeasureDiv_iff μ).mpr ⟨_, hasSignedMeasureDiv_of_isCurveDecomp hℓ hdec⟩

end Necessity

/-! ### Sufficiency: Lifting to $\mathbb{R}^{n+1}$ and Base Projection -/

section Sufficiency

private lemma ae_strip_vert_slope_side {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {μ : Charge n} {σ : SignedMeasure (EuclideanSpace ℝ (Fin n))}
    {νPlus : Measure (CurveSpace (n + 1) ℓ)} [IsFiniteMeasure νPlus]
    (hdecPlus : IsCurveDecomp hℓ (liftChargeDiv ℓ μ σ) νPlus)
    (hvarPlus : IsVariationDecomp hℓ (liftChargeDiv ℓ μ σ) νPlus)
    (hsatPlus : ∀ᵐ γ ∂νPlus,
      totalVar (curveCharge hℓ γ) = curveLength hℓ γ ∧ curveLength hℓ γ = ℓ)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQm : MeasurableSet Q)
    (s : ℝ) (hs_abs : |s| = 1)
    (hvar_eq_pair :
      ((liftChargeDiv ℓ μ σ).variation.real (splitCLE n ⁻¹' (Q ×ˢ Ioo 0 ℓ))) =
        chargePair (liftChargeDiv ℓ μ σ)
          ((splitCLE n ⁻¹' (Q ×ˢ Ioo 0 ℓ)).indicator (fun _ ↦ embedVert n s))) :
    ∀ᵐ γ ∂νPlus, ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) ℓ)),
      curveExt hℓ γ t ∈ splitCLE n ⁻¹' (Q ×ˢ Ioo 0 ℓ) →
        lastProj n (deriv (curveExt hℓ γ) t) = s := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin (n + 1))) := splitCLE n ⁻¹' (Q ×ˢ Ioo 0 ℓ)
  have hS : MeasurableSet S :=
    (splitCLE n).continuous.measurable (hQm.prod measurableSet_Ioo)
  let φS : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    S.indicator (fun _ ↦ embedVert n s)
  have hφS_m : Measurable φS := measurable_const.indicator hS
  have hφS_b : Bornology.IsBounded (Set.range φS) :=
    isBounded_of_norm_le 1 fun p ↦ by
      by_cases hp : p ∈ S
      · simp only [φS, hp, Set.indicator_of_mem]
        rw [norm_embedVert, hs_abs]
      · simp [φS, hp]
  have hpair_eq : chargePair (liftChargeDiv ℓ μ σ) φS =
      ∫ γ, chargePair (curveCharge hℓ γ) φS ∂νPlus :=
    hdecPlus.chargePair_eq_integral hφS_m hφS_b
  let I₁ : CurveSpace (n + 1) ℓ → ℝ := fun γ ↦ chargePair (curveCharge hℓ γ) φS
  let I₂ : CurveSpace (n + 1) ℓ → ℝ := fun γ ↦
    ∫ t in Icc (0 : ℝ) ℓ, (if curveExt hℓ γ t ∈ S then (1 : ℝ) else 0)
  have hI₁_eq : ∀ γ, I₁ γ = ∫ t in Icc (0 : ℝ) ℓ,
      (if curveExt hℓ γ t ∈ S then s * lastProj n (deriv (curveExt hℓ γ) t) else 0) := fun γ ↦ by
    simp only [I₁]
    rw [chargePair_curveCharge hℓ γ hφS_m hφS_b, intervalIntegral.integral_of_le hℓ.le,
      ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : curveExt hℓ γ t ∈ S
    · simp only [φS, ht, Set.indicator_of_mem, ↓reduceIte]
      rw [embedVert_apply, real_inner_smul_left]
      have hsing : ⟪EuclideanSpace.single (Fin.last n) (1 : ℝ),
            deriv (curveExt hℓ γ) t⟫_ℝ =
          lastProj n (deriv (curveExt hℓ γ) t) := by
        rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
        simp [(Fin.castSucc_lt_last _).ne]
      rw [hsing]
    · simp [φS, ht]
  have hI₁_le_I₂ : ∀ γ, I₁ γ ≤ I₂ γ := fun γ ↦ by
    rw [hI₁_eq γ]
    have hmeas1 : Measurable (fun t ↦
        if curveExt hℓ γ t ∈ S then s * lastProj n (deriv (curveExt hℓ γ) t) else 0) :=
      Measurable.ite ((curveExt_lipschitzWith hℓ γ).continuous.measurable hS)
        (measurable_const.mul ((lastProj_cont n).measurable.comp (measurable_deriv _)))
        measurable_const
    have hmeas2 : Measurable (fun t ↦ if curveExt hℓ γ t ∈ S then (1 : ℝ) else 0) :=
      Measurable.ite ((curveExt_lipschitzWith hℓ γ).continuous.measurable hS)
        measurable_const measurable_const
    have hint1 : Integrable (fun t ↦
        if curveExt hℓ γ t ∈ S then s * lastProj n (deriv (curveExt hℓ γ) t) else 0)
        (volume.restrict (Icc (0 : ℝ) ℓ)) :=
      integrable_of_bounded_finite _ hmeas1 1 fun t ↦ by
        by_cases ht : curveExt hℓ γ t ∈ S
        · simp only [ht, ↓reduceIte, abs_mul, hs_abs, one_mul]
          exact (abs_lastProj_le n _).trans (by
            simpa using norm_deriv_le_of_lipschitz (curveExt_lipschitzWith hℓ γ))
        · simp [ht]
    have hint2 : Integrable (fun t ↦ if curveExt hℓ γ t ∈ S then (1 : ℝ) else 0)
        (volume.restrict (Icc (0 : ℝ) ℓ)) :=
      integrable_of_bounded_finite _ hmeas2 1 fun t ↦ by
        by_cases ht : curveExt hℓ γ t ∈ S <;> simp [ht]
    refine integral_mono hint1 hint2 fun t ↦ ?_
    by_cases ht : curveExt hℓ γ t ∈ S
    · simp only [ht, ↓reduceIte]
      calc s * lastProj n (deriv (curveExt hℓ γ) t)
        _ ≤ |s * lastProj n (deriv (curveExt hℓ γ) t)| := le_abs_self _
        _ = 1 * |lastProj n (deriv (curveExt hℓ γ) t)| := by rw [abs_mul, hs_abs]
        _ ≤ 1 := by
          rw [one_mul]
          exact (abs_lastProj_le n _).trans (by
            simpa using norm_deriv_le_of_lipschitz (curveExt_lipschitzWith hℓ γ))
    · simp [ht]
  have hae_var_eq_I₂ : ∀ᵐ γ ∂νPlus, (curveCharge hℓ γ).variation.real S = I₂ γ := by
    filter_upwards [hsatPlus] with γ ⟨heom, hlen⟩
    have hvar_eq := (totalVar_curveCharge_eq_curveLength_iff hℓ γ).mp heom S hS
    have hae_norm : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) ℓ)),
        ‖deriv (curveExt hℓ γ) t‖ = 1 := by
      let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) ℓ)
      have hint_norm : Integrable (fun t ↦ ‖deriv (curveExt hℓ γ) t‖) μ₀ :=
        Integrable.of_bound (aestronglyMeasurable_deriv _ _).norm.restrict 1
          (Eventually.of_forall fun t ↦ by
            rw [Real.norm_eq_abs, abs_norm]
            simpa using norm_deriv_le_of_lipschitz (curveExt_lipschitzWith hℓ γ))
      have hint_diff : Integrable (fun t ↦ (1 : ℝ) - ‖deriv (curveExt hℓ γ) t‖) μ₀ :=
        (integrable_const (1 : ℝ)).sub hint_norm
      have hnonneg : 0 ≤ᵐ[μ₀] fun t ↦ (1 : ℝ) - ‖deriv (curveExt hℓ γ) t‖ :=
        Eventually.of_forall fun t ↦ sub_nonneg.mpr (by
          simpa using norm_deriv_le_of_lipschitz (curveExt_lipschitzWith hℓ γ))
      have hint_zero : ∫ t, ((1 : ℝ) - ‖deriv (curveExt hℓ γ) t‖) ∂μ₀ = 0 := by
        rw [integral_sub (integrable_const _) hint_norm, integral_const, smul_eq_mul, mul_one,
          measureReal_def, show μ₀ univ = ENNReal.ofReal ℓ by simp [μ₀, Real.volume_Icc],
          ENNReal.toReal_ofReal hℓ.le, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hℓ.le, ← curveLength_def, hlen, sub_self]
      have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_diff).mp hint_zero
      exact hae.mono fun t ht ↦ by change 1 - ‖deriv (curveExt hℓ γ) t‖ = 0 at ht; linarith
    have hcongr : (∫⁻ t in Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' S,
          ‖deriv (curveExt hℓ γ) t‖ₑ) =
        ∫⁻ _t in Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' S, (1 : ℝ≥0∞) := by
      refine lintegral_congr_ae ?_
      have hae' : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' S)),
          ‖deriv (curveExt hℓ γ) t‖ = 1 :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_norm
      exact hae'.mono fun t ht ↦ by dsimp only; rw [← ofReal_norm, ht, ENNReal.ofReal_one]
    have hI₂_eq : I₂ γ = (volume.restrict (Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' S)).real univ := by
      dsimp only [I₂]
      have hind : (fun t ↦ if curveExt hℓ γ t ∈ S then (1 : ℝ) else 0) =
          (curveExt hℓ γ ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) := by
        ext t; by_cases ht : curveExt hℓ γ t ∈ S <;> simp [ht]
      rw [hind, integral_indicator ((curveExt_lipschitzWith hℓ γ).continuous.measurable hS),
        Measure.restrict_restrict ((curveExt_lipschitzWith hℓ γ).continuous.measurable hS),
        Set.inter_comm]
      simp [smul_eq_mul]
    rw [measureReal_def, hvar_eq, hcongr, setLIntegral_one, hI₂_eq, measureReal_def,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hvar_int : Integrable (fun γ : CurveSpace (n + 1) ℓ ↦ (curveCharge hℓ γ).variation.real S)
      νPlus :=
    integrable_of_bounded_finite νPlus (measurable_curveCharge_variation_real hℓ hS) ℓ fun γ ↦ by
      rw [abs_of_nonneg measureReal_nonneg]
      calc (curveCharge hℓ γ).variation.real S
        _ ≤ (curveCharge hℓ γ).variation.real univ := measureReal_mono (subset_univ _)
        _ = totalVar (curveCharge hℓ γ) := (totalVar_def _).symm
        _ ≤ curveLength hℓ γ := totalVar_curveCharge_le_curveLength hℓ γ
        _ ≤ ℓ := curveLength_le hℓ γ
  have hI₁_int : Integrable I₁ νPlus :=
    integrable_of_bounded_finite νPlus
      (measurable_curveCharge_pair hℓ hφS_m hφS_b) ℓ fun γ ↦
      (abs_chargePair_curveCharge_le hℓ γ hφS_m (C := 1) fun p ↦ by
        by_cases hp : p ∈ S
        · simp only [φS, hp, Set.indicator_of_mem]
          rw [norm_embedVert, hs_abs]
        · simp [φS, hp]).trans_eq (by simp)
  have hI₂_int : Integrable I₂ νPlus := hvar_int.congr hae_var_eq_I₂
  have hvar_eq_real :
      (liftChargeDiv ℓ μ σ).variation.real S =
        ∫ γ, (curveCharge hℓ γ).variation.real S ∂νPlus := by
    have hofReal : ENNReal.ofReal (∫ γ, (curveCharge hℓ γ).variation.real S ∂νPlus) =
        ∫⁻ γ, (curveCharge hℓ γ).variation S ∂νPlus := by
      rw [ofReal_integral_eq_lintegral_ofReal hvar_int
        (Eventually.of_forall fun _ ↦ measureReal_nonneg)]
      refine lintegral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
      simp [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ S)]
    rw [measureReal_def, (isVariationDecomp_iff hℓ _ _).mp hvarPlus S hS, ← hofReal,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  have hint_diff0 : ∫ γ, (I₂ γ - I₁ γ) ∂νPlus = 0 := by
    rw [integral_sub hI₂_int hI₁_int,
      integral_congr_ae (Filter.EventuallyEq.symm hae_var_eq_I₂), ← hvar_eq_real,
      hvar_eq_pair, ← hpair_eq, sub_self]
  have hae_eq : ∀ᵐ γ ∂νPlus, I₂ γ = I₁ γ := by
    have hae_0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun γ ↦ sub_nonneg.mpr (hI₁_le_I₂ γ)) (hI₂_int.sub hI₁_int)).mp
      hint_diff0
    exact hae_0.mono fun γ hγ ↦ by change I₂ γ - I₁ γ = 0 at hγ; linarith
  filter_upwards [hae_eq] with γ hγ
  have hdiff_t : ∫ t in Icc (0 : ℝ) ℓ,
      (if curveExt hℓ γ t ∈ S then 1 - s * lastProj n (deriv (curveExt hℓ γ) t) else 0) = 0 := by
    have hsub_fun : (fun t ↦
          if curveExt hℓ γ t ∈ S then 1 - s * lastProj n (deriv (curveExt hℓ γ) t) else 0) =
        fun t ↦ (if curveExt hℓ γ t ∈ S then (1 : ℝ) else 0) -
          (if curveExt hℓ γ t ∈ S then s * lastProj n (deriv (curveExt hℓ γ) t) else 0) := by
      ext t; by_cases ht : curveExt hℓ γ t ∈ S <;> simp [ht]
    have hmeas1 : Measurable (fun t ↦
        if curveExt hℓ γ t ∈ S then s * lastProj n (deriv (curveExt hℓ γ) t) else 0) :=
      Measurable.ite ((curveExt_lipschitzWith hℓ γ).continuous.measurable hS)
        (measurable_const.mul ((lastProj_cont n).measurable.comp (measurable_deriv _)))
        measurable_const
    have hmeas2 : Measurable (fun t ↦ if curveExt hℓ γ t ∈ S then (1 : ℝ) else 0) :=
      Measurable.ite ((curveExt_lipschitzWith hℓ γ).continuous.measurable hS)
        measurable_const measurable_const
    have hint1 : Integrable (fun t ↦
        if curveExt hℓ γ t ∈ S then s * lastProj n (deriv (curveExt hℓ γ) t) else 0)
        (volume.restrict (Icc (0 : ℝ) ℓ)) :=
      integrable_of_bounded_finite _ hmeas1 1 fun t ↦ by
        by_cases ht : curveExt hℓ γ t ∈ S
        · simp only [ht, ↓reduceIte, abs_mul, hs_abs, one_mul]
          exact (abs_lastProj_le n _).trans (by
            simpa using norm_deriv_le_of_lipschitz (curveExt_lipschitzWith hℓ γ))
        · simp [ht]
    have hint2 : Integrable (fun t ↦ if curveExt hℓ γ t ∈ S then (1 : ℝ) else 0)
        (volume.restrict (Icc (0 : ℝ) ℓ)) :=
      integrable_of_bounded_finite _ hmeas2 1 fun t ↦ by
        by_cases ht : curveExt hℓ γ t ∈ S <;> simp [ht]
    rw [hsub_fun, integral_sub hint2 hint1]
    change I₂ γ - _ = 0
    rw [← hI₁_eq γ, hγ, sub_self]
  have hnonneg_t : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) ℓ)] fun t ↦
      if curveExt hℓ γ t ∈ S then 1 - s * lastProj n (deriv (curveExt hℓ γ) t) else 0 :=
    Eventually.of_forall fun t ↦ by
      dsimp only [Pi.zero_apply]
      split_ifs with ht
      · rw [sub_nonneg]
        calc s * lastProj n (deriv (curveExt hℓ γ) t)
          _ ≤ |s * lastProj n (deriv (curveExt hℓ γ) t)| := le_abs_self _
          _ = 1 * |lastProj n (deriv (curveExt hℓ γ) t)| := by rw [abs_mul, hs_abs]
          _ ≤ 1 := by
            rw [one_mul]
            exact (abs_lastProj_le n _).trans (by
              simpa using norm_deriv_le_of_lipschitz (curveExt_lipschitzWith hℓ γ))
      · exact le_rfl
  have hint_diff_t : Integrable (fun t ↦
      if curveExt hℓ γ t ∈ S then 1 - s * lastProj n (deriv (curveExt hℓ γ) t) else 0)
      (volume.restrict (Icc (0 : ℝ) ℓ)) := by
    have hm : Measurable (fun t ↦
        if curveExt hℓ γ t ∈ S then 1 - s * lastProj n (deriv (curveExt hℓ γ) t) else 0) :=
      Measurable.ite ((curveExt_lipschitzWith hℓ γ).continuous.measurable hS)
        (measurable_const.sub (measurable_const.mul ((lastProj_cont n).measurable.comp
          (measurable_deriv _))))
        measurable_const
    exact integrable_of_bounded_finite _ hm 2 fun t ↦ by
      by_cases ht : curveExt hℓ γ t ∈ S
      · simp only [ht, ↓reduceIte]
        have hle : |s * lastProj n (deriv (curveExt hℓ γ) t)| ≤ 1 := by
          rw [abs_mul, hs_abs, one_mul]
          exact (abs_lastProj_le n _).trans (by
            simpa using norm_deriv_le_of_lipschitz (curveExt_lipschitzWith hℓ γ))
        exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
      · simp [ht]
  have hae_t := (integral_eq_zero_iff_of_nonneg_ae hnonneg_t hint_diff_t).mp hdiff_t
  refine hae_t.mono fun t ht hmem ↦ ?_
  change (if curveExt hℓ γ t ∈ S then 1 - s * lastProj n (deriv (curveExt hℓ γ) t) else 0) = 0 at ht
  have hmem' : curveExt hℓ γ t ∈ S := hmem
  simp only [hmem', ↓reduceIte] at ht
  have hs_sq : s * s = 1 := by
    rcases abs_eq zero_le_one |>.mp hs_abs with rfl | rfl <;> norm_num
  have h1 : s * lastProj n (deriv (curveExt hℓ γ) t) = 1 := by linarith
  calc lastProj n (deriv (curveExt hℓ γ) t)
    _ = (s * s) * lastProj n (deriv (curveExt hℓ γ) t) := by rw [hs_sq, one_mul]
    _ = s * (s * lastProj n (deriv (curveExt hℓ γ) t)) := by ring
    _ = s := by rw [h1, mul_one]

/-- **Theorem 2.2** (`\label{ThC}`, sufficiency with explicit divergence $\sigma$): If
$\mathrm{div}(\mu) = \sigma$ for a finite signed Borel measure $\sigma$, then for every $\ell > 0$
there exists a finite positive Borel measure $\nu$ on $K_\ell$ such that
$\mu = \int_{K_\ell} [\gamma]\,d\nu(\gamma)$,
$\lvert\!\lvert\mu\rvert\!\rvert =
\int_{K_\ell} \lvert\!\lvert[\gamma]\rvert\!\rvert\,d\nu(\gamma)$,
and $\nu$-almost every $\gamma \in K_\ell$ takes values in
$\mathrm{supp}(\lvert\!\lvert\mu\rvert\!\rvert)$ and satisfies $\mathrm{var}([\gamma]) = L(\gamma)$.
-/
theorem exists_smirnov_decomp_of_hasSignedMeasureDiv {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {μ : Charge n} {σ : SignedMeasure (EuclideanSpace ℝ (Fin n))}
    (hdiv : HasSignedMeasureDiv μ σ) :
    ∃ ν : Measure (CurveSpace n ℓ),
      IsFiniteMeasure ν ∧
      IsCurveDecomp hℓ μ ν ∧
      IsVariationDecomp hℓ μ ν ∧
      (∀ᵐ γ ∂ν, (∀ t : Icc (0 : ℝ) ℓ, γ.1 t ∈ μ.variation.support) ∧
        totalVar (curveCharge hℓ γ) = curveLength hℓ γ) := by
  let μPlus := liftChargeDiv ℓ μ σ
  have hdivPlus : IsDivFree μPlus := isDivFree_liftChargeDiv hℓ hdiv
  obtain ⟨νPlus, hνPlus_fin, hdecPlus, hvarPlus, haePlus⟩ :=
    exists_smirnov_decomp_of_isDivFree hℓ hdivPlus
  obtain ⟨P, hPm, hPpos, hPneg⟩ := σ.toJordanDecomposition.mutuallySingular
  let Spos : Set (EuclideanSpace ℝ (Fin (n + 1))) := splitCLE n ⁻¹' (P ×ˢ Ioo 0 ℓ)
  let Sneg : Set (EuclideanSpace ℝ (Fin (n + 1))) := splitCLE n ⁻¹' (Pᶜ ×ˢ Ioo 0 ℓ)
  have hSpos : MeasurableSet Spos := (splitCLE n).continuous.measurable (hPm.prod measurableSet_Ioo)
  have hSneg : MeasurableSet Sneg :=
    (splitCLE n).continuous.measurable (hPm.compl.prod measurableSet_Ioo)
  have hIoo_sub : (volume.restrict (Icc (0 : ℝ) ℓ)).real (Ioo 0 ℓ) =
      (volume.restrict (Ioo (0 : ℝ) ℓ)).real (Ioo 0 ℓ) := by
    simp only [measureReal_def]
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr Ioo_subset_Icc_self,
      Measure.restrict_apply measurableSet_Ioo, Set.inter_self]
  have hvar_pos : μPlus.variation.real Spos =
      chargePair μPlus (Spos.indicator (fun _ ↦ embedVert n 1)) := by
    let φpos := Spos.indicator (fun _ ↦ embedVert n (1 : ℝ))
    have hφpos_m : Measurable φpos := measurable_const.indicator hSpos
    have hφpos_b : Bornology.IsBounded (Set.range φpos) :=
      isBounded_of_norm_le 1 fun p ↦ by by_cases hp : p ∈ Spos <;> simp [φpos, hp]
    rw [chargePair_liftChargeDiv ℓ μ σ hφpos_m hφpos_b]
    have hhoriz0 : (fun x ↦ piProj n (φpos (snocVec n x 0) - φpos (snocVec n x ℓ))) = 0 := by
      ext x j
      have hn0 : snocVec n x (0 : ℝ) ∉ Spos := by simp [Spos]
      have hnℓ : snocVec n x ℓ ∉ Spos := by simp [Spos]
      simp [φpos, hn0, hnℓ]
    have hind_eq : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
        lastProj n (φpos ((splitCLE n).symm q)) =
          (P ×ˢ Ioo 0 ℓ).indicator (fun _ ↦ (1 : ℝ)) q := fun q ↦ by
      rw [lastProj_apply]
      dsimp only [φpos]
      by_cases hq : q ∈ P ×ˢ Ioo 0 ℓ
      · have hmem : (splitCLE n).symm q ∈ Spos := by simpa [Spos] using hq
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hq]
        simp
      · have hmem : (splitCLE n).symm q ∉ Spos := by simpa [Spos] using hq
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hq]
        simp
    simp_rw [hhoriz0, chargePair_zero_right, zero_sub, hind_eq,
      integral_indicator (hPm.prod measurableSet_Ioo), setIntegral_const, smul_eq_mul, mul_one]
    have hpos_zero : (σ.toJordanDecomposition.posPart.prod (volume.restrict (Icc 0 ℓ))).real
        (P ×ˢ Ioo 0 ℓ) = 0 := by
      simp [measureReal_def, Measure.prod_prod, hPpos]
    rw [hpos_zero, zero_sub, neg_neg, measureReal_def,
      liftChargeDiv_variation_strip_eq ℓ μ σ hSpos (fun _ hp ↦ ⟨Set.mem_univ _, hp.2⟩),
      Measure.map_apply (splitCLE n).symm.continuous.measurable hSpos,
      show (splitCLE n).symm ⁻¹' Spos = P ×ˢ Ioo 0 ℓ by ext q; simp [Spos],
      Measure.prod_prod, measureReal_def, Measure.prod_prod, SignedMeasure.totalVariation,
      add_apply, hPpos, zero_add, ENNReal.toReal_mul, ENNReal.toReal_mul]
    congr 1
    simpa [measureReal_def] using hIoo_sub.symm
  have hvar_neg : μPlus.variation.real Sneg =
      chargePair μPlus (Sneg.indicator (fun _ ↦ embedVert n (-1))) := by
    let φneg := Sneg.indicator (fun _ ↦ embedVert n (-1 : ℝ))
    have hφneg_m : Measurable φneg := measurable_const.indicator hSneg
    have hφneg_b : Bornology.IsBounded (Set.range φneg) :=
      isBounded_of_norm_le 1 fun p ↦ by by_cases hp : p ∈ Sneg <;> simp [φneg, hp]
    rw [chargePair_liftChargeDiv ℓ μ σ hφneg_m hφneg_b]
    have hhoriz0 : (fun x ↦ piProj n (φneg (snocVec n x 0) - φneg (snocVec n x ℓ))) = 0 := by
      ext x j
      have hn0 : snocVec n x (0 : ℝ) ∉ Sneg := by simp [Sneg]
      have hnℓ : snocVec n x ℓ ∉ Sneg := by simp [Sneg]
      simp [φneg, hn0, hnℓ]
    have hind_eq : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
        lastProj n (φneg ((splitCLE n).symm q)) =
          (Pᶜ ×ˢ Ioo 0 ℓ).indicator (fun _ ↦ (-1 : ℝ)) q := fun q ↦ by
      rw [lastProj_apply]
      dsimp only [φneg]
      by_cases hq : q ∈ Pᶜ ×ˢ Ioo 0 ℓ
      · have hmem : (splitCLE n).symm q ∈ Sneg := by simpa [Sneg] using hq
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hq]
        simp
      · have hmem : (splitCLE n).symm q ∉ Sneg := by simpa [Sneg] using hq
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hq]
        simp
    simp_rw [hhoriz0, chargePair_zero_right, zero_sub, hind_eq,
      integral_indicator (hPm.compl.prod measurableSet_Ioo), setIntegral_const, smul_eq_mul,
      mul_neg_one]
    have hneg_zero : (σ.toJordanDecomposition.negPart.prod (volume.restrict (Icc 0 ℓ))).real
        (Pᶜ ×ˢ Ioo 0 ℓ) = 0 := by
      simp [measureReal_def, Measure.prod_prod, hPneg]
    rw [hneg_zero, neg_zero, sub_zero, neg_neg, measureReal_def,
      liftChargeDiv_variation_strip_eq ℓ μ σ hSneg (fun _ hp ↦ ⟨Set.mem_univ _, hp.2⟩),
      Measure.map_apply (splitCLE n).symm.continuous.measurable hSneg,
      show (splitCLE n).symm ⁻¹' Sneg = Pᶜ ×ˢ Ioo 0 ℓ by ext q; simp [Sneg],
      Measure.prod_prod, measureReal_def, Measure.prod_prod, SignedMeasure.totalVariation,
      add_apply, hPneg, add_zero, ENNReal.toReal_mul, ENNReal.toReal_mul]
    congr 1
    simpa [measureReal_def] using hIoo_sub.symm
  have hae_pos := ae_strip_vert_slope_side hℓ hdecPlus hvarPlus
    (haePlus.mono fun _ h ↦ h.2) hPm 1 (by norm_num) hvar_pos
  have hae_neg := ae_strip_vert_slope_side hℓ hdecPlus hvarPlus
    (haePlus.mono fun _ h ↦ h.2) hPm.compl (-1) (by norm_num) hvar_neg
  have hae_strip : ∀ᵐ γ ∂νPlus, HasStripVerticalSlope hℓ P γ := by
    filter_upwards [haePlus, hae_pos, hae_neg] with γ ⟨hsupp, _⟩ hpos hneg
    refine ⟨fun t ↦ (support_liftChargeDiv_subset hℓ hdiv (hsupp t)).2, hpos, hneg⟩
  let D : Set (CurveSpace (n + 1) ℓ) := stripBaseDomain hℓ P
  have hD_meas : MeasurableSet D := measurableSet_stripBaseDomain hℓ hPm
  let ν : Measure (CurveSpace n ℓ) := (νPlus.restrict D).map (piProjCurve hℓ)
  have hν_fin : IsFiniteMeasure ν := inferInstance
  have hdec : IsCurveDecomp hℓ μ ν := by
    refine (isCurveDecomp_iff hℓ μ ν).mpr ⟨hν_fin, fun φ ↦ ?_⟩
    let H₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := splitCLE n ⁻¹' (univ ×ˢ {0})
    have hH₀ : MeasurableSet H₀ :=
      (splitCLE n).continuous.measurable (MeasurableSet.univ.prod (measurableSet_singleton 0))
    let φPlus : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
      H₀.indicator (fun p ↦ embedHoriz n (φ (piProj n p)))
    have hφPlus_m : Measurable φPlus :=
      ((embedHoriz n).continuous.measurable.comp
        (φ.continuous.measurable.comp (piProj_cont n).measurable)).indicator hH₀
    obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    have hφPlus_b : Bornology.IsBounded (Set.range φPlus) :=
      isBounded_of_norm_le (max Cφ 0) fun p ↦ by
        by_cases hp : p ∈ H₀
        · simp only [φPlus, hp, Set.indicator_of_mem, norm_embedHoriz]
          exact (hCφ _).trans (le_max_left Cφ 0)
        · simp [φPlus, hp]
    have hμ_eq : chargeTestPair μ φ = chargePair μPlus φPlus := by
      rw [chargeTestPair_def, chargePair_liftChargeDiv ℓ μ σ hφPlus_m hφPlus_b]
      have hhoriz : (fun x ↦ piProj n (φPlus (snocVec n x 0) - φPlus (snocVec n x ℓ))) = φ := by
        ext x j
        have h0 : snocVec n x (0 : ℝ) ∈ H₀ := by simp [H₀]
        have hℓ_not : snocVec n x ℓ ∉ H₀ := by simp [H₀, hℓ.ne']
        simp [φPlus, h0, hℓ_not]
      have hvert : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
          lastProj n (φPlus ((splitCLE n).symm q)) = 0 := fun q ↦ by
        rw [lastProj_apply]
        dsimp only [φPlus]
        by_cases hq : (splitCLE n).symm q ∈ H₀
        · rw [Set.indicator_of_mem hq]; simp
        · rw [Set.indicator_of_notMem hq]; simp
      simp_rw [hhoriz, hvert, integral_zero, sub_self, sub_zero]
    have hint_Plus : Integrable (fun γ ↦ chargePair (curveCharge hℓ γ) φPlus) νPlus :=
      integrable_of_bounded_finite νPlus
        (measurable_curveCharge_pair hℓ hφPlus_m hφPlus_b) (ℓ * max Cφ 0) fun γ ↦
        (abs_chargePair_curveCharge_le hℓ γ hφPlus_m (C := max Cφ 0) fun p ↦ by
          by_cases hp : p ∈ H₀
          · simp only [φPlus, hp, Set.indicator_of_mem, norm_embedHoriz]
            exact (hCφ _).trans (le_max_left Cφ 0)
          · simp [φPlus, hp]).trans_eq (by simp)
    have hDc0 : ∫ γ in Dᶜ, chargePair (curveCharge hℓ γ) φPlus ∂νPlus = 0 := by
      refine integral_eq_zero_of_ae ?_
      refine (ae_restrict_iff' hD_meas.compl).mpr ?_
      filter_upwards [hae_strip] with γ hstrip hγDc
      exact (curveCharge_baseSlice_eq_zero_of_notMem_stripBaseDomain hℓ hstrip hγDc).2
        φ φ.continuous.measurable (isBounded_testFunction φ)
    have hD_eq : ∫ γ in D, chargePair (curveCharge hℓ γ) φPlus ∂νPlus =
        ∫ γ in D, chargePair (curveCharge hℓ (piProjCurve hℓ γ)) φ ∂νPlus := by
      refine setIntegral_congr_ae hD_meas ?_
      filter_upwards [hae_strip] with γ hstrip hγD
      exact (chargePair_curveCharge_piProjCurve_eq_baseIndicator hℓ hstrip hγD
        φ.continuous.measurable (isBounded_testFunction φ)).symm
    have hmap_eq : ∫ γ', chargeTestPair (curveCharge hℓ γ') φ ∂ν =
        ∫ γ in D, chargePair (curveCharge hℓ (piProjCurve hℓ γ)) φ ∂νPlus := by
      have hm_pair : Measurable (fun γ' : CurveSpace n ℓ ↦ chargeTestPair (curveCharge hℓ γ') φ) :=
        by simpa only [chargeTestPair_def] using
          measurable_curveCharge_pair hℓ φ.continuous.measurable (isBounded_testFunction φ)
      rw [integral_map (measurable_piProjCurve hℓ).aemeasurable hm_pair.aestronglyMeasurable]
      simp_rw [chargeTestPair_def]
    rw [hμ_eq, hdecPlus.chargePair_eq_integral hφPlus_m hφPlus_b,
      ← integral_add_compl hD_meas hint_Plus, hDc0, add_zero, hD_eq, hmap_eq]
  obtain ⟨ρ, hρ_fin, hρ_eq⟩ := variationMeasure_of_curves hℓ ν
  have hopen_le : ∀ E : Set (EuclideanSpace ℝ (Fin n)), IsOpen E → μ.variation E ≤ ρ E :=
    fun E hE ↦ open_variation_le_of_isCurveDecomp hℓ hdec ρ hρ_eq hE
  let H₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := splitCLE n ⁻¹' (univ ×ˢ {0})
  have hH₀ : MeasurableSet H₀ :=
    (splitCLE n).continuous.measurable (MeasurableSet.univ.prod (measurableSet_singleton 0))
  have hlen_le_base :
      ∫⁻ γ', ENNReal.ofReal (curveLength hℓ γ') ∂ν ≤ μ.variation univ := by
    calc ∫⁻ γ', ENNReal.ofReal (curveLength hℓ γ') ∂ν
      _ = ∫⁻ γ in D, ENNReal.ofReal (curveLength hℓ (piProjCurve hℓ γ)) ∂νPlus := by
          dsimp only [ν]
          rw [lintegral_map (f := fun γ' : CurveSpace n ℓ ↦ ENNReal.ofReal (curveLength hℓ γ'))
            (ENNReal.measurable_ofReal.comp (measurable_curveLength hℓ))
            (measurable_piProjCurve hℓ)]
      _ ≤ ∫⁻ γ in D, (curveCharge hℓ γ).variation H₀ ∂νPlus := by
          refine lintegral_mono_ae ?_
          filter_upwards [(ae_restrict_iff' hD_meas).mpr
            ((hae_strip.and haePlus).mono fun γ ⟨hstrip, _, heom, _⟩ hγD ↦
              curveLength_piProjCurve_le_baseVariation hℓ hstrip hγD heom)] with γ h
          exact h
      _ ≤ ∫⁻ γ, (curveCharge hℓ γ).variation H₀ ∂νPlus := setLIntegral_le_lintegral D _
      _ = μPlus.variation H₀ := ((isVariationDecomp_iff hℓ _ _).mp hvarPlus H₀ hH₀).symm
      _ = μ.variation univ := liftChargeDiv_variation_base_eq hℓ μ σ MeasurableSet.univ
  have hρ_le_len : ρ univ ≤ ∫⁻ γ', ENNReal.ofReal (curveLength hℓ γ') ∂ν := by
    rw [hρ_eq univ MeasurableSet.univ]
    refine lintegral_mono fun γ' ↦ ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ univ), ← measureReal_def, ← totalVar_def]
    exact ENNReal.ofReal_le_ofReal (totalVar_curveCharge_le_curveLength hℓ γ')
  have hchain : μ.variation univ = ρ univ :=
    le_antisymm (hopen_le univ isOpen_univ) (hρ_le_len.trans hlen_le_base)
  have hvar_eq : μ.variation = ρ :=
    measure_eq_of_open_le_of_univ_eq μ.variation ρ hopen_le hchain
  have hvardec : IsVariationDecomp hℓ μ ν :=
    (isVariationDecomp_iff hℓ μ ν).mpr fun E hE ↦ by rw [hvar_eq, hρ_eq E hE]
  have hsat_ae : ∀ᵐ γ' ∂ν, totalVar (curveCharge hℓ γ') = curveLength hℓ γ' := by
    have hint_eq : ∫⁻ γ', (curveCharge hℓ γ').variation univ ∂ν =
        ∫⁻ γ', ENNReal.ofReal (curveLength hℓ γ') ∂ν := by
      rw [← hρ_eq univ MeasurableSet.univ, ← hchain]
      exact le_antisymm (hchain.le.trans hρ_le_len) hlen_le_base
    have hvar_int : Integrable (fun γ' : CurveSpace n ℓ ↦ totalVar (curveCharge hℓ γ')) ν :=
      integrable_of_bounded_finite ν
        (by simpa [totalVar_def] using measurable_curveCharge_variation_real hℓ MeasurableSet.univ)
        ℓ fun γ' ↦ by
          rw [abs_of_nonneg (totalVar_nonneg _)]
          exact (totalVar_curveCharge_le_curveLength hℓ γ').trans (curveLength_le hℓ γ')
    have hlen_int : Integrable (fun γ' : CurveSpace n ℓ ↦ curveLength hℓ γ') ν :=
      integrable_of_bounded_finite ν (measurable_curveLength hℓ) ℓ fun γ' ↦ by
        rw [abs_of_nonneg (curveLength_nonneg hℓ γ')]; exact curveLength_le hℓ γ'
    have hreal_eq : ∫ γ', (curveLength hℓ γ' - totalVar (curveCharge hℓ γ')) ∂ν = 0 := by
      have h1 : ENNReal.ofReal (∫ γ', totalVar (curveCharge hℓ γ') ∂ν) =
          ∫⁻ γ', (curveCharge hℓ γ').variation univ ∂ν := by
        rw [ofReal_integral_eq_lintegral_ofReal hvar_int
          (Eventually.of_forall fun _ ↦ totalVar_nonneg _)]
        refine lintegral_congr_ae (Eventually.of_forall fun γ' ↦ ?_)
        simp [totalVar_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ univ)]
      have h2 : ENNReal.ofReal (∫ γ', curveLength hℓ γ' ∂ν) =
          ∫⁻ γ', ENNReal.ofReal (curveLength hℓ γ') ∂ν :=
        ofReal_integral_eq_lintegral_ofReal hlen_int
          (Eventually.of_forall fun _ ↦ curveLength_nonneg hℓ _)
      rw [← h1, ← h2] at hint_eq
      have hsub := congrArg ENNReal.toReal hint_eq
      rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ totalVar_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ curveLength_nonneg hℓ _)] at hsub
      rw [integral_sub hlen_int hvar_int, hsub, sub_self]
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun γ' ↦ sub_nonneg.mpr (totalVar_curveCharge_le_curveLength hℓ γ'))
      (hlen_int.sub hvar_int)).mp hreal_eq
    exact hae0.mono fun γ' hγ' ↦ by
      change curveLength hℓ γ' - totalVar (curveCharge hℓ γ') = 0 at hγ'; linarith
  have hsupp_ae : ∀ᵐ γ' ∂ν, ∀ t : Icc (0 : ℝ) ℓ, γ'.1 t ∈ μ.variation.support := by
    let SuppSet : Set (CurveSpace n ℓ) :=
      { γ' : CurveSpace n ℓ | ∀ t : Icc (0 : ℝ) ℓ, γ'.1 t ∈ μ.variation.support }
    have hSuppSet_closed : IsClosed SuppSet := by
      have heq : SuppSet = ⋂ t : Icc (0 : ℝ) ℓ,
          (fun γ' : CurveSpace n ℓ ↦ γ'.1 t) ⁻¹' μ.variation.support := by
        ext γ'; simp [SuppSet]
      rw [heq]
      exact isClosed_iInter fun t ↦
        Measure.isClosed_support.preimage (continuous_eval_curve t)
    dsimp only [ν]
    change ∀ᵐ γ' ∂((νPlus.restrict D).map (piProjCurve hℓ)), γ' ∈ SuppSet
    rw [ae_map_iff (p := fun γ' : CurveSpace n ℓ ↦ γ' ∈ SuppSet)
      (measurable_piProjCurve hℓ).aemeasurable hSuppSet_closed.measurableSet]
    refine (ae_restrict_iff' hD_meas).mpr ?_
    filter_upwards [haePlus] with γ ⟨hsupp, _⟩ _ t
    rw [piProjCurve_apply]
    exact (support_liftChargeDiv_subset hℓ hdiv (hsupp t)).1
  refine ⟨ν, hν_fin, hdec, hvardec, ?_⟩
  filter_upwards [hsupp_ae, hsat_ae] with γ' h1 h2
  exact ⟨h1, h2⟩

/-- **Theorem 2.2** (`\label{ThC}`, sufficiency): If $\mathrm{div}(\mu)$ is a finite real signed
Borel measure, then for every $\ell > 0$ there exists a finite positive Borel measure $\nu$ on
$K_\ell$ such that $\mu = \int_{K_\ell} [\gamma]\,d\nu(\gamma)$,
$\lvert\!\lvert\mu\rvert\!\rvert =
\int_{K_\ell} \lvert\!\lvert[\gamma]\rvert\!\rvert\,d\nu(\gamma)$,
and $\nu$-almost every $\gamma \in K_\ell$ takes values in
$\mathrm{supp}(\lvert\!\lvert\mu\rvert\!\rvert)$ and satisfies $\mathrm{var}([\gamma]) = L(\gamma)$.
-/
theorem exists_smirnov_decomp_of_isMeasureDiv {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {μ : Charge n} (hdiv : IsMeasureDiv μ) :
    ∃ ν : Measure (CurveSpace n ℓ),
      IsFiniteMeasure ν ∧
      IsCurveDecomp hℓ μ ν ∧
      IsVariationDecomp hℓ μ ν ∧
      (∀ᵐ γ ∂ν, (∀ t : Icc (0 : ℝ) ℓ, γ.1 t ∈ μ.variation.support) ∧
        totalVar (curveCharge hℓ γ) = curveLength hℓ γ) := by
  obtain ⟨σ, hσ⟩ := (isMeasureDiv_iff μ).mp hdiv
  exact exists_smirnov_decomp_of_hasSignedMeasureDiv hℓ hσ

end Sufficiency

/-! ### Full Theorem 2.2 Equivalences -/

section Equivalences

/-- **Theorem 2.2**: An $n$-dimensional charge $\mu$ admits a weak Smirnov curve
decomposition $\mu = \int_{K_\ell} [\gamma]\,d\nu(\gamma)$ for some $\ell > 0$ if and only if
its distributional divergence is a real signed Borel measure. -/
theorem isMeasureDiv_iff_exists_curveDecomp {n : ℕ} (μ : Charge n) :
    IsMeasureDiv μ ↔
      ∃ (ℓ : ℝ) (hℓ : 0 < ℓ) (ν : Measure (CurveSpace n ℓ)), IsCurveDecomp hℓ μ ν := by
  constructor
  · intro hdiv
    obtain ⟨ν, _, hdec, _⟩ := exists_smirnov_decomp_of_isMeasureDiv zero_lt_one hdiv
    exact ⟨1, zero_lt_one, ν, hdec⟩
  · rintro ⟨ℓ, hℓ, ν, hdec⟩
    exact isMeasureDiv_of_isCurveDecomp hℓ hdec

/-- **Theorem 2.2** (`\label{ThC}`, all $\ell > 0$): An $n$-dimensional charge $\mu$ admits a
weak Smirnov curve decomposition for every $\ell > 0$ (indeed with variation saturation, support
concentration, and $\mathrm{var}([\gamma]) = L(\gamma)$ a.e.) if and only if its distributional
divergence is a real signed Borel measure. -/
theorem isMeasureDiv_iff_forall_curveDecomp {n : ℕ} (μ : Charge n) :
    IsMeasureDiv μ ↔
      ∀ (ℓ : ℝ) (hℓ : 0 < ℓ), ∃ ν : Measure (CurveSpace n ℓ),
        IsFiniteMeasure ν ∧
        IsCurveDecomp hℓ μ ν ∧
        IsVariationDecomp hℓ μ ν ∧
        (∀ᵐ γ ∂ν, (∀ t : Icc (0 : ℝ) ℓ, γ.1 t ∈ μ.variation.support) ∧
          totalVar (curveCharge hℓ γ) = curveLength hℓ γ) := by
  constructor
  · intro hdiv ℓ hℓ
    exact exists_smirnov_decomp_of_isMeasureDiv hℓ hdiv
  · intro hall
    obtain ⟨ν, _, hdec, _⟩ := hall 1 zero_lt_one
    exact isMeasureDiv_of_isCurveDecomp zero_lt_one hdec

end Equivalences

end Papers.arxiv_2405_13406
