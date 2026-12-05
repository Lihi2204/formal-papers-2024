module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Schmidt, "Explicit bounds for a
   Gaussian decomposition Lemma of Sellke", arXiv:2402.15007, https://arxiv.org/abs/2402.15007.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2402_15007.Defs

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Module.Basic
import Papers.arxiv_2402_15007.AnalyticBounds
import Papers.arxiv_2402_15007.Convexity
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Sellke's Gaussian Mixture Decomposition with Explicit Bounds (`arXiv:2402.15007`)

Main results of Tobias Schmidt's note *"Explicit bounds for a Gaussian decomposition Lemma of
Sellke"* (`arXiv:2402.15007`), proved under standard Lean axioms:

1. Exact Radon–Nikodym density `dμ / dμ^{× n}` for the standard Gaussian measure `μ` on any
   finite-dimensional real inner product space.
2. Sellke's Gaussian decomposition with explicit constant `C = 32 n^2 / (n^2 - 1)` for the
   standard Gaussian measure on `EuclideanSpace ℝ (Fin d)` (`Lemma 1`).
3. Extension of the explicit decomposition to any centered Gaussian measure `μ` on a
   finite-dimensional real normed space `Ω` by factorizing `μ` through a non-degenerate standard
   Gaussian on `EuclideanSpace ℝ (Fin d)` admitting a continuous linear left-inverse.
4. Removal of the smallness condition `π (2 log(δ⁻¹) + 8) ≤ δ⁻¹` in exchange for a larger
   constant `C > 0` whenever `μ(Kᶜ) ≤ δ < 0.5` (`Remark`, `main.tex` L79–L81).

## Main declarations

- `Papers.arxiv_2402_15007.stdGaussian_eq_withDensity_measureDilate`: explicit density of
  `stdGaussian E` with respect to `measureDilate (stdGaussian E) n`.
- `Papers.arxiv_2402_15007.sellke_gaussian_decomposition_stdGaussian`: explicit decomposition
  on `EuclideanSpace ℝ (Fin d)` for `stdGaussian`.
- `Papers.arxiv_2402_15007.sellke_gaussian_decomposition`: explicit decomposition (`Lemma 1`)
  for any centered Gaussian measure `μ` on a finite-dimensional real normed space `Ω`.
- `Papers.arxiv_2402_15007.sellke_gaussian_decomposition_of_lt_half`: qualitative-constant
  decomposition assuming only `μ(Kᶜ) ≤ δ < 0.5`.

## Source correspondence

- Density `dμ / dμ^{× n}`: `main.tex` (L57–L60).
- Lemma 1 and proof: `main.tex` (L62–L213).
- Remark removing `π (2 log(δ⁻¹) + 8) ≤ δ⁻¹`: `main.tex` (L79–L81).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15007

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace Matrix MatrixOrder

/-! ### Radon–Nikodym density under dilation for standard Gaussian measures -/

/-- For `n > 0`, the standard Gaussian measure `μ` on a finite-dimensional real inner product
space `E` has density `x ↦ n ^ (finrank ℝ E) * exp (-((n^2 - 1) / (2 * n^2)) * ‖x‖^2)` with
respect to its `n`-dilation `measureDilate μ n`. -/
theorem stdGaussian_eq_withDensity_measureDilate (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℝ} (hn : 0 < n) :
    ProbabilityTheory.stdGaussian E =
      (measureDilate (ProbabilityTheory.stdGaussian E) n).withDensity
        (fun x ↦ ENNReal.ofReal
          (n ^ (Module.finrank ℝ E) * Real.exp (-((n ^ 2 - 1) / (2 * n ^ 2)) * ‖x‖ ^ 2))) := by
  let d : ℕ := Module.finrank ℝ E
  let f : E → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
  let h : E → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (n ^ d * Real.exp (-((n ^ 2 - 1) / (2 * n ^ 2)) * ‖x‖ ^ 2))
  have hf_meas : Measurable f := by
    unfold f
    fun_prop
  have hh_meas : Measurable h := by
    unfold h
    fun_prop
  have hstd : ProbabilityTheory.stdGaussian E = volume.withDensity f :=
    TauCeti.Probability.stdGaussian_eq_withDensity_norm E
  let u : ℝˣ := (isUnit_iff_ne_zero.2 hn.ne').unit
  let e : E ≃ᵐ E := (Homeomorph.smul u).toMeasurableEquiv
  have he_apply : (⇑e : E → E) = (fun x ↦ n • x) := rfl
  have he_symm_apply : (⇑e.symm : E → E) = (fun x ↦ n⁻¹ • x) := by
    ext x
    change u⁻¹ • x = n⁻¹ • x
    rw [Units.smul_def, Units.val_inv_eq_inv_val]
    rfl
  have hvol_map : (volume : Measure E).map e = ENNReal.ofReal (n⁻¹ ^ d) • volume := by
    have habs : |(n ^ d)⁻¹| = n⁻¹ ^ d := by
      rw [abs_of_pos (by positivity), inv_pow]
    rw [he_apply, Measure.map_addHaar_smul volume hn.ne', habs]
  have hdil : measureDilate (ProbabilityTheory.stdGaussian E) n =
      volume.withDensity ((fun _ : E ↦ ENNReal.ofReal (n⁻¹ ^ d)) * (f ∘ fun x ↦ n⁻¹ • x)) := by
    rw [measureDilate_def, hstd]
    have hmap_eq : (volume.withDensity f).map (fun x : E ↦ n • x) =
        (volume.withDensity f).map e := by
      rw [he_apply]
    rw [hmap_eq, e.map_withDensity volume f, hvol_map,
      withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    ext x
    simp [he_symm_apply]
  rw [hdil, ← withDensity_mul _
    (measurable_const.mul (hf_meas.comp (measurable_const_smul n⁻¹))) hh_meas, hstd]
  congr 1
  ext x
  dsimp only [Pi.mul_apply, Function.comp_apply, f, h]
  have hc1 : 0 ≤ n⁻¹ ^ d := by positivity
  have hc2 : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖n⁻¹ • x‖ ^ 2 / 2) := by
    positivity
  have hc3 : 0 ≤ n ^ d * Real.exp (-((n ^ 2 - 1) / (2 * n ^ 2)) * ‖x‖ ^ 2) := by
    positivity
  rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul (mul_nonneg hc1 hc2)]
  congr 1
  have hnorm : ‖n⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / n ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn.le), mul_pow, inv_pow, div_eq_inv_mul]
  have hexp_arg : -‖n⁻¹ • x‖ ^ 2 / 2 + -((n ^ 2 - 1) / (2 * n ^ 2)) * ‖x‖ ^ 2 =
      -‖x‖ ^ 2 / 2 := by
    rw [hnorm]
    field_simp [hn.ne']
    ring
  refine (Eq.symm ?_)
  calc
    n⁻¹ ^ d * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖n⁻¹ • x‖ ^ 2 / 2)) *
        (n ^ d * Real.exp (-((n ^ 2 - 1) / (2 * n ^ 2)) * ‖x‖ ^ 2))
      = (n⁻¹ ^ d * n ^ d) * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (Real.exp (-‖n⁻¹ • x‖ ^ 2 / 2) *
            Real.exp (-((n ^ 2 - 1) / (2 * n ^ 2)) * ‖x‖ ^ 2)) := by ring
    _ = 1 * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖n⁻¹ • x‖ ^ 2 / 2 + -((n ^ 2 - 1) / (2 * n ^ 2)) * ‖x‖ ^ 2) := by
          rw [← mul_pow, inv_mul_cancel₀ hn.ne', one_pow, ← Real.exp_add]
    _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
          rw [hexp_arg, one_mul]

/-! ### Sellke's decomposition for the standard Gaussian on `ℝ^d` -/

private lemma infDist_neg_of_symm {E : Type*} [NormedAddCommGroup E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) (x : E) :
    Metric.infDist (-x) K = Metric.infDist x K := by
  refine le_antisymm ?_ ?_
  · rw [Metric.le_infDist hK_ne]
    intro y hy
    calc
      Metric.infDist (-x) K ≤ dist (-x) (-y) := Metric.infDist_le_dist_of_mem (hK_symm y hy)
      _ = dist x y := dist_neg_neg x y
  · rw [Metric.le_infDist hK_ne]
    intro y hy
    calc
      Metric.infDist x K ≤ dist x (-y) := Metric.infDist_le_dist_of_mem (hK_symm y hy)
      _ = dist (-x) y := by rw [dist_eq_norm, dist_eq_norm, ← norm_neg (-x - y)]; congr 1; abel

/-- Sellke's Gaussian decomposition with explicit constant `32 n^2 / (n^2 - 1)` for the standard
Gaussian measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem sellke_gaussian_decomposition_stdGaussian {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {δ n : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 0.5)
    (hsmall : Real.pi * (2 * Real.log δ⁻¹ + 8) ≤ δ⁻¹) (hn : 1 < n)
    (hK_meas : ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) Kᶜ ≤ ENNReal.ofReal δ) :
    ∃ (ν_good ν_bad : Measure (EuclideanSpace ℝ (Fin d))) (δ' : ℝ),
      IsProbabilityMeasure ν_good ∧
      IsProbabilityMeasure ν_bad ∧
      0 < δ' ∧
      δ' < 1 ∧
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) =
        ENNReal.ofReal (1 - δ') • ν_good + ENNReal.ofReal δ' • ν_bad ∧
      δ' ≤ 2 * δ ∧
      ν_good.support ⊆ (32 * n ^ 2 / (n ^ 2 - 1)) • K ∧
      GaussianDominated ν_good (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      GaussianDominated ν_bad
        (measureDilate (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) n) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := ProbabilityTheory.stdGaussian E
  set R : ℝ := Real.sqrt (Real.log δ⁻¹)
  set C : ℝ := 8 * n ^ 2 / (n ^ 2 - 1)
  have hinv_gt_two : 2 < δ⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hδ0]
    linarith
  have hlog_pos : 0 < Real.log δ⁻¹ := Real.log_pos (by linarith)
  have hR_pos : 0 < R := Real.sqrt_pos.2 hlog_pos
  have hR_sq : R ^ 2 = Real.log δ⁻¹ := Real.sq_sqrt hlog_pos.le
  have hexp_neg_R2 : Real.exp (-R ^ 2) = δ := by
    rw [hR_sq, Real.exp_neg, Real.exp_log (inv_pos.2 hδ0), inv_inv]
  have hball : Metric.closedBall (0 : E) R ⊆ K :=
    closedBall_subset_of_stdGaussian_compl_le hK_symm hK_closed hK_conv hδ0 hδ_half hsmall hK_meas
  have h0K : (0 : E) ∈ K := hball (Metric.mem_closedBall_self hR_pos.le)
  have hK_ne : K.Nonempty := ⟨0, h0K⟩
  have hn_sub_pos : 0 < n ^ 2 - 1 := by nlinarith
  have hC_pos : 0 < C := by positivity
  obtain ⟨σ, hσ⟩ := exists_smooth_cutoff hδ0 hδ_half hsmall hn
  have hσ_cont : Continuous σ := hσ.contDiff.continuous
  let w_bad : E → ℝ := fun x ↦ Real.exp (-σ (Metric.infDist x K))
  let w_good : E → ℝ := fun x ↦ 1 - w_bad x
  have hw_bad_cont : Continuous w_bad :=
    Real.continuous_exp.comp (hσ_cont.comp (Metric.continuous_infDist_pt K)).neg
  have hw_good_cont : Continuous w_good := continuous_const.sub hw_bad_cont
  have hw_bad_ge : ∀ x : E, δ ≤ w_bad x := by
    intro x
    have hle : σ (Metric.infDist x K) ≤ R ^ 2 := hσ.le_sq_of_nonneg Metric.infDist_nonneg
    calc
      δ = Real.exp (-R ^ 2) := hexp_neg_R2.symm
      _ ≤ Real.exp (-σ (Metric.infDist x K)) := Real.exp_le_exp.2 (neg_le_neg hle)
  have hw_bad_le_one : ∀ x : E, w_bad x ≤ 1 := by
    intro x
    have h0 : 0 ≤ σ (Metric.infDist x K) :=
      hσ.nonneg_of_nonneg (by positivity) Metric.infDist_nonneg
    rw [Real.exp_le_one_iff]
    linarith
  have hw_bad_nonneg : ∀ x : E, 0 ≤ w_bad x := fun x ↦ le_trans hδ0.le (hw_bad_ge x)
  have hw_good_nonneg : ∀ x : E, 0 ≤ w_good x := fun x ↦ sub_nonneg.2 (hw_bad_le_one x)
  have hw_bad_int : Integrable w_bad μ :=
    Integrable.of_mem_Icc 0 1 hw_bad_cont.aemeasurable
      (Filter.Eventually.of_forall fun x ↦ ⟨hw_bad_nonneg x, hw_bad_le_one x⟩)
  set δ' : ℝ := ∫ x, w_bad x ∂μ
  have hδ'_ge : δ ≤ δ' := by
    have hconst : (∫ _ : E, δ ∂μ) = δ := by simp
    rw [← hconst]
    exact integral_mono (integrable_const δ) hw_bad_int hw_bad_ge
  have hδ'_pos : 0 < δ' := lt_of_lt_of_le hδ0 hδ'_ge
  have hδ'_le : δ' ≤ 2 * δ := by
    have hsplit : δ' = (∫ x in K, w_bad x ∂μ) + (∫ x in Kᶜ, w_bad x ∂μ) :=
      (integral_add_compl hK_closed.measurableSet hw_bad_int).symm
    have hK_eq : (∫ x in K, w_bad x ∂μ) = μ.real K * δ := by
      have hcongr : Set.EqOn w_bad (fun _ ↦ δ) K := by
        intro x hx
        have hd0 : Metric.infDist x K = 0 :=
          le_antisymm (by simpa using Metric.infDist_le_dist_of_mem (x := x) hx)
            Metric.infDist_nonneg
        dsimp only [w_bad]
        rw [hd0, hσ.eq_sq_of_le_one zero_le_one, hexp_neg_R2]
      rw [setIntegral_congr_fun hK_closed.measurableSet hcongr, setIntegral_const, smul_eq_mul]
    have hK_le : (∫ x in K, w_bad x ∂μ) ≤ δ := by
      rw [hK_eq]
      have hm1 : μ.real K ≤ 1 := by
        have hle : μ K ≤ 1 := (measure_mono (Set.subset_univ K)).trans_eq measure_univ
        simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top hle
      nlinarith
    have hKc_le : (∫ x in Kᶜ, w_bad x ∂μ) ≤ δ := by
      have h1 : (∫ x in Kᶜ, w_bad x ∂μ) ≤ ∫ _ in Kᶜ, (1 : ℝ) ∂μ :=
        setIntegral_mono_on hw_bad_int.integrableOn
          (integrableOn_const (hs := measure_ne_top μ Kᶜ))
          hK_closed.measurableSet.compl fun x _ ↦ hw_bad_le_one x
      rw [setIntegral_const, smul_eq_mul, mul_one] at h1
      have hm2 : μ.real Kᶜ ≤ δ := by
        calc
          μ.real Kᶜ = (μ Kᶜ).toReal := rfl
          _ ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono (by simp) hK_meas
          _ = δ := ENNReal.toReal_ofReal hδ0.le
      linarith
    linarith
  have hδ'_lt_one : δ' < 1 := by linarith
  have h1m_pos : 0 < 1 - δ' := sub_pos.2 hδ'_lt_one
  let ν_good : Measure E := μ.withDensity (fun x ↦ ENNReal.ofReal (w_good x / (1 - δ')))
  let ν_bad : Measure E := μ.withDensity (fun x ↦ ENNReal.ofReal (w_bad x / δ'))
  have hν_bad_prob : IsProbabilityMeasure ν_bad := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hw_bad_int.div_const δ')
        (Filter.Eventually.of_forall fun x ↦ div_nonneg (hw_bad_nonneg x) hδ'_pos.le),
      integral_div, div_self hδ'_pos.ne', ENNReal.ofReal_one]
  have hν_good_prob : IsProbabilityMeasure ν_good := by
    refine ⟨?_⟩
    have hw_good_int : Integrable w_good μ := (integrable_const (1 : ℝ)).sub hw_bad_int
    have hint_good : ∫ x, w_good x ∂μ = 1 - δ' := by
      rw [integral_sub (integrable_const (1 : ℝ)) hw_bad_int]
      simp [δ']
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hw_good_int.div_const (1 - δ'))
        (Filter.Eventually.of_forall fun x ↦ div_nonneg (hw_good_nonneg x) h1m_pos.le),
      integral_div, hint_good, div_self h1m_pos.ne', ENNReal.ofReal_one]
  have hdecomp : μ = ENNReal.ofReal (1 - δ') • ν_good + ENNReal.ofReal δ' • ν_bad := by
    have hf_good_meas : Measurable (fun x : E ↦ ENNReal.ofReal (w_good x / (1 - δ'))) :=
      ENNReal.measurable_ofReal.comp (hw_good_cont.measurable.div_const _)
    dsimp only [ν_good, ν_bad]
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
      ← withDensity_add_left (hf_good_meas.const_smul _)]
    have hone : (ENNReal.ofReal (1 - δ') • fun x : E ↦ ENNReal.ofReal (w_good x / (1 - δ'))) +
        (ENNReal.ofReal δ' • fun x : E ↦ ENNReal.ofReal (w_bad x / δ')) = fun _ ↦ 1 := by
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← ENNReal.ofReal_mul h1m_pos.le, ← ENNReal.ofReal_mul hδ'_pos.le,
        ← ENNReal.ofReal_add (mul_nonneg h1m_pos.le (div_nonneg (hw_good_nonneg x) h1m_pos.le))
          (mul_nonneg hδ'_pos.le (div_nonneg (hw_bad_nonneg x) hδ'_pos.le)),
        mul_div_cancel₀ _ h1m_pos.ne', mul_div_cancel₀ _ hδ'_pos.ne']
      simp [w_good]
    rw [hone]
    exact withDensity_one.symm
  have hsupp : ν_good.support ⊆ (32 * n ^ 2 / (n ^ 2 - 1)) • K := by
    have h4C_eq : 32 * n ^ 2 / (n ^ 2 - 1) = 4 * C := by
      dsimp only [C]
      ring
    rw [h4C_eq]
    have h4C_gt_one : 1 < 4 * C := by
      dsimp only [C]
      rw [← mul_div_assoc, lt_div_iff₀ hn_sub_pos]
      nlinarith
    have h4C_ne : 4 * C ≠ 0 := by linarith
    refine Measure.support_subset_of_isClosed (hK_closed.smul_of_ne_zero h4C_ne) ?_
    rw [mem_ae_iff]
    dsimp only [ν_good]
    rw [withDensity_apply _ (hK_closed.smul_of_ne_zero h4C_ne).measurableSet.compl]
    have hzero : Set.EqOn (fun x : E ↦ ENNReal.ofReal (w_good x / (1 - δ'))) (fun _ ↦ 0)
        ((4 * C) • K)ᶜ := by
      intro x hx
      have h1_le_C : 1 ≤ C := by
        dsimp only [C]
        rw [le_div_iff₀ hn_sub_pos]
        nlinarith
      have hdist : 3 * C * R ≤ Metric.infDist x K := by
        have h := le_infDist_of_notMem_smul hK_conv hR_pos hball h4C_gt_one hx
        nlinarith
      have hσ0 : σ (Metric.infDist x K) = 0 := hσ.eq_zero_of_ge hdist
      simp [w_good, w_bad, hσ0]
    rw [setLIntegral_congr_fun (hK_closed.smul_of_ne_zero h4C_ne).measurableSet.compl hzero]
    simp
  refine ⟨ν_good, ν_bad, δ', hν_good_prob, hν_bad_prob, hδ'_pos, hδ'_lt_one, hdecomp, hδ'_le,
    ?_, ?_, ?_⟩
  · exact hsupp
  · let g_good : E → ℝ := fun x ↦ (1 - δ')⁻¹ * (1 - Real.exp (-σ (Metric.infDist x K)))
    have hg_good_sqc : IsSymmetricQuasiconcaveNonneg g_good := by
      have hbase : IsSymmetricQuasiconcaveNonneg
          (fun x : E ↦ 1 - Real.exp (-σ (Metric.infDist x K))) := by
        refine IsSymmetricQuasiconcaveNonneg.of_antitone_comp_convex
          (h := fun x ↦ Metric.infDist x K) (φ := fun t ↦ 1 - Real.exp (-σ t))
          (convexOn_infDist hK_ne hK_conv) (infDist_neg_of_symm hK_ne hK_symm)
          (fun _ ↦ Metric.infDist_nonneg) ?_ ?_
        · intro s hs t ht hst
          have hσst : σ t ≤ σ s := hσ.antitoneOn hs ht hst
          linarith [Real.exp_le_exp.2 (neg_le_neg hσst)]
        · intro t ht
          have h0 : 0 ≤ σ t := hσ.nonneg_of_nonneg (by positivity) ht
          have hexp : Real.exp (-σ t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          linarith
      exact hbase.const_mul (inv_nonneg.2 h1m_pos.le)
    refine hg_good_sqc.toGaussianDominated (by unfold g_good; fun_prop)
      (M := (1 - δ')⁻¹) (fun x ↦ ?_) ?_
    · dsimp only [g_good]
      have hexp_pos : 0 < Real.exp (-σ (Metric.infDist x K)) := Real.exp_pos _
      nlinarith [inv_nonneg.2 h1m_pos.le]
    · dsimp only [ν_good, g_good, w_good, w_bad]
      congr 1
      ext x
      rw [div_eq_inv_mul]
  · let h_quad : E → ℝ := fun x ↦ σ (Metric.infDist x K) + (n ^ 2 - 1) / (2 * n ^ 2) * ‖x‖ ^ 2
    let g_bad : E → ℝ := fun x ↦ (n ^ d / δ') * Real.exp (-h_quad x)
    have hh_conv : ConvexOn ℝ Set.univ h_quad :=
      convexOn_sigma_infDist_add_sq hK_ne hK_closed hK_conv hn hσ
    have hh_symm : ∀ x : E, h_quad (-x) = h_quad x := by
      intro x
      dsimp only [h_quad]
      rw [infDist_neg_of_symm hK_ne hK_symm, norm_neg]
    have hh_nonneg : ∀ x : E, 0 ≤ h_quad x := by
      intro x
      have h1 : 0 ≤ σ (Metric.infDist x K) :=
        hσ.nonneg_of_nonneg (by positivity) Metric.infDist_nonneg
      have h2 : 0 ≤ (n ^ 2 - 1) / (2 * n ^ 2) * ‖x‖ ^ 2 := by positivity
      linarith
    have hg_bad_sqc : IsSymmetricQuasiconcaveNonneg g_bad := by
      have hbase : IsSymmetricQuasiconcaveNonneg (fun x : E ↦ Real.exp (-h_quad x)) :=
        IsSymmetricQuasiconcaveNonneg.of_antitone_comp_convex
          (h := h_quad) (φ := fun t ↦ Real.exp (-t)) hh_conv hh_symm hh_nonneg
          (fun _ _ _ _ hst ↦ Real.exp_le_exp.2 (neg_le_neg hst))
          (fun _ _ ↦ (Real.exp_pos _).le)
      exact hbase.const_mul (by positivity)
    refine hg_bad_sqc.toGaussianDominated (by unfold g_bad h_quad; fun_prop)
      (M := n ^ d / δ') (fun x ↦ ?_) ?_
    · dsimp only [g_bad]
      have hexp_le : Real.exp (-h_quad x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hh_nonneg x])
      have hc_nonneg : 0 ≤ n ^ d / δ' := by positivity
      nlinarith
    · have hn_pos : 0 < n := by linarith
      let ρ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
        (n ^ (Module.finrank ℝ E) * Real.exp (-((n ^ 2 - 1) / (2 * n ^ 2)) * ‖x‖ ^ 2))
      let wρ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w_bad x / δ')
      have hρ_meas : Measurable ρ := by
        unfold ρ
        fun_prop
      have hw_meas : Measurable wρ := by
        unfold wρ
        exact ENNReal.measurable_ofReal.comp (hw_bad_cont.measurable.div_const _)
      have hstd_dil : μ = (measureDilate μ n).withDensity ρ :=
        stdGaussian_eq_withDensity_measureDilate E hn_pos
      have hν_eq : ν_bad = μ.withDensity wρ := rfl
      rw [hν_eq, hstd_dil, ← withDensity_mul (measureDilate μ n) hρ_meas hw_meas]
      congr 1
      ext x
      dsimp only [Pi.mul_apply, ρ, wρ]
      have hc1 : 0 ≤ n ^ (Module.finrank ℝ E) *
          Real.exp (-((n ^ 2 - 1) / (2 * n ^ 2)) * ‖x‖ ^ 2) := by
        positivity
      rw [← ENNReal.ofReal_mul hc1]
      congr 1
      have hfin : Module.finrank ℝ E = d := by simp [E]
      dsimp only [g_bad, h_quad, w_bad]
      rw [hfin]
      calc
        n ^ d * Real.exp (-((n ^ 2 - 1) / (2 * n ^ 2)) * ‖x‖ ^ 2) *
            (Real.exp (-σ (Metric.infDist x K)) / δ')
          = (n ^ d / δ') * (Real.exp (-((n ^ 2 - 1) / (2 * n ^ 2)) * ‖x‖ ^ 2) *
              Real.exp (-σ (Metric.infDist x K))) := by ring
        _ = (n ^ d / δ') * Real.exp (-((n ^ 2 - 1) / (2 * n ^ 2)) * ‖x‖ ^ 2 +
              -σ (Metric.infDist x K)) := by rw [← Real.exp_add]
        _ = n ^ d / δ' * Real.exp (-(σ (Metric.infDist x K) +
              (n ^ 2 - 1) / (2 * n ^ 2) * ‖x‖ ^ 2)) := by
              congr 2
              ring

/-! ### Factorization of general centered Gaussian measures -/

private lemma centered_gaussian_euclidean_eq_map_stdGaussian {k : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin k))) [ProbabilityTheory.IsGaussian ν]
    (hν_cent : ∫ y, y ∂ν = 0) :
    ∃ (S : Matrix (Fin k) (Fin k) ℝ),
      S.PosSemidef ∧
      ν = (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))).map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let S : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ cov[fun y ↦ y i, fun y ↦ y j; ν]
  have hb_inner : ∀ (i : Fin k) (y : EuclideanSpace ℝ (Fin k)), ⟪b i, y⟫ = y i := by
    intro i y
    simp [b, PiLp.inner_apply]
  have hS_bilin : ∀ i j : Fin k, S i j = covarianceBilin ν (b i) (b j) := by
    intro i j
    rw [covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := ν))]
    simp only [S, Matrix.of_apply, hb_inner]
  have hvar_eq : ∀ x : EuclideanSpace ℝ (Fin k),
      Var[fun y ↦ ⟪x, y⟫; ν] = x.ofLp ⬝ᵥ S *ᵥ x.ofLp := by
    intro x
    have h1 : Var[fun y ↦ ⟪x, y⟫; ν] = covarianceBilin ν x x := by
      rw [covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := ν)),
        covariance_self (Measurable.aemeasurable (by fun_prop))]
    rw [h1]
    have hx_sum : x = ∑ i, x i • b i := (b.sum_repr x).symm
    conv_lhs => rw [hx_sum]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, ← hS_bilin]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hS_ji : S j i = S i j := by simp [S, covariance_comm]
    rw [hS_ji]
    ring
  have hS_pos : S.PosSemidef := by
    refine ⟨?_, ?_⟩
    · ext i j
      simp [S, covariance_comm]
    · intro x
      let xE : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (⇑x)
      have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * S i j * xj) =
          xE.ofLp ⬝ᵥ S *ᵥ xE.ofLp := by
        simp [xE, Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [hsum, ← hvar_eq xE]
      exact variance_nonneg _ ν
  have hν_eq : ν = ProbabilityTheory.multivariateGaussian 0 S := by
    apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin k))
    ext x
    rw [IsGaussian.charFun_eq x, charFun_multivariateGaussian hS_pos x, hvar_eq x]
    have hint0 : (∫ y, ⟪x, y⟫ ∂ν) = 0 := by
      have hc := (innerSL ℝ x).integral_comp_comm IsGaussian.integrable_id (μ := ν)
      simpa [hν_cent] using hc
    rw [integral_complex_ofReal, hint0]
    simp
  refine ⟨S, hS_pos, ?_⟩
  rw [hν_eq, TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S]

private lemma centered_gaussian_surjective_euclidean_eq_map_equiv {m d : ℕ}
    (S_map : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hS_surj : Function.Surjective S_map) :
    ∃ eA : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))).map S_map =
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
          eA.toLinearMap.toContinuousLinearMap := by
  let μm := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))
  let μd := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := μm.map S_map
  have hν_gauss : ProbabilityTheory.IsGaussian ν := inferInstance
  have hν_cent : ∫ y, y ∂ν = 0 := by
    have hc := S_map.integral_comp_comm IsGaussian.integrable_id (μ := μm)
    dsimp only [ν]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simpa [μm, ProbabilityTheory.integral_id_stdGaussian] using hc
  obtain ⟨S, _, hA⟩ := centered_gaussian_euclidean_eq_map_stdGaussian ν hν_cent
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hA_inj : Function.Injective A.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz0 : A z = 0 := hz
    have hmapz : ν.map (innerSL ℝ z) = Measure.dirac 0 := by
      rw [hA, Measure.map_map (by fun_prop) (by fun_prop)]
      have hcomp : (innerSL ℝ z).comp A = 0 := by
        ext w
        simp only [ContinuousLinearMap.comp_apply, zero_apply, innerSL_apply_apply]
        have hself : ContinuousLinearMap.adjoint A = A :=
          ((CFC.sqrt_nonneg S).isSelfAdjoint.map (Matrix.toEuclideanCLM (𝕜 := ℝ))).adjoint_eq
        calc
          ⟪z, A w⟫ = ⟪A w, z⟫ := real_inner_comm _ _
          _ = ⟪w, ContinuousLinearMap.adjoint A z⟫ :=
            (ContinuousLinearMap.adjoint_inner_right A w z).symm
          _ = ⟪w, A z⟫ := by rw [hself]
          _ = 0 := by rw [hz0, inner_zero_right]
      have hcomp_fn : (⇑(innerSL ℝ z) ∘ ⇑A) = fun _ ↦ (0 : ℝ) := by
        ext w
        exact DFunLike.congr_fun hcomp w
      rw [hcomp_fn, Measure.map_const, measure_univ, one_smul]
    have hnull : ν {y | ⟪z, y⟫ ≠ 0} = 0 := by
      have hpre : (innerSL ℝ z) ⁻¹' ({(0 : ℝ)}ᶜ) = {y | ⟪z, y⟫ ≠ 0} := rfl
      rw [← hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton (0 : ℝ)).compl,
        hmapz, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl]
      simp
    have hnull_m : μm {x | ⟪z, S_map x⟫ ≠ 0} = 0 := by
      have hpre : S_map ⁻¹' {y | ⟪z, y⟫ ≠ 0} = {x | ⟪z, S_map x⟫ ≠ 0} := rfl
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | ⟪z, y⟫ ≠ 0} :=
        isOpen_ne.preimage (innerSL ℝ z).continuous
      rw [← hpre, ← Measure.map_apply S_map.continuous.measurable hopen.measurableSet]
      exact hnull
    have hemp : {x | ⟪z, S_map x⟫ ≠ 0} = ∅ := by
      by_contra hne
      obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 hne
      have hopen_m : IsOpen {x : EuclideanSpace ℝ (Fin m) | ⟪z, S_map x⟫ ≠ 0} :=
        isOpen_ne.preimage ((innerSL ℝ z).comp S_map).continuous
      have hsupp_x₀ : x₀ ∈ (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))).support := by
        simp
      have hpos : 0 < μm {x | ⟪z, S_map x⟫ ≠ 0} :=
        (Measure.mem_support_iff_forall x₀).1 hsupp_x₀ _ (hopen_m.mem_nhds hx₀)
      exact absurd hnull_m hpos.ne'
    obtain ⟨x, hx⟩ := hS_surj z
    have hxz : ⟪z, S_map x⟫ = 0 := by
      by_contra hne
      have : x ∈ ({x | ⟪z, S_map x⟫ ≠ 0} : Set _) := hne
      rw [hemp] at this
      exact this
    rw [hx, inner_self_eq_zero] at hxz
    exact hxz
  have hA_bij : Function.Bijective A.toLinearMap :=
    ⟨hA_inj, (LinearMap.injective_iff_surjective).1 hA_inj⟩
  let eA : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofBijective A.toLinearMap hA_bij
  refine ⟨eA, ?_⟩
  have heA_eq : eA.toLinearMap.toContinuousLinearMap = A := by
    ext x
    rfl
  rw [heA_eq]
  exact hA

private lemma exists_factorization_stdGaussian_leftInverse {Ω : Type*} [NormedAddCommGroup Ω]
    [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [ProbabilityTheory.IsGaussian μ] (hμ_cent : ∫ x, x ∂μ = 0) :
    ∃ (d : ℕ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] Ω)
      (P : Ω →L[ℝ] EuclideanSpace ℝ (Fin d)),
      μ = (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map T ∧
      ∀ z, P (T z) = z := by
  let m : ℕ := Module.finrank ℝ Ω
  let eΩ : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] Ω :=
    LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin m)) Ω (by simp [m])
  let T_emb : EuclideanSpace ℝ (Fin m) →L[ℝ] Ω := eΩ.toLinearMap.toContinuousLinearMap
  let P_emb : Ω →L[ℝ] EuclideanSpace ℝ (Fin m) := eΩ.symm.toLinearMap.toContinuousLinearMap
  let ν₀ : Measure (EuclideanSpace ℝ (Fin m)) := μ.map P_emb
  have hν₀_gauss : ProbabilityTheory.IsGaussian ν₀ := inferInstance
  have hν₀_cent : ∫ y, y ∂ν₀ = 0 := by
    have hc := P_emb.integral_comp_comm IsGaussian.integrable_id (μ := μ)
    dsimp only [ν₀]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simpa [hμ_cent] using hc
  obtain ⟨S₀, _, hA₀⟩ := centered_gaussian_euclidean_eq_map_stdGaussian ν₀ hν₀_cent
  let A₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)
  let T₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] Ω := T_emb.comp A₀
  have hμ_T₀ : μ = (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))).map T₀ := by
    have hcomp : (⇑T_emb ∘ ⇑P_emb) = id := by
      ext x
      simp [T_emb, P_emb]
    calc
      μ = μ.map id := Measure.map_id.symm
      _ = μ.map (⇑T_emb ∘ ⇑P_emb) := by rw [hcomp]
      _ = ν₀.map T_emb :=
        (Measure.map_map T_emb.continuous.measurable P_emb.continuous.measurable).symm
      _ = ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))).map A₀).map T_emb := by
        rw [hA₀]
      _ = (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))).map T₀ :=
        Measure.map_map T_emb.continuous.measurable A₀.continuous.measurable
  let V : Submodule ℝ Ω := LinearMap.range T₀.toLinearMap
  let d : ℕ := Module.finrank ℝ V
  let eV : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] V :=
    LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin d)) V (by simp [d])
  let S_map : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (eV.symm.toLinearMap.comp T₀.toLinearMap.rangeRestrict).toContinuousLinearMap
  have hS_surj : Function.Surjective S_map :=
    eV.symm.surjective.comp (LinearMap.surjective_rangeRestrict T₀.toLinearMap)
  obtain ⟨eA, heA⟩ := centered_gaussian_surjective_euclidean_eq_map_equiv S_map hS_surj
  let e_tot : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] V := eA.trans eV
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] Ω :=
    (V.subtype.comp e_tot.toLinearMap).toContinuousLinearMap
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let P : Ω →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (e_tot.symm.toLinearMap.comp (Submodule.projectionOnto V W hVW)).toContinuousLinearMap
  refine ⟨d, T, P, ?_, ?_⟩
  · let T_V : EuclideanSpace ℝ (Fin d) →L[ℝ] Ω :=
      (V.subtype.comp eV.toLinearMap).toContinuousLinearMap
    have hcomp1 : (⇑T_V ∘ ⇑eA.toLinearMap.toContinuousLinearMap) = ⇑T := by
      ext z
      rfl
    have hcomp2 : (⇑T_V ∘ ⇑S_map) = ⇑T₀ := by
      ext x
      simp [T_V, S_map]
    calc
      μ = (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))).map T₀ := hμ_T₀
      _ = (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))).map (⇑T_V ∘ ⇑S_map) := by
        rw [hcomp2]
      _ = ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))).map S_map).map T_V :=
        (Measure.map_map T_V.continuous.measurable S_map.continuous.measurable).symm
      _ = ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
            eA.toLinearMap.toContinuousLinearMap).map T_V := by rw [heA]
      _ = (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
            (⇑T_V ∘ ⇑eA.toLinearMap.toContinuousLinearMap) :=
        Measure.map_map T_V.continuous.measurable (by fun_prop)
      _ = (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map T := by rw [hcomp1]
  · intro z
    change e_tot.symm (Submodule.projectionOnto V W hVW (e_tot z : Ω)) = z
    rw [Submodule.projectionOnto_apply_left hVW, LinearEquiv.symm_apply_apply]

/-! ### Sellke's Gaussian decomposition on general finite-dimensional normed spaces -/

/-- Lemma 1 (`\label{31_thm}` in `arXiv:2402.15007`): any centered Gaussian measure `μ` on a
finite-dimensional real normed space `Ω` decomposes as `(1 - δ') ν_good + δ' ν_bad` with
`0 < δ' ≤ 2 δ`, `ν_good.support ⊆ (32 n^2 / (n^2 - 1)) • K`, `GaussianDominated ν_good μ`,
and `GaussianDominated ν_bad (measureDilate μ n)`. -/
theorem sellke_gaussian_decomposition {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    [FiniteDimensional ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [ProbabilityTheory.IsGaussian μ] (hμ_cent : ∫ x, x ∂μ = 0)
    {K : Set Ω} (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {δ n : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 0.5)
    (hsmall : Real.pi * (2 * Real.log δ⁻¹ + 8) ≤ δ⁻¹) (hn : 1 < n)
    (hK_meas : μ Kᶜ ≤ ENNReal.ofReal δ) :
    ∃ (ν_good ν_bad : Measure Ω) (δ' : ℝ),
      IsProbabilityMeasure ν_good ∧
      IsProbabilityMeasure ν_bad ∧
      0 < δ' ∧
      δ' < 1 ∧
      μ = ENNReal.ofReal (1 - δ') • ν_good + ENNReal.ofReal δ' • ν_bad ∧
      δ' ≤ 2 * δ ∧
      ν_good.support ⊆ (32 * n ^ 2 / (n ^ 2 - 1)) • K ∧
      GaussianDominated ν_good μ ∧
      GaussianDominated ν_bad (measureDilate μ n) := by
  obtain ⟨d, T, P, hμT, hPT⟩ := exists_factorization_stdGaussian_leftInverse μ hμ_cent
  let K₀ : Set (EuclideanSpace ℝ (Fin d)) := T ⁻¹' K
  have hK₀_symm : ∀ z ∈ K₀, -z ∈ K₀ := by
    intro z hz
    change T (-z) ∈ K
    rw [map_neg]
    exact hK_symm (T z) hz
  have hK₀_closed : IsClosed K₀ := hK_closed.preimage T.continuous
  have hK₀_conv : Convex ℝ K₀ := hK_conv.linear_preimage T.toLinearMap
  have hK₀_meas : ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) K₀ᶜ ≤
      ENNReal.ofReal δ := by
    have hpre : K₀ᶜ = T ⁻¹' Kᶜ := rfl
    rw [hpre, ← Measure.map_apply T.continuous.measurable hK_closed.measurableSet.compl, ← hμT]
    exact hK_meas
  obtain ⟨ν₀_good, ν₀_bad, δ', hgood_prob, hbad_prob, hδ'_pos, hδ'_lt_one, hdecomp₀, hδ'_le,
    hsupp₀, hdom₀_good, hdom₀_bad⟩ :=
    sellke_gaussian_decomposition_stdGaussian hK₀_symm hK₀_closed hK₀_conv hδ0 hδ_half hsmall hn
      hK₀_meas
  have hprob_good : IsProbabilityMeasure (ν₀_good.map T) :=
    ⟨by rw [Measure.map_apply T.continuous.measurable MeasurableSet.univ]; simp⟩
  have hprob_bad : IsProbabilityMeasure (ν₀_bad.map T) :=
    ⟨by rw [Measure.map_apply T.continuous.measurable MeasurableSet.univ]; simp⟩
  refine ⟨ν₀_good.map T, ν₀_bad.map T, δ', hprob_good, hprob_bad,
    hδ'_pos, hδ'_lt_one, ?_, hδ'_le, ?_, ?_, ?_⟩
  · rw [hμT, hdecomp₀, Measure.map_add, Measure.map_smul, Measure.map_smul]
    all_goals fun_prop
  · set C_full : ℝ := 32 * n ^ 2 / (n ^ 2 - 1)
    have hn_sub_pos : 0 < n ^ 2 - 1 := by nlinarith
    have hC_ne : C_full ≠ 0 := by positivity
    rw [Measure.support_map_eq_closure_image ν₀_good Measure.support_mem_ae T.continuous]
    refine closure_minimal ?_ (hK_closed.smul_of_ne_zero hC_ne)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hwK₀, hzw⟩ := hsupp₀ hz
    dsimp only at hzw
    rw [← hzw]
    exact ⟨T w, hwK₀, (map_smul T C_full w).symm⟩
  · rw [hμT]
    exact hdom₀_good.map_of_leftInverse T P hPT
  · rw [hμT, measureDilate_map_linearMap]
    exact hdom₀_bad.map_of_leftInverse T P hPT

/-- Qualitative-constant variant (`main.tex` L79–L81): assuming only `μ(Kᶜ) ≤ δ < 0.5` without
the explicit smallness condition `π (2 log(δ⁻¹) + 8) ≤ δ⁻¹`, Sellke's decomposition still holds
for some finite constant `C > 0`. -/
theorem sellke_gaussian_decomposition_of_lt_half {Ω : Type*} [NormedAddCommGroup Ω]
    [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [ProbabilityTheory.IsGaussian μ] (hμ_cent : ∫ x, x ∂μ = 0)
    {K : Set Ω} (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {δ n : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 0.5) (hn : 1 < n)
    (hK_meas : μ Kᶜ ≤ ENNReal.ofReal δ) :
    ∃ (C : ℝ) (ν_good ν_bad : Measure Ω) (δ' : ℝ),
      0 < C ∧
      IsProbabilityMeasure ν_good ∧
      IsProbabilityMeasure ν_bad ∧
      0 < δ' ∧
      δ' < 1 ∧
      μ = ENNReal.ofReal (1 - δ') • ν_good + ENNReal.ofReal δ' • ν_bad ∧
      δ' ≤ 2 * δ ∧
      ν_good.support ⊆ C • K ∧
      GaussianDominated ν_good μ ∧
      GaussianDominated ν_bad (measureDilate μ n) := by
  let δ₁ : ℝ := min δ (1 / 1024)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ0 (by norm_num)
  have hδ₁_le_δ : δ₁ ≤ δ := min_le_left _ _
  have hδ₁_half : δ₁ < 0.5 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsmall₁ : Real.pi * (2 * Real.log δ₁⁻¹ + 8) ≤ δ₁⁻¹ := by
    set t : ℝ := δ₁⁻¹
    have ht_ge : 1024 ≤ t := by
      have h1 : δ₁ ≤ 1 / 1024 := min_le_right _ _
      rw [le_inv_comm₀ (by norm_num) hδ₁_pos]
      linarith
    have ht_pos : 0 < t := by linarith
    set s : ℝ := Real.sqrt t
    have hs_ge : 32 ≤ s := by
      have : Real.sqrt (32 ^ 2) ≤ Real.sqrt t := Real.sqrt_le_sqrt (by norm_num; linarith)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hs_pos : 0 < s := by linarith
    have hs_sq : s ^ 2 = t := Real.sq_sqrt ht_pos.le
    have hlog_le : Real.log t ≤ 2 * (s - 1) := by
      have ht_eq : t = s ^ 2 := hs_sq.symm
      rw [ht_eq, Real.log_pow]
      have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
      push_cast
      linarith
    have hpos_arg : 0 ≤ 2 * Real.log t + 8 := by
      have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
      linarith
    calc
      Real.pi * (2 * Real.log t + 8) ≤ 4 * (2 * (2 * (s - 1)) + 8) := by
        gcongr
        exact Real.pi_le_four
      _ = 16 * s + 16 := by ring
      _ ≤ s * s := by nlinarith
      _ = t := by rw [← sq, hs_sq]
  obtain ⟨d, T, P, hμT, _⟩ := exists_factorization_stdGaussian_leftInverse μ hμ_cent
  let μ₀ : Measure (EuclideanSpace ℝ (Fin d)) :=
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  let K₀ : Set (EuclideanSpace ℝ (Fin d)) := T ⁻¹' K
  have hK₀_symm : ∀ z ∈ K₀, -z ∈ K₀ := by
    intro z hz
    change T (-z) ∈ K
    rw [map_neg]
    exact hK_symm (T z) hz
  have hK₀_closed : IsClosed K₀ := hK_closed.preimage T.continuous
  have hK₀_conv : Convex ℝ K₀ := hK_conv.linear_preimage T.toLinearMap
  have hK₀_meas : μ₀ K₀ᶜ ≤ ENNReal.ofReal δ := by
    have hpre : K₀ᶜ = T ⁻¹' Kᶜ := rfl
    rw [hpre, ← Measure.map_apply T.continuous.measurable hK_closed.measurableSet.compl, ← hμT]
    exact hK_meas
  have hK₀_ne : K₀.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hm : μ₀ K₀ᶜ ≤ ENNReal.ofReal δ := hK₀_meas
    rw [hemp, Set.compl_empty, measure_univ] at hm
    have h1 : (1 : ℝ) ≤ δ := (ENNReal.ofReal_le_ofReal_iff hδ0.le).1 (by simpa using hm)
    linarith
  have h0K₀ : (0 : EuclideanSpace ℝ (Fin d)) ∈ K₀ := by
    obtain ⟨y₀, hy₀⟩ := hK₀_ne
    have hmid := hK₀_conv hy₀ (hK₀_symm y₀ hy₀) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_neg] using hmid
  have hmono : Antitone (fun k : ℕ ↦ ((k + 1 : ℝ) • K₀)ᶜ) := by
    intro a b hab
    rw [Set.compl_subset_compl]
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    have ha_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hb_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
    let r : ℝ := ((a : ℝ) + 1) / ((b : ℝ) + 1)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := (div_le_one hb_pos).2 hab'
    have hrz : r • z ∈ K₀ := by
      have hconv := hK₀_conv hz h0K₀ hr0 (sub_nonneg.2 hr1) (add_sub_cancel r 1)
      simpa using hconv
    refine ⟨r • z, hrz, ?_⟩
    dsimp only
    rw [smul_smul, mul_div_cancel₀ _ hb_pos.ne']
  have huniv : (⋃ k : ℕ, ((k + 1 : ℝ) • K₀)) = Set.univ := by
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      { carrier := ⋃ k : ℕ, ((k + 1 : ℝ) • K₀)
        zero_mem' := Set.mem_iUnion.2 ⟨0, ⟨0, h0K₀, by simp⟩⟩
        add_mem' := by
          rintro x y hx hy
          obtain ⟨k₁, z₁, hz₁, rfl⟩ := Set.mem_iUnion.1 hx
          obtain ⟨k₂, z₂, hz₂, rfl⟩ := Set.mem_iUnion.1 hy
          dsimp only
          have hc₁ : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
          have hc₂ : (0 : ℝ) < (k₂ : ℝ) + 1 := by positivity
          have hc : (0 : ℝ) < ((k₁ + k₂ + 1 : ℕ) : ℝ) + 1 := by positivity
          have hsum_c : ((k₁ : ℝ) + 1) + ((k₂ : ℝ) + 1) =
              ((k₁ + k₂ + 1 : ℕ) : ℝ) + 1 := by
            push_cast
            ring
          let p : ℝ := ((k₁ : ℝ) + 1) / (((k₁ + k₂ + 1 : ℕ) : ℝ) + 1)
          have hp0 : 0 ≤ p := by positivity
          have hp1 : p ≤ 1 := by
            rw [div_le_one hc]
            linarith
          have h1mp : 1 - p = ((k₂ : ℝ) + 1) / (((k₁ + k₂ + 1 : ℕ) : ℝ) + 1) := by
            dsimp only [p]
            rw [one_sub_div hc.ne']
            congr 1
            linarith
          have hz_mem : p • z₁ + (1 - p) • z₂ ∈ K₀ :=
            hK₀_conv hz₁ hz₂ hp0 (sub_nonneg.2 hp1) (add_sub_cancel p 1)
          refine Set.mem_iUnion.2 ⟨k₁ + k₂ + 1, p • z₁ + (1 - p) • z₂, hz_mem, ?_⟩
          dsimp only
          rw [smul_add, smul_smul, smul_smul, h1mp,
            mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne']
        smul_mem' := by
          rintro r x hx
          obtain ⟨k, z, hz, rfl⟩ := Set.mem_iUnion.1 hx
          dsimp only
          rcases eq_or_ne r 0 with rfl | hr
          · exact Set.mem_iUnion.2 ⟨0, ⟨0, h0K₀, by simp⟩⟩
          · obtain ⟨m, hm⟩ := exists_nat_ge (|r| * ((k : ℝ) + 1))
            have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            let s : ℝ := (r * ((k : ℝ) + 1)) / ((m : ℝ) + 1)
            have hs_abs : |s| ≤ 1 := by
              rw [abs_div, abs_of_pos hm_pos, div_le_one hm_pos, abs_mul,
                abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
              linarith
            have hsz : s • z ∈ K₀ := by
              rcases le_total 0 s with hs0 | hs0
              · have hs1 : s ≤ 1 := by rwa [abs_of_nonneg hs0] at hs_abs
                have hconv := hK₀_conv hz h0K₀ hs0 (sub_nonneg.2 hs1) (add_sub_cancel s 1)
                simpa using hconv
              · have hns0 : 0 ≤ -s := neg_nonneg.2 hs0
                have hns1 : -s ≤ 1 := by
                  rw [abs_of_nonpos hs0] at hs_abs
                  exact hs_abs
                have hconv := hK₀_conv (hK₀_symm z hz) h0K₀ hns0 (sub_nonneg.2 hns1)
                  (add_sub_cancel (-s) 1)
                simpa [neg_smul, smul_neg] using hconv
            refine Set.mem_iUnion.2 ⟨m, s • z, hsz, ?_⟩
            dsimp only
            rw [smul_smul, smul_smul]
            congr 1
            dsimp only [s]
            field_simp [hm_pos.ne'] }
    have hU_closed : IsClosed (U : Set (EuclideanSpace ℝ (Fin d))) :=
      Submodule.isClosed_of_finiteDimensional U
    have hU_top : U = ⊤ := by
      by_contra hne_top
      have horth_ne : Uᗮ ≠ ⊥ := by
        intro hbot
        apply hne_top
        have h1 := Submodule.orthogonal_orthogonal_eq_closure U
        rw [hU_closed.submodule_topologicalClosure_eq, hbot,
          Submodule.bot_orthogonal_eq_top] at h1
        exact h1.symm
      obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
      have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.2 hu_ne
      have hU_sub : (U : Set (EuclideanSpace ℝ (Fin d))) ⊆ {z | ⟪u, z⟫ = 0} := by
        intro z hz
        change ⟪u, z⟫ = 0
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal hz hu_mem
      have hK₀_sub_U : K₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin d))) := by
        intro z hz
        exact Set.mem_iUnion.2 ⟨0, ⟨z, hz, by simp⟩⟩
      have hnull : μ₀ {z | ⟪u, z⟫ = 0} = 0 := by
        have hpre : (innerSL ℝ u) ⁻¹' {(0 : ℝ)} = {z | ⟪u, z⟫ = 0} := rfl
        rw [← hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton (0 : ℝ)),
          IsGaussian.map_eq_gaussianReal (innerSL ℝ u)]
        have hv_pos : 0 < Var[innerSL ℝ u; μ₀] := by
          rw [ProbabilityTheory.variance_dual_stdGaussian]
          have hnorm : ‖innerSL ℝ u‖ = ‖u‖ := by simp
          rw [hnorm]
          positivity
        rw [gaussianReal_of_var_ne_zero _ (ne_of_gt (Real.toNNReal_pos.2 hv_pos))]
        simp
      have hK₀_null : μ₀ K₀ = 0 :=
        measure_mono_null (hK₀_sub_U.trans hU_sub) hnull
      have hcompl_one : μ₀ K₀ᶜ = 1 := by
        rw [measure_compl hK₀_closed.measurableSet (measure_ne_top μ₀ K₀), hK₀_null, tsub_zero]
        dsimp only [μ₀]
        simp
      have h1_le : (1 : ℝ) ≤ δ := by
        have hm : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ := hcompl_one ▸ hK₀_meas
        exact (ENNReal.ofReal_le_ofReal_iff hδ0.le).1 (by simpa using hm)
      linarith
    ext z
    simp only [Set.mem_univ, iff_true]
    have hz_top : z ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := Submodule.mem_top
    rw [← hU_top] at hz_top
    exact hz_top
  have hinter : (⋂ k : ℕ, ((k + 1 : ℝ) • K₀)ᶜ) = ∅ := by
    rw [← Set.compl_iUnion, huniv, Set.compl_univ]
  have htendsto : Tendsto (fun k : ℕ ↦ μ₀ (((k + 1 : ℝ) • K₀)ᶜ)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop
      (fun k : ℕ ↦
        (hK₀_closed.smul_of_ne_zero
          (by positivity : ((k : ℝ) + 1) ≠ 0)).measurableSet.compl.nullMeasurableSet)
      hmono ⟨0, measure_ne_top μ₀ _⟩
    rw [hinter, measure_empty] at h
    exact h
  have hev : ∀ᶠ k : ℕ in atTop, μ₀ (((k + 1 : ℝ) • K₀)ᶜ) < ENNReal.ofReal δ₁ :=
    htendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ₁_pos))
  obtain ⟨k, hk⟩ := hev.exists
  let c : ℝ := (k : ℝ) + 1
  have hc_pos : 0 < c := by positivity
  let Kc : Set Ω := c • K
  have hKc_symm : ∀ x ∈ Kc, -x ∈ Kc := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hK_symm x hx, smul_neg c x⟩
  have hKc_closed : IsClosed Kc := hK_closed.smul_of_ne_zero hc_pos.ne'
  have hKc_conv : Convex ℝ Kc := hK_conv.smul c
  have hKc_meas : μ Kcᶜ ≤ ENNReal.ofReal δ₁ := by
    have hpre : T ⁻¹' Kc = c • K₀ := by
      ext z
      simp only [Set.mem_preimage, Kc, K₀, Set.mem_smul_set_iff_inv_smul_mem₀ hc_pos.ne', map_smul]
    have hprec : T ⁻¹' Kcᶜ = (c • K₀)ᶜ := by
      rw [Set.preimage_compl, hpre]
    rw [hμT, Measure.map_apply T.continuous.measurable hKc_closed.measurableSet.compl, hprec]
    exact hk.le
  obtain ⟨ν_good, ν_bad, δ', hgood_prob, hbad_prob, hδ'_pos, hδ'_lt_one, hdecomp, hδ'_le,
    hsupp, hdom_good, hdom_bad⟩ :=
    sellke_gaussian_decomposition μ hμ_cent hKc_symm hKc_closed hKc_conv hδ₁_pos hδ₁_half
      hsmall₁ hn hKc_meas
  have hn_sub_pos : 0 < n ^ 2 - 1 := by nlinarith
  refine ⟨(32 * n ^ 2 / (n ^ 2 - 1)) * c, ν_good, ν_bad, δ', by positivity, hgood_prob,
    hbad_prob, hδ'_pos, hδ'_lt_one, hdecomp, by linarith, ?_, hdom_good, hdom_bad⟩
  simpa [Kc, smul_smul] using hsupp

end Papers.arxiv_2402_15007
