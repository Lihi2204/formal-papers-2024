module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Bresch, Dirk A. Lorenz, Felix
   Schneppe, Maximilian Winkler, "Matrix-Free Stochastic Calculation of Operator Norms Without
   Using Adjoints", arXiv:2410.08297 (v3), https://arxiv.org/abs/2410.08297, DOI:
   https://doi.org/10.1137/25m1772277. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_08297.Defs
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2410_08297.SingularDirections
import Papers.arxiv_2410_08297.SphericalCapBound
import Papers.arxiv_2410_08297.StepSizeAndAscent
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Independence.CondExp

/-!
# Almost Sure Convergence of Adjoint-Free Stochastic Subspace Ascent

Formalizes the stochastic projected-gradient interpretation, second-moment identities for $a_k$,
cluster-point convergence to right singular vectors, trapping on `superlevelSetB`, geometric
escape contraction, global almost-sure convergence $\|A v^k\| \to \|A\|$ (under
`NoHighMultSingularValue` and unconditionally under uniform spherical initialization), and iterate
convergence in one-dimensional leading singular spaces for Bresch, Lorenz, Schneppe, and Winkler
(`arXiv:2410.08297v3`), under standard Lean axioms.

## Main Results

* `integral_sign_stepA_smul_uniformSphereMeasure`, `integral_sign_stepA_smul_stdGaussian`:
  expected effective search direction aligns positively with `eigenvectorResidual A v`.
* `integral_stepA_orthSearchDir_sq_stdGaussian`, `condExp_algA_sq_eq`, `integral_algA_sq_eq`,
  `eigenvectorResidual_norm_sq_eq_mul_condExp`,
  `eigenvectorResidual_norm_sq_le_iff_integral_stepA_sq_le`: second moments of `algA` and
  stopping-criterion diagnostic.
* `sum_integral_eigenvectorResidual_sq_le`, `tendsto_integral_eigenvectorResidual_sq_zero`,
  `ae_summable_eigenvectorResidual_sq`, `ae_tendsto_eigenvectorResidual_zero`,
  `ae_clusterPt_algV_isRightSingularVector`: residual summability and singular cluster points.
* `algV_succ_mem_superlevelSetB`, `algV_mem_superlevelSetB_of_le`,
  `tendsto_norm_apply_algV_of_clusterPt_of_mem_superlevelSetB`,
  `ae_tendsto_norm_apply_algV_of_mem_superlevelSetB`, `prob_not_mem_superlevelSetB_succ_le`,
  `ae_exists_mem_superlevelSetB_of_noHighMult`, `ae_tendsto_norm_apply_algV_of_noHighMult`:
  superlevel trapping, geometric escape, and convergence under `NoHighMultSingularValue`.
* `ae_norm_apply_algV_one_eq_opNorm_of_leading_mult_sub_one`,
  `ae_mem_superlevelSetB_zero_of_multiplicity_sub_one`,
  `ae_mem_superlevelSetB_one_of_multiplicity_sub_one`,
  `ae_tendsto_norm_apply_algV_of_hasLaw_uniformSphere`,
  `tendsto_algV_of_tendsto_norm_of_finrank_one`, `ae_tendsto_algV_of_noHighMult`,
  `ae_tendsto_algV_of_hasLaw_uniformSphere`: unconditional norm convergence under uniform
  spherical initialization and iterate vector convergence for simple leading singular value.
-/

public section

namespace Papers.arxiv_2410_08297

open scoped InnerProductSpace Real Topology ENNReal
open Filter MeasureTheory Metric Module ProbabilityTheory

variable {d m : ℕ}

/-! ### Stochastic projected-gradient direction -/

section ProjectedGradient

private def orthSphereIncl (v : EuclideanSpace ℝ (Fin d)) :
    sphere (0 : (ℝ ∙ v)ᗮ) 1 → EuclideanSpace ℝ (Fin d) :=
  fun x ↦ ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))

private theorem measurable_orthSphereIncl (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (orthSphereIncl v) :=
  (continuous_subtype_val.comp continuous_subtype_val).measurable

private theorem measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    ext r; rcases lt_trichotomy r 0 with h | rfl | h
    · rw [Real.sign_of_neg h]; split_ifs <;> linarith
    · simp
    · rw [Real.sign_of_pos h]; split_ifs <;> linarith
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

private theorem real_sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

private theorem abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases lt_trichotomy r 0 with h | rfl | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, *]

private theorem stepA_eq_inner_orthogonalProjectionOnto
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v : EuclideanSpace ℝ (Fin d)} (x : (ℝ ∙ v)ᗮ) :
    stepA A v (x : EuclideanSpace ℝ (Fin d)) =
      ⟪(ℝ ∙ v)ᗮ.orthogonalProjectionOnto (gramOp A v), x⟫_ℝ := by
  rw [stepA_eq_inner_gramOp]
  have h0 := (ℝ ∙ v)ᗮ.starProjection_inner_eq_zero (gramOp A v) x x.2
  rw [inner_sub_left, ← Submodule.coe_orthogonalProjectionOnto_apply] at h0
  change ⟪gramOp A v, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ =
    ⟪((ℝ ∙ v)ᗮ.orthogonalProjectionOnto (gramOp A v) : EuclideanSpace ℝ (Fin d)),
      (x : EuclideanSpace ℝ (Fin d))⟫_ℝ
  linarith

private theorem orthReflection_inv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (x : E) :
    (x - (2 * ⟪u, x⟫_ℝ) • u) - (2 * ⟪u, x - (2 * ⟪u, x⟫_ℝ) • u⟫_ℝ) • u = x := by
  have hin : ⟪u, x - (2 * ⟪u, x⟫_ℝ) • u⟫_ℝ = -⟪u, x⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    ring
  rw [hin, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

private noncomputable def orthReflection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) (hu : ‖u‖ = 1) : E ≃ₗᵢ[ℝ] E where
  toFun x := x - (2 * ⟪u, x⟫_ℝ) • u; invFun x := x - (2 * ⟪u, x⟫_ℝ) • u
  map_add' x y := by rw [inner_add_right, mul_add, add_smul]; abel
  map_smul' c x := by
    rw [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]; congr 2; ring
  left_inv := orthReflection_inv hu; right_inv := orthReflection_inv hu
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    change ‖x - (2 * ⟪u, x⟫_ℝ) • u‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one,
      sq_abs, real_inner_comm x u]; ring)

/-- In dimension $d \ge 2$, the expected effective search direction $\mathrm{sign}(a_k) x^k$
under the uniform spherical law on `(ℝ ∙ v)ᗮ` is a nonnegative scalar multiple of
`eigenvectorResidual A v`, strictly positive away from right singular vectors. -/
theorem integral_sign_stepA_smul_uniformSphereMeasure (hd : 2 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ∃ c : ℝ, 0 ≤ c ∧ (¬ IsRightSingularVector A v → 0 < c) ∧
      ∫ x : sphere (0 : (ℝ ∙ v)ᗮ) 1,
        Real.sign (stepA A v (x : EuclideanSpace ℝ (Fin d))) •
          ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))
        ∂TauCeti.Probability.uniformSphereMeasure (ℝ ∙ v)ᗮ =
        c • eigenvectorResidual A v := by
  have : Nontrivial (ℝ ∙ v)ᗮ := nontrivial_orthogonal_span_singleton hd hv
  let E := (ℝ ∙ v)ᗮ
  let μ : Measure (sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  let g : E := E.orthogonalProjectionOnto (gramOp A v)
  have hg_coe : (g : EuclideanSpace ℝ (Fin d)) = eigenvectorResidual A v := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, eigenvectorResidual_eq_starProjection hv]
  let fE : sphere (0 : E) 1 → E := fun x ↦ Real.sign ⟪g, (x : E)⟫_ℝ • (x : E)
  have hfE_meas : Measurable fE :=
    (measurable_real_sign.comp (by fun_prop : Measurable fun x : sphere (0 : E) 1 ↦
      ⟪g, (x : E)⟫_ℝ)).smul measurable_subtype_coe
  have hfE_int : Integrable fE μ := Integrable.of_bound hfE_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp x.2, mul_one]
      exact abs_real_sign_le_one _)
  let I_E : E := ∫ x : sphere (0 : E) 1, fE x ∂μ
  let incl : E →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := ⟨E.subtype, fun _ ↦ rfl⟩
  have hI_coe : (I_E : EuclideanSpace ℝ (Fin d)) =
      ∫ x : sphere (0 : E) 1, Real.sign (stepA A v (x : EuclideanSpace ℝ (Fin d))) •
        ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)) ∂μ := by
    have hcomm := (incl.integral_comp_comm fE (μ := μ)).symm
    change (I_E : EuclideanSpace ℝ (Fin d)) =
      ∫ x : sphere (0 : E) 1, (fE x : EuclideanSpace ℝ (Fin d)) ∂μ at hcomm
    rw [hcomm]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [fE, Submodule.coe_smul_of_tower, stepA_eq_inner_orthogonalProjectionOnto A x.1]; rfl
  have hI_orth : ∀ w ∈ (ℝ ∙ g)ᗮ, ⟪I_E, w⟫_ℝ = 0 := by
    intro w hw; by_cases hw0 : w = 0
    · simp [hw0]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : E := (‖w‖)⁻¹ • w
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw_pos.ne']
      have hgu : ⟪g, u⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Submodule.smul_mem _ _ hw)
      let R := orthReflection u hu_norm
      let g_sph : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map R fun x hx ↦ by simpa using hx
      have hmap : μ.map g_sph = μ := R.map_uniformSphereMeasure
      have h_refl : ∫ x : sphere (0 : E) 1, ⟪u, fE x⟫_ℝ ∂μ =
          -∫ x : sphere (0 : E) 1, ⟪u, fE x⟫_ℝ ∂μ := by
        conv_lhs => rw [← hmap]
        have hf_in : Measurable (fun x : sphere (0 : E) 1 ↦ ⟪u, fE x⟫_ℝ) := by fun_prop
        rw [integral_map (R.continuous.measurable.subtype_map _).aemeasurable
          hf_in.aestronglyMeasurable]
        have hneg : (fun x : sphere (0 : E) 1 ↦ ⟪u, fE (g_sph x)⟫_ℝ) =
            fun x ↦ -⟪u, fE x⟫_ℝ := funext fun x ↦ by
          have hgR : ⟪g, R (x : E)⟫_ℝ = ⟪g, (x : E)⟫_ℝ := by
            change ⟪g, (x : E) - (2 * ⟪u, (x : E)⟫_ℝ) • u⟫_ℝ = _
            rw [inner_sub_right, real_inner_smul_right, hgu, mul_zero, sub_zero]
          have huR : ⟪u, R (x : E)⟫_ℝ = -⟪u, (x : E)⟫_ℝ := by
            change ⟪u, (x : E) - (2 * ⟪u, (x : E)⟫_ℝ) • u⟫_ℝ = _
            rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
              one_pow, mul_one]; ring
          simp only [fE, g_sph, Subtype.map_coe, real_inner_smul_right, hgR, huR]; ring
        rw [hneg, integral_neg]
      have hinner_I : ⟪u, I_E⟫_ℝ = ∫ x : sphere (0 : E) 1, ⟪u, fE x⟫_ℝ ∂μ :=
        (integral_inner hfE_int u).symm
      have huI0 : ⟪u, I_E⟫_ℝ = 0 := by linarith
      rw [real_inner_comm, show w = ‖w‖ • u from by
        simp only [u, smul_smul]; rw [mul_inv_cancel₀ hw_pos.ne', one_smul],
        real_inner_smul_left, huI0, mul_zero]
  obtain ⟨c, hc_eq⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.orthogonal_orthogonal (ℝ ∙ g)).le fun w hw ↦ real_inner_comm w I_E ▸ hI_orth w hw)
  by_cases hg0 : g = 0
  · refine ⟨0, le_rfl, fun hns ↦ absurd ((eigenvectorResidual_eq_zero_iff hv).mp
      (by rw [← hg_coe, hg0, ZeroMemClass.coe_zero])) hns, ?_⟩
    rw [← hI_coe, ← hc_eq, hg0, smul_zero, zero_smul, ZeroMemClass.coe_zero]
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let u₀ : sphere (0 : E) 1 := ⟨(‖g‖)⁻¹ • g, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hg_pos.ne'])⟩
    let abs_inn : sphere (0 : E) 1 → ℝ := fun x ↦ |⟪g, (x : E)⟫_ℝ|
    have habs_cont : Continuous abs_inn :=
      continuous_abs.comp (continuous_inner.comp (continuous_const.prodMk continuous_subtype_val))
    have habs_int : Integrable abs_inn μ := Integrable.of_bound habs_cont.aestronglyMeasurable ‖g‖
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_real_inner_le_norm g x).trans_eq (by
          rw [mem_sphere_zero_iff_norm.mp x.2, mul_one]))
    let U : Set (sphere (0 : E) 1) := {x | ‖g‖ / 2 < abs_inn x}
    have hU_open : IsOpen U := isOpen_lt continuous_const habs_cont
    have hu₀_mem : u₀ ∈ U := by
      simp only [U, Set.mem_ofPred_eq, abs_inn, u₀, real_inner_smul_right,
        real_inner_self_eq_norm_sq, inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hg_pos.ne',
        abs_of_pos hg_pos]; linarith
    have hU_pos : 0 < μ.real U := by
      have hsupp : u₀ ∈ μ.support := by
        rw [TauCeti.Probability.support_uniformSphereMeasure]; exact Set.mem_univ _
      rw [Measure.real_def]
      exact ENNReal.toReal_pos
        ((Measure.mem_support_iff_forall _).mp hsupp U (hU_open.mem_nhds hu₀_mem)).ne'
        (measure_ne_top μ U)
    have hint_pos : 0 < ∫ x : sphere (0 : E) 1, abs_inn x ∂μ := by
      have hle := integral_mono ((integrable_const (‖g‖ / 2)).indicator hU_open.measurableSet)
        habs_int fun x ↦ by
          by_cases hx : x ∈ U
          · rw [Set.indicator_of_mem hx]; exact (hx : ‖g‖ / 2 < abs_inn x).le
          · rw [Set.indicator_of_notMem hx]; exact abs_nonneg _
      rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul] at hle
      linarith [mul_pos hU_pos (half_pos hg_pos)]
    have hc_eq_int : c * ‖g‖ ^ 2 = ∫ x : sphere (0 : E) 1, abs_inn x ∂μ := by
      have h1 : ⟪g, I_E⟫_ℝ = c * ‖g‖ ^ 2 := by
        rw [← hc_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [← h1, (integral_inner hfE_int g).symm]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp [fE, abs_inn, real_inner_smul_right, real_sign_mul_self])
    have hc_pos : 0 < c := by nlinarith [sq_pos_of_pos hg_pos]
    refine ⟨c, hc_pos.le, fun _ ↦ hc_pos, ?_⟩
    rw [← hI_coe, ← hc_eq, Submodule.coe_smul_of_tower, hg_coe]

/-- Gaussian-sample form of the projected-gradient expectation identity in dimension $d \ge 2$. -/
theorem integral_sign_stepA_smul_stdGaussian (hd : 2 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ∃ c : ℝ, 0 ≤ c ∧ (¬ IsRightSingularVector A v → 0 < c) ∧
      ∫ y, Real.sign (stepA A v (orthSearchDir v y)) • orthSearchDir v y
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
        c • eigenvectorResidual A v := by
  obtain ⟨c, hc0, hc_pos, hint⟩ := integral_sign_stepA_smul_uniformSphereMeasure hd A hv
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ Real.sign (stepA A v z) • z
  have hφ_meas : Measurable φ :=
    (measurable_real_sign.comp (measurable_stepA A measurable_const measurable_id)).smul
      measurable_id
  have h1 : ∫ y, φ (orthSearchDir v y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ z, φ z ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map (orthSearchDir v)) :=
    (integral_map (measurable_orthSearchDir measurable_const measurable_id).aemeasurable
      hφ_meas.aestronglyMeasurable).symm
  refine ⟨c, hc0, hc_pos, ?_⟩
  rw [show (fun y ↦ Real.sign (stepA A v (orthSearchDir v y)) • orthSearchDir v y) =
      fun y ↦ φ (orthSearchDir v y) from rfl, h1, map_orthSearchDir_stdGaussian hd hv]
  change ∫ z, φ z
      ∂((TauCeti.Probability.uniformSphereMeasure (ℝ ∙ v)ᗮ).map (orthSphereIncl v)) = _
  rw [integral_map (measurable_orthSphereIncl v).aemeasurable hφ_meas.aestronglyMeasurable]
  exact hint

end ProjectedGradient

/-! ### Conditional and unconditional second moments of $a_k$ -/

section SecondMoments

private theorem two_le_sub_one_pos (hd : 2 ≤ d) : (0 : ℝ) < (d : ℝ) - 1 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

private theorem algA_sq_le_opNorm_pow_four
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {Ω : Type*} {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (k : ℕ) (ω : Ω) : algA A v₀ y k ω ^ 2 ≤ ‖A‖ ^ 4 := by
  rw [algA_apply, stepA_apply, ← sq_abs]
  have ha_le : |⟪A (algV A v₀ y k ω), A (algX A v₀ y k ω)⟫_ℝ| ≤ ‖A‖ ^ 2 := by
    have h1 := norm_apply_algV_le_opNorm (A := A) (y := y) hv₀ k ω
    have h2 : ‖A (algX A v₀ y k ω)‖ ≤ ‖A‖ := (A.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg A)
        (by rw [algX_apply]; exact norm_orthSearchDir_le_one _ _))
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg A)).trans_eq (sq ‖A‖).symm)
  exact (pow_le_pow_left₀ (abs_nonneg _) ha_le 2).trans_eq (by ring)

private theorem integrable_algA_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (k : ℕ) : Integrable (fun ω ↦ algA A v₀ y k ω ^ 2) P := by
  have hm := (measurable_algA (A := A) hv₀_meas hy_meas k).pow_const 2
  exact Integrable.of_bound hm.aestronglyMeasurable (‖A‖ ^ 4)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact algA_sq_le_opNorm_pow_four A hv₀ k ω)

private theorem integrable_eigenvectorResidual_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (k : ℕ) : Integrable (fun ω ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2) P := by
  have hm : Measurable (fun ω ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2) :=
    ((measurable_eigenvectorResidual A).comp (measurable_algV hv₀_meas hy_meas k)).norm.pow_const
      2
  refine Integrable.of_bound hm.aestronglyMeasurable ((2 * ‖A‖ ^ 2) ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), eigenvectorResidual_apply]
  have h1 : ‖A.adjoint (A (algV A v₀ y k ω))‖ ≤ ‖A‖ ^ 2 := by
    have hadj : ‖A.adjoint (A (algV A v₀ y k ω))‖ ≤ ‖A‖ * ‖A (algV A v₀ y k ω)‖ := by
      simpa [ContinuousLinearMap.adjoint.norm_map A] using A.adjoint.le_opNorm _
    exact hadj.trans ((mul_le_mul_of_nonneg_left (norm_apply_algV_le_opNorm hv₀ k ω)
      (norm_nonneg A)).trans_eq (sq ‖A‖).symm)
  have h2 : ‖‖A (algV A v₀ y k ω)‖ ^ 2 • algV A v₀ y k ω‖ ≤ ‖A‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_algV hv₀ k ω, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_algV_le_opNorm hv₀ k ω) 2
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2

/-- Fixed-iterate second moment of `stepA A v (orthSearchDir v y)` under standard Gaussian law. -/
theorem integral_stepA_orthSearchDir_sq_stdGaussian (hd : 2 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ∫ y, stepA A v (orthSearchDir v y) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ‖eigenvectorResidual A v‖ ^ 2 / ((d : ℝ) - 1) := by
  have hf_meas : Measurable (fun z ↦ stepA A v z ^ 2) :=
    (measurable_stepA A measurable_const measurable_id).pow_const 2
  have h1 : ∫ y, stepA A v (orthSearchDir v y) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ z, stepA A v z ^ 2 ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map (orthSearchDir v)) :=
    (integral_map (measurable_orthSearchDir measurable_const measurable_id).aemeasurable
      hf_meas.aestronglyMeasurable).symm
  rw [h1, map_orthSearchDir_stdGaussian hd hv]
  change ∫ z, stepA A v z ^ 2
      ∂((TauCeti.Probability.uniformSphereMeasure (ℝ ∙ v)ᗮ).map (orthSphereIncl v)) = _
  rw [integral_map (measurable_orthSphereIncl v).aemeasurable hf_meas.aestronglyMeasurable]
  let g : (ℝ ∙ v)ᗮ := (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (gramOp A v)
  have hcongr : (fun x : sphere (0 : (ℝ ∙ v)ᗮ) 1 ↦ stepA A v (orthSphereIncl v x) ^ 2) =
      fun x : sphere (0 : (ℝ ∙ v)ᗮ) 1 ↦ ⟪g, (x : (ℝ ∙ v)ᗮ)⟫_ℝ * ⟪g, (x : (ℝ ∙ v)ᗮ)⟫_ℝ := by
    ext x; rw [orthSphereIncl, stepA_eq_inner_orthogonalProjectionOnto A x.1, sq]
  rw [hcongr, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure g g,
    real_inner_self_eq_norm_sq, ← Submodule.norm_coe g,
    Submodule.coe_orthogonalProjectionOnto_apply, ← eigenvectorResidual_eq_starProjection hv,
    finrank_orthogonal_span_singleton hv, Nat.cast_sub (by omega), Nat.cast_one]

/-- Conditional second moment of $a_k$ given $v^k$. -/
theorem condExp_algA_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : 2 ≤ d) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (k : ℕ) :
    P[fun ω ↦ algA A v₀ y k ω ^ 2 | MeasurableSpace.comap (algV A v₀ y k) inferInstance] =ᵐ[P]
      fun ω ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 / ((d : ℝ) - 1) := by
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ stepA A p.1 (orthSearchDir p.1 p.2) ^ 2
  have hf : StronglyMeasurable f :=
    ((measurable_stepA A measurable_fst
      (measurable_orthSearchDir measurable_fst measurable_snd)).pow_const 2).stronglyMeasurable
  have hint : Integrable (fun ω ↦ f (algV A v₀ y k ω, y k ω)) P := by
    simpa [f, algA_apply, algX_apply] using integrable_algA_sq A hv₀ hv₀_meas hy_meas k
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (measurable_algV hv₀_meas hy_meas k).comap_le (comap_measurable (algV A v₀ y k)) (hy_meas k)
    (indepFun_algV_y A hv₀_meas hy_meas hy_indep hv₀_indep k).symm hf hint
  filter_upwards [hcond] with ω hω
  have heq_fn : (fun ω ↦ f (algV A v₀ y k ω, y k ω)) = fun ω ↦ algA A v₀ y k ω ^ 2 := by
    ext ω'; simp [f, algA_apply, algX_apply]
  rw [← heq_fn]
  change (P[fun ω ↦ f (algV A v₀ y k ω, y k ω) |
    MeasurableSpace.comap (algV A v₀ y k) inferInstance]) ω = _
  rw [hω, (hy_law k).map_eq]
  exact integral_stepA_orthSearchDir_sq_stdGaussian hd A (norm_algV hv₀ k ω)

/-- Unconditional second-moment identity
$\mathbb{E}[a_k^2] = \frac{1}{d-1}\mathbb{E}[\|r(v^k)\|^2]$. -/
theorem integral_algA_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (k : ℕ) :
    ∫ ω, algA A v₀ y k ω ^ 2 ∂P =
      (∫ ω, ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 ∂P) / ((d : ℝ) - 1) := by
  rw [← integral_condExp (m := MeasurableSpace.comap (algV A v₀ y k) inferInstance)
      (measurable_algV hv₀_meas hy_meas k).comap_le,
    integral_congr_ae (condExp_algA_sq_eq hd A hv₀ hv₀_meas hy_meas hy_indep hv₀_indep hy_law k),
    integral_div]

/-- Stopping-criterion identity expressing $\|A^* A v^k - \|A v^k\|^2 v^k\|^2$ as
$(d - 1) \mathbb{E}[a_k^2 \mid v^k]$. -/
theorem eigenvectorResidual_norm_sq_eq_mul_condExp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (k : ℕ) :
    ∀ᵐ ω ∂P, ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 = ((d : ℝ) - 1) *
      (P[fun ω ↦ algA A v₀ y k ω ^ 2 | MeasurableSpace.comap (algV A v₀ y k) inferInstance]) ω := by
  filter_upwards [condExp_algA_sq_eq hd A hv₀ hv₀_meas hy_meas hy_indep hv₀_indep hy_law k]
    with ω hω; rw [hω, mul_div_cancel₀ _ (two_le_sub_one_pos hd).ne']

/-- Equivalence between the squared eigenvector residual tolerance $\|r(v)\|^2 \le \varepsilon^2$
and the expected-step bound $(d - 1) \mathbb{E}[a(v)^2] \le \varepsilon^2$. -/
theorem eigenvectorResidual_norm_sq_le_iff_integral_stepA_sq_le (hd : 2 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (ε : ℝ) :
    ‖eigenvectorResidual A v‖ ^ 2 ≤ ε ^ 2 ↔
      ((d : ℝ) - 1) *
        ∫ y, stepA A v (orthSearchDir v y) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
          ε ^ 2 := by
  rw [integral_stepA_orthSearchDir_sq_stdGaussian hd A hv,
    mul_div_cancel₀ _ (two_le_sub_one_pos hd).ne']

end SecondMoments

/-! ### Accumulation points of iterates are right singular vectors -/

section AccumulationPoints

private theorem tendsto_eq_of_mapClusterPt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {u : ℕ → X} {x : X} {f : X → Y} {y : Y}
    (hcp : MapClusterPt x atTop u) (hf : ContinuousAt f x) (hlim : Tendsto (f ∘ u) atTop (𝓝 y)) :
    f x = y := by
  have hF : (𝓝 x ⊓ Filter.map u atTop).NeBot := mapClusterPt_def.mp hcp
  exact tendsto_nhds_unique (hf.tendsto.mono_left inf_le_left)
    (((Filter.tendsto_map'_iff (f := f) (g := u)).mpr hlim).mono_left inf_le_right)

/-- Partial-sum bound $\sum_{k=0}^n \mathbb{E}[\|r(v^k)\|^2] \le 2(d-1)\|A\|^4$. -/
theorem sum_integral_eigenvectorResidual_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (n : ℕ) :
    ∑ k ∈ Finset.Iic n, ∫ ω, ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 ∂P ≤
      2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 := by
  have hint : ∀ k ∈ Finset.Iic n, Integrable (fun ω ↦ algA A v₀ y k ω ^ 2) P :=
    fun k _ ↦ integrable_algA_sq A hv₀ hv₀_meas hy_meas k
  have hsum_int : ∑ k ∈ Finset.Iic n, ∫ ω, algA A v₀ y k ω ^ 2 ∂P ≤ 2 * ‖A‖ ^ 4 := by
    rw [← integral_finsetSum _ hint]
    exact (integral_mono (integrable_finsetSum _ hint) (integrable_const (μ := P) (2 * ‖A‖ ^ 4))
      (fun ω ↦ sum_algA_sq_le_two_opNorm_pow_four hv₀ n ω)).trans_eq (by simp)
  have hsum_eq : ∑ k ∈ Finset.Iic n, ∫ ω, algA A v₀ y k ω ^ 2 ∂P =
      (∑ k ∈ Finset.Iic n, ∫ ω, ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 ∂P) /
        ((d : ℝ) - 1) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦
      integral_algA_sq_eq hd A hv₀ hv₀_meas hy_meas hy_indep hv₀_indep hy_law k
  rw [hsum_eq, div_le_iff₀ (two_le_sub_one_pos hd)] at hsum_int; linarith

/-- Expected squared eigenvector residual norm converges to $0$ via dominated convergence. -/
theorem tendsto_integral_eigenvectorResidual_sq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    Tendsto (fun k ↦ ∫ ω, ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 ∂P) atTop (𝓝 0) := by
  have ha_sq : Tendsto (fun k ↦ ∫ ω, algA A v₀ y k ω ^ 2 ∂P) atTop (𝓝 0) := by
    rw [← show ∫ _ : Ω, (0 : ℝ) ∂P = 0 by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖A‖ ^ 4)
      (fun k ↦ ((measurable_algA (A := A) hv₀_meas hy_meas k).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ Filter.Eventually.of_forall fun ω ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact algA_sq_le_opNorm_pow_four A hv₀ k ω
    · filter_upwards [ae_tendsto_algA_zero P hv₀] with ω hω; simpa using hω.pow 2
  have heq : (fun k ↦ ∫ ω, ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 ∂P) =
      fun k ↦ ((d : ℝ) - 1) * ∫ ω, algA A v₀ y k ω ^ 2 ∂P := funext fun k ↦ by
    rw [integral_algA_sq_eq hd A hv₀ hv₀_meas hy_meas hy_indep hv₀_indep hy_law k,
      mul_div_cancel₀ _ (two_le_sub_one_pos hd).ne']
  rw [heq]; simpa using (tendsto_const_nhds (x := (d : ℝ) - 1)).mul ha_sq

/-- Almost-sure summability of $\|r(v^k)\|^2$ via Tonelli's theorem. -/
theorem ae_summable_eigenvectorResidual_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P, Summable fun k ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 := by
  rcases (by omega : d = 1 ∨ 2 ≤ d) with rfl | hd2
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hzero : ∀ k, ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 = 0 := fun k ↦ by
      have hsing : IsRightSingularVector A (algV A v₀ y k ω) := by
        by_contra hns
        have h2 := two_le_of_not_isRightSingularVector (norm_algV hv₀ k ω) hns; omega
      rw [(eigenvectorResidual_eq_zero_iff (norm_algV hv₀ k ω)).mpr hsing, norm_zero, sq, zero_mul]
    simp_rw [hzero]; exact summable_zero
  · let f : ℕ → Ω → ℝ := fun k ω ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2
    have hf_meas : ∀ k, Measurable (fun ω ↦ ENNReal.ofReal (f k ω)) := fun k ↦
      ENNReal.measurable_ofReal.comp
        (((measurable_eigenvectorResidual A).comp
          (measurable_algV hv₀_meas hy_meas k)).norm.pow_const 2)
    have htsum_eq : ∫⁻ ω, ∑' k, ENNReal.ofReal (f k ω) ∂P =
        ∑' k, ENNReal.ofReal (∫ ω, f k ω ∂P) := by
      rw [lintegral_tsum fun k ↦ (hf_meas k).aemeasurable]
      exact tsum_congr fun k ↦ (ofReal_integral_eq_lintegral_ofReal
        (integrable_eigenvectorResidual_norm_sq A hv₀ hv₀_meas hy_meas k)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    have hbound : ∑' k, ENNReal.ofReal (∫ ω, f k ω ∂P) ≤
        ENNReal.ofReal (2 * ((d : ℝ) - 1) * ‖A‖ ^ 4) := by
      rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      · refine (Finset.sum_le_sum_of_subset (t := Finset.Iic (s.max' hs))
          fun k hk ↦ Finset.mem_Iic.mpr (s.le_max' k hk)).trans ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
        exact ENNReal.ofReal_le_ofReal (sum_integral_eigenvectorResidual_sq_le hd2 A hv₀ hv₀_meas
          hy_meas hy_indep hv₀_indep hy_law _)
    have hlt_top : ∫⁻ ω, ∑' k, ENNReal.ofReal (f k ω) ∂P ≠ ⊤ := by
      rw [htsum_eq]; exact (hbound.trans_lt ENNReal.ofReal_lt_top).ne
    have htsum_meas : Measurable (fun ω ↦ ∑' k, ENNReal.ofReal (f k ω)) := by
      rw [show (fun ω ↦ ∑' k, ENNReal.ofReal (f k ω)) =
          fun ω ↦ ⨆ s : Finset ℕ, ∑ k ∈ s, ENNReal.ofReal (f k ω) from
        funext fun _ ↦ tsum_eq_iSup_sum]
      exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun k _ ↦ hf_meas k
    filter_upwards [ae_lt_top htsum_meas hlt_top] with ω hω
    refine summable_of_sum_range_le (c := (∑' k, ENNReal.ofReal (f k ω)).toReal)
      (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    have hsum_le : ENNReal.ofReal (∑ k ∈ Finset.range n, f k ω) ≤ ∑' k, ENNReal.ofReal (f k ω) :=
      (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _).trans_le (sum_le_tsum (Finset.range n))
    have hle_real := ENNReal.toReal_mono hω.ne hsum_le
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hle_real

/-- Almost-sure convergence of `eigenvectorResidual A (algV A v₀ y k ω)` to `0`. -/
theorem ae_tendsto_eigenvectorResidual_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ eigenvectorResidual A (algV A v₀ y k ω)) atTop (𝓝 0) := by
  filter_upwards [ae_summable_eigenvectorResidual_sq hd A hv₀ hv₀_meas hy_meas hy_indep
    hv₀_indep hy_law] with ω hsum
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero)

/-- Almost surely, every cluster point of `algV A v₀ y k ω` is a right singular vector of `A`. -/
theorem ae_clusterPt_algV_isRightSingularVector {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P, ∀ v : EuclideanSpace ℝ (Fin d),
      MapClusterPt v atTop (fun k ↦ algV A v₀ y k ω) → IsRightSingularVector A v := by
  filter_upwards [ae_tendsto_eigenvectorResidual_zero hd A hv₀ hv₀_meas hy_meas hy_indep
    hv₀_indep hy_law] with ω hres v hv_cp
  have hv_norm : ‖v‖ = 1 := tendsto_eq_of_mapClusterPt (f := norm) hv_cp
    continuous_norm.continuousAt (tendsto_const_nhds.congr fun k ↦ (norm_algV hv₀ k ω).symm)
  have hres_v : eigenvectorResidual A v = 0 := tendsto_eq_of_mapClusterPt
    (f := eigenvectorResidual A) hv_cp (continuous_eigenvectorResidual A).continuousAt hres
  exact (eigenvectorResidual_eq_zero_iff hv_norm).mp hres_v

end AccumulationPoints

/-! ### Invariance and convergence on the superlevel set $B$ -/

section SuperlevelSetB

/-- The superlevel set `superlevelSetB A` is forward invariant under one iteration. -/
theorem algV_succ_mem_superlevelSetB {Ω : Type*}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) {k : ℕ} {ω : Ω}
    (hk : algV A v₀ y k ω ∈ superlevelSetB A) :
    algV A v₀ y (k + 1) ω ∈ superlevelSetB A := by
  rw [mem_superlevelSetB_iff] at hk ⊢
  exact ⟨norm_algV hv₀ (k + 1) ω, hk.2.trans_le (monotone_norm_sq_apply_algV A v₀ y ω k.le_succ)⟩

/-- Once `algV A v₀ y k₀ ω ∈ superlevelSetB A`, every later iterate stays in `superlevelSetB A`. -/
theorem algV_mem_superlevelSetB_of_le {Ω : Type*}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) {k₀ k : ℕ} (hle : k₀ ≤ k) {ω : Ω}
    (hk₀ : algV A v₀ y k₀ ω ∈ superlevelSetB A) :
    algV A v₀ y k ω ∈ superlevelSetB A := by
  rw [mem_superlevelSetB_iff] at hk₀ ⊢
  exact ⟨norm_algV hv₀ k ω, hk₀.2.trans_le (monotone_norm_sq_apply_algV A v₀ y ω hle)⟩

/-- Deterministic convergence $\|A v^k\| \to \|A\|$ when cluster points are right singular vectors
and some iterate enters `superlevelSetB A`. -/
theorem tendsto_norm_apply_algV_of_clusterPt_of_mem_superlevelSetB {Ω : Type*}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω}
    (hv_norm : ∀ k, ‖algV A v₀ y k ω‖ = 1)
    (hcp : ∀ v : EuclideanSpace ℝ (Fin d),
      MapClusterPt v atTop (fun k ↦ algV A v₀ y k ω) → IsRightSingularVector A v)
    (hmem : ∃ k₀ : ℕ, algV A v₀ y k₀ ω ∈ superlevelSetB A) :
    Tendsto (fun k ↦ ‖A (algV A v₀ y k ω)‖) atTop (𝓝 ‖A‖) := by
  have hle_op : ∀ k, ‖A (algV A v₀ y k ω)‖ ≤ ‖A‖ := fun k ↦
    (A.le_opNorm _).trans_eq (by rw [hv_norm k, mul_one])
  have hbdd : BddAbove (Set.range fun k ↦ ‖A (algV A v₀ y k ω)‖) :=
    ⟨‖A‖, by rintro _ ⟨k, rfl⟩; exact hle_op k⟩
  let L := ⨆ k, ‖A (algV A v₀ y k ω)‖
  have hL_tend : Tendsto (fun k ↦ ‖A (algV A v₀ y k ω)‖) atTop (𝓝 L) :=
    tendsto_atTop_ciSup (monotone_norm_apply_algV A v₀ y ω) hbdd
  obtain ⟨k₀, hk₀⟩ := hmem; rw [mem_superlevelSetB_iff] at hk₀
  have hL_nonneg : 0 ≤ L := (norm_nonneg _).trans (le_ciSup hbdd 0)
  have hsig_lt_L : secondSingularValue A ^ 2 < L ^ 2 :=
    hk₀.2.trans_le (pow_le_pow_left₀ (norm_nonneg _) (le_ciSup hbdd k₀) 2)
  have hL_eq : L = ‖A‖ := by
    refine le_antisymm (ciSup_le hle_op) ?_; by_contra hlt
    have hsub_sph : Filter.map (fun k ↦ algV A v₀ y k ω) atTop ≤
        𝓟 (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := Filter.tendsto_principal.mpr
      (Filter.Eventually.of_forall fun k ↦ mem_sphere_zero_iff_norm.mpr (hv_norm k))
    obtain ⟨v, _, hv_cp⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_mapClusterPt
      hsub_sph
    have hAv_eq : ‖A v‖ = L := tendsto_eq_of_mapClusterPt (f := fun u ↦ ‖A u‖) hv_cp
      (continuous_norm.comp A.continuous).continuousAt hL_tend
    have hle_sig := eigenvalue_le_secondSingularValue_sq_of_lt (hcp v hv_cp).hasEigenvalue_norm_sq
      (hAv_eq.symm ▸ pow_lt_pow_left₀ (not_le.mp hlt) hL_nonneg two_ne_zero)
    rw [hAv_eq] at hle_sig; linarith
  rwa [hL_eq] at hL_tend

/-- Almost surely, any trajectory entering `superlevelSetB A` satisfies $\|A v^k\| \to \|A\|$. -/
theorem ae_tendsto_norm_apply_algV_of_mem_superlevelSetB {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P, (∃ k₀ : ℕ, algV A v₀ y k₀ ω ∈ superlevelSetB A) →
      Tendsto (fun k ↦ ‖A (algV A v₀ y k ω)‖) atTop (𝓝 ‖A‖) := by
  filter_upwards [ae_clusterPt_algV_isRightSingularVector hd A hv₀ hv₀_meas hy_meas hy_indep
    hv₀_indep hy_law] with ω hcp hmem
  exact tendsto_norm_apply_algV_of_clusterPt_of_mem_superlevelSetB (fun k ↦ norm_algV hv₀ k ω)
    hcp hmem

end SuperlevelSetB

/-! ### Geometric escape from the complement of $B$ and global norm convergence -/

section ConvergenceUnderNoHighMult

private theorem stdGaussian_gaussUpdate_not_mem_superlevelSetB_le (hd : 2 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v v₁ : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hv₁ : ‖v₁‖ = 1)
    (hns : ¬ IsRightSingularVector A v) {ε : ℝ} (hε : 0 < ε)
    (hball_both : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖u - v₁‖ < ε ∨ ‖u - (-v₁)‖ < ε → secondSingularValue A ^ 2 < ‖A u‖ ^ 2) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) {z | gaussUpdate A v z ∉ superlevelSetB A} ≤
      ENNReal.ofReal (1 - modelCapProb hd ε) := by
  have hmeas_sd : Measurable (orthSearchDir v) :=
    measurable_orthSearchDir measurable_const measurable_id
  let G : Set (EuclideanSpace ℝ (Fin d)) := orthSearchDir v ⁻¹' orthCapDirs ε v v₁
  have hG_meas : MeasurableSet G := (measurableSet_orthCapDirs ε v v₁).preimage hmeas_sd
  have hG_prob : ENNReal.ofReal (modelCapProb hd ε) ≤ stdGaussian (EuclideanSpace ℝ (Fin d)) G := by
    have hpre : orthSphereIncl v ⁻¹' orthCapDirs ε v v₁ = capDirsSphere ε v v₁ := by
      ext x; simp [orthSphereIncl]
    rw [show G = orthSearchDir v ⁻¹' orthCapDirs ε v v₁ from rfl,
      ← Measure.map_apply hmeas_sd (measurableSet_orthCapDirs ε v v₁),
      map_orthSearchDir_stdGaussian hd hv]
    change ENNReal.ofReal (modelCapProb hd ε) ≤
      ((TauCeti.Probability.uniformSphereMeasure (ℝ ∙ v)ᗮ).map (orthSphereIncl v))
        (orthCapDirs ε v v₁)
    rw [Measure.map_apply (measurable_orthSphereIncl v) (measurableSet_orthCapDirs ε v v₁), hpre]
    exact ennreal_modelCapProb_le_capDirsSphere hd hε hv hv₁
  let Z₁ : Set (EuclideanSpace ℝ (Fin d)) := {z | stepA A v (orthSearchDir v z) = 0}
  let Z₂ : Set (EuclideanSpace ℝ (Fin d)) := {z | ‖orthSearchDir v z‖ ≠ 1}
  have hZ₁_null : stdGaussian (EuclideanSpace ℝ (Fin d)) Z₁ = 0 := by
    simpa [Z₁, ae_iff] using stepA_ne_zero_ae_stdGaussian hv hns
  have hZ₂_null : stdGaussian (EuclideanSpace ℝ (Fin d)) Z₂ = 0 := by
    simpa [Z₂, ae_iff] using ae_norm_orthSearchDir_eq_one hd (v := v)
  have hsub : {z | gaussUpdate A v z ∉ superlevelSetB A} ⊆ Gᶜ ∪ Z₁ ∪ Z₂ := by
    intro z hz; by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Z₁, Z₂, G] at hnot
    rcases hnot with ⟨⟨hzG, hza⟩, hz_norm⟩
    obtain ⟨_, τ, -, hball_tau⟩ := (mem_orthCapDirs_iff ε v v₁ (orthSearchDir v z)).mp hzG
    let u := (‖v + τ • orthSearchDir v z‖)⁻¹ • (v + τ • orthSearchDir v z)
    have hray : ‖A u‖ ^ 2 = lineSearchObj A v (orthSearchDir v z) τ := by
      simp only [u, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
      rw [lineSearchObj_eq_rayleigh hv (not_ne_iff.mp hz_norm) (inner_orthSearchDir_left hv z) τ,
        div_eq_inv_mul]
    have hle_step : lineSearchObj A v (orthSearchDir v z) τ ≤ ‖A (gaussUpdate A v z)‖ ^ 2 := by
      rw [gaussUpdate_apply, norm_apply_stepUpdate_sq]; exact lineSearchObj_le_stepSize hza τ
    exact hz ((mem_superlevelSetB_iff A _).mpr ⟨norm_gaussUpdate hv z,
      (hball_both u hball_tau).trans_le (hray.symm ▸ hle_step)⟩)
  have hmeas_bad : stdGaussian (EuclideanSpace ℝ (Fin d))
      {z | gaussUpdate A v z ∉ superlevelSetB A} ≤ stdGaussian (EuclideanSpace ℝ (Fin d)) Gᶜ :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (by
      rw [hZ₂_null, add_zero]; exact (measure_union_le _ _).trans (by rw [hZ₁_null, add_zero])))
  rw [measure_compl hG_meas (measure_ne_top _ G), measure_univ] at hmeas_bad
  calc stdGaussian (EuclideanSpace ℝ (Fin d)) {z | gaussUpdate A v z ∉ superlevelSetB A}
      ≤ 1 - stdGaussian (EuclideanSpace ℝ (Fin d)) G := hmeas_bad
    _ ≤ 1 - ENNReal.ofReal (modelCapProb hd ε) := tsub_le_tsub_left hG_prob 1
    _ = ENNReal.ofReal (1 - modelCapProb hd ε) := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (modelCapProb_pos hd hε).le]

/-- Geometric contraction of the probability that iterate `k` has not yet entered
`superlevelSetB A`. -/
theorem prob_not_mem_superlevelSetB_succ_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 2 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hne : leadingSingularSpace A ≠ ⊤) (hA : NoHighMultSingularValue A)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_ns : ∀ᵐ ω ∂P, ¬ IsRightSingularVector A (v₀ ω)) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ k : ℕ,
      P.real {ω | algV A v₀ y (k + 1) ω ∉ superlevelSetB A} ≤
        (1 - p) * P.real {ω | algV A v₀ y k ω ∉ superlevelSetB A} := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨v₁, hv₁, hv₁_mem⟩ := exists_unit_mem_leadingSingularSpace hd1 A
  have hAv₁ : ‖A v₁‖ = ‖A‖ := (norm_apply_eq_opNorm_iff_mem_leadingSingularSpace hv₁).mpr hv₁_mem
  have hsig_lt : secondSingularValue A ^ 2 < ‖A‖ ^ 2 :=
    pow_lt_pow_left₀ (secondSingularValue_lt_opNorm hd1 hne) (secondSingularValue_nonneg A)
      two_ne_zero
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const (by fun_prop : Continuous fun u ↦ ‖A u‖ ^ 2)) v₁
    (by simpa [hAv₁] using hsig_lt)
  have hball_both : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖u - v₁‖ < ε ∨ ‖u - (-v₁)‖ < ε → secondSingularValue A ^ 2 < ‖A u‖ ^ 2 := fun u hor ↦ by
    rcases hor with h1 | h2
    · exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using h1)
    · have hneg : ‖(-u) - v₁‖ < ε := by
        rw [show (-u) - v₁ = -(u - (-v₁)) by abel, norm_neg]; exact h2
      have h_at := hball (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hneg))
      simpa [map_neg, norm_neg] using h_at
  let p := modelCapProb hd ε
  refine ⟨p, modelCapProb_pos hd hε, modelCapProb_le_one hd ε, fun k ↦ ?_⟩
  have hns_k : ∀ᵐ ω ∂P, ¬ IsRightSingularVector A (algV A v₀ y k ω) := by
    filter_upwards [(no_sing_vectors_during_iteration A hA hv₀ hv₀_meas hy_meas hy_indep
      hv₀_indep hy_law hv₀_ns).1] with ω hω using (hω k).1
  let X := algV A v₀ y k; let B := superlevelSetB A
  have hX_meas : Measurable X := measurable_algV hv₀_meas hy_meas k
  let S_bad : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {q | q.1 ∉ B ∧ gaussUpdate A q.1 q.2 ∉ B}
  have hS_bad : MeasurableSet S_bad :=
    ((measurableSet_superlevelSetB A).compl.preimage measurable_fst).inter
      ((measurableSet_superlevelSetB A).compl.preimage
        (measurable_gaussUpdate A measurable_fst measurable_snd))
  have hev_eq : {ω | algV A v₀ y (k + 1) ω ∉ B} = (fun ω ↦ (X ω, y k ω)) ⁻¹' S_bad := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_bad]
    exact ⟨fun hnot ↦ ⟨fun hB ↦ hnot (algV_succ_mem_superlevelSetB hv₀ hB),
      by simpa [X, algV_succ] using hnot⟩, fun h ↦ by simpa [X, algV_succ] using h.2⟩
  have hmap : P.map (fun ω ↦ (X ω, y k ω)) =
      (P.map X).prod (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [(indepFun_algV_y A hv₀_meas hy_meas hy_indep hv₀_indep k).map_prod_eq_prod_map_map
      hX_meas.aemeasurable (hy_meas k).aemeasurable, (hy_law k).map_eq]
  have hf_meas : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦
      stdGaussian (EuclideanSpace ℝ (Fin d)) (Prod.mk v ⁻¹' S_bad)) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
        ∫⁻ z, S_bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v, z)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
        fun v ↦ stdGaussian (EuclideanSpace ℝ (Fin d)) (Prod.mk v ⁻¹' S_bad) := funext fun v ↦ by
      have hv_meas : MeasurableSet (Prod.mk v ⁻¹' S_bad) := hS_bad.preimage measurable_prodMk_left
      change ∫⁻ z, (Prod.mk v ⁻¹' S_bad).indicator (fun _ ↦ (1 : ℝ≥0∞)) z
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = _
      simp [hv_meas]
    exact heq ▸ Measurable.lintegral_prod_right' (ν := stdGaussian (EuclideanSpace ℝ (Fin d)))
      (measurable_const.indicator hS_bad)
  have hP_eq : P {ω | algV A v₀ y (k + 1) ω ∉ B} =
      ∫⁻ ω, stdGaussian (EuclideanSpace ℝ (Fin d)) (Prod.mk (X ω) ⁻¹' S_bad) ∂P := by
    rw [hev_eq, ← Measure.map_apply (hX_meas.prodMk (hy_meas k)) hS_bad, hmap,
      Measure.prod_apply hS_bad, lintegral_map hf_meas hX_meas]
  let fiber_bound : Ω → ℝ≥0∞ := {ω | X ω ∉ B}.indicator (fun _ ↦ ENNReal.ofReal (1 - p))
  have hfiber_le : ∀ᵐ ω ∂P,
      stdGaussian (EuclideanSpace ℝ (Fin d)) (Prod.mk (X ω) ⁻¹' S_bad) ≤ fiber_bound ω := by
    filter_upwards [hns_k] with ω hns_ω
    by_cases hωB : X ω ∈ B
    · have hempty : Prod.mk (X ω) ⁻¹' S_bad = ∅ := by ext z; simp [S_bad, hωB]
      rw [hempty, measure_empty]; exact bot_le
    · rw [show Prod.mk (X ω) ⁻¹' S_bad = {z | gaussUpdate A (X ω) z ∉ B} by
          ext z; simp [S_bad, hωB],
        show fiber_bound ω = ENNReal.ofReal (1 - p) by simp [fiber_bound, hωB]]
      exact stdGaussian_gaussUpdate_not_mem_superlevelSetB_le hd (norm_algV hv₀ k ω) hv₁ hns_ω hε
        hball_both
  have hP_le : P {ω | algV A v₀ y (k + 1) ω ∉ B} ≤ ENNReal.ofReal (1 - p) * P {ω | X ω ∉ B} := by
    rw [hP_eq]; refine (lintegral_mono_ae hfiber_le).trans_eq ?_
    have hmeas_c : MeasurableSet {ω | X ω ∉ B} :=
      (measurableSet_superlevelSetB A).compl.preimage hX_meas
    change ∫⁻ ω, {ω | X ω ∉ B}.indicator (fun _ ↦ ENNReal.ofReal (1 - p)) ω ∂P = _
    rw [lintegral_indicator hmeas_c, setLIntegral_const]
  rw [Measure.real_def, Measure.real_def]
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)) hP_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [modelCapProb_le_one hd ε])] at hreal

/-- Under `NoHighMultSingularValue A` and almost-surely non-singular initialization, some iterate
almost surely enters `superlevelSetB A`. -/
theorem ae_exists_mem_superlevelSetB_of_noHighMult {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 2 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hne : leadingSingularSpace A ≠ ⊤) (hA : NoHighMultSingularValue A)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_ns : ∀ᵐ ω ∂P, ¬ IsRightSingularVector A (v₀ ω)) :
    ∀ᵐ ω ∂P, ∃ k : ℕ, algV A v₀ y k ω ∈ superlevelSetB A := by
  obtain ⟨p, hp_pos, hp_le, hstep⟩ := prob_not_mem_superlevelSetB_succ_le hd hne hA hv₀ hv₀_meas
    hy_meas hy_indep hv₀_indep hy_law hv₀_ns
  let E : ℕ → Set Ω := fun k ↦ {ω | algV A v₀ y k ω ∉ superlevelSetB A}
  have hE_meas : ∀ k, NullMeasurableSet (E k) P := fun k ↦
    ((measurableSet_superlevelSetB A).compl.preimage
      (measurable_algV hv₀_meas hy_meas k)).nullMeasurableSet
  have htend_real : Tendsto (fun k ↦ P.real (E k)) atTop (𝓝 (P.real (⋂ k, E k))) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iInter_atTop hE_meas
      (fun _ _ hij _ hj hi ↦ hj (algV_mem_superlevelSetB_of_le hv₀ hij hi))
      ⟨0, measure_ne_top P _⟩)
  have hgeom : ∀ k : ℕ, P.real (E k) ≤ (1 - p) ^ k := fun k ↦ by
    induction k with
    | zero => rw [pow_zero]; exact measureReal_mono (Set.subset_univ _) |>.trans_eq (by simp)
    | succ k ih =>
        calc P.real (E (k + 1)) ≤ (1 - p) * P.real (E k) := hstep k
          _ ≤ (1 - p) * (1 - p) ^ k := mul_le_mul_of_nonneg_left ih (by linarith)
          _ = (1 - p) ^ (k + 1) := (pow_succ' _ _).symm
  have hlim_le : P.real (⋂ k, E k) ≤ 0 := le_of_tendsto_of_tendsto' htend_real
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)) hgeom
  have hlim_zero : P (⋂ k, E k) = 0 := by
    have hreal0 : P.real (⋂ k, E k) = 0 := le_antisymm hlim_le measureReal_nonneg
    rwa [Measure.real_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top P _)] at hreal0
  rw [ae_iff]; simpa [E, Set.iInter_ofPred] using hlim_zero

/-- Under `NoHighMultSingularValue A` and almost-surely non-singular initialization,
$\|A v^k\| \to \|A\|$ almost surely. -/
theorem ae_tendsto_norm_apply_algV_of_noHighMult {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hA : NoHighMultSingularValue A)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_ns : ∀ᵐ ω ∂P, ¬ IsRightSingularVector A (v₀ ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖A (algV A v₀ y k ω)‖) atTop (𝓝 ‖A‖) := by
  have hd3 : 3 ≤ d := hA.three_le_of_pos hd
  have hex := ae_exists_mem_superlevelSetB_of_noHighMult (by omega)
    (hA.leadingSingularSpace_ne_top hd) hA hv₀ hv₀_meas hy_meas hy_indep hv₀_indep hy_law hv₀_ns
  filter_upwards [hex, ae_tendsto_norm_apply_algV_of_mem_superlevelSetB hd A hv₀ hv₀_meas hy_meas
    hy_indep hv₀_indep hy_law] with ω hω_ex hω_conv
  exact hω_conv hω_ex

end ConvergenceUnderNoHighMult

/-! ### Removing `NoHighMultSingularValue A` for uniform spherical initialization -/

section DropMultiplicityAssumption

private theorem ae_norm_eq_one_of_hasLaw_uniformSphere {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hv₀_meas : Measurable v₀)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    ∀ᵐ ω ∂P, ‖v₀ ω‖ = 1 := by
  have hm : MeasurableSet {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≠ 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet.compl
  rw [ae_iff]; change P (v₀ ⁻¹' {v | ‖v‖ ≠ 1}) = 0
  rw [← Measure.map_apply hv₀_meas hm, hv₀_law.map_eq,
    Measure.map_apply continuous_subtype_val.measurable hm,
    show (Subtype.val ⁻¹' {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≠ 1} :
      Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) = ∅ by ext x; simp, measure_empty]

private theorem ae_not_mem_submodule_of_hasLaw_uniformSphere {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hv₀_meas : Measurable v₀)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hW : W ≠ ⊤) : ∀ᵐ ω ∂P, v₀ ω ∉ W := by
  have hW_meas : MeasurableSet (W : Set (EuclideanSpace ℝ (Fin d))) :=
    W.isClosed_of_finiteDimensional.measurableSet
  rw [ae_iff]; simp only [not_not]; change P (v₀ ⁻¹' (W : Set (EuclideanSpace ℝ (Fin d)))) = 0
  rw [← Measure.map_apply hv₀_meas hW_meas, hv₀_law.map_eq,
    Measure.map_apply continuous_subtype_val.measurable hW_meas]
  exact uniformSphereMeasure_submodule_eq_zero hW

private noncomputable def unitSphereProject (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun z ↦ if ‖z‖ = 1 then z else EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)

private theorem measurable_unitSphereProject (hd : 1 ≤ d) :
    Measurable (unitSphereProject (d := d) hd) :=
  Measurable.ite (isClosed_eq continuous_norm continuous_const).measurableSet
    measurable_id measurable_const

private theorem norm_unitSphereProject (hd : 1 ≤ d) (z : EuclideanSpace ℝ (Fin d)) :
    ‖unitSphereProject hd z‖ = 1 := by
  simp only [unitSphereProject]; split_ifs with h <;> simp [h]

private theorem algV_congr_of_init_eq {Ω : Type*}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v₀ v₀' : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ω : Ω} (h : v₀' ω = v₀ ω) : ∀ k, algV A v₀' y k ω = algV A v₀ y k ω
  | 0 => by simp [algV_zero, h]
  | k + 1 => by simp [algV_succ, algV_congr_of_init_eq h k]

private theorem norm_algV_of_init {Ω : Type*}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ω : Ω} (h : ‖v₀ ω‖ = 1) : ∀ k, ‖algV A v₀ y k ω‖ = 1
  | 0 => by simpa [algV_zero] using h
  | k + 1 => by simpa [algV_succ] using norm_gaussUpdate (norm_algV_of_init h k) (y k ω)

private theorem exists_unitSphere_proj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 1 ≤ d) {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    ∃ v₀' : Ω → EuclideanSpace ℝ (Fin d), (∀ ω, ‖v₀' ω‖ = 1) ∧ Measurable v₀' ∧
      (v₀' ⟂ᵢ[P] fun ω j ↦ y j ω) ∧ v₀' =ᵐ[P] v₀ ∧
      HasLaw v₀'
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val)
        P := by
  let v₀' := unitSphereProject hd ∘ v₀
  have hv₀'_meas : Measurable v₀' := (measurable_unitSphereProject hd).comp hv₀_meas
  have hv₀'_ae : v₀' =ᵐ[P] v₀ := by
    filter_upwards [ae_norm_eq_one_of_hasLaw_uniformSphere hv₀_meas hv₀_law] with ω hω
    simp [v₀', unitSphereProject, hω]
  exact ⟨v₀', fun ω ↦ norm_unitSphereProject hd (v₀ ω), hv₀'_meas,
    hv₀_indep.comp (measurable_unitSphereProject hd) measurable_id, hv₀'_ae,
    ⟨hv₀'_meas.aemeasurable, by rw [Measure.map_congr hv₀'_ae, hv₀_law.map_eq]⟩⟩

private theorem eigenspace_eq_top_absurd (hd1 : 1 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hne : leadingSingularSpace A ≠ ⊤) {μ : ℝ}
    (htop : Module.End.eigenspace (gramOp A).toLinearMap μ = ⊤) : False := by
  apply hne; rw [leadingSingularSpace_eq_top_iff hd1 A]
  obtain ⟨u, hu1, _⟩ := exists_unit_mem_leadingSingularSpace hd1 A
  have hμ_nn : 0 ≤ μ := by
    have hin : ⟪u, (gramOp A).toLinearMap u⟫_ℝ = μ := by
      rw [Module.End.mem_eigenspace_iff.mp (htop ▸ Submodule.mem_top), real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu1, one_pow, mul_one]
    change ⟪u, gramOp A u⟫_ℝ = μ at hin; linarith [inner_gramOp_self A u, sq_nonneg ‖A u‖]
  exact ⟨μ, hμ_nn, ContinuousLinearMap.ext fun w ↦ by
    simpa using Module.End.mem_eigenspace_iff.mp (htop ▸ Submodule.mem_top :
      w ∈ Module.End.eigenspace (gramOp A).toLinearMap μ)⟩

private theorem exists_unit_orth_leading_sub_one (hd : 2 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hne : leadingSingularSpace A ≠ ⊤)
    (hmult : Module.finrank ℝ (leadingSingularSpace A) = d - 1) :
    ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧ (leadingSingularSpace A)ᗮ = ℝ ∙ w ∧
      leadingSingularSpace A = (ℝ ∙ w)ᗮ ∧ ‖A w‖ = secondSingularValue A := by
  have hpos_d : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let i_last : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) := ⟨d - 1, by rw [hpos_d]; omega⟩
  let w : EuclideanSpace ℝ (Fin d) := A.toLinearMap.rightSingularBasis i_last
  have hw_norm : ‖w‖ = 1 := A.toLinearMap.rightSingularBasis.norm_eq_one i_last
  have hAw_sv : ‖A w‖ = A.toLinearMap.singularValues (d - 1) := by
    simpa [w, i_last] using A.toLinearMap.norm_apply_rightSingularBasis i_last
  have hAw_lt : ‖A w‖ < ‖A‖ := by
    refine lt_of_le_of_ne (by simpa [hw_norm] using A.le_opNorm w) fun heq ↦ hne ?_
    have hsv_last : A.toLinearMap.singularValues (d - 1) = ‖A‖ := hAw_sv.symm.trans heq
    rw [eq_top_iff]; intro u _; rw [← A.toLinearMap.rightSingularBasis.sum_repr' u]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    rw [← norm_apply_eq_opNorm_iff_mem_leadingSingularSpace
      (A.toLinearMap.rightSingularBasis.norm_eq_one i)]
    have hbi : ‖A (A.toLinearMap.rightSingularBasis i)‖ = A.toLinearMap.singularValues i :=
      A.toLinearMap.norm_apply_rightSingularBasis i
    have h1 : A.toLinearMap.singularValues i ≤ ‖A‖ := by
      rw [← firstSingularValue_eq_opNorm, firstSingularValue_def]
      exact A.toLinearMap.singularValues_antitone (Nat.zero_le _)
    have h2 : A.toLinearMap.singularValues (d - 1) ≤ A.toLinearMap.singularValues i :=
      A.toLinearMap.singularValues_antitone (by rw [hpos_d] at i; omega)
    linarith
  have hw_orth : w ∈ (leadingSingularSpace A)ᗮ := (Submodule.mem_orthogonal _ _).mpr fun u hu ↦ by
    rw [mem_leadingSingularSpace_iff] at hu
    have h1 : ⟪A w, A u⟫_ℝ = ‖A w‖ ^ 2 * ⟪w, u⟫_ℝ := by
      simpa [w, hAw_sv] using A.toLinearMap.inner_apply_rightSingularBasis i_last u
    have h2 : ⟪A w, A u⟫_ℝ = ‖A‖ ^ 2 * ⟪w, u⟫_ℝ := by
      rw [← inner_gramOp_right, gramOp_apply, hu, real_inner_smul_right]
    have hsq_ne : ‖A‖ ^ 2 - ‖A w‖ ^ 2 ≠ 0 :=
      sub_ne_zero.mpr (pow_lt_pow_left₀ hAw_lt (norm_nonneg _) two_ne_zero).ne'
    rw [real_inner_comm]
    exact (mul_eq_zero.mp (by linarith : (‖A‖ ^ 2 - ‖A w‖ ^ 2) * ⟪w, u⟫_ℝ = 0)).resolve_left hsq_ne
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
  have horth_eq : (leadingSingularSpace A)ᗮ = ℝ ∙ w :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hw_orth) (by
      have hsum := Submodule.finrank_add_finrank_orthogonal (leadingSingularSpace A)
      rw [hmult, hpos_d] at hsum; rw [finrank_span_singleton hw_ne]; omega)).symm
  exact ⟨w, hw_norm, horth_eq, by rw [← horth_eq, Submodule.orthogonal_orthogonal],
    by rw [hAw_sv, secondSingularValue_def, hmult]⟩

private theorem mem_superlevelSetB_of_orthogonal_split (hd : 1 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hne : leadingSingularSpace A ≠ ⊤) {v p q : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (hv_eq : v = p + q) (hp_lead : p ∈ leadingSingularSpace A) (hp_ne : p ≠ 0)
    (hq_orth : q ∈ (leadingSingularSpace A)ᗮ)
    (hq_sq : ‖A q‖ ^ 2 = secondSingularValue A ^ 2 * ‖q‖ ^ 2) :
    v ∈ superlevelSetB A := by
  rw [mem_superlevelSetB_iff]; refine ⟨hv, ?_⟩
  have hsig_lt : secondSingularValue A ^ 2 < ‖A‖ ^ 2 := pow_lt_pow_left₀
    (secondSingularValue_lt_opNorm hd hne) (secondSingularValue_nonneg A) two_ne_zero
  have hpq : ⟪p, q⟫_ℝ = 0 := (Submodule.mem_orthogonal _ q).mp hq_orth p hp_lead
  have hpyth : ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1 := by
    have h1 : ‖p + q‖ ^ 2 = 1 := by rw [← hv_eq, hv, one_pow]
    rwa [norm_add_sq_real, hpq, mul_zero, add_zero] at h1
  have hAp_Aq : ⟪A p, A q⟫_ℝ = 0 := by
    rw [← inner_gramOp_left, gramOp_apply, (mem_leadingSingularSpace_iff A p).mp hp_lead,
      real_inner_smul_left, hpq, mul_zero]
  have hAp_sq : ‖A p‖ ^ 2 = ‖A‖ ^ 2 * ‖p‖ ^ 2 := by
    rw [← inner_gramOp_self, gramOp_apply, (mem_leadingSingularSpace_iff A p).mp hp_lead,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hAv_sq : ‖A v‖ ^ 2 = ‖A‖ ^ 2 * ‖p‖ ^ 2 + secondSingularValue A ^ 2 * ‖q‖ ^ 2 := by
    rw [hv_eq, map_add, norm_add_sq_real, hAp_sq, hAp_Aq, hq_sq, mul_zero, add_zero]
  have hdiff : 0 < (‖A‖ ^ 2 - secondSingularValue A ^ 2) * ‖p‖ ^ 2 :=
    mul_pos (sub_pos.mpr hsig_lt) (sq_pos_of_pos (norm_pos_iff.mpr hp_ne))
  nlinarith

/-- When `finrank ℝ (leadingSingularSpace A) = d - 1` under uniform spherical initialization,
almost every trajectory achieves exact convergence $\|A v^1\| = \|A\|$ after one iteration. -/
theorem ae_norm_apply_algV_one_eq_opNorm_of_leading_mult_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 2 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hmult : Module.finrank ℝ (leadingSingularSpace A) = d - 1)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    ∀ᵐ ω ∂P, ‖A (algV A v₀ y 1 ω)‖ = ‖A‖ := by
  have hd1 : 1 ≤ d := by omega
  have hne : leadingSingularSpace A ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hmult; omega
  obtain ⟨w, -, -, hlead_eq, -⟩ := exists_unit_orth_leading_sub_one hd hne hmult
  obtain ⟨v₀', hv₀'_norm, hv₀'_meas, hv₀'_indep, hv₀'_ae_eq, -⟩ :=
    exists_unitSphere_proj hd1 hv₀_meas hv₀_indep hv₀_law
  have hv₀'_ns : ∀ᵐ ω ∂P, ¬ IsRightSingularVector A (v₀' ω) := by
    filter_upwards [hv₀'_ae_eq,
      ae_not_isRightSingularVector_of_hasLaw_uniformSphere hd hne hv₀_law] with ω hω hnot
    rwa [hω]
  have ha0 : ∀ᵐ ω ∂P, algA A v₀' y 0 ω ≠ 0 :=
    algA_ne_zero_ae_of_not_isRightSingularVector A (Filter.Eventually.of_forall hv₀'_norm)
      hv₀'_meas hy_meas hy_indep hv₀'_indep hy_law (k := 0)
      (by filter_upwards [hv₀'_ns] with ω hω; simpa [algV_zero] using hω)
  filter_upwards [hv₀'_ae_eq, ha0] with ω heq ha_ne
  rw [← algV_congr_of_init_eq heq 1]
  let v := v₀' ω; let x := algX A v₀' y 0 ω
  have ha_ne' : ⟪A v, A x⟫_ℝ ≠ 0 := by simpa [v, x, algA_apply, algV_zero, stepA_apply] using ha_ne
  have hv_norm : ‖v‖ = 1 := hv₀'_norm ω
  have hproj_ne : orthProjCompl v (y 0 ω) ≠ 0 := fun h0 ↦ ha_ne' (by
    have hx0 : x = 0 := by
      dsimp only [x]; rw [algX_apply, algV_zero, orthSearchDir_apply, h0, norm_zero, inv_zero,
        zero_smul]
    rw [hx0, map_zero, inner_zero_right])
  have hx_norm : ‖x‖ = 1 := by
    simpa [x, algX_apply, algV_zero] using norm_orthSearchDir_of_ne_zero hproj_ne
  have hvx : ⟪v, x⟫_ℝ = 0 := by
    simpa [x, algX_apply, algV_zero] using inner_orthSearchDir_left hv_norm (y 0 ω)
  have hwx_ne : ⟪w, x⟫_ℝ ≠ 0 := fun h0 ↦ ha_ne' (by
    have hx_lead : x ∈ leadingSingularSpace A := by
      rw [hlead_eq, Submodule.mem_orthogonal_singleton_iff_inner_right]; exact h0
    rw [← inner_gramOp_right, gramOp_apply, (mem_leadingSingularSpace_iff A x).mp hx_lead,
      real_inner_smul_right, hvx, mul_zero])
  let τ_hit : ℝ := -⟪w, v⟫_ℝ / ⟪w, x⟫_ℝ; let z := v + τ_hit • x
  have hz_lead : z ∈ leadingSingularSpace A := by
    rw [hlead_eq, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right,
      real_inner_smul_right]; dsimp only [z, τ_hit]; field_simp [hwx_ne]; ring
  have hz_sq : ‖z‖ ^ 2 = 1 + τ_hit ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, hvx, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, hv_norm, hx_norm, one_pow, mul_one, sq_abs]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ by
    have : 0 < ‖z‖ ^ 2 := by linarith [sq_nonneg τ_hit]
    simp [h0] at this
  have hAz_unit : ‖A ((‖z‖)⁻¹ • z)‖ = ‖A‖ :=
    (norm_apply_eq_opNorm_iff_mem_leadingSingularSpace (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hz_pos.ne'])).mpr
      ((leadingSingularSpace A).smul_mem _ hz_lead)
  have hobj_eq : lineSearchObj A v x τ_hit = ‖A‖ ^ 2 := by
    rw [lineSearchObj_eq_rayleigh hv_norm hx_norm hvx τ_hit]
    have hnum : ‖A z‖ = ‖A‖ * ‖z‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_eq_iff_eq_mul₀ hz_pos.ne'] at hAz_unit
      exact hAz_unit.trans (mul_comm _ _)
    rw [hnum, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hz_pos.ne')]
  have hle : ‖A‖ ^ 2 ≤ ‖A (algV A v₀' y 1 ω)‖ ^ 2 :=
    calc ‖A‖ ^ 2 = lineSearchObj A v x τ_hit := hobj_eq.symm
      _ ≤ lineSearchObj A v x (stepSize A v x) :=
          lineSearchObj_le_stepSize (by simpa [v, x, stepA_apply] using ha_ne') τ_hit
      _ = ‖A (algV A v₀' y 1 ω)‖ ^ 2 := by
          rw [← norm_apply_stepUpdate_sq, algV_succ_eq_stepUpdate, algV_zero]
  have hge := norm_apply_algV_le_opNorm (A := A) (y := y) hv₀'_norm 1 ω
  nlinarith [norm_nonneg (A (algV A v₀' y 1 ω)), norm_nonneg A]

private theorem ae_mem_superlevelSetB_zero_of_leading_mult_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hd : 2 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hne : leadingSingularSpace A ≠ ⊤)
    (hmult : Module.finrank ℝ (leadingSingularSpace A) = d - 1)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hv₀_meas : Measurable v₀)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    ∀ᵐ ω ∂P, algV A v₀ y 0 ω ∈ superlevelSetB A := by
  have hd1 : 1 ≤ d := by omega
  have hpos_d : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  obtain ⟨w, hw_norm, horth_eq, hlead_eq, hAw_eq⟩ := exists_unit_orth_leading_sub_one hd hne hmult
  have hspan_ne_top : (ℝ ∙ w) ≠ ⊤ := fun htop ↦ by
    have h1 : Module.finrank ℝ (ℝ ∙ w) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({w} : Set (EuclideanSpace ℝ (Fin d)))
    rw [htop, finrank_top, hpos_d] at h1; omega
  filter_upwards [ae_norm_eq_one_of_hasLaw_uniformSphere hv₀_meas hv₀_law,
    ae_not_mem_submodule_of_hasLaw_uniformSphere hv₀_meas hv₀_law hspan_ne_top] with ω hnorm hnot_w
  rw [algV_zero]; let p := orthProjCompl w (v₀ ω); let q := ⟪v₀ ω, w⟫_ℝ • w
  have hv_eq : v₀ ω = p + q := by simp [p, q, orthProjCompl_apply]
  have hq_sq : ‖A q‖ ^ 2 = secondSingularValue A ^ 2 * ‖q‖ ^ 2 := by
    simp only [q, map_smul, norm_smul, Real.norm_eq_abs, hAw_eq, hw_norm, mul_one, mul_pow,
      sq_abs]; ring
  exact mem_superlevelSetB_of_orthogonal_split hd1 hne hnorm hv_eq
    (hlead_eq ▸ orthProjCompl_mem_orthogonal hw_norm _)
    (fun hp0 ↦ hnot_w (by
      rw [hv_eq, hp0, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)))
    (horth_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)) hq_sq

private theorem ae_mem_superlevelSetB_zero_of_other_mult_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hd : 2 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hne : leadingSingularSpace A ≠ ⊤) {μ : ℝ} (hμ_top : μ ≠ ‖A‖ ^ 2)
    (hdim_eq : Module.finrank ℝ (Module.End.eigenspace (gramOp A).toLinearMap μ) = d - 1)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hv₀_meas : Measurable v₀)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    ∀ᵐ ω ∂P, algV A v₀ y 0 ω ∈ superlevelSetB A := by
  have hd1 : 1 ≤ d := by omega
  have hpos_d : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let Eμ := Module.End.eigenspace (gramOp A).toLinearMap μ
  have hdim_Eμ : Module.finrank ℝ Eμ = d - 1 := hdim_eq
  have hEμ_ne_top : Eμ ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top, hpos_d] at hdim_Eμ; omega
  have hlead_le : leadingSingularSpace A ≤ Eμᗮ := fun u hu ↦
    (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ by
      rw [mem_leadingSingularSpace_iff] at hu
      have hw' : gramOp A w = μ • w := Module.End.mem_eigenspace_iff.mp hw
      have hsym : ⟪gramOp A u, w⟫_ℝ = ⟪u, gramOp A w⟫_ℝ := isSymmetric_gramOp A u w
      rw [gramOp_apply, hu, hw', real_inner_smul_left, real_inner_smul_right] at hsym
      rw [real_inner_comm]
      exact (mul_eq_zero.mp (by linarith : (‖A‖ ^ 2 - μ) * ⟪u, w⟫_ℝ = 0)).resolve_left
        (sub_ne_zero.mpr (Ne.symm hμ_top))
  have hfin_orth : Module.finrank ℝ Eμᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal Eμ; rw [hdim_Eμ, hpos_d] at hsum; omega
  have hlead_pos : 1 ≤ Module.finrank ℝ (leadingSingularSpace A) :=
    Submodule.one_le_finrank_iff.mpr (leadingSingularSpace_ne_bot hd1 A)
  have hlead_le_fin := Submodule.finrank_mono hlead_le
  have hmult : Module.finrank ℝ (leadingSingularSpace A) = 1 := by omega
  have horth_lead : (leadingSingularSpace A)ᗮ = Eμ := by
    rw [Submodule.eq_of_le_of_finrank_eq hlead_le (by omega), Submodule.orthogonal_orthogonal]
  have hμ_eq_sig : μ = secondSingularValue A ^ 2 := by
    let i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) := ⟨0, by rw [hpos_d]; omega⟩
    let i₁ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) := ⟨1, by rw [hpos_d]; omega⟩
    let b₀ := A.toLinearMap.rightSingularBasis i₀; let b₁ := A.toLinearMap.rightSingularBasis i₁
    have hb₀_lead : b₀ ∈ leadingSingularSpace A := by
      rw [mem_leadingSingularSpace_iff]
      have h := A.toLinearMap.adjoint_comp_self_rightSingularBasis i₀
      change A.adjoint (A b₀) = (A.toLinearMap.singularValues 0 ^ 2) • b₀ at h
      rwa [← firstSingularValue_def, firstSingularValue_eq_opNorm] at h
    have hspan_b₀ : leadingSingularSpace A = ℝ ∙ b₀ :=
      (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hb₀_lead)
        (by rw [finrank_span_singleton (norm_ne_zero_iff.mp (by
          rw [A.toLinearMap.rightSingularBasis.norm_eq_one]; exact one_ne_zero)), hmult])).symm
    have hb₁_Eμ : b₁ ∈ Eμ := horth_lead ▸ hspan_b₀.symm ▸
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        (A.toLinearMap.rightSingularBasis.orthonormal.2 (by simp [i₀, i₁, Fin.ext_iff])))
    have hquad : μ = ‖A b₁‖ ^ 2 := by
      have hin : ⟪b₁, (gramOp A).toLinearMap b₁⟫_ℝ = μ := by
        rw [Module.End.mem_eigenspace_iff.mp hb₁_Eμ, real_inner_smul_right,
          real_inner_self_eq_norm_sq, A.toLinearMap.rightSingularBasis.norm_eq_one i₁,
          one_pow, mul_one]
      change ⟪b₁, gramOp A b₁⟫_ℝ = μ at hin; exact (inner_gramOp_self A b₁ ▸ hin).symm
    have hAb₁ : ‖A b₁‖ = A.toLinearMap.singularValues 1 :=
      A.toLinearMap.norm_apply_rightSingularBasis i₁
    rw [hquad, hAb₁, secondSingularValue_def, hmult]
  filter_upwards [ae_norm_eq_one_of_hasLaw_uniformSphere hv₀_meas hv₀_law,
    ae_not_mem_submodule_of_hasLaw_uniformSphere hv₀_meas hv₀_law hEμ_ne_top] with ω hnorm hnot_Eμ
  rw [algV_zero]; let p := (leadingSingularSpace A).starProjection (v₀ ω); let q := v₀ ω - p
  have hq_orth : q ∈ (leadingSingularSpace A)ᗮ :=
    (leadingSingularSpace A).sub_starProjection_mem_orthogonal (v₀ ω)
  have hq_Eμ : q ∈ Eμ := horth_lead ▸ hq_orth
  have hq_sq : ‖A q‖ ^ 2 = secondSingularValue A ^ 2 * ‖q‖ ^ 2 := by
    rw [← hμ_eq_sig, ← inner_gramOp_self]
    change ⟪q, (gramOp A).toLinearMap q⟫_ℝ = μ * ‖q‖ ^ 2
    rw [Module.End.mem_eigenspace_iff.mp hq_Eμ, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact mem_superlevelSetB_of_orthogonal_split hd1 hne hnorm (by dsimp only [q]; abel)
    ((leadingSingularSpace A).starProjection_apply_mem _)
    (fun hp0 ↦ hnot_Eμ (by
      have hqv : q = v₀ ω := by dsimp only [q, p]; rw [hp0, sub_zero]
      exact hqv ▸ hq_Eμ))
    hq_orth hq_sq

/-- When `leadingSingularSpace A ≠ ⊤` and `¬ NoHighMultSingularValue A`, uniform spherical
initialization almost surely places $v^0$ directly inside `superlevelSetB A`. -/
theorem ae_mem_superlevelSetB_zero_of_multiplicity_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hd : 2 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hne : leadingSingularSpace A ≠ ⊤) (hnot : ¬ NoHighMultSingularValue A)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hv₀_meas : Measurable v₀)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    ∀ᵐ ω ∂P, algV A v₀ y 0 ω ∈ superlevelSetB A := by
  have hd1 : 1 ≤ d := by omega
  have hpos_d : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [noHighMultSingularValue_def] at hnot; push Not at hnot
  obtain ⟨μ, -, hdim_ge⟩ := hnot
  let Eμ := Module.End.eigenspace (gramOp A).toLinearMap μ
  have hdim_lt : Module.finrank ℝ Eμ < d := by
    by_contra hge
    have hle : Module.finrank ℝ Eμ ≤ d := by simpa [hpos_d] using Submodule.finrank_le Eμ
    exact eigenspace_eq_top_absurd hd1 hne (μ := μ)
      (Submodule.eq_top_of_finrank_eq (by rw [hpos_d]; exact Nat.le_antisymm hle (not_lt.mp hge)))
  have hdim_eq : Module.finrank ℝ Eμ = d - 1 := by
    have : d ≤ Module.finrank ℝ Eμ + 1 := hdim_ge; omega
  by_cases hμ_top : μ = ‖A‖ ^ 2
  · have hmult : Module.finrank ℝ (leadingSingularSpace A) = d - 1 := by
      rwa [leadingSingularSpace_def, ← hμ_top]
    exact ae_mem_superlevelSetB_zero_of_leading_mult_sub_one hd hne hmult y hv₀_meas hv₀_law
  · exact ae_mem_superlevelSetB_zero_of_other_mult_sub_one hd hne hμ_top hdim_eq y hv₀_meas hv₀_law

/-- Under uniform spherical initialization when `leadingSingularSpace A ≠ ⊤` and
`¬ NoHighMultSingularValue A`, `algV A v₀ y 1 ω ∈ superlevelSetB A` almost surely. -/
theorem ae_mem_superlevelSetB_one_of_multiplicity_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hd : 2 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hne : leadingSingularSpace A ≠ ⊤) (hnot : ¬ NoHighMultSingularValue A)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hv₀_meas : Measurable v₀)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    ∀ᵐ ω ∂P, algV A v₀ y 1 ω ∈ superlevelSetB A := by
  filter_upwards [ae_mem_superlevelSetB_zero_of_multiplicity_sub_one hd hne hnot y hv₀_meas hv₀_law,
    ae_norm_eq_one_of_hasLaw_uniformSphere hv₀_meas hv₀_law] with ω hmem hnorm
  have hmono : ‖A (algV A v₀ y 0 ω)‖ ^ 2 ≤ ‖A (algV A v₀ y 1 ω)‖ ^ 2 :=
    monotone_norm_sq_apply_algV A v₀ y ω (Nat.le_succ 0)
  rw [mem_superlevelSetB_iff] at hmem ⊢
  refine ⟨by rw [algV_succ, algV_zero]; exact norm_gaussUpdate hnorm (y 0 ω),
    hmem.2.trans_le hmono⟩

/-- Unconditional almost-sure convergence: for every dimension $d \ge 1$ and every bounded linear
operator $A : \mathbb{R}^d \to \mathbb{R}^m$, uniform spherical initialization yields
$\|A v^k\| \to \|A\|$ almost surely without multiplicity restrictions. -/
theorem ae_tendsto_norm_apply_algV_of_hasLaw_uniformSphere {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖A (algV A v₀ y k ω)‖) atTop (𝓝 ‖A‖) := by
  by_cases htop : leadingSingularSpace A = ⊤
  · filter_upwards [ae_norm_eq_one_of_hasLaw_uniformSphere hv₀_meas hv₀_law] with ω hω
    refine tendsto_const_nhds.congr fun k ↦ ((norm_apply_eq_opNorm_iff_mem_leadingSingularSpace
      (norm_algV_of_init hω k)).mpr (htop ▸ Submodule.mem_top)).symm
  · have hd2 : 2 ≤ d := by
      rcases (by omega : d = 1 ∨ 2 ≤ d) with rfl | hd2
      · exfalso; obtain ⟨u, hu1, hu_lead⟩ := exists_unit_mem_leadingSingularSpace (le_refl 1) A
        have htop1 : (ℝ ∙ u) = ⊤ := Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hu1]; exact one_ne_zero)),
            finrank_euclideanSpace_fin])
        exact htop (eq_top_iff.mpr fun w _ ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
            (htop1.symm ▸ Submodule.mem_top : w ∈ ℝ ∙ u)
          exact (leadingSingularSpace A).smul_mem c hu_lead)
      · exact hd2
    obtain ⟨v₀', hv₀'_norm, hv₀'_meas, hv₀'_indep, hv₀'_ae_eq, hv₀'_law⟩ :=
      exists_unitSphere_proj hd hv₀_meas hv₀_indep hv₀_law
    have hconv' : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖A (algV A v₀' y k ω)‖) atTop (𝓝 ‖A‖) := by
      by_cases hA : NoHighMultSingularValue A
      · exact ae_tendsto_norm_apply_algV_of_noHighMult hd A hA hv₀'_norm hv₀'_meas hy_meas hy_indep
          hv₀'_indep hy_law (ae_not_isRightSingularVector_of_hasLaw_uniformSphere hd2 htop hv₀'_law)
      · filter_upwards [ae_mem_superlevelSetB_zero_of_multiplicity_sub_one hd2 htop hA y hv₀'_meas
          hv₀'_law, ae_tendsto_norm_apply_algV_of_mem_superlevelSetB hd A hv₀'_norm hv₀'_meas
          hy_meas hy_indep hv₀'_indep hy_law] with ω h0 hconv using hconv ⟨0, h0⟩
    filter_upwards [hv₀'_ae_eq, hconv'] with ω heq hω
    exact hω.congr fun k ↦ by rw [algV_congr_of_init_eq heq k]

end DropMultiplicityAssumption

/-! ### Iterate convergence for simple leading singular value -/

section VectorConvergence

/-- Deterministic iterate convergence: when $\dim(\mathrm{leadingSingularSpace}\, A) = 1$, every
unit-norm trajectory satisfying $\|A v^k\| \to \|A\|$ converges to a unit leading right singular
vector $v^* \in \mathrm{leadingSingularSpace}\, A$. -/
theorem tendsto_algV_of_tendsto_norm_of_finrank_one (hd : 1 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hmult : Module.finrank ℝ (leadingSingularSpace A) = 1)
    {Ω : Type*} {v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω}
    (hv_norm : ∀ k, ‖algV A v₀ y k ω‖ = 1)
    (hnorm : Tendsto (fun k ↦ ‖A (algV A v₀ y k ω)‖) atTop (𝓝 ‖A‖)) :
    ∃ v_star ∈ leadingSingularSpace A, ‖v_star‖ = 1 ∧
      Tendsto (fun k ↦ algV A v₀ y k ω) atTop (𝓝 v_star) := by
  obtain ⟨v₁, hv₁_norm, hv₁_mem⟩ := exists_unit_mem_leadingSingularSpace hd A
  have hv₁_ne : v₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₁_norm]; exact one_ne_zero)
  have hlead_span : leadingSingularSpace A = ℝ ∙ v₁ :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₁_mem)
      (by rw [finrank_span_singleton hv₁_ne, hmult])).symm
  let c : ℕ → ℝ := fun k ↦ ⟪algV A v₀ y k ω, v₁⟫_ℝ
  let w : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ orthProjCompl v₁ (algV A v₀ y k ω)
  have hdecomp : ∀ k, algV A v₀ y k ω = c k • v₁ + w k := fun k ↦ by
    simp [c, w, orthProjCompl_apply]
  have hw_orth : ∀ k, w k ∈ (leadingSingularSpace A)ᗮ := fun k ↦
    hlead_span ▸ orthProjCompl_mem_orthogonal hv₁_norm (algV A v₀ y k ω)
  have hv₁w : ∀ k, ⟪v₁, w k⟫_ℝ = 0 := fun k ↦ inner_orthProjCompl_left hv₁_norm _
  have hpyth : ∀ k, c k ^ 2 + ‖w k‖ ^ 2 = 1 := fun k ↦ by
    have h1 : ‖c k • v₁ + w k‖ ^ 2 = 1 := by rw [← hdecomp k, hv_norm k, one_pow]
    rwa [norm_add_sq_real, real_inner_smul_left, hv₁w k, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, hv₁_norm, mul_one, sq_abs] at h1
  have hc_sq_tend : Tendsto (fun k ↦ c k ^ 2) atTop (𝓝 (1 : ℝ)) := by
    rcases (by omega : d = 1 ∨ 2 ≤ d) with rfl | _
    · have htop : (ℝ ∙ v₁) = ⊤ := Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_singleton hv₁_ne, finrank_euclideanSpace_fin])
      have hw0 : ∀ k, w k = 0 := fun k ↦ inner_self_eq_zero.mp
        ((Submodule.mem_orthogonal _ _).mp (htop ▸ hlead_span ▸ hw_orth k) (w k) Submodule.mem_top)
      exact tendsto_const_nhds.congr fun k ↦ by
        have h := hpyth k; rw [hw0 k, norm_zero, zero_pow two_ne_zero, add_zero] at h; exact h.symm
    · have hne : leadingSingularSpace A ≠ ⊤ := fun htop ↦ by
        rw [htop, finrank_top, finrank_euclideanSpace_fin] at hmult; omega
      have hgap_pos : 0 < ‖A‖ ^ 2 - secondSingularValue A ^ 2 := sub_pos.mpr (pow_lt_pow_left₀
        (secondSingularValue_lt_opNorm hd hne) (secondSingularValue_nonneg A) two_ne_zero)
      have hupper : ∀ k, ‖A (algV A v₀ y k ω)‖ ^ 2 ≤
          ‖A‖ ^ 2 * c k ^ 2 + secondSingularValue A ^ 2 * (1 - c k ^ 2) := fun k ↦ by
        have hAw : ‖A (w k)‖ ^ 2 ≤ secondSingularValue A ^ 2 * (1 - c k ^ 2) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _)
            (norm_apply_le_secondSingularValue_mul_norm (hw_orth k)) 2
          rwa [mul_pow, show ‖w k‖ ^ 2 = 1 - c k ^ 2 by linarith [hpyth k]] at h1
        have hAvw : ⟪A (c k • v₁), A (w k)⟫_ℝ = 0 := by
          rw [map_smul, real_inner_smul_left, ← inner_gramOp_left, gramOp_apply,
            (mem_leadingSingularSpace_iff A v₁).mp hv₁_mem, real_inner_smul_left, hv₁w k,
            mul_zero, mul_zero]
        have hAv₁ : ‖A (c k • v₁)‖ ^ 2 = ‖A‖ ^ 2 * c k ^ 2 := by
          rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            (norm_apply_eq_opNorm_iff_mem_leadingSingularSpace hv₁_norm).mpr hv₁_mem, mul_comm]
        rw [hdecomp k, map_add, norm_add_sq_real, hAv₁, hAvw]; linarith
      have hdiff_tend : Tendsto
          (fun k ↦ (‖A‖ ^ 2 - ‖A (algV A v₀ y k ω)‖ ^ 2) / (‖A‖ ^ 2 - secondSingularValue A ^ 2))
          atTop (𝓝 0) := by
        have hnum : Tendsto (fun k ↦ ‖A‖ ^ 2 - ‖A (algV A v₀ y k ω)‖ ^ 2) atTop (𝓝 0) := by
          convert (tendsto_const_nhds (x := ‖A‖ ^ 2)).sub (hnorm.pow 2); ring
        simpa using hnum.div_const (‖A‖ ^ 2 - secondSingularValue A ^ 2)
      have hzero : Tendsto (fun k ↦ 1 - c k ^ 2) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_tend
          (fun k ↦ by linarith [hpyth k, sq_nonneg ‖w k‖])
          (fun k ↦ (le_div_iff₀ hgap_pos).mpr (by linarith [hupper k]))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  have hw_tend : Tendsto w atTop (𝓝 0) := by
    have hw_sq : Tendsto (fun k ↦ ‖w k‖ ^ 2) atTop (𝓝 0) := by
      rw [show (fun k ↦ ‖w k‖ ^ 2) = fun k ↦ 1 - c k ^ 2 from funext fun k ↦ by linarith [hpyth k]]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hc_sq_tend
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp hw_sq)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hc_sq_tend (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)))
  have hsame_sign : ∀ k, K ≤ k → 0 < c (k + 1) * c k := fun k hk ↦ by
    have hc1 : (3 / 4 : ℝ) < c (k + 1) ^ 2 := hK (k + 1) (by omega)
    have hc0 : (3 / 4 : ℝ) < c k ^ 2 := hK k hk
    have hw1 : ‖w (k + 1)‖ < 1 / 2 := by
      have : ‖w (k + 1)‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith [hpyth (k + 1)]
      nlinarith [norm_nonneg (w (k + 1))]
    have hw0 : ‖w k‖ < 1 / 2 := by
      have : ‖w k‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith [hpyth k]
      nlinarith [norm_nonneg (w k)]
    have hwk1 : ⟪w (k + 1), v₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv₁w (k + 1)
    have hinner_eq : ⟪algV A v₀ y (k + 1) ω, algV A v₀ y k ω⟫_ℝ =
        c (k + 1) * c k + ⟪w (k + 1), w k⟫_ℝ := by
      rw [hdecomp (k + 1), hdecomp k]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hv₁_norm, one_pow, mul_one, hv₁w, hwk1, mul_zero, add_zero,
        zero_add]; ring
    have hww_lt : ⟪w (k + 1), w k⟫_ℝ < 1 / 4 := by
      have h1 := mul_lt_mul' hw1.le hw0 (norm_nonneg _) (by norm_num : (0 : ℝ) < 1 / 2)
      linarith [(le_abs_self _).trans (abs_real_inner_le_norm (w (k + 1)) (w k))]
    have hinner_pos : 0 < ⟪algV A v₀ y (k + 1) ω, algV A v₀ y k ω⟫_ℝ := by
      rw [algV_succ]; exact inner_gaussUpdate_self_pos (hv_norm k) (y k ω)
    by_contra hle0; have hprod_le : c (k + 1) * c k ≤ 0 := not_lt.mp hle0
    have hprod_sq : (3 / 4 : ℝ) ^ 2 < (c (k + 1) * c k) ^ 2 := by
      rw [mul_pow, sq]; exact mul_lt_mul' hc1.le hc0 (by positivity) (by positivity)
    have hprod_neg : c (k + 1) * c k < -(3 / 4 : ℝ) := by nlinarith
    linarith
  have habs_tend : Tendsto (fun k ↦ |c k|) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto 1).comp hc_sq_tend
  let s : ℝ := if 0 < c K then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_K : 0 < s * c K := by
    have hcK2 : (3 / 4 : ℝ) < c K ^ 2 := hK K le_rfl
    dsimp only [s]; split_ifs with h
    · linarith
    · have hcK_neg : c K < 0 :=
        lt_of_le_of_ne (not_lt.mp h) fun h0 ↦ by rw [h0] at hcK2; norm_num at hcK2
      linarith
  have hs_pos : ∀ j, 0 < s * c (K + j) := fun j ↦ by
    induction j with
    | zero => simpa using hs_K
    | succ j ih =>
        have h2 : 0 < (s * c (K + j + 1)) * (s * c (K + j)) := by
          calc 0 < c (K + j + 1) * c (K + j) := hsame_sign (K + j) (by omega)
            _ = s ^ 2 * (c (K + j + 1) * c (K + j)) := by rw [hs_sq, one_mul]
            _ = (s * c (K + j + 1)) * (s * c (K + j)) := by ring
        exact pos_of_mul_pos_left h2 ih.le
  have hc_tend : Tendsto c atTop (𝓝 s) := by
    refine (by simpa using habs_tend.const_mul s :
      Tendsto (fun k ↦ s * |c k|) atTop (𝓝 s)).congr' ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    calc s * |c (K + j)| = s * (|s| * |c (K + j)|) := by rw [hs_abs, one_mul]
      _ = s * |s * c (K + j)| := by rw [abs_mul]
      _ = s * (s * c (K + j)) := by rw [abs_of_pos (hs_pos j)]
      _ = c (K + j) := by rw [← mul_assoc, ← sq, hs_sq, one_mul]
  refine ⟨s • v₁, (leadingSingularSpace A).smul_mem s hv₁_mem,
    by rw [norm_smul, Real.norm_eq_abs, hs_abs, hv₁_norm, mul_one], ?_⟩
  have ht : Tendsto (fun k ↦ c k • v₁ + w k) atTop (𝓝 (s • v₁)) := by
    simpa using (hc_tend.smul tendsto_const_nhds).add hw_tend
  exact ht.congr fun k ↦ (hdecomp k).symm

/-- Under `NoHighMultSingularValue A`, when $\dim(\mathrm{leadingSingularSpace}\, A) = 1$, the
iterates $v^k$ converge almost surely to a unit leading right singular vector. -/
theorem ae_tendsto_algV_of_noHighMult {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hmult : Module.finrank ℝ (leadingSingularSpace A) = 1) (hA : NoHighMultSingularValue A)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_ns : ∀ᵐ ω ∂P, ¬ IsRightSingularVector A (v₀ ω)) :
    ∀ᵐ ω ∂P, ∃ v_star ∈ leadingSingularSpace A, ‖v_star‖ = 1 ∧
      Tendsto (fun k ↦ algV A v₀ y k ω) atTop (𝓝 v_star) := by
  filter_upwards [ae_tendsto_norm_apply_algV_of_noHighMult hd A hA hv₀ hv₀_meas hy_meas hy_indep
    hv₀_indep hy_law hv₀_ns] with ω hω
  exact tendsto_algV_of_tendsto_norm_of_finrank_one hd hmult (fun k ↦ norm_algV hv₀ k ω) hω

/-- Without any multiplicity assumption, when $\dim(\mathrm{leadingSingularSpace}\, A) = 1$ and
$v^0$ is uniformly distributed on the unit sphere, $v^k$ converges almost surely to a unit leading
right singular vector. -/
theorem ae_tendsto_algV_of_hasLaw_uniformSphere {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hmult : Module.finrank ℝ (leadingSingularSpace A) = 1)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    ∀ᵐ ω ∂P, ∃ v_star ∈ leadingSingularSpace A, ‖v_star‖ = 1 ∧
      Tendsto (fun k ↦ algV A v₀ y k ω) atTop (𝓝 v_star) := by
  filter_upwards [ae_norm_eq_one_of_hasLaw_uniformSphere hv₀_meas hv₀_law,
    ae_tendsto_norm_apply_algV_of_hasLaw_uniformSphere hd A hv₀_meas hy_meas hy_indep hv₀_indep
      hy_law hv₀_law] with ω hnorm hω
  exact tendsto_algV_of_tendsto_norm_of_finrank_one hd hmult (norm_algV_of_init hnorm) hω

end VectorConvergence

end Papers.arxiv_2410_08297
end
