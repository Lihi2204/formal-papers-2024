module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Héctor A. Chang-Lara, "A Visual Approach to
   the Regularity Theory for Fully Nonlinear Elliptic Equations", arXiv:2401.14638 (v2),
   https://arxiv.org/abs/2401.14638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Papers.arxiv_2401_14638.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.RadialPrimitive
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Section 2 (Part 1): Mean Value Property for the Laplacian

This module formalizes Lemma 2.5 (`thm:mvf`: `mean_value_property`, `mean_value_property_ball`,
`mean_value_property_ennreal`, `mean_value_property_ball_ennreal`) and scaling helpers of
Section 2 of Héctor A. Chang-Lara, *A Visual Approach to the Regularity Theory for Fully
Nonlinear Elliptic Equations* (`arXiv:2401.14638v2`), proved under standard Lean axioms:

- `mean_value_property` and `mean_value_property_ball` (Lemma 2.5, `thm:mvf`): quantitative
  super-mean-value inequality for `C²` functions with `(Δ u)_+ ∈ L^p` (`p ≥ 1`, `p > n / 2`),
  proved via radial Green's identity and the monotone du Bois–Reymond lemma.
- `mean_value_property_ennreal` and `mean_value_property_ball_ennreal` (Lemma 2.5, `thm:mvf`):
  `ℝ≥0∞` extensions covering `p ∈ [1, ∞] ∩ (n / 2, ∞]`, including `p = ⊤`.

The downstream weak Harnack, diminish of oscillation, and interior Hölder estimates for the
Laplacian are formalized in `Papers.«arxiv-2401.14638».Laplacian`.
-/

public section

namespace Papers.arxiv_2401_14638

open scoped ENNReal NNReal Topology ContDiff Distributions Pointwise
open MeasureTheory Metric Set Filter Topology InnerProductSpace Laplacian TopologicalSpace

/-! ### Private Auxiliary Lemmas: Affine Scaling, Laplacian Identities, and Radial Estimates -/

section Helpers

variable {n : ℕ}

private lemma nontrivial_euclidean [NeZero n] : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.pos_of_ne_zero (NeZero.ne n)
  exact Module.nontrivial_of_finrank_pos hpos

/-- Laplacian under affine rescaling `z ↦ u (r • z + x₀)`. -/
theorem laplacian_comp_affine (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Δ (fun z => u (r • z + x₀)) = fun z => r ^ 2 * Δ u (r • z + x₀) := by
  have h1 : Δ (fun y => u (y + x₀)) = fun y => Δ u (y + x₀) :=
    TauCeti.laplacian_comp_add_right u x₀
  have h2 := TauCeti.laplacian_comp_smul_right r (fun y => u (y + x₀))
  simpa [h1, smul_eq_mul] using h2

/-- Subtracting a constant does not change the Laplacian. -/
theorem laplacian_sub_const (u : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    Δ (fun x => u x - c) = Δ u := by
  funext x
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL]
  congr 1
  have h1 : fderiv ℝ (fun y => u y - c) = fderiv ℝ u := by
    funext y
    exact fderiv_sub_const c
  rw [h1]

/-- Negating and shifting by a constant negates the Laplacian. -/
theorem laplacian_const_sub (u : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    Δ (fun x => c - u x) = fun x => -(Δ u x) := by
  funext x
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, ← map_neg]
  congr 1
  have h1 : fderiv ℝ (fun y => c - u y) = fun y => -(fderiv ℝ u y) := by
    funext y
    exact fderiv_const_sub c
  rw [h1]
  exact fderiv_neg

/-- Scalar multiplication scales the Laplacian linearly. -/
theorem laplacian_const_mul (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    Δ (fun x => c * u x) = fun x => c * Δ u x := by
  funext x
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, ← smul_eq_mul, ← map_smul]
  congr 1
  have h1 : fderiv ℝ (fun y => c * u y) = c • fderiv ℝ u := by
    simpa [Pi.smul_def, smul_eq_mul] using (fderiv_const_smul_field (𝕜 := ℝ) (f := u) c)
  rw [h1, fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ u) c, Pi.smul_apply]

private lemma smul_ball_zero_one {r : ℝ} (hr : 0 < r) :
    r • ball (0 : EuclideanSpace ℝ (Fin n)) 1 = ball 0 r := by
  ext y
  simp only [Set.mem_smul_set, mem_ball_zero_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  · intro hy
    refine ⟨r⁻¹ • y, ?_, by simp [smul_smul, hr.ne']⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    calc r⁻¹ * ‖y‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hy (inv_pos.2 hr)
      _ = 1 := inv_mul_cancel₀ hr.ne'

private lemma volume_ball_eq_rpow_mul (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume (ball x₀ r) =
      ENNReal.ofReal (r ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [Measure.addHaar_ball_center, ← smul_ball_zero_one hr,
    Measure.addHaar_smul_of_nonneg volume hr.le, finrank_euclideanSpace_fin]

/-- Real volume of a ball scales as `r ^ n` times unit-ball volume. -/
theorem volume_real_ball_eq_pow_mul (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x₀ r) = r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [measureReal_def, volume_ball_eq_rpow_mul x₀ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le n), measureReal_def]

private lemma measurePreserving_affine (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun z : EuclideanSpace ℝ (Fin n) => r • z + x₀)
      volume (ENNReal.ofReal ((r ^ n)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin n) => r • z + x₀) := by fun_prop
  refine ⟨hmeas, ?_⟩
  have hcomp : (fun z : EuclideanSpace ℝ (Fin n) => r • z + x₀) =
      (fun y => y + x₀) ∘ (fun z => r • z) := rfl
  have hm1 : Measurable (fun y : EuclideanSpace ℝ (Fin n) => y + x₀) := by fun_prop
  have hm2 : Measurable (fun z : EuclideanSpace ℝ (Fin n) => r • z) := by fun_prop
  rw [hcomp, ← Measure.map_map hm1 hm2, Measure.map_addHaar_smul volume hr.ne',
    finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos hr n)), Measure.map_smul]
  · congr 1
    exact (measurePreserving_add_right volume x₀).map_eq
  · exact hm1.aemeasurable

private lemma measurePreserving_affine_ball (x₀ : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) (s : ℝ) :
    MeasurePreserving (fun z : EuclideanSpace ℝ (Fin n) => r • z + x₀)
      (volume.restrict (ball 0 s))
      (ENNReal.ofReal ((r ^ n)⁻¹) •
        (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball x₀ (r * s))) := by
  have hpre : (fun z : EuclideanSpace ℝ (Fin n) => r • z + x₀) ⁻¹' ball x₀ (r * s) =
      ball 0 s := by
    ext z
    simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero,
      norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_mul_iff_right₀ hr
  have hmp := measurePreserving_affine x₀ hr
  have hres := hmp.restrict_preimage (s := ball x₀ (r * s)) measurableSet_ball
  rw [hpre, Measure.restrict_smul] at hres
  exact hres

private lemma measurableEmbedding_affine (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    MeasurableEmbedding (fun z : EuclideanSpace ℝ (Fin n) => r • z + x₀) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addRight x₀)
  exact e.measurableEmbedding

/-- Change of variables for `eLpNorm` under affine ball rescaling. -/
theorem eLpNorm_comp_affine_ball {p : ℝ} (hp : 0 < p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) (s : ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (ball x₀ (r * s)))) :
    eLpNorm (fun z => f (r • z + x₀)) (ENNReal.ofReal p) (volume.restrict (ball 0 s)) =
      ENNReal.ofReal (r ^ (-(n : ℝ) / p)) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ (r * s))) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmp := measurePreserving_affine_ball x₀ hr s
  have hf_smul : AEStronglyMeasurable f
      (ENNReal.ofReal ((r ^ n)⁻¹) • volume.restrict (ball x₀ (r * s))) :=
    hf.mono_ac (Measure.smul_absolutelyContinuous)
  have hcomp := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p) hf_smul hmp
  change eLpNorm (f ∘ fun z => r • z + x₀) _ _ = _
  rw [hcomp, eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hptop, smul_eq_mul]
  congr 1
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hp.le,
    ENNReal.ofReal_rpow_of_pos (inv_pos.2 (pow_pos hr n))]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_mul hr.le]
  congr 1
  ring

private lemma integrableOn_comp_affine_ball {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (s : ℝ)
    (hu : IntegrableOn u (ball x₀ (r * s)) volume) :
    IntegrableOn (fun z => u (r • z + x₀)) (ball 0 s) volume := by
  have hmp := measurePreserving_affine_ball x₀ hr s
  have hc : ENNReal.ofReal ((r ^ n)⁻¹) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hu' : Integrable u
      (ENNReal.ofReal ((r ^ n)⁻¹) • volume.restrict (ball x₀ (r * s))) :=
    hu.smul_measure hc
  exact hmp.integrable_comp_of_integrable hu'

private lemma setAverage_comp_affine_ball (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ⨍ z in ball 0 1, u (r • z + x₀) ∂volume = ⨍ x in ball x₀ r, u x ∂volume := by
  have hmp := measurePreserving_affine_ball x₀ hr 1
  rw [mul_one] at hmp
  have hint : ∫ z in ball 0 1, u (r • z + x₀) ∂volume =
      (r ^ n)⁻¹ * ∫ x in ball x₀ r, u x ∂volume := by
    rw [hmp.integral_comp (measurableEmbedding_affine x₀ hr) u, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg hr.le n)), smul_eq_mul]
  rw [setAverage_eq, setAverage_eq, hint, volume_real_ball_eq_pow_mul x₀ hr,
    smul_eq_mul, smul_eq_mul]
  have hpos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.measureReal_ball_pos volume 0 zero_lt_one
  have hrn : r ^ n ≠ 0 := (pow_pos hr n).ne'
  field_simp [hpos.ne', hrn]

/-- Key radial distributional derivative identity for `C²` functions on `ball 0 R`:
for every nonnegative smooth test function `ψ` supported in `(0, R)`, we construct
a continuous radial `χ` supported in `ball 0 R` with `-χ x = 2 ∫_{‖x‖}^R r^(1-n) ψ r dr` and
`2 ∫ ψ' Φ = ∫ χ Δu`. -/
private lemma radial_test_fn_laplacian [NeZero n]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {R : ℝ}
    (hu : ContDiffOn ℝ 2 u (ball 0 R)) (hR : 0 < R)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo 0 R)
    (hψn : ∀ s, 0 ≤ ψ s) :
    ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous χ ∧
      (∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) R, χ x = 0) ∧
      (∀ x, χ x ≤ 0) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, x ≠ 0 →
        -χ x = 2 * ∫ r in Ioo ‖x‖ R, r ^ (1 - (n : ℝ)) * ψ r) ∧
      ∫ x, χ x * Δ u x ∂volume =
        2 * ∫ s, deriv ψ s *
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            u (s • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclidean
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  obtain ⟨R', hR'0, hR'R, ρ, hρ, hρ0, hρn, hψρ⟩ :=
    TauCeti.exists_contDiff_eq_pow_mul_deriv n hR hψ hψs
  have hσ : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.1 hρ).2
  set Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 R, isOpen_ball⟩
  have hχ_supp : tsupport (fun x : EuclideanSpace ℝ (Fin n) => ρ (‖x‖ ^ 2)) ⊆
      closedBall 0 R' := by
    refine (closure_mono fun x hx => ?_).trans closure_ball_subset_closedBall
    rw [mem_ball_zero_iff]
    by_contra h
    exact hx (hρ0 _ (pow_le_pow_left₀ hR'0.le (not_lt.mp h) 2))
  have hχΩ : tsupport (fun x : EuclideanSpace ℝ (Fin n) => ρ (‖x‖ ^ 2)) ⊆ Ω :=
    hχ_supp.trans (closedBall_subset_ball hR'R)
  let χ : 𝓓(Ω, ℝ) := ⟨fun x => ρ (‖x‖ ^ 2), hρ.comp (contDiff_norm_sq ℝ),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hχ_supp, hχΩ⟩
  have hχ : (χ : EuclideanSpace ℝ (Fin n) → ℝ) = fun x => ρ (‖x‖ ^ 2) := rfl
  refine ⟨χ, (hρ.comp (contDiff_norm_sq ℝ)).continuous,
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hχΩ h),
    fun x => hρn hψn _, ?_, ?_⟩
  · intro x hx hx0
    rw [mem_ball_zero_iff] at hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hρR : ρ (R ^ 2) = 0 := hρ0 _ (pow_le_pow_left₀ hR'0.le hR'R.le 2)
    have hderiv : ∀ r ∈ uIcc ‖x‖ R,
        HasDerivAt (fun t : ℝ => ρ (t ^ 2)) (2 * (r ^ (1 - (n : ℝ)) * ψ r)) r := by
      intro r hr
      rw [uIcc_of_le hx.le] at hr
      have hrpos : 0 < r := lt_of_lt_of_le hxn hr.1
      have h1 : HasDerivAt (fun t : ℝ => ρ (t ^ 2))
          (deriv ρ (r ^ 2) * ((2 : ℕ) * r ^ (2 - 1))) r :=
        ((hρ.differentiable (by simp) (r ^ 2)).hasDerivAt).comp r (hasDerivAt_pow 2 r)
      convert h1 using 1
      have hψr : ψ r = r ^ n * deriv ρ (r ^ 2) := hψρ r hrpos
      rw [hψr]
      have hrpow : r ^ (1 - (n : ℝ)) * r ^ n = r := by
        rw [← Real.rpow_natCast r n, ← Real.rpow_add hrpos]
        simp
      calc 2 * (r ^ (1 - (n : ℝ)) * (r ^ n * deriv ρ (r ^ 2)))
          = 2 * ((r ^ (1 - (n : ℝ)) * r ^ n) * deriv ρ (r ^ 2)) := by ring
        _ = 2 * (r * deriv ρ (r ^ 2)) := by rw [hrpow]
        _ = deriv ρ (r ^ 2) * ((2 : ℕ) * r ^ (2 - 1)) := by norm_num; ring
    have hcont : ContinuousOn (fun r : ℝ => 2 * (r ^ (1 - (n : ℝ)) * ψ r)) (uIcc ‖x‖ R) := by
      rw [uIcc_of_le hx.le]
      refine continuousOn_const.mul (ContinuousOn.mul ?_ hψ.continuous.continuousOn)
      exact continuousOn_id.rpow_const fun r hr => Or.inl (lt_of_lt_of_le hxn hr.1).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [hρR, zero_sub] at hftc
    rw [hχ, ← hftc, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]
  · have hΔ : Δ (χ : EuclideanSpace ℝ (Fin n) → ℝ) = fun x =>
        4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) + 2 * (n : ℝ) * deriv ρ (‖x‖ ^ 2) := by
      funext x
      rw [hχ, (hρ.of_le (by simp)).laplacian_comp_norm_sq, hfin]
    have hu' : ContDiffOn ℝ 2 u Ω := hu
    have hgreen := hu'.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) χ
    simp only [smul_eq_mul] at hgreen
    rw [← hgreen]
    have hΔcont : Continuous (Δ (χ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
      ((hρ.comp (contDiff_norm_sq ℝ)).of_le (by simp)).continuous_laplacian
    have hf_cont : Continuous fun x => Δ (χ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x :=
      (hΔcont.continuousOn.mul hu'.continuousOn).continuous_of_tsupport_subset Ω.isOpen
        ((tsupport_mul_subset_left (f := Δ (χ : EuclideanSpace ℝ (Fin n) → ℝ)) (g := u)).trans
          ((TauCeti.tsupport_laplacian_subset _).trans χ.tsupport_subset))
    have hf_supp : HasCompactSupport fun x => Δ (χ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x :=
      (HasCompactSupport.intro χ.hasCompactSupport fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h =>
          hx (TauCeti.tsupport_laplacian_subset _ h)).mul_right
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _
      (hf_cont.integrable_of_hasCompactSupport hf_supp)]
    have hinner : ∀ s ∈ Ioi (0 : ℝ),
        s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) •
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Δ (χ : EuclideanSpace ℝ (Fin n) → ℝ) (s • (θ : EuclideanSpace ℝ (Fin n))) *
              u (s • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere =
        (2 * deriv ψ s) *
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            u (s • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere := by
      intro s hs
      have hspos : 0 < s := hs
      have hnorm : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ = s := fun θ => by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hspos.le]
      simp_rw [hΔ, hnorm, smul_eq_mul]
      rw [MeasureTheory.integral_const_mul, ← mul_assoc, hfin,
        TauCeti.pow_mul_add_eq_two_mul_deriv (NeZero.ne n)
          (hσ.differentiable (by simp) (s ^ 2)) hψρ hspos]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_]
    · simp_rw [mul_assoc]
      rw [MeasureTheory.integral_const_mul]
    · simp [image_eq_zero_of_notMem_tsupport fun h =>
        hs (hψs (tsupport_deriv_subset h)).1]

/-- Hölder bound on a ball `B_r` (`0 < r ≤ 1`):
`∫ x in ball 0 r, g x ≤ (ω_n * r^n)^(1 - 1/p) * ‖g‖_{L^p(B_1)}`. -/
private lemma setIntegral_ball_le_rpow_mul_eLpNorm {p : ℝ}
    (hp1 : 1 ≤ p) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_nonneg : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ g x)
    (hg_lp : MemLp g (ENNReal.ofReal p) (volume.restrict (ball 0 1)))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, g x ∂volume ≤
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1 - 1 / p) *
        r ^ ((n : ℝ) * (1 - 1 / p)) *
        (eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1))).toReal := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1
  have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ ball 0 1 := ball_subset_ball hr1
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r)) :=
    ⟨by simp [measure_ball_lt_top]⟩
  have hg_lp_r : MemLp g (ENNReal.ofReal p) (volume.restrict (ball 0 r)) :=
    hg_lp.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hg_int_r : IntegrableOn g (ball 0 r) volume := by
    have h1 := hg_lp_r.mono_exponent h1p
    exact memLp_one_iff_integrable.1 h1
  have hle_enn : eLpNorm g 1 (volume.restrict (ball 0 r)) ≤
      eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) *
        (volume (ball (0 : EuclideanSpace ℝ (Fin n)) r)) ^ (1 - 1 / p) := by
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (f := g) (μ := volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r)) h1p zero_lt_one
    simp only [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one,
      ENNReal.toReal_ofReal hp0.le] at hcmp
    exact hcmp.trans (mul_le_mul_of_nonneg_right
      (eLpNorm_mono_measure g (Measure.restrict_mono hsub le_rfl)) zero_le)
  have hint_eq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, g x ∂volume =
      (eLpNorm g 1 (volume.restrict (ball 0 r))).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg_lp_r.aestronglyMeasurable]
    have hae : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r),
        ‖g x‖ₑ = ENNReal.ofReal (g x) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.eNorm_eq_ofReal (hg_nonneg x (hsub hx))]
    rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hg_int_r
      (by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact hg_nonneg x (hsub hx)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_ball fun x hx =>
        hg_nonneg x (hsub hx))]
  have hne_top_rhs :
      eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) *
        (volume (ball (0 : EuclideanSpace ℝ (Fin n)) r)) ^ (1 - 1 / p) ≠ ⊤ := by
    refine ENNReal.mul_ne_top hg_lp.eLpNorm_lt_top.ne ?_
    exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (div_le_one_of_le₀ hp1 hp0.le))
      measure_ball_lt_top.ne
  rw [hint_eq]
  have hle_real := ENNReal.toReal_mono hne_top_rhs hle_enn
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, volume_ball_eq_rpow_mul 0 hr0,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr0.le n),
    Real.mul_rpow (pow_nonneg hr0.le n) ENNReal.toReal_nonneg,
    ← Real.rpow_natCast r n, ← Real.rpow_mul hr0.le] at hle_real
  simpa [measureReal_def, mul_comm, mul_left_comm, mul_assoc] using hle_real

/-- Sphere-integral upper bound on `closedBall 0 R` (`0 < R < 1`) from `C²` on `ball 0 1`. -/
private lemma integral_toSphere_le_of_memLp [NeZero n] {p : ℝ}
    (hp1 : 1 ≤ p) (hpn : (n : ℝ) / 2 < p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball 0 1))
    (hΔ : MemLp (fun x => max (Δ u x) 0) (ENNReal.ofReal p) (volume.restrict (ball 0 1)))
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    ∀ s ∈ Icc 0 R,
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        u (s • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ * u 0 +
        ((volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1 - 1 / p) /
          (2 - (n : ℝ) / p)) *
          (eLpNorm (fun x => max (Δ u x) 0) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1))).toReal *
          s ^ (2 - (n : ℝ) / p) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclidean
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hγ : 0 < 2 - (n : ℝ) / p := by
    rw [sub_pos, div_lt_iff₀ hp0]
    linarith [(div_lt_iff₀ (two_pos : (0 : ℝ) < 2)).1 hpn]
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => max (Δ u x) 0
  set vol1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  set G : ℝ := (eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1))).toReal
  set K : ℝ := vol1 ^ (1 - 1 / p) * G
  set γ : ℝ := 2 - (n : ℝ) / p
  set Φ : ℝ → ℝ := fun s =>
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      u (s • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere
  set F : ℝ → ℝ := fun s => (K / γ) * s ^ γ - Φ s
  have huc : ContinuousOn u (closedBall 0 R) :=
    hu.continuousOn.mono (closedBall_subset_ball hR1)
  have hΦc : ContinuousOn Φ (Icc 0 R) := huc.integral_toSphere_smul
  have hFc : ContinuousOn F (Icc 0 R) := by
    refine ContinuousOn.sub ?_ hΦc
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr hγ.le)
  have hΔc : ContinuousOn (Δ u) (closedBall 0 R) :=
    (hu.continuousOn_laplacian isOpen_ball).mono (closedBall_subset_ball hR1)
  have hg_cont : ContinuousOn g (closedBall 0 R) := hΔc.sup continuousOn_const
  have hmono : MonotoneOn F (Ioo 0 R) := by
    refine (hFc.mono Ioo_subset_Icc_self).monotoneOn_of_integral_deriv_mul_nonpos ?_
    intro ψ hψ hψs hψn
    obtain ⟨χ, hχc, hχ0, hχn, hχ_int, hgreen⟩ :=
      radial_test_fn_laplacian (hu.mono (ball_subset_ball hR1.le)) hR0 hψ hψs hψn
    obtain ⟨a, b, ha0, hab, hbR, hψab⟩ :
        ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < R ∧ tsupport ψ ⊆ Ioo a b := by
      have hcomp : IsCompact (tsupport ψ) :=
        isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
      rcases (tsupport ψ).eq_empty_or_nonempty with hemp | hne
      · exact ⟨R / 4, R / 2, by linarith, by linarith, by linarith, by simp [hemp]⟩
      · obtain ⟨xmin, hxmin_mem, hxmin⟩ := hcomp.exists_isMinOn hne continuousOn_id
        obtain ⟨xmax, hxmax_mem, hxmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
        have h1 : 0 < xmin := (hψs hxmin_mem).1
        have h2 : xmax < R := (hψs hxmax_mem).2
        have h12 : xmin ≤ xmax := hxmin hxmax_mem
        refine ⟨xmin / 2, (xmax + R) / 2, by linarith, by linarith, by linarith, ?_⟩
        intro t ht
        have hmin : xmin ≤ t := hxmin ht
        have hmax : t ≤ xmax := hxmax ht
        exact ⟨by linarith, by linarith⟩
    -- Step 1: `2 ∫ deriv ψ (-Φ) ≤ ∫_{B_R} (-χ) g`.
    have hstep1 : 2 * ∫ s, deriv ψ s * (-Φ s) ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, (-χ x) * g x ∂volume := by
      have hneg : 2 * ∫ s, deriv ψ s * (-Φ s) = ∫ x, (-χ x) * Δ u x ∂volume := by
        have h1 : (fun s => deriv ψ s * (-Φ s)) = fun s => -(deriv ψ s * Φ s) := by
          funext s; ring
        have h2 : (fun x => (-χ x) * Δ u x) = fun x => -(χ x * Δ u x) := by
          funext x; ring
        rw [h1, h2, integral_neg, integral_neg, mul_neg, hgreen]
      rw [hneg, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 R)
        (fun x hx => by simp [hχ0 x hx])]
      have hint1 : IntegrableOn (fun x => (-χ x) * Δ u x) (ball 0 R) volume :=
        ((hχc.neg.continuousOn.mul hΔc).integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
      have hint2 : IntegrableOn (fun x => (-χ x) * g x) (ball 0 R) volume :=
        ((hχc.neg.continuousOn.mul hg_cont).integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
      refine setIntegral_mono_on hint1 hint2 measurableSet_ball fun x _ => ?_
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (neg_nonneg.2 (hχn x))
    -- Step 2: Fubini gives `∫_{B_R} (-χ) g = 2 ∫_{0}^R r^(1-n) ψ(r) (∫_{B_r} g)`.
    let H : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun x r => if ‖x‖ < r then r ^ (1 - (n : ℝ)) * ψ r * g x else 0
    have hH_int : Integrable (Function.uncurry H)
        ((volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)).prod
          (volume.restrict (Ioo 0 R))) := by
      have hmeas_g : AEStronglyMeasurable g (volume.restrict (ball 0 R)) :=
        (hg_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
      have hmeas_H : AEStronglyMeasurable (Function.uncurry H)
          ((volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)).prod
            (volume.restrict (Ioo 0 R))) := by
        have h1 : AEStronglyMeasurable
            (fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.2 ^ (1 - (n : ℝ)) * ψ p.2 * g p.1)
            ((volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)).prod
              (volume.restrict (Ioo 0 R))) := by
          have hleft : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
              p.2 ^ (1 - (n : ℝ)) * ψ p.2 :=
            (measurable_snd.pow_const _).mul (hψ.continuous.measurable.comp measurable_snd)
          exact hleft.aestronglyMeasurable.mul hmeas_g.comp_fst
        have hset : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × ℝ | ‖p.1‖ < p.2} :=
          isOpen_lt (continuous_norm.comp continuous_fst) continuous_snd |>.measurableSet
        exact h1.restrict.piecewise hset.nullMeasurableSet aestronglyMeasurable_zero
      obtain ⟨Mg, hMg⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
          hg_cont
      have hψ_cont_ab : ContinuousOn (fun r : ℝ => r ^ (1 - (n : ℝ)) * ψ r) (Icc a b) :=
        ((continuousOn_id (s := Icc a b)).rpow_const fun r hr =>
          Or.inl (lt_of_lt_of_le ha0 hr.1).ne').mul hψ.continuous.continuousOn
      obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hψ_cont_ab
      have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)) :=
        ⟨by simp [measure_ball_lt_top]⟩
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) R)) :=
        ⟨by simp [Real.volume_Ioo]⟩
      refine Integrable.of_bound hmeas_H (max Mψ 0 * max Mg 0) ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_Ioo)]
        with ⟨x, r⟩ ⟨hx, _⟩
      simp only [Function.uncurry, H]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul]
        have hgx : |g x| ≤ max Mg 0 :=
          (hMg x (ball_subset_closedBall hx)).trans (le_max_left _ _)
        have hψr : |r ^ (1 - (n : ℝ)) * ψ r| ≤ max Mψ 0 := by
          by_cases hrab : r ∈ Icc a b
          · exact (hMψ r hrab).trans (le_max_left _ _)
          · have h0 : ψ r = 0 := image_eq_zero_of_notMem_tsupport fun h =>
              hrab (Ioo_subset_Icc_self (hψab h))
            simp [h0]
        exact mul_le_mul hψr hgx (abs_nonneg _) (le_max_right _ _)
      · rw [norm_zero]
        positivity
    have hswap := MeasureTheory.integral_integral_swap hH_int
    have hLHS : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, (-χ x) * g x ∂volume =
        2 * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ∫ r in Ioo 0 R, H x r ∂volume ∂volume := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae ?_
      have hzero : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R), x ≠ 0 := by
        rw [ae_iff]
        have : {x : EuclideanSpace ℝ (Fin n) | ¬x ≠ 0} = {0} := by ext x; simp
        rw [this, Measure.restrict_apply (measurableSet_singleton 0)]
        exact measure_mono_null inter_subset_left (measure_singleton 0)
      filter_upwards [ae_restrict_mem measurableSet_ball, hzero] with x hx hx0
      rw [hχ_int x hx hx0, mul_assoc, ← MeasureTheory.integral_mul_const]
      congr 1
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1
      funext r
      simp only [indicator, mem_Ioo, H]
      have hxR : ‖x‖ < R := mem_ball_zero_iff.1 hx
      have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      by_cases hr1 : 0 < r ∧ r < R
      · by_cases hr2 : ‖x‖ < r
        · simp [hr1, hr2]
        · simp [hr1, hr2]
      · have hnot : ¬(‖x‖ < r ∧ r < R) := fun h => hr1 ⟨lt_trans hxn h.1, h.2⟩
        simp [hr1, hnot]
    have hRHS_pt : ∀ r ∈ Ioo (0 : ℝ) R,
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, H x r ∂volume =
          r ^ (1 - (n : ℝ)) * ψ r *
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, g x ∂volume := by
      intro r hr
      rw [← MeasureTheory.integral_const_mul,
        ← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      congr 1
      funext x
      simp only [indicator, mem_ball_zero_iff, H]
      by_cases hx : ‖x‖ < r
      · have hxR : ‖x‖ < R := lt_trans hx hr.2
        simp [hx, hxR]
      · by_cases hxR : ‖x‖ < R <;> simp [hx, hxR]
    have hRHS : ∫ r in Ioo 0 R,
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, H x r ∂volume ∂volume =
        ∫ r in Ioo 0 R, r ^ (1 - (n : ℝ)) * ψ r *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, g x ∂volume :=
      setIntegral_congr_fun measurableSet_Ioo hRHS_pt
    have hint_l : IntegrableOn (fun r => r ^ (1 - (n : ℝ)) * ψ r *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, g x ∂volume) (Ioo 0 R) volume :=
      Integrable.congr hH_int.integral_prod_right
        (ae_restrict_of_forall_mem measurableSet_Ioo hRHS_pt)
    have hq_cont : Continuous (fun r : ℝ => K * r ^ (γ - 1) * ψ r) := by
      have hcont_on : ContinuousOn (fun r : ℝ => K * r ^ (γ - 1) * ψ r) (Ioo a b) :=
        ((continuousOn_const.mul
          ((continuousOn_id (s := Ioo a b)).rpow_const fun r hr =>
            Or.inl (lt_trans ha0 hr.1).ne')).mul
          hψ.continuous.continuousOn)
      exact hcont_on.continuous_of_tsupport_subset isOpen_Ioo
        ((tsupport_mul_subset_right (f := fun r : ℝ => K * r ^ (γ - 1)) (g := ψ)).trans hψab)
    have hq_supp : HasCompactSupport (fun r : ℝ => K * r ^ (γ - 1) * ψ r) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
        ((tsupport_mul_subset_right (f := fun r : ℝ => K * r ^ (γ - 1)) (g := ψ)).trans
          (hψab.trans Ioo_subset_Icc_self))
    have hq_int : Integrable (fun r : ℝ => K * r ^ (γ - 1) * ψ r) volume :=
      hq_cont.integrable_of_hasCompactSupport hq_supp
    -- Step 3: Apply Hölder on each `ball 0 r` (`r ∈ Ioo 0 R`).
    have hstep3 : ∫ r in Ioo 0 R, r ^ (1 - (n : ℝ)) * ψ r *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, g x ∂volume ≤
        ∫ r in Ioo 0 R, K * r ^ (γ - 1) * ψ r := by
      refine setIntegral_mono_on hint_l hq_int.integrableOn measurableSet_Ioo fun r hr => ?_
      have hhold := setIntegral_ball_le_rpow_mul_eLpNorm hp1
        (fun _ _ => le_max_right _ _) hΔ hr.1 (hr.2.le.trans hR1.le)
      have hcoeff_nn : 0 ≤ r ^ (1 - (n : ℝ)) * ψ r :=
        mul_nonneg (Real.rpow_nonneg hr.1.le _) (hψn r)
      have hexp : r ^ (1 - (n : ℝ)) * r ^ ((n : ℝ) * (1 - 1 / p)) = r ^ (γ - 1) := by
        rw [← Real.rpow_add hr.1]
        congr 1
        simp only [γ]
        ring
      calc r ^ (1 - (n : ℝ)) * ψ r *
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, g x ∂volume
          ≤ r ^ (1 - (n : ℝ)) * ψ r * (vol1 ^ (1 - 1 / p) * r ^ ((n : ℝ) * (1 - 1 / p)) * G) :=
            mul_le_mul_of_nonneg_left hhold hcoeff_nn
        _ = K * (r ^ (1 - (n : ℝ)) * r ^ ((n : ℝ) * (1 - 1 / p))) * ψ r := by
            simp only [K]; ring
        _ = K * r ^ (γ - 1) * ψ r := by rw [hexp]
    -- Combine Steps 1, 2, 3.
    have hcomb : ∫ s, deriv ψ s * (-Φ s) ≤ ∫ r in Ioo 0 R, K * r ^ (γ - 1) * ψ r := by
      have h2 : 2 * ∫ s, deriv ψ s * (-Φ s) ≤ 2 * ∫ r in Ioo 0 R, K * r ^ (γ - 1) * ψ r := by
        calc 2 * ∫ s, deriv ψ s * (-Φ s)
            ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, (-χ x) * g x ∂volume := hstep1
          _ = 2 * ∫ r in Ioo 0 R, r ^ (1 - (n : ℝ)) * ψ r *
                ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, g x ∂volume := by
              rw [hLHS, hswap, hRHS]
          _ ≤ 2 * ∫ r in Ioo 0 R, K * r ^ (γ - 1) * ψ r :=
              mul_le_mul_of_nonneg_left hstep3 zero_le_two
      linarith
    -- Step 4: Integration by parts on `[a, b]` for `s ↦ deriv ψ s * ((K / γ) * s ^ γ)`.
    have hibp : ∫ s, deriv ψ s * ((K / γ) * s ^ γ) =
        -(∫ r in Ioo 0 R, K * r ^ (γ - 1) * ψ r) := by
      have hψa : ψ a = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl a) (hψab h).1
      have hψb : ψ b = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl b) (hψab h).2
      have hd_eq : ∫ s, deriv ψ s * ((K / γ) * s ^ γ) =
          ∫ s in a..b, deriv ψ s * ((K / γ) * s ^ γ) := by
        rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
          setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro s hs
        have h0 : deriv ψ s = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hs (hψab (tsupport_deriv_subset h))
        simp [h0]
      have hq_eq : ∫ r in Ioo 0 R, K * r ^ (γ - 1) * ψ r =
          ∫ s in a..b, K * s ^ (γ - 1) * ψ s := by
        rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 R) (fun r hr => by
            have h0 : ψ r = 0 := image_eq_zero_of_notMem_tsupport fun h => hr (hψs h)
            simp [h0]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b) (fun s hs => by
            have h0 : ψ s = 0 := image_eq_zero_of_notMem_tsupport fun h => hs (hψab h)
            simp [h0])]
      have hderiv_prod : ∀ s ∈ uIcc a b,
          HasDerivAt (fun t : ℝ => ψ t * ((K / γ) * t ^ γ))
            (deriv ψ s * ((K / γ) * s ^ γ) + K * s ^ (γ - 1) * ψ s) s := by
        intro s hs
        rw [uIcc_of_le hab.le] at hs
        have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
        have h1 : HasDerivAt ψ (deriv ψ s) s := (hψ.differentiable (by simp) s).hasDerivAt
        have h2 : HasDerivAt (fun t : ℝ => (K / γ) * t ^ γ) (K * s ^ (γ - 1)) s := by
          have hrp : HasDerivAt (fun t : ℝ => t ^ γ) (γ * s ^ (γ - 1)) s :=
            Real.hasDerivAt_rpow_const (Or.inl hs0.ne')
          convert hrp.const_mul (K / γ) using 1
          field_simp [hγ.ne']
        convert h1.mul h2 using 1
        ring
      have hcont1 : ContinuousOn (fun s : ℝ => deriv ψ s * ((K / γ) * s ^ γ)) (uIcc a b) := by
        rw [uIcc_of_le hab.le]
        exact ((contDiff_infty_iff_deriv.1 hψ).2.continuous.continuousOn).mul
          (continuousOn_const.mul
            (continuousOn_id.rpow_const fun s hs => Or.inl (lt_of_lt_of_le ha0 hs.1).ne'))
      have hcont2 : ContinuousOn (fun s : ℝ => K * s ^ (γ - 1) * ψ s) (uIcc a b) :=
        hq_cont.continuousOn
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod
        (hcont1.add hcont2).intervalIntegrable
      rw [hψa, hψb, zero_mul, zero_mul, sub_zero,
        intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable] at hftc
      rw [hd_eq, hq_eq]
      linarith
    -- Add the two integrals to conclude `∫ s, deriv ψ s * F s ≤ 0`.
    have hint_term1 : Integrable (fun s : ℝ => deriv ψ s * ((K / γ) * s ^ γ)) volume := by
      have hcont : Continuous (fun s : ℝ => deriv ψ s * ((K / γ) * s ^ γ)) := by
        have hcon : ContinuousOn (fun s : ℝ => deriv ψ s * ((K / γ) * s ^ γ)) (Ioo a b) :=
          ((contDiff_infty_iff_deriv.1 hψ).2.continuous.continuousOn).mul
            (continuousOn_const.mul
              (continuousOn_id.rpow_const fun s hs => Or.inl (lt_trans ha0 hs.1).ne'))
        exact hcon.continuous_of_tsupport_subset isOpen_Ioo
          ((tsupport_mul_subset_left (f := deriv ψ)).trans (tsupport_deriv_subset.trans hψab))
      have hsupp : HasCompactSupport (fun s : ℝ => deriv ψ s * ((K / γ) * s ^ γ)) :=
        isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
          ((tsupport_mul_subset_left (f := deriv ψ)).trans
            (tsupport_deriv_subset.trans (hψab.trans Ioo_subset_Icc_self)))
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hint_term2 : Integrable (fun s : ℝ => deriv ψ s * (-Φ s)) volume := by
      have hcont : Continuous (fun s : ℝ => deriv ψ s * (-Φ s)) :=
        (((contDiff_infty_iff_deriv.1 hψ).2.continuous.continuousOn).mul
          (hΦc.neg.mono Ioo_subset_Icc_self)).continuous_of_tsupport_subset
          isOpen_Ioo ((tsupport_mul_subset_left (f := deriv ψ)).trans
            (tsupport_deriv_subset.trans hψs))
      have hsupp : HasCompactSupport (fun s : ℝ => deriv ψ s * (-Φ s)) :=
        isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
          ((tsupport_mul_subset_left (f := deriv ψ)).trans
            (tsupport_deriv_subset.trans (hψab.trans Ioo_subset_Icc_self)))
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hF_split : (fun s => deriv ψ s * F s) =
        fun s => deriv ψ s * ((K / γ) * s ^ γ) + deriv ψ s * (-Φ s) := by
      funext s
      simp only [F]
      ring
    rw [hF_split, integral_add hint_term1 hint_term2, hibp]
    linarith
  -- Extend `MonotoneOn F (Ioo 0 R)` to `F 0 ≤ F s` for all `s ∈ Icc 0 R`.
  have hF0_le : ∀ s ∈ Icc (0 : ℝ) R, F 0 ≤ F s := by
    have hF0_Ioo : ∀ s ∈ Ioo (0 : ℝ) R, F 0 ≤ F s := by
      intro s hs
      let seq : ℕ → ℝ := fun k => s / ((k : ℝ) + 2)
      have hseq_mem : ∀ k : ℕ, seq k ∈ Ioo (0 : ℝ) R := by
        intro k
        have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        refine ⟨div_pos hs.1 hk, lt_trans ?_ hs.2⟩
        rw [div_lt_iff₀ hk]
        nlinarith [hs.1]
      have hseq_le : ∀ k : ℕ, seq k ≤ s := by
        intro k
        have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        rw [div_le_iff₀ hk]
        nlinarith [hs.1]
      have hseq_tend : Tendsto seq atTop (𝓝[Icc 0 R] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun k => Ioo_subset_Icc_self (hseq_mem k)⟩
        simpa [seq, div_eq_mul_inv] using
          (tendsto_const_nhds (x := s)).mul
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hF_tend : Tendsto (F ∘ seq) atTop (𝓝 (F 0)) :=
        (hFc 0 ⟨le_rfl, hR0.le⟩).tendsto.comp hseq_tend
      exact le_of_tendsto hF_tend (Eventually.of_forall fun k =>
        hmono (hseq_mem k) hs (hseq_le k))
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact le_rfl
    · rcases eq_or_lt_of_le hs.2 with hEq | hsR
      · rw [hEq]
        let seq : ℕ → ℝ := fun k => R * (1 - 1 / ((k : ℝ) + 2))
        have hseq_mem : ∀ k : ℕ, seq k ∈ Ioo (0 : ℝ) R := by
          intro k
          have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have h1 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
            rw [sub_pos, div_lt_one (by linarith)]
            linarith
          have h2 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
            linarith [one_div_pos.2 (show (0 : ℝ) < (k : ℝ) + 2 by linarith)]
          exact ⟨mul_pos hR0 h1, by nlinarith⟩
        have hseq_tend : Tendsto seq atTop (𝓝[Icc 0 R] R) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun k => Ioo_subset_Icc_self (hseq_mem k)⟩
          have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h1 : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
            simpa only [one_div] using tendsto_const_nhds.sub hinv
          simpa [seq] using tendsto_const_nhds.mul h1
        have hF_tend : Tendsto (F ∘ seq) atTop (𝓝 (F R)) :=
          (hFc R ⟨hR0.le, le_rfl⟩).tendsto.comp hseq_tend
        exact ge_of_tendsto hF_tend (Eventually.of_forall fun k => hF0_Ioo (seq k) (hseq_mem k))
      · exact hF0_Ioo s ⟨hs0, hsR⟩
  intro s hs
  have hle := hF0_le s hs
  have hΦ0 : Φ 0 = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ * u 0 := by
    simp [Φ, MeasureTheory.integral_const, smul_eq_mul]
  have hF0 : F 0 = -((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ * u 0) := by
    simp [F, hΦ0, Real.zero_rpow hγ.ne']
  rw [hF0] at hle
  have hring : K / γ * s ^ γ = vol1 ^ (1 - 1 / p) / γ * G * s ^ γ := by
    simp only [K]; ring
  simp only [F] at hle
  rw [hring] at hle
  simp only [γ, vol1, G, Φ, g] at hle
  linarith

/-- Line-segment subdivision bound from `r / 6` to `r / 2` with an explicit universal constant
`13 * 2 ^ α` independent of `u` and `Ω`. -/
theorem weightedHolderSeminorm_le_of_sixth {α : ℝ} (hα0 : 0 < α)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {B : ℝ≥0∞}
    (hB : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ r > 0, ball x₀ r ⊆ Ω →
      ENNReal.ofReal (r ^ α) * holderSeminorm u α (ball x₀ (r / 6)) ≤ B) :
    weightedHolderSeminorm u α α Ω ≤ ENNReal.ofReal (13 * 2 ^ α) * B := by
  refine weightedHolderSeminorm_le_iff.2 fun x₀ r hr hsub => ?_
  rw [holderSeminorm_def, ENNReal.mul_iSup]
  refine iSup_le fun x => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hx => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun y => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hy => ?_
  by_cases hxy : y = x
  · subst hxy; simp
  have hdist_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hdist_lt : ‖y - x‖ < r := by
    rw [mem_ball, dist_eq_norm] at hx hy
    calc ‖y - x‖ = ‖(y - x₀) - (x - x₀)‖ := by abel_nf
      _ ≤ ‖y - x₀‖ + ‖x - x₀‖ := norm_sub_le _ _
      _ < r / 2 + r / 2 := add_lt_add hy hx
      _ = r := add_halves r
  let seg : Fin 14 → EuclideanSpace ℝ (Fin n) := fun i => x + ((i : ℝ) / 13) • (y - x)
  have hseg_mem : ∀ i : Fin 14, seg i ∈ ball x₀ (r / 2) := by
    intro i
    have hi0 : 0 ≤ (i : ℝ) / 13 := by positivity
    have hi1 : (i : ℝ) / 13 ≤ 1 := by
      have : (i : ℝ) ≤ 13 := Nat.cast_le.2 (Nat.le_of_lt_succ i.isLt)
      linarith
    have hconv := convex_ball x₀ (r / 2) hx hy (sub_nonneg.2 hi1) hi0 (by ring)
    have heq : (1 - (i : ℝ) / 13) • x + ((i : ℝ) / 13) • y = seg i := by
      simp only [seg, smul_sub, sub_smul, one_smul]; abel
    rwa [heq] at hconv
  have hball_sub : ∀ i : Fin 13, ball (seg i.castSucc) (r / 2) ⊆ Ω := by
    intro i z hz
    apply hsub
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hsi := hseg_mem i.castSucc
    rw [mem_ball, dist_eq_norm] at hsi
    calc ‖z - x₀‖ = ‖(z - seg i.castSucc) + (seg i.castSucc - x₀)‖ := by abel_nf
      _ ≤ ‖z - seg i.castSucc‖ + ‖seg i.castSucc - x₀‖ := norm_add_le _ _
      _ < r / 2 + r / 2 := add_lt_add hz hsi
      _ = r := add_halves r
  have hstep_eq : ∀ i : Fin 13, seg i.succ - seg i.castSucc = ((13 : ℝ)⁻¹) • (y - x) := by
    intro i
    simp only [seg, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    rw [add_div, add_smul, one_div]
    abel
  have hstep_mem : ∀ i : Fin 13, seg i.succ ∈ ball (seg i.castSucc) ((r / 2) / 6) := by
    intro i
    rw [mem_ball, dist_eq_norm, hstep_eq i, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have htri : ‖u y - u x‖ ≤ ∑ i : Fin 13, ‖u (seg i.succ) - u (seg i.castSucc)‖ := by
    have htele : u y - u x = ∑ i : Fin 13, (u (seg i.succ) - u (seg i.castSucc)) := by
      have hsum : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
          ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
        intro m
        induction m with
        | zero => intro f; simp
        | succ m ih =>
          intro f
          rw [Fin.sum_univ_castSucc]
          have hih := ih (fun j => f j.castSucc)
          simp only [Fin.castSucc_succ] at hih
          rw [hih]
          simp only [Fin.succ_last, Fin.castSucc_zero]
          abel
      have h0 : seg 0 = x := by simp [seg]
      have h13 : seg (Fin.last 13) = y := by simp [seg]
      rw [hsum 13 (fun i => u (seg i)), h0, h13]
    rw [htele]
    exact norm_sum_le _ _
  have hstep_bound : ∀ i : Fin 13,
      ENNReal.ofReal (r ^ α) *
        ENNReal.ofReal (‖u (seg i.succ) - u (seg i.castSucc)‖ / ‖y - x‖ ^ α) ≤
      ENNReal.ofReal (2 ^ α) * B := by
    intro i
    have hBi : ENNReal.ofReal ((r / 2) ^ α) *
        holderSeminorm u α (ball (seg i.castSucc) ((r / 2) / 6)) ≤ B :=
      hB (seg i.castSucc) (r / 2) (half_pos hr) (hball_sub i)
    have hpt := ofReal_norm_sub_div_le_holderSeminorm (u := u) (α := α)
      (mem_ball_self (show (0 : ℝ) < (r / 2) / 6 by linarith)) (hstep_mem i)
    have hnorm_step : ‖seg i.succ - seg i.castSucc‖ = (13 : ℝ)⁻¹ * ‖y - x‖ := by
      rw [hstep_eq i, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hle_div : ‖u (seg i.succ) - u (seg i.castSucc)‖ / ‖y - x‖ ^ α ≤
        ‖u (seg i.succ) - u (seg i.castSucc)‖ / ‖seg i.succ - seg i.castSucc‖ ^ α := by
      rw [hnorm_step, Real.mul_rpow (by positivity) (norm_nonneg _)]
      have hinv_le : (13 : ℝ)⁻¹ ^ α ≤ 1 :=
        Real.rpow_le_one (by positivity) (by norm_num) hα0.le
      have hdenom_pos : 0 < (13 : ℝ)⁻¹ ^ α * ‖y - x‖ ^ α :=
        mul_pos (Real.rpow_pos_of_pos (by positivity) α) (Real.rpow_pos_of_pos hdist_pos α)
      exact div_le_div_of_nonneg_left (norm_nonneg _) hdenom_pos
        (by nlinarith [Real.rpow_pos_of_pos hdist_pos α])
    have hr_eq : r ^ α = 2 ^ α * (r / 2) ^ α := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; ring
    calc ENNReal.ofReal (r ^ α) *
            ENNReal.ofReal (‖u (seg i.succ) - u (seg i.castSucc)‖ / ‖y - x‖ ^ α)
        ≤ ENNReal.ofReal (r ^ α) *
            ENNReal.ofReal (‖u (seg i.succ) - u (seg i.castSucc)‖ /
              ‖seg i.succ - seg i.castSucc‖ ^ α) := by gcongr
      _ ≤ ENNReal.ofReal (r ^ α) *
            holderSeminorm u α (ball (seg i.castSucc) ((r / 2) / 6)) := by gcongr
      _ = ENNReal.ofReal (2 ^ α) *
            (ENNReal.ofReal ((r / 2) ^ α) *
              holderSeminorm u α (ball (seg i.castSucc) ((r / 2) / 6))) := by
          rw [hr_eq, ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal (2 ^ α) * B := by gcongr
  calc ENNReal.ofReal (r ^ α) * ENNReal.ofReal (‖u y - u x‖ / ‖y - x‖ ^ α)
      ≤ ENNReal.ofReal (r ^ α) *
          ENNReal.ofReal ((∑ i : Fin 13, ‖u (seg i.succ) - u (seg i.castSucc)‖) /
            ‖y - x‖ ^ α) := by gcongr
    _ = ENNReal.ofReal (r ^ α) *
          ∑ i : Fin 13, ENNReal.ofReal (‖u (seg i.succ) - u (seg i.castSucc)‖ /
            ‖y - x‖ ^ α) := by
        rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    _ = ∑ i : Fin 13, ENNReal.ofReal (r ^ α) *
          ENNReal.ofReal (‖u (seg i.succ) - u (seg i.castSucc)‖ / ‖y - x‖ ^ α) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _i : Fin 13, ENNReal.ofReal (2 ^ α) * B :=
        Finset.sum_le_sum fun i _ => hstep_bound i
    _ = ENNReal.ofReal (13 * 2 ^ α) * B := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        norm_num

end Helpers

/-! ### Lemma 2.5 (`thm:mvf`): Mean Value Property for the Laplacian -/

section Section2

variable {n : ℕ}

/-- The scaling exponent `2 - n / p` is positive when `p > n / 2`. -/
theorem two_sub_div_pos {p : ℝ} (hp0 : 0 < p) (hpn : (n : ℝ) / 2 < p) :
    0 < 2 - (n : ℝ) / p := by
  rw [sub_pos, div_lt_iff₀ hp0]
  linarith [(div_lt_iff₀ (two_pos : (0 : ℝ) < 2)).1 hpn]

/-- **Lemma 2.5 (`thm:mvf`, Mean Value Property)**: for `p ≥ 1` with `p > n / 2`, there exists
`C ≥ 1` depending only on `n` and `p` such that every `C²` integrable function `u` on `B_1` with
`(Δ u)_+ ∈ L^p(B_1)` satisfies `\fint_{B_1} u ≤ u(0) + C ‖(Δ u)_+‖_{L^p(B_1)}`. -/
theorem mean_value_property [NeZero n] {p : ℝ} (hp1 : 1 ≤ p) (hpn : (n : ℝ) / 2 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball 0 1) →
      IntegrableOn u (ball 0 1) volume →
      MemLp (fun x => max (Δ u x) 0) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
      ⨍ x in ball 0 1, u x ∂volume ≤
        u 0 + C *
          (eLpNorm (fun x => max (Δ u x) 0) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1))).toReal := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclidean
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  set γ : ℝ := 2 - (n : ℝ) / p
  have hγ : 0 < γ := two_sub_div_pos hp0 hpn
  set vol1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hvol1 : 0 < vol1 := Metric.measureReal_ball_pos volume 0 zero_lt_one
  set C : ℝ := max 1 (vol1 ^ (1 - 1 / p) / (vol1 * γ))
  refine ⟨C, le_max_left _ _, fun u hu hu_int hΔ => ?_⟩
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => max (Δ u x) 0
  set G : ℝ := (eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1))).toReal
  set K : ℝ := vol1 ^ (1 - 1 / p) * G
  have hG_nn : 0 ≤ G := ENNReal.toReal_nonneg
  have hK_nn : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hvol1.le _) hG_nn
  -- Step 1: Bound `∫_{B_R} u` for every `0 < R < 1`.
  have hball_R : ∀ {R : ℝ}, 0 < R → R < 1 →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ∂volume ≤
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) * u 0 + K / γ := by
    intro R hR0 hR1
    have huc : ContinuousOn u (closedBall 0 R) := hu.continuousOn.mono (closedBall_subset_ball hR1)
    have huR_int : IntegrableOn u (ball (0 : EuclideanSpace ℝ (Fin n)) R) volume :=
      (huc.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hsph := integral_toSphere_le_of_memLp hp1 hpn hu hΔ hR0 hR1
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo huR_int]
    set volS : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ
    set Φ : ℝ → ℝ := fun s =>
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        u (s • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere
    have hΦc : ContinuousOn Φ (Icc 0 R) := huc.integral_toSphere_smul
    have hint1 : IntegrableOn (fun s : ℝ => s ^ (n - 1) * Φ s) (Ioo 0 R) volume :=
      (((continuousOn_id.pow (n - 1)).mul hΦc).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hint_pow : IntegrableOn (fun s : ℝ => s ^ (n - 1)) (Ioo 0 R) volume :=
      ((continuousOn_id.pow (n - 1)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hint_rpow : IntegrableOn (fun s : ℝ => s ^ (n - 1) * s ^ γ) (Ioo 0 R) volume :=
      (((continuousOn_id.pow (n - 1)).mul
        ((continuousOn_id (s := Icc 0 R)).rpow_const fun _ _ =>
          Or.inr hγ.le)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    simp_rw [hfin, smul_eq_mul]
    have hmono_int : ∫ s in Ioo 0 R, s ^ (n - 1) * Φ s ≤
        ∫ s in Ioo 0 R, (s ^ (n - 1) * (volS * u 0) + (K / γ) * (s ^ (n - 1) * s ^ γ)) := by
      refine setIntegral_mono_on hint1
        ((hint_pow.mul_const _).add (hint_rpow.const_mul _)) measurableSet_Ioo fun s hs => ?_
      have hs_le := hsph s (Ioo_subset_Icc_self hs)
      have hring : vol1 ^ (1 - 1 / p) / γ * G * s ^ γ = (K / γ) * s ^ γ := by
        simp only [K]; ring
      have hspow_nn : 0 ≤ s ^ (n - 1) := pow_nonneg hs.1.le _
      calc s ^ (n - 1) * Φ s
          ≤ s ^ (n - 1) * (volS * u 0 + (K / γ) * s ^ γ) := by
            refine mul_le_mul_of_nonneg_left ?_ hspow_nn
            rw [← hring]
            exact hs_le
        _ = s ^ (n - 1) * (volS * u 0) + (K / γ) * (s ^ (n - 1) * s ^ γ) := by ring
    have hsplit : ∫ s in Ioo 0 R,
          (s ^ (n - 1) * (volS * u 0) + (K / γ) * (s ^ (n - 1) * s ^ γ)) =
        (∫ s in Ioo 0 R, s ^ (n - 1)) * (volS * u 0) +
          (K / γ) * ∫ s in Ioo 0 R, s ^ (n - 1) * s ^ γ := by
      rw [integral_add (hint_pow.mul_const _) (hint_rpow.const_mul _),
        MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
    have hvolR : (∫ s in Ioo 0 R, s ^ (n - 1)) * (volS * u 0) =
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) * u 0 := by
      rw [← mul_assoc]
      have hsph_vol := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (R := R)
      rw [hfin] at hsph_vol
      rw [hsph_vol]
    have hrpow_le : ∫ s in Ioo 0 R, s ^ (n - 1) * s ^ γ ≤ 1 := by
      have h1 : ∫ s in Ioo 0 R, s ^ (n - 1) * s ^ γ ≤ ∫ _s in Ioo 0 R, (1 : ℝ) := by
        refine setIntegral_mono_on hint_rpow
          (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo fun s hs => ?_
        have hs1 : s ≤ 1 := (hs.2.trans hR1).le
        have ha : s ^ (n - 1) ≤ 1 := pow_le_one₀ hs.1.le hs1
        have hb : s ^ γ ≤ 1 := Real.rpow_le_one hs.1.le hs1 hγ.le
        nlinarith [pow_nonneg hs.1.le (n - 1), Real.rpow_nonneg hs.1.le γ]
      have h2 : ∫ _s in Ioo 0 R, (1 : ℝ) = R := by
        simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal hR0.le]
      linarith
    calc ∫ s in Ioo 0 R, s ^ (n - 1) * Φ s
        ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) * u 0 +
            (K / γ) * ∫ s in Ioo 0 R, s ^ (n - 1) * s ^ γ := by
          linarith [hmono_int, hsplit, hvolR]
      _ ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) * u 0 + K / γ := by
          nlinarith [div_nonneg hK_nn hγ.le]
  -- Step 2: Send `R_k = 1 - 1 / (k + 2) → 1⁻` using dominated convergence.
  let Rseq : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hR_pos : ∀ k : ℕ, 0 < Rseq k := by
    intro k
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [show Rseq k = 1 - 1 / ((k : ℝ) + 2) from rfl, sub_pos, div_lt_one (by linarith)]
    linarith
  have hR_lt : ∀ k : ℕ, Rseq k < 1 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    linarith [one_div_pos.2 hk]
  have hR_tend : Tendsto Rseq atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Rseq, one_div] using tendsto_const_nhds.sub hinv
  have hint_tend : Tendsto
      (fun k => ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (Rseq k), u x ∂volume)
      atTop (𝓝 (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, u x ∂volume)) := by
    have heq : ∀ k : ℕ, ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (Rseq k), u x ∂volume =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          (ball (0 : EuclideanSpace ℝ (Fin n)) (Rseq k)).indicator u x ∂volume := by
      intro k
      rw [setIntegral_indicator measurableSet_ball,
        inter_eq_right.2 (ball_subset_ball (hR_lt k).le)]
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖)
      (fun k => hu_int.aestronglyMeasurable.indicator measurableSet_ball) hu_int.norm
      (fun k => Eventually.of_forall fun x => norm_indicator_le_norm_self u x) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball_zero_iff] at hx
    have hev : ∀ᶠ k in atTop, ‖x‖ < Rseq k := (hR_tend.eventually (Ioi_mem_nhds hx))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with k hk
    exact (indicator_of_mem (mem_ball_zero_iff.2 hk) u).symm
  have hrhs_tend : Tendsto
      (fun k => volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (Rseq k)) * u 0 + K / γ)
      atTop (𝓝 (vol1 * u 0 + K / γ)) := by
    have hvol_eq : ∀ k : ℕ,
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (Rseq k)) = Rseq k ^ n * vol1 :=
      fun k => volume_real_ball_eq_pow_mul 0 (hR_pos k)
    simp_rw [hvol_eq]
    have h1 : Tendsto (fun k => Rseq k ^ n * vol1 * u 0 + K / γ) atTop
        (𝓝 (1 ^ n * vol1 * u 0 + K / γ)) :=
      (((hR_tend.pow n).mul tendsto_const_nhds).mul tendsto_const_nhds).add tendsto_const_nhds
    simpa only [one_pow, one_mul] using h1
  have hfull : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, u x ∂volume ≤
      vol1 * u 0 + K / γ :=
    le_of_tendsto_of_tendsto hint_tend hrhs_tend
      (Eventually.of_forall fun k => hball_R (hR_pos k) (hR_lt k))
  rw [setAverage_eq, smul_eq_mul]
  have hdiv : vol1⁻¹ * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, u x ∂volume ≤
      u 0 + (vol1 ^ (1 - 1 / p) / (vol1 * γ)) * G := by
    calc vol1⁻¹ * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, u x ∂volume
        ≤ vol1⁻¹ * (vol1 * u 0 + K / γ) := mul_le_mul_of_nonneg_left hfull (inv_nonneg.2 hvol1.le)
      _ = u 0 + (vol1 ^ (1 - 1 / p) / (vol1 * γ)) * G := by
          simp only [K]
          field_simp [hvol1.ne', hγ.ne']
  have hCle : vol1 ^ (1 - 1 / p) / (vol1 * γ) ≤ C := le_max_right _ _
  exact hdiv.trans (by nlinarith)

/-- Scaled and translated **Lemma 2.5 (`thm:mvf`, Mean Value Property)** on any ball `B_r(x₀)`
(`0 < r`). -/
theorem mean_value_property_ball [NeZero n] {p : ℝ} (hp1 : 1 ≤ p) (hpn : (n : ℝ) / 2 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      ContDiffOn ℝ 2 u (ball x₀ r) →
      IntegrableOn u (ball x₀ r) volume →
      MemLp (fun x => max (Δ u x) 0) (ENNReal.ofReal p) (volume.restrict (ball x₀ r)) →
      ⨍ x in ball x₀ r, u x ∂volume ≤
        u x₀ + C * r ^ (2 - (n : ℝ) / p) *
          (eLpNorm (fun x => max (Δ u x) 0) (ENNReal.ofReal p)
            (volume.restrict (ball x₀ r))).toReal := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  obtain ⟨C, hC1, hmv⟩ := mean_value_property (n := n) hp1 hpn
  refine ⟨C, hC1, fun u x₀ r hr hu hu_int hΔ => ?_⟩
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u (r • z + x₀)
  have hv_cd : ContDiffOn ℝ 2 v (ball 0 1) := by
    have haff : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) => r • z + x₀) (ball 0 1) :=
      (contDiffOn_id.const_smul r).add contDiffOn_const
    refine hu.comp haff fun z hz => ?_
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have hv_int : IntegrableOn v (ball 0 1) volume := by
    have h := integrableOn_comp_affine_ball x₀ hr 1 (by rwa [mul_one])
    exact h
  have hΔv_eq : (fun z => max (Δ v z) 0) =
      (r ^ 2) • fun z => max (Δ u (r • z + x₀)) 0 := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, v, laplacian_comp_affine]
    rw [mul_max_of_nonneg _ _ (sq_nonneg r), mul_zero]
  have hlp_eq : eLpNorm (fun z => max (Δ v z) 0) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) =
      ENNReal.ofReal (r ^ (2 - (n : ℝ) / p)) *
        eLpNorm (fun x => max (Δ u x) 0) (ENNReal.ofReal p) (volume.restrict (ball x₀ r)) := by
    have hmeas : AEStronglyMeasurable (fun x => max (Δ u x) 0)
        (volume.restrict (ball x₀ (r * 1))) := by
      rw [mul_one]
      exact ((hu.continuousOn_laplacian isOpen_ball).sup continuousOn_const).aestronglyMeasurable
        measurableSet_ball
    have hcomp := eLpNorm_comp_affine_ball hp0 x₀ hr 1 hmeas
    rw [mul_one] at hcomp
    rw [hΔv_eq, eLpNorm_const_smul, hcomp, ← mul_assoc, Real.eNorm_eq_ofReal (sq_nonneg r),
      ← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 2
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
    congr 1; push_cast; ring
  have hv_lp : MemLp (fun z => max (Δ v z) 0) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
    change eLpNorm (fun z => max (Δ v z) 0) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) < ⊤
    rw [hlp_eq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΔ.eLpNorm_lt_top
  have hmv_v := hmv v hv_cd hv_int hv_lp
  rw [setAverage_comp_affine_ball u x₀ hr] at hmv_v
  have hv0 : v 0 = u x₀ := by simp [v]
  rw [hv0, hlp_eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), ← mul_assoc] at hmv_v
  exact hmv_v

private lemma toReal_eLpNorm_ofReal_le_top_mul {q : ℝ} (hq : 0 < q)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hg : MemLp g ⊤ (volume.restrict (ball x₀ r))) :
    (eLpNorm g (ENNReal.ofReal q) (volume.restrict (ball x₀ r))).toReal ≤
      (eLpNorm g ⊤ (volume.restrict (ball x₀ r))).toReal *
        r ^ ((n : ℝ) / q) *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1 / q) := by
  have hle_enn : eLpNorm g (ENNReal.ofReal q) (volume.restrict (ball x₀ r)) ≤
      eLpNorm g ⊤ (volume.restrict (ball x₀ r)) *
        (volume (ball x₀ r)) ^ (1 / q) := by
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (f := g) (μ := volume.restrict (ball x₀ r))
      (le_top : ENNReal.ofReal q ≤ ⊤) (ENNReal.ofReal_pos.2 hq)
    simpa [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq.le] using hcmp
  have hne_top : eLpNorm g ⊤ (volume.restrict (ball x₀ r)) *
      (volume (ball x₀ r)) ^ (1 / q) ≠ ⊤ :=
    ENNReal.mul_ne_top hg.eLpNorm_lt_top.ne
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne)
  have hle_real := ENNReal.toReal_mono hne_top hle_enn
  have hvol1 : 0 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← measureReal_def,
    volume_real_ball_eq_pow_mul x₀ hr, Real.mul_rpow (pow_nonneg hr.le n) hvol1,
    ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le] at hle_real
  rwa [mul_one_div, ← mul_assoc] at hle_real

/-- **Lemma 2.5 (`thm:mvf`, Mean Value Property)** for `p : ℝ≥0∞` (`p ≥ 1`, `p > n / 2`),
extending `mean_value_property` to `p = ⊤`. -/
theorem mean_value_property_ennreal [NeZero n] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hpn : (n : ℝ≥0∞) / 2 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball 0 1) →
      IntegrableOn u (ball 0 1) volume →
      MemLp (fun x => max (Δ u x) 0) p (volume.restrict (ball 0 1)) →
      ⨍ x in ball 0 1, u x ∂volume ≤
        u 0 + C *
          (eLpNorm (fun x => max (Δ u x) 0) p (volume.restrict (ball 0 1))).toReal := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    set q : ℝ := (n : ℝ) + 1
    have hq1 : 1 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    have hqn : (n : ℝ) / 2 < q := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨C₀, hC₀1, hmv₀⟩ := mean_value_property (n := n) hq1 hqn
    set V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    set C : ℝ := max 1 (C₀ * V₁ ^ (1 / q))
    refine ⟨C, le_max_left _ _, fun u hu hu_int hΔ => ?_⟩
    have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
      ⟨by simp [measure_ball_lt_top]⟩
    have hΔ_q : MemLp (fun x => max (Δ u x) 0) (ENNReal.ofReal q)
        (volume.restrict (ball 0 1)) :=
      hΔ.mono_exponent le_top
    have hmv_q := hmv₀ u hu hu_int hΔ_q
    have hnorm := toReal_eLpNorm_ofReal_le_top_mul hq0 zero_lt_one hΔ
    rw [Real.one_rpow, mul_one] at hnorm
    have h1 : C₀ * (eLpNorm (fun x => max (Δ u x) 0) (ENNReal.ofReal q)
        (volume.restrict (ball 0 1))).toReal ≤
        C * (eLpNorm (fun x => max (Δ u x) 0) ⊤
          (volume.restrict (ball 0 1))).toReal := by
      calc C₀ * (eLpNorm (fun x => max (Δ u x) 0) (ENNReal.ofReal q)
              (volume.restrict (ball 0 1))).toReal
          ≤ C₀ * ((eLpNorm (fun x => max (Δ u x) 0) ⊤
                (volume.restrict (ball 0 1))).toReal * V₁ ^ (1 / q)) :=
              mul_le_mul_of_nonneg_left hnorm (by linarith)
        _ = (C₀ * V₁ ^ (1 / q)) * (eLpNorm (fun x => max (Δ u x) 0) ⊤
                (volume.restrict (ball 0 1))).toReal := by ring
        _ ≤ C * (eLpNorm (fun x => max (Δ u x) 0) ⊤
                (volume.restrict (ball 0 1))).toReal :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg
    linarith
  · have hp_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
    have hp1_real : 1 ≤ p.toReal := by
      simpa [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp1
    have hpn_real : (n : ℝ) / 2 < p.toReal := by
      have h := ENNReal.toReal_strict_mono hp_top hpn
      simpa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] using h
    obtain ⟨C, hC1, hmv⟩ := mean_value_property (n := n) hp1_real hpn_real
    refine ⟨C, hC1, fun u hu hu_int hΔ => ?_⟩
    have hΔ' : MemLp (fun x => max (Δ u x) 0) (ENNReal.ofReal p.toReal)
        (volume.restrict (ball 0 1)) := by rwa [hp_ofReal]
    have hmv' := hmv u hu hu_int hΔ'
    rwa [hp_ofReal] at hmv'

/-- Scaled and translated **Lemma 2.5 (`thm:mvf`, Mean Value Property)** for `p : ℝ≥0∞`
(`p ≥ 1`, `p > n / 2`) on any ball `B_r(x₀)` (`0 < r`), extending `mean_value_property_ball` to
`p = ⊤`. -/
theorem mean_value_property_ball_ennreal [NeZero n] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hpn : (n : ℝ≥0∞) / 2 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      ContDiffOn ℝ 2 u (ball x₀ r) →
      IntegrableOn u (ball x₀ r) volume →
      MemLp (fun x => max (Δ u x) 0) p (volume.restrict (ball x₀ r)) →
      ⨍ x in ball x₀ r, u x ∂volume ≤
        u x₀ + C * r ^ (if p = ⊤ then (2 : ℝ) else 2 - (n : ℝ) / p.toReal) *
          (eLpNorm (fun x => max (Δ u x) 0) p (volume.restrict (ball x₀ r))).toReal := by
  by_cases hp_top : p = ⊤
  · simp only [eq_true hp_top, ite_true]
    subst hp_top
    set q : ℝ := (n : ℝ) + 1
    have hq1 : 1 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    have hqn : (n : ℝ) / 2 < q := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨C₀, hC₀1, hmv₀⟩ := mean_value_property_ball (n := n) hq1 hqn
    set V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    set C : ℝ := max 1 (C₀ * V₁ ^ (1 / q))
    refine ⟨C, le_max_left _ _, fun u x₀ r hr hu hu_int hΔ => ?_⟩
    have : IsFiniteMeasure (volume.restrict (ball x₀ r)) := ⟨by simp [measure_ball_lt_top]⟩
    have hΔ_q : MemLp (fun x => max (Δ u x) 0) (ENNReal.ofReal q)
        (volume.restrict (ball x₀ r)) :=
      hΔ.mono_exponent le_top
    have hmv_q := hmv₀ u x₀ hr hu hu_int hΔ_q
    have hnorm := toReal_eLpNorm_ofReal_le_top_mul hq0 hr hΔ
    have hr_exp : r ^ (2 - (n : ℝ) / q) * r ^ ((n : ℝ) / q) = r ^ (2 : ℝ) := by
      rw [← Real.rpow_add hr, sub_add_cancel]
    have hcoeff_nn : 0 ≤ C₀ * r ^ (2 - (n : ℝ) / q) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg hr.le _)
    have hr2_nn : 0 ≤ r ^ (2 : ℝ) := Real.rpow_nonneg hr.le _
    have h1 : C₀ * r ^ (2 - (n : ℝ) / q) *
        (eLpNorm (fun x => max (Δ u x) 0) (ENNReal.ofReal q)
          (volume.restrict (ball x₀ r))).toReal ≤
        C * r ^ (2 : ℝ) *
          (eLpNorm (fun x => max (Δ u x) 0) ⊤
            (volume.restrict (ball x₀ r))).toReal := by
      calc C₀ * r ^ (2 - (n : ℝ) / q) *
              (eLpNorm (fun x => max (Δ u x) 0) (ENNReal.ofReal q)
                (volume.restrict (ball x₀ r))).toReal
          ≤ C₀ * r ^ (2 - (n : ℝ) / q) *
              ((eLpNorm (fun x => max (Δ u x) 0) ⊤
                (volume.restrict (ball x₀ r))).toReal * r ^ ((n : ℝ) / q) *
                V₁ ^ (1 / q)) :=
              mul_le_mul_of_nonneg_left hnorm hcoeff_nn
        _ = (C₀ * V₁ ^ (1 / q)) * (r ^ (2 - (n : ℝ) / q) * r ^ ((n : ℝ) / q)) *
              (eLpNorm (fun x => max (Δ u x) 0) ⊤
                (volume.restrict (ball x₀ r))).toReal := by ring
        _ = (C₀ * V₁ ^ (1 / q)) * r ^ (2 : ℝ) *
              (eLpNorm (fun x => max (Δ u x) 0) ⊤
                (volume.restrict (ball x₀ r))).toReal := by rw [hr_exp]
        _ ≤ C * r ^ (2 : ℝ) *
              (eLpNorm (fun x => max (Δ u x) 0) ⊤
                (volume.restrict (ball x₀ r))).toReal :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) hr2_nn)
                ENNReal.toReal_nonneg
    linarith
  · simp only [eq_false hp_top, ite_false]
    have hp_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
    have hp1_real : 1 ≤ p.toReal := by
      simpa [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp1
    have hpn_real : (n : ℝ) / 2 < p.toReal := by
      have h := ENNReal.toReal_strict_mono hp_top hpn
      simpa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] using h
    obtain ⟨C, hC1, hmv⟩ := mean_value_property_ball (n := n) hp1_real hpn_real
    refine ⟨C, hC1, fun u x₀ r hr hu hu_int hΔ => ?_⟩
    have hΔ' : MemLp (fun x => max (Δ u x) 0) (ENNReal.ofReal p.toReal)
        (volume.restrict (ball x₀ r)) := by rwa [hp_ofReal]
    have hmv' := hmv u x₀ hr hu hu_int hΔ'
    rwa [hp_ofReal] at hmv'

end Section2

end Papers.arxiv_2401_14638
