module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Gonzalez Martinez, Juan Ricardo
   Muñoz, "Feedback boundary stabilization for the Hirota-Satsuma system with time-delay",
   arXiv:2408.15705, https://arxiv.org/abs/2408.15705. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15705.KatoSpace
public import Papers.arxiv_2408_15705.LinearSemigroup

import PaperLib.Analysis.Sobolev.IntervalDirichletCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Kato Smoothing and Asymmetric Morawetz Multiplier Estimates

This module establishes the Morawetz multiplier identities, explicit Kato smoothing bound, and
continuous linear Kato smoothing operator for the linearized delayed Hirota–Satsuma system
(`arXiv:2408.15705v2`, Section 2.1, Proposition `pr:Kato`, `\eqref{eq:Kato2}`):

1. **Affine Morawetz multiplier identity**: proves `morawetz_affine_combo_identity` on
   `hsGeneratorDomain L α β h` by differentiating spatial bilinear forms with affine weights
   $(c_{0u} + c_{1u} x) u^2$ and $(c_{0v} + c_{1v} x) v^2$ along classical orbits.
2. **Asymmetric Morawetz identity and Kato smoothing (`pr:Kato`, `\eqref{eq:Kato2}`)**: specializes
   to multipliers $(L - x) u$ and $x v$ in `morawetz_identity_of_mem_domain`, derives the explicit
   smoothing constant `katoSmoothingConst L α β` and $H^1_0(0, L)$ bound
   `setIntegral_norm_gradient_sq_le_of_mem_domain` on $D(A)$, and constructs the continuous linear
   Kato smoothing operator `linearKatoCLM : HirotaSatsumaState L β h →L[ℝ] KatoSpace L T` with
   `linearKatoCLM_traj_apply`, `linearKatoCLM_isZeroBoundary`,
   `norm_spatialDeriv_linearKatoCLM_sq_le`, and `norm_linearKatoCLM_le`.

## Main declarations

* `Papers.«arxiv-2408.15705».katoSmoothingConst`,
  `Papers.«arxiv-2408.15705».katoSmoothingConst_pos`,
  `Papers.«arxiv-2408.15705».morawetz_identity_of_mem_domain`,
  `Papers.«arxiv-2408.15705».setIntegral_norm_gradient_sq_le_of_mem_domain`: asymmetric Morawetz
  identity and $H^1_0(0, L)$ smoothing estimate on $D(A)$.
* `Papers.«arxiv-2408.15705».linearKatoCLM`,
  `Papers.«arxiv-2408.15705».linearKatoCLM_traj_apply`,
  `Papers.«arxiv-2408.15705».linearKatoCLM_isZeroBoundary`,
  `Papers.«arxiv-2408.15705».norm_spatialDeriv_linearKatoCLM_sq_le`,
  `Papers.«arxiv-2408.15705».norm_linearKatoCLM_le`: continuous linear Kato smoothing operator
  $H \to \mathcal{B}$ and its norm and zero-Dirichlet-trace properties.

## Source correspondence

* `main.tex` (`arXiv:2408.15705v2`):
  * Proposition `pr:Kato` (`\label{eq:Kato2}`): `katoSmoothingConst`,
    `morawetz_identity_of_mem_domain`, `setIntegral_norm_gradient_sq_le_of_mem_domain`,
    `linearKatoCLM`, `linearKatoCLM_traj_apply`, `linearKatoCLM_isZeroBoundary`,
    `norm_spatialDeriv_linearKatoCLM_sq_le`, and `norm_linearKatoCLM_le`.

## Source notes

* In `arXiv:2408.15705v2` (`main.tex:399`), the Kato smoothing constant uses the unweighted trace
  constant from `\eqref{eq:Katotr0}`; here `katoSmoothingConst` carries the exact dissipation
  factor `1 / (2 * dissipationConst α β)`.
-/

public section

noncomputable section

open Filter IntervalSobolev MeasureTheory Set TauCeti TauCeti.Semigroups TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace LinearPMap Real Topology

namespace Papers.arxiv_2408_15705

section BilinearAndOrbitHelpers

/-- Squared $L^2(a, b)$ norm equals the integral of the squared pointwise representative. -/
theorem setIntegral_sq_eq_norm_sq {a b : ℝ} (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∫ x in Ioo a b, (f x) ^ 2 = ‖f‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq f]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])

private lemma setIntegral_abs_mul_le_norm_mul_norm {a b : ℝ}
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∫ x in Ioo a b, ‖f x‖ * ‖g x‖ ≤ ‖f‖ * ‖g‖ := by
  let μΩ := volume.restrict (Ioo a b)
  let f₁ : Lp ℝ 2 μΩ := (Lp.memLp f).norm.toLp _
  let f₂ : Lp ℝ 2 μΩ := (Lp.memLp g).norm.toLp _
  have hf₁ : ‖f‖ = ‖f₁‖ := by
    dsimp only [f₁]; rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
  have hf₂ : ‖g‖ = ‖f₂‖ := by
    dsimp only [f₂]; rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
  have hinner : ∫ x in Ioo a b, ‖f x‖ * ‖g x‖ = ⟪f₁, f₂⟫_ℝ := by
    rw [L2.inner_def]; change ∫ x, ‖f x‖ * ‖g x‖ ∂μΩ = ∫ x, ⟪f₁ x, f₂ x⟫_ℝ ∂μΩ
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x h1 h2
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    dsimp only [f₁, f₂]; rw [h1, h2, mul_comm]
  rw [hinner, hf₁, hf₂]; exact real_inner_le_norm f₁ f₂

/-- Integrability of a bounded weight times two $L^2(a, b)$ functions. -/
theorem integrable_weighted_mul {a b : ℝ} (w : ℝ → ℝ) (C : ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioo a b)))
    (hw_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), ‖w x‖ ≤ C)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    Integrable (fun x ↦ w x * f x * g x) (volume.restrict (Ioo a b)) := by
  refine (((Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm).const_mul C).mono'
    ((hw_meas.mul (Lp.aestronglyMeasurable f)).mul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [hw_bound] with x hx
  rw [norm_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Continuous symmetric bilinear form $(f, g) \mapsto \int_a^b w(x) f(x) g(x)\,dx$ on $L^2(a, b)$
for an essentially bounded measurable weight $w$. -/
def weightedL2Bilinear {a b : ℝ} (w : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioo a b)))
    (hw_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), ‖w x‖ ≤ C) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ ∫ x in Ioo a b, w x * f x * g x
          map_add' := fun g₁ g₂ ↦ by
            have hcongr : ∫ x in Ioo a b, w x * f x * (g₁ + g₂) x =
                ∫ x in Ioo a b, (w x * f x * g₁ x + w x * f x * g₂ x) := by
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_add g₁ g₂] with x hx; rw [hx, Pi.add_apply]; ring
            rw [hcongr, integral_add (integrable_weighted_mul w C hw_meas hw_bound f g₁)
              (integrable_weighted_mul w C hw_meas hw_bound f g₂)]
          map_smul' := fun r g ↦ by
            rw [RingHom.id_apply, smul_eq_mul, ← MeasureTheory.integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul r g] with x hx
            rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
      map_add' := fun f₁ f₂ ↦ by
        ext g; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have hcongr : ∫ x in Ioo a b, w x * (f₁ + f₂) x * g x =
            ∫ x in Ioo a b, (w x * f₁ x * g x + w x * f₂ x * g x) := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add f₁ f₂] with x hx; rw [hx, Pi.add_apply]; ring
        rw [hcongr, integral_add (integrable_weighted_mul w C hw_meas hw_bound f₁ g)
          (integrable_weighted_mul w C hw_meas hw_bound f₂ g)]
      map_smul' := fun r f ↦ by
        ext g; simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul]
        rw [← MeasureTheory.integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r f] with x hx; rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
    C fun f g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [mul_assoc]
      calc ‖∫ x in Ioo a b, w x * f x * g x‖
          ≤ ∫ x in Ioo a b, ‖w x * f x * g x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ioo a b, C * (‖f x‖ * ‖g x‖) := by
            refine integral_mono_ae (integrable_weighted_mul w C hw_meas hw_bound f g).norm
              (((Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm).const_mul C) ?_
            filter_upwards [hw_bound] with x hx
            rw [norm_mul, norm_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = C * ∫ x in Ioo a b, ‖f x‖ * ‖g x‖ := MeasureTheory.integral_const_mul _ _
        _ ≤ C * (‖f‖ * ‖g‖) :=
            mul_le_mul_of_nonneg_left (setIntegral_abs_mul_le_norm_mul_norm f g) hC

/-- Evaluation formula for `weightedL2Bilinear`. -/
theorem weightedL2Bilinear_apply {a b : ℝ} (w : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioo a b)))
    (hw_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), ‖w x‖ ≤ C)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    weightedL2Bilinear w C hC hw_meas hw_bound f g = ∫ x in Ioo a b, w x * f x * g x :=
  LinearMap.mkContinuous₂_apply _ (fun f' g' ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [mul_assoc]
    calc ‖∫ x in Ioo a b, w x * f' x * g' x‖
        ≤ ∫ x in Ioo a b, ‖w x * f' x * g' x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioo a b, C * (‖f' x‖ * ‖g' x‖) := by
          refine integral_mono_ae (integrable_weighted_mul w C hw_meas hw_bound f' g').norm
            (((Lp.memLp f').norm.integrable_mul (Lp.memLp g').norm).const_mul C) ?_
          filter_upwards [hw_bound] with x hx
          rw [norm_mul, norm_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = C * ∫ x in Ioo a b, ‖f' x‖ * ‖g' x‖ := MeasureTheory.integral_const_mul _ _
      _ ≤ C * (‖f'‖ * ‖g'‖) :=
          mul_le_mul_of_nonneg_left (setIntegral_abs_mul_le_norm_mul_norm f' g') hC) f g

/-- Symmetry of `weightedL2Bilinear`. -/
theorem weightedL2Bilinear_symm {a b : ℝ} (w : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioo a b)))
    (hw_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), ‖w x‖ ≤ C)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    weightedL2Bilinear w C hC hw_meas hw_bound f g =
      weightedL2Bilinear w C hC hw_meas hw_bound g f := by
  simp only [weightedL2Bilinear_apply]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

/-- Product rule for $\frac{1}{2} B(f(t), f(t))$ for a symmetric continuous bilinear form $B$. -/
theorem hasDerivAt_half_weighted_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x)
    {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * B (f s) (f s)) (B (f t) f') t := by
  have h1 : HasDerivAt (fun s ↦ B (f s)) (B f') t :=
    B.hasFDerivAt.comp_hasDerivAt t hf
  convert (h1.clm_apply hf).const_mul (1 / 2) using 1
  rw [hsymm f' (f t)]
  ring

private lemma hsGenerator_realOperator_eq'
    {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) (t : ℝ) :
    hsGenerator L α β h
        ⟨(hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t
          (U₀ : HirotaSatsumaState L β h),
          hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t⟩ =
      (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t
        (hsGenerator L α β h ⟨(U₀ : HirotaSatsumaState L β h), U₀.2⟩) := by
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let U₀' : S.domain := ⟨(U₀ : HirotaSatsumaState L β h),
    (hsSemigroup_domain L α β h hcond).symm ▸ U₀.2⟩
  have hmap := S.realOperator_generator_map (s := t) U₀'
  have hL := LinearPMap.congr_fun (hsSemigroup_generator L α β h hcond)
    (by rw [S.generator_domain]; exact S.realOperator_mem_domain U₀'.property)
    (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)
  have hR := LinearPMap.congr_fun (hsSemigroup_generator L α β h hcond)
    (by rw [S.generator_domain]; exact U₀'.property) U₀.2
  rwa [hL, hR] at hmap

private lemma hasDerivAt_realOperator_mem_domain
    {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
        (U₀ : HirotaSatsumaState L β h))
      (hsGenerator L α β h
        ⟨(hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t
          (U₀ : HirotaSatsumaState L β h),
          hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t⟩) t := by
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  let U₀' : S.domain := ⟨(U₀ : HirotaSatsumaState L β h),
    (hsSemigroup_domain L α β h hcond).symm ▸ U₀.2⟩
  have horbit := (S.realOperator_hasDerivWithinAt_Ici U₀' ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hgen_eq : S.generator ⟨S.realOperator t (U₀' : HirotaSatsumaState L β h),
      by rw [S.generator_domain]; exact S.realOperator_mem_domain U₀'.property⟩ =
      hsGenerator L α β h ⟨S.realOperator t (U₀ : HirotaSatsumaState L β h), hUt⟩ :=
    LinearPMap.congr_fun (hsSemigroup_generator L α β h hcond)
      (by rw [S.generator_domain]; exact S.realOperator_mem_domain U₀'.property) hUt
  rwa [hgen_eq] at horbit

private lemma hasDerivAt_realOperator_u {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
        (U₀ : HirotaSatsumaState L β h)).u)
      ((1 / 2 : ℝ) • thirdDerivLpL 0 L
        (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))) t := by
  simpa only [Function.comp_def, HirotaSatsumaState.uCLM_apply, hsGenerator_u] using
    HirotaSatsumaState.uCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_realOperator_mem_domain hcond U₀ ht)

private lemma hasDerivAt_realOperator_v {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
        (U₀ : HirotaSatsumaState L β h)).v)
      (-(thirdDerivLpL 0 L
        (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)))) t := by
  simpa only [Function.comp_def, HirotaSatsumaState.vCLM_apply, hsGenerator_v] using
    HirotaSatsumaState.vCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_realOperator_mem_domain hcond U₀ ht)

private lemma hasDerivAt_realOperator_z {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
        (U₀ : HirotaSatsumaState L β h)).z)
      (-(1 / h) • W1p.gradient
        (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))) t := by
  simpa only [Function.comp_def, HirotaSatsumaState.zCLM_apply, hsGenerator_z] using
    HirotaSatsumaState.zCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_realOperator_mem_domain hcond U₀ ht)

private lemma continuous_orbit_u {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (W : HirotaSatsumaState L β h) :
    Continuous fun t : ℝ ↦
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t W).u := by
  simpa only [Function.comp_def, HirotaSatsumaState.uCLM_apply] using
    HirotaSatsumaState.uCLM.continuous.comp
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.continuous_realOperator_apply W)

private lemma continuous_orbit_v {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (W : HirotaSatsumaState L β h) :
    Continuous fun t : ℝ ↦
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t W).v := by
  simpa only [Function.comp_def, HirotaSatsumaState.vCLM_apply] using
    HirotaSatsumaState.vCLM.continuous.comp
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.continuous_realOperator_apply W)

private lemma continuous_orbit_z {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (W : HirotaSatsumaState L β h) :
    Continuous fun t : ℝ ↦
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t W).z := by
  simpa only [Function.comp_def, HirotaSatsumaState.zCLM_apply] using
    HirotaSatsumaState.zCLM.continuous.comp
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.continuous_realOperator_apply W)

private lemma continuous_orbit_of_norm_bound' {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (lift : ℝ → E) (f₁ f₂ : ℝ → F) (C D : ℝ)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hbound : ∀ t s, ‖lift t - lift s‖ ≤ C * (‖f₁ t - f₁ s‖ + D * ‖f₂ t - f₂ s‖)) :
    Continuous lift := by
  rw [continuous_iff_continuousAt]; intro s; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht1 := tendsto_iff_norm_sub_tendsto_zero.mp (hf₁.continuousAt (x := s))
  have ht2 := tendsto_iff_norm_sub_tendsto_zero.mp (hf₂.continuousAt (x := s))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero, add_zero] using (ht1.add (ht2.const_mul D)).const_mul C)
    (fun _ ↦ norm_nonneg _) fun t ↦ hbound t s

private lemma continuous_hsLiftU_orbit' {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) :
    Continuous fun t : ℝ ↦
      hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t) := by
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let U := fun t ↦ S.realOperator t (U₀ : HirotaSatsumaState L β h)
  let V := fun t ↦ S.realOperator t (hsGenerator L α β h ⟨(U₀ : HirotaSatsumaState L β h), U₀.2⟩)
  let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  obtain ⟨C, -, hCbound⟩ := exists_norm_intervalH3_le_add_norm_thirdDerivLpL (Fact.out : 0 < L)
  refine continuous_orbit_of_norm_bound' (fun t ↦ hsLiftU (hUt t))
    (fun t ↦ (U t).u) (fun t ↦ (V t).u) C 2 (continuous_orbit_u hcond _)
    (continuous_orbit_u hcond _) fun t s ↦ ?_
  have hd3 : ∀ r : ℝ, thirdDerivLpL 0 L (hsLiftU (hUt r)) = (2 : ℝ) • (V r).u := fun r ↦ by
    have hr : (1 / 2 : ℝ) • thirdDerivLpL 0 L (hsLiftU (hUt r)) = (V r).u := by
      rw [← hsGenerator_u L α β h ⟨U r, hUt r⟩]
      exact congrArg HirotaSatsumaState.u (hsGenerator_realOperator_eq' hcond U₀ r)
    rw [← hr, smul_smul]; norm_num
  have hb := hCbound (hsLiftU (hUt t) - hsLiftU (hUt s))
  rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply, value_hsLiftU, value_hsLiftU,
    map_sub, hd3 t, hd3 s, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)] at hb
  exact hb

private lemma continuous_hsLiftV_orbit' {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) :
    Continuous fun t : ℝ ↦
      hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t) := by
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let U := fun t ↦ S.realOperator t (U₀ : HirotaSatsumaState L β h)
  let V := fun t ↦ S.realOperator t (hsGenerator L α β h ⟨(U₀ : HirotaSatsumaState L β h), U₀.2⟩)
  let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  obtain ⟨C, -, hCbound⟩ := exists_norm_intervalH3_le_add_norm_thirdDerivLpL (Fact.out : 0 < L)
  refine continuous_orbit_of_norm_bound' (fun t ↦ hsLiftV (hUt t))
    (fun t ↦ (U t).v) (fun t ↦ (V t).v) C 1 (continuous_orbit_v hcond _)
    (continuous_orbit_v hcond _) fun t s ↦ ?_
  have hd3 : ∀ r : ℝ, thirdDerivLpL 0 L (hsLiftV (hUt r)) = -((V r).v) := fun r ↦ by
    have hr : -(thirdDerivLpL 0 L (hsLiftV (hUt r))) = (V r).v := by
      rw [← hsGenerator_v L α β h ⟨U r, hUt r⟩]
      exact congrArg HirotaSatsumaState.v (hsGenerator_realOperator_eq' hcond U₀ r)
    rw [← hr, neg_neg]
  have hb := hCbound (hsLiftV (hUt t) - hsLiftV (hUt s))
  rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply, value_hsLiftV, value_hsLiftV,
    map_sub, hd3 t, hd3 s, neg_sub_neg, norm_sub_rev ((V s).v) ((V t).v)] at hb
  simpa only [one_mul] using hb

private lemma continuous_hsLiftZ_orbit' {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) :
    Continuous fun t : ℝ ↦
      hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t) := by
  have hh0 : h ≠ 0 := (Fact.out : 0 < h).ne'
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let U := fun t ↦ S.realOperator t (U₀ : HirotaSatsumaState L β h)
  let V := fun t ↦ S.realOperator t (hsGenerator L α β h ⟨(U₀ : HirotaSatsumaState L β h), U₀.2⟩)
  let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  refine continuous_orbit_of_norm_bound' (fun t ↦ hsLiftZ (hUt t))
    (fun t ↦ (U t).z) (fun t ↦ (V t).z) 1 h (continuous_orbit_z hcond _)
    (continuous_orbit_z hcond _) fun t s ↦ ?_
  have hg : ∀ r : ℝ, W1p.gradient (hsLiftZ (hUt r)) = (-h) • (V r).z := fun r ↦ by
    have hr : -(1 / h) • W1p.gradient (hsLiftZ (hUt r)) = (V r).z := by
      rw [← hsGenerator_z L α β h ⟨U r, hUt r⟩]
      exact congrArg HirotaSatsumaState.z (hsGenerator_realOperator_eq' hcond U₀ r)
    rw [← hr, smul_smul, show -h * -(1 / h) = 1 by field_simp [hh0], one_smul]
  have hb := W1p.norm_le_norm_value_add_norm_gradient (hsLiftZ (hUt t) - hsLiftZ (hUt s))
  rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, value_hsLiftZ, value_hsLiftZ,
    W1p.gradient_sub, hg t, hg s, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (Fact.out : 0 < h)] at hb
  simpa only [one_mul] using hb

private lemma continuous_grad_hsLiftU_orbit
    {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) :
    Continuous fun t : ℝ ↦ W1p.gradient (Wkp.firstOrder 2
      (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))) := by
  convert (W1p.gradientL.continuous.comp (TauCeti.Wkp.firstOrderL 2).continuous).comp
    (continuous_hsLiftU_orbit' hcond U₀) using 1
  ext t; dsimp only [Function.comp_def]
  rw [W1p.gradientL_apply, TauCeti.Wkp.firstOrderL_apply]

private lemma continuous_grad_hsLiftV_orbit
    {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) :
    Continuous fun t : ℝ ↦ W1p.gradient (Wkp.firstOrder 2
      (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))) := by
  convert (W1p.gradientL.continuous.comp (TauCeti.Wkp.firstOrderL 2).continuous).comp
    (continuous_hsLiftV_orbit' hcond U₀) using 1
  ext t; dsimp only [Function.comp_def]
  rw [W1p.gradientL_apply, TauCeti.Wkp.firstOrderL_apply]

/-- Continuity of the right-endpoint trace $t \mapsto u_x(t, L)$ on $D(A)$. -/
theorem continuous_uxL_orbit {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) :
    Continuous fun t : ℝ ↦ derivRepH3L (Fact.out : 0 < L)
      (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
      ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩ := by
  simpa only [Function.comp_def, ContinuousMap.evalCLM_apply] using
    ((ContinuousMap.evalCLM ℝ ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩).continuous.comp
      (derivRepH3L (Fact.out : 0 < L)).continuous).comp (continuous_hsLiftU_orbit' hcond U₀)

/-- Continuity of the delay-endpoint trace $t \mapsto z(t, 1)$ on $D(A)$. -/
theorem continuous_z1_orbit {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) :
    Continuous fun t : ℝ ↦ W1p.intervalRepresentativeL zero_lt_one
      (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
      ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
  simpa only [Function.comp_def, ContinuousMap.evalCLM_apply] using
    ((ContinuousMap.evalCLM ℝ ⟨1, right_mem_Icc.2 zero_le_one⟩).continuous.comp
      (W1p.intervalRepresentativeL zero_lt_one).continuous).comp
      (continuous_hsLiftZ_orbit' hcond U₀)

/-- Continuity of the left-endpoint trace $t \mapsto v_x(t, 0)$ on $D(A)$. -/
theorem continuous_vx0_orbit {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) :
    Continuous fun t : ℝ ↦ derivRepH3L (Fact.out : 0 < L)
      (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
      ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩ := by
  simpa only [Function.comp_def, ContinuousMap.evalCLM_apply] using
    ((ContinuousMap.evalCLM ℝ ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩).continuous.comp
      (derivRepH3L (Fact.out : 0 < L)).continuous).comp (continuous_hsLiftV_orbit' hcond U₀)

/-- Symmetric continuous bilinear form `(f, g) ↦ ∫₀ᴸ (c₀ + c₁ x) f(x) g(x) dx` on `SpatialL2 L`. -/
def affineWeightBilinear (L c₀ c₁ : ℝ) [Fact (0 < L)] :
    SpatialL2 L →L[ℝ] SpatialL2 L →L[ℝ] ℝ :=
  weightedL2Bilinear (fun x ↦ c₀ + c₁ * x) (|c₀| + |c₁| * L)
    (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Fact.out : 0 < L).le))
    (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
      rw [Real.norm_eq_abs]
      calc |c₀ + c₁ * x| ≤ |c₀| + |c₁ * x| := abs_add_le _ _
        _ = |c₀| + |c₁| * |x| := by rw [abs_mul]
        _ ≤ |c₀| + |c₁| * L := by gcongr; rw [abs_of_pos hx.1]; exact hx.2.le)

/-- Evaluation formula for `affineWeightBilinear L c₀ c₁`. -/
theorem affineWeightBilinear_apply (L c₀ c₁ : ℝ) [Fact (0 < L)] (f g : SpatialL2 L) :
    affineWeightBilinear L c₀ c₁ f g = ∫ x in Ioo 0 L, (c₀ + c₁ * x) * f x * g x :=
  weightedL2Bilinear_apply _ _ _ _ _ f g

private lemma affineWeightBilinear_symm (L c₀ c₁ : ℝ) [Fact (0 < L)] (f g : SpatialL2 L) :
    affineWeightBilinear L c₀ c₁ f g = affineWeightBilinear L c₀ c₁ g f :=
  weightedL2Bilinear_symm _ _ _ _ _ f g

/-- Time derivative of `(1/2) ∫₀ᴸ (c₀ + c₁ x) u(t, x)² dx` along classical orbits in `D(A)`. -/
theorem hasDerivAt_half_affine_u {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) (c₀ c₁ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    let hL : 0 < L := Fact.out
    let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * affineWeightBilinear L c₀ c₁
        ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
          (U₀ : HirotaSatsumaState L β h)).u
        ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
          (U₀ : HirotaSatsumaState L β h)).u)
      ((1 / 2 : ℝ) * (-(1 / 2 : ℝ) * ((c₀ + c₁ * L) *
          (derivRepH3L hL (hsLiftU hUt) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2)) +
        (3 / 4 : ℝ) * c₁ * ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftU hUt))‖ ^ 2) t := by
  let hL : 0 < L := Fact.out
  let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  have hd := hasDerivAt_half_weighted_sq (affineWeightBilinear L c₀ c₁)
    (affineWeightBilinear_symm L c₀ c₁) (hasDerivAt_realOperator_u hcond U₀ ht)
  have hval : affineWeightBilinear L c₀ c₁
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t
        (U₀ : HirotaSatsumaState L β h)).u
      ((1 / 2 : ℝ) • thirdDerivLpL 0 L (hsLiftU hUt)) =
      (1 / 2 : ℝ) * (-(1 / 2 : ℝ) * ((c₀ + c₁ * L) *
          (derivRepH3L hL (hsLiftU hUt) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2)) +
        (3 / 4 : ℝ) * c₁ * ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftU hUt))‖ ^ 2 := by
    rw [affineWeightBilinear_apply]
    have hcongr : ∫ x in Ioo 0 L, (c₀ + c₁ * x) *
        ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t
          (U₀ : HirotaSatsumaState L β h)).u x *
        ((1 / 2 : ℝ) • thirdDerivLpL 0 L (hsLiftU hUt)) x =
        (1 / 2 : ℝ) * ∫ x in Ioo 0 L,
          (c₀ + c₁ * x) * Wkp.value 3 (hsLiftU hUt) x * thirdDerivLpL 0 L (hsLiftU hUt) x := by
      rw [← MeasureTheory.integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (thirdDerivLpL 0 L (hsLiftU hUt))] with x hx
      rw [← value_hsLiftU hUt, hx, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcongr, setIntegral_affine_mul_value_mul_thirdDerivLpL_of_mem_w1p0 hL c₀ c₁
      (firstOrder_hsLiftU_mem_w1p0 hUt), derivRep_hsLiftU_left hUt, setIntegral_sq_eq_norm_sq]; ring
  rwa [hval] at hd

/-- Time derivative of `(1/2) ∫₀ᴸ (c₀ + c₁ x) v(t, x)² dx` along classical orbits in `D(A)`. -/
theorem hasDerivAt_half_affine_v {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) (c₀ c₁ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    let hL : 0 < L := Fact.out
    let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * affineWeightBilinear L c₀ c₁
        ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
          (U₀ : HirotaSatsumaState L β h)).v
        ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
          (U₀ : HirotaSatsumaState L β h)).v)
      ((1 / 2 : ℝ) * ((c₀ + c₁ * L) *
            (derivRepH3L hL (hsLiftV hUt) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 -
          c₀ * (derivRepH3L hL (hsLiftV hUt) ⟨0, left_mem_Icc.2 hL.le⟩) ^ 2) -
        (3 / 2 : ℝ) * c₁ * ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftV hUt))‖ ^ 2) t := by
  let hL : 0 < L := Fact.out
  let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  have hd := hasDerivAt_half_weighted_sq (affineWeightBilinear L c₀ c₁)
    (affineWeightBilinear_symm L c₀ c₁) (hasDerivAt_realOperator_v hcond U₀ ht)
  have hval : affineWeightBilinear L c₀ c₁
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t
        (U₀ : HirotaSatsumaState L β h)).v
      (-(thirdDerivLpL 0 L (hsLiftV hUt))) =
      (1 / 2 : ℝ) * ((c₀ + c₁ * L) *
            (derivRepH3L hL (hsLiftV hUt) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 -
          c₀ * (derivRepH3L hL (hsLiftV hUt) ⟨0, left_mem_Icc.2 hL.le⟩) ^ 2) -
        (3 / 2 : ℝ) * c₁ * ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftV hUt))‖ ^ 2 := by
    rw [affineWeightBilinear_apply]
    have hcongr : ∫ x in Ioo 0 L, (c₀ + c₁ * x) *
        ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t
          (U₀ : HirotaSatsumaState L β h)).v x *
        (-(thirdDerivLpL 0 L (hsLiftV hUt))) x =
        -∫ x in Ioo 0 L,
          (c₀ + c₁ * x) * Wkp.value 3 (hsLiftV hUt) x * thirdDerivLpL 0 L (hsLiftV hUt) x := by
      rw [← integral_neg]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (thirdDerivLpL 0 L (hsLiftV hUt))] with x hx
      rw [← value_hsLiftV hUt, hx, Pi.neg_apply]; ring
    rw [hcongr, setIntegral_affine_mul_value_mul_thirdDerivLpL_of_mem_w1p0 hL c₀ c₁
      (firstOrder_hsLiftV_mem_w1p0 hUt), setIntegral_sq_eq_norm_sq]; ring
  rwa [hval] at hd

private lemma integrableOn_Ioo_of_continuous {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Ioo a b) volume :=
  hf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma norm_sq_toLp_Ioo {T : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ‖hf.toLp f‖ ^ 2 = ∫ t in Ioo 0 T, (f t) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (hf.toLp f)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht, Real.norm_eq_abs, sq_abs]

/-- **General affine Morawetz multiplier identity on `hsGeneratorDomain L α β h`**: integrates
$(c_{0u} + c_{1u} x) u u_t + (c_{0v} + c_{1v} x) v v_t$ over $(0, T) \times (0, L)$ along
classical orbits. -/
theorem morawetz_affine_combo_identity
    {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h)
    (c₀u c₁u c₀v c₁v : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (1 / 2 : ℝ) * ∫ x in Ioo 0 L,
        ((c₀u + c₁u * x) *
            (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
              (U₀ : HirotaSatsumaState L β h)).u x ^ 2 -
              ((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
          (c₀v + c₁v * x) *
            (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
              (U₀ : HirotaSatsumaState L β h)).v x ^ 2 -
              ((U₀ : HirotaSatsumaState L β h).v x) ^ 2)) =
      (3 / 4 : ℝ) * c₁u *
          (∫ t in Ioo 0 T,
            ‖W1p.gradient (Wkp.firstOrder 2
              (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)))‖ ^ 2) -
        (3 / 2 : ℝ) * c₁v *
          (∫ t in Ioo 0 T,
            ‖W1p.gradient (Wkp.firstOrder 2
              (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)))‖ ^ 2) -
        (1 / 4 : ℝ) * (c₀u + c₁u * L) *
          (∫ t in Ioo 0 T,
            (derivRepH3L (Fact.out : 0 < L)
              (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
              ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩) ^ 2) +
        (1 / 2 : ℝ) * (c₀v + c₁v * L) *
          (∫ t in Ioo 0 T,
            (derivRepH3L (Fact.out : 0 < L)
              (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
              ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩) ^ 2) -
        (1 / 2 : ℝ) * c₀v *
          (∫ t in Ioo 0 T,
            (derivRepH3L (Fact.out : 0 < L)
              (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
              ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩) ^ 2) := by
  let hL : 0 < L := Fact.out
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  let Bu := affineWeightBilinear L c₀u c₁u
  let Bv := affineWeightBilinear L c₀v c₁v
  let F : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * Bu (S.realOperator t (U₀ : HirotaSatsumaState L β h)).u
      (S.realOperator t (U₀ : HirotaSatsumaState L β h)).u +
    (1 / 2 : ℝ) * Bv (S.realOperator t (U₀ : HirotaSatsumaState L β h)).v
      (S.realOperator t (U₀ : HirotaSatsumaState L β h)).v
  let g₁ : ℝ → ℝ := fun t ↦ ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftU (hUt t)))‖ ^ 2
  let g₂ : ℝ → ℝ := fun t ↦ ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftV (hUt t)))‖ ^ 2
  let uxL : ℝ → ℝ := fun t ↦ (derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2
  let vxL : ℝ → ℝ := fun t ↦ (derivRepH3L hL (hsLiftV (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2
  let vx0 : ℝ → ℝ := fun t ↦ (derivRepH3L hL (hsLiftV (hUt t)) ⟨0, left_mem_Icc.2 hL.le⟩) ^ 2
  let F' : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) * c₁u * g₁ t - (3 / 2 : ℝ) * c₁v * g₂ t -
    (1 / 4 : ℝ) * (c₀u + c₁u * L) * uxL t + (1 / 2 : ℝ) * (c₀v + c₁v * L) * vxL t -
    (1 / 2 : ℝ) * c₀v * vx0 t
  have hF_cont : Continuous F := by
    have hu := continuous_orbit_u hcond (U₀ : HirotaSatsumaState L β h)
    have hv := continuous_orbit_v hcond (U₀ : HirotaSatsumaState L β h)
    exact (continuous_const.mul (Bu.isBoundedBilinearMap.continuous.comp (hu.prodMk hu))).add
      (continuous_const.mul (Bv.isBoundedBilinearMap.continuous.comp (hv.prodMk hv)))
  have hg₁_cont : Continuous g₁ := (continuous_grad_hsLiftU_orbit hcond U₀).norm.pow 2
  have hg₂_cont : Continuous g₂ := (continuous_grad_hsLiftV_orbit hcond U₀).norm.pow 2
  have huxL_cont : Continuous uxL := (continuous_uxL_orbit hcond U₀).pow 2
  have hvx0_cont : Continuous vx0 := (continuous_vx0_orbit hcond U₀).pow 2
  have hvxL_cont : Continuous vxL := by
    have := continuous_uxL_orbit hcond U₀; have := continuous_z1_orbit hcond U₀
    have hfun : vxL = fun t ↦ (α * derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩ +
        β * W1p.intervalRepresentativeL zero_lt_one (hsLiftZ (hUt t))
          ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 :=
      funext fun t ↦ by dsimp only [vxL]; rw [derivRep_hsLiftV_right (hUt t)]
    rw [hfun]; fun_prop
  have hF'_cont : Continuous F' := by dsimp only [F']; fun_prop
  have hF_der : ∀ t ∈ Ioo 0 T, HasDerivAt F (F' t) t := fun t ht ↦ by
    convert (hasDerivAt_half_affine_u hcond U₀ c₀u c₁u ht.1).add
      (hasDerivAt_half_affine_v hcond U₀ c₀v c₁v ht.1) using 1
    dsimp only [F', g₁, g₂, uxL, vxL, vx0]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hF_cont.continuousOn
    hF_der (hF'_cont.intervalIntegrable 0 T)
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo] at hftc
  have hi1 :=
    (integrableOn_Ioo_of_continuous (a := 0) (b := T) hg₁_cont).const_mul ((3 / 4 : ℝ) * c₁u)
  have hi2 :=
    (integrableOn_Ioo_of_continuous (a := 0) (b := T) hg₂_cont).const_mul ((3 / 2 : ℝ) * c₁v)
  have hi3 := (integrableOn_Ioo_of_continuous (a := 0) (b := T) huxL_cont).const_mul
    ((1 / 4 : ℝ) * (c₀u + c₁u * L))
  have hi4 := (integrableOn_Ioo_of_continuous (a := 0) (b := T) hvxL_cont).const_mul
    ((1 / 2 : ℝ) * (c₀v + c₁v * L))
  have hi5 := (integrableOn_Ioo_of_continuous (a := 0) (b := T) hvx0_cont).const_mul
    ((1 / 2 : ℝ) * c₀v)
  have hsplit : ∫ t in Ioo 0 T, F' t =
      (3 / 4 : ℝ) * c₁u * (∫ t in Ioo 0 T, g₁ t) - (3 / 2 : ℝ) * c₁v * (∫ t in Ioo 0 T, g₂ t) -
        (1 / 4 : ℝ) * (c₀u + c₁u * L) * (∫ t in Ioo 0 T, uxL t) +
        (1 / 2 : ℝ) * (c₀v + c₁v * L) * (∫ t in Ioo 0 T, vxL t) -
        (1 / 2 : ℝ) * c₀v * (∫ t in Ioo 0 T, vx0 t) := by
    have hs1 := integral_sub hi1 hi2
    have hs2 := integral_sub (hi1.sub hi2) hi3
    have hs3 := integral_add ((hi1.sub hi2).sub hi3) hi4
    have hs4 := integral_sub (((hi1.sub hi2).sub hi3).add hi4) hi5
    simp only [Pi.sub_apply, Pi.add_apply, MeasureTheory.integral_const_mul] at hs1 hs2 hs3 hs4
    change ∫ t in Ioo 0 T,
      ((((3 / 4 : ℝ) * c₁u * g₁ t - (3 / 2 : ℝ) * c₁v * g₂ t) -
        (1 / 4 : ℝ) * (c₀u + c₁u * L) * uxL t) +
        (1 / 2 : ℝ) * (c₀v + c₁v * L) * vxL t) -
        (1 / 2 : ℝ) * c₀v * vx0 t = _
    linarith
  have hint_aff : ∀ (c₀ c₁ : ℝ) (f g : SpatialL2 L),
      Integrable (fun x ↦ (c₀ + c₁ * x) * f x * g x) (volume.restrict (Ioo 0 L)) := by
    intro c₀ c₁ f g
    refine integrable_weighted_mul (fun x ↦ c₀ + c₁ * x) (|c₀| + |c₁| * L) (by fun_prop) ?_ f g
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul, abs_of_pos hx.1]
    exact mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg _)
  have hdiff : F T - F 0 = (1 / 2 : ℝ) * ∫ x in Ioo 0 L,
      ((c₀u + c₁u * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).u x) ^ 2 -
          ((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
        (c₀v + c₁v * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).v x) ^ 2 -
          ((U₀ : HirotaSatsumaState L β h).v x) ^ 2)) := by
    dsimp only [F]
    rw [S.realOperator_zero_apply, affineWeightBilinear_apply, affineWeightBilinear_apply,
      affineWeightBilinear_apply, affineWeightBilinear_apply]
    have hbuT := hint_aff c₀u c₁u
      (S.realOperator T (U₀ : HirotaSatsumaState L β h)).u
      (S.realOperator T (U₀ : HirotaSatsumaState L β h)).u
    have hbvT := hint_aff c₀v c₁v
      (S.realOperator T (U₀ : HirotaSatsumaState L β h)).v
      (S.realOperator T (U₀ : HirotaSatsumaState L β h)).v
    have hbu0 := hint_aff c₀u c₁u (U₀ : HirotaSatsumaState L β h).u
      (U₀ : HirotaSatsumaState L β h).u
    have hbv0 := hint_aff c₀v c₁v (U₀ : HirotaSatsumaState L β h).v
      (U₀ : HirotaSatsumaState L β h).v
    have hsumT : ((1 / 2 : ℝ) * ∫ x in Ioo 0 L,
          (c₀u + c₁u * x) * ((S.realOperator T (U₀ : HirotaSatsumaState L β h)).u x) *
            ((S.realOperator T (U₀ : HirotaSatsumaState L β h)).u x)) +
        ((1 / 2 : ℝ) * ∫ x in Ioo 0 L,
          (c₀v + c₁v * x) * ((S.realOperator T (U₀ : HirotaSatsumaState L β h)).v x) *
            ((S.realOperator T (U₀ : HirotaSatsumaState L β h)).v x)) =
        (1 / 2 : ℝ) * ∫ x in Ioo 0 L,
          ((c₀u + c₁u * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).u x) ^ 2) +
            (c₀v + c₁v * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).v x) ^ 2)) := by
      have hadd := integral_add hbuT hbvT
      have hcongr : ∫ x in Ioo 0 L,
          ((c₀u + c₁u * x) * ((S.realOperator T (U₀ : HirotaSatsumaState L β h)).u x) *
              ((S.realOperator T (U₀ : HirotaSatsumaState L β h)).u x) +
            (c₀v + c₁v * x) * ((S.realOperator T (U₀ : HirotaSatsumaState L β h)).v x) *
              ((S.realOperator T (U₀ : HirotaSatsumaState L β h)).v x)) =
          ∫ x in Ioo 0 L,
            ((c₀u + c₁u * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).u x) ^ 2) +
              (c₀v + c₁v * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).v x) ^ 2)) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      rw [← mul_add (1 / 2 : ℝ), ← hadd, hcongr]
    have hsum0 : ((1 / 2 : ℝ) * ∫ x in Ioo 0 L,
          (c₀u + c₁u * x) * ((U₀ : HirotaSatsumaState L β h).u x) *
            ((U₀ : HirotaSatsumaState L β h).u x)) +
        ((1 / 2 : ℝ) * ∫ x in Ioo 0 L,
          (c₀v + c₁v * x) * ((U₀ : HirotaSatsumaState L β h).v x) *
            ((U₀ : HirotaSatsumaState L β h).v x)) =
        (1 / 2 : ℝ) * ∫ x in Ioo 0 L,
          ((c₀u + c₁u * x) * (((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
            (c₀v + c₁v * x) * (((U₀ : HirotaSatsumaState L β h).v x) ^ 2)) := by
      have hadd := integral_add hbu0 hbv0
      have hcongr : ∫ x in Ioo 0 L,
          ((c₀u + c₁u * x) * ((U₀ : HirotaSatsumaState L β h).u x) *
              ((U₀ : HirotaSatsumaState L β h).u x) +
            (c₀v + c₁v * x) * ((U₀ : HirotaSatsumaState L β h).v x) *
              ((U₀ : HirotaSatsumaState L β h).v x)) =
          ∫ x in Ioo 0 L,
            ((c₀u + c₁u * x) * (((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
              (c₀v + c₁v * x) * (((U₀ : HirotaSatsumaState L β h).v x) ^ 2)) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      rw [← mul_add (1 / 2 : ℝ), ← hadd, hcongr]
    have hintT : Integrable (fun x ↦
        (c₀u + c₁u * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).u x) ^ 2) +
          (c₀v + c₁v * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).v x) ^ 2))
        (volume.restrict (Ioo 0 L)) := by
      refine (hbuT.add hbvT).congr (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.add_apply]; ring
    have hint0 : Integrable (fun x ↦
        (c₀u + c₁u * x) * (((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
          (c₀v + c₁v * x) * (((U₀ : HirotaSatsumaState L β h).v x) ^ 2))
        (volume.restrict (Ioo 0 L)) := by
      refine (hbu0.add hbv0).congr (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.add_apply]; ring
    have hsub : (∫ x in Ioo 0 L,
        ((c₀u + c₁u * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).u x) ^ 2) +
          (c₀v + c₁v * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).v x) ^ 2))) -
        (∫ x in Ioo 0 L,
          ((c₀u + c₁u * x) * (((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
            (c₀v + c₁v * x) * (((U₀ : HirotaSatsumaState L β h).v x) ^ 2))) =
        ∫ x in Ioo 0 L,
          ((c₀u + c₁u * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).u x) ^ 2 -
              ((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
            (c₀v + c₁v * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).v x) ^ 2 -
              ((U₀ : HirotaSatsumaState L β h).v x) ^ 2)) := by
      have hsub1 := integral_sub hintT hint0
      have hcongr : ∫ x in Ioo 0 L,
          (((c₀u + c₁u * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).u x) ^ 2) +
              (c₀v + c₁v * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).v x) ^ 2)) -
            ((c₀u + c₁u * x) * (((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
              (c₀v + c₁v * x) * (((U₀ : HirotaSatsumaState L β h).v x) ^ 2))) =
          ∫ x in Ioo 0 L,
            ((c₀u + c₁u * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).u x) ^ 2 -
                ((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
              (c₀v + c₁v * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).v x) ^ 2 -
                ((U₀ : HirotaSatsumaState L β h).v x) ^ 2)) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      linarith [hsub1, hcongr]
    have h12 : (1 / 2 : ℝ) * (∫ x in Ioo 0 L,
          ((c₀u + c₁u * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).u x) ^ 2) +
            (c₀v + c₁v * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).v x) ^ 2))) -
        (1 / 2 : ℝ) * (∫ x in Ioo 0 L,
          ((c₀u + c₁u * x) * (((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
            (c₀v + c₁v * x) * (((U₀ : HirotaSatsumaState L β h).v x) ^ 2))) =
        (1 / 2 : ℝ) * ((∫ x in Ioo 0 L,
          ((c₀u + c₁u * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).u x) ^ 2) +
            (c₀v + c₁v * x) * (((S.realOperator T (U₀ : HirotaSatsumaState L β h)).v x) ^ 2))) -
          (∫ x in Ioo 0 L,
            ((c₀u + c₁u * x) * (((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
              (c₀v + c₁v * x) * (((U₀ : HirotaSatsumaState L β h).v x) ^ 2)))) :=
      (mul_sub _ _ _).symm
    linarith [hsumT, hsum0, h12, hsub]
  rw [hdiff, hsplit] at hftc; exact hftc.symm

/-- Spatial endpoint difference bound for bounded nonnegative weights `0 ≤ w₁, w₂ ≤ L`. -/
theorem weighted_spatial_diff_le_half_L
    {L β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (w₁ w₂ : ℝ → ℝ) (hw₁_meas : AEStronglyMeasurable w₁ (volume.restrict (Ioo 0 L)))
    (hw₂_meas : AEStronglyMeasurable w₂ (volume.restrict (Ioo 0 L)))
    (hw₁_bounds : ∀ x ∈ Ioo 0 L, 0 ≤ w₁ x ∧ w₁ x ≤ L)
    (hw₂_bounds : ∀ x ∈ Ioo 0 L, 0 ≤ w₂ x ∧ w₂ x ≤ L)
    (U₀ U₁ : HirotaSatsumaState L β h) :
    -(1 / 2 : ℝ) * ∫ x in Ioo 0 L,
        (w₁ x * ((U₁.u x) ^ 2 - (U₀.u x) ^ 2) + w₂ x * ((U₁.v x) ^ 2 - (U₀.v x) ^ 2)) ≤
      (L / 2 : ℝ) * ‖U₀‖ ^ 2 := by
  let hβ : 0 < β := Fact.out; let hh : 0 < h := Fact.out
  have hneg : -(1 / 2 : ℝ) * ∫ x in Ioo 0 L,
      (w₁ x * ((U₁.u x) ^ 2 - (U₀.u x) ^ 2) + w₂ x * ((U₁.v x) ^ 2 - (U₀.v x) ^ 2)) =
      (1 / 2 : ℝ) * ∫ x in Ioo 0 L,
        (w₁ x * ((U₀.u x) ^ 2 - (U₁.u x) ^ 2) + w₂ x * ((U₀.v x) ^ 2 - (U₁.v x) ^ 2)) := by
    rw [neg_mul, neg_mul_eq_mul_neg, ← integral_neg]
    congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hdom_int : Integrable (fun x ↦ L * (U₀.u x) ^ 2 + L * (U₀.v x) ^ 2)
      (volume.restrict (Ioo 0 L)) :=
    ((Lp.memLp U₀.u).integrable_sq.const_mul L).add ((Lp.memLp U₀.v).integrable_sq.const_mul L)
  have hsub_int : Integrable (fun x ↦
      w₁ x * ((U₀.u x) ^ 2 - (U₁.u x) ^ 2) + w₂ x * ((U₀.v x) ^ 2 - (U₁.v x) ^ 2))
      (volume.restrict (Ioo 0 L)) := by
    have h1 := (Lp.memLp U₀.u).integrable_sq.sub (Lp.memLp U₁.u).integrable_sq
    have h2 := (Lp.memLp U₀.v).integrable_sq.sub (Lp.memLp U₁.v).integrable_sq
    have hb1 : Integrable (fun x ↦ w₁ x * ((U₀.u x) ^ 2 - (U₁.u x) ^ 2))
        (volume.restrict (Ioo 0 L)) := by
      refine (h1.norm.const_mul L).mono' (hw₁_meas.mul h1.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [norm_mul, Real.norm_of_nonneg (hw₁_bounds x hx).1]
      exact mul_le_mul_of_nonneg_right (hw₁_bounds x hx).2 (norm_nonneg _)
    have hb2 : Integrable (fun x ↦ w₂ x * ((U₀.v x) ^ 2 - (U₁.v x) ^ 2))
        (volume.restrict (Ioo 0 L)) := by
      refine (h2.norm.const_mul L).mono' (hw₂_meas.mul h2.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [norm_mul, Real.norm_of_nonneg (hw₂_bounds x hx).1]
      exact mul_le_mul_of_nonneg_right (hw₂_bounds x hx).2 (norm_nonneg _)
    exact hb1.add hb2
  have hmono : ∫ x in Ioo 0 L,
      (w₁ x * ((U₀.u x) ^ 2 - (U₁.u x) ^ 2) + w₂ x * ((U₀.v x) ^ 2 - (U₁.v x) ^ 2)) ≤
      ∫ x in Ioo 0 L, (L * (U₀.u x) ^ 2 + L * (U₀.v x) ^ 2) := by
    refine setIntegral_mono_on hsub_int hdom_int measurableSet_Ioo fun x hx ↦ ?_
    nlinarith [(hw₁_bounds x hx).1, (hw₁_bounds x hx).2, (hw₂_bounds x hx).1,
      (hw₂_bounds x hx).2, sq_nonneg (U₀.u x), sq_nonneg (U₀.v x),
      sq_nonneg (U₁.u x), sq_nonneg (U₁.v x)]
  have heq_norm : ∫ x in Ioo 0 L, (L * (U₀.u x) ^ 2 + L * (U₀.v x) ^ 2) =
      L * (‖U₀.u‖ ^ 2 + ‖U₀.v‖ ^ 2) := by
    rw [integral_add ((Lp.memLp U₀.u).integrable_sq.const_mul L)
        ((Lp.memLp U₀.v).integrable_sq.const_mul L),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      setIntegral_sq_eq_norm_sq, setIntegral_sq_eq_norm_sq, mul_add]
  have hnorm_le : ‖U₀.u‖ ^ 2 + ‖U₀.v‖ ^ 2 ≤ ‖U₀‖ ^ 2 := by
    rw [HirotaSatsumaState.norm_sq_eq]
    linarith [mul_nonneg (mul_nonneg hβ.le hh.le) (sq_nonneg ‖U₀.z‖)]
  have hL : 0 < L := Fact.out
  rw [hneg]; nlinarith [hL, hmono, heq_norm, hnorm_le]

end BilinearAndOrbitHelpers

/-! ### Proposition `pr:Kato`: Asymmetric Morawetz Identity and Kato Smoothing Operator -/

section KatoSmoothing

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β)

/-- Explicit Kato smoothing constant
`C_Kato(L, α, β) = (2 * L / 3) * (1 + (α ^ 2 + β ^ 2) / (2 * dissipationConst α β))`
governing the $L^2(0, T; [H^1_0(0, L)]^2)$ regularity gain in Proposition `pr:Kato`
(`\eqref{eq:Kato2}`). -/
def katoSmoothingConst (L α β : ℝ) : ℝ :=
  (2 * L / 3) * (1 + (α ^ 2 + β ^ 2) / (2 * dissipationConst α β))

/-- Definitional unfolding of `katoSmoothingConst`. -/
theorem katoSmoothingConst_def (L α β : ℝ) :
    katoSmoothingConst L α β =
      (2 * L / 3) * (1 + (α ^ 2 + β ^ 2) / (2 * dissipationConst α β)) := by rfl

/-- Positivity of `katoSmoothingConst L α β` under `0 < L`, `0 < β`, and `IsAdmissibleGain α β`. -/
theorem katoSmoothingConst_pos {L α β : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hcond : IsAdmissibleGain α β) : 0 < katoSmoothingConst L α β := by
  have hK : 0 < dissipationConst α β := dissipationConst_pos hβ hcond
  rw [katoSmoothingConst_def]; positivity

/-- **Asymmetric Morawetz multiplier identity on `hsGeneratorDomain L α β h` (Proposition `pr:Kato`,
`main.tex:384–386`)**: pairing $u_t - \frac{1}{2} u_{xxx} = 0$ with $(L - x) u$ and
$v_t + v_{xxx} = 0$ with $x v$ on $(0, T) \times (0, L)$ yields the exact identity relating the
weighted terminal-initial spatial $L^2$ difference, the $H^1_0(0, L)$ gradient energies, and the
right-boundary feedback trace. -/
theorem morawetz_identity_of_mem_domain
    (U₀ : hsGeneratorDomain L α β h) {T : ℝ} (hT : 0 ≤ T) :
    (0 : ℝ) =
      ((1 / 2 : ℝ) * ∫ x in Ioo 0 L,
        ((L - x) * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
            (U₀ : HirotaSatsumaState L β h)).u x ^ 2 -
            ((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
          x * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
            (U₀ : HirotaSatsumaState L β h)).v x ^ 2 -
            ((U₀ : HirotaSatsumaState L β h).v x) ^ 2))) +
        ((3 / 4 : ℝ) * ∫ t in Ioo 0 T,
          ‖W1p.gradient (Wkp.firstOrder 2
            (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)))‖ ^ 2) +
        ((3 / 2 : ℝ) * ∫ t in Ioo 0 T,
          ‖W1p.gradient (Wkp.firstOrder 2
            (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)))‖ ^ 2) -
        ((L / 2 : ℝ) * ∫ t in Ioo 0 T,
          (α * derivRepH3L (Fact.out : 0 < L)
              (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
              ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩ +
            β * W1p.intervalRepresentativeL zero_lt_one
              (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
              ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2) := by
  let hL : 0 < L := Fact.out
  let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  have hcombo := morawetz_affine_combo_identity hcond U₀ L (-1) 0 1 hT
  have hcongr_sp : ∫ x in Ioo 0 L,
      ((L - x) * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
          (U₀ : HirotaSatsumaState L β h)).u x ^ 2 - ((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
        x * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
          (U₀ : HirotaSatsumaState L β h)).v x ^ 2 - ((U₀ : HirotaSatsumaState L β h).v x) ^ 2)) =
      ∫ x in Ioo 0 L,
        ((L + -1 * x) * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
          (U₀ : HirotaSatsumaState L β h)).u x ^ 2 - ((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
        (0 + 1 * x) * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
          (U₀ : HirotaSatsumaState L β h)).v x ^ 2 - ((U₀ : HirotaSatsumaState L β h).v x) ^ 2)) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hcongr_tr : ∫ t in Ioo 0 T,
      (derivRepH3L hL (hsLiftV (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 =
      ∫ t in Ioo 0 T,
        (α * derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩ +
          β * W1p.intervalRepresentativeL zero_lt_one (hsLiftZ (hUt t))
            ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 :=
    integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [derivRep_hsLiftV_right (hUt t)])
  have hrhs_eq :
      ((1 / 2 : ℝ) * ∫ x in Ioo 0 L,
        ((L - x) * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
            (U₀ : HirotaSatsumaState L β h)).u x ^ 2 -
            ((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
          x * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
            (U₀ : HirotaSatsumaState L β h)).v x ^ 2 -
            ((U₀ : HirotaSatsumaState L β h).v x) ^ 2))) +
        ((3 / 4 : ℝ) * ∫ t in Ioo 0 T,
          ‖W1p.gradient (Wkp.firstOrder 2
            (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)))‖ ^ 2) +
        ((3 / 2 : ℝ) * ∫ t in Ioo 0 T,
          ‖W1p.gradient (Wkp.firstOrder 2
            (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)))‖ ^ 2) -
        ((L / 2 : ℝ) * ∫ t in Ioo 0 T,
          (α * derivRepH3L (Fact.out : 0 < L)
              (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
              ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩ +
            β * W1p.intervalRepresentativeL zero_lt_one
              (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
              ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2) = 0 := by
    have hsp2 : (1 / 2 : ℝ) * ∫ x in Ioo 0 L,
        ((L - x) * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
            (U₀ : HirotaSatsumaState L β h)).u x ^ 2 - ((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
          x * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
            (U₀ : HirotaSatsumaState L β h)).v x ^ 2 - ((U₀ : HirotaSatsumaState L β h).v x) ^ 2)) =
        (1 / 2 : ℝ) * ∫ x in Ioo 0 L,
          ((L + -1 * x) *
              (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
                (U₀ : HirotaSatsumaState L β h)).u x ^ 2 -
              ((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
          (0 + 1 * x) *
              (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
                (U₀ : HirotaSatsumaState L β h)).v x ^ 2 -
              ((U₀ : HirotaSatsumaState L β h).v x) ^ 2)) := by
      rw [hcongr_sp]
    have htr2 : (1 / 2 * (0 + 1 * L)) * ∫ t in Ioo 0 T,
        (derivRepH3L hL (hsLiftV (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 =
        (L / 2 : ℝ) * ∫ t in Ioo 0 T,
          (α * derivRepH3L (Fact.out : 0 < L)
              (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
              ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩ +
            β * W1p.intervalRepresentativeL zero_lt_one
              (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
              ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 := by
      rw [hcongr_tr]; ring
    linarith [hcombo, hsp2, htr2]
  exact hrhs_eq.symm

/-- Weighted spatial $H^1_0$ gradient sum bound on `hsGeneratorDomain L α β h` derived from the
asymmetric Morawetz identity. -/
theorem weighted_morawetz_grad_sum_le_of_mem_domain
    (U₀ : hsGeneratorDomain L α β h) {T : ℝ} (hT : 0 ≤ T) :
    ((3 / 4 : ℝ) * ∫ t in Ioo 0 T,
        ‖W1p.gradient (Wkp.firstOrder 2
          (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)))‖ ^ 2) +
      ((3 / 2 : ℝ) * ∫ t in Ioo 0 T,
        ‖W1p.gradient (Wkp.firstOrder 2
          (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)))‖ ^ 2) ≤
      (3 / 4 : ℝ) * katoSmoothingConst L α β * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2 := by
  let hL : 0 < L := Fact.out; let hβ : 0 < β := Fact.out; let hh : 0 < h := Fact.out
  let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  have hK : 0 < dissipationConst α β := dissipationConst_pos hβ hcond
  have hmor := morawetz_identity_of_mem_domain L α β h hcond U₀ hT
  have hsp_le := weighted_spatial_diff_le_half_L
    (fun x ↦ L - x) (fun x : ℝ ↦ x) (by fun_prop) (by fun_prop)
    (fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩) (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
    (U₀ : HirotaSatsumaState L β h)
    ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
      (U₀ : HirotaSatsumaState L β h))
  have := continuous_uxL_orbit hcond U₀; have := continuous_z1_orbit hcond U₀
  have := continuous_vx0_orbit hcond U₀
  have hcs : ∫ t in Ioo 0 T,
      (α * derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩ +
        β * W1p.intervalRepresentativeL zero_lt_one (hsLiftZ (hUt t))
          ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 ≤
      (α ^ 2 + β ^ 2) * ∫ t in Ioo 0 T,
        ((derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 +
          (W1p.intervalRepresentativeL zero_lt_one (hsLiftZ (hUt t))
            ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on (integrableOn_Ioo_of_continuous (by fun_prop))
      ((integrableOn_Ioo_of_continuous (by fun_prop)).const_mul _) measurableSet_Ioo fun t _ ↦ ?_
    nlinarith [sq_nonneg (α * W1p.intervalRepresentativeL zero_lt_one (hsLiftZ (hUt t))
        ⟨1, right_mem_Icc.2 zero_le_one⟩ -
      β * derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩)]
  have hdiss := totalEnergy_orbit_add_integral_traces_le L α β h hcond U₀ hT
  have hEn_nn := HirotaSatsumaState.totalEnergy_nonneg hβ.le hh.le
    ((hsSemigroup L α β h hcond).realOperator T (U₀ : HirotaSatsumaState L β h))
  have hsub_le : ∫ t in Ioo 0 T,
      ((derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 +
        (W1p.intervalRepresentativeL zero_lt_one (hsLiftZ (hUt t))
          ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2) ≤
      ∫ t in Ioo 0 T,
        ((derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 +
          (W1p.intervalRepresentativeL zero_lt_one (hsLiftZ (hUt t))
            ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 +
          (derivRepH3L hL (hsLiftV (hUt t)) ⟨0, left_mem_Icc.2 hL.le⟩) ^ 2) :=
    setIntegral_mono_on (integrableOn_Ioo_of_continuous (by fun_prop))
      (integrableOn_Ioo_of_continuous (by fun_prop)) measurableSet_Ioo fun t _ ↦
      by linarith [sq_nonneg (derivRepH3L hL (hsLiftV (hUt t)) ⟨0, left_mem_Icc.2 hL.le⟩)]
  rw [HirotaSatsumaState.totalEnergy_eq_half_norm_sq,
    HirotaSatsumaState.totalEnergy_eq_half_norm_sq, mul_comm] at hdiss
  rw [HirotaSatsumaState.totalEnergy_eq_half_norm_sq] at hEn_nn
  have htr_sum : ∫ t in Ioo 0 T,
      ((derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 +
        (W1p.intervalRepresentativeL zero_lt_one (hsLiftZ (hUt t))
          ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2) ≤
      (1 / (2 * dissipationConst α β)) * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2 := by
    calc _ ≤ _ := hsub_le
      _ ≤ (‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2 * (1 / 2)) / dissipationConst α β :=
            (le_div_iff₀ hK).2 (by linarith)
      _ = (1 / (2 * dissipationConst α β)) * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2 := by ring
  have htr_le : (L / 2 : ℝ) * ∫ t in Ioo 0 T,
      (α * derivRepH3L hL (hsLiftU (hUt t)) ⟨L, right_mem_Icc.2 hL.le⟩ +
        β * W1p.intervalRepresentativeL zero_lt_one (hsLiftZ (hUt t))
          ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 ≤
      (L / 2 : ℝ) * ((α ^ 2 + β ^ 2) / (2 * dissipationConst α β)) *
        ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2 := by
    calc _ ≤ (L / 2 : ℝ) * ((α ^ 2 + β ^ 2) *
          ((1 / (2 * dissipationConst α β)) * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left htr_sum (by positivity)))
            (by positivity)
      _ = _ := by ring
  have h0 : (0 : ℝ) = _ := hmor
  have hsp_neg : (1 / 2 : ℝ) * ∫ x in Ioo 0 L,
      ((L - x) * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
          (U₀ : HirotaSatsumaState L β h)).u x ^ 2 -
          ((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
        x * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
          (U₀ : HirotaSatsumaState L β h)).v x ^ 2 -
          ((U₀ : HirotaSatsumaState L β h).v x) ^ 2)) =
      -(-(1 / 2 : ℝ) * ∫ x in Ioo 0 L,
        ((L - x) * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
            (U₀ : HirotaSatsumaState L β h)).u x ^ 2 -
            ((U₀ : HirotaSatsumaState L β h).u x) ^ 2) +
          x * (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
            (U₀ : HirotaSatsumaState L β h)).v x ^ 2 -
            ((U₀ : HirotaSatsumaState L β h).v x) ^ 2))) := by ring
  have hsum_le := add_le_add hsp_le htr_le
  have hk_eq : (L / 2 : ℝ) * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2 +
      (L / 2 : ℝ) * ((α ^ 2 + β ^ 2) / (2 * dissipationConst α β)) *
        ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2 =
      (3 / 4 : ℝ) * katoSmoothingConst L α β * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2 := by
    rw [katoSmoothingConst_def]; ring
  linarith [h0, hsp_neg, hsum_le, hk_eq]

/-- **Kato smoothing estimate on `hsGeneratorDomain L α β h` (`\eqref{eq:Kato2}`)**:
`∫_0^T (‖u_x(t)‖_{L²}^2 + ‖v_x(t)‖_{L²}^2) dt ≤ katoSmoothingConst L α β * ‖U₀‖_H^2`. -/
theorem setIntegral_norm_gradient_sq_le_of_mem_domain
    (U₀ : hsGeneratorDomain L α β h) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in Ioo 0 T,
      (‖W1p.gradient (Wkp.firstOrder 2
          (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)))‖ ^ 2 +
        ‖W1p.gradient (Wkp.firstOrder 2
          (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)))‖ ^ 2) ≤
      katoSmoothingConst L α β * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2 := by
  let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  have hgu := (continuous_grad_hsLiftU_orbit hcond U₀).norm.pow 2
  have hgv := (continuous_grad_hsLiftV_orbit hcond U₀).norm.pow 2
  have hadd : ∫ t in Ioo 0 T,
      (‖W1p.gradient (Wkp.firstOrder 2 (hsLiftU (hUt t)))‖ ^ 2 +
        ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftV (hUt t)))‖ ^ 2) =
      (∫ t in Ioo 0 T, ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftU (hUt t)))‖ ^ 2) +
        ∫ t in Ioo 0 T, ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftV (hUt t)))‖ ^ 2 :=
    integral_add (integrableOn_Ioo_of_continuous hgu) (integrableOn_Ioo_of_continuous hgv)
  have hnonneg_v : 0 ≤ ∫ t in Ioo 0 T, ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftV (hUt t)))‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have h34 : (3 / 4 : ℝ) *
      ((∫ t in Ioo 0 T, ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftU (hUt t)))‖ ^ 2) +
        ∫ t in Ioo 0 T, ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftV (hUt t)))‖ ^ 2) ≤
      (3 / 4 : ℝ) * (katoSmoothingConst L α β * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2) := by
    calc
      (3 / 4 : ℝ) *
          ((∫ t in Ioo 0 T, ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftU (hUt t)))‖ ^ 2) +
            ∫ t in Ioo 0 T, ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftV (hUt t)))‖ ^ 2)
        = ((3 / 4 : ℝ) *
              ∫ t in Ioo 0 T, ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftU (hUt t)))‖ ^ 2) +
            ((3 / 4 : ℝ) *
              ∫ t in Ioo 0 T, ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftV (hUt t)))‖ ^ 2) := by
          ring
      _ ≤ ((3 / 4 : ℝ) *
              ∫ t in Ioo 0 T, ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftU (hUt t)))‖ ^ 2) +
            ((3 / 2 : ℝ) *
              ∫ t in Ioo 0 T, ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftV (hUt t)))‖ ^ 2) := by
          linarith [hnonneg_v]
      _ ≤ (3 / 4 : ℝ) * katoSmoothingConst L α β * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2 := by
          linarith [weighted_morawetz_grad_sum_le_of_mem_domain L α β h hcond U₀ hT]
      _ = (3 / 4 : ℝ) * (katoSmoothingConst L α β * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2) := by
          ring
  change (∫ t in Ioo 0 T,
      (‖W1p.gradient (Wkp.firstOrder 2 (hsLiftU (hUt t)))‖ ^ 2 +
        ‖W1p.gradient (Wkp.firstOrder 2 (hsLiftV (hUt t)))‖ ^ 2)) ≤ _
  rw [hadd]; linarith

section KatoOperator

variable (T : ℝ) [Fact (0 < T)]

private def classicalTraj (U₀ : hsGeneratorDomain L α β h) : C(Icc 0 T, SpatialPairL2 L) where
  toFun t := HirotaSatsumaState.spatialPairCLM
    ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t.1
      (U₀ : HirotaSatsumaState L β h))
  continuous_toFun := by
    simpa only [Function.comp_def] using HirotaSatsumaState.spatialPairCLM.continuous.comp
      (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.continuous_realOperator_apply
        (U₀ : HirotaSatsumaState L β h)).comp continuous_subtype_val)

omit [Fact (0 < T)] in
private lemma classicalTraj_apply (U₀ : hsGeneratorDomain L α β h) (t : Icc 0 T) :
    classicalTraj L α β h hcond T U₀ t = HirotaSatsumaState.spatialPairCLM
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t.1
        (U₀ : HirotaSatsumaState L β h)) := rfl

private def classicalSobolevFun (U₀ : hsGeneratorDomain L α β h) (t : ℝ) : SpatialH1Pair L :=
  let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  SpatialH1Pair.mkPair (Wkp.firstOrder 2 (hsLiftU hUt)) (Wkp.firstOrder 2 (hsLiftV hUt))

private lemma continuous_classicalSobolevFun (U₀ : hsGeneratorDomain L α β h) :
    Continuous (classicalSobolevFun L α β h hcond U₀) := by
  have hu := (TauCeti.Wkp.firstOrderL 2).continuous.comp (continuous_hsLiftU_orbit' hcond U₀)
  have hv := (TauCeti.Wkp.firstOrderL 2).continuous.comp (continuous_hsLiftV_orbit' hcond U₀)
  rw [continuous_iff_continuousAt]; intro t₀; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hu.continuousAt (x := t₀))
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (hv.continuousAt (x := t₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using h1.add h2) (fun _ ↦ norm_nonneg _) fun t ↦ ?_
  dsimp only [classicalSobolevFun]
  have hsq : ‖SpatialH1Pair.mkPair
      (Wkp.firstOrder 2 (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)))
      (Wkp.firstOrder 2 (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))) -
    SpatialH1Pair.mkPair
      (Wkp.firstOrder 2 (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t₀)))
      (Wkp.firstOrder 2
        (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t₀)))‖ ^ 2 ≤
      (‖TauCeti.Wkp.firstOrderL 2
          (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)) -
        TauCeti.Wkp.firstOrderL 2
          (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t₀))‖ +
      ‖TauCeti.Wkp.firstOrderL 2
          (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)) -
        TauCeti.Wkp.firstOrderL 2
          (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t₀))‖) ^ 2 := by
    rw [SpatialH1Pair.norm_sq_eq, SpatialH1Pair.fst_sub, SpatialH1Pair.snd_sub,
      SpatialH1Pair.fst_mkPair, SpatialH1Pair.fst_mkPair, SpatialH1Pair.snd_mkPair,
      SpatialH1Pair.snd_mkPair, TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrderL_apply,
      TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrderL_apply]
    nlinarith [norm_nonneg (Wkp.firstOrder 2
        (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)) -
        Wkp.firstOrder 2 (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t₀))),
      norm_nonneg (Wkp.firstOrder 2
        (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)) -
        Wkp.firstOrder 2 (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t₀)))]
  exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg _) (norm_nonneg _))

omit [Fact (0 < T)] in
private lemma memLp_classicalSobolevFun (U₀ : hsGeneratorDomain L α β h) :
    MemLp (classicalSobolevFun L α β h hcond U₀) 2 (volume.restrict (Ioo 0 T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_classicalSobolevFun L α β h hcond U₀).continuousOn
  refine MemLp.of_bound (continuous_classicalSobolevFun L α β h hcond U₀).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

private def linearKatoDomMap (U₀ : hsGeneratorDomain L α β h) : KatoSpace L T :=
  KatoSpace.mkOfAeEq (classicalTraj L α β h hcond T U₀)
    ((memLp_classicalSobolevFun L α β h hcond T U₀).toLp _)
    (by
      have hT : 0 < T := Fact.out
      filter_upwards [(memLp_classicalSobolevFun L α β h hcond T U₀).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with t ht htIoo
      rw [ht, Set.projIcc_of_mem hT.le (Ioo_subset_Icc_self htIoo), classicalTraj_apply]
      dsimp only [classicalSobolevFun]
      rw [spatialH1PairValueCLM_apply, SpatialH1Pair.fst_mkPair, SpatialH1Pair.snd_mkPair,
        Wkp.value_firstOrder, Wkp.value_firstOrder, value_hsLiftU, value_hsLiftV,
        HirotaSatsumaState.spatialPairCLM_apply])

private lemma linearKatoDomMap_traj (U₀ : hsGeneratorDomain L α β h) :
    (linearKatoDomMap L α β h hcond T U₀).traj = classicalTraj L α β h hcond T U₀ := by
  unfold linearKatoDomMap
  exact KatoSpace.traj_mkOfAeEq _ _ _

private lemma linearKatoDomMap_sobolev (U₀ : hsGeneratorDomain L α β h) :
    (linearKatoDomMap L α β h hcond T U₀).sobolev =
      (memLp_classicalSobolevFun L α β h hcond T U₀).toLp _ := by
  unfold linearKatoDomMap
  exact KatoSpace.sobolev_mkOfAeEq _ _ _

private lemma norm_spatialPair_orbit_le (W : HirotaSatsumaState L β h) (t : ℝ) :
    ‖HirotaSatsumaState.spatialPairCLM
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t W)‖ ≤ ‖W‖ := by
  let S := hsSemigroup L α β h hcond
  rw [HirotaSatsumaState.spatialPairCLM_apply]
  have hsp : ‖SpatialPairL2.mkPair
      (S.toStronglyContinuousSemigroup.realOperator t W).u
      (S.toStronglyContinuousSemigroup.realOperator t W).v‖ ≤
      ‖S.toStronglyContinuousSemigroup.realOperator t W‖ := by
    have hsq : ‖SpatialPairL2.mkPair
        (S.toStronglyContinuousSemigroup.realOperator t W).u
        (S.toStronglyContinuousSemigroup.realOperator t W).v‖ ^ 2 ≤
        ‖S.toStronglyContinuousSemigroup.realOperator t W‖ ^ 2 := by
      rw [SpatialPairL2.norm_sq_mkPair, HirotaSatsumaState.norm_sq_eq]
      have hβ : 0 < β := Fact.out; have hh : 0 < h := Fact.out
      linarith [mul_nonneg (mul_nonneg hβ.le hh.le)
        (sq_nonneg ‖(S.toStronglyContinuousSemigroup.realOperator t W).z‖)]
    nlinarith [norm_nonneg (SpatialPairL2.mkPair
        (S.toStronglyContinuousSemigroup.realOperator t W).u
        (S.toStronglyContinuousSemigroup.realOperator t W).v),
      norm_nonneg (S.toStronglyContinuousSemigroup.realOperator t W)]
  exact hsp.trans (((S.toStronglyContinuousSemigroup.realOperator t).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real t)))

omit [Fact (0 < T)] in
private lemma norm_classicalTraj_le (U₀ : hsGeneratorDomain L α β h) :
    ‖classicalTraj L α β h hcond T U₀‖ ≤ ‖(U₀ : HirotaSatsumaState L β h)‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦
    norm_spatialPair_orbit_le L α β h hcond (U₀ : HirotaSatsumaState L β h) t.1

private lemma norm_sq_spatialDeriv_linearKatoDomMap_le (U₀ : hsGeneratorDomain L α β h) :
    ‖(linearKatoDomMap L α β h hcond T U₀).spatialDeriv‖ ^ 2 ≤
      katoSmoothingConst L α β * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2 := by
  have hT : 0 < T := Fact.out
  let sob := (memLp_classicalSobolevFun L α β h hcond T U₀).toLp _
  have heq : ‖(linearKatoDomMap L α β h hcond T U₀).spatialDeriv‖ ^ 2 =
      ∫ t in Ioo 0 T,
        (‖W1p.gradient (Wkp.firstOrder 2
            (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)))‖ ^ 2 +
          ‖W1p.gradient (Wkp.firstOrder 2
            (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)))‖ ^ 2) := by
    rw [show (linearKatoDomMap L α β h hcond T U₀).spatialDeriv =
      bochnerSpatialGradCLM L T ((memLp_classicalSobolevFun L α β h hcond T U₀).toLp _) from by
        unfold linearKatoDomMap; exact KatoSpace.spatialDeriv_mkOfAeEq _ _ _,
      ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [bochnerSpatialGradCLM_apply_ae L T sob,
      (memLp_classicalSobolevFun L α β h hcond T U₀).coeFn_toLp] with t h1 h2
    rw [h1, h2]; dsimp only [classicalSobolevFun]
    rw [spatialH1PairGradCLM_apply, SpatialPairL2.norm_sq_mkPair,
      SpatialH1Pair.fst_mkPair, SpatialH1Pair.snd_mkPair]
  rw [heq]; exact setIntegral_norm_gradient_sq_le_of_mem_domain L α β h hcond U₀ hT.le

private def linearKatoDomCLM : hsGeneratorDomain L α β h →L[ℝ] KatoSpace L T :=
  LinearMap.mkContinuous
    { toFun := linearKatoDomMap L α β h hcond T
      map_add' := fun U₁ U₂ ↦ KatoSpace.ext_traj <| ContinuousMap.ext fun t ↦ by
        rw [KatoSpace.traj_add, ContinuousMap.add_apply, linearKatoDomMap_traj,
          linearKatoDomMap_traj, linearKatoDomMap_traj, classicalTraj_apply, classicalTraj_apply,
          classicalTraj_apply, Submodule.coe_add, map_add, map_add]
      map_smul' := fun c U₀ ↦ KatoSpace.ext_traj <| ContinuousMap.ext fun t ↦ by
        rw [KatoSpace.traj_smul, ContinuousMap.smul_apply, RingHom.id_apply,
          linearKatoDomMap_traj, linearKatoDomMap_traj, classicalTraj_apply, classicalTraj_apply,
          Submodule.coe_smul, map_smul, map_smul] }
    (1 + Real.sqrt (katoSmoothingConst L α β))
    fun U₀ ↦ by
      have hKpos := katoSmoothingConst_pos (Fact.out : 0 < L) (Fact.out : 0 < β) hcond
      change ‖linearKatoDomMap L α β h hcond T U₀‖ ≤
        (1 + Real.sqrt (katoSmoothingConst L α β)) * ‖U₀‖
      have hderiv : ‖(linearKatoDomMap L α β h hcond T U₀).spatialDeriv‖ ≤
          Real.sqrt (katoSmoothingConst L α β) * ‖(U₀ : HirotaSatsumaState L β h)‖ := by
        have hsq : ‖(linearKatoDomMap L α β h hcond T U₀).spatialDeriv‖ ^ 2 ≤
            (Real.sqrt (katoSmoothingConst L α β) * ‖(U₀ : HirotaSatsumaState L β h)‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hKpos.le]
          exact norm_sq_spatialDeriv_linearKatoDomMap_le L α β h hcond T U₀
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      have htraj := norm_classicalTraj_le L α β h hcond T U₀
      rw [KatoSpace.norm_def, linearKatoDomMap_traj]
      change _ ≤ (1 + Real.sqrt (katoSmoothingConst L α β)) * ‖(U₀ : HirotaSatsumaState L β h)‖
      linarith

/-- **Continuous linear Kato smoothing operator** `H →L[ℝ] KatoSpace L T` mapping each initial
state $U_0 = (u_0, v_0, z_0) \in H$ to the spatial wave trajectory
$(u, v) \in \mathcal{B} = C([0, T], X_0) \cap L^2(0, T, [H^1(0, L)]^2)$ (Proposition `pr:Kato`). -/
def linearKatoCLM : HirotaSatsumaState L β h →L[ℝ] KatoSpace L T :=
  (linearKatoDomCLM L α β h hcond T).extend (hsGeneratorDomain L α β h).subtypeL

private theorem linearKatoCLM_apply_coe (U₀ : hsGeneratorDomain L α β h) :
    linearKatoCLM L α β h hcond T (U₀ : HirotaSatsumaState L β h) =
      linearKatoDomMap L α β h hcond T U₀ :=
  ContinuousLinearMap.extend_eq _ (dense_hsGeneratorDomain L α β h).denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing U₀

/-- Pointwise-in-time evaluation of `(linearKatoCLM L α β h hcond T U₀).traj` on `[0, T]`:
`(linearKatoCLM L α β h hcond T U₀).traj t = spatialPairCLM (S(t) U₀)` for every `U₀ ∈ H`. -/
@[simp] theorem linearKatoCLM_traj_apply (U₀ : HirotaSatsumaState L β h) (t : Icc 0 T) :
    (linearKatoCLM L α β h hcond T U₀).traj t = HirotaSatsumaState.spatialPairCLM
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t.1 U₀) := by
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  refine (dense_hsGeneratorDomain L α β h).denseRange_val.induction_on U₀ ?_ fun U ↦ ?_
  · refine isClosed_eq ?_ ?_
    · have hc : Continuous fun W : HirotaSatsumaState L β h ↦
          (ContinuousMap.evalCLM ℝ t) (KatoSpace.trajCLM (linearKatoCLM L α β h hcond T W)) :=
        ((ContinuousMap.evalCLM ℝ t).continuous.comp KatoSpace.trajCLM.continuous).comp
          (linearKatoCLM L α β h hcond T).continuous
      simpa only [ContinuousMap.evalCLM_apply, KatoSpace.trajCLM_apply] using hc
    · exact HirotaSatsumaState.spatialPairCLM.continuous.comp (S.realOperator t.1).continuous
  · rw [linearKatoCLM_apply_coe, linearKatoDomMap_traj, classicalTraj_apply]

/-- Every mild trajectory image `linearKatoCLM L α β h hcond T U₀` satisfies homogeneous Dirichlet
boundary conditions `u(t, 0) = u(t, L) = v(t, 0) = v(t, L) = 0` for almost every `t ∈ (0, T)`. -/
theorem linearKatoCLM_isZeroBoundary (U₀ : HirotaSatsumaState L β h) :
    (linearKatoCLM L α β h hcond T U₀).IsZeroBoundary := by
  refine (dense_hsGeneratorDomain L α β h).denseRange_val.induction_on U₀ ?_ fun U ↦ ?_
  · exact KatoSpace.isClosed_setOf_isZeroBoundary.preimage
      (linearKatoCLM L α β h hcond T).continuous
  · rw [linearKatoCLM_apply_coe, KatoSpace.isZeroBoundary_iff, linearKatoDomMap_sobolev]
    filter_upwards [(memLp_classicalSobolevFun L α β h hcond T U).coeFn_toLp] with t ht
    rw [ht]; dsimp only [classicalSobolevFun]
    rw [SpatialH1Pair.fst_mkPair, SpatialH1Pair.snd_mkPair]
    exact ⟨firstOrder_hsLiftU_mem_w1p0 _, firstOrder_hsLiftV_mem_w1p0 _⟩

/-- **Kato smoothing $L^2(0, T; [H^1_0(0, L)]^2)$ estimate (`\eqref{eq:Kato2}`)** for all
initial states $U_0 \in H$:
`‖(linearKatoCLM L α β h hcond T U₀).spatialDeriv‖ ^ 2 ≤ katoSmoothingConst L α β * ‖U₀‖ ^ 2`. -/
theorem norm_spatialDeriv_linearKatoCLM_sq_le (U₀ : HirotaSatsumaState L β h) :
    ‖(linearKatoCLM L α β h hcond T U₀).spatialDeriv‖ ^ 2 ≤
      katoSmoothingConst L α β * ‖U₀‖ ^ 2 := by
  refine (dense_hsGeneratorDomain L α β h).denseRange_val.induction_on U₀ ?_ fun U ↦ ?_
  · refine isClosed_le ?_ (continuous_const.mul (continuous_norm.pow 2))
    have hc : Continuous fun W : HirotaSatsumaState L β h ↦
        ‖KatoSpace.spatialDerivCLM (linearKatoCLM L α β h hcond T W)‖ ^ 2 :=
      (KatoSpace.spatialDerivCLM.continuous.comp
        (linearKatoCLM L α β h hcond T).continuous).norm.pow 2
    simpa only [KatoSpace.spatialDerivCLM_apply] using hc
  · rw [linearKatoCLM_apply_coe]
    exact norm_sq_spatialDeriv_linearKatoDomMap_le L α β h hcond T U

/-- Operator norm bound `‖linearKatoCLM L α β h hcond T U₀‖ ≤ (1 + √(katoSmoothingConst L α β)) *
‖U₀‖` on the Kato smoothing Banach space `KatoSpace L T`. -/
theorem norm_linearKatoCLM_le (U₀ : HirotaSatsumaState L β h) :
    ‖linearKatoCLM L α β h hcond T U₀‖ ≤
      (1 + Real.sqrt (katoSmoothingConst L α β)) * ‖U₀‖ := by
  have hKpos := katoSmoothingConst_pos (Fact.out : 0 < L) (Fact.out : 0 < β) hcond
  rw [KatoSpace.norm_def]
  have htraj : ‖(linearKatoCLM L α β h hcond T U₀).traj‖ ≤ ‖U₀‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ by
      rw [linearKatoCLM_traj_apply]; exact norm_spatialPair_orbit_le L α β h hcond U₀ t.1
  have hderiv : ‖(linearKatoCLM L α β h hcond T U₀).spatialDeriv‖ ≤
      Real.sqrt (katoSmoothingConst L α β) * ‖U₀‖ := by
    have hsq : ‖(linearKatoCLM L α β h hcond T U₀).spatialDeriv‖ ^ 2 ≤
        (Real.sqrt (katoSmoothingConst L α β) * ‖U₀‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hKpos.le]
      exact norm_spatialDeriv_linearKatoCLM_sq_le L α β h hcond T U₀
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  linarith

end KatoOperator

end KatoSmoothing

end Papers.arxiv_2408_15705

end
