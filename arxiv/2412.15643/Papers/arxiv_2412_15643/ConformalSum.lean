module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Luo, Xianjing Zheng, "Universal
   inequalities for eigenvalues of the Dirichlet Laplacian on conformally flat Riemannian
   manifolds", arXiv:2412.15643, https://arxiv.org/abs/2412.15643. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15643.GeneralInequality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Coordinate-Summed Conformal Universal Inequality (Sections 4 & 5)

Summing Proposition 1.1 (`proposition_1_1_sum`) over all `n` Euclidean coordinate directions
`p : Fin n` and integrating by parts on `(Ω, g̃)` (`g̃ = e^(2f) g`) yields the general conformal
eigenvalue inequality used in Sections 4 and 5 of Luo and Zheng (`arXiv:2412.15643`):
```
  ∑ i, (λ_k - λ_i)^2 * (n * ∫_Ω e^(-2f) u_i^2)
    ≤ ∑ i, (λ_k - λ_i) * (4 λ_i ∫_Ω e^(-2f) u_i^2
        - (n^2 - 4n - 4) ∫_Ω e^(-4f) ‖∇f‖_g^2 u_i^2 - 2n ∫_Ω e^(-4f) (Δ_g f) u_i^2).
```

## Main declarations

* `flatNormSqGrad`: squared flat gradient norm `‖∇ f‖_g^2` on `(U, flatMetricOpen U)`
* `flatLaplacian`: flat Laplace–Beltrami operator `Δ_g f` on `(U, flatMetricOpen U)`
* `proposition_1_1_general_conformal`: coordinate-summed conformal universal inequality

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.15643`), Section 4
(Equations `(4.1)`–`(4.6)`) and Section 5 (Equations `(5.1)`–`(5.7)`).

## Formalization Notes

None.
-/

public section

open Bundle MeasureTheory Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2412_15643

section GeneralConformalSum

/-- Squared Euclidean norm `‖∇ f‖_g^2` on `(U, flatMetricOpen U)`. -/
@[expose] def flatNormSqGrad {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (_hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f) (y : U) : ℝ :=
  let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
    ⟨(flatMetricOpen U).toRiemannianMetric⟩
  ‖mgradient 𝓘(ℝ, Eucl n) f y‖ ^ 2

@[simp] theorem flatNormSqGrad_apply {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f) (y : U) :
    flatNormSqGrad hf y =
      (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
          ⟨(flatMetricOpen U).toRiemannianMetric⟩;
        ‖mgradient 𝓘(ℝ, Eucl n) f y‖ ^ 2) := rfl

/-- Flat Euclidean Laplace–Beltrami operator `Δ_g f` on `(U, flatMetricOpen U)`. -/
@[expose] def flatLaplacian {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (_hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f) (y : U) : ℝ :=
  let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
    ⟨(flatMetricOpen U).toRiemannianMetric⟩
  laplaceBeltrami 𝓘(ℝ, Eucl n) f y

@[simp] theorem flatLaplacian_apply {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f) (y : U) :
    flatLaplacian hf y =
      (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
          ⟨(flatMetricOpen U).toRiemannianMetric⟩;
        laplaceBeltrami 𝓘(ℝ, Eucl n) f y) := rfl

private lemma isLocalRiemannianIsometry_ofWithMetric_conf {n : ℕ} {U : Opens (Eucl n)}
    {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f) :
    let _ : RiemannianBundle (fun w : U ↦ TangentSpace 𝓘(ℝ, Eucl n) w) :=
      ⟨(conformalMetricOpen hf).toRiemannianMetric⟩
    IsLocalRiemannianIsometry 𝓘(ℝ, Eucl n) 𝓘(ℝ, Eucl n)
      (WithMetric.ofWithMetric : ConformalOpen hf → U) := by
  let _ : RiemannianBundle (fun w : U ↦ TangentSpace 𝓘(ℝ, Eucl n) w) :=
    ⟨(conformalMetricOpen hf).toRiemannianMetric⟩
  refine ⟨WithMetric.contMDiff_ofWithMetric, fun z ↦ ?_, fun z v w ↦ ?_⟩
  · rw [WithMetric.mfderiv_ofWithMetric]
    exact ⟨ContinuousLinearEquiv.refl ℝ (TangentSpace 𝓘(ℝ, Eucl n) z), rfl⟩
  · exact (WithMetric.inner_def z v w).symm

private lemma isLocalRiemannianIsometry_ofWithMetric_flat {n : ℕ} (U : Opens (Eucl n)) :
    let _ : RiemannianBundle (fun w : U ↦ TangentSpace 𝓘(ℝ, Eucl n) w) :=
      ⟨(flatMetricOpen U).toRiemannianMetric⟩
    IsLocalRiemannianIsometry 𝓘(ℝ, Eucl n) 𝓘(ℝ, Eucl n)
      (WithMetric.ofWithMetric : WithMetric (flatMetricOpen U) → U) := by
  let _ : RiemannianBundle (fun w : U ↦ TangentSpace 𝓘(ℝ, Eucl n) w) :=
    ⟨(flatMetricOpen U).toRiemannianMetric⟩
  refine ⟨WithMetric.contMDiff_ofWithMetric, fun z ↦ ?_, fun z v w ↦ ?_⟩
  · rw [WithMetric.mfderiv_ofWithMetric]
    exact ⟨ContinuousLinearEquiv.refl ℝ (TangentSpace 𝓘(ℝ, Eucl n) z), rfl⟩
  · exact (WithMetric.inner_def z v w).symm

private lemma flat_inner_mgradient_eq_withMetric {n : ℕ} (U : Opens (Eucl n))
    {u w : U → ℝ} {y : U} (hu : MDifferentiableAt 𝓘(ℝ, Eucl n) 𝓘(ℝ) u y)
    (hw : MDifferentiableAt 𝓘(ℝ, Eucl n) 𝓘(ℝ) w y) :
    (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
        ⟨(flatMetricOpen U).toRiemannianMetric⟩;
      inner ℝ (mgradient 𝓘(ℝ, Eucl n) u y) (mgradient 𝓘(ℝ, Eucl n) w y)) =
    inner ℝ
      (mgradient 𝓘(ℝ, Eucl n) (u ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (flatMetricOpen U) y))
      (mgradient 𝓘(ℝ, Eucl n) (w ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (flatMetricOpen U) y)) := by
  let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
    ⟨(flatMetricOpen U).toRiemannianMetric⟩
  have hiso := isLocalRiemannianIsometry_ofWithMetric_flat U
  have hu' := hiso.mpullback_mgradient_comp
    (x := WithMetric.toWithMetric (flatMetricOpen U) y) hu
  have hw' := hiso.mpullback_mgradient_comp
    (x := WithMetric.toWithMetric (flatMetricOpen U) y) hw
  rw [← hu', ← hw', hiso.inner_mpullback]

private lemma continuous_flatNormSqGrad_comp {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f) :
    Continuous (fun x : ConformalOpen hf ↦ flatNormSqGrad hf x.ofWithMetric) := by
  let fFlat : WithMetric (flatMetricOpen U) → ℝ := f ∘ WithMetric.ofWithMetric
  have hfFlat : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 fFlat :=
    (hf.comp WithMetric.contMDiff_ofWithMetric).of_le (by simp)
  have heq : (fun x : ConformalOpen hf ↦ flatNormSqGrad hf x.ofWithMetric) =
      fun x : ConformalOpen hf ↦
        inner ℝ (mgradient 𝓘(ℝ, Eucl n) fFlat
          (WithMetric.toWithMetric (flatMetricOpen U) x.ofWithMetric))
          (mgradient 𝓘(ℝ, Eucl n) fFlat
          (WithMetric.toWithMetric (flatMetricOpen U) x.ofWithMetric)) := by
    ext x
    dsimp only [flatNormSqGrad]
    let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
      ⟨(flatMetricOpen U).toRiemannianMetric⟩
    rw [← real_inner_self_eq_norm_sq]
    exact flat_inner_mgradient_eq_withMetric U
      ((hf.mdifferentiable (by simp)) x.ofWithMetric)
      ((hf.mdifferentiable (by simp)) x.ofWithMetric)
  rw [heq]
  have hmap : Continuous (fun x : ConformalOpen hf ↦
      WithMetric.toWithMetric (flatMetricOpen U) x.ofWithMetric) :=
    WithMetric.continuous_toWithMetric.comp WithMetric.continuous_ofWithMetric
  exact (continuous_inner_mgradient (I := 𝓘(ℝ, Eucl n)) hfFlat hfFlat).comp hmap

private lemma continuous_flatLaplacian_comp {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f) :
    Continuous (fun x : ConformalOpen hf ↦ flatLaplacian hf x.ofWithMetric) := by
  let fConf : ConformalOpen hf → ℝ := f ∘ WithMetric.ofWithMetric
  have hfConf2 : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 fConf :=
    (hf.comp WithMetric.contMDiff_ofWithMetric).of_le (by simp)
  have heq : (fun x : ConformalOpen hf ↦ flatLaplacian hf x.ofWithMetric) =
      fun x : ConformalOpen hf ↦ Real.exp (2 * f x.ofWithMetric) *
        laplaceBeltrami 𝓘(ℝ, Eucl n) fConf x -
        ((n : ℝ) - 2) * flatNormSqGrad hf x.ofWithMetric := by
    ext x
    rcases x with ⟨y⟩
    let _ : RiemannianBundle (fun w : U ↦ TangentSpace 𝓘(ℝ, Eucl n) w) :=
      ⟨(conformalMetricOpen hf).toRiemannianMetric⟩
    have hiso := isLocalRiemannianIsometry_ofWithMetric_conf hf
    have hpull := hiso.laplaceBeltrami_comp
      (x := WithMetric.toWithMetric (conformalMetricOpen hf) y)
      ((hf.of_le (by simp)) y)
    have hconf := laplaceBeltrami_conformal hf ((hf.of_le (by simp)) y)
    change _ = Real.exp (2 * f y) *
      laplaceBeltrami 𝓘(ℝ, Eucl n) (f ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (conformalMetricOpen hf) y) -
      ((n : ℝ) - 2) * flatNormSqGrad hf y
    rw [hpull, hconf]
    dsimp only [flatLaplacian, flatNormSqGrad]
    let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
      ⟨(flatMetricOpen U).toRiemannianMetric⟩
    rw [← real_inner_self_eq_norm_sq, ← mul_assoc, ← Real.exp_add]
    have hzero : 2 * f y + -2 * f y = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
    ring
  rw [heq]
  exact ((Real.continuous_exp.comp (continuous_const.mul
    (hf.continuous.comp WithMetric.continuous_ofWithMetric))).mul
    (continuous_laplaceBeltrami (I := 𝓘(ℝ, Eucl n)) hfConf2)).sub
    (continuous_const.mul (continuous_flatNormSqGrad_comp hf))

private def toEucl {n : ℕ} {U : Opens (Eucl n)} {y : U}
    (v : TangentSpace 𝓘(ℝ, Eucl n) y) : Eucl n := v

private lemma mgradient_inner_eq_self {n : ℕ} (U : Opens (Eucl n)) (y : U)
    (v : TangentSpace 𝓘(ℝ, Eucl n) y) :
    (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
        ⟨(flatMetricOpen U).toRiemannianMetric⟩;
      mgradient 𝓘(ℝ, Eucl n)
        ((fun z : Eucl n ↦ inner ℝ (toEucl v) z) ∘ (Subtype.val : U → Eucl n)) y) = v := by
  let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
    ⟨(flatMetricOpen U).toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  rw [inner_mgradient]
  have hcomp : ((fun z : Eucl n ↦ inner ℝ (toEucl v) z) ∘ (Subtype.val : U → Eucl n)) =
      (innerSL ℝ (toEucl v)) ∘ (Subtype.val : U → Eucl n) := rfl
  rw [hcomp, mvfderiv_comp (I := 𝓘(ℝ, Eucl n)) (I' := 𝓘(ℝ, Eucl n)) (x := y)
    (innerSL ℝ (toEucl v)).differentiableAt.mdifferentiableAt
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv, mfderiv_subtype_val,
    (innerSL ℝ (toEucl v)).hasFDerivAt.fderiv, innerSL_apply_apply]
  change inner ℝ (toEucl v)
      ((tangentSpaceOpenEquiv y w : TangentSpace 𝓘(ℝ, Eucl n) y.1) : Eucl n) =
    ((riemannianMetricVectorSpace (Eucl n)).restrictOpenTangentSpace U).inner y v w
  rw [(riemannianMetricVectorSpace (Eucl n)).restrictOpenTangentSpace_inner U y v w]
  simp only [riemannianMetricVectorSpace, tangentSpaceOpenEquiv_apply]
  rfl

private lemma gradient_proj_eucl {n : ℕ} (p : Fin n) (z : Eucl n) :
    gradient (fun w : Eucl n ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p) w) z =
      EuclideanSpace.single p (1 : ℝ) := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left,
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p).hasFDerivAt.fderiv,
    EuclideanSpace.inner_single_left]
  simp

private lemma gradient_innerSL_eucl {n : ℕ} (u z : Eucl n) :
    gradient (innerSL ℝ u) z = u := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left, (innerSL ℝ u).hasFDerivAt.fderiv, innerSL_apply_apply]

private lemma inner_flat_mgradient_coord {n : ℕ} (U : Opens (Eucl n)) (p : Fin n) (y : U)
    (v : TangentSpace 𝓘(ℝ, Eucl n) y) :
    (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
        ⟨(flatMetricOpen U).toRiemannianMetric⟩;
      inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y) v) =
      (toEucl v).ofLp p := by
  let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
    ⟨(flatMetricOpen U).toRiemannianMetric⟩
  nth_rw 1 [← mgradient_inner_eq_self U y v]
  have hcomp : (fun z : U ↦ (z.1 p : ℝ)) =
      (fun z : Eucl n ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p) z) ∘
        (Subtype.val : U → Eucl n) := rfl
  have hcompv : ((fun z : Eucl n ↦ inner ℝ (toEucl v) z) ∘ (Subtype.val : U → Eucl n)) =
      (innerSL ℝ (toEucl v)) ∘ (Subtype.val : U → Eucl n) := rfl
  rw [hcomp, hcompv, inner_mgradient_flat_comp_val U
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p).differentiableAt
    (innerSL ℝ (toEucl v)).differentiableAt,
    gradient_proj_eucl, gradient_innerSL_eucl, EuclideanSpace.inner_single_left]
  simp

private lemma inner_flat_eq_sum_coords {n : ℕ} (U : Opens (Eucl n)) (y : U)
    (v w : TangentSpace 𝓘(ℝ, Eucl n) y) :
    (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
        ⟨(flatMetricOpen U).toRiemannianMetric⟩;
      inner ℝ v w) =
      ∑ p : Fin n,
        (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
            ⟨(flatMetricOpen U).toRiemannianMetric⟩;
          inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y) v) *
        (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
            ⟨(flatMetricOpen U).toRiemannianMetric⟩;
          inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y) w) := by
  simp_rw [inner_flat_mgradient_coord]
  let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
    ⟨(flatMetricOpen U).toRiemannianMetric⟩
  have hcompv : ((fun z : Eucl n ↦ inner ℝ (toEucl v) z) ∘ (Subtype.val : U → Eucl n)) =
      (innerSL ℝ (toEucl v)) ∘ (Subtype.val : U → Eucl n) := rfl
  have hcompw : ((fun z : Eucl n ↦ inner ℝ (toEucl w) z) ∘ (Subtype.val : U → Eucl n)) =
      (innerSL ℝ (toEucl w)) ∘ (Subtype.val : U → Eucl n) := rfl
  nth_rw 1 [← mgradient_inner_eq_self U y v, ← mgradient_inner_eq_self U y w]
  rw [hcompv, hcompw, inner_mgradient_flat_comp_val U
      (innerSL ℝ (toEucl v)).differentiableAt (innerSL ℝ (toEucl w)).differentiableAt,
    gradient_innerSL_eucl, gradient_innerSL_eucl, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

private lemma mgradient_sq_conformal {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f)
    (w : ConformalOpen hf → ℝ) (hw : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 w)
    (x : ConformalOpen hf) :
    mgradient 𝓘(ℝ, Eucl n) (w ^ 2) x =
      (2 * w x) • mgradient 𝓘(ℝ, Eucl n) w x := by
  have hcomp : w ^ 2 = (fun t : ℝ ↦ t ^ 2) ∘ w := rfl
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * w x) (w x) := by
    simpa using (hasDerivAt_pow 2 (w x))
  rw [hcomp]
  exact mgradient_comp_hasDerivAt (I := 𝓘(ℝ, Eucl n)) hd
    ((hw.mdifferentiable (by norm_num)) x)

private lemma t2Space_conformalOpen {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f) :
    T2Space (ConformalOpen hf) :=
  (WithMetric.homeomorph (conformalMetricOpen hf)).symm.t2Space

private lemma integrableOn_conformalOpen {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f)
    (Ω : Opens (ConformalOpen hf))
    (hΩ_compact : IsCompact (closure (Ω : Set (ConformalOpen hf))))
    {g : ConformalOpen hf → ℝ} (hg : Continuous g) :
    MeasureTheory.IntegrableOn g (Ω : Set (ConformalOpen hf))
      (riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) := by
  have := t2Space_conformalOpen hf
  exact (hg.continuousOn.integrableOn_compact hΩ_compact).mono_set subset_closure

private lemma conformal_lhs_coord_sum {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f)
    (Ω : Opens (ConformalOpen hf))
    (hΩ_compact : IsCompact (closure (Ω : Set (ConformalOpen hf))))
    (hdiv : ∀ (v : ConformalOpen hf → ℝ)
        (X : (x : ConformalOpen hf) → TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen hf))) →
      ∫ x in (Ω : Set (ConformalOpen hf)),
          v x * divergence 𝓘(ℝ, Eucl n) X x
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) =
        -∫ x in (Ω : Set (ConformalOpen hf)), mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf))
    (ui : ConformalOpen hf → ℝ) (hui_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 ui)
    (hui_bdry : Set.EqOn ui 0 (frontier (Ω : Set (ConformalOpen hf)))) :
    (∑ p : Fin n, ∫ x in (Ω : Set (ConformalOpen hf)),
      coordFun hf p x * ui x * (-coordGradTerm hf p ui x)
      ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) =
    (n : ℝ) * ∫ x in (Ω : Set (ConformalOpen hf)),
      Real.exp (-2 * f x.ofWithMetric) * (ui x) ^ 2
      ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) := by
  let dV := riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)
  let sΩ : Set (ConformalOpen hf) := (Ω : Set (ConformalOpen hf))
  have hsΩ : MeasurableSet sΩ := Ω.isOpen.measurableSet
  let fConf : ConformalOpen hf → ℝ := f ∘ WithMetric.ofWithMetric
  have hfConf1 : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 fConf :=
    (hf.comp WithMetric.contMDiff_ofWithMetric).of_le (by simp)
  have hterm_p : ∀ p : Fin n,
      (∫ x in sΩ, coordFun hf p x * ui x * (-coordGradTerm hf p ui x) ∂dV) =
      ∫ x in sΩ, Real.exp (-2 * f x.ofWithMetric) * (ui x) ^ 2 ∂dV := by
    intro p
    let xp : ConformalOpen hf → ℝ := coordFun hf p
    have hxp_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 xp :=
      (contMDiff_coordFun hf p).of_le (by simp)
    have hxp_c1 : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 xp :=
      (contMDiff_coordFun hf p).of_le (by simp)
    have hui_c1 : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 ui := hui_smooth.of_le (by norm_num)
    have hcoord_U : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ (fun z : U ↦ (z.1 p : ℝ)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p).contDiff.contMDiff.comp contMDiff_subtype_val
    have hflat_inner_eq : ∀ x : ConformalOpen hf,
        Real.exp (-2 * f x.ofWithMetric) *
          (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
              ⟨(flatMetricOpen U).toRiemannianMetric⟩;
            inner ℝ (mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
              (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) x.ofWithMetric)) =
        inner ℝ (mgradient 𝓘(ℝ, Eucl n) fConf x) (mgradient 𝓘(ℝ, Eucl n) xp x) := by
      intro x
      rcases x with ⟨y⟩
      rw [flat_inner_mgradient_eq_withMetric U
        ((hf.mdifferentiable (by simp)) y) ((hcoord_U.mdifferentiable (by simp)) y)]
      exact (inner_mgradient_conformal hf f (fun z : U ↦ (z.1 p : ℝ)) y).symm
    have hflat_inner_cont : Continuous (fun x : ConformalOpen hf ↦
        Real.exp (-2 * f x.ofWithMetric) *
          (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
              ⟨(flatMetricOpen U).toRiemannianMetric⟩;
            inner ℝ (mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
              (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) x.ofWithMetric))) := by
      rw [funext hflat_inner_eq]
      exact continuous_inner_mgradient (I := 𝓘(ℝ, Eucl n)) hfConf1 hxp_c1
    have hu2_bdry : Set.EqOn (ui ^ 2) 0 (frontier sΩ) := by
      intro x hx
      simp [hui_bdry hx]
    have hgreen := green_identity_on_domain Ω hdiv
      (hui_smooth.pow 2) (hxp_smooth.pow 2) hu2_bdry
    have hgrad_inner : ∀ x : ConformalOpen hf,
        inner ℝ
          (mgradient 𝓘(ℝ, Eucl n) (ui ^ 2) x)
          (mgradient 𝓘(ℝ, Eucl n) (xp ^ 2) x) =
        4 * xp x * ui x *
          inner ℝ
            (mgradient 𝓘(ℝ, Eucl n) xp x)
            (mgradient 𝓘(ℝ, Eucl n) ui x) := by
      intro x
      rw [mgradient_sq_conformal hf ui hui_smooth x, mgradient_sq_conformal hf xp hxp_smooth x,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm]
      ring
    have hlap_xp2 : ∀ x : ConformalOpen hf,
        laplaceBeltrami 𝓘(ℝ, Eucl n) (xp ^ 2) x =
          2 * Real.exp (-2 * f x.ofWithMetric) +
            2 * ((n : ℝ) - 2) * Real.exp (-2 * f x.ofWithMetric) *
              (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                  ⟨(flatMetricOpen U).toRiemannianMetric⟩;
                inner ℝ (mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
                  (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ))
                    x.ofWithMetric)) * xp x := by
      intro x
      have hsq_mul : xp ^ 2 = xp * xp := funext fun z ↦ sq (xp z)
      rw [hsq_mul, laplaceBeltrami_mul_conformal hf hxp_smooth hxp_smooth x,
        laplaceBeltrami_coordFun hf p x]
      have hinner_xp :
          inner ℝ
            (mgradient 𝓘(ℝ, Eucl n) xp x)
            (mgradient 𝓘(ℝ, Eucl n) xp x) =
          Real.exp (-2 * f x.ofWithMetric) := by
        rcases x with ⟨y⟩
        have h1 := inner_mgradient_conformal hf
          (fun z : U ↦ (z.1 p : ℝ)) (fun z : U ↦ (z.1 p : ℝ)) y
        rw [← flat_inner_mgradient_eq_withMetric U
          ((hcoord_U.mdifferentiable (by simp)) y)
          ((hcoord_U.mdifferentiable (by simp)) y)] at h1
        change inner ℝ (mgradient 𝓘(ℝ, Eucl n) xp (WithMetric.toWithMetric _ y))
            (mgradient 𝓘(ℝ, Eucl n) xp (WithMetric.toWithMetric _ y)) =
          Real.exp (-2 * f y) *
            (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                ⟨(flatMetricOpen U).toRiemannianMetric⟩;
              inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
                (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)) at h1
        rw [h1]
        have hcomp : (fun z : U ↦ (z.1 p : ℝ)) =
            (fun z : Eucl n ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p) z) ∘ Subtype.val := rfl
        rw [hcomp, inner_mgradient_flat_comp_val U
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p).differentiableAt
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p).differentiableAt,
          gradient_proj_eucl, EuclideanSpace.inner_single_left]
        simp
      rw [hinner_xp]
      ring
    have h4 :
        4 * ∫ x in sΩ, xp x * ui x *
            inner ℝ
              (mgradient 𝓘(ℝ, Eucl n) xp x)
              (mgradient 𝓘(ℝ, Eucl n) ui x) ∂dV =
          ∫ x in sΩ, (ui x) ^ 2 *
            (-laplaceBeltrami 𝓘(ℝ, Eucl n) (xp ^ 2) x) ∂dV := by
      have hgreen' :
          ∫ x in sΩ, (ui x) ^ 2 * (-laplaceBeltrami 𝓘(ℝ, Eucl n) (xp ^ 2) x) ∂dV =
            ∫ x in sΩ, inner ℝ (mgradient 𝓘(ℝ, Eucl n) (ui ^ 2) x)
              (mgradient 𝓘(ℝ, Eucl n) (xp ^ 2) x) ∂dV := hgreen
      rw [← integral_const_mul, hgreen']
      refine setIntegral_congr_fun hsΩ fun x _ ↦ ?_
      rw [hgrad_inner x]
      ring
    have h4_expand :
        ∫ x in sΩ, (ui x) ^ 2 *
            (-laplaceBeltrami 𝓘(ℝ, Eucl n) (xp ^ 2) x) ∂dV =
          -2 * ∫ x in sΩ, Real.exp (-2 * f x.ofWithMetric) * (ui x) ^ 2 ∂dV -
          2 * ((n : ℝ) - 2) * ∫ x in sΩ,
            xp x * ui x * (Real.exp (-2 * f x.ofWithMetric) *
              (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                  ⟨(flatMetricOpen U).toRiemannianMetric⟩;
                inner ℝ (mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
                  (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ))
                    x.ofWithMetric)) * ui x) ∂dV := by
      have hcongr :
          ∫ x in sΩ, (ui x) ^ 2 *
              (-laplaceBeltrami 𝓘(ℝ, Eucl n) (xp ^ 2) x) ∂dV =
            ∫ x in sΩ, ((-2) * (Real.exp (-2 * f x.ofWithMetric) * (ui x) ^ 2) +
              (-2 * ((n : ℝ) - 2)) * (xp x * ui x * (Real.exp (-2 * f x.ofWithMetric) *
                (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                    ⟨(flatMetricOpen U).toRiemannianMetric⟩;
                  inner ℝ (mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
                    (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ))
                      x.ofWithMetric)) * ui x))) ∂dV := by
        refine setIntegral_congr_fun hsΩ fun x _ ↦ ?_
        rw [hlap_xp2 x]
        ring
      have hc_f : Continuous (fun x : ConformalOpen hf ↦
          (-2) * (Real.exp (-2 * f x.ofWithMetric) * (ui x) ^ 2)) :=
        continuous_const.mul
          ((Real.continuous_exp.comp (continuous_const.mul
            (hf.continuous.comp WithMetric.continuous_ofWithMetric))).mul
            (hui_smooth.continuous.pow 2))
      have hc_g : Continuous (fun x : ConformalOpen hf ↦
          (-2 * ((n : ℝ) - 2)) * (xp x * ui x * (Real.exp (-2 * f x.ofWithMetric) *
            (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                ⟨(flatMetricOpen U).toRiemannianMetric⟩;
              inner ℝ (mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
                (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ))
                  x.ofWithMetric)) * ui x))) :=
        continuous_const.mul
          (((hxp_smooth.continuous.mul hui_smooth.continuous).mul
            (hflat_inner_cont.mul hui_smooth.continuous)))
      have hadd := integral_add
        (integrableOn_conformalOpen hf Ω hΩ_compact hc_f)
        (integrableOn_conformalOpen hf Ω hΩ_compact hc_g)
      dsimp only [Pi.add_apply] at hadd
      rw [hcongr, hadd, integral_const_mul, integral_const_mul]
      ring
    have hcoord_split :
        ∫ x in sΩ, coordFun hf p x * ui x * (-coordGradTerm hf p ui x) ∂dV =
          (-2) * ∫ x in sΩ, xp x * ui x *
            inner ℝ
              (mgradient 𝓘(ℝ, Eucl n) xp x)
              (mgradient 𝓘(ℝ, Eucl n) ui x) ∂dV +
          (-((n : ℝ) - 2)) * ∫ x in sΩ,
            xp x * ui x * (Real.exp (-2 * f x.ofWithMetric) *
              (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                  ⟨(flatMetricOpen U).toRiemannianMetric⟩;
                inner ℝ (mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
                  (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ))
                    x.ofWithMetric)) * ui x) ∂dV := by
      have hcongr :
          ∫ x in sΩ, coordFun hf p x * ui x * (-coordGradTerm hf p ui x) ∂dV =
            ∫ x in sΩ, ((-2) * (xp x * ui x *
              inner ℝ
                (mgradient 𝓘(ℝ, Eucl n) xp x)
                (mgradient 𝓘(ℝ, Eucl n) ui x)) +
              (-((n : ℝ) - 2)) * (xp x * ui x * (Real.exp (-2 * f x.ofWithMetric) *
                (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                    ⟨(flatMetricOpen U).toRiemannianMetric⟩;
                  inner ℝ (mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
                    (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ))
                      x.ofWithMetric)) * ui x))) ∂dV := by
        refine setIntegral_congr_fun hsΩ fun x _ ↦ ?_
        simp only [coordGradTerm_apply]
        ring
      have hc1 : Continuous (fun x : ConformalOpen hf ↦
          (-2) * (xp x * ui x *
            inner ℝ
              (mgradient 𝓘(ℝ, Eucl n) xp x)
              (mgradient 𝓘(ℝ, Eucl n) ui x))) :=
        continuous_const.mul
          ((hxp_smooth.continuous.mul hui_smooth.continuous).mul
            (continuous_inner_mgradient (I := 𝓘(ℝ, Eucl n)) hxp_c1 hui_c1))
      have hc2 : Continuous (fun x : ConformalOpen hf ↦
          (-((n : ℝ) - 2)) * (xp x * ui x * (Real.exp (-2 * f x.ofWithMetric) *
            (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                ⟨(flatMetricOpen U).toRiemannianMetric⟩;
              inner ℝ (mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
                (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ))
                  x.ofWithMetric)) * ui x))) :=
        continuous_const.mul
          (((hxp_smooth.continuous.mul hui_smooth.continuous).mul
            (hflat_inner_cont.mul hui_smooth.continuous)))
      have hadd := integral_add
        (integrableOn_conformalOpen hf Ω hΩ_compact hc1)
        (integrableOn_conformalOpen hf Ω hΩ_compact hc2)
      dsimp only [Pi.add_apply] at hadd
      rw [hcongr, hadd, integral_const_mul, integral_const_mul]
    linarith
  change (∑ p : Fin n, ∫ x in sΩ, coordFun hf p x * ui x * (-coordGradTerm hf p ui x) ∂dV) =
    (n : ℝ) * ∫ x in sΩ, Real.exp (-2 * f x.ofWithMetric) * (ui x) ^ 2 ∂dV
  simp_rw [hterm_p]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma conformal_ibp_gradf_gradu {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f)
    (Ω : Opens (ConformalOpen hf))
    (hΩ_compact : IsCompact (closure (Ω : Set (ConformalOpen hf))))
    (hdiv : ∀ (v : ConformalOpen hf → ℝ)
        (X : (x : ConformalOpen hf) → TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen hf))) →
      ∫ x in (Ω : Set (ConformalOpen hf)),
          v x * divergence 𝓘(ℝ, Eucl n) X x
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) =
        -∫ x in (Ω : Set (ConformalOpen hf)), mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf))
    (ui : ConformalOpen hf → ℝ) (hui_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 ui)
    (hui_bdry : Set.EqOn ui 0 (frontier (Ω : Set (ConformalOpen hf)))) :
    2 * ∫ x in (Ω : Set (ConformalOpen hf)), Real.exp (-2 * f x.ofWithMetric) *
        inner ℝ (mgradient 𝓘(ℝ, Eucl n) (f ∘ WithMetric.ofWithMetric) x)
          (mgradient 𝓘(ℝ, Eucl n) ui x) * ui x
        ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) =
      -(((n : ℝ) - 4) * ∫ x in (Ω : Set (ConformalOpen hf)),
          Real.exp (-4 * f x.ofWithMetric) * flatNormSqGrad hf x.ofWithMetric * (ui x) ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) +
        ∫ x in (Ω : Set (ConformalOpen hf)),
          Real.exp (-4 * f x.ofWithMetric) * flatLaplacian hf x.ofWithMetric * (ui x) ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) := by
  let dV := riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)
  let sΩ : Set (ConformalOpen hf) := (Ω : Set (ConformalOpen hf))
  have hsΩ : MeasurableSet sΩ := Ω.isOpen.measurableSet
  let fConf : ConformalOpen hf → ℝ := f ∘ WithMetric.ofWithMetric
  have hfConf_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ fConf :=
    hf.comp WithMetric.contMDiff_ofWithMetric
  have hu2_bdry : Set.EqOn (ui ^ 2) 0 (frontier sΩ) := fun x hx ↦ by simp [hui_bdry hx]
  have hweight_c1 : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1
      (fun x : ConformalOpen hf ↦ Real.exp (-2 * fConf x)) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (hfConf_smooth.of_le (by simp)))
  have hgradf_c1 : ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
      (fun x : ConformalOpen hf ↦ (⟨x, mgradient 𝓘(ℝ, Eucl n) fConf x⟩ :
        TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen hf))) := by
    simpa only [one_add_one_eq_two] using
      contMDiff_mgradient (I := 𝓘(ℝ, Eucl n)) (n := 1) (hfConf_smooth.of_le (by simp))
  have hd := hdiv (ui ^ 2)
    (fun x ↦ Real.exp (-2 * fConf x) • mgradient 𝓘(ℝ, Eucl n) fConf x)
    ((hui_smooth.pow 2).of_le (by norm_num)) hu2_bdry
    (hweight_c1.smul_section hgradf_c1)
  have hdiv_pull : ∀ x : ConformalOpen hf,
      divergence 𝓘(ℝ, Eucl n)
          (fun z ↦ Real.exp (-2 * fConf z) • mgradient 𝓘(ℝ, Eucl n) fConf z) x =
        Real.exp (-4 * f x.ofWithMetric) *
          (((n : ℝ) - 4) * flatNormSqGrad hf x.ofWithMetric +
            flatLaplacian hf x.ofWithMetric) := by
    intro x
    let _ : RiemannianBundle (fun w : U ↦ TangentSpace 𝓘(ℝ, Eucl n) w) :=
      ⟨(conformalMetricOpen hf).toRiemannianMetric⟩
    have hiso := isLocalRiemannianIsometry_ofWithMetric_conf hf
    have hvec_eq :
        (fun z : ConformalOpen hf ↦
          Real.exp (-2 * fConf z) • mgradient 𝓘(ℝ, Eucl n) fConf z) =
        fun z ↦ VectorField.mpullback 𝓘(ℝ, Eucl n) 𝓘(ℝ, Eucl n) WithMetric.ofWithMetric
          (fun w : U ↦ Real.exp (-2 * f w) • mgradient 𝓘(ℝ, Eucl n) f w) z := by
      ext z
      have h1 := hiso.mpullback_mgradient_comp (x := z)
        ((hf.mdifferentiable (by simp)) z.ofWithMetric)
      simp only [VectorField.mpullback, map_smul, fConf, Function.comp_apply]
      congr 1
      simpa only [VectorField.mpullback, fConf] using h1.symm
    have hvec_U :
        ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
          (fun w : U ↦ (⟨w,
            Real.exp (-2 * f w) • mgradient 𝓘(ℝ, Eucl n) f w⟩ :
            TangentBundle 𝓘(ℝ, Eucl n) U)) := by
      refine (Real.contDiff_exp.contMDiff.comp
        (contMDiff_const.mul (hf.of_le (by simp)))).smul_section ?_
      simpa only [one_add_one_eq_two] using
        contMDiff_mgradient (I := 𝓘(ℝ, Eucl n)) (n := 1) (hf.of_le (by simp))
    rw [hvec_eq, hiso.divergence_mpullback (x := x)
      ((hvec_U x.ofWithMetric).mdifferentiableAt one_ne_zero),
      divergence_exp_smul_mgradient_conformal hf x.ofWithMetric]
    rfl
  have hmvf_eq :
      ∫ x in sΩ, mvfderiv 𝓘(ℝ, Eucl n) (ui ^ 2) x
          (Real.exp (-2 * fConf x) • mgradient 𝓘(ℝ, Eucl n) fConf x) ∂dV =
        2 * ∫ x in sΩ, Real.exp (-2 * f x.ofWithMetric) *
          inner ℝ (mgradient 𝓘(ℝ, Eucl n) fConf x)
            (mgradient 𝓘(ℝ, Eucl n) ui x) * ui x ∂dV := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hsΩ fun x _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← inner_mgradient,
      mgradient_sq_conformal hf ui hui_smooth x, real_inner_smul_left, real_inner_comm]
    dsimp only [fConf, Function.comp_apply]
    ring
  rw [hmvf_eq] at hd
  have hdiv_int :
      ∫ x in sΩ, (ui ^ 2) x *
          divergence 𝓘(ℝ, Eucl n)
            (fun z ↦ Real.exp (-2 * fConf z) • mgradient 𝓘(ℝ, Eucl n) fConf z)
            x ∂dV =
        ((n : ℝ) - 4) * ∫ x in sΩ,
            Real.exp (-4 * f x.ofWithMetric) *
              flatNormSqGrad hf x.ofWithMetric * (ui x) ^ 2 ∂dV +
          ∫ x in sΩ,
            Real.exp (-4 * f x.ofWithMetric) *
              flatLaplacian hf x.ofWithMetric * (ui x) ^ 2 ∂dV := by
    have hcongr :
        ∫ x in sΩ, (ui ^ 2) x *
            divergence 𝓘(ℝ, Eucl n)
              (fun z ↦ Real.exp (-2 * fConf z) • mgradient 𝓘(ℝ, Eucl n) fConf z)
              x ∂dV =
          ∫ x in sΩ, (((n : ℝ) - 4) * (Real.exp (-4 * f x.ofWithMetric) *
              flatNormSqGrad hf x.ofWithMetric * (ui x) ^ 2) +
            (Real.exp (-4 * f x.ofWithMetric) *
              flatLaplacian hf x.ofWithMetric * (ui x) ^ 2)) ∂dV := by
      refine setIntegral_congr_fun hsΩ fun x _ ↦ ?_
      dsimp only [Pi.pow_apply]
      rw [hdiv_pull x]
      ring
    have hexp4_c : Continuous (fun x : ConformalOpen hf ↦ Real.exp (-4 * f x.ofWithMetric)) :=
      Real.continuous_exp.comp (continuous_const.mul
        (hf.continuous.comp WithMetric.continuous_ofWithMetric))
    have hc1 : Continuous (fun x : ConformalOpen hf ↦
        ((n : ℝ) - 4) * (Real.exp (-4 * f x.ofWithMetric) *
          flatNormSqGrad hf x.ofWithMetric * (ui x) ^ 2)) :=
      continuous_const.mul (((hexp4_c.mul (continuous_flatNormSqGrad_comp hf)).mul
        (hui_smooth.continuous.pow 2)))
    have hc2 : Continuous (fun x : ConformalOpen hf ↦
        Real.exp (-4 * f x.ofWithMetric) *
          flatLaplacian hf x.ofWithMetric * (ui x) ^ 2) :=
      (hexp4_c.mul (continuous_flatLaplacian_comp hf)).mul
        (hui_smooth.continuous.pow 2)
    have hadd := integral_add
      (integrableOn_conformalOpen hf Ω hΩ_compact hc1)
      (integrableOn_conformalOpen hf Ω hΩ_compact hc2)
    rw [hcongr, hadd, integral_const_mul]
  linarith

private lemma conformal_ibp_gradu_sq {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f)
    (Ω : Opens (ConformalOpen hf))
    (hΩ_compact : IsCompact (closure (Ω : Set (ConformalOpen hf))))
    (hdiv : ∀ (v : ConformalOpen hf → ℝ)
        (X : (x : ConformalOpen hf) → TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen hf))) →
      ∫ x in (Ω : Set (ConformalOpen hf)),
          v x * divergence 𝓘(ℝ, Eucl n) X x
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) =
        -∫ x in (Ω : Set (ConformalOpen hf)), mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf))
    (lami : ℝ) (ui : ConformalOpen hf → ℝ) (hui_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 ui)
    (hui_bdry : Set.EqOn ui 0 (frontier (Ω : Set (ConformalOpen hf))))
    (hui_eig : ∀ x ∈ (Ω : Set (ConformalOpen hf)),
      laplaceBeltrami 𝓘(ℝ, Eucl n) ui x = -lami * ui x) :
    ∫ x in (Ω : Set (ConformalOpen hf)), Real.exp (-2 * f x.ofWithMetric) *
        inner ℝ (mgradient 𝓘(ℝ, Eucl n) ui x)
          (mgradient 𝓘(ℝ, Eucl n) ui x)
        ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) =
      lami * ∫ x in (Ω : Set (ConformalOpen hf)),
        Real.exp (-2 * f x.ofWithMetric) * (ui x) ^ 2
        ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) +
      2 * ∫ x in (Ω : Set (ConformalOpen hf)), Real.exp (-2 * f x.ofWithMetric) *
        inner ℝ (mgradient 𝓘(ℝ, Eucl n) (f ∘ WithMetric.ofWithMetric) x)
          (mgradient 𝓘(ℝ, Eucl n) ui x) * ui x
        ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) := by
  let dV := riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)
  let sΩ : Set (ConformalOpen hf) := (Ω : Set (ConformalOpen hf))
  have hsΩ : MeasurableSet sΩ := Ω.isOpen.measurableSet
  let fConf : ConformalOpen hf → ℝ := f ∘ WithMetric.ofWithMetric
  have hfConf_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ fConf :=
    hf.comp WithMetric.contMDiff_ofWithMetric
  have hweight_c1 : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1
      (fun x : ConformalOpen hf ↦ Real.exp (-2 * fConf x)) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (hfConf_smooth.of_le (by simp)))
  have hgradu_c1 : ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
      (fun x : ConformalOpen hf ↦ (⟨x, mgradient 𝓘(ℝ, Eucl n) ui x⟩ :
        TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen hf))) := by
    simpa only [one_add_one_eq_two] using
      contMDiff_mgradient (I := 𝓘(ℝ, Eucl n)) (n := 1) hui_smooth
  have hd := hdiv ui
    (fun x ↦ Real.exp (-2 * fConf x) • mgradient 𝓘(ℝ, Eucl n) ui x)
    (hui_smooth.of_le (by norm_num)) hui_bdry
    (hweight_c1.smul_section hgradu_c1)
  have hmvf_eq :
      ∫ x in sΩ, mvfderiv 𝓘(ℝ, Eucl n) ui x
          (Real.exp (-2 * fConf x) • mgradient 𝓘(ℝ, Eucl n) ui x) ∂dV =
        ∫ x in sΩ, Real.exp (-2 * f x.ofWithMetric) *
          inner ℝ (mgradient 𝓘(ℝ, Eucl n) ui x)
            (mgradient 𝓘(ℝ, Eucl n) ui x) ∂dV := by
    refine setIntegral_congr_fun hsΩ fun x _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← inner_mgradient, real_inner_comm]
    rfl
  have hdiv_eq :
      ∫ x in sΩ, ui x *
          divergence 𝓘(ℝ, Eucl n)
            (fun z ↦ Real.exp (-2 * fConf z) • mgradient 𝓘(ℝ, Eucl n) ui z)
            x ∂dV =
        -(lami * ∫ x in sΩ, Real.exp (-2 * f x.ofWithMetric) * (ui x) ^ 2 ∂dV +
          2 * ∫ x in sΩ, Real.exp (-2 * f x.ofWithMetric) *
            inner ℝ (mgradient 𝓘(ℝ, Eucl n) fConf x)
              (mgradient 𝓘(ℝ, Eucl n) ui x) * ui x ∂dV) := by
    have hcongr :
        ∫ x in sΩ, ui x *
            divergence 𝓘(ℝ, Eucl n)
              (fun z ↦ Real.exp (-2 * fConf z) • mgradient 𝓘(ℝ, Eucl n) ui z)
              x ∂dV =
          ∫ x in sΩ, ((-lami) * (Real.exp (-2 * f x.ofWithMetric) * (ui x) ^ 2) +
            (-2) * (Real.exp (-2 * f x.ofWithMetric) *
              inner ℝ (mgradient 𝓘(ℝ, Eucl n) fConf x)
                (mgradient 𝓘(ℝ, Eucl n) ui x) * ui x)) ∂dV := by
      refine setIntegral_congr_fun hsΩ fun x hx ↦ ?_
      have hdiv_pt :
          divergence 𝓘(ℝ, Eucl n)
              ((fun z ↦ Real.exp (-2 * fConf z)) •
                (fun z ↦ mgradient 𝓘(ℝ, Eucl n) ui z)) x =
            Real.exp (-2 * fConf x) *
              divergence 𝓘(ℝ, Eucl n)
                (fun z ↦ mgradient 𝓘(ℝ, Eucl n) ui z) x +
            mvfderiv 𝓘(ℝ, Eucl n) (fun z ↦ Real.exp (-2 * fConf z)) x
              (mgradient 𝓘(ℝ, Eucl n) ui x) :=
        divergence_smul_function 𝓘(ℝ, Eucl n)
          (fun z ↦ Real.exp (-2 * fConf z))
          (fun z ↦ mgradient 𝓘(ℝ, Eucl n) ui z) x
          (hweight_c1.mdifferentiableAt one_ne_zero) ((hgradu_c1 x).mdifferentiableAt one_ne_zero)
      change ui x * divergence 𝓘(ℝ, Eucl n)
          ((fun z ↦ Real.exp (-2 * fConf z)) •
            (fun z ↦ mgradient 𝓘(ℝ, Eucl n) ui z)) x = _
      rw [hdiv_pt, ← laplaceBeltrami_def, hui_eig x hx, ← inner_mgradient]
      have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * fConf x))
          (fConf x) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) (fConf x) := by
          simpa using (hasDerivAt_id (fConf x)).const_mul (-2)
        exact ((Real.hasDerivAt_exp (-2 * fConf x)).comp (fConf x) h1).congr_deriv
          (mul_comm _ _)
      have hcomp_exp : (fun z ↦ Real.exp (-2 * fConf z)) =
          (fun t : ℝ ↦ Real.exp (-2 * t)) ∘ fConf := rfl
      rw [hcomp_exp, mgradient_comp_hasDerivAt (I := 𝓘(ℝ, Eucl n)) hd_exp
        ((hfConf_smooth.mdifferentiable (by simp)) x), real_inner_smul_left]
      dsimp only [fConf, Function.comp_apply]
      ring
    have hexp2_c : Continuous (fun x : ConformalOpen hf ↦ Real.exp (-2 * f x.ofWithMetric)) :=
      Real.continuous_exp.comp (continuous_const.mul
        (hf.continuous.comp WithMetric.continuous_ofWithMetric))
    have hc1 : Continuous (fun x : ConformalOpen hf ↦
        (-lami) * (Real.exp (-2 * f x.ofWithMetric) * (ui x) ^ 2)) :=
      continuous_const.mul (hexp2_c.mul (hui_smooth.continuous.pow 2))
    have hc2 : Continuous (fun x : ConformalOpen hf ↦
        (-2) * (Real.exp (-2 * f x.ofWithMetric) *
          inner ℝ (mgradient 𝓘(ℝ, Eucl n) fConf x)
            (mgradient 𝓘(ℝ, Eucl n) ui x) * ui x)) :=
      continuous_const.mul ((hexp2_c.mul
        (continuous_inner_mgradient (I := 𝓘(ℝ, Eucl n))
          (hfConf_smooth.of_le (by simp)) (hui_smooth.of_le (by norm_num)))).mul
        hui_smooth.continuous)
    have hadd := integral_add
      (integrableOn_conformalOpen hf Ω hΩ_compact hc1)
      (integrableOn_conformalOpen hf Ω hΩ_compact hc2)
    rw [hcongr, hadd, integral_const_mul, integral_const_mul]
    ring
  linarith

private lemma conformal_rhs_coord_sum {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f)
    (Ω : Opens (ConformalOpen hf))
    (hΩ_compact : IsCompact (closure (Ω : Set (ConformalOpen hf))))
    (hdiv : ∀ (v : ConformalOpen hf → ℝ)
        (X : (x : ConformalOpen hf) → TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen hf))) →
      ∫ x in (Ω : Set (ConformalOpen hf)),
          v x * divergence 𝓘(ℝ, Eucl n) X x
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) =
        -∫ x in (Ω : Set (ConformalOpen hf)), mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf))
    (lami : ℝ) (ui : ConformalOpen hf → ℝ) (hui_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 ui)
    (hui_bdry : Set.EqOn ui 0 (frontier (Ω : Set (ConformalOpen hf))))
    (hui_eig : ∀ x ∈ (Ω : Set (ConformalOpen hf)),
      laplaceBeltrami 𝓘(ℝ, Eucl n) ui x = -lami * ui x) :
    (∑ p : Fin n, ∫ x in (Ω : Set (ConformalOpen hf)), (coordGradTerm hf p ui x) ^ 2
      ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) =
    4 * lami * ∫ x in (Ω : Set (ConformalOpen hf)),
        Real.exp (-2 * f x.ofWithMetric) * (ui x) ^ 2
        ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) -
      ((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) * ∫ x in (Ω : Set (ConformalOpen hf)),
        Real.exp (-4 * f x.ofWithMetric) * flatNormSqGrad hf x.ofWithMetric * (ui x) ^ 2
        ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) -
      2 * (n : ℝ) * ∫ x in (Ω : Set (ConformalOpen hf)),
        Real.exp (-4 * f x.ofWithMetric) * flatLaplacian hf x.ofWithMetric * (ui x) ^ 2
        ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) := by
  let dV := riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)
  let sΩ : Set (ConformalOpen hf) := (Ω : Set (ConformalOpen hf))
  have hsΩ : MeasurableSet sΩ := Ω.isOpen.measurableSet
  let uU : U → ℝ := ui ∘ WithMetric.toWithMetric (conformalMetricOpen hf)
  let fConf : ConformalOpen hf → ℝ := f ∘ WithMetric.ofWithMetric
  have hfConf_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ fConf :=
    hf.comp WithMetric.contMDiff_ofWithMetric
  have huU_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 uU :=
    hui_smooth.comp WithMetric.contMDiff_toWithMetric
  have hpt_sum : ∀ x : ConformalOpen hf,
      (∑ p : Fin n, (coordGradTerm hf p ui x) ^ 2) =
        4 * Real.exp (-4 * f x.ofWithMetric) *
            (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                ⟨(flatMetricOpen U).toRiemannianMetric⟩;
              ‖mgradient 𝓘(ℝ, Eucl n) uU x.ofWithMetric‖ ^ 2) +
          4 * ((n : ℝ) - 2) * Real.exp (-4 * f x.ofWithMetric) *
            (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                ⟨(flatMetricOpen U).toRiemannianMetric⟩;
              inner ℝ (mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
                (mgradient 𝓘(ℝ, Eucl n) uU x.ofWithMetric)) * ui x +
          ((n : ℝ) - 2) ^ 2 * Real.exp (-4 * f x.ofWithMetric) *
            flatNormSqGrad hf x.ofWithMetric * (ui x) ^ 2 := by
    intro x
    rcases x with ⟨y⟩
    have hterm_sq : ∀ p : Fin n,
        (coordGradTerm hf p ui (WithMetric.toWithMetric (conformalMetricOpen hf) y)) ^ 2 =
          4 * Real.exp (-4 * f y) *
            ((let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                ⟨(flatMetricOpen U).toRiemannianMetric⟩;
              inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
                (mgradient 𝓘(ℝ, Eucl n) uU y)) *
            (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                ⟨(flatMetricOpen U).toRiemannianMetric⟩;
              inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
                (mgradient 𝓘(ℝ, Eucl n) uU y))) +
          4 * ((n : ℝ) - 2) * Real.exp (-4 * f y) *
            ui (WithMetric.toWithMetric (conformalMetricOpen hf) y) *
            ((let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                ⟨(flatMetricOpen U).toRiemannianMetric⟩;
              inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
                (mgradient 𝓘(ℝ, Eucl n) f y)) *
            (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                ⟨(flatMetricOpen U).toRiemannianMetric⟩;
              inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
                (mgradient 𝓘(ℝ, Eucl n) uU y))) +
          ((n : ℝ) - 2) ^ 2 * Real.exp (-4 * f y) *
            (ui (WithMetric.toWithMetric (conformalMetricOpen hf) y)) ^ 2 *
            ((let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                ⟨(flatMetricOpen U).toRiemannianMetric⟩;
              inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
                (mgradient 𝓘(ℝ, Eucl n) f y)) *
            (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                ⟨(flatMetricOpen U).toRiemannianMetric⟩;
              inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
                (mgradient 𝓘(ℝ, Eucl n) f y))) := by
      intro p
      have hcoord_U : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ (fun z : U ↦ (z.1 p : ℝ)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p).contDiff.contMDiff.comp contMDiff_subtype_val
      have h1 := inner_mgradient_conformal hf (fun z : U ↦ (z.1 p : ℝ)) uU y
      rw [← flat_inner_mgradient_eq_withMetric U
        ((hcoord_U.mdifferentiable (by simp)) y)
        ((huU_smooth.mdifferentiable (by norm_num)) y)] at h1
      change inner ℝ
          (mgradient 𝓘(ℝ, Eucl n) (coordFun hf p)
            (WithMetric.toWithMetric (conformalMetricOpen hf) y))
          (mgradient 𝓘(ℝ, Eucl n) ui
            (WithMetric.toWithMetric (conformalMetricOpen hf) y)) =
        Real.exp (-2 * f y) *
          (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
              ⟨(flatMetricOpen U).toRiemannianMetric⟩;
            inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
              (mgradient 𝓘(ℝ, Eucl n) uU y)) at h1
      have hexp4 : Real.exp (-2 * f y) * Real.exp (-2 * f y) = Real.exp (-4 * f y) := by
        rw [← Real.exp_add]; ring_nf
      have hcomm :
          (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
              ⟨(flatMetricOpen U).toRiemannianMetric⟩;
            inner ℝ (mgradient 𝓘(ℝ, Eucl n) f y)
              (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)) =
          (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
              ⟨(flatMetricOpen U).toRiemannianMetric⟩;
            inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
              (mgradient 𝓘(ℝ, Eucl n) f y)) := by
        let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
          ⟨(flatMetricOpen U).toRiemannianMetric⟩
        exact real_inner_comm (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
          (mgradient 𝓘(ℝ, Eucl n) f y)
      simp only [coordGradTerm_apply]
      rw [h1, hcomm]
      calc (2 * (Real.exp (-2 * f y) *
              (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                  ⟨(flatMetricOpen U).toRiemannianMetric⟩;
                inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
                  (mgradient 𝓘(ℝ, Eucl n) uU y))) +
            ((n : ℝ) - 2) * Real.exp (-2 * f y) *
              (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                  ⟨(flatMetricOpen U).toRiemannianMetric⟩;
                inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
                  (mgradient 𝓘(ℝ, Eucl n) f y)) *
              ui (WithMetric.toWithMetric (conformalMetricOpen hf) y)) ^ 2
          = (Real.exp (-2 * f y) * Real.exp (-2 * f y)) *
              (4 * ((let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                    ⟨(flatMetricOpen U).toRiemannianMetric⟩;
                  inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
                    (mgradient 𝓘(ℝ, Eucl n) uU y)) *
                (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                    ⟨(flatMetricOpen U).toRiemannianMetric⟩;
                  inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
                    (mgradient 𝓘(ℝ, Eucl n) uU y))) +
              4 * ((n : ℝ) - 2) * ui (WithMetric.toWithMetric (conformalMetricOpen hf) y) *
                ((let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                    ⟨(flatMetricOpen U).toRiemannianMetric⟩;
                  inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
                    (mgradient 𝓘(ℝ, Eucl n) f y)) *
                (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                    ⟨(flatMetricOpen U).toRiemannianMetric⟩;
                  inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
                    (mgradient 𝓘(ℝ, Eucl n) uU y))) +
              ((n : ℝ) - 2) ^ 2 *
                (ui (WithMetric.toWithMetric (conformalMetricOpen hf) y)) ^ 2 *
                ((let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                    ⟨(flatMetricOpen U).toRiemannianMetric⟩;
                  inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
                    (mgradient 𝓘(ℝ, Eucl n) f y)) *
                (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                    ⟨(flatMetricOpen U).toRiemannianMetric⟩;
                  inner ℝ (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) y)
                    (mgradient 𝓘(ℝ, Eucl n) f y)))) := by ring
        _ = _ := by rw [hexp4]; ring
    simp_rw [hterm_sq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← inner_flat_eq_sum_coords U y, ← inner_flat_eq_sum_coords U y,
      ← inner_flat_eq_sum_coords U y]
    let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
      ⟨(flatMetricOpen U).toRiemannianMetric⟩
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    dsimp only [flatNormSqGrad]
    ring
  have hgrad_u_bridge : ∀ x : ConformalOpen hf,
      Real.exp (-4 * f x.ofWithMetric) *
        (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
            ⟨(flatMetricOpen U).toRiemannianMetric⟩;
          ‖mgradient 𝓘(ℝ, Eucl n) uU x.ofWithMetric‖ ^ 2) =
      Real.exp (-2 * f x.ofWithMetric) *
        inner ℝ (mgradient 𝓘(ℝ, Eucl n) ui x)
          (mgradient 𝓘(ℝ, Eucl n) ui x) := by
    intro x
    rcases x with ⟨y⟩
    have h1 := inner_mgradient_conformal hf uU uU y
    rw [← flat_inner_mgradient_eq_withMetric U
      ((huU_smooth.mdifferentiable (by norm_num)) y)
      ((huU_smooth.mdifferentiable (by norm_num)) y)] at h1
    change inner ℝ (mgradient 𝓘(ℝ, Eucl n) ui (WithMetric.toWithMetric _ y))
        (mgradient 𝓘(ℝ, Eucl n) ui (WithMetric.toWithMetric _ y)) =
      Real.exp (-2 * f y) *
        (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
            ⟨(flatMetricOpen U).toRiemannianMetric⟩;
          inner ℝ (mgradient 𝓘(ℝ, Eucl n) uU y)
            (mgradient 𝓘(ℝ, Eucl n) uU y)) at h1
    rw [h1]
    let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
      ⟨(flatMetricOpen U).toRiemannianMetric⟩
    rw [real_inner_self_eq_norm_sq, ← mul_assoc, ← Real.exp_add]
    ring_nf
  have hgrad_fu_bridge : ∀ x : ConformalOpen hf,
      Real.exp (-4 * f x.ofWithMetric) *
        (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
            ⟨(flatMetricOpen U).toRiemannianMetric⟩;
          inner ℝ (mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
            (mgradient 𝓘(ℝ, Eucl n) uU x.ofWithMetric)) =
      Real.exp (-2 * f x.ofWithMetric) *
        inner ℝ (mgradient 𝓘(ℝ, Eucl n) fConf x)
          (mgradient 𝓘(ℝ, Eucl n) ui x) := by
    intro x
    rcases x with ⟨y⟩
    have h1 := inner_mgradient_conformal hf f uU y
    rw [← flat_inner_mgradient_eq_withMetric U
      ((hf.mdifferentiable (by simp)) y)
      ((huU_smooth.mdifferentiable (by norm_num)) y)] at h1
    change inner ℝ (mgradient 𝓘(ℝ, Eucl n) fConf (WithMetric.toWithMetric _ y))
        (mgradient 𝓘(ℝ, Eucl n) ui (WithMetric.toWithMetric _ y)) =
      Real.exp (-2 * f y) *
        (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
            ⟨(flatMetricOpen U).toRiemannianMetric⟩;
          inner ℝ (mgradient 𝓘(ℝ, Eucl n) f y)
            (mgradient 𝓘(ℝ, Eucl n) uU y)) at h1
    rw [h1, ← mul_assoc, ← Real.exp_add]
    ring_nf
  have hint_sum :
      (∑ p : Fin n, ∫ x in sΩ, (coordGradTerm hf p ui x) ^ 2 ∂dV) =
        ∫ x in sΩ, (∑ p : Fin n, (coordGradTerm hf p ui x) ^ 2) ∂dV := by
    have hc_p : ∀ p : Fin n,
        Continuous (fun x : ConformalOpen hf ↦ (coordGradTerm hf p ui x) ^ 2) := by
      intro p
      have hxp_c1 : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 (coordFun hf p) :=
        (contMDiff_coordFun hf p).of_le (by simp)
      have hcoord_U : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ (fun z : U ↦ (z.1 p : ℝ)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p).contDiff.contMDiff.comp contMDiff_subtype_val
      have hflat_in : Continuous (fun x : ConformalOpen hf ↦
          Real.exp (-2 * f x.ofWithMetric) *
            (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                ⟨(flatMetricOpen U).toRiemannianMetric⟩;
              inner ℝ (mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
                (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) x.ofWithMetric))) := by
        have heq : (fun x : ConformalOpen hf ↦
            Real.exp (-2 * f x.ofWithMetric) *
              (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                  ⟨(flatMetricOpen U).toRiemannianMetric⟩;
                inner ℝ (mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
                  (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) x.ofWithMetric))) =
            fun x : ConformalOpen hf ↦
              inner ℝ (mgradient 𝓘(ℝ, Eucl n) fConf x)
                (mgradient 𝓘(ℝ, Eucl n) (coordFun hf p) x) := by
          ext x
          rcases x with ⟨y⟩
          rw [flat_inner_mgradient_eq_withMetric U
            ((hf.mdifferentiable (by simp)) y) ((hcoord_U.mdifferentiable (by simp)) y)]
          exact (inner_mgradient_conformal hf f (fun z : U ↦ (z.1 p : ℝ)) y).symm
        rw [heq]
        exact continuous_inner_mgradient (I := 𝓘(ℝ, Eucl n))
          (hfConf_smooth.of_le (by simp)) hxp_c1
      have h1 := continuous_inner_mgradient (I := 𝓘(ℝ, Eucl n))
        hxp_c1 (hui_smooth.of_le (by norm_num))
      have heq_sq : (fun x : ConformalOpen hf ↦ (coordGradTerm hf p ui x) ^ 2) =
          fun x ↦ ((2 : ℝ) * inner ℝ (mgradient 𝓘(ℝ, Eucl n) (coordFun hf p) x)
              (mgradient 𝓘(ℝ, Eucl n) ui x) +
            ((n : ℝ) - 2) * (Real.exp (-2 * f x.ofWithMetric) *
              (let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
                  ⟨(flatMetricOpen U).toRiemannianMetric⟩;
                inner ℝ (mgradient 𝓘(ℝ, Eucl n) f x.ofWithMetric)
                  (mgradient 𝓘(ℝ, Eucl n) (fun z : U ↦ (z.1 p : ℝ)) x.ofWithMetric))) *
              ui x) ^ 2 := by
        ext x
        simp only [coordGradTerm_apply]
        simp only [mul_assoc]
      rw [heq_sq]
      exact ((continuous_const.mul h1).add
        ((continuous_const.mul hflat_in).mul hui_smooth.continuous)).pow 2
    have hfin : ∀ s : Finset (Fin n),
        (∑ p ∈ s, ∫ x in sΩ, (coordGradTerm hf p ui x) ^ 2 ∂dV) =
          ∫ x in sΩ, (∑ p ∈ s, (coordGradTerm hf p ui x) ^ 2) ∂dV := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hsum_c : ∀ t : Finset (Fin n),
            Continuous (fun x : ConformalOpen hf ↦ ∑ p ∈ t, (coordGradTerm hf p ui x) ^ 2) := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp [continuous_const]
          | insert b t hb iht =>
            simp_rw [Finset.sum_insert hb]
            exact (hc_p b).add iht
        have hadd := integral_add
          (integrableOn_conformalOpen hf Ω hΩ_compact (hc_p a))
          (integrableOn_conformalOpen hf Ω hΩ_compact (hsum_c s))
        rw [ih, ← hadd]
    exact hfin Finset.univ
  rw [hint_sum]
  have hcongr_rhs :
      ∫ x in sΩ, (∑ p : Fin n, (coordGradTerm hf p ui x) ^ 2) ∂dV =
        4 * ∫ x in sΩ, Real.exp (-2 * f x.ofWithMetric) *
            inner ℝ (mgradient 𝓘(ℝ, Eucl n) ui x)
              (mgradient 𝓘(ℝ, Eucl n) ui x) ∂dV +
        (2 * ((n : ℝ) - 2)) * (2 * ∫ x in sΩ, Real.exp (-2 * f x.ofWithMetric) *
            inner ℝ (mgradient 𝓘(ℝ, Eucl n) fConf x)
              (mgradient 𝓘(ℝ, Eucl n) ui x) * ui x ∂dV) +
        ((n : ℝ) - 2) ^ 2 * ∫ x in sΩ,
            Real.exp (-4 * f x.ofWithMetric) *
              flatNormSqGrad hf x.ofWithMetric * (ui x) ^ 2 ∂dV := by
    have hpt_congr :
        ∫ x in sΩ, (∑ p : Fin n, (coordGradTerm hf p ui x) ^ 2) ∂dV =
          ∫ x in sΩ, ((4 * (Real.exp (-2 * f x.ofWithMetric) *
              inner ℝ (mgradient 𝓘(ℝ, Eucl n) ui x)
                (mgradient 𝓘(ℝ, Eucl n) ui x)) +
            (4 * ((n : ℝ) - 2)) * (Real.exp (-2 * f x.ofWithMetric) *
              inner ℝ (mgradient 𝓘(ℝ, Eucl n) fConf x)
                (mgradient 𝓘(ℝ, Eucl n) ui x) * ui x)) +
            ((n : ℝ) - 2) ^ 2 * (Real.exp (-4 * f x.ofWithMetric) *
              flatNormSqGrad hf x.ofWithMetric * (ui x) ^ 2)) ∂dV := by
      refine setIntegral_congr_fun hsΩ fun x _ ↦ ?_
      rw [hpt_sum x]
      have h1 := hgrad_u_bridge x
      have h2 := hgrad_fu_bridge x
      rw [mul_assoc 4, h1, mul_assoc (4 * ((n : ℝ) - 2)), mul_assoc (4 * ((n : ℝ) - 2)), h2]
      ring
    have hexp2_c : Continuous (fun x : ConformalOpen hf ↦ Real.exp (-2 * f x.ofWithMetric)) :=
      Real.continuous_exp.comp (continuous_const.mul
        (hf.continuous.comp WithMetric.continuous_ofWithMetric))
    have hexp4_c : Continuous (fun x : ConformalOpen hf ↦ Real.exp (-4 * f x.ofWithMetric)) :=
      Real.continuous_exp.comp (continuous_const.mul
        (hf.continuous.comp WithMetric.continuous_ofWithMetric))
    have hc_a : Continuous (fun x : ConformalOpen hf ↦
        4 * (Real.exp (-2 * f x.ofWithMetric) *
          inner ℝ (mgradient 𝓘(ℝ, Eucl n) ui x)
            (mgradient 𝓘(ℝ, Eucl n) ui x))) :=
      continuous_const.mul (hexp2_c.mul
        (continuous_inner_mgradient (I := 𝓘(ℝ, Eucl n))
          (hui_smooth.of_le (by norm_num)) (hui_smooth.of_le (by norm_num))))
    have hc_b : Continuous (fun x : ConformalOpen hf ↦
        (4 * ((n : ℝ) - 2)) * (Real.exp (-2 * f x.ofWithMetric) *
          inner ℝ (mgradient 𝓘(ℝ, Eucl n) fConf x)
            (mgradient 𝓘(ℝ, Eucl n) ui x) * ui x)) :=
      continuous_const.mul ((hexp2_c.mul
        (continuous_inner_mgradient (I := 𝓘(ℝ, Eucl n))
          (hfConf_smooth.of_le (by simp)) (hui_smooth.of_le (by norm_num)))).mul
        hui_smooth.continuous)
    have hc_c : Continuous (fun x : ConformalOpen hf ↦
        ((n : ℝ) - 2) ^ 2 * (Real.exp (-4 * f x.ofWithMetric) *
          flatNormSqGrad hf x.ofWithMetric * (ui x) ^ 2)) :=
      continuous_const.mul (((hexp4_c.mul (continuous_flatNormSqGrad_comp hf)).mul
        (hui_smooth.continuous.pow 2)))
    have hadd1 := integral_add
      (integrableOn_conformalOpen hf Ω hΩ_compact (hc_a.add hc_b))
      (integrableOn_conformalOpen hf Ω hΩ_compact hc_c)
    have hadd2 := integral_add
      (integrableOn_conformalOpen hf Ω hΩ_compact hc_a)
      (integrableOn_conformalOpen hf Ω hΩ_compact hc_b)
    simp only [Pi.add_apply] at hadd1
    rw [hpt_congr, hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  rw [hcongr_rhs, conformal_ibp_gradu_sq hf Ω hΩ_compact hdiv lami ui hui_smooth hui_bdry hui_eig,
    conformal_ibp_gradf_gradu hf Ω hΩ_compact hdiv ui hui_smooth hui_bdry]
  ring

/-- **Conformal coordinate-summed universal inequality** (`arXiv:2412.15643`, Sections 4–5):
summing Proposition 1.1 over `p : Fin n` and integrating by parts yields the general conformal
eigenvalue inequality in terms of `e^(-2f)`, `‖∇ f‖_g^2`, and `Δ_g f`. -/
theorem proposition_1_1_general_conformal {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f)
    (Ω : Opens (ConformalOpen hf))
    (hΩ_compact : IsCompact (closure (Ω : Set (ConformalOpen hf))))
    (hdiv : ∀ (v : ConformalOpen hf → ℝ)
        (X : (x : ConformalOpen hf) → TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen hf))) →
      ∫ x in (Ω : Set (ConformalOpen hf)),
          v x * divergence 𝓘(ℝ, Eucl n) X x
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) =
        -∫ x in (Ω : Set (ConformalOpen hf)), mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf))
    {k : ℕ} (lam : Fin (k + 1) → ℝ)
    (hlam_le : ∀ i : Fin k, lam i.castSucc ≤ lam (Fin.last k))
    (u : Fin k → ConformalOpen hf → ℝ)
    (hu_smooth : ∀ i, ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 (u i))
    (hu_bdry : ∀ i, Set.EqOn (u i) 0 (frontier (Ω : Set (ConformalOpen hf))))
    (hu_eig : ∀ i, ∀ x ∈ (Ω : Set (ConformalOpen hf)),
      laplaceBeltrami 𝓘(ℝ, Eucl n) (u i) x = -lam i.castSucc * u i x)
    (hu_ortho : ∀ i j,
      ∫ x in (Ω : Set (ConformalOpen hf)), u i x * u j x
        ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) = if i = j then 1 else 0)
    (hrayleigh : ∀ v : ConformalOpen hf → ℝ,
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf))) →
      (∀ j : Fin k, ∫ x in (Ω : Set (ConformalOpen hf)), v x * u j x
        ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) = 0) →
      lam (Fin.last k) * ∫ x in (Ω : Set (ConformalOpen hf)), v x ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) ≤
        ∫ x in (Ω : Set (ConformalOpen hf)),
          v x * (-laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) :
    ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
        ((n : ℝ) * ∫ x in (Ω : Set (ConformalOpen hf)),
          Real.exp (-2 * f x.ofWithMetric) * (u i x) ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) ≤
      ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
        (4 * lam i.castSucc * ∫ x in (Ω : Set (ConformalOpen hf)),
            Real.exp (-2 * f x.ofWithMetric) * (u i x) ^ 2
            ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) -
          ((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) * ∫ x in (Ω : Set (ConformalOpen hf)),
            Real.exp (-4 * f x.ofWithMetric) * flatNormSqGrad hf x.ofWithMetric * (u i x) ^ 2
            ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) -
          2 * (n : ℝ) * ∫ x in (Ω : Set (ConformalOpen hf)),
            Real.exp (-4 * f x.ofWithMetric) * flatLaplacian hf x.ofWithMetric * (u i x) ^ 2
            ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) := by
  have hbase := proposition_1_1_sum hf Ω hΩ_compact hdiv lam hlam_le u hu_smooth hu_bdry hu_eig
    hu_ortho hrayleigh
  have hlhs : ∀ i : Fin k,
      (∑ p : Fin n, ∫ x in (Ω : Set (ConformalOpen hf)),
        coordFun hf p x * u i x * (-coordGradTerm hf p (u i) x)
        ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) =
      (n : ℝ) * ∫ x in (Ω : Set (ConformalOpen hf)),
        Real.exp (-2 * f x.ofWithMetric) * (u i x) ^ 2
        ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) := fun i ↦
    conformal_lhs_coord_sum hf Ω hΩ_compact hdiv (u i) (hu_smooth i) (hu_bdry i)
  have hrhs : ∀ i : Fin k,
      (∑ p : Fin n, ∫ x in (Ω : Set (ConformalOpen hf)), (coordGradTerm hf p (u i) x) ^ 2
        ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) =
      4 * lam i.castSucc * ∫ x in (Ω : Set (ConformalOpen hf)),
          Real.exp (-2 * f x.ofWithMetric) * (u i x) ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) -
        ((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) * ∫ x in (Ω : Set (ConformalOpen hf)),
          Real.exp (-4 * f x.ofWithMetric) * flatNormSqGrad hf x.ofWithMetric * (u i x) ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) -
        2 * (n : ℝ) * ∫ x in (Ω : Set (ConformalOpen hf)),
          Real.exp (-4 * f x.ofWithMetric) * flatLaplacian hf x.ofWithMetric * (u i x) ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) := fun i ↦
    conformal_rhs_coord_sum hf Ω hΩ_compact hdiv (lam i.castSucc) (u i)
      (hu_smooth i) (hu_bdry i) (hu_eig i)
  calc ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
          ((n : ℝ) * ∫ x in (Ω : Set (ConformalOpen hf)),
            Real.exp (-2 * f x.ofWithMetric) * (u i x) ^ 2
            ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf))
      = ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
          (∑ p : Fin n, ∫ x in (Ω : Set (ConformalOpen hf)),
            coordFun hf p x * u i x * (-coordGradTerm hf p (u i) x)
            ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hlhs i]
    _ ≤ ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
          (∑ p : Fin n, ∫ x in (Ω : Set (ConformalOpen hf)), (coordGradTerm hf p (u i) x) ^ 2
            ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) := hbase
    _ = ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
          (4 * lam i.castSucc * ∫ x in (Ω : Set (ConformalOpen hf)),
              Real.exp (-2 * f x.ofWithMetric) * (u i x) ^ 2
              ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) -
            ((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) * ∫ x in (Ω : Set (ConformalOpen hf)),
              Real.exp (-4 * f x.ofWithMetric) * flatNormSqGrad hf x.ofWithMetric * (u i x) ^ 2
              ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) -
            2 * (n : ℝ) * ∫ x in (Ω : Set (ConformalOpen hf)),
              Real.exp (-4 * f x.ofWithMetric) * flatLaplacian hf x.ofWithMetric * (u i x) ^ 2
              ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hrhs i]

end GeneralConformalSum

end Papers.arxiv_2412_15643
