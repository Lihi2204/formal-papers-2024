module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jukka Tuomela, "On the restriction of
   various Laplace operators on submanifolds", arXiv:2405.11562v1,
   https://arxiv.org/abs/2405.11562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11562.EllipsoidFrameDependence.TildeFrame

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Frame Coefficients and Inner Product `g(X₃, w)` for the Second Ellipsoid Frame

Formalization (in Lean under standard Lean axioms) of the spherical coordinate connection-form
expansion, regularity estimates near `y₃ = 1`, adapted frame invariants (`t₁₁, t₂₂, H, γ₁, γ₂,
γ₃, α₁, α₂`), and the tangential inner product `⟪X₃_tan, w⟫ = -cos(z₂) / (a λ sin²(z₂))` for
`ellipsoidTildeAdaptedFrame` (`laplace.tex`, lines 991–996) of Jukka Tuomela, *"On the restriction
of various Laplace operators on submanifolds"* (`arXiv:2405.11562v1`).

## Main declarations

- `Papers.arxiv_2405_11562.ellipsoidSphericalOpenW`,
  `Papers.arxiv_2405_11562.ellipsoidTilde_omega_sphericalMap`: open chart domain
  `{y | 0 < y₃ ∧ 0 < sin y₂}` and spherical gauge transformation of connection `1`-forms.
- `Papers.arxiv_2405_11562.ellipsoidTilde_coeffs_eq`,
  `Papers.arxiv_2405_11562.ellipsoidTilde_gamma2_eq`,
  `Papers.arxiv_2405_11562.ellipsoidTilde_inner_X₃_w_eq`: frame coefficients `t_{ij}, H, γ_j,
  α_j` and `⟪X₃_tan, w⟫` for `ellipsoidTildeAdaptedFrame` (`laplace.tex`, lines 991–996).

## Source correspondence

- `laplace.tex`, Section 5 (lines 991–996).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Regularity, Derivative, and Spherical Gauge Helpers -/

section SecondFrameHelpers

private abbrev pProj (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k

/-- Open domain `{y | 0 < y₃ ∧ 0 < sin y₂}` for the ellipsoid spherical coordinates. -/
def ellipsoidSphericalOpenW : Set (Fin 3 → ℝ) := {y | 0 < y 2 ∧ 0 < Real.sin (y 1)}

theorem mem_ellipsoidSphericalOpenW_iff {y : Fin 3 → ℝ} :
    y ∈ ellipsoidSphericalOpenW ↔ 0 < y 2 ∧ 0 < Real.sin (y 1) := Iff.rfl

theorem isOpen_ellipsoidSphericalOpenW : IsOpen ellipsoidSphericalOpenW :=
  (isOpen_lt continuous_const (continuous_apply 2)).inter
    (isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_apply 1)))

/-- Product rule `d(f g)(x) = g(x) df(x)` when `f x = 0` and `g` is merely continuous at `x`. -/
theorem hasFDerivAt_mul_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (hf0 : f x = 0)
    (hg : ContinuousAt g x) : HasFDerivAt (fun y ↦ f y * g y) (g x • f') x := by
  rw [hasFDerivAt_iff_isLittleO]; refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  let M : ℝ := |g x| + 1; have hM : 0 < M := by positivity
  let c₁ : ℝ := c / (2 * M); let c₂ : ℝ := c / (2 * (‖f'‖ + 1))
  filter_upwards [Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hf)
      (div_pos hc (mul_pos two_pos hM)),
    Metric.tendsto_nhds.mp hg.tendsto (min 1 c₂)
      (lt_min one_pos (div_pos hc (mul_pos two_pos (by positivity))))] with y hyf hyg
  rw [Real.dist_eq] at hyg
  have hg_bd : |g y| ≤ M := by
    have := abs_add_le (g y - g x) (g x); rw [sub_add_cancel] at this
    linarith [hyg.le, min_le_left 1 c₂]
  have h1 : |f y - f x - f' (y - x)| * |g y| ≤ (c / 2) * ‖y - x‖ := by
    calc _ ≤ (c₁ * ‖y - x‖) * M := by gcongr; exact by simpa [Real.norm_eq_abs] using hyf
      _ = (c / 2) * ‖y - x‖ := by dsimp [c₁]; field_simp [hM.ne']
  have h2 : |f' (y - x)| * |g y - g x| ≤ (c / 2) * ‖y - x‖ := by
    have hle : ‖f'‖ / (‖f'‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc _ ≤ (‖f'‖ * ‖y - x‖) * c₂ := by
          gcongr; exacts [f'.le_opNorm _, hyg.le.trans (min_le_right 1 c₂)]
      _ = (‖f'‖ / (‖f'‖ + 1)) * ((c / 2) * ‖y - x‖) := by
          dsimp [c₂]; field_simp [show ‖f'‖ + 1 ≠ 0 by positivity]
      _ ≤ 1 * ((c / 2) * ‖y - x‖) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (c / 2) * ‖y - x‖ := one_mul _
  have hsp : f y * g y - f x * g x - (g x • f') (y - x) =
      (f y - f x - f' (y - x)) * g y + f' (y - x) * (g y - g x) := by
    rw [smul_apply, smul_eq_mul, hf0]; ring
  rw [hsp, Real.norm_eq_abs]; exact (abs_add_le _ _).trans (by simp only [abs_mul]; linarith)

/-- Vanishing derivative of `f * g` when `f x = 0`, `g x = 0`, `f` is differentiable, and `g` is
continuous at `x`. -/
theorem hasFDerivAt_mul_of_eq_zero_both {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (hf0 : f x = 0)
    (hg : ContinuousAt g x) (hg0 : g x = 0) :
    HasFDerivAt (fun y ↦ f y * g y) (0 : E →L[ℝ] ℝ) x :=
  (hasFDerivAt_mul_of_eq_zero hf hf0 hg).congr_fderiv (by ext v; simp [hg0])

/-- Derivative of `(y 2 - 1) * g y` at a point `y₀` with `y₀ 2 = 1` for continuous `g`. -/
theorem hasFDerivAt_sub_one_mul {g : (Fin 3 → ℝ) → ℝ} {y₀ : Fin 3 → ℝ}
    (hy₀ : y₀ 2 = 1) (hg : ContinuousAt g y₀) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ (y 2 - 1) * g y)
      (g y₀ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) y₀ :=
  hasFDerivAt_mul_of_eq_zero ((pProj 2).hasFDerivAt.sub_const 1) (by simp [hy₀]) hg

/-- Vanishing derivative of `(y 2 - 1) ^ 2 * φ y` at `y₀ 2 = 1` for continuous `φ`. -/
theorem hasFDerivAt_sub_one_sq_mul {φ : (Fin 3 → ℝ) → ℝ} {y₀ : Fin 3 → ℝ}
    (hy₀ : y₀ 2 = 1) (hφ : ContinuousAt φ y₀) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ (y 2 - 1) ^ 2 * φ y) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) y₀ := by
  have hcont : ContinuousAt (fun y : Fin 3 → ℝ ↦ (y 2 - 1) * φ y) y₀ :=
    ((continuous_apply 2).continuousAt.sub continuousAt_const).mul hφ
  exact ((hasFDerivAt_sub_one_mul hy₀ hcont).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_fderiv (by ext v; simp [hy₀])

/-- Product-rule formula for `fderiv ℝ (fun z ↦ (z 2 - 1) * f z) y w`. -/
theorem fderiv_sub_one_mul {f : (Fin 3 → ℝ) → ℝ} {y : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f y) (w : Fin 3 → ℝ) :
    fderiv ℝ (fun z : Fin 3 → ℝ ↦ (z 2 - 1) * f z) y w =
      w 2 * f y + (y 2 - 1) * fderiv ℝ f y w := by
  have h := ((pProj 2).hasFDerivAt.sub_const 1).fun_mul hf.hasFDerivAt
  change HasFDerivAt (fun z : Fin 3 → ℝ ↦ (z 2 - 1) * f z) _ y at h
  rw [h.fderiv]; simp [pProj]; ring

theorem contDiffAt_sin1 (y : Fin 3 → ℝ) :
    ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ ↦ Real.sin (z 1)) y :=
  (Real.contDiff_sin.comp (pProj 1).contDiff).contDiffAt

theorem contDiffAt_cos1 (y : Fin 3 → ℝ) :
    ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ ↦ Real.cos (z 1)) y :=
  (Real.contDiff_cos.comp (pProj 1).contDiff).contDiffAt

private lemma contDiffAt_sqrt_of_eq {f g : (Fin 3 → ℝ) → ℝ} {y : Fin 3 → ℝ}
    (h : ∀ z, f z = Real.sqrt (g z)) (hg : ContDiffAt ℝ ∞ g y) (hg0 : g y ≠ 0) :
    ContDiffAt ℝ ∞ f y := by
  rw [funext h]; exact (Real.contDiffAt_sqrt hg0).comp y hg

theorem contDiffAt_ellipsoidLambda {a : ℝ} (ha : 0 < a) (y : Fin 3 → ℝ) :
    ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ ↦ ellipsoidLambda a (z 1)) y :=
  contDiffAt_sqrt_of_eq (fun z ↦ by rw [← Real.sqrt_sq (ellipsoidLambda_pos ha (z 1)).le,
    ellipsoidLambda_sq]) ((contDiffAt_const.mul ((contDiffAt_cos1 y).pow 2)).add
      ((contDiffAt_sin1 y).pow 2))
    (by have := ellipsoidLambda_pos ha (y 1); rw [← ellipsoidLambda_sq]; positivity)

theorem contDiffAt_ellipsoidHatLambda {a : ℝ} (ha : 0 < a) (y : Fin 3 → ℝ) :
    ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ ↦ ellipsoidHatLambda a (z 1)) y :=
  contDiffAt_sqrt_of_eq (fun z ↦ by rw [← Real.sqrt_sq (ellipsoidHatLambda_pos ha (z 1)).le,
    ellipsoidHatLambda_sq]) ((contDiffAt_const.mul ((contDiffAt_sin1 y).pow 2)).add
      ((contDiffAt_cos1 y).pow 2))
    (by have := ellipsoidHatLambda_pos ha (y 1); rw [← ellipsoidHatLambda_sq]; positivity)

theorem contDiffAt_sqrt_ellipsoidMu0 {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy : y ∈ ellipsoidSphericalOpenW) :
    ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ ↦ Real.sqrt (ellipsoidMu0 a z)) y := by
  have hy2 : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ ↦ z 2) y := (pProj 2).contDiff.contDiffAt
  have hsq : (y 2 - 1) ^ 2 * ellipsoidHatLambda a (y 1) ^ 2 +
      a ^ 2 * y 2 ^ 2 * Real.sin (y 1) ^ 2 ≠ 0 := by
    rw [← ellipsoidMu0_def]; exact (ellipsoidMu0_pos ha hy.1 hy.2).ne'
  exact contDiffAt_sqrt_of_eq (fun z ↦ by rw [ellipsoidMu0_def])
    ((((hy2.sub contDiffAt_const).pow 2).mul ((contDiffAt_ellipsoidHatLambda ha y).pow 2)).add
      ((contDiffAt_const.mul (hy2.pow 2)).mul ((contDiffAt_sin1 y).pow 2))) hsq

theorem contDiffAt_sqrt_ellipsoidMu1 {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy : y ∈ ellipsoidSphericalOpenW) :
    ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ ↦ Real.sqrt (ellipsoidMu1 a z)) y := by
  have hy2 : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ ↦ z 2) y := (pProj 2).contDiff.contDiffAt
  have hsq : (y 2 - 1) ^ 2 +
      y 2 ^ 2 * ellipsoidLambda a (y 1) ^ 2 * Real.sin (y 1) ^ 2 ≠ 0 := by
    rw [← ellipsoidMu1_def]; exact (ellipsoidMu1_pos ha hy.1 hy.2).ne'
  exact contDiffAt_sqrt_of_eq (fun z ↦ by rw [ellipsoidMu1_def])
    (((hy2.sub contDiffAt_const).pow 2).add
      (((hy2.pow 2).mul ((contDiffAt_ellipsoidLambda ha y).pow 2)).mul ((contDiffAt_sin1 y).pow 2)))
    hsq

private lemma sqrt_ellipsoidMu_at_one {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ} (hy1 : y 2 = 1)
    (hy₂ : 0 < Real.sin (y 1)) :
    Real.sqrt (ellipsoidMu0 a y) = a * Real.sin (y 1) ∧
      Real.sqrt (ellipsoidMu1 a y) = ellipsoidLambda a (y 1) * Real.sin (y 1) := by
  have hlam_pos := ellipsoidLambda_pos ha (y 1); refine ⟨?_, ?_⟩
  · rw [ellipsoidMu0_def, hy1, sub_self, zero_pow two_ne_zero, zero_mul, zero_add, one_pow, mul_one,
      show a ^ 2 * Real.sin (y 1) ^ 2 = (a * Real.sin (y 1)) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg ha.le hy₂.le)]
  · rw [ellipsoidMu1_def, hy1, sub_self, zero_pow two_ne_zero, zero_add, one_pow, one_mul,
      show ellipsoidLambda a (y 1) ^ 2 * Real.sin (y 1) ^ 2 =
        (ellipsoidLambda a (y 1) * Real.sin (y 1)) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg hlam_pos.le hy₂.le)]

theorem contDiffAt_ellipsoidTildeRotSph {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy : y ∈ ellipsoidSphericalOpenW) (i k : Fin 3) :
    ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ ↦ ellipsoidTildeRotSph a z i k) y := by
  have hs := contDiffAt_sin1 y; have hc := contDiffAt_cos1 y
  have hy2 : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ ↦ z 2) y := (pProj 2).contDiff.contDiffAt
  have ht := hy2.sub (contDiffAt_const (c := (1 : ℝ)))
  have hlam := contDiffAt_ellipsoidLambda ha y
  have hs0 := contDiffAt_sqrt_ellipsoidMu0 ha hy; have hs1 := contDiffAt_sqrt_ellipsoidMu1 ha hy
  have hlam_pos := ellipsoidLambda_pos ha (y 1)
  have hs0_pos := Real.sqrt_pos_of_pos (ellipsoidMu0_pos ha hy.1 hy.2)
  have hs1_pos := Real.sqrt_pos_of_pos (ellipsoidMu1_pos ha hy.1 hy.2)
  simp only [ellipsoidTildeRotSph_def]; fin_cases i <;> fin_cases k
  · exact ((contDiffAt_const.mul hy2).mul hs).fun_div hs0 hs0_pos.ne'
  · exact (((((contDiffAt_const (c := -(1 - a ^ 2))).mul ht).mul hs).mul hc).fun_div
      (hlam.mul hs0) (mul_ne_zero hlam_pos.ne' hs0_pos.ne'))
  · exact (contDiffAt_const.mul ht).fun_div (hlam.mul hs0) (mul_ne_zero hlam_pos.ne' hs0_pos.ne')
  · exact (((((contDiffAt_const.mul hy2).mul ht).mul (hs.pow 2)).mul hc).fun_div
      (hs0.mul hs1) (mul_ne_zero hs0_pos.ne' hs1_pos.ne'))
  · exact (contDiffAt_const.mul hs1).fun_div (hlam.mul hs0) (mul_ne_zero hlam_pos.ne' hs0_pos.ne')
  · exact ((((contDiffAt_const.mul (ht.pow 2)).mul hs).mul hc).fun_div
      (hlam.mul (hs0.mul hs1)) (by positivity))
  · exact ht.neg.fun_div hs1 hs1_pos.ne'
  · exact contDiffAt_const
  · exact ((hy2.mul hlam).mul hs).fun_div hs1 hs1_pos.ne'

theorem ellipsoidTildeRotSph_eq_ite_of_y2_eq_one {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy1 : y 2 = 1) (hy₂ : 0 < Real.sin (y 1)) (i k : Fin 3) :
    ellipsoidTildeRotSph a y i k = if i = k then 1 else 0 := by
  obtain ⟨hs0, hs1⟩ := sqrt_ellipsoidMu_at_one ha hy1 hy₂
  have hlam_ne := (ellipsoidLambda_pos ha (y 1)).ne'
  fin_cases i <;> fin_cases k <;> simp only [ellipsoidTildeRotSph_def, hy1, sub_self,
      zero_pow two_ne_zero, hs0, hs1, mul_one, mul_zero, zero_mul, zero_div, neg_zero, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq] <;>
    field_simp [ha.ne', hy₂.ne', hlam_ne]

/-- Spherical-coordinate gauge transformation law for the connection `1`-forms `ω_{ij}` of
`ellipsoidTildeAdaptedFrame`. -/
theorem ellipsoidTilde_omega_sphericalMap {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy : y ∈ ellipsoidSphericalOpenW) (i j : Fin 3) (w : Fin 3 → ℝ) :
    let x := ellipsoidSphericalMap a y
    let v : TangentSpace 𝓘(ℝ, EllipsoidAmbient) x :=
      (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).symm (fderiv ℝ (ellipsoidSphericalMap a) y w)
    (ellipsoidTildeAdaptedFrame ha).omega i j x ![v] =
      (∑ k : Fin 3,
        ellipsoidTildeRotSph a y i k * fderiv ℝ (fun y' ↦ ellipsoidTildeRotSph a y' j k) y w) +
        ∑ m : Fin 3, ∑ k : Fin 3, ellipsoidTildeRotSph a y i m *
          ellipsoidTildeRotSph a y j k * (ellipsoidAdaptedFrame ha).omega m k x ![v] := by
  intro x v; have hx := ellipsoidSphericalMap_mem_openU₀ ha hy.1 hy.2
  have hv : NormedSpace.fromTangentSpace x v = fderiv ℝ (ellipsoidSphericalMap a) y w :=
    (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).apply_symm_apply _
  rw [(ellipsoidTildeAdaptedFrame ha).omega_apply hx i j ![v], Matrix.cons_val_zero,
    TauCeti.Manifold.inner_tangentSpace_vectorSpace, ellipsoidTildeAdaptedFrame_b_fromTangentSpace,
    leviCivitaConnection_ellipsoidTildeAdaptedFrame_b ha hx j v, hv]
  have hdiff_p := ((contDiff_ellipsoidSphericalMap a).differentiable (by simp)) y
  have hdiff_B (k : Fin 3) : DifferentiableAt ℝ (fun z ↦ ellipsoidFrameB a z k) x :=
    ((contDiffOn_ellipsoidFrameB a k).contDiffAt
      (isOpen_ellipsoidOpenU₀.mem_nhds hx)).differentiableAt (by simp)
  have hcomp_t : fderiv ℝ (fun z ↦ ellipsoidTildeFrameB a z j) x
        (fderiv ℝ (ellipsoidSphericalMap a) y w) =
      fderiv ℝ (fun y' ↦ ellipsoidTildeFrameB a (ellipsoidSphericalMap a y') j) y w := by
    have hf1 := ((contDiffOn_ellipsoidTildeFrameB ha j).contDiffAt
      (isOpen_ellipsoidOpenU₀.mem_nhds hx)).differentiableAt (by simp)
    rw [← ContinuousLinearMap.comp_apply,
      ← (hf1.hasFDerivAt.comp y hdiff_p.hasFDerivAt).fderiv]; rfl
  have hev_t : (fun y' ↦ ellipsoidTildeFrameB a (ellipsoidSphericalMap a y') j) =ᶠ[𝓝 y]
      fun y' ↦ ∑ k : Fin 3, ellipsoidTildeRotSph a y' j k •
        ellipsoidFrameB a (ellipsoidSphericalMap a y') k := by
    filter_upwards [isOpen_ellipsoidSphericalOpenW.mem_nhds hy] with y' hy'
    simp only [ellipsoidTildeFrameB_def, ellipsoidTildeRotCart_sphericalMap ha hy'.1 hy'.2]
  have hdiff_R (k : Fin 3) := (contDiffAt_ellipsoidTildeRotSph ha hy j k).differentiableAt (by simp)
  have hB_comp (k : Fin 3) : HasFDerivAt (fun y' ↦ ellipsoidFrameB a (ellipsoidSphericalMap a y') k)
      ((fderiv ℝ (fun z ↦ ellipsoidFrameB a z k) x).comp (fderiv ℝ (ellipsoidSphericalMap a) y))
      y := (hdiff_B k).hasFDerivAt.comp y hdiff_p.hasFDerivAt
  have hsum_deriv : fderiv ℝ (fun y' ↦ ∑ k : Fin 3, ellipsoidTildeRotSph a y' j k •
        ellipsoidFrameB a (ellipsoidSphericalMap a y') k) y w =
      ∑ k : Fin 3, ((fderiv ℝ (fun y' ↦ ellipsoidTildeRotSph a y' j k) y w) •
          ellipsoidFrameB a x k + ellipsoidTildeRotSph a y j k •
          fderiv ℝ (fun z ↦ ellipsoidFrameB a z k) x (fderiv ℝ (ellipsoidSphericalMap a) y w)) := by
    have hsm (k : Fin 3) := (hdiff_R k).hasFDerivAt.fun_smul (hB_comp k)
    rw [(HasFDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) ↦ hsm k).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.comp_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _
  have hB_orth := orthonormal_iff_ite.mp (orthonormal_ellipsoidFrameB a hx)
  have hω_eq (m k : Fin 3) : (ellipsoidAdaptedFrame ha).omega m k x ![v] =
      inner ℝ (ellipsoidFrameB a x m) (fderiv ℝ (fun z ↦ ellipsoidFrameB a z k) x
        (fderiv ℝ (ellipsoidSphericalMap a) y w)) := by
    rw [(ellipsoidAdaptedFrame ha).omega_apply hx m k ![v], Matrix.cons_val_zero,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace, ellipsoidAdaptedFrame_b_fromTangentSpace,
      leviCivitaConnection_ellipsoidAdaptedFrame_b ha hx k v, hv]
  rw [hcomp_t, hev_t.fderiv_eq, hsum_deriv, ellipsoidTildeFrameB_def]
  dsimp only [x]; simp only [ellipsoidTildeRotCart_sphericalMap ha hy.1 hy.2]
  rw [sum_inner]; simp_rw [inner_sum, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
    (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  · simp only [hB_orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rw [← hω_eq]; ring

private lemma ellipsoidTilde_omega_sphericalMap_at_one {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy : y ∈ ellipsoidSphericalOpenW) (hy1 : y 2 = 1) (i j : Fin 3) (w : Fin 3 → ℝ) :
    let x := ellipsoidSphericalMap a y
    let v : TangentSpace 𝓘(ℝ, EllipsoidAmbient) x :=
      (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).symm (fderiv ℝ (ellipsoidSphericalMap a) y w)
    (ellipsoidTildeAdaptedFrame ha).omega i j x ![v] =
      fderiv ℝ (fun y' ↦ ellipsoidTildeRotSph a y' j i) y w +
        (ellipsoidAdaptedFrame ha).omega i j x ![v] := by
  intro x v; rw [ellipsoidTilde_omega_sphericalMap ha hy i j w]; dsimp only [x, v]
  simp only [ellipsoidTildeRotSph_eq_ite_of_y2_eq_one ha hy1 hy.2, ite_mul, mul_ite, one_mul,
    zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Auxiliary rational factor `φ₁₁` in the `(y₃ - 1)²` expansion of `R̃₁₁`. -/
def ellipsoidPhi11 (a : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (a ^ 2 - ellipsoidLambda a (y 1) ^ 2 * ellipsoidHatLambda a (y 1) ^ 2) /
    (ellipsoidLambda a (y 1) * Real.sqrt (ellipsoidMu0 a y) *
      (a * Real.sqrt (ellipsoidMu1 a y) + ellipsoidLambda a (y 1) * Real.sqrt (ellipsoidMu0 a y)))

/-- Auxiliary rational factor `G₁₀` in `R̃₁₀ = (y₃ - 1) G₁₀`. -/
def ellipsoidG10 (a : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (1 - a ^ 2) * y 2 * Real.sin (y 1) ^ 2 * Real.cos (y 1) /
    (Real.sqrt (ellipsoidMu0 a y) * Real.sqrt (ellipsoidMu1 a y))

/-- Leading `O(1)` part of `G₁₀` along `y₃ = 1`. -/
def ellipsoidG10Lead (a : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (1 - a ^ 2) * Real.cos (y 1) / (a * y 2 * ellipsoidLambda a (y 1))

/-- Remainder factor `ψ₁₀` in `G₁₀ = G₁₀Lead + (y₃ - 1)² ψ₁₀`. -/
def ellipsoidPsi10 (a : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  let s := Real.sin (y 1); let lam := ellipsoidLambda a (y 1)
  let hatLam := ellipsoidHatLambda a (y 1); let s0 := Real.sqrt (ellipsoidMu0 a y)
  let s1 := Real.sqrt (ellipsoidMu1 a y)
  (-((1 - a ^ 2) * Real.cos (y 1) * ((y 2 - 1) ^ 2 * hatLam ^ 2 +
      y 2 ^ 2 * lam ^ 2 * hatLam ^ 2 * s ^ 2 + a ^ 2 * y 2 ^ 2 * s ^ 2)) /
    (a * y 2 * lam * s0 * s1 * (s0 * s1 + a * y 2 ^ 2 * lam * s ^ 2)))

/-- Leading `O(1)` part of `(y₃ λ² sin y₂ / (a √μ₁)) G₁₀` along `y₃ = 1`. -/
def ellipsoidG0Lead (a : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (1 - a ^ 2) * Real.cos (y 1) / (a ^ 2 * y 2)

/-- Remainder factor `ψ_{G0}` in `(y₃ λ² sin y₂ / (a √μ₁)) G₁₀ = G₀Lead + (y₃ - 1)² ψ_{G0}`. -/
def ellipsoidPsiG0 (a : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  let s := Real.sin (y 1); let lam := ellipsoidLambda a (y 1)
  let s0 := Real.sqrt (ellipsoidMu0 a y); let s1 := Real.sqrt (ellipsoidMu1 a y)
  (-(1 - a ^ 2) * Real.cos (y 1) * (y 2 ^ 2 * lam ^ 2 * s ^ 2 * ellipsoidHatLambda a (y 1) ^ 2 +
      s0 * (a * y 2 * s + s0)) / (a ^ 2 * y 2 * s0 * s1 ^ 2 * (a * y 2 * s + s0)))

theorem ellipsoidG10_def (a : ℝ) (y : Fin 3 → ℝ) :
    ellipsoidG10 a y = (1 - a ^ 2) * y 2 * Real.sin (y 1) ^ 2 * Real.cos (y 1) /
      (Real.sqrt (ellipsoidMu0 a y) * Real.sqrt (ellipsoidMu1 a y)) := (rfl)

theorem ellipsoidG10Lead_def (a : ℝ) (y : Fin 3 → ℝ) :
    ellipsoidG10Lead a y = (1 - a ^ 2) * Real.cos (y 1) / (a * y 2 * ellipsoidLambda a (y 1)) :=
  (rfl)

theorem ellipsoidG0Lead_def (a : ℝ) (y : Fin 3 → ℝ) :
    ellipsoidG0Lead a y = (1 - a ^ 2) * Real.cos (y 1) / (a ^ 2 * y 2) := (rfl)

/-- Continuity and smoothness of the auxiliary ellipsoid gauge functions on
`ellipsoidSphericalOpenW`. -/
theorem ellipsoidAux_reg {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy : y ∈ ellipsoidSphericalOpenW) :
    ContinuousAt (ellipsoidPhi11 a) y ∧ ContDiffAt ℝ ∞ (ellipsoidG10 a) y ∧
      ContinuousAt (ellipsoidPsi10 a) y ∧ ContDiffAt ℝ ∞ (ellipsoidG0Lead a) y ∧
      ContinuousAt (ellipsoidPsiG0 a) y ∧ ContDiffAt ℝ ∞ (ellipsoidG10Lead a) y := by
  have hs := contDiffAt_sin1 y; have hc := contDiffAt_cos1 y
  have hy2 : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ ↦ z 2) y := (pProj 2).contDiff.contDiffAt
  have hlam := contDiffAt_ellipsoidLambda ha y; have hhat := contDiffAt_ellipsoidHatLambda ha y
  have hs0 := contDiffAt_sqrt_ellipsoidMu0 ha hy; have hs1 := contDiffAt_sqrt_ellipsoidMu1 ha hy
  have hlam_pos := ellipsoidLambda_pos ha (y 1); have hy2_pos := hy.1; have hs_pos := hy.2
  have hs0_pos := Real.sqrt_pos_of_pos (ellipsoidMu0_pos ha hy.1 hy.2)
  have hs1_pos := Real.sqrt_pos_of_pos (ellipsoidMu1_pos ha hy.1 hy.2)
  have hsc := hs.continuousAt; have hcc := hc.continuousAt; have hyc := hy2.continuousAt
  have hlc := hlam.continuousAt; have hhc := hhat.continuousAt
  have hs0c := hs0.continuousAt; have hs1c := hs1.continuousAt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousAt_const.sub ((hlc.pow 2).mul (hhc.pow 2))).div
      ((hlc.mul hs0c).mul ((continuousAt_const.mul hs1c).add (hlc.mul hs0c))) (by positivity)
  · exact ((((contDiffAt_const.mul hy2).mul (hs.pow 2)).mul hc).fun_div (hs0.mul hs1)
      (by positivity))
  · exact (((continuousAt_const.mul hcc).mul ((((hyc.sub continuousAt_const).pow 2).mul
        (hhc.pow 2)).add ((((hyc.pow 2).mul (hlc.pow 2)).mul (hhc.pow 2)).mul (hsc.pow 2))
        |>.add ((continuousAt_const.mul (hyc.pow 2)).mul (hsc.pow 2)))).neg).div
      ((((((continuousAt_const.mul hyc).mul hlc).mul hs0c).mul hs1c).mul
        ((hs0c.mul hs1c).add ((((continuousAt_const.mul (hyc.pow 2)).mul hlc).mul (hsc.pow 2))))))
      (by positivity)
  · exact (contDiffAt_const.mul hc).fun_div (contDiffAt_const.mul hy2) (by positivity)
  · exact ((continuousAt_const.mul hcc).mul
      (((((hyc.pow 2).mul (hlc.pow 2)).mul (hsc.pow 2)).mul (hhc.pow 2)).add
        (hs0c.mul (((continuousAt_const.mul hyc).mul hsc).add hs0c)))).div
      ((((continuousAt_const.mul hyc).mul hs0c).mul (hs1c.pow 2)).mul
        (((continuousAt_const.mul hyc).mul hsc).add hs0c)) (by positivity)
  · exact (contDiffAt_const.mul hc).fun_div ((contDiffAt_const.mul hy2).mul hlam) (by positivity)

/-- Factorization identities isolating `(y₃ - 1)` and `(y₃ - 1)²` remainders in `R̃₁₀`, `R̃₁₁`,
and `G₁₀` on `ellipsoidSphericalOpenW`. -/
theorem ellipsoidTildeRotSph_eq_factors {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy : y ∈ ellipsoidSphericalOpenW) :
    ellipsoidTildeRotSph a y 1 0 = (y 2 - 1) * ellipsoidG10 a y ∧
      ellipsoidTildeRotSph a y 1 1 = 1 + (y 2 - 1) ^ 2 * ellipsoidPhi11 a y ∧
      ellipsoidG10 a y = ellipsoidG10Lead a y + (y 2 - 1) ^ 2 * ellipsoidPsi10 a y ∧
      (y 2 * ellipsoidLambda a (y 1) ^ 2 * Real.sin (y 1) /
          (a * Real.sqrt (ellipsoidMu1 a y))) * ellipsoidG10 a y =
        ellipsoidG0Lead a y + (y 2 - 1) ^ 2 * ellipsoidPsiG0 a y := by
  have hlam_pos := ellipsoidLambda_pos ha (y 1); have hy2_pos := hy.1; have hs_pos := hy.2
  have hs0_pos := Real.sqrt_pos_of_pos (ellipsoidMu0_pos ha hy.1 hy.2)
  have hs1_pos := Real.sqrt_pos_of_pos (ellipsoidMu1_pos ha hy.1 hy.2)
  have hs0_sq := Real.sq_sqrt (ellipsoidMu0_pos ha hy.1 hy.2).le
  have hs1_sq := Real.sq_sqrt (ellipsoidMu1_pos ha hy.1 hy.2).le
  refine ⟨by rw [ellipsoidTildeRotSph_def]; dsimp [ellipsoidG10]; ring, ?_, ?_, ?_⟩
  · have hden : a * Real.sqrt (ellipsoidMu1 a y) +
        ellipsoidLambda a (y 1) * Real.sqrt (ellipsoidMu0 a y) ≠ 0 := by positivity
    rw [ellipsoidTildeRotSph_def]; dsimp only [ellipsoidPhi11]
    field_simp [hlam_pos.ne', hs0_pos.ne', hden]
    ring_nf; rw [hs1_sq, hs0_sq, ellipsoidMu1_def, ellipsoidMu0_def]; ring
  · have hden : Real.sqrt (ellipsoidMu0 a y) * Real.sqrt (ellipsoidMu1 a y) +
        a * y 2 ^ 2 * ellipsoidLambda a (y 1) * Real.sin (y 1) ^ 2 ≠ 0 := by positivity
    dsimp only [ellipsoidG10, ellipsoidG10Lead, ellipsoidPsi10]
    field_simp [ha.ne', hy2_pos.ne', hlam_pos.ne', hs0_pos.ne', hs1_pos.ne', hden]
    ring_nf; rw [hs0_sq, hs1_sq, ellipsoidMu0_def, ellipsoidMu1_def]; ring
  · have hden : a * y 2 * Real.sin (y 1) + Real.sqrt (ellipsoidMu0 a y) ≠ 0 := by positivity
    dsimp only [ellipsoidG10, ellipsoidG0Lead, ellipsoidPsiG0]
    field_simp [ha.ne', hy2_pos.ne', hs0_pos.ne', hs1_pos.ne', hden]
    ring_nf; rw [hs0_sq, hs1_sq, ellipsoidMu0_def, ellipsoidMu1_def]; ring

private lemma hasFDerivAt_ellipsoidLambda {a : ℝ} (ha : 0 < a) (y : Fin 3 → ℝ) :
    HasFDerivAt (fun z : Fin 3 → ℝ ↦ ellipsoidLambda a (z 1))
      (((1 - a ^ 2) * Real.sin (y 1) * Real.cos (y 1) / ellipsoidLambda a (y 1)) • pProj 1) y := by
  have hlam_pos := ellipsoidLambda_pos ha (y 1)
  have hsq_pos : 0 < a ^ 2 * Real.cos (y 1) ^ 2 + Real.sin (y 1) ^ 2 := by
    rw [← ellipsoidLambda_sq]; exact pow_pos hlam_pos 2
  have h1d : HasDerivAt (fun t ↦ a ^ 2 * Real.cos t ^ 2 + Real.sin t ^ 2)
      (2 * (1 - a ^ 2) * Real.sin (y 1) * Real.cos (y 1)) (y 1) := by
    convert ((Real.hasDerivAt_cos (y 1)).pow 2).const_mul (a ^ 2)
      |>.add ((Real.hasDerivAt_sin (y 1)).pow 2) using 1; ring
  rw [show (fun z : Fin 3 → ℝ ↦ ellipsoidLambda a (z 1)) =
      fun z ↦ Real.sqrt (a ^ 2 * Real.cos (z 1) ^ 2 + Real.sin (z 1) ^ 2) from funext fun z ↦ by
        rw [← Real.sqrt_sq (ellipsoidLambda_pos ha (z 1)).le, ellipsoidLambda_sq]]
  refine (((Real.hasDerivAt_sqrt hsq_pos.ne').comp (y 1) h1d).comp_hasFDerivAt y
    (pProj 1).hasFDerivAt).congr_fderiv ?_
  ext v; have hs : Real.sqrt (a ^ 2 * Real.cos (y 1) ^ 2 + Real.sin (y 1) ^ 2) =
      ellipsoidLambda a (y 1) := by rw [← ellipsoidLambda_sq, Real.sqrt_sq hlam_pos.le]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hs]
  field_simp [hlam_pos.ne']

private lemma hasFDerivAt_const_mul_cos1 (c : ℝ) (y : Fin 3 → ℝ) :
    HasFDerivAt (fun z : Fin 3 → ℝ ↦ c * Real.cos (z 1)) ((-(c * Real.sin (y 1))) • pProj 1) y := by
  refine (((Real.hasDerivAt_cos (y 1)).const_mul c).comp_hasFDerivAt y
    (pProj 1).hasFDerivAt).congr_fderiv ?_
  ext v; simp [pProj]

/-- Directional derivative of `ellipsoidG10Lead` along `y₃ = 1`. -/
theorem fderiv_ellipsoidG10Lead {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy : y ∈ ellipsoidSphericalOpenW) (hy1 : y 2 = 1) (w : Fin 3 → ℝ) :
    fderiv ℝ (ellipsoidG10Lead a) y w =
      -((1 - a ^ 2) * Real.sin (y 1) / (a * ellipsoidLambda a (y 1) ^ 3)) * w 1 -
        ((1 - a ^ 2) * Real.cos (y 1) / (a * ellipsoidLambda a (y 1))) * w 2 := by
  have hlam_pos := ellipsoidLambda_pos ha (y 1)
  have hden_d : HasFDerivAt (fun z : Fin 3 → ℝ ↦ a * z 2 * ellipsoidLambda a (z 1))
      ((a * y 2 * ((1 - a ^ 2) * Real.sin (y 1) * Real.cos (y 1) / ellipsoidLambda a (y 1))) •
          pProj 1 + (a * ellipsoidLambda a (y 1)) • pProj 2) y :=
    (((pProj 2).hasFDerivAt.const_mul a).fun_mul
      (hasFDerivAt_ellipsoidLambda ha y)).congr_fderiv (by ext v; simp [pProj]; ring)
  have hinv := (hasDerivAt_inv (mul_ne_zero (mul_ne_zero ha.ne' hy.1.ne')
    hlam_pos.ne')).comp_hasFDerivAt y hden_d
  have hprod := ((hasFDerivAt_const_mul_cos1 (1 - a ^ 2) y).fun_mul hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)
  change HasFDerivAt (ellipsoidG10Lead a) _ y at hprod; rw [hprod.fderiv]
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, hy1]
  have hc2 : Real.cos (y 1) ^ 2 = 1 - Real.sin (y 1) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (y 1)]
  have hlam2 : ellipsoidLambda a (y 1) ^ 2 = a ^ 2 - (a ^ 2 - 1) * Real.sin (y 1) ^ 2 := by
    rw [ellipsoidLambda_sq, hc2]; ring
  field_simp [ha.ne', hlam_pos.ne']; rw [hlam2]; ring_nf; rw [hc2]; ring

/-- Directional derivative of `ellipsoidG0Lead` along `y₃ = 1`. -/
theorem fderiv_ellipsoidG0Lead {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy1 : y 2 = 1) (w : Fin 3 → ℝ) :
    fderiv ℝ (ellipsoidG0Lead a) y w =
      (-(1 - a ^ 2) * Real.sin (y 1) / a ^ 2) * w 1 -
        ((1 - a ^ 2) * Real.cos (y 1) / a ^ 2) * w 2 := by
  have hden : HasFDerivAt (fun z : Fin 3 → ℝ ↦ a ^ 2 * z 2) ((a ^ 2) • pProj 2) y :=
    (pProj 2).hasFDerivAt.const_mul (a ^ 2)
  have hinv := (hasDerivAt_inv (mul_ne_zero (pow_ne_zero 2 ha.ne')
    (by rw [hy1]; exact one_ne_zero))).comp_hasFDerivAt y hden
  have hprod := ((hasFDerivAt_const_mul_cos1 (1 - a ^ 2) y).fun_mul hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)
  change HasFDerivAt (ellipsoidG0Lead a) _ y at hprod
  rw [hprod.fderiv]; simp [pProj, hy1]; field_simp [ha.ne']; ring

/-- Evaluation of `μ₀, μ₁` and the spherical vector `w₀ = \tilde b^3` at `y₀ = ![z₀, z₁, 1]`. -/
theorem ellipsoidTilde_w₀_eval {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < Real.sin (z 1)) :
    let y₀ : Fin 3 → ℝ := ![z 0, z 1, 1]; let w₀ : Fin 3 → ℝ := ellipsoidTildeCoordFrame a y₀ 2
    let x := ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos) (ellipsoidSphericalChart ha z)
    let lam := ellipsoidLambda a (z 1)
    y₀ ∈ ellipsoidSphericalOpenW ∧
      Real.sqrt (ellipsoidMu0 a y₀) = a * Real.sin (z 1) ∧
      Real.sqrt (ellipsoidMu1 a y₀) = lam * Real.sin (z 1) ∧
      w₀ 0 = 0 ∧ w₀ 1 = (1 - a ^ 2) * Real.sin (2 * z 1) / (2 * a * lam) ∧ w₀ 2 = lam / a ∧
      (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).symm
        (fderiv ℝ (ellipsoidSphericalMap a) y₀ w₀) = (ellipsoidTildeAdaptedFrame ha).b 2 x := by
  intro y₀ w₀ x lam
  have hy₀ : y₀ ∈ ellipsoidSphericalOpenW := ⟨one_pos, by simpa [y₀] using hz⟩
  obtain ⟨hs0_y₀, hs1_y₀⟩ := sqrt_ellipsoidMu_at_one ha (rfl : y₀ 2 = 1) (by simpa [y₀] using hz)
  have hs0_z : Real.sqrt (ellipsoidMu0 a y₀) = a * Real.sin (z 1) := by simpa [y₀] using hs0_y₀
  have hs1_z : Real.sqrt (ellipsoidMu1 a y₀) = lam * Real.sin (z 1) := by
    simpa [y₀, lam] using hs1_y₀
  have hlam_ne := (ellipsoidLambda_pos ha (z 1)).ne'
  have hw012 : w₀ 0 = 0 ∧ w₀ 1 = (1 - a ^ 2) * Real.sin (2 * z 1) / (2 * a * lam) ∧
      w₀ 2 = lam / a := by
    dsimp only [w₀, lam]; rw [ellipsoidTildeCoordFrame_def]
    rw [show y₀ 1 = z 1 from rfl, show y₀ 2 = 1 from rfl, hs1_z]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Pi.add_apply, Pi.smul_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul,
        mul_zero, zero_add, add_zero, mul_one, one_mul, sub_self, neg_zero, zero_div] <;>
      (dsimp only [lam]; field_simp [ha.ne', hz.ne', hlam_ne])
  have hv : (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).symm
      (fderiv ℝ (ellipsoidSphericalMap a) y₀ w₀) = (ellipsoidTildeAdaptedFrame ha).b 2 x := by
    apply (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ellipsoidTildeAdaptedFrame_b_apply,
      show x = ellipsoidSphericalMap a y₀ from ellipsoidCoe_sphericalChart ha z]
    exact ellipsoidTildeFrameB_sphericalMap ha one_pos (by simpa [y₀] using hz) 2
  exact ⟨hy₀, hs0_z, hs1_z, hw012.1, hw012.2.1, hw012.2.2, hv⟩

private lemma ellipsoidTilde_omega_sub_one_mul {a : ℝ} (ha : 0 < a)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 < Real.sin (z 1)) (i j : Fin 3)
    {g : (Fin 3 → ℝ) → ℝ} (hg : ContinuousAt g ![z 0, z 1, 1])
    (hev : (fun y' ↦ ellipsoidTildeRotSph a y' j i) =ᶠ[𝓝 ![z 0, z 1, 1]]
      fun y' ↦ (y' 2 - 1) * g y') :
    let F := ellipsoidTildeAdaptedFrame ha
    let x := ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos) (ellipsoidSphericalChart ha z)
    F.omega i j x ![F.b 2 x] = g ![z 0, z 1, 1] * (ellipsoidLambda a (z 1) / a) +
      (ellipsoidAdaptedFrame ha).omega i j x ![F.b 2 x] := by
  intro F x; obtain ⟨hy₀, _, _, _, _, hw₀2, hv_eq⟩ := ellipsoidTilde_w₀_eval ha hz
  have hω := ellipsoidTilde_omega_sphericalMap_at_one ha hy₀
    (rfl : (![z 0, z 1, 1] : Fin 3 → ℝ) 2 = 1) i j (ellipsoidTildeCoordFrame a ![z 0, z 1, 1] 2)
  dsimp only [F, x] at hω ⊢
  rw [← ellipsoidCoe_sphericalChart ha z] at hω; rw [hv_eq] at hω
  have hd := (hasFDerivAt_sub_one_mul (rfl : (![z 0, z 1, 1] : Fin 3 → ℝ) 2 = 1) hg).fderiv
  rw [← hev.fderiv_eq] at hd; rw [hω, hd]; simp [hw₀2]

end SecondFrameHelpers

/-! ### 2. Frame Coefficients `γ₃` and `g(X₃, w)` (`laplace.tex`, lines 991–996) -/

section SecondFrameCoeffs

/-- Frame coefficients `α₁, α₂, γ₁, γ₂, γ₃` for `ellipsoidTildeAdaptedFrame` along
`ellipsoidSphericalChart ha z` (`laplace.tex`, lines 991–996). -/
theorem ellipsoidTilde_coeffs_eq {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < Real.sin (z 1)) :
    let F := ellipsoidTildeAdaptedFrame ha; let p := ellipsoidSphericalChart ha z
    let x := ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos) p
    let lam := ellipsoidLambda a (z 1)
    F.t₁₁ x = -1 / (a * lam) ∧ F.t₂₂ x = -a / lam ^ 3 ∧
      F.meanCurvature p = (-1 / (a * lam) - a / lam ^ 3) / 2 ∧
      F.gamma 0 x = Real.cos (z 1) / (lam * Real.sin (z 1)) ∧ F.gamma 1 x = 0 ∧
      F.gamma 2 x = (1 - a ^ 2) * Real.cos (z 1) / a ^ 2 ∧
      F.alpha 0 x = -1 / (a * Real.sin (z 1)) ∧
      F.alpha 1 x = (1 - a ^ 2) * Real.sin (2 * z 1) / (2 * lam ^ 3) := by
  intro F p x lam; have hp := ellipsoidSphericalChart_mem_openU ha hz
  have hf := isIsometricImmersion_ellipsoidCoe ha ha one_pos
  have hx_eq : x = ellipsoidSphericalMap a ![z 0, z 1, 1] := ellipsoidCoe_sphericalChart ha z
  have hxU := (mem_ellipsoidOpenU_iff ha p).mp hp
  obtain ⟨ht11, ht22, _, _, _, _, hγ₀, hγ₁, hγ₂, hα₀, hα₁⟩ :=
    ellipsoid_frameCoeffs_sphericalChart ha hz
  have hb2_eq : F.b 2 x = (ellipsoidAdaptedFrame ha).b 2 x := by
    apply (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).injective
    rw [ellipsoidTildeAdaptedFrame_b_apply, ellipsoidAdaptedFrame_b_apply]
    exact congrFun (ellipsoidTildeFrameB_eq_on_ellipsoid ha hxU (ellipsoidCoe_mem_ellipsoidSet p)) 2
  have hFt11 : F.t₁₁ x = -1 / (a * lam) := by
    rw [F.t₁₁_apply_f hp hf, AdaptedOrthonormalFrameOn.secondFundForm_def,
      ellipsoidTildeAdaptedFrame_bz, hb2_eq, ← AdaptedOrthonormalFrameOn.secondFundForm_def,
      ← (ellipsoidAdaptedFrame ha).t₁₁_apply_f hp hf, ht11]
  have hFt22 : F.t₂₂ x = -a / lam ^ 3 := by
    rw [F.t₂₂_apply_f hp hf, AdaptedOrthonormalFrameOn.secondFundForm_def,
      ellipsoidTildeAdaptedFrame_bz, hb2_eq, ← AdaptedOrthonormalFrameOn.secondFundForm_def,
      ← (ellipsoidAdaptedFrame ha).t₂₂_apply_f hp hf, ht22]
  have hFH : F.meanCurvature p = (-1 / (a * lam) - a / lam ^ 3) / 2 := by
    rw [AdaptedOrthonormalFrameOn.meanCurvature_def, hFt11, hFt22]; ring
  have hFγ (i : Fin 2) : F.gamma i.castSucc x = (ellipsoidAdaptedFrame ha).gamma i.castSucc x := by
    rw [F.gamma_castSucc_eq_omegaz hp hf i, F.omegaz_apply hp, ellipsoidTildeAdaptedFrame_bz,
      ← (ellipsoidAdaptedFrame ha).omegaz_apply hp,
      ← (ellipsoidAdaptedFrame ha).gamma_castSucc_eq_omegaz hp hf i]
  let y₀ : Fin 3 → ℝ := ![z 0, z 1, 1]; let w₀ : Fin 3 → ℝ := ellipsoidTildeCoordFrame a y₀ 2
  obtain ⟨hy₀, hs0_z, hs1_z, _, _, _, hv_eq⟩ := ellipsoidTilde_w₀_eval ha hz
  have hlam_ne := (ellipsoidLambda_pos ha (z 1)).ne'
  have hFγ₂ : F.gamma 2 x = (1 - a ^ 2) * Real.cos (z 1) / a ^ 2 := by
    have hev : (fun y' ↦ ellipsoidTildeRotSph a y' 1 0) =ᶠ[𝓝 y₀]
        fun y' ↦ (y' 2 - 1) * ellipsoidG10 a y' := by
      filter_upwards [isOpen_ellipsoidSphericalOpenW.mem_nhds hy₀] with y' hy'
      exact (ellipsoidTildeRotSph_eq_factors ha hy').1
    have hω := ellipsoidTilde_omega_sub_one_mul ha hz 0 1 (ellipsoidAux_reg ha hy₀).2.1.continuousAt
      hev
    have h0 : (ellipsoidAdaptedFrame ha).omega 0 1 x ![F.b 2 x] = 0 := by
      rw [hb2_eq, ← (ellipsoidAdaptedFrame ha).gamma_def 2 x, hγ₂]
    have hG10_at : ellipsoidG10 a y₀ = (1 - a ^ 2) * Real.cos (z 1) / (a * lam) := by
      dsimp only [ellipsoidG10, lam]; rw [hs0_z, hs1_z]
      simp only [y₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      field_simp [ha.ne', hz.ne', hlam_ne]
    dsimp only at hω; rw [AdaptedOrthonormalFrameOn.gamma_def, hω, h0, add_zero, hG10_at]
    dsimp only [lam]; field_simp [ha.ne', hlam_ne]
  have hFα₀ : F.alpha 0 x = -1 / (a * Real.sin (z 1)) := by
    have hev : (fun y' ↦ ellipsoidTildeRotSph a y' 2 0) =ᶠ[𝓝 y₀]
        fun y' ↦ (y' 2 - 1) * (-1 / Real.sqrt (ellipsoidMu1 a y')) :=
      Filter.Eventually.of_forall fun y' ↦ by simp only [ellipsoidTildeRotSph_def]; ring
    have hs1_ne := (Real.sqrt_pos_of_pos (ellipsoidMu1_pos ha hy₀.1 hy₀.2)).ne'
    have hcont20 : ContinuousAt (fun y' : Fin 3 → ℝ ↦ -1 / Real.sqrt (ellipsoidMu1 a y')) y₀ :=
      continuousAt_const.div (contDiffAt_sqrt_ellipsoidMu1 ha hy₀).continuousAt hs1_ne
    have hω := ellipsoidTilde_omega_sub_one_mul ha hz 0 2 hcont20 hev
    have h0 : (ellipsoidAdaptedFrame ha).omega 0 2 x ![F.b 2 x] = 0 := by
      rw [hb2_eq, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        ← (ellipsoidAdaptedFrame ha).alpha_def 0 x, hα₀]
    dsimp only at hω
    rw [AdaptedOrthonormalFrameOn.alpha_def, show (0 : Fin 2).castSucc = 0 from rfl,
      hω, h0, add_zero, hs1_z]
    dsimp only [lam]; field_simp [ha.ne', hz.ne', hlam_ne]
  have hFα₁ : F.alpha 1 x = (1 - a ^ 2) * Real.sin (2 * z 1) / (2 * lam ^ 3) := by
    have hω := ellipsoidTilde_omega_sphericalMap_at_one ha hy₀ (rfl : y₀ 2 = 1) 1 2 w₀
    dsimp only at hω; rw [← hx_eq, hv_eq] at hω
    have h1 : (ellipsoidAdaptedFrame ha).omega 1 2 x ![F.b 2 x] =
        (1 - a ^ 2) * Real.sin (2 * z 1) / (2 * lam ^ 3) := by
      rw [hb2_eq, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
        ← (ellipsoidAdaptedFrame ha).alpha_def 1 x, hα₁]
    rw [h1] at hω
    have hev : (fun y' ↦ ellipsoidTildeRotSph a y' 2 1) = fun _ ↦ (0 : ℝ) :=
      funext fun _ ↦ by simp [ellipsoidTildeRotSph_def]
    rw [AdaptedOrthonormalFrameOn.alpha_def, show (1 : Fin 2).castSucc = 1 from rfl, hω, hev,
      show fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) y₀ = 0 by simp, zero_apply, zero_add]
  exact ⟨hFt11, hFt22, hFH, by simpa only [Fin.castSucc_zero] using (hFγ 0).trans hγ₀,
    by simpa only [Fin.castSucc_one] using (hFγ 1).trans hγ₁, hFγ₂, hFα₀, hFα₁⟩

/-- Second adapted frame `γ₃ = (1 - a²) cos(z₂) / a²` (`laplace.tex`, line 992). -/
theorem ellipsoidTilde_gamma2_eq {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < Real.sin (z 1)) :
    (ellipsoidTildeAdaptedFrame ha).gamma 2 (ellipsoidCoe (ellipsoidSphericalChart ha z)) =
      (1 - a ^ 2) * Real.cos (z 1) / a ^ 2 := (ellipsoidTilde_coeffs_eq ha hz).2.2.2.2.2.1

/-- Second adapted frame `α₁ γ₁ + α₂ γ₂ = g(X₃, w) = -cos(z₂) / (a λ sin²(z₂))`
(`laplace.tex`, lines 994–996). -/
theorem ellipsoidTilde_inner_X₃_w_eq {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < Real.sin (z 1)) :
    let F := ellipsoidTildeAdaptedFrame ha; let p := ellipsoidSphericalChart ha z
    let lam := ellipsoidLambda a (z 1)
    F.alpha 0 (ellipsoidCoe p) * F.gamma 0 (ellipsoidCoe p) +
        F.alpha 1 (ellipsoidCoe p) * F.gamma 1 (ellipsoidCoe p) =
      -Real.cos (z 1) / (a * lam * Real.sin (z 1) ^ 2) ∧
      inner ℝ (F.X₃_tan p) (F.w_vec p) = -Real.cos (z 1) / (a * lam * Real.sin (z 1) ^ 2) := by
  intro F p lam; have hp := ellipsoidSphericalChart_mem_openU ha hz
  have hlam_ne := (ellipsoidLambda_pos ha (z 1)).ne'
  obtain ⟨_, _, _, hγ₀, hγ₁, _, hα₀, _⟩ := ellipsoidTilde_coeffs_eq ha hz
  have hdot : F.alpha 0 (ellipsoidCoe p) * F.gamma 0 (ellipsoidCoe p) +
      F.alpha 1 (ellipsoidCoe p) * F.gamma 1 (ellipsoidCoe p) =
      -Real.cos (z 1) / (a * lam * Real.sin (z 1) ^ 2) := by
    rw [hα₀, hγ₀, hγ₁]
    change (-1 / (a * Real.sin (z 1))) * (Real.cos (z 1) / (lam * Real.sin (z 1))) + _ = _
    field_simp [ha.ne', hz.ne', hlam_ne]; ring
  refine ⟨hdot, ?_⟩
  have hb (i j : Fin 2) : inner ℝ (F.bz i p) (F.bz j p) = if i = j then 1 else 0 := by
    simpa using F.bz_inner hp i j
  rw [AdaptedOrthonormalFrameOn.X₃_tan_def, AdaptedOrthonormalFrameOn.w_vec_def, inner_add_left,
    inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, hb 0 0, hb 0 1, hb 1 0, hb 1 1]
  simp only [↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]; linarith [hdot]

end SecondFrameCoeffs

end Papers.arxiv_2405_11562
