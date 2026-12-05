module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandra Koulouri, Mike Brookes, and Ville Rimpilainen, "Vector tomography for reconstructing
electric fields with non-zero divergence in bounded domains", arXiv:2407.17918 (v1),
https://arxiv.org/abs/2407.17918v1 (DOI: 10.1016/j.jcp.2016.10.037). Original paper copyright (c)
2016/2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.RadonTransform.HyperplaneSlice
public import PaperLib.Analysis.RadonTransform.RealPlanar
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Infsep

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Planar Radon Geometry, Signed Boundary Distance, and Vector Line Integrals

Formalization of planar Radon lines, distributional test-function slice pairing, the
$\Omega$-Radon transform of scalar and vector fields, Heaviside and signed-boundary-distance
domain indicators, longitudinal and transverse line-integral measurements, and the orientation
sign counterexamples from Alexandra Koulouri, Mike Brookes, and Ville Rimpiläinen, *Vector
tomography for reconstructing electric fields with non-zero divergence in bounded domains*
(`arXiv:2407.17918v1`).

## Main declarations

- **Planar Radon lines & slice test-function pairing**: `Papers.arxiv_2407_17918.radonLine`,
  `Papers.arxiv_2407_17918.radonLine_eq_range`,
  `Papers.arxiv_2407_17918.eq_inner_smul_add_inner_perpUnit2`,
  `Papers.arxiv_2407_17918.integrable_realRadonTransform_mul_test`,
  `Papers.arxiv_2407_17918.integral_realRadonTransform_mul_test`,
  `Papers.arxiv_2407_17918.omegaRadonScalar`,
  `Papers.arxiv_2407_17918.integral_omegaRadonScalar_mul_test`.
- **Heaviside step & signed boundary distance**: `Papers.arxiv_2407_17918.heaviside`,
  `Papers.arxiv_2407_17918.signedBoundaryDist`, `Papers.arxiv_2407_17918.ballSignedDist`,
  `Papers.arxiv_2407_17918.signedBoundaryDist_ball_eq_ballSignedDist`,
  `Papers.arxiv_2407_17918.heaviside_ballSignedDist_eq_indicator`,
  `Papers.arxiv_2407_17918.heaviside_signedBoundaryDist_ball_eq_indicator`,
  `Papers.arxiv_2407_17918.gradient_ballSignedDist_eq_neg_unitNormal`,
  `Papers.arxiv_2407_17918.omegaRadonScalar_ball_eq_realRadonTransform_mul_heaviside`.
- **Vectorial $\Omega$-Radon & longitudinal/transverse line integrals**:
  `Papers.arxiv_2407_17918.realRadonTransformVec`, `Papers.arxiv_2407_17918.omegaRadonVec`,
  `Papers.arxiv_2407_17918.omegaRadonVec_eq_integral`,
  `Papers.arxiv_2407_17918.longitudinalIntegral`,
  `Papers.arxiv_2407_17918.transverseIntegral`,
  `Papers.arxiv_2407_17918.longitudinalIntegral_eq_integral`,
  `Papers.arxiv_2407_17918.transverseIntegral_eq_integral`,
  `Papers.arxiv_2407_17918.inner_neg_gradient_unitNormal`,
  `Papers.arxiv_2407_17918.counterexample_neg_perp_sign_at_zero`,
  `Papers.arxiv_2407_17918.counterexample_transverse_gradient_sign_at_zero`.

## Source correspondence

From `UNMARKED_revision_koulouri.tex` (`arXiv:2407.17918v1`):
- Section 2.1 (lines 285–296): distributional test-function pairing $\langle f, \varphi \rangle$.
- Section 2.2 (`\label{sdefs}`, lines 301–329): Radon line $L(l, \hat{s}^\perp)$, parametric
  representation $x = l \hat{s}^\perp + t \hat{s}$, and surface-integral pairing (Equation 328).
- Section 2.3 (`\label{extendingRadon}`, lines 348–380): $\Omega$-Radon transform, Heaviside step
  $v$, general signed distance $h(x) = \pm d(x, \partial\Omega)$, disk formula $R - \|x\|$, and
  boundary gradient $\nabla h = -\hat{n}$.
- Sections 2.4–2.5 (lines 381–403) and Section 3.2
  (`\label{eq:model equation_trav}`, lines 478–482): vectorial $\Omega$-Radon transform,
  longitudinal/transverse line integrals, and transverse negative-gradient coordinate formula.

## Formalization Notes

One sign discrepancy in `arXiv:2407.17918v1` is recorded with formal counterexamples:
- Lines 402 and 480 write $\hat{s}^\perp = (-s_y, s_x)$ after defining
  $\hat{s}^\perp = (\cos\phi, \sin\phi)$ and $\hat{s} = (-\sin\phi, \cos\phi)$ at lines 303–305,
  which instead satisfies $\hat{s}^\perp = (s_y, -s_x) = -(-s_y, s_x)$; see
  `Papers.arxiv_2407_17918.counterexample_neg_perp_sign_at_zero` and
  `Papers.arxiv_2407_17918.counterexample_transverse_gradient_sign_at_zero`.
-/

public section

namespace Papers.arxiv_2407_17918

open InnerProductSpace MeasureTheory Real
open scoped Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "𝕊¹" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

private noncomputable def coordCLM (i : Fin 2) : ℝ² →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma coordCLM_apply (i : Fin 2) (v : ℝ²) : coordCLM i v = v.ofLp i := rfl

private lemma inner_two_vec (x y : ℝ²) : ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_two_vec (x : ℝ²) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

private lemma basis_single_apply (i : Fin 2) (v : ℝ²) :
    ⟪v, EuclideanSpace.single i 1⟫_ℝ = v.ofLp i := by
  fin_cases i <;> rw [inner_two_vec] <;> simp

/-- First coordinate $-\sin\phi$ of $\hat{s}(\phi) = \mathrm{perpUnit2}(\cos\phi, \sin\phi)$. -/
@[scoped simp] theorem perpUnit2_unitCircleMap_ofLp_zero (φ : ℝ) :
    (MeasureTheory.perpUnit2 (MeasureTheory.unitCircleMap φ).1).ofLp 0 = -Real.sin φ := by
  rw [MeasureTheory.perpUnit2_ofLp_zero, MeasureTheory.unitCircleMap_ofLp_one]

/-- Second coordinate $\cos\phi$ of $\hat{s}(\phi) = \mathrm{perpUnit2}(\cos\phi, \sin\phi)$. -/
@[scoped simp] theorem perpUnit2_unitCircleMap_ofLp_one (φ : ℝ) :
    (MeasureTheory.perpUnit2 (MeasureTheory.unitCircleMap φ).1).ofLp 1 = Real.cos φ := by
  rw [MeasureTheory.perpUnit2_ofLp_one, MeasureTheory.unitCircleMap_ofLp_zero]

/-- Unit norm of the angular parameterization $\phi \mapsto (\cos\phi, \sin\phi)$ in
$\mathbb{R}^2$. -/
theorem norm_unitCircleMap (φ : ℝ) : ‖(MeasureTheory.unitCircleMap φ).1‖ = 1 := by simp

/-- Unit norm of the rotated tangent vector $(-\sin\phi, \cos\phi)$ in $\mathbb{R}^2$. -/
theorem norm_perpUnit2_unitCircleMap (φ : ℝ) :
    ‖MeasureTheory.perpUnit2 (MeasureTheory.unitCircleMap φ).1‖ = 1 := by
  rw [MeasureTheory.norm_perpUnit2, norm_unitCircleMap]

/-- Orthogonality $\langle \hat{s}(\phi), \hat{s}^\perp(\phi) \rangle = 0$ on $\mathbb{S}^1$. -/
theorem inner_perpUnit2_unitCircleMap (φ : ℝ) :
    ⟪MeasureTheory.perpUnit2 (MeasureTheory.unitCircleMap φ).1,
      (MeasureTheory.unitCircleMap φ).1⟫_ℝ = 0 := MeasureTheory.inner_perpUnit2_left _

/-- Symmetric orthogonality $\langle \hat{s}^\perp(\phi), \hat{s}(\phi) \rangle = 0$. -/
theorem inner_unitCircleMap_perpUnit2 (φ : ℝ) :
    ⟪(MeasureTheory.unitCircleMap φ).1,
      MeasureTheory.perpUnit2 (MeasureTheory.unitCircleMap φ).1⟫_ℝ = 0 :=
  MeasureTheory.inner_perpUnit2_right _

/-- Unit norm of $\omega^\perp$ for $\omega \in \mathbb{S}^1$. -/
theorem norm_perpUnit2_sphere (ω : 𝕊¹) : ‖MeasureTheory.perpUnit2 ω.1‖ = 1 := by
  rw [MeasureTheory.norm_perpUnit2, norm_eq_of_mem_sphere]

/-- Orthogonality $\langle \omega^\perp, \omega \rangle = 0$ for $\omega \in \mathbb{S}^1$. -/
theorem inner_perpUnit2_sphere_left (ω : 𝕊¹) :
    ⟪MeasureTheory.perpUnit2 ω.1, ω.1⟫_ℝ = 0 := MeasureTheory.inner_perpUnit2_left ω.1

/-- Orthogonality $\langle \omega, \omega^\perp \rangle = 0$ for $\omega \in \mathbb{S}^1$. -/
theorem inner_perpUnit2_sphere_right (ω : 𝕊¹) :
    ⟪ω.1, MeasureTheory.perpUnit2 ω.1⟫_ℝ = 0 := MeasureTheory.inner_perpUnit2_right ω.1

/-- Pythagorean squared-norm identity $\|s \omega + t \omega^\perp\|^2 = s^2 + t^2$ for
$\omega \in \mathbb{S}^1$. -/
@[scoped simp] theorem norm_sq_smul_add_perpUnit2 (ω : 𝕊¹) (s t : ℝ) :
    ‖s • ω.1 + t • MeasureTheory.perpUnit2 ω.1‖ ^ 2 = s ^ 2 + t ^ 2 := by
  have hω : ‖ω.1‖ = 1 := by simp
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inner_perpUnit2_sphere_right,
    norm_smul, norm_smul, norm_perpUnit2_sphere, hω, RCLike.conj_to_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]; ring

/-- Orthonormal basis expansion $v = \langle v, \omega \rangle \omega +
\langle v, \omega^\perp \rangle \omega^\perp$ for $\omega \in \mathbb{S}^1$. -/
theorem eq_inner_smul_add_inner_perpUnit2 (ω : 𝕊¹) (v : ℝ²) :
    v = ⟪v, ω.1⟫_ℝ • ω.1 + ⟪v, MeasureTheory.perpUnit2 ω.1⟫_ℝ • MeasureTheory.perpUnit2 ω.1 := by
  have h1 : ω.1.ofLp 0 ^ 2 + ω.1.ofLp 1 ^ 2 = 1 := by
    have hω : ‖ω.1‖ = 1 := by simp
    linarith [norm_sq_two_vec ω.1, sq_eq_one_iff.mpr (Or.inl hω)]
  ext i; fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, inner_two_vec, MeasureTheory.perpUnit2_ofLp_zero,
      MeasureTheory.perpUnit2_ofLp_one]
  · linear_combination -v.ofLp 0 * h1
  · linear_combination -v.ofLp 1 * h1

/-- Normal projection identity $\langle l \omega + t \omega^\perp, \omega \rangle = l$ for
$\omega \in \mathbb{S}^1$. -/
@[scoped simp] theorem inner_add_smul_perpUnit2 (ω : 𝕊¹) (l t : ℝ) :
    ⟪l • ω.1 + t • MeasureTheory.perpUnit2 ω.1, ω.1⟫_ℝ = l := by
  have hω : ‖ω.1‖ = 1 := by simp
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hω, one_pow, mul_one,
    inner_perpUnit2_sphere_left, mul_zero, add_zero]

/-- The planar Radon line $L(l, \omega) = \{x \in \mathbb{R}^2 : \langle x, \omega \rangle = l\}$
at signed distance $l \in \mathbb{R}$ from the origin with unit normal $\omega \in \mathbb{S}^1$. -/
def radonLine (ω : 𝕊¹) (l : ℝ) : Set ℝ² := {x | ⟪x, ω.1⟫_ℝ = l}

lemma radonLine_def (ω : 𝕊¹) (l : ℝ) : radonLine ω l = {x | ⟪x, ω.1⟫_ℝ = l} := by rfl

@[simp, grind =] theorem mem_radonLine_iff (ω : 𝕊¹) (l : ℝ) (x : ℝ²) :
    x ∈ radonLine ω l ↔ ⟪x, ω.1⟫_ℝ = l := by rfl

/-- Parametric characterization
$L(l, \omega) = \{l \omega + t \omega^\perp : t \in \mathbb{R}\}$. -/
theorem radonLine_eq_range (ω : 𝕊¹) (l : ℝ) :
    radonLine ω l = Set.range (fun t : ℝ ↦ l • ω.1 + t • MeasureTheory.perpUnit2 ω.1) := by
  ext x; rw [mem_radonLine_iff, Set.mem_range]
  refine ⟨fun hx ↦ ⟨⟪x, MeasureTheory.perpUnit2 ω.1⟫_ℝ, ?_⟩, ?_⟩
  · conv_rhs => rw [eq_inner_smul_add_inner_perpUnit2 ω x, hx]
  · rintro ⟨t, rfl⟩; exact inner_add_smul_perpUnit2 ω l t

/-- Slice integrability of $\mathcal{R} f(\omega, l) \varphi(l)$ over $l \in \mathbb{R}$ when
$x \mapsto f(x) \varphi(\langle x, \omega \rangle)$ is Lebesgue integrable on $\mathbb{R}^2$. -/
theorem integrable_realRadonTransform_mul_test {f : ℝ² → ℝ} {φ : ℝ → ℝ} (ω : 𝕊¹)
    (hfφ : Integrable (fun x ↦ f x * φ ⟪x, ω.1⟫_ℝ) volume) :
    Integrable (fun l : ℝ ↦ MeasureTheory.realRadonTransform f ω l * φ l) volume := by
  have hfφC : Integrable (fun x ↦ (f x : ℂ) * (φ ⟪x, ω.1⟫_ℝ : ℂ)) volume := by
    simpa [Complex.ofReal_mul] using Complex.ofRealCLM.integrable_comp hfφ
  have hintC := MeasureTheory.integrable_radonTransform_mul
    (f := fun x ↦ (f x : ℂ)) (g := fun s ↦ (φ s : ℂ)) ω.1 (norm_eq_of_mem_sphere ω) hfφC
  convert Complex.reCLM.integrable_comp hintC using 1; ext l
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [MeasureTheory.radonTransform_ofReal_eq_realRadonTransform, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- Distributional slice-integration identity relating the one-dimensional test pairing of
$\mathcal{R} f(\omega, \cdot)$ against $\varphi$ to the two-dimensional integral of
$x \mapsto f(x) \varphi(\langle x, \omega \rangle)$ over $\mathbb{R}^2$. -/
theorem integral_realRadonTransform_mul_test {f : ℝ² → ℝ} {φ : ℝ → ℝ} (ω : 𝕊¹)
    (hfφ : Integrable (fun x ↦ f x * φ ⟪x, ω.1⟫_ℝ) volume) :
    ∫ l : ℝ, MeasureTheory.realRadonTransform f ω l * φ l = ∫ x, f x * φ ⟪x, ω.1⟫_ℝ := by
  have hfφC : Integrable (fun x ↦ (f x : ℂ) * (φ ⟪x, ω.1⟫_ℝ : ℂ)) volume := by
    simpa [Complex.ofReal_mul] using Complex.ofRealCLM.integrable_comp hfφ
  have hre := congrArg Complex.re (MeasureTheory.integral_radonTransform_mul
    (f := fun x ↦ (f x : ℂ)) (g := fun s ↦ (φ s : ℂ)) ω.1 (norm_eq_of_mem_sphere ω) hfφC)
  have hlhs : (∫ s : ℝ, MeasureTheory.radonTransform (fun x ↦ (f x : ℂ)) ω.1 s * (φ s : ℂ)).re =
      ∫ l : ℝ, MeasureTheory.realRadonTransform f ω l * φ l := by
    have heq : (fun s : ℝ ↦
        MeasureTheory.radonTransform (fun x ↦ (f x : ℂ)) ω.1 s * (φ s : ℂ)) =
        fun l : ℝ ↦ ((MeasureTheory.realRadonTransform f ω l * φ l : ℝ) : ℂ) :=
      funext fun l ↦ by
        rw [MeasureTheory.radonTransform_ofReal_eq_realRadonTransform, Complex.ofReal_mul]
    rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  have hrhs : (∫ x, (f x : ℂ) * (φ ⟪x, ω.1⟫_ℝ : ℂ)).re = ∫ x, f x * φ ⟪x, ω.1⟫_ℝ := by
    have heq : (fun x ↦ (f x : ℂ) * (φ ⟪x, ω.1⟫_ℝ : ℂ)) =
        fun x ↦ ((f x * φ ⟪x, ω.1⟫_ℝ : ℝ) : ℂ) := funext fun x ↦ by rw [Complex.ofReal_mul]
    rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  rwa [hlhs, hrhs] at hre

/-- The $\Omega$-Radon transform of a scalar function $f : \mathbb{R}^2 \to \mathbb{R}$ restricted
to a domain $\Omega \subseteq \mathbb{R}^2$. -/
noncomputable def omegaRadonScalar (Ω : Set ℝ²) (f : ℝ² → ℝ) (ω : 𝕊¹) (l : ℝ) : ℝ :=
  MeasureTheory.realRadonTransform (Ω.indicator f) ω l

lemma omegaRadonScalar_def (Ω : Set ℝ²) (f : ℝ² → ℝ) (ω : 𝕊¹) :
    omegaRadonScalar Ω f ω = MeasureTheory.realRadonTransform (Ω.indicator f) ω := by rfl

@[simp, grind =] theorem omegaRadonScalar_apply (Ω : Set ℝ²) (f : ℝ² → ℝ) (ω : 𝕊¹) (l : ℝ) :
    omegaRadonScalar Ω f ω l = MeasureTheory.realRadonTransform (Ω.indicator f) ω l := by rfl

/-- Distributional slice-integration identity for the $\Omega$-Radon transform over a measurable
domain $\Omega \subseteq \mathbb{R}^2$. -/
theorem integral_omegaRadonScalar_mul_test (Ω : Set ℝ²) (hΩ : MeasurableSet Ω)
    {f : ℝ² → ℝ} {φ : ℝ → ℝ} (ω : 𝕊¹)
    (hfφ : IntegrableOn (fun x ↦ f x * φ ⟪x, ω.1⟫_ℝ) Ω volume) :
    ∫ l : ℝ, omegaRadonScalar Ω f ω l * φ l = ∫ x in Ω, f x * φ ⟪x, ω.1⟫_ℝ := by
  have hind_eq : (fun x ↦ Ω.indicator f x * φ ⟪x, ω.1⟫_ℝ) =
      Ω.indicator (fun x ↦ f x * φ ⟪x, ω.1⟫_ℝ) := by
    ext x; by_cases hx : x ∈ Ω <;> simp [hx]
  have hint : Integrable (fun x ↦ Ω.indicator f x * φ ⟪x, ω.1⟫_ℝ) volume :=
    hind_eq ▸ hfφ.integrable_indicator hΩ
  simp only [omegaRadonScalar_apply]
  rw [integral_realRadonTransform_mul_test ω hint, hind_eq, MeasureTheory.integral_indicator hΩ]

/-- On $\Omega = \mathbb{R}^2$, `omegaRadonScalar` coincides with `realRadonTransform`. -/
theorem omegaRadonScalar_univ (f : ℝ² → ℝ) (ω : 𝕊¹) (l : ℝ) :
    omegaRadonScalar Set.univ f ω l = MeasureTheory.realRadonTransform f ω l := by
  rw [omegaRadonScalar_apply, Set.indicator_univ]

/-- `omegaRadonScalar` vanishes on the zero scalar function. -/
theorem omegaRadonScalar_zero (Ω : Set ℝ²) (ω : 𝕊¹) (l : ℝ) :
    omegaRadonScalar Ω (0 : ℝ² → ℝ) ω l = 0 := by
  rw [omegaRadonScalar_apply, Set.indicator_zero']; exact MeasureTheory.realRadonTransform_zero ω l

/-- Additivity of `omegaRadonScalar` for slice-integrable functions on $\Omega$. -/
theorem omegaRadonScalar_add (Ω : Set ℝ²) {f g : ℝ² → ℝ} (ω : 𝕊¹) (l : ℝ)
    (hf : Integrable (fun t : ℝ ↦ Ω.indicator f (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1))
      volume)
    (hg : Integrable (fun t : ℝ ↦ Ω.indicator g (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1))
      volume) :
    omegaRadonScalar Ω (f + g) ω l = omegaRadonScalar Ω f ω l + omegaRadonScalar Ω g ω l := by
  have hind : Ω.indicator (f + g) = Ω.indicator f + Ω.indicator g := by
    ext x; by_cases hx : x ∈ Ω <;> simp [hx]
  rw [omegaRadonScalar_apply, hind, MeasureTheory.realRadonTransform_add ω l hf hg]; rfl

/-- Scalar-multiplication homogeneity of `omegaRadonScalar`. -/
theorem omegaRadonScalar_smul (Ω : Set ℝ²) (c : ℝ) (f : ℝ² → ℝ) (ω : 𝕊¹) (l : ℝ) :
    omegaRadonScalar Ω (c • f) ω l = c * omegaRadonScalar Ω f ω l := by
  have hind : Ω.indicator (c • f) = c • Ω.indicator f := by
    ext x; by_cases hx : x ∈ Ω <;> simp [hx]
  rw [omegaRadonScalar_apply, hind, MeasureTheory.realRadonTransform_smul]; rfl

/-- Negation equivariance of `omegaRadonScalar`. -/
theorem omegaRadonScalar_neg_fun (Ω : Set ℝ²) (f : ℝ² → ℝ) (ω : 𝕊¹) (l : ℝ) :
    omegaRadonScalar Ω (-f) ω l = -omegaRadonScalar Ω f ω l := by
  have hneg : -f = (-1 : ℝ) • f := by ext x; simp
  rw [hneg, omegaRadonScalar_smul, neg_one_mul]

/-- Even antipodal symmetry
$\mathcal{R}_\Omega f(-\omega, -l) = \mathcal{R}_\Omega f(\omega, l)$. -/
theorem omegaRadonScalar_antipodal (Ω : Set ℝ²) (f : ℝ² → ℝ) (ω : 𝕊¹) (l : ℝ) :
    omegaRadonScalar Ω f ⟨-ω.1, by simp⟩ (-l) = omegaRadonScalar Ω f ω l :=
  MeasureTheory.realRadonTransform_neg (Ω.indicator f) ω l

/-- Heaviside step function $v(s) = 1$ for $s > 0$ and $0$ for $s \le 0$. -/
noncomputable def heaviside (s : ℝ) : ℝ := if 0 < s then 1 else 0

lemma heaviside_def : heaviside = fun s : ℝ ↦ if 0 < s then 1 else 0 := by rfl
lemma heaviside_apply (s : ℝ) : heaviside s = if 0 < s then 1 else 0 := by rfl

@[simp, grind =] theorem heaviside_of_pos {s : ℝ} (hs : 0 < s) : heaviside s = 1 := by
  rw [heaviside_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs h]

@[simp, grind =] theorem heaviside_of_nonpos {s : ℝ} (hs : s ≤ 0) : heaviside s = 0 := by
  rw [heaviside_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs)]

/-- Signed distance function $h_\Omega(x) = d(x, \partial\Omega)$ for
$x \in \Omega \cup \partial\Omega$ and $-d(x, \partial\Omega)$ outside
$\Omega \cup \partial\Omega$, where $\partial\Omega = \mathrm{frontier}(\Omega)$. -/
noncomputable def signedBoundaryDist (Ω : Set ℝ²) (x : ℝ²) : ℝ := by
  classical
  exact if x ∈ Ω ∪ frontier Ω then Metric.infDist x (frontier Ω)
    else -Metric.infDist x (frontier Ω)

lemma signedBoundaryDist_def (Ω : Set ℝ²) [DecidablePred (· ∈ Ω ∪ frontier Ω)] :
    signedBoundaryDist Ω = fun x ↦
      if x ∈ Ω ∪ frontier Ω then Metric.infDist x (frontier Ω)
      else -Metric.infDist x (frontier Ω) := by
  ext x; split_ifs with hx <;> classical simp [signedBoundaryDist, hx]

lemma signedBoundaryDist_apply (Ω : Set ℝ²) [DecidablePred (· ∈ Ω ∪ frontier Ω)] (x : ℝ²) :
    signedBoundaryDist Ω x =
      if x ∈ Ω ∪ frontier Ω then Metric.infDist x (frontier Ω)
      else -Metric.infDist x (frontier Ω) := by
  split_ifs with hx <;> classical simp [signedBoundaryDist, hx]

@[simp, grind =] theorem signedBoundaryDist_of_mem {Ω : Set ℝ²} {x : ℝ²}
    (hx : x ∈ Ω ∪ frontier Ω) : signedBoundaryDist Ω x = Metric.infDist x (frontier Ω) := by
  classical simp [signedBoundaryDist, hx]

@[simp, grind =] theorem signedBoundaryDist_of_notMem {Ω : Set ℝ²} {x : ℝ²}
    (hx : x ∉ Ω ∪ frontier Ω) : signedBoundaryDist Ω x = -Metric.infDist x (frontier Ω) := by
  classical simp [signedBoundaryDist, hx]

/-- Signed distance function $h_R(x) = R - \|x\|$ to the open disk
$B(0, R) \subset \mathbb{R}^2$. -/
noncomputable def ballSignedDist (R : ℝ) (x : ℝ²) : ℝ := R - ‖x‖

lemma ballSignedDist_def (R : ℝ) : ballSignedDist R = fun x : ℝ² ↦ R - ‖x‖ := by rfl

@[simp, grind =] theorem ballSignedDist_apply (R : ℝ) (x : ℝ²) :
    ballSignedDist R x = R - ‖x‖ := by rfl

private lemma infDist_sphere_zero_eq {R : ℝ} (hR : 0 < R) (x : ℝ²) :
    Metric.infDist x (Metric.sphere (0 : ℝ²) R) = |R - ‖x‖| := by
  have hwit : ∃ y₀ ∈ Metric.sphere (0 : ℝ²) R, dist x y₀ = |R - ‖x‖| := by
    by_cases hx : x = 0
    · have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
      refine ⟨R • EuclideanSpace.single 0 (1 : ℝ), ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
          he0, mul_one]
      · subst hx; rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR, he0, mul_one,
          norm_zero, sub_zero, abs_of_pos hR]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      refine ⟨(R / ‖x‖) • x, ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hR hnx), div_mul_cancel₀ R hnx.ne']
      · have hmul : (1 - R / ‖x‖) * ‖x‖ = ‖x‖ - R := by
          rw [sub_mul, one_mul, div_mul_cancel₀ R hnx.ne']
        rw [dist_eq_norm, show x - (R / ‖x‖) • x = (1 - R / ‖x‖) • x by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs]
        calc |1 - R / ‖x‖| * ‖x‖ = |1 - R / ‖x‖| * |‖x‖| := by rw [abs_of_pos hnx]
          _ = |(1 - R / ‖x‖) * ‖x‖| := (abs_mul _ _).symm
          _ = |R - ‖x‖| := by rw [hmul, abs_sub_comm]
  obtain ⟨y₀, hy₀, hdist⟩ := hwit
  refine le_antisymm (hdist ▸ Metric.infDist_le_dist_of_mem hy₀)
    ((Metric.le_infDist ⟨y₀, hy₀⟩).mpr fun y hy ↦ ?_)
  have hy_norm : ‖y‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hy
  calc |R - ‖x‖| = |‖y‖ - ‖x‖| := by rw [hy_norm]
    _ ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
    _ = dist x y := by rw [dist_comm, dist_eq_norm]

/-- On the open disk $\Omega = B(0, R)$ ($R > 0$), `signedBoundaryDist (Metric.ball 0 R)`
coincides everywhere on $\mathbb{R}^2$ with `ballSignedDist R x = R - ‖x‖`. -/
theorem signedBoundaryDist_ball_eq_ballSignedDist {R : ℝ} (hR : 0 < R) (x : ℝ²) :
    signedBoundaryDist (Metric.ball 0 R) x = ballSignedDist R x := by
  have hfront : frontier (Metric.ball (0 : ℝ²) R) = Metric.sphere 0 R :=
    frontier_ball (0 : ℝ²) hR.ne'
  have hunion : Metric.ball (0 : ℝ²) R ∪ frontier (Metric.ball (0 : ℝ²) R) =
      Metric.closedBall 0 R := by rw [hfront, Metric.ball_union_sphere]
  by_cases hx : x ∈ Metric.closedBall (0 : ℝ²) R
  · rw [signedBoundaryDist_of_mem (hunion.symm ▸ hx), hfront, infDist_sphere_zero_eq hR x,
      ballSignedDist_apply]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact abs_of_nonneg (sub_nonneg.mpr hx)
  · rw [signedBoundaryDist_of_notMem (hunion.symm ▸ hx), hfront, infDist_sphere_zero_eq hR x,
      ballSignedDist_apply]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    rw [abs_of_neg (sub_neg.mpr hx), neg_neg]

/-- Composition of `heaviside` with `ballSignedDist R` equals the indicator of $B(0, R)$. -/
theorem heaviside_ballSignedDist_eq_indicator (R : ℝ) (x : ℝ²) :
    heaviside (ballSignedDist R x) = (Metric.ball 0 R).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ Metric.ball (0 : ℝ²) R
  · have hpos : 0 < ballSignedDist R x := by
      rw [Metric.mem_ball, dist_zero_right] at hx; rw [ballSignedDist_apply]; linarith
    rw [heaviside_of_pos hpos, Set.indicator_of_mem hx]
  · have hnonpos : ballSignedDist R x ≤ 0 := by
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hx; rw [ballSignedDist_apply]; linarith
    rw [heaviside_of_nonpos hnonpos, Set.indicator_of_notMem hx]

/-- Composition of `heaviside` with `signedBoundaryDist (Metric.ball 0 R)` ($R > 0$) equals the
indicator of $B(0, R)$. -/
theorem heaviside_signedBoundaryDist_ball_eq_indicator {R : ℝ} (hR : 0 < R) (x : ℝ²) :
    heaviside (signedBoundaryDist (Metric.ball 0 R) x) =
      (Metric.ball 0 R).indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [signedBoundaryDist_ball_eq_ballSignedDist hR x, heaviside_ballSignedDist_eq_indicator]

/-- On $\|x\| = R$ ($R > 0$), the gradient of `ballSignedDist R` equals the negative outward unit
normal $-R^{-1} x$. -/
theorem gradient_ballSignedDist_eq_neg_unitNormal {R : ℝ} (hR : 0 < R) {x : ℝ²} (hx : ‖x‖ = R) :
    gradient (ballSignedDist R) x = -(R⁻¹ • x) := by
  let g : ℝ² → ℝ := fun y ↦ 2 / 2 * ‖y‖ ^ 2 + 0
  have hg : HasGradientAt g ((2 : ℝ) • x) x := TauCeti.hasGradientAt_mul_norm_sq_add 2 0 x
  have hcomp : HasGradientAt ((fun r : ℝ ↦ R - Real.sqrt r) ∘ g)
      ((-(1 / (2 * Real.sqrt (g x)))) • ((2 : ℝ) • x)) x :=
    ((hasDerivAt_sqrt (by simp [g, hx, hR.ne'])).const_sub R).comp_hasGradientAt hg
  have hfun : (fun r : ℝ ↦ R - Real.sqrt r) ∘ g = ballSignedDist R := by
    ext y; simp [g, Real.sqrt_sq (norm_nonneg y)]
  have hval : (-(1 / (2 * Real.sqrt (g x)))) • ((2 : ℝ) • x) = -(R⁻¹ • x) := by
    have hsqrt : Real.sqrt (g x) = R := by simp [g, hx, Real.sqrt_sq hR.le]
    rw [hsqrt, smul_smul, ← neg_smul]; congr 1; field_simp [hR.ne']
  rw [hfun, hval] at hcomp; exact hcomp.gradient

/-- Extension identity $\mathcal{R}_{B(0, R)}(f)(\omega, l) =
\mathcal{R}(f \cdot (v \circ h_R))(\omega, l)$. -/
theorem omegaRadonScalar_ball_eq_realRadonTransform_mul_heaviside (R : ℝ) (f : ℝ² → ℝ)
    (ω : 𝕊¹) (l : ℝ) :
    omegaRadonScalar (Metric.ball 0 R) f ω l =
      MeasureTheory.realRadonTransform (fun x ↦ f x * heaviside (ballSignedDist R x)) ω l := by
  rw [omegaRadonScalar_apply]; congr 1; ext x; rw [heaviside_ballSignedDist_eq_indicator]
  by_cases hx : x ∈ Metric.ball (0 : ℝ²) R <;> simp [hx]

/-- The full-space vector Radon transform $\mathcal{R} F(\omega, l) \in \mathbb{R}^2$. -/
noncomputable def realRadonTransformVec (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) : ℝ² :=
  WithLp.toLp 2 fun i : Fin 2 ↦ MeasureTheory.realRadonTransform (fun x ↦ (F x).ofLp i) ω l

lemma realRadonTransformVec_def (F : ℝ² → ℝ²) (ω : 𝕊¹) :
    realRadonTransformVec F ω = fun l ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ MeasureTheory.realRadonTransform (fun x ↦ (F x).ofLp i) ω l :=
  by rfl

@[simp, grind =] theorem realRadonTransformVec_apply (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) :
    realRadonTransformVec F ω l =
      WithLp.toLp 2 fun i : Fin 2 ↦ MeasureTheory.realRadonTransform (fun x ↦ (F x).ofLp i) ω l :=
  by rfl

theorem realRadonTransformVec_ofLp (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) (i : Fin 2) :
    (realRadonTransformVec F ω l).ofLp i =
      MeasureTheory.realRadonTransform (fun x ↦ (F x).ofLp i) ω l := by rfl

/-- The $\Omega$-Radon transform of a planar vector field $F : \mathbb{R}^2 \to \mathbb{R}^2$. -/
noncomputable def omegaRadonVec (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) : ℝ² :=
  WithLp.toLp 2 fun i : Fin 2 ↦ omegaRadonScalar Ω (fun x ↦ (F x).ofLp i) ω l

lemma omegaRadonVec_def (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) :
    omegaRadonVec Ω F ω =
      fun l ↦ WithLp.toLp 2 fun i : Fin 2 ↦ omegaRadonScalar Ω (fun x ↦ (F x).ofLp i) ω l :=
  by rfl

@[simp, grind =] theorem omegaRadonVec_apply (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) :
    omegaRadonVec Ω F ω l =
      WithLp.toLp 2 fun i : Fin 2 ↦ omegaRadonScalar Ω (fun x ↦ (F x).ofLp i) ω l := by rfl

theorem omegaRadonVec_ofLp (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) (i : Fin 2) :
    (omegaRadonVec Ω F ω l).ofLp i = omegaRadonScalar Ω (fun x ↦ (F x).ofLp i) ω l := by rfl

/-- On $\Omega = \mathbb{R}^2$, `omegaRadonVec` coincides with `realRadonTransformVec`. -/
theorem omegaRadonVec_univ (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) :
    omegaRadonVec Set.univ F ω l = realRadonTransformVec F ω l := by ext i; simp

/-- `omegaRadonVec` equals the full-space vector Radon transform of $\mathbf{1}_\Omega F$. -/
theorem omegaRadonVec_eq_realRadonTransformVec_indicator (Ω : Set ℝ²) (F : ℝ² → ℝ²)
    (ω : 𝕊¹) (l : ℝ) : omegaRadonVec Ω F ω l = realRadonTransformVec (Ω.indicator F) ω l := by
  ext i; simp only [omegaRadonVec_apply, realRadonTransformVec_apply, omegaRadonScalar_apply,
    PiLp.toLp_apply]
  congr 1 with x; by_cases hx : x ∈ Ω <;> simp [hx]

/-- Bochner integral representation of `omegaRadonVec` for slice-integrable vector fields. -/
theorem omegaRadonVec_eq_integral (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ)
    (hF : Integrable (fun t : ℝ ↦ Ω.indicator F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1))
      volume) :
    omegaRadonVec Ω F ω l =
      ∫ t : ℝ, Ω.indicator F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1) := by
  ext i
  have hproj := (ContinuousLinearMap.integral_comp_comm (coordCLM i) hF).symm
  rw [omegaRadonVec_ofLp, omegaRadonScalar_apply, MeasureTheory.realRadonTransform_apply]
  change _ = coordCLM i (∫ t : ℝ, Ω.indicator F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1))
  rw [hproj]; congr 1 with t
  by_cases ht : l • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∈ Ω <;> simp [coordCLM_apply, ht]

/-- Bochner integral representation of `realRadonTransformVec` for slice-integrable fields. -/
theorem realRadonTransformVec_eq_integral (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ)
    (hF : Integrable (fun t : ℝ ↦ F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)) volume) :
    realRadonTransformVec F ω l = ∫ t : ℝ, F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1) := by
  rw [← omegaRadonVec_univ]
  simpa using omegaRadonVec_eq_integral Set.univ F ω l (by simpa using hF)

/-- `omegaRadonVec` maps the zero vector field to zero. -/
theorem omegaRadonVec_zero (Ω : Set ℝ²) (ω : 𝕊¹) (l : ℝ) :
    omegaRadonVec Ω (0 : ℝ² → ℝ²) ω l = 0 := by
  ext i; rw [omegaRadonVec_ofLp]; exact omegaRadonScalar_zero Ω ω l

/-- Additivity of `omegaRadonVec` for slice-integrable vector fields. -/
theorem omegaRadonVec_add (Ω : Set ℝ²) {F G : ℝ² → ℝ²} (ω : 𝕊¹) (l : ℝ)
    (hF : Integrable (fun t : ℝ ↦ Ω.indicator F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1))
      volume)
    (hG : Integrable (fun t : ℝ ↦ Ω.indicator G (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1))
      volume) :
    omegaRadonVec Ω (F + G) ω l = omegaRadonVec Ω F ω l + omegaRadonVec Ω G ω l := by
  ext i
  have hcomp : ∀ {H : ℝ² → ℝ²},
      Integrable (fun t : ℝ ↦ Ω.indicator H (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)) volume →
      Integrable (fun t : ℝ ↦ Ω.indicator (fun x ↦ (H x).ofLp i)
        (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)) volume := fun hH ↦ by
    convert (coordCLM i).integrable_comp hH using 2 with t
    by_cases ht : l • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∈ Ω <;> simp [coordCLM_apply, ht]
  rw [omegaRadonVec_ofLp, PiLp.add_apply, omegaRadonVec_ofLp, omegaRadonVec_ofLp]
  exact omegaRadonScalar_add Ω ω l (hcomp hF) (hcomp hG)

/-- Scalar-multiplication homogeneity of `omegaRadonVec`. -/
theorem omegaRadonVec_smul (Ω : Set ℝ²) (c : ℝ) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) :
    omegaRadonVec Ω (c • F) ω l = c • omegaRadonVec Ω F ω l := by
  ext i; rw [omegaRadonVec_ofLp, PiLp.smul_apply, smul_eq_mul, omegaRadonVec_ofLp]
  exact omegaRadonScalar_smul Ω c (fun x ↦ (F x).ofLp i) ω l

/-- Negation equivariance of `omegaRadonVec`. -/
theorem omegaRadonVec_neg_fun (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) :
    omegaRadonVec Ω (-F) ω l = -omegaRadonVec Ω F ω l := by
  ext i; rw [omegaRadonVec_ofLp, PiLp.neg_apply, omegaRadonVec_ofLp]
  exact omegaRadonScalar_neg_fun Ω (fun x ↦ (F x).ofLp i) ω l

/-- Even antipodal symmetry of `omegaRadonVec`. -/
theorem omegaRadonVec_antipodal (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) :
    omegaRadonVec Ω F ⟨-ω.1, by simp⟩ (-l) = omegaRadonVec Ω F ω l := by
  ext i; rw [omegaRadonVec_ofLp, omegaRadonVec_ofLp]
  exact omegaRadonScalar_antipodal Ω (fun x ↦ (F x).ofLp i) ω l

/-- Longitudinal line integral
$I_L^\parallel(l, \omega) = \langle \hat{s}, \mathcal{R}_\Omega F(\omega, l) \rangle$, where
$\hat{s} = \omega^\perp$ is the unit tangent vector along $L(l, \omega)$. -/
noncomputable def longitudinalIntegral (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) : ℝ :=
  ⟪MeasureTheory.perpUnit2 ω.1, omegaRadonVec Ω F ω l⟫_ℝ

lemma longitudinalIntegral_def (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) :
    longitudinalIntegral Ω F ω = fun l ↦ ⟪MeasureTheory.perpUnit2 ω.1, omegaRadonVec Ω F ω l⟫_ℝ :=
  by rfl

@[simp, grind =] theorem longitudinalIntegral_apply (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) :
    longitudinalIntegral Ω F ω l = ⟪MeasureTheory.perpUnit2 ω.1, omegaRadonVec Ω F ω l⟫_ℝ := by rfl

/-- Transverse line integral
$I_L^\perp(l, \omega) = \langle \omega, \mathcal{R}_\Omega F(\omega, l) \rangle$, where
$\omega = \hat{s}^\perp$ is the unit normal vector to $L(l, \omega)$. -/
noncomputable def transverseIntegral (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) : ℝ :=
  ⟪ω.1, omegaRadonVec Ω F ω l⟫_ℝ

lemma transverseIntegral_def (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) :
    transverseIntegral Ω F ω = fun l : ℝ ↦ ⟪ω.1, omegaRadonVec Ω F ω l⟫_ℝ := by rfl

@[simp, grind =] theorem transverseIntegral_apply (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) :
    transverseIntegral Ω F ω l = ⟪ω.1, omegaRadonVec Ω F ω l⟫_ℝ := by rfl

/-- Line-integral representation of `longitudinalIntegral` for slice-integrable vector fields. -/
theorem longitudinalIntegral_eq_integral (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ)
    (hF : Integrable (fun t : ℝ ↦ Ω.indicator F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1))
      volume) :
    longitudinalIntegral Ω F ω l =
      ∫ t : ℝ, Ω.indicator (fun x ↦ ⟪MeasureTheory.perpUnit2 ω.1, F x⟫_ℝ)
        (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1) := by
  rw [longitudinalIntegral_apply, omegaRadonVec_eq_integral Ω F ω l hF]
  change (innerSL ℝ (MeasureTheory.perpUnit2 ω.1))
      (∫ t : ℝ, Ω.indicator F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)) = _
  rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℝ (MeasureTheory.perpUnit2 ω.1)) hF]
  congr 1 with t; by_cases ht : l • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∈ Ω <;> simp [ht]

/-- Line-integral representation of `transverseIntegral` for slice-integrable vector fields. -/
theorem transverseIntegral_eq_integral (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ)
    (hF : Integrable (fun t : ℝ ↦ Ω.indicator F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1))
      volume) :
    transverseIntegral Ω F ω l =
      ∫ t : ℝ, Ω.indicator (fun x ↦ ⟪ω.1, F x⟫_ℝ)
        (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1) := by
  rw [transverseIntegral_apply, omegaRadonVec_eq_integral Ω F ω l hF]
  change (innerSL ℝ ω.1) (∫ t : ℝ, Ω.indicator F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)) = _
  rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℝ ω.1) hF]
  congr 1 with t; by_cases ht : l • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∈ Ω <;> simp [ht]

/-- `longitudinalIntegral` vanishes on the zero vector field. -/
theorem longitudinalIntegral_zero (Ω : Set ℝ²) (ω : 𝕊¹) (l : ℝ) :
    longitudinalIntegral Ω 0 ω l = 0 := by
  rw [longitudinalIntegral_apply, omegaRadonVec_zero, inner_zero_right]

/-- `transverseIntegral` vanishes on the zero vector field. -/
theorem transverseIntegral_zero (Ω : Set ℝ²) (ω : 𝕊¹) (l : ℝ) :
    transverseIntegral Ω 0 ω l = 0 := by
  rw [transverseIntegral_apply, omegaRadonVec_zero, inner_zero_right]

/-- Additivity of `longitudinalIntegral` for slice-integrable vector fields. -/
theorem longitudinalIntegral_add (Ω : Set ℝ²) {F G : ℝ² → ℝ²} (ω : 𝕊¹) (l : ℝ)
    (hF : Integrable (fun t : ℝ ↦ Ω.indicator F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1))
      volume)
    (hG : Integrable (fun t : ℝ ↦ Ω.indicator G (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1))
      volume) :
    longitudinalIntegral Ω (F + G) ω l =
      longitudinalIntegral Ω F ω l + longitudinalIntegral Ω G ω l := by
  rw [longitudinalIntegral_apply, omegaRadonVec_add Ω ω l hF hG, inner_add_right]; rfl

/-- Additivity of `transverseIntegral` for slice-integrable vector fields. -/
theorem transverseIntegral_add (Ω : Set ℝ²) {F G : ℝ² → ℝ²} (ω : 𝕊¹) (l : ℝ)
    (hF : Integrable (fun t : ℝ ↦ Ω.indicator F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1))
      volume)
    (hG : Integrable (fun t : ℝ ↦ Ω.indicator G (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1))
      volume) :
    transverseIntegral Ω (F + G) ω l =
      transverseIntegral Ω F ω l + transverseIntegral Ω G ω l := by
  rw [transverseIntegral_apply, omegaRadonVec_add Ω ω l hF hG, inner_add_right]; rfl

/-- Scalar-multiplication homogeneity of `longitudinalIntegral`. -/
theorem longitudinalIntegral_smul (Ω : Set ℝ²) (c : ℝ) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) :
    longitudinalIntegral Ω (c • F) ω l = c * longitudinalIntegral Ω F ω l := by
  rw [longitudinalIntegral_apply, omegaRadonVec_smul, real_inner_smul_right]; rfl

/-- Scalar-multiplication homogeneity of `transverseIntegral`. -/
theorem transverseIntegral_smul (Ω : Set ℝ²) (c : ℝ) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) :
    transverseIntegral Ω (c • F) ω l = c * transverseIntegral Ω F ω l := by
  rw [transverseIntegral_apply, omegaRadonVec_smul, real_inner_smul_right]; rfl

/-- Negation equivariance of `longitudinalIntegral`. -/
theorem longitudinalIntegral_neg_fun (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) :
    longitudinalIntegral Ω (-F) ω l = -longitudinalIntegral Ω F ω l := by
  rw [longitudinalIntegral_apply, omegaRadonVec_neg_fun, inner_neg_right]; rfl

/-- Negation equivariance of `transverseIntegral`. -/
theorem transverseIntegral_neg_fun (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) :
    transverseIntegral Ω (-F) ω l = -transverseIntegral Ω F ω l := by
  rw [transverseIntegral_apply, omegaRadonVec_neg_fun, inner_neg_right]; rfl

/-- Odd antipodal symmetry $I_L^\parallel(-l, -\omega) = -I_L^\parallel(l, \omega)$. -/
theorem longitudinalIntegral_antipodal (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) :
    longitudinalIntegral Ω F ⟨-ω.1, by simp⟩ (-l) = -longitudinalIntegral Ω F ω l := by
  have hperp : MeasureTheory.perpUnit2 (-ω.1) = -MeasureTheory.perpUnit2 ω.1 := by
    ext i; fin_cases i <;>
      simp [MeasureTheory.perpUnit2_ofLp_zero, MeasureTheory.perpUnit2_ofLp_one]
  rw [longitudinalIntegral_apply, omegaRadonVec_antipodal, hperp, inner_neg_left]; rfl

/-- Odd antipodal symmetry $I_L^\perp(-l, -\omega) = -I_L^\perp(l, \omega)$. -/
theorem transverseIntegral_antipodal (Ω : Set ℝ²) (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ) :
    transverseIntegral Ω F ⟨-ω.1, by simp⟩ (-l) = -transverseIntegral Ω F ω l := by
  rw [transverseIntegral_apply, omegaRadonVec_antipodal, inner_neg_left]; rfl

/-- Exact coordinate formula for $\langle -\nabla u(x), \omega \rangle$ in terms of
$\hat{s} = (s_x, s_y) = \omega^\perp$:
$\langle -\nabla u(x), \omega \rangle = -(\partial_x u)(x) s_y + (\partial_y u)(x) s_x$. -/
theorem inner_neg_gradient_unitNormal (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ⟪-gradient u x, ω.1⟫_ℝ =
      -(fderiv ℝ u x (EuclideanSpace.single 0 1)) * (MeasureTheory.perpUnit2 ω.1).ofLp 1 +
        (fderiv ℝ u x (EuclideanSpace.single 1 1)) * (MeasureTheory.perpUnit2 ω.1).ofLp 0 := by
  have hg0 : (gradient u x).ofLp 0 = fderiv ℝ u x (EuclideanSpace.single 0 1) := by
    rw [← basis_single_apply 0 (gradient u x), inner_gradient_left]
  have hg1 : (gradient u x).ofLp 1 = fderiv ℝ u x (EuclideanSpace.single 1 1) := by
    rw [← basis_single_apply 1 (gradient u x), inner_gradient_left]
  rw [inner_neg_left, inner_two_vec, hg0, hg1, MeasureTheory.perpUnit2_ofLp_zero,
    MeasureTheory.perpUnit2_ofLp_one]; ring

/-- Sign counterexample at angle $\phi = 0$: for $\omega_0 = (\cos 0, \sin 0) = (1, 0)$ and
$\hat{s} = (s_x, s_y) = (-\sin 0, \cos 0) = (0, 1)$, the vector $(-s_y, s_x) = (-1, 0)$ equals
$-\omega_0 \neq \omega_0$, whereas $(s_y, -s_x) = \omega_0$. -/
theorem counterexample_neg_perp_sign_at_zero :
    let ω₀ := (MeasureTheory.unitCircleMap 0).1
    let s := MeasureTheory.perpUnit2 ω₀
    (WithLp.toLp 2 fun | 0 => -s.ofLp 1 | 1 => s.ofLp 0) = (-1 : ℝ) • ω₀ ∧
      (WithLp.toLp 2 fun | 0 => -s.ofLp 1 | 1 => s.ofLp 0) ≠ ω₀ ∧
      (WithLp.toLp 2 fun | 0 => s.ofLp 1 | 1 => -s.ofLp 0) = ω₀ := by
  dsimp only; refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [MeasureTheory.unitCircleMap_ofLp_zero, MeasureTheory.unitCircleMap_ofLp_one]
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [MeasureTheory.unitCircleMap_ofLp_zero] at h0; norm_num at h0
  · ext i; fin_cases i <;>
      simp [MeasureTheory.unitCircleMap_ofLp_zero, MeasureTheory.unitCircleMap_ofLp_one]

/-- Sign counterexample at angle $\phi = 0$ for the transverse gradient integrand: for the linear
potential $u(x, y) = x$, $\langle -\nabla u(0), \omega_0 \rangle = -1 \neq 1 =
(\partial_x u)(0) s_y - (\partial_y u)(0) s_x$. -/
theorem counterexample_transverse_gradient_sign_at_zero :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 0
    let ω₀ := MeasureTheory.unitCircleMap 0
    let s := MeasureTheory.perpUnit2 ω₀.1
    ⟪-gradient u 0, ω₀.1⟫_ℝ = -1 ∧
      (fderiv ℝ u 0 (EuclideanSpace.single 0 1)) * s.ofLp 1 -
        (fderiv ℝ u 0 (EuclideanSpace.single 1 1)) * s.ofLp 0 = 1 ∧
      ⟪-gradient u 0, ω₀.1⟫_ℝ ≠
        (fderiv ℝ u 0 (EuclideanSpace.single 0 1)) * s.ofLp 1 -
          (fderiv ℝ u 0 (EuclideanSpace.single 1 1)) * s.ofLp 0 := by
  dsimp only
  let ω₀ := MeasureTheory.unitCircleMap 0
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) = coordCLM 0 := rfl
  have h0 : fderiv ℝ (coordCLM 0) 0 (EuclideanSpace.single 0 1) = 1 := by
    rw [ContinuousLinearMap.fderiv]; simp [coordCLM_apply]
  have h1 : fderiv ℝ (coordCLM 0) 0 (EuclideanSpace.single 1 1) = 0 := by
    rw [ContinuousLinearMap.fderiv]; simp [coordCLM_apply]
  rw [hfun, inner_neg_gradient_unitNormal (coordCLM 0) 0 ω₀, h0, h1,
    perpUnit2_unitCircleMap_ofLp_zero, perpUnit2_unitCircleMap_ofLp_one]
  norm_num

end Papers.arxiv_2407_17918
