module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandra Koulouri, Mike Brookes, and Ville Rimpilainen, "Vector tomography for reconstructing
electric fields with non-zero divergence in bounded domains", arXiv:2407.17918 (v1),
https://arxiv.org/abs/2407.17918v1 (DOI: 10.1016/j.jcp.2016.10.037). Original paper copyright (c)
2016/2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_17918.RadonGeometry
public import Papers.arxiv_2407_17918.PlanarMaxwell
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Directional-Derivative Radon Calculus, Chord Substitution, and Leibniz Divergence

Formalization of the planar directional-derivative Radon theorem (pointwise, test-function
pairing, and integration-by-parts distributional forms), the full-space vector divergence Radon
identity, direct substitution of scalar potentials into longitudinal and transverse chord line
integrals, and the general $C^1$-chord-endpoint Leibniz divergence theorem under tangential
boundary conditions from Alexandra Koulouri, Mike Brookes, and Ville Rimpiläinen, *Vector
tomography for reconstructing electric fields with non-zero divergence in bounded domains*
(`arXiv:2407.17918v1`).

## Main declarations

- **Directional-derivative Radon theorem & distributional test pairings**:
  `Papers.arxiv_2407_17918.hasDerivAt_realRadonTransform_of_contDiff_hasCompactSupport`,
  `Papers.arxiv_2407_17918.realRadonTransform_inner_gradient_eq`,
  `Papers.arxiv_2407_17918.integrable_realRadonTransform_inner_gradient_mul`,
  `Papers.arxiv_2407_17918.integral_realRadonTransform_inner_gradient_mul`,
  `Papers.arxiv_2407_17918.integral_inner_gradient_mul_comp_inner_eq`,
  `Papers.arxiv_2407_17918.integral_realRadonTransform_inner_gradient_mul_eq_neg_mul_deriv`,
  `Papers.arxiv_2407_17918.hasDerivAt_inner_realRadonTransformVec_eq`,
  `Papers.arxiv_2407_17918.realRadonTransform_planarDiv_eq`.
- **General $C^1$-chord-endpoint Leibniz divergence identity**:
  `Papers.arxiv_2407_17918.hasDerivAt_chordIntegral_transverse_eq_planarDiv`.
- **Direct potential substitution along chords**:
  `Papers.arxiv_2407_17918.chord_longitudinalIntegral_eq_potential_sub`,
  `Papers.arxiv_2407_17918.chord_transverseIntegral_eq_coord`.

## Source correspondence

From `UNMARKED_revision_koulouri.tex` (`arXiv:2407.17918v1`):
- Section 2.2 (`\label{eq:Radon_derivative}`, lines 338–345): directional-derivative Radon
  identity $\mathcal{R}\{\hat{\omega} \cdot \nabla f\} =
  (\hat{\omega} \cdot \hat{s}^\perp) \partial_l \mathcal{R}\{f\}$ and distributional test-function
  pairing $\langle \mathcal{R}\{\hat{\omega} \cdot \nabla f\}, \varphi \rangle =
  \langle (\hat{\omega} \cdot \hat{s}^\perp) \partial_l \mathcal{R}\{f\}, \varphi \rangle$.
- Section 3.2 (`\label{dirsub}`,
  lines 469–482): direct substitution of $e = -\nabla u$ into longitudinal and transverse chord
  line integrals.
- Section 3.3 (`\label{sec:TransverseThroughRadon}`,
  lines 506–528): bounded-domain homogeneous-Neumann Leibniz differentiation of transverse chord
  integrals into chord integrals of $\nabla \cdot F$.

## Formalization Notes

In `arXiv:2407.17918v1`, Section 3.2 (lines 480–481), the
coordinate expansion writes $(\partial_x u\, s_y - \partial_y u\, s_x)$ from substituting
$\hat{s}^\perp = (-s_y, s_x)$; under the orientation convention $\hat{s}^\perp = (\cos\phi,
\sin\phi)$ and $\hat{s} = (-\sin\phi, \cos\phi)$ of Section 2.2 (lines 303–305), the integrand has
the opposite sign $-(\partial_x u\, s_y - \partial_y u\, s_x) = -\partial_x u\, s_y +
\partial_y u\, s_x$ (`chord_transverseIntegral_eq_coord`; see `RadonGeometry.lean` for the
$\phi = 0$ counterexample).
-/

public section

namespace Papers.arxiv_2407_17918

open InnerProductSpace MeasureTheory Real
open scoped Topology Interval

private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma coordCLM_apply (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i v = v.ofLp i := rfl

private lemma inner_two_vec (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma basis_single_apply (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, EuclideanSpace.single i 1⟫_ℝ = v.ofLp i := by
  fin_cases i <;> rw [inner_two_vec] <;> simp

private lemma fderiv_comp_ofLp_apply {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hF : DifferentiableAt ℝ F x) (i : Fin 2)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ (F y).ofLp i) x v = (fderiv ℝ F x v).ofLp i := by
  have hc : HasFDerivAt (coordCLM i ∘ F) ((coordCLM i).comp (fderiv ℝ F x)) x :=
    (coordCLM i).hasFDerivAt.comp x hF.hasFDerivAt
  change fderiv ℝ (coordCLM i ∘ F) x v = _; rw [hc.fderiv]; rfl

private lemma contDiff_lineMap (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 • ω.1 + p.2 • MeasureTheory.perpUnit2 ω.1) :=
  (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

private lemma notMem_ball_of_line_outside {R₀ : ℝ} (hR₀ : 0 < R₀)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) {t : ℝ}
    (ht : t ∉ Set.Ioc (-R₀) R₀) :
    s • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∉
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ := by
  rw [Metric.mem_ball, dist_zero_right, not_lt]
  have hle : R₀ ≤ |t| := by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with h1 | h2
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl h2.le)
  have hsq : R₀ ^ 2 ≤ ‖s • ω.1 + t • MeasureTheory.perpUnit2 ω.1‖ ^ 2 := by
    rw [norm_sq_smul_add_perpUnit2]
    nlinarith [sq_nonneg s, sq_abs t, sq_le_sq' (by linarith) hle]
  nlinarith [norm_nonneg (s • ω.1 + t • MeasureTheory.perpUnit2 ω.1)]

private lemma notMem_ball_of_offset_outside {R₀ : ℝ} (hR₀ : 0 < R₀)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {s : ℝ} (hs : R₀ ≤ |s|) (t : ℝ) :
    s • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∉
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ := by
  rw [Metric.mem_ball, dist_zero_right, not_lt]
  have hsq : R₀ ^ 2 ≤ ‖s • ω.1 + t • MeasureTheory.perpUnit2 ω.1‖ ^ 2 := by
    rw [norm_sq_smul_add_perpUnit2]
    nlinarith [sq_nonneg t, sq_abs s, pow_le_pow_left₀ hR₀.le hs 2]
  nlinarith [norm_nonneg (s • ω.1 + t • MeasureTheory.perpUnit2 ω.1)]

private lemma exists_ball_zero_of_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] {f : EuclideanSpace ℝ (Fin 2) → E}
    (hsupp : HasCompactSupport f) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ →
      x ∉ tsupport f := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  refine ⟨max R 0 + 1, by positivity, fun x hx hxt ↦ ?_⟩
  have hcb := hR hxt
  rw [Metric.mem_closedBall, dist_zero_right] at hcb
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
  linarith [le_max_left R 0]

private lemma intervalIntegral_eq_realRadonTransform_of_ball {R₀ : ℝ} (hR₀ : 0 < R₀)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ → g x = 0)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    MeasureTheory.realRadonTransform g ω s =
      ∫ t in (-R₀ - 1)..(R₀ + 1), g (s • ω.1 + t • MeasureTheory.perpUnit2 ω.1) := by
  rw [MeasureTheory.realRadonTransform_apply, intervalIntegral.integral_of_le (by linarith)]
  refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
  refine hg _ (notMem_ball_of_line_outside hR₀ ω s fun hmem ↦ ht ?_)
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma integrable_slice_inner_gradient_of_hasCompactSupport
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (w : EuclideanSpace ℝ (Fin 2)) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (l : ℝ) :
    Integrable (fun t : ℝ ↦
      ⟪w, gradient f (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)⟫_ℝ) volume := by
  obtain ⟨R₀, hR₀, hball⟩ := exists_ball_zero_of_hasCompactSupport hsupp
  have hcont : Continuous (fun t : ℝ ↦
      ⟪w, gradient f (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)⟫_ℝ) :=
    continuous_const.inner ((hf.continuous_gradient one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R₀) (b := R₀))
      fun t ht ↦ by_contra fun hnt ↦ ?_)
  rw [Function.mem_support] at ht
  have hnt' : t ∉ Set.Ioc (-R₀) R₀ := fun hm ↦ hnt ⟨hm.1.le, hm.2⟩
  simp [TauCeti.gradient_of_notMem_tsupport (hball _ (notMem_ball_of_line_outside hR₀ ω l hnt'))]
    at ht

/-- Differentiability of $l \mapsto \mathcal{R} f(\omega, l)$ for $f \in C^1_c(\mathbb{R}^2,
\mathbb{R})$ with derivative $\mathcal{R}(\langle \omega, \nabla f \rangle)(\omega, l)$. -/
theorem hasDerivAt_realRadonTransform_of_contDiff_hasCompactSupport
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (l : ℝ) :
    HasDerivAt (MeasureTheory.realRadonTransform f ω)
      (MeasureTheory.realRadonTransform (fun x ↦ ⟪ω.1, gradient f x⟫_ℝ) ω l) l := by
  obtain ⟨R₀, hR₀, hball⟩ := exists_ball_zero_of_hasCompactSupport hsupp
  have hball_f : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ → f x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (hball x hx)
  have hball_g : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ →
      ⟪ω.1, gradient f x⟫_ℝ = 0 := fun x hx ↦ by
    simp [TauCeti.gradient_of_notMem_tsupport (hball x hx)]
  let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ p.1 • ω.1 + p.2 • MeasureTheory.perpUnit2 ω.1
  have hG : ContDiff ℝ 1 (fun p ↦ f (Φ p)) := hf.comp (contDiff_lineMap ω)
  have hint := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG.contDiffOn
    (x₀ := l) (a := -R₀ - 1) (b := R₀ + 1) (Set.subset_univ _)
  have hfun : MeasureTheory.realRadonTransform f ω =
      fun s ↦ ∫ t in (-R₀ - 1)..(R₀ + 1), f (Φ (s, t)) :=
    funext fun s ↦ intervalIntegral_eq_realRadonTransform_of_ball hR₀ hball_f ω s
  have hderiv_val : (∫ t in (-R₀ - 1)..(R₀ + 1), fderiv ℝ (fun p ↦ f (Φ p)) (l, t) (1, 0)) =
      MeasureTheory.realRadonTransform (fun x ↦ ⟪ω.1, gradient f x⟫_ℝ) ω l := by
    rw [intervalIntegral_eq_realRadonTransform_of_ball hR₀ hball_g ω l]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hΦ : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ω.1 +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (MeasureTheory.perpUnit2 ω.1)) (l, t) :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (l, t))).smul_const ω.1).add
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := (l, t))).smul_const (MeasureTheory.perpUnit2 ω.1))
    change fderiv ℝ (f ∘ Φ) (l, t) (1, 0) = _
    rw [((hf.differentiable one_ne_zero (Φ (l, t))).hasFDerivAt.comp (l, t) hΦ).fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_smul, zero_smul, add_zero]
    rw [real_inner_comm, inner_gradient_left]
  rw [hfun, ← hderiv_val]; exact hint.2

/-- Directional-derivative Radon theorem: for $f \in C^1_c(\mathbb{R}^2, \mathbb{R})$,
$v \in \mathbb{R}^2$, $\omega \in \mathbb{S}^1$, and $l \in \mathbb{R}$,
$\mathcal{R}(\langle v, \nabla f \rangle)(\omega, l) =
\langle v, \omega \rangle \, \partial_l \mathcal{R} f(\omega, l)$. -/
theorem realRadonTransform_inner_gradient_eq
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (v : EuclideanSpace ℝ (Fin 2)) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (l : ℝ) :
    MeasureTheory.realRadonTransform (fun x ↦ ⟪v, gradient f x⟫_ℝ) ω l =
      ⟪v, ω.1⟫_ℝ * deriv (MeasureTheory.realRadonTransform f ω) l := by
  rw [(hasDerivAt_realRadonTransform_of_contDiff_hasCompactSupport hf hsupp ω l).deriv]
  obtain ⟨R₀, hR₀, hball⟩ := exists_ball_zero_of_hasCompactSupport hsupp
  have hball_f : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ → f x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (hball x hx)
  have hball_p : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ →
      ⟪MeasureTheory.perpUnit2 ω.1, gradient f x⟫_ℝ = 0 := fun x hx ↦ by
    simp [TauCeti.gradient_of_notMem_tsupport (hball x hx)]
  have hperp_zero :
      MeasureTheory.realRadonTransform (fun x ↦ ⟪MeasureTheory.perpUnit2 ω.1, gradient f x⟫_ℝ)
        ω l = 0 := by
    rw [intervalIntegral_eq_realRadonTransform_of_ball hR₀ hball_p ω l]
    let g : ℝ → ℝ := fun t ↦ f (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)
    let g' : ℝ → ℝ := fun t ↦ ⟪MeasureTheory.perpUnit2 ω.1,
      gradient f (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)⟫_ℝ
    have hg_cont : Continuous g' :=
      continuous_const.inner ((hf.continuous_gradient one_ne_zero).comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    have hg_deriv : ∀ t ∈ Set.uIcc (-R₀ - 1) (R₀ + 1), HasDerivAt g (g' t) t := fun t _ ↦ by
      have hline : HasDerivAt (fun r : ℝ ↦ l • ω.1 + r • MeasureTheory.perpUnit2 ω.1)
          (MeasureTheory.perpUnit2 ω.1) t := by
        simpa using ((hasDerivAt_id t).smul_const (MeasureTheory.perpUnit2 ω.1)).const_add
          (l • ω.1)
      have hd := ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hline
      change HasDerivAt g ((fderiv ℝ f (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1))
        (MeasureTheory.perpUnit2 ω.1)) t at hd
      simpa [g', real_inner_comm, inner_gradient_left] using hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hg_cont.intervalIntegrable _ _)]
    have hhi := notMem_ball_of_line_outside hR₀ ω l (t := R₀ + 1) (by simp)
    have hlo := notMem_ball_of_line_outside hR₀ ω l (t := -R₀ - 1) (by simp)
    simp only [g, hball_f _ hhi, hball_f _ hlo, sub_self]
  have hdec : (fun x ↦ ⟪v, gradient f x⟫_ℝ) = ⟪v, ω.1⟫_ℝ • (fun x ↦ ⟪ω.1, gradient f x⟫_ℝ) +
      ⟪v, MeasureTheory.perpUnit2 ω.1⟫_ℝ •
        (fun x ↦ ⟪MeasureTheory.perpUnit2 ω.1, gradient f x⟫_ℝ) := by
    ext x; conv_lhs => rw [eq_inner_smul_add_inner_perpUnit2 ω v]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_add_left, inner_smul_left,
      RCLike.conj_to_real]
  have i1 := integrable_slice_inner_gradient_of_hasCompactSupport hf hsupp ω.1 ω l
  have i2 := integrable_slice_inner_gradient_of_hasCompactSupport hf hsupp
    (MeasureTheory.perpUnit2 ω.1) ω l
  rw [hdec, MeasureTheory.realRadonTransform_add ω l (i1.smul _) (i2.smul _),
    MeasureTheory.realRadonTransform_smul, MeasureTheory.realRadonTransform_smul, hperp_zero,
    mul_zero, add_zero]

private lemma integrable_inner_gradient_mul_comp_inner
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (v : EuclideanSpace ℝ (Fin 2)) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun x ↦ ⟪v, gradient f x⟫_ℝ * φ ⟪x, ω.1⟫_ℝ) volume := by
  have hcont : Continuous (fun x ↦ ⟪v, gradient f x⟫_ℝ * φ ⟪x, ω.1⟫_ℝ) :=
    (continuous_const.inner (hf.continuous_gradient one_ne_zero)).mul
      (hφ.comp (continuous_id.inner continuous_const))
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ ?_)
  by_contra hnx
  rw [Function.mem_support] at hx
  simp [TauCeti.gradient_of_notMem_tsupport hnx] at hx

/-- Integrability of the one-dimensional Radon test-function pairing
$l \mapsto \mathcal{R}(\langle v, \nabla f \rangle)(\omega, l) \varphi(l)$ for
$f \in C^1_c(\mathbb{R}^2, \mathbb{R})$ and continuous $\varphi : \mathbb{R} \to \mathbb{R}$. -/
theorem integrable_realRadonTransform_inner_gradient_mul
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (v : EuclideanSpace ℝ (Fin 2)) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun l : ℝ ↦
      MeasureTheory.realRadonTransform (fun x ↦ ⟪v, gradient f x⟫_ℝ) ω l * φ l) volume :=
  integrable_realRadonTransform_mul_test ω
    (integrable_inner_gradient_mul_comp_inner hf hsupp v ω hφ)

/-- Test-function pairing form of the directional-derivative Radon theorem:
$\int_{\mathbb{R}} \mathcal{R}(\langle v, \nabla f \rangle)(\omega, l) \varphi(l)\,dl =
\int_{\mathbb{R}} (\langle v, \omega \rangle \, \partial_l \mathcal{R} f(\omega, l))
\varphi(l)\,dl$ for $f \in C^1_c(\mathbb{R}^2, \mathbb{R})$. -/
theorem integral_realRadonTransform_inner_gradient_mul
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (v : EuclideanSpace ℝ (Fin 2)) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (φ : ℝ → ℝ) :
    ∫ l : ℝ, MeasureTheory.realRadonTransform (fun x ↦ ⟪v, gradient f x⟫_ℝ) ω l * φ l =
      ∫ l : ℝ, (⟪v, ω.1⟫_ℝ * deriv (MeasureTheory.realRadonTransform f ω) l) * φ l := by
  congr 1 with l
  rw [realRadonTransform_inner_gradient_eq hf hsupp v ω l]

/-- Two-dimensional to one-dimensional Radon derivative pairing identity for
$f \in C^1_c(\mathbb{R}^2, \mathbb{R})$ and continuous $\varphi : \mathbb{R} \to \mathbb{R}$:
$\int_{\mathbb{R}^2} \langle v, \nabla f(x) \rangle \varphi(\langle x, \omega \rangle)\,dx =
\int_{\mathbb{R}} (\langle v, \omega \rangle \, \partial_l \mathcal{R} f(\omega, l))
\varphi(l)\,dl$. -/
theorem integral_inner_gradient_mul_comp_inner_eq
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (v : EuclideanSpace ℝ (Fin 2)) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ x, ⟪v, gradient f x⟫_ℝ * φ ⟪x, ω.1⟫_ℝ =
      ∫ l : ℝ, (⟪v, ω.1⟫_ℝ * deriv (MeasureTheory.realRadonTransform f ω) l) * φ l := by
  rw [← integral_realRadonTransform_mul_test ω
    (integrable_inner_gradient_mul_comp_inner hf hsupp v ω hφ),
    integral_realRadonTransform_inner_gradient_mul hf hsupp v ω φ]

/-- Integration-by-parts distributional derivative pairing for the directional-derivative Radon
transform against any test function $\varphi \in C^1(\mathbb{R}, \mathbb{R})$:
$\int_{\mathbb{R}} \mathcal{R}(\langle v, \nabla f \rangle)(\omega, l) \varphi(l)\,dl =
-\langle v, \omega \rangle \int_{\mathbb{R}} \mathcal{R} f(\omega, l) \varphi'(l)\,dl$. -/
theorem integral_realRadonTransform_inner_gradient_mul_eq_neg_mul_deriv
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (v : EuclideanSpace ℝ (Fin 2)) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ l : ℝ, MeasureTheory.realRadonTransform (fun x ↦ ⟪v, gradient f x⟫_ℝ) ω l * φ l =
      -⟪v, ω.1⟫_ℝ * ∫ l : ℝ, MeasureTheory.realRadonTransform f ω l * deriv φ l := by
  obtain ⟨R₀, hR₀, hball⟩ := exists_ball_zero_of_hasCompactSupport hsupp
  let Rf := MeasureTheory.realRadonTransform f ω
  let Rg := MeasureTheory.realRadonTransform (fun x ↦ ⟪ω.1, gradient f x⟫_ℝ) ω
  have hRf_out : ∀ l, R₀ ≤ |l| → Rf l = 0 := fun l hl ↦ by
    dsimp only [Rf]; rw [MeasureTheory.realRadonTransform_apply]
    have hzero : (fun t : ℝ ↦ f (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)) = fun _ ↦ 0 := by
      ext t
      exact image_eq_zero_of_notMem_tsupport (hball _ (notMem_ball_of_offset_outside hR₀ ω hl t))
    rw [hzero, integral_zero]
  have hRg_out : ∀ l, R₀ ≤ |l| → Rg l = 0 := fun l hl ↦ by
    dsimp only [Rg]; rw [MeasureTheory.realRadonTransform_apply]
    have hzero : (fun t : ℝ ↦
        ⟪ω.1, gradient f (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)⟫_ℝ) = fun _ ↦ 0 := by
      ext t
      simp [TauCeti.gradient_of_notMem_tsupport
        (hball _ (notMem_ball_of_offset_outside hR₀ ω hl t))]
    rw [hzero, integral_zero]
  have hRf_deriv : ∀ l, HasDerivAt Rf (Rg l) l :=
    hasDerivAt_realRadonTransform_of_contDiff_hasCompactSupport hf hsupp ω
  have hRf_cont : Continuous Rf :=
    Differentiable.continuous fun l ↦ (hRf_deriv l).differentiableAt
  have hRg_cont : Continuous Rg := by
    have hball_g : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ →
        ⟪ω.1, gradient f x⟫_ℝ = 0 := fun x hx ↦ by
      simp [TauCeti.gradient_of_notMem_tsupport (hball x hx)]
    let gp : ℝ × ℝ → ℝ :=
      fun p ↦ ⟪ω.1, gradient f (p.1 • ω.1 + p.2 • MeasureTheory.perpUnit2 ω.1)⟫_ℝ
    have hgp : Continuous gp :=
      continuous_const.inner ((hf.continuous_gradient one_ne_zero).comp
        (contDiff_lineMap ω).continuous)
    have hRg_eq : Rg = fun s ↦ (∫ t in (0 : ℝ)..(R₀ + 1), gp (s, t)) -
        ∫ t in (0 : ℝ)..(-R₀ - 1), gp (s, t) := by
      ext s
      have hi1 : IntervalIntegrable (fun t ↦ gp (s, t)) volume 0 (R₀ + 1) :=
        (hgp.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t ↦ gp (s, t)) volume 0 (-R₀ - 1) :=
        (hgp.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      dsimp only [Rg]
      rw [intervalIntegral_eq_realRadonTransform_of_ball hR₀ hball_g ω s,
        ← intervalIntegral.integral_interval_sub_left hi1 hi2]
    rw [hRg_eq]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hgp continuous_const).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hgp continuous_const)
  have hprod_deriv : ∀ l ∈ Set.uIcc (-R₀ - 1) (R₀ + 1),
      HasDerivAt (fun s ↦ Rf s * φ s) (Rg l * φ l + Rf l * deriv φ l) l := fun l _ ↦
    (hRf_deriv l).mul (hφ.differentiable one_ne_zero l).hasDerivAt
  have hi_Rgφ : IntervalIntegrable (fun l ↦ Rg l * φ l) volume (-R₀ - 1) (R₀ + 1) :=
    (hRg_cont.mul hφ.continuous).intervalIntegrable _ _
  have hi_Rfφ' : IntervalIntegrable (fun l ↦ Rf l * deriv φ l) volume (-R₀ - 1) (R₀ + 1) :=
    (hRf_cont.mul (hφ.continuous_deriv le_rfl)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hi_Rgφ.add hi_Rfφ')
  have hhi : Rf (R₀ + 1) = 0 := hRf_out (R₀ + 1) (le_abs.mpr (Or.inl (by linarith)))
  have hlo : Rf (-R₀ - 1) = 0 := hRf_out (-R₀ - 1) (le_abs.mpr (Or.inr (by linarith)))
  rw [hhi, hlo, zero_mul, zero_mul, sub_zero,
    intervalIntegral.integral_add hi_Rgφ hi_Rfφ'] at hftc
  have hint_eq : ∀ {h : ℝ → ℝ}, (∀ l, R₀ ≤ |l| → h l = 0) →
      (∫ l : ℝ, h l) = ∫ l in (-R₀ - 1)..(R₀ + 1), h l := fun {h} hh ↦ by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun l hl ↦ ?_).symm
    refine hh l ?_
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hl
    rcases hl with h1 | h2
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl (by linarith))
  have hRg_whole : (∫ l : ℝ, Rg l * φ l) = ∫ l in (-R₀ - 1)..(R₀ + 1), Rg l * φ l :=
    hint_eq fun l hl ↦ by rw [hRg_out l hl, zero_mul]
  have hRf_whole : (∫ l : ℝ, Rf l * deriv φ l) = ∫ l in (-R₀ - 1)..(R₀ + 1), Rf l * deriv φ l :=
    hint_eq fun l hl ↦ by rw [hRf_out l hl, zero_mul]
  have hsum_zero : (∫ l : ℝ, Rg l * φ l) + ∫ l : ℝ, Rf l * deriv φ l = 0 := by
    rwa [hRg_whole, hRf_whole]
  rw [integral_realRadonTransform_inner_gradient_mul hf hsupp v ω φ]
  have hrw : (fun l : ℝ ↦ (⟪v, ω.1⟫_ℝ * deriv Rf l) * φ l) =
      fun l : ℝ ↦ ⟪v, ω.1⟫_ℝ * (Rg l * φ l) := by
    ext l; rw [(hRf_deriv l).deriv, mul_assoc]
  change (∫ l : ℝ, (⟪v, ω.1⟫_ℝ * deriv Rf l) * φ l) = -⟪v, ω.1⟫_ℝ * ∫ l : ℝ, Rf l * deriv φ l
  rw [hrw, integral_const_mul]
  linear_combination ⟪v, ω.1⟫_ℝ * hsum_zero

/-- Differentiability version of the full-space divergence Radon identity for
$F \in C^1_c(\mathbb{R}^2, \mathbb{R}^2)$. -/
theorem hasDerivAt_inner_realRadonTransformVec_eq
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (l : ℝ) :
    HasDerivAt (fun s ↦ ⟪ω.1, realRadonTransformVec F ω s⟫_ℝ)
      (MeasureTheory.realRadonTransform (planarDiv F) ω l) l := by
  let F₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (F x).ofLp 0
  let F₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (F x).ofLp 1
  have hF₀ : ContDiff ℝ 1 F₀ := (coordCLM 0).contDiff.comp hF
  have hF₁ : ContDiff ℝ 1 F₁ := (coordCLM 1).contDiff.comp hF
  have hs₀ : HasCompactSupport F₀ :=
    hsupp.comp_left (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) rfl
  have hs₁ : HasCompactSupport F₁ :=
    hsupp.comp_left (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) rfl
  have hd₀ := hasDerivAt_realRadonTransform_of_contDiff_hasCompactSupport hF₀ hs₀ ω l
  have hd₁ := hasDerivAt_realRadonTransform_of_contDiff_hasCompactSupport hF₁ hs₁ ω l
  have hr₀ := realRadonTransform_inner_gradient_eq hF₀ hs₀ (EuclideanSpace.single 0 1) ω l
  have hr₁ := realRadonTransform_inner_gradient_eq hF₁ hs₁ (EuclideanSpace.single 1 1) ω l
  have hcomb : (fun s ↦ ⟪ω.1, realRadonTransformVec F ω s⟫_ℝ) =
      fun s ↦ ω.1.ofLp 0 * MeasureTheory.realRadonTransform F₀ ω s +
        ω.1.ofLp 1 * MeasureTheory.realRadonTransform F₁ ω s := by
    ext s
    rw [inner_two_vec, realRadonTransformVec_ofLp, realRadonTransformVec_ofLp]
  have he₀ : ⟪EuclideanSpace.single 0 1, ω.1⟫_ℝ = ω.1.ofLp 0 := by
    rw [real_inner_comm, basis_single_apply 0]
  have he₁ : ⟪EuclideanSpace.single 1 1, ω.1⟫_ℝ = ω.1.ofLp 1 := by
    rw [real_inner_comm, basis_single_apply 1]
  rw [hd₀.deriv] at hr₀; rw [hd₁.deriv] at hr₁; rw [he₀] at hr₀; rw [he₁] at hr₁
  have hdiv_eq : planarDiv F = (fun x ↦ ⟪EuclideanSpace.single 0 1, gradient F₀ x⟫_ℝ) +
      (fun x ↦ ⟪EuclideanSpace.single 1 1, gradient F₁ x⟫_ℝ) := by
    ext x
    have hc : ∀ k : Fin 2, ⟪EuclideanSpace.single k 1, gradient (fun y ↦ (F y).ofLp k) x⟫_ℝ =
        (fderiv ℝ F x (EuclideanSpace.single k 1)).ofLp k := fun k ↦ by
      rw [real_inner_comm, inner_gradient_left,
        fderiv_comp_ofLp_apply (hF.differentiable one_ne_zero x) k]
    dsimp only [Pi.add_apply, F₀, F₁]
    rw [planarDiv_apply, hc 0, hc 1]
  have i0 := integrable_slice_inner_gradient_of_hasCompactSupport hF₀ hs₀
    (EuclideanSpace.single 0 1) ω l
  have i1 := integrable_slice_inner_gradient_of_hasCompactSupport hF₁ hs₁
    (EuclideanSpace.single 1 1) ω l
  have hval : ω.1.ofLp 0 * MeasureTheory.realRadonTransform (fun x ↦ ⟪ω.1, gradient F₀ x⟫_ℝ) ω l +
        ω.1.ofLp 1 * MeasureTheory.realRadonTransform (fun x ↦ ⟪ω.1, gradient F₁ x⟫_ℝ) ω l =
      MeasureTheory.realRadonTransform (planarDiv F) ω l := by
    rw [← hr₀, ← hr₁, hdiv_eq, MeasureTheory.realRadonTransform_add ω l i0 i1]
  rw [hcomb, ← hval]; exact (hd₀.const_mul (ω.1.ofLp 0)).add (hd₁.const_mul (ω.1.ofLp 1))

/-- Full-space divergence Radon identity for $F \in C^1_c(\mathbb{R}^2, \mathbb{R}^2)$:
$\mathcal{R}(\nabla \cdot F)(\omega, l) =
\partial_l \langle \omega, \mathcal{R} F(\omega, l) \rangle$. -/
theorem realRadonTransform_planarDiv_eq
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (l : ℝ) :
    MeasureTheory.realRadonTransform (planarDiv F) ω l =
      deriv (fun s ↦ ⟪ω.1, realRadonTransformVec F ω s⟫_ℝ) l :=
  (hasDerivAt_inner_realRadonTransformVec_eq hF hsupp ω l).deriv.symm

private lemma hasDerivAt_intervalIntegral_right_diff
    {G : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hG : ContinuousOn G W)
    {u : ℝ → ℝ} {l₀ u' : ℝ} (hu : HasDerivAt u u' l₀) (hmem : (l₀, u l₀) ∈ W) :
    HasDerivAt (fun l ↦ ∫ t in u l₀..u l, (G (l, t) - G (l₀, t))) 0 l₀ := by
  rw [hasDerivAt_iff_isLittleO]
  have hzero : (∫ t in u l₀..u l₀, (G (l₀, t) - G (l₀, t))) = 0 := by simp
  simp only [hzero, sub_zero, smul_zero]; rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨C, hC⟩ := hu.isBigO_sub.bound
  let C₁ : ℝ := max C 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hbig : ∀ᶠ l in 𝓝 l₀, |u l - u l₀| ≤ C₁ * |l - l₀| :=
    hC.mono fun l hl ↦ hl.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _))
  let ε : ℝ := c / C₁
  have hε_pos : 0 < ε := div_pos hc hC₁_pos
  have hG_at := hG.continuousAt (hW.mem_nhds hmem)
  have hG0_at : ContinuousAt (fun t ↦ G (l₀, t)) (u l₀) :=
    hG_at.comp (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp hG_at (ε / 2) (half_pos hε_pos)
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousAt_iff.mp hG0_at (ε / 2) (half_pos hε_pos)
  let η : ℝ := min η₁ η₂
  have hη_pos : 0 < η := lt_min hη₁_pos hη₂_pos
  filter_upwards [Metric.ball_mem_nhds l₀ hη_pos,
    hu.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (u l₀) hη_pos), hbig]
    with l hl_lt hu_lt hlip
  rw [Set.mem_preimage] at hu_lt
  rw [Metric.mem_ball, Real.dist_eq] at hl_lt hu_lt
  have hint_norm : ‖∫ t in u l₀..u l, (G (l, t) - G (l₀, t))‖ ≤ ε * |u l - u l₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have htu : |t - u l₀| ≤ |u l - u l₀| := by
      rcases Set.mem_uIoc.mp ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
      · have hle : u l₀ ≤ u l := ht1.le.trans ht2
        rw [abs_of_nonneg (sub_nonneg.mpr ht1.le), abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
      · have hle : u l ≤ u l₀ := ht1.le.trans ht2
        rw [abs_of_nonpos (sub_nonpos.mpr ht2), abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
    have ht_lt : |t - u l₀| < η := htu.trans_lt hu_lt
    have h1 := @hη₁ (l, t) (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]; exact
      ⟨hl_lt.trans_le (min_le_left _ _), ht_lt.trans_le (min_le_left _ _)⟩)
    have h2 := @hη₂ t (by rw [Real.dist_eq]; exact ht_lt.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at h1 h2; rw [Real.norm_eq_abs]
    calc |G (l, t) - G (l₀, t)|
        = |(G (l, t) - G (l₀, u l₀)) - (G (l₀, t) - G (l₀, u l₀))| := by congr 1; ring
      _ ≤ |G (l, t) - G (l₀, u l₀)| + |G (l₀, t) - G (l₀, u l₀)| := abs_sub _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1.le h2.le
      _ = ε := add_halves ε
  calc ‖∫ t in u l₀..u l, (G (l, t) - G (l₀, t))‖ ≤ ε * |u l - u l₀| := hint_norm
    _ ≤ ε * (C₁ * |l - l₀|) := mul_le_mul_of_nonneg_left hlip hε_pos.le
    _ = c * ‖l - l₀‖ := by
      dsimp only [ε]; rw [Real.norm_eq_abs, ← mul_assoc, div_mul_cancel₀ c hC₁_pos.ne']

private lemma hasDerivAt_intervalIntegral_right_var
    {G : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hG : ContinuousOn G W)
    {u : ℝ → ℝ} {l₀ u' : ℝ} (hu : HasDerivAt u u' l₀) (hmem : (l₀, u l₀) ∈ W)
    (hsub : ∀ᶠ l in 𝓝 l₀, ∀ t ∈ Set.uIcc (u l₀) (u l), (l, t) ∈ W ∧ (l₀, t) ∈ W) :
    HasDerivAt (fun l ↦ ∫ t in u l₀..u l, G (l, t)) (G (l₀, u l₀) * u') l₀ := by
  have hG0_at : ContinuousAt (fun t ↦ G (l₀, t)) (u l₀) :=
    (hG.continuousAt (hW.mem_nhds hmem)).comp (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW.mem_nhds hmem))
  have hc : ContinuousOn (fun t ↦ G (l₀, t)) (Metric.ball (u l₀) δ) :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ hδ ht
  have hprim := intervalIntegral.integral_hasDerivAt_right (a := u l₀) (b := u l₀)
    IntervalIntegrable.refl
    (hc.stronglyMeasurableAtFilter Metric.isOpen_ball (u l₀) (Metric.mem_ball_self hδ_pos)) hG0_at
  have hsum := (hprim.comp l₀ hu).add (hasDerivAt_intervalIntegral_right_diff hW hG hu hmem)
  rw [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (hsub.mono fun l hl ↦ ?_)
  have h1 : IntervalIntegrable (fun t ↦ G (l₀, t)) volume (u l₀) (u l) :=
    (hG.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ (hl t ht).2).intervalIntegrable
  have h2 : IntervalIntegrable (fun t ↦ G (l, t)) volume (u l₀) (u l) :=
    (hG.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ (hl t ht).1).intervalIntegrable
  dsimp only [Pi.add_apply, Function.comp_apply]
  rw [← intervalIntegral.integral_add h1 (h2.sub h1)]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- Bounded-domain $C^1$-chord-endpoint Leibniz divergence theorem: if a chord
$t \mapsto l \omega + t \omega^\perp$ has differentiable endpoints $t_a, t_b$ at $l_0$ with
$t_a(l_0) < t_b(l_0)$ inside an open set $U$ where $F \in C^1(U)$, and $F$ is orthogonal to the
boundary-curve normal vectors $t_b'(l_0)\omega - \omega^\perp$ and $t_a'(l_0)\omega - \omega^\perp$
at both chord endpoints, then the $l$-derivative of the transverse chord integral equals the chord
integral of $\nabla \cdot F$. -/
theorem hasDerivAt_chordIntegral_transverse_eq_planarDiv
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {tₐ t_b : ℝ → ℝ} {l₀ tₐ' t_b' : ℝ}
    (htₐ : HasDerivAt tₐ tₐ' l₀) (ht_b : HasDerivAt t_b t_b' l₀) (hab : tₐ l₀ < t_b l₀)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F U)
    (hchord : ∀ t ∈ Set.Icc (tₐ l₀) (t_b l₀),
      l₀ • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∈ U)
    (hbry_b : ⟪F (l₀ • ω.1 + t_b l₀ • MeasureTheory.perpUnit2 ω.1),
      t_b' • ω.1 - MeasureTheory.perpUnit2 ω.1⟫_ℝ = 0)
    (hbry_a : ⟪F (l₀ • ω.1 + tₐ l₀ • MeasureTheory.perpUnit2 ω.1),
      tₐ' • ω.1 - MeasureTheory.perpUnit2 ω.1⟫_ℝ = 0) :
    HasDerivAt
      (fun l ↦ ∫ t in tₐ l..t_b l, ⟪ω.1, F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)⟫_ℝ)
      (∫ t in tₐ l₀..t_b l₀, planarDiv F (l₀ • ω.1 + t • MeasureTheory.perpUnit2 ω.1)) l₀ := by
  let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ p.1 • ω.1 + p.2 • MeasureTheory.perpUnit2 ω.1
  let W : Set (ℝ × ℝ) := Φ ⁻¹' U
  have hW : IsOpen W := hU.preimage (contDiff_lineMap ω).continuous
  let G : ℝ × ℝ → ℝ := fun p ↦ ⟪ω.1, F (Φ p)⟫_ℝ
  have hG_cd : ContDiffOn ℝ 1 G W :=
    ((innerSL ℝ ω.1).contDiff.contDiffOn.comp (hF.comp (contDiff_lineMap ω).contDiffOn
      (Set.mapsTo_preimage Φ U)) (Set.mapsTo_univ _ _))
  have hsub_W : {l₀} ×ˢ Set.Icc (tₐ l₀) (t_b l₀) ⊆ W := by
    rintro ⟨_, t⟩ ⟨rfl, ht⟩; exact hchord t ht
  obtain ⟨I, J, hIo, hJo, hl₀I, hIccJ, hIJW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW hsub_W
  have hl₀_mem : l₀ ∈ I := hl₀I (Set.mem_singleton l₀)
  obtain ⟨δₐ, hδₐ_pos, hδₐ⟩ := Metric.isOpen_iff.mp hJo (tₐ l₀) (hIccJ ⟨le_rfl, hab.le⟩)
  obtain ⟨δ_b, hδ_b_pos, hδ_b⟩ := Metric.isOpen_iff.mp hJo (t_b l₀) (hIccJ ⟨hab.le, le_rfl⟩)
  have hI_nhds : I ∈ 𝓝 l₀ := hIo.mem_nhds hl₀_mem
  have ha_nhds := htₐ.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (tₐ l₀) hδₐ_pos)
  have hb_nhds := ht_b.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (t_b l₀) hδ_b_pos)
  have hsub_end : ∀ {u : ℝ → ℝ} {δ : ℝ}, Metric.ball (u l₀) δ ⊆ J →
      (u ⁻¹' Metric.ball (u l₀) δ) ∈ 𝓝 l₀ →
      ∀ᶠ l in 𝓝 l₀, ∀ t ∈ Set.uIcc (u l₀) (u l), (l, t) ∈ W ∧ (l₀, t) ∈ W := by
    intro u δ hδ hu_nhds
    filter_upwards [hI_nhds, hu_nhds] with l hlI hu t ht
    have ht_ball : t ∈ Metric.ball (u l₀) δ := by
      have hu' : |u l - u l₀| < δ := by
        simpa [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using hu
      rw [Metric.mem_ball, Real.dist_eq]
      rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_lt.mpr ⟨by linarith [abs_lt.mp hu'], by linarith [abs_lt.mp hu']⟩
    exact ⟨hIJW ⟨hlI, hδ ht_ball⟩, hIJW ⟨hl₀_mem, hδ ht_ball⟩⟩
  have hsub_a := hsub_end hδₐ ha_nhds
  have hsub_b := hsub_end hδ_b hb_nhds
  have hfixed := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hW hG_cd (x₀ := l₀)
    (a := tₐ l₀) (b := t_b l₀) (by simpa [Set.uIcc_of_le hab.le] using hsub_W)
  have hright_b := hasDerivAt_intervalIntegral_right_var hW hG_cd.continuousOn ht_b
    (hsub_W ⟨Set.mem_singleton l₀, hab.le, le_rfl⟩) hsub_b
  have hright_a := hasDerivAt_intervalIntegral_right_var hW hG_cd.continuousOn htₐ
    (hsub_W ⟨Set.mem_singleton l₀, le_rfl, hab.le⟩) hsub_a
  have hsplit : (fun l ↦ ∫ t in tₐ l..t_b l, G (l, t)) =ᶠ[𝓝 l₀]
      fun l ↦ (∫ t in tₐ l₀..t_b l₀, G (l, t)) + (∫ t in t_b l₀..t_b l, G (l, t)) -
        ∫ t in tₐ l₀..tₐ l, G (l, t) := by
    filter_upwards [hI_nhds, hsub_a, hsub_b] with l hlI hsa hsb
    have hi_mid : IntervalIntegrable (fun t ↦ G (l, t)) volume (tₐ l₀) (t_b l₀) :=
      (hG_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ hIJW ⟨hlI, hIccJ (Set.uIcc_of_le hab.le ▸ ht)⟩).intervalIntegrable
    have hi_a : IntervalIntegrable (fun t ↦ G (l, t)) volume (tₐ l) (tₐ l₀) :=
      (hG_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ (hsa t (Set.uIcc_comm (tₐ l₀) (tₐ l) ▸ ht)).1).intervalIntegrable
    have hi_b : IntervalIntegrable (fun t ↦ G (l, t)) volume (t_b l₀) (t_b l) :=
      (hG_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ (hsb t ht).1).intervalIntegrable
    have h1 := intervalIntegral.integral_add_adjacent_intervals hi_a hi_mid
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hi_a.trans hi_mid) hi_b
    rw [← h1] at h2; rw [← h2, intervalIntegral.integral_symm (tₐ l₀) (tₐ l)]; ring
  let ψ : ℝ → ℝ := fun t ↦ ⟪MeasureTheory.perpUnit2 ω.1, F (Φ (l₀, t))⟫_ℝ
  let ψ' : ℝ → ℝ := fun t ↦
    ⟪MeasureTheory.perpUnit2 ω.1, fderiv ℝ F (Φ (l₀, t)) (MeasureTheory.perpUnit2 ω.1)⟫_ℝ
  have hmaps : Set.MapsTo (fun t : ℝ ↦ Φ (l₀, t)) (Set.uIcc (tₐ l₀) (t_b l₀)) U :=
    fun t ht ↦ hchord t (Set.uIcc_of_le hab.le ▸ ht)
  have hΦ_line_cont : Continuous (fun t : ℝ ↦ Φ (l₀, t)) :=
    (contDiff_lineMap ω).continuous.comp (continuous_const.prodMk continuous_id)
  have hψ'_cont : ContinuousOn ψ' (Set.uIcc (tₐ l₀) (t_b l₀)) :=
    (innerSL ℝ (MeasureTheory.perpUnit2 ω.1)).continuous.comp_continuousOn
      (((hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp
        hΦ_line_cont.continuousOn hmaps).clm_apply continuousOn_const)
  have hftc_perp : (∫ t in tₐ l₀..t_b l₀, ψ' t) = ψ (t_b l₀) - ψ (tₐ l₀) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_)
      hψ'_cont.intervalIntegrable
    have hmem := hmaps ht
    have hF_at := ((hF.differentiableOn one_ne_zero _ hmem).differentiableAt
      (hU.mem_nhds hmem)).hasFDerivAt
    have hline : HasDerivAt (fun r : ℝ ↦ Φ (l₀, r)) (MeasureTheory.perpUnit2 ω.1) t := by
      simpa [Φ] using ((hasDerivAt_id t).smul_const (MeasureTheory.perpUnit2 ω.1)).const_add
        (l₀ • ω.1)
    exact (innerSL ℝ (MeasureTheory.perpUnit2 ω.1)).hasFDerivAt.comp_hasDerivAt t
      (hF_at.comp_hasDerivAt t hline)
  have hmid_val : (∫ t in tₐ l₀..t_b l₀, fderiv ℝ G (l₀, t) (1, 0)) =
      (∫ t in tₐ l₀..t_b l₀, planarDiv F (Φ (l₀, t))) - (ψ (t_b l₀) - ψ (tₐ l₀)) := by
    have hpt : ∀ t ∈ Set.uIcc (tₐ l₀) (t_b l₀),
        fderiv ℝ G (l₀, t) (1, 0) = planarDiv F (Φ (l₀, t)) - ψ' t := fun t ht ↦ by
      have hmem := hmaps ht
      have hF_at := ((hF.differentiableOn one_ne_zero _ hmem).differentiableAt
        (hU.mem_nhds hmem)).hasFDerivAt
      have hΦ : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ω.1 +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (MeasureTheory.perpUnit2 ω.1)) (l₀, t) :=
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := (l₀, t))).smul_const ω.1).add
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := (l₀, t))).smul_const (MeasureTheory.perpUnit2 ω.1))
      change fderiv ℝ (((innerSL ℝ ω.1) ∘ F) ∘ Φ) (l₀, t) (1, 0) = _
      rw [(((innerSL ℝ ω.1).hasFDerivAt.comp (Φ (l₀, t)) hF_at).comp (l₀, t) hΦ).fderiv]
      simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_smul, zero_smul, add_zero,
        innerSL_apply_apply]
      rw [planarDiv_eq_inner_frame F (Φ (l₀, t)) ω, real_inner_comm ω.1,
        real_inner_comm (MeasureTheory.perpUnit2 ω.1)]
      dsimp only [ψ']; ring
    have hint_div : IntervalIntegrable (fun t ↦ planarDiv F (Φ (l₀, t))) volume (tₐ l₀) (t_b l₀) :=
      ((continuousOn_planarDiv hU hF).comp hΦ_line_cont.continuousOn hmaps).intervalIntegrable
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_sub hint_div hψ'_cont.intervalIntegrable, hftc_perp]
  have htot := ((hfixed.2.add hright_b).sub hright_a).congr_of_eventuallyEq hsplit
  have hb_eq := hbry_b; have ha_eq := hbry_a
  rw [inner_sub_right, inner_smul_right, real_inner_comm ω.1,
    real_inner_comm (MeasureTheory.perpUnit2 ω.1)] at hb_eq ha_eq
  have hsimp : (∫ t in tₐ l₀..t_b l₀, fderiv ℝ G (l₀, t) (1, 0)) + G (l₀, t_b l₀) * t_b' -
      G (l₀, tₐ l₀) * tₐ' = ∫ t in tₐ l₀..t_b l₀, planarDiv F (Φ (l₀, t)) := by
    rw [hmid_val]; dsimp only [G, ψ, Φ] at hb_eq ha_eq ⊢; linarith
  rwa [hsimp] at htot

/-- Direct substitution of $e = -\nabla u$ into the longitudinal line integral along a chord
$t \mapsto l \omega + t \omega^\perp$ on $[t_a, t_b]$:
$\int_{t_a}^{t_b} \langle -\nabla u(l \omega + t \omega^\perp), \omega^\perp \rangle\,dt =
u(x_a) - u(x_b)$ where $x_a = l \omega + t_a \omega^\perp$ and
$x_b = l \omega + t_b \omega^\perp$. -/
theorem chord_longitudinalIntegral_eq_potential_sub
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 1 u)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (l tₐ t_b : ℝ) :
    (∫ t in tₐ..t_b,
        ⟪-gradient u (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1),
          MeasureTheory.perpUnit2 ω.1⟫_ℝ) =
      u (l • ω.1 + tₐ • MeasureTheory.perpUnit2 ω.1) -
        u (l • ω.1 + t_b • MeasureTheory.perpUnit2 ω.1) := by
  let g : ℝ → ℝ := fun t ↦ -u (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)
  let g' : ℝ → ℝ := fun t ↦
    ⟪-gradient u (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1), MeasureTheory.perpUnit2 ω.1⟫_ℝ
  have hg'_cont : Continuous g' :=
    (((hu.continuous_gradient one_ne_zero).neg).comp
      (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have hg_deriv : ∀ t ∈ Set.uIcc tₐ t_b, HasDerivAt g (g' t) t := fun t _ ↦ by
    have hline : HasDerivAt (fun r : ℝ ↦ l • ω.1 + r • MeasureTheory.perpUnit2 ω.1)
        (MeasureTheory.perpUnit2 ω.1) t := by
      simpa using ((hasDerivAt_id t).smul_const (MeasureTheory.perpUnit2 ω.1)).const_add (l • ω.1)
    have hd := (((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hline).neg
    refine hd.congr_deriv ?_
    simp only [g', inner_neg_left, inner_gradient_left]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hg'_cont.intervalIntegrable _ _)]
  simp only [g]; ring

/-- Direct coordinate substitution of $e = -\nabla u$ into the transverse chord integral: under
$\hat{s}^\perp = \omega$ and $\hat{s} = (s_x, s_y) = \omega^\perp$, the integrand equals
$-(\partial_x u\, s_y - \partial_y u\, s_x) = -\partial_x u\, s_y + \partial_y u\, s_x$. -/
theorem chord_transverseIntegral_eq_coord
    (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (l tₐ t_b : ℝ) :
    (∫ t in tₐ..t_b,
        ⟪-gradient u (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1), ω.1⟫_ℝ) =
      ∫ t in tₐ..t_b,
        (-(fderiv ℝ u (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1) (EuclideanSpace.single 0 1)) *
            (MeasureTheory.perpUnit2 ω.1).ofLp 1 +
          (fderiv ℝ u (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1) (EuclideanSpace.single 1 1)) *
            (MeasureTheory.perpUnit2 ω.1).ofLp 0) :=
  intervalIntegral.integral_congr fun t _ ↦
    inner_neg_gradient_unitNormal u (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1) ω

end Papers.arxiv_2407_17918
