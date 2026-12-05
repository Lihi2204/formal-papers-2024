module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.EuclideanKorn
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Zolotarev Distance of Order 2

Formalization of the Zolotarev distance of order $2$ on finite-dimensional real inner product
spaces, second-order Taylor quadratic growth bounds, integrability under finite second moments,
symmetry, triangle inequality, and identity of indiscernibles via characteristic functions for
Thomas A. Courtade and Max Fathi, *Stability of the Poincaré--Korn inequality*
(`arXiv:2405.01441v1`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2405_01441.zolotarevDist2`: $d_{\mathrm{Zol}, 2}(\mu, \nu) \in [0, \infty]$ on
  any finite-dimensional real inner product space $E$.
- `Papers.arxiv_2405_01441.zolotarevDist2_self`,
  `Papers.arxiv_2405_01441.zolotarevDist2_symm`,
  `Papers.arxiv_2405_01441.le_zolotarevDist2_of_contDiff_two`,
  `Papers.arxiv_2405_01441.zolotarevDist2_le_iff`,
  `Papers.arxiv_2405_01441.zolotarevDist2_le_of_forall`.
- `Papers.arxiv_2405_01441.abs_sub_le_half_norm_sq_of_contDiff_two_eucHsSq_le`,
  `Papers.arxiv_2405_01441.abs_le_quadratic_of_contDiff_two_eucHsSq_le`,
  `Papers.arxiv_2405_01441.integrable_of_contDiff_two_eucHsSq_le`,
  `Papers.arxiv_2405_01441.zolotarevDist2_eq_iSup_of_memLp_two`,
  `Papers.arxiv_2405_01441.zolotarevDist2_triangle`.
- `Papers.arxiv_2405_01441.zolotarevDist2_eq_zero_iff`,
  `Papers.arxiv_2405_01441.zolotarevDist2_pos_iff`: identity of indiscernibles on Borel
  probability measures via characteristic functions.

## Source correspondence

- `main.tex`, Definition 3 (`lines 153--159`), Hilbert--Schmidt
  derivative norm convention (`line 466`), and supremum bound (`lines 565--575`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Gradient

private lemma integrable_norm_sq_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} (hμ : MemLp (id : E → E) 2 μ) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hμ.aestronglyMeasurable).mp hμ

section ZolotarevCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma contDiff_one_gradient_of_contDiff_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) :=
  ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
    (hf.fderiv_right (m := 1) (by decide))

private lemma gradient_neg_of_contDiff_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    gradient (-f) = -gradient f := by
  have hd : Differentiable ℝ f := hf.differentiable (by decide)
  refine gradient_eq fun y ↦ ?_
  rw [hasGradientAt_iff_hasFDerivAt, Pi.neg_apply, map_neg]
  exact (hd y).hasGradientAt.hasFDerivAt.neg

private lemma fderiv_gradient_neg {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    fderiv ℝ (gradient (-f)) x = -fderiv ℝ (gradient f) x := by
  have hgrad_diff : Differentiable ℝ (gradient f) :=
    (contDiff_one_gradient_of_contDiff_two hf).differentiable one_ne_zero
  rw [gradient_neg_of_contDiff_two hf]
  exact ((hgrad_diff x).hasFDerivAt.neg).fderiv

private lemma upper_taylor_bound_of_contDiff_two {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) x) ≤ 1) (x : E) :
    f x - f 0 - ⟪gradient f 0, x⟫ ≤ (1 / 2) * ‖x‖ ^ 2 := by
  have hgrad_diff : Differentiable ℝ (gradient f) :=
    (contDiff_one_gradient_of_contDiff_two hf).differentiable one_ne_zero
  have hop (z : E) : ‖fderiv ℝ (gradient f) z‖ ≤ 1 := by
    have hsq : ‖fderiv ℝ (gradient f) z‖ ^ 2 ≤ 1 :=
      (TauCeti.PDE.opNorm_sq_le_eucHsSq _).trans (hH z)
    nlinarith [norm_nonneg (fderiv ℝ (gradient f) z)]
  have hlip (z : E) : ‖gradient f z - gradient f 0‖ ≤ ‖z‖ := by
    simpa using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hgrad_diff y) (fun y _ ↦ hop y) (mem_univ (0 : E)) (mem_univ z)
  let φ : ℝ → ℝ := fun t ↦ f (t • x) - f 0 - t * ⟪gradient f 0, x⟫ - (1 / 2) * ‖x‖ ^ 2 * t ^ 2
  have hd_f : Differentiable ℝ f := hf.differentiable (by decide)
  have hderiv (t : ℝ) :
      HasDerivAt φ (⟪gradient f (t • x) - gradient f 0, x⟫ - ‖x‖ ^ 2 * t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ f (s • x)) ⟪gradient f (t • x), x⟫ t := by
      have h := (hd_f (t • x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
      simpa [inner_gradient_left] using! h
    have h2 : HasDerivAt (fun _ : ℝ ↦ f 0) 0 t := hasDerivAt_const t (f 0)
    have h3 : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient f 0, x⟫) (1 * ⟪gradient f 0, x⟫) t :=
      (hasDerivAt_id t).mul_const ⟪gradient f 0, x⟫
    have h4 : HasDerivAt (fun s : ℝ ↦ (1 / 2) * ‖x‖ ^ 2 * s ^ 2)
        ((1 / 2) * ‖x‖ ^ 2 * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul ((1 / 2) * ‖x‖ ^ 2)
    have hval : ⟪gradient f (t • x) - gradient f 0, x⟫ - ‖x‖ ^ 2 * t =
        ⟪gradient f (t • x), x⟫ - 0 - 1 * ⟪gradient f 0, x⟫ -
          (1 / 2) * ‖x‖ ^ 2 * (2 * t ^ (2 - 1)) := by
      rw [inner_sub_left]
      ring
    rw [hval]
    exact ((h1.sub h2).sub h3).sub h4
  have hdiff_φ : Differentiable ℝ φ := fun t ↦ (hderiv t).differentiableAt
  have hant : AntitoneOn φ (Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hdiff_φ.continuous.continuousOn
      hdiff_φ.differentiableOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    have ht0 : 0 ≤ t := le_of_lt ht
    have hcs : ⟪gradient f (t • x) - gradient f 0, x⟫ ≤ ‖x‖ ^ 2 * t :=
      calc ⟪gradient f (t • x) - gradient f 0, x⟫
          ≤ |⟪gradient f (t • x) - gradient f 0, x⟫| := le_abs_self _
        _ ≤ ‖gradient f (t • x) - gradient f 0‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖t • x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (hlip (t • x)) (norm_nonneg x)
        _ = ‖x‖ ^ 2 * t := by
            rw [norm_smul, Real.norm_of_nonneg ht0]
            ring
    linarith
  have h10 : φ 1 ≤ φ 0 :=
    hant (show (0 : ℝ) ∈ Ici 0 from le_rfl) (by norm_num : (1 : ℝ) ∈ Ici 0) zero_le_one
  dsimp [φ] at h10
  simp only [one_smul, zero_smul, one_mul, zero_mul, one_pow] at h10
  linarith

/-- Sharp second-order Taylor remainder bound: if $f \in C^2(E, \mathbb{R})$ satisfies
$\|\nabla^2 f(x)\|_{\mathrm{HS}}^2 \le 1$ everywhere, then
$|f(x) - f(0) - \langle \nabla f(0), x\rangle| \le \frac{1}{2}\|x\|^2$ for all $x \in E$. -/
theorem abs_sub_le_half_norm_sq_of_contDiff_two_eucHsSq_le {f : E → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hH : ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) x) ≤ 1) (x : E) :
    |f x - f 0 - ⟪gradient f 0, x⟫| ≤ (1 / 2) * ‖x‖ ^ 2 := by
  rw [abs_le]
  refine ⟨?_, upper_taylor_bound_of_contDiff_two hf hH x⟩
  have hH_neg : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient (-f)) y) ≤ 1 := fun y ↦ by
    rw [fderiv_gradient_neg hf y, TauCeti.PDE.hsNormSq_neg]
    exact hH y
  have hgrad_neg0 : gradient (-f) 0 = -gradient f 0 :=
    congrFun (gradient_neg_of_contDiff_two hf) 0
  have hneg := upper_taylor_bound_of_contDiff_two (f := -f) hf.neg hH_neg x
  rw [hgrad_neg0, inner_neg_left] at hneg
  dsimp at hneg
  linarith

/-- Pointwise quadratic growth bound for $f \in C^2(E, \mathbb{R})$ with
$\|\nabla^2 f(x)\|_{\mathrm{HS}}^2 \le 1$:
$|f(x)| \le |f(0)| + \|\nabla f(0)\|\,\|x\| + \frac{1}{2}\|x\|^2$. -/
theorem abs_le_quadratic_of_contDiff_two_eucHsSq_le {f : E → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hH : ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) x) ≤ 1) (x : E) :
    |f x| ≤ |f 0| + ‖gradient f 0‖ * ‖x‖ + (1 / 2) * ‖x‖ ^ 2 := by
  have htay := abs_sub_le_half_norm_sq_of_contDiff_two_eucHsSq_le hf hH x
  have hcs : |⟪gradient f 0, x⟫| ≤ ‖gradient f 0‖ * ‖x‖ := abs_real_inner_le_norm _ _
  have hdecomp : f x = (f 0 + ⟪gradient f 0, x⟫) + (f x - f 0 - ⟪gradient f 0, x⟫) := by ring
  have h1 : |f x| ≤ |f 0 + ⟪gradient f 0, x⟫| + |f x - f 0 - ⟪gradient f 0, x⟫| := by
    conv_lhs => rw [hdecomp]
    exact abs_add_le _ _
  have h2 : |f 0 + ⟪gradient f 0, x⟫| ≤ |f 0| + |⟪gradient f 0, x⟫| := abs_add_le _ _
  linarith

private lemma contDiff_and_hessian_ridge {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (t : E) :
    ContDiff ℝ 2 (fun x : E ↦ g ⟪t, x⟫) ∧
      ∀ x : E, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient (fun y : E ↦ g ⟪t, y⟫)) x) =
        (deriv (deriv g) ⟪t, x⟫ * ‖t‖ ^ 2) ^ 2 := by
  have hcd : ContDiff ℝ 2 (fun x : E ↦ g ⟪t, x⟫) :=
    hg.comp (innerSL ℝ t).contDiff
  refine ⟨hcd, fun x ↦ ?_⟩
  have hg1 : ContDiff ℝ 1 (deriv g) := (hg : ContDiff ℝ (1 + 1) g).deriv'
  have hgrad_eq : gradient (fun y : E ↦ g ⟪t, y⟫) = fun y ↦ deriv g ⟪t, y⟫ • t := by
    refine gradient_eq fun y ↦ ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd_g : HasDerivAt g (deriv g ⟪t, y⟫) ⟪t, y⟫ :=
      (hg.differentiable (by decide) ⟪t, y⟫).hasDerivAt
    have hclm : InnerProductSpace.toDual ℝ E (deriv g ⟪t, y⟫ • t) =
        deriv g ⟪t, y⟫ • innerSL ℝ t := by
      ext z
      simp
    rw [hclm]
    exact hd_g.comp_hasFDerivAt y (innerSL ℝ t).hasFDerivAt
  have hfderiv_grad :
      fderiv ℝ (gradient (fun y : E ↦ g ⟪t, y⟫)) x =
        deriv (deriv g) ⟪t, x⟫ • ((innerSL ℝ t).smulRight t) := by
    rw [hgrad_eq]
    have hd_dg : HasDerivAt (deriv g) (deriv (deriv g) ⟪t, x⟫) ⟪t, x⟫ :=
      (hg1.differentiable one_ne_zero ⟪t, x⟫).hasDerivAt
    have hfd1 : HasFDerivAt (fun y : E ↦ deriv g ⟪t, y⟫)
        (deriv (deriv g) ⟪t, x⟫ • innerSL ℝ t) x :=
      hd_dg.comp_hasFDerivAt x (innerSL ℝ t).hasFDerivAt
    have hfd2 : HasFDerivAt (fun y : E ↦ deriv g ⟪t, y⟫ • t)
        ((deriv (deriv g) ⟪t, x⟫ • innerSL ℝ t).smulRight t) x :=
      hfd1.smul_const t
    rw [hfd2.fderiv]
    ext z
    simp [mul_smul]
  rw [hfderiv_grad, TauCeti.PDE.hsNormSq_smul, TauCeti.PDE.hsNormSq_smulRight_innerSL]
  ring

end ZolotarevCalculus

section ZolotarevMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The **Zolotarev distance of order $2$** between two measures $\mu, \nu$ on a
finite-dimensional real inner product space $E$:
$$d_{\mathrm{Zol}, 2}(\mu, \nu) = \sup \left\{ \int f\,d\mu - \int f\,d\nu \;\middle|\;
f \in C^2(E, \mathbb{R}),\; \sup_{x \in E} \|\nabla^2 f(x)\|_{\mathrm{HS}} \le 1,\;
f \in L^1(\mu) \cap L^1(\nu) \right\}$$
valued in $[0, \infty]$. -/
def zolotarevDist2 (μ ν : Measure E) : ℝ≥0∞ :=
  ⨆ (f : E → ℝ) (_ : ContDiff ℝ 2 f)
    (_ : ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) x) ≤ 1)
    (_ : Integrable f μ) (_ : Integrable f ν),
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν)

/-- Definitional unfolding of `zolotarevDist2`. -/
theorem zolotarevDist2_def (μ ν : Measure E) :
    zolotarevDist2 μ ν =
      ⨆ (f : E → ℝ) (_ : ContDiff ℝ 2 f)
        (_ : ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) x) ≤ 1)
        (_ : Integrable f μ) (_ : Integrable f ν),
        ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by rfl

@[simp]
theorem zolotarevDist2_self (μ : Measure E) : zolotarevDist2 μ μ = 0 := by
  simp [zolotarevDist2_def]

/-- Pointwise test-function lower bound for `zolotarevDist2`. -/
theorem le_zolotarevDist2_of_contDiff_two {μ ν : Measure E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hH : ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) x) ≤ 1)
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) ≤ zolotarevDist2 μ ν :=
  le_iSup_of_le f <| le_iSup_of_le hf <| le_iSup_of_le hH <|
    le_iSup_of_le hμ <| le_iSup_of_le hν le_rfl

/-- Characterization of upper bounds on `zolotarevDist2 μ ν`. -/
theorem zolotarevDist2_le_iff {μ ν : Measure E} {B : ℝ≥0∞} :
    zolotarevDist2 μ ν ≤ B ↔
      ∀ (f : E → ℝ), ContDiff ℝ 2 f →
        (∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) x) ≤ 1) →
        Integrable f μ → Integrable f ν →
        ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) ≤ B := by
  simp [zolotarevDist2_def]

/-- Bounding `zolotarevDist2 μ ν` by a real constant via arbitrary admissible $C^2$ test
functions. -/
theorem zolotarevDist2_le_of_forall {μ ν : Measure E} {B : ℝ}
    (h : ∀ (f : E → ℝ), ContDiff ℝ 2 f →
      (∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) x) ≤ 1) →
      Integrable f μ → Integrable f ν →
      ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ B) :
    zolotarevDist2 μ ν ≤ ENNReal.ofReal B :=
  zolotarevDist2_le_iff.mpr fun f hf hH hμ hν ↦ ENNReal.ofReal_le_ofReal (h f hf hH hμ hν)

/-- Symmetry of the Zolotarev distance of order $2$:
$d_{\mathrm{Zol}, 2}(\mu, \nu) = d_{\mathrm{Zol}, 2}(\nu, \mu)$. -/
theorem zolotarevDist2_symm (μ ν : Measure E) :
    zolotarevDist2 μ ν = zolotarevDist2 ν μ := by
  have hle (μ₁ μ₂ : Measure E) : zolotarevDist2 μ₁ μ₂ ≤ zolotarevDist2 μ₂ μ₁ := by
    refine zolotarevDist2_le_iff.mpr fun f hf hH h₁ h₂ ↦ ?_
    have hH' : ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient (-f)) x) ≤ 1 := fun x ↦ by
      rw [fderiv_gradient_neg hf x, TauCeti.PDE.hsNormSq_neg]
      exact hH x
    have hval : ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ = ∫ x, (-f) x ∂μ₂ - ∫ x, (-f) x ∂μ₁ := by
      simp only [Pi.neg_apply, integral_neg]
      ring
    rw [hval]
    exact le_zolotarevDist2_of_contDiff_two hf.neg hH' h₂.neg h₁.neg
  exact le_antisymm (hle μ ν) (hle ν μ)

/-- Every $f \in C^2(E, \mathbb{R})$ with uniformly bounded Hessian Hilbert--Schmidt norm is
automatically integrable under any finite measure with finite second moment (`MemLp id 2 μ`). -/
theorem integrable_of_contDiff_two_eucHsSq_le [OpensMeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] (hμ : MemLp (id : E → E) 2 μ) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hH : ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) x) ≤ 1) :
    Integrable f μ := by
  have h1 : Integrable (fun x : E ↦ ‖x‖) μ := (hμ.integrable one_le_two).norm
  have h2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := integrable_norm_sq_of_memLp_two hμ
  have hdom : Integrable
      (fun x : E ↦ |f 0| + ‖gradient f 0‖ * ‖x‖ + (1 / 2) * ‖x‖ ^ 2) μ :=
    ((integrable_const |f 0|).add (h1.const_mul ‖gradient f 0‖)).add (h2.const_mul (1 / 2))
  refine hdom.mono' hf.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_le_quadratic_of_contDiff_two_eucHsSq_le hf hH x

/-- For finite measures $\mu, \nu$ with finite second moments (`MemLp id 2`), the integrability
guards in `zolotarevDist2` are redundant and `zolotarevDist2 μ ν` equals the unconstrained $C^2$
supremum over $f \in C^2(E, \mathbb{R})$ with $\|\nabla^2 f(x)\|_{\mathrm{HS}}^2 \le 1$. -/
theorem zolotarevDist2_eq_iSup_of_memLp_two [OpensMeasurableSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν) :
    zolotarevDist2 μ ν =
      ⨆ (f : E → ℝ) (_ : ContDiff ℝ 2 f)
        (_ : ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) x) ≤ 1),
        ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
  apply le_antisymm
  · refine zolotarevDist2_le_iff.mpr fun f hf hH _ _ ↦ ?_
    exact le_iSup_of_le f <| le_iSup_of_le hf <| le_iSup_of_le hH le_rfl
  · refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hH ↦ ?_
    exact le_zolotarevDist2_of_contDiff_two hf hH
      (integrable_of_contDiff_two_eucHsSq_le hμ hf hH)
      (integrable_of_contDiff_two_eucHsSq_le hν hf hH)

/-- Triangle inequality for `zolotarevDist2` across any intermediate finite measure $\rho$ with
finite second moment (`MemLp id 2 ρ`). -/
theorem zolotarevDist2_triangle [OpensMeasurableSpace E] (μ : Measure E) {ρ : Measure E}
    (ν : Measure E) [IsFiniteMeasure ρ] (hρ : MemLp (id : E → E) 2 ρ) :
    zolotarevDist2 μ ν ≤ zolotarevDist2 μ ρ + zolotarevDist2 ρ ν := by
  refine zolotarevDist2_le_iff.mpr fun f hf hH hμ hν ↦ ?_
  have hfρ : Integrable f ρ := integrable_of_contDiff_two_eucHsSq_le hρ hf hH
  have hsplit : ∫ x, f x ∂μ - ∫ x, f x ∂ν =
      (∫ x, f x ∂μ - ∫ x, f x ∂ρ) + (∫ x, f x ∂ρ - ∫ x, f x ∂ν) := by ring
  rw [hsplit]
  exact ENNReal.ofReal_add_le.trans
    (add_le_add (le_zolotarevDist2_of_contDiff_two hf hH hμ hfρ)
      (le_zolotarevDist2_of_contDiff_two hf hH hfρ hν))

private lemma integral_eq_of_zolotarevDist2_eq_zero {μ ν : Measure E}
    (hz : zolotarevDist2 μ ν = 0) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) x) ≤ 1)
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    ∫ x, f x ∂μ = ∫ x, f x ∂ν := by
  have h1 : ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) ≤ 0 := by
    rw [← hz]
    exact le_zolotarevDist2_of_contDiff_two hf hH hμ hν
  have hz' : zolotarevDist2 ν μ = 0 := by rw [zolotarevDist2_symm, hz]
  have h2 : ENNReal.ofReal (∫ x, f x ∂ν - ∫ x, f x ∂μ) ≤ 0 := by
    rw [← hz']
    exact le_zolotarevDist2_of_contDiff_two hf hH hν hμ
  have hr1 : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ 0 := ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp h1)
  have hr2 : ∫ x, f x ∂ν - ∫ x, f x ∂μ ≤ 0 := ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp h2)
  linarith

private lemma ridge_integral_eq_of_zolotarevDist2_eq_zero [OpensMeasurableSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hz : zolotarevDist2 μ ν = 0) {t : E} (ht : t ≠ 0) {h : ℝ → ℝ}
    (hh_cd : ContDiff ℝ 2 h) (hh_bd : ∀ s, |h s| ≤ 1)
    (hh_d2 : ∀ s, deriv (deriv h) s = -h s) :
    ∫ x, h ⟪x, t⟫ ∂μ = ∫ x, h ⟪x, t⟫ ∂ν := by
  have htnz : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  let c : ℝ := ‖t‖⁻¹ ^ 2
  have hcancel : c * ‖t‖ ^ 2 = 1 := by
    dsimp [c]
    field_simp [htnz]
  let g : ℝ → ℝ := fun s ↦ c * h s
  have hg_cd : ContDiff ℝ 2 g := contDiff_const.mul hh_cd
  have hg_d1 : deriv g = fun s ↦ c * deriv h s := by
    ext s
    exact (((hh_cd.differentiable (by decide) s).hasDerivAt).const_mul c).deriv
  have hg_d2 (s : ℝ) : deriv (deriv g) s = -(c * h s) := by
    have hh1 : ContDiff ℝ 1 (deriv h) := (hh_cd : ContDiff ℝ (1 + 1) h).deriv'
    rw [hg_d1, (((hh1.differentiable one_ne_zero s).hasDerivAt).const_mul c).deriv, hh_d2 s]
    ring
  obtain ⟨hf_cd, hf_hs⟩ := contDiff_and_hessian_ridge hg_cd t
  have hf_H (x : E) :
      TauCeti.PDE.eucHsSq (fderiv ℝ (gradient (fun y : E ↦ g ⟪t, y⟫)) x) ≤ 1 := by
    rw [hf_hs x, hg_d2]
    have hsq_le : h ⟪t, x⟫ ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hh_bd ⟪t, x⟫) 2
    calc (-(c * h ⟪t, x⟫) * ‖t‖ ^ 2) ^ 2
        = ((c * ‖t‖ ^ 2) * h ⟪t, x⟫) ^ 2 := by ring
      _ = h ⟪t, x⟫ ^ 2 := by rw [hcancel, one_mul]
      _ ≤ 1 := hsq_le
  have hf_int (ρ : Measure E) [IsFiniteMeasure ρ] :
      Integrable (fun x : E ↦ g ⟪t, x⟫) ρ :=
    Integrable.of_bound hf_cd.continuous.aestronglyMeasurable c (ae_of_all _ fun x ↦ by
      dsimp [g]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c)]
      exact mul_le_of_le_one_right (by positivity) (hh_bd _))
  have hscaled := integral_eq_of_zolotarevDist2_eq_zero hz hf_cd hf_H (hf_int μ) (hf_int ν)
  dsimp [g] at hscaled
  rw [integral_const_mul, integral_const_mul] at hscaled
  have hmul : ‖t‖ ^ 2 * c = 1 := by rw [mul_comm, hcancel]
  have heq : ∫ x, h ⟪t, x⟫ ∂μ = ∫ x, h ⟪t, x⟫ ∂ν := by
    have hcongr := congrArg (‖t‖ ^ 2 * ·) hscaled
    rwa [← mul_assoc, ← mul_assoc, hmul, one_mul, one_mul] at hcongr
  simpa only [real_inner_comm t] using heq

/-- **Identity of indiscernibles for `zolotarevDist2`**: for Borel probability measures $\mu, \nu$
on a finite-dimensional real inner product space $E$, $d_{\mathrm{Zol}, 2}(\mu, \nu) = 0$ if and
only if $\mu = \nu$. -/
theorem zolotarevDist2_eq_zero_iff [BorelSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    zolotarevDist2 μ ν = 0 ↔ μ = ν := by
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ zolotarevDist2_self μ⟩
  apply Measure.ext_of_charFun
  ext t
  by_cases ht : t = 0
  · subst ht
    simp
  · have hcos_d1 : deriv Real.cos = fun s ↦ -Real.sin s := by
      ext s; exact (Real.hasDerivAt_cos s).deriv
    have hcos_d2 (s : ℝ) : deriv (deriv Real.cos) s = -Real.cos s := by
      rw [hcos_d1]; exact (Real.hasDerivAt_sin s).neg.deriv
    have hsin_d1 : deriv Real.sin = Real.cos := by
      ext s; exact (Real.hasDerivAt_sin s).deriv
    have hsin_d2 (s : ℝ) : deriv (deriv Real.sin) s = -Real.sin s := by
      rw [hsin_d1]; exact (Real.hasDerivAt_cos s).deriv
    have hcos := ridge_integral_eq_of_zolotarevDist2_eq_zero hz ht Real.contDiff_cos
      Real.abs_cos_le_one hcos_d2
    have hsin := ridge_integral_eq_of_zolotarevDist2_eq_zero hz ht Real.contDiff_sin
      Real.abs_sin_le_one hsin_d2
    have hchar (ρ : Measure E) [IsProbabilityMeasure ρ] :
        charFun ρ t = ↑(∫ x, Real.cos ⟪x, t⟫ ∂ρ) + ↑(∫ x, Real.sin ⟪x, t⟫ ∂ρ) * Complex.I := by
      have hc_int : Integrable (fun x : E ↦ (Real.cos ⟪x, t⟫ : ℂ)) ρ :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      have hs_int : Integrable (fun x : E ↦ (Real.sin ⟪x, t⟫ : ℂ) * Complex.I) ρ :=
        (Integrable.of_bound (f := fun x : E ↦ (Real.sin ⟪x, t⟫ : ℂ)) (by fun_prop) 1
          (ae_of_all _ fun x ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).mul_const
          Complex.I
      rw [charFun_apply]
      have heuler : (fun x : E ↦ Complex.exp (↑⟪x, t⟫ * Complex.I)) =
          fun x ↦ (Real.cos ⟪x, t⟫ : ℂ) + (Real.sin ⟪x, t⟫ : ℂ) * Complex.I := by
        ext x
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [heuler, integral_add hc_int hs_int, integral_mul_const,
        integral_complex_ofReal, integral_complex_ofReal]
    rw [hchar μ, hchar ν, hcos, hsin]

/-- Positivity characterization of `zolotarevDist2` on Borel probability measures:
$0 < d_{\mathrm{Zol}, 2}(\mu, \nu) \iff \mu \neq \nu$. -/
theorem zolotarevDist2_pos_iff [BorelSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 < zolotarevDist2 μ ν ↔ μ ≠ ν :=
  pos_iff_ne_zero.trans zolotarevDist2_eq_zero_iff.not

end ZolotarevMeasure

end Papers.arxiv_2405_01441
