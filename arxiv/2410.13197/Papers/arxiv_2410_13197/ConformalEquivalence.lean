module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Kaptsov, "Representation of Linear
   Waves in Inhomogeneous Media", arXiv:2410.13197 (v1), https://arxiv.org/abs/2410.13197v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13197/README.md.
-/

public import Papers.arxiv_2410_13197.Defs
public import PaperLib.Analysis.Harmonic.KelvinTransform
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Euclidean.Inversion

/-!
# Two- and Three-Dimensional Conformal Equivalence of Acoustic Wave Equations

Formalization of the two- and three-dimensional conformal equivalence theory in Section 4 of
O. V. Kaptsov, *Representation of Linear Waves in Inhomogeneous Media* (`arXiv:2410.13197v1`,
lines 368–464), using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_13197.laplacian_complex_eq_partials`,
  `Papers.arxiv_2410_13197.IsPlaneConformalHarmonicPairAt`,
  `Papers.arxiv_2410_13197.laplacian_comp_plane`,
  `Papers.arxiv_2410_13197.laplacian_comp_of_eqfg`,
  `Papers.arxiv_2410_13197.wave2D_pullback_of_eqfg`,
  `Papers.arxiv_2410_13197.wave2D_equiv_of_conformalDiffeo`: planar Laplacian bridge, chain
  rule, and bidirectional wave pullback
  (`\label{u2D}`–`\label{trans}`).
* `Papers.arxiv_2410_13197.SatisfiesCRAt`,
  `Papers.arxiv_2410_13197.eqfg_nondeg_iff_CR_and_iff_conformalAt`,
  `Papers.arxiv_2410_13197.harmonicAt_re_im_of_satisfiesCRAt_nhds`,
  `Papers.arxiv_2410_13197.not_line397_printed_CR`,
  `contDiffAt_localInverse_conformalAt`: repaired Cauchy–Riemann system, automatic harmonicity,
  line 397 counterexample, and conformal local inverses.
* `Papers.arxiv_2410_13197.circleInversion`,
  `Papers.arxiv_2410_13197.wave2D_circleInversion_iff`,
  `Papers.arxiv_2410_13197.exists_nonconst_wave2D_circleInversion`,
  `Papers.arxiv_2410_13197.wave2D_exp_of_vx`,
  `Papers.arxiv_2410_13197.wave2D_vx_of_exp_slitPlane`,
  `exists_nonconst_wave2D_exp_slitPlane`: circle inversion and complex exponential wave
  equivalences and
  explicit witnesses.
* `Papers.arxiv_2410_13197.wave3D_kelvinTransform_iff`,
  `Papers.arxiv_2410_13197.not_wave3D_printed_div_norm`,
  `exists_nonconst_wave3D_kelvinTransform`: 3D Kelvin wave equivalence, line 454 counterexample,
  and explicit non-constant wave witness.

## Source correspondence

* `main.tex`, Section 4, lines 368–464: `\label{u2D}`, `\label{3Dwave}` (`arXiv:2410.13197v1`).

## Formalization Notes

* Line 397 prints $f_x^2 = \pm g_y, f_y = \mp g_x$ instead of
  $f_x = \pm g_y, f_y = \mp g_x$ (`not_line397_printed_CR`; repaired in `SatisfiesCRAt`).
* Line 454 writes $v = u / r$ (`v(t, x_1) = \|x_1\| u(t, x_1 / \|x_1\|^2)`) instead of the Kelvin
  transform $\|x_1\|^{-1} u(t, x_1 / \|x_1\|^2)$ (`not_wave3D_printed_div_norm`; repaired in
  `wave3D_kelvinTransform_iff`).
-/

public section

namespace Papers.arxiv_2410_13197

open Complex EuclideanGeometry Filter InnerProductSpace Laplacian Metric Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### 1. Two-Dimensional Wave Operator, Planar Chain Rule, and Conformal Pullback -/

section PlaneWavePullback

/-- Coordinate bridge between directional Fréchet derivatives on $\mathbb{C}$ and classical
$(x, y)$ partial derivatives of $(x, y) \mapsto w(x + i y)$ along the real and imaginary axes. -/
theorem deriv_plane_coords {w : ℂ → ℝ} {x y : ℝ}
    (hw : DifferentiableAt ℝ w ((x : ℂ) + I * (y : ℂ))) :
    deriv (fun s : ℝ ↦ w ((s : ℂ) + I * (y : ℂ))) x =
        fderiv ℝ w ((x : ℂ) + I * (y : ℂ)) 1 ∧
      deriv (fun s : ℝ ↦ w ((x : ℂ) + I * (s : ℂ))) y =
        fderiv ℝ w ((x : ℂ) + I * (y : ℂ)) I := by
  have hx : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + I * (y : ℂ)) 1 x := by
    simpa using (ofRealCLM.hasDerivAt (x := x)).add_const (I * (y : ℂ))
  have hy : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + I * (s : ℂ)) I y := by
    simpa using ((ofRealCLM.hasDerivAt (x := y)).const_mul I).const_add (x : ℂ)
  exact ⟨(hw.hasFDerivAt.comp_hasDerivAt x hx).deriv,
    (hw.hasFDerivAt.comp_hasDerivAt y hy).deriv⟩

/-- Coordinate bridge identifying the canonical Euclidean Laplacian $\Delta w(x + i y)$ on
$\mathbb{C}$ with the classical sum of second partial derivatives $w_{xx} + w_{yy}$ expressed via
`spaceDeriv2`. -/
theorem laplacian_complex_eq_partials {w : ℂ → ℝ} {x y : ℝ}
    (hw : ContDiffAt ℝ 2 w ((x : ℂ) + I * (y : ℂ))) :
    Δ w ((x : ℂ) + I * (y : ℂ)) =
      spaceDeriv2 (fun y' x' ↦ w ((x' : ℂ) + I * (y' : ℂ))) y x +
        spaceDeriv2 (fun x' y' ↦ w ((x' : ℂ) + I * (y' : ℂ))) x y := by
  set z : ℂ := (x : ℂ) + I * (y : ℂ)
  have hw' : DifferentiableAt ℝ (fderiv ℝ w) z :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hnhd : ∀ᶠ ζ in 𝓝 z, DifferentiableAt ℝ w ζ :=
    (hw.eventually (by simp)).mono fun _ hζ ↦ hζ.differentiableAt (by norm_num)
  have hcont_x : ContinuousAt (fun s : ℝ ↦ (s : ℂ) + I * (y : ℂ)) x :=
    continuous_ofReal.continuousAt.add continuousAt_const
  have hcont_y : ContinuousAt (fun s : ℝ ↦ (x : ℂ) + I * (s : ℂ)) y :=
    continuousAt_const.add (continuousAt_const.mul continuous_ofReal.continuousAt)
  have heq_x : deriv (fun s : ℝ ↦ w ((s : ℂ) + I * (y : ℂ))) =ᶠ[𝓝 x]
      fun s : ℝ ↦ fderiv ℝ w ((s : ℂ) + I * (y : ℂ)) 1 :=
    (hcont_x.eventually hnhd).mono fun _ hs ↦ (deriv_plane_coords hs).1
  have heq_y : deriv (fun s : ℝ ↦ w ((x : ℂ) + I * (s : ℂ))) =ᶠ[𝓝 y]
      fun s : ℝ ↦ fderiv ℝ w ((x : ℂ) + I * (s : ℂ)) I :=
    (hcont_y.eventually hnhd).mono fun _ hs ↦ (deriv_plane_coords hs).2
  have hdx : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + I * (y : ℂ)) 1 x := by
    simpa using (ofRealCLM.hasDerivAt (x := x)).add_const (I * (y : ℂ))
  have hdy : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + I * (s : ℂ)) I y := by
    simpa using ((ofRealCLM.hasDerivAt (x := y)).const_mul I).const_add (x : ℂ)
  have h1_eq : deriv (fun s : ℝ ↦ fderiv ℝ w ((s : ℂ) + I * (y : ℂ)) 1) x =
      fderiv ℝ (fun ζ ↦ fderiv ℝ w ζ 1) z 1 := by
    simpa [Function.comp_def] using
      ((hw'.clm_apply (differentiableAt_const 1)).hasFDerivAt.comp_hasDerivAt x hdx).deriv
  have hI_eq : deriv (fun s : ℝ ↦ fderiv ℝ w ((x : ℂ) + I * (s : ℂ)) I) y =
      fderiv ℝ (fun ζ ↦ fderiv ℝ w ζ I) z I := by
    simpa [Function.comp_def] using
      ((hw'.clm_apply (differentiableAt_const I)).hasFDerivAt.comp_hasDerivAt y hdy).deriv
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hw',
    spaceDeriv2_apply, spaceDeriv2_apply, heq_x.deriv_eq, heq_y.deriv_eq, h1_eq, hI_eq]

/-- Pointwise conformal-harmonic condition for a planar map
$\Phi = (f, g) : \mathbb{C} \to \mathbb{C}$ at $z \in \mathbb{C}$, where
$f = \mathrm{Re} \circ \Phi$ and $g = \mathrm{Im} \circ \Phi$:
$f_x^2 + f_y^2 = g_x^2 + g_y^2$, $f_x g_x + f_y g_y = 0$, $\Delta f(z) = 0$, and
$\Delta g(z) = 0$. -/
def IsPlaneConformalHarmonicPairAt (Φ : ℂ → ℂ) (z : ℂ) : Prop :=
  let f : ℂ → ℝ := Complex.re ∘ Φ
  let g : ℂ → ℝ := Complex.im ∘ Φ
  (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z I) ^ 2 =
      (fderiv ℝ g z 1) ^ 2 + (fderiv ℝ g z I) ^ 2 ∧
    fderiv ℝ f z 1 * fderiv ℝ g z 1 + fderiv ℝ f z I * fderiv ℝ g z I = 0 ∧
    Δ f z = 0 ∧ Δ g z = 0

lemma isPlaneConformalHarmonicPairAt_def (Φ : ℂ → ℂ) (z : ℂ) :
    IsPlaneConformalHarmonicPairAt Φ z =
      ((fderiv ℝ (Complex.re ∘ Φ) z 1) ^ 2 + (fderiv ℝ (Complex.re ∘ Φ) z I) ^ 2 =
          (fderiv ℝ (Complex.im ∘ Φ) z 1) ^ 2 + (fderiv ℝ (Complex.im ∘ Φ) z I) ^ 2 ∧
        fderiv ℝ (Complex.re ∘ Φ) z 1 * fderiv ℝ (Complex.im ∘ Φ) z 1 +
          fderiv ℝ (Complex.re ∘ Φ) z I * fderiv ℝ (Complex.im ∘ Φ) z I = 0 ∧
        Δ (Complex.re ∘ Φ) z = 0 ∧ Δ (Complex.im ∘ Φ) z = 0) := by
  rfl

@[simp, grind =]
theorem isPlaneConformalHarmonicPairAt_iff {Φ : ℂ → ℂ} {z : ℂ} :
    IsPlaneConformalHarmonicPairAt Φ z ↔
      (fderiv ℝ (Complex.re ∘ Φ) z 1) ^ 2 + (fderiv ℝ (Complex.re ∘ Φ) z I) ^ 2 =
          (fderiv ℝ (Complex.im ∘ Φ) z 1) ^ 2 + (fderiv ℝ (Complex.im ∘ Φ) z I) ^ 2 ∧
        fderiv ℝ (Complex.re ∘ Φ) z 1 * fderiv ℝ (Complex.im ∘ Φ) z 1 +
          fderiv ℝ (Complex.re ∘ Φ) z I * fderiv ℝ (Complex.im ∘ Φ) z I = 0 ∧
        Δ (Complex.re ∘ Φ) z = 0 ∧ Δ (Complex.im ∘ Φ) z = 0 := by
  rfl

private lemma fderiv_complex_decomp {Φ : ℂ → ℂ} {z v : ℂ} (hΦ : DifferentiableAt ℝ Φ z) :
    fderiv ℝ Φ z v =
      (fderiv ℝ (Complex.re ∘ Φ) z v : ℝ) • (1 : ℂ) +
        (fderiv ℝ (Complex.im ∘ Φ) z v : ℝ) • I := by
  have hre : fderiv ℝ (Complex.re ∘ Φ) z v = (fderiv ℝ Φ z v).re := by
    change fderiv ℝ (reCLM ∘ Φ) z v = _
    rw [fderiv_comp z reCLM.differentiableAt hΦ]; simp
  have him : fderiv ℝ (Complex.im ∘ Φ) z v = (fderiv ℝ Φ z v).im := by
    change fderiv ℝ (imCLM ∘ Φ) z v = _
    rw [fderiv_comp z imCLM.differentiableAt hΦ]; simp
  rw [hre, him]
  apply Complex.ext <;> simp

private lemma second_dir_deriv_comp_plane {Φ : ℂ → ℂ} {w : ℂ → ℝ} {z v : ℂ}
    (hΦ : ContDiffAt ℝ 2 Φ z) (hw : ContDiffAt ℝ 2 w (Φ z)) :
    fderiv ℝ (fun ζ ↦ fderiv ℝ (w ∘ Φ) ζ v) z v =
      (fderiv ℝ (Complex.re ∘ Φ) z v) ^ 2 *
          fderiv ℝ (fun η ↦ fderiv ℝ w η 1) (Φ z) 1 +
        2 * (fderiv ℝ (Complex.re ∘ Φ) z v * fderiv ℝ (Complex.im ∘ Φ) z v) *
          fderiv ℝ (fun η ↦ fderiv ℝ w η 1) (Φ z) I +
        (fderiv ℝ (Complex.im ∘ Φ) z v) ^ 2 *
          fderiv ℝ (fun η ↦ fderiv ℝ w η I) (Φ z) I +
        fderiv ℝ (fun ζ ↦ fderiv ℝ (Complex.re ∘ Φ) ζ v) z v * fderiv ℝ w (Φ z) 1 +
        fderiv ℝ (fun ζ ↦ fderiv ℝ (Complex.im ∘ Φ) ζ v) z v * fderiv ℝ w (Φ z) I := by
  have hΦd : DifferentiableAt ℝ Φ z := hΦ.differentiableAt (by norm_num)
  have hΦ' : DifferentiableAt ℝ (fderiv ℝ Φ) z :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hw' : DifferentiableAt ℝ (fderiv ℝ w) (Φ z) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : (fun ζ ↦ fderiv ℝ (w ∘ Φ) ζ v) =ᶠ[𝓝 z]
      fun ζ ↦ fderiv ℝ w (Φ ζ) (fderiv ℝ Φ ζ v) := by
    filter_upwards [(hΦ.eventually (by simp)).mono fun _ hζ ↦ hζ.differentiableAt (by norm_num),
      hΦ.continuousAt.eventually ((hw.eventually (by simp)).mono
        fun _ hη ↦ hη.differentiableAt (by norm_num))] with ζ hΦζ hwζ
    rw [fderiv_comp ζ hwζ hΦζ, ContinuousLinearMap.comp_apply]
  rw [heq.fderiv_eq, show (fun ζ ↦ fderiv ℝ w (Φ ζ) (fderiv ℝ Φ ζ v)) =
      fun ζ ↦ ((fderiv ℝ w ∘ Φ) ζ) (fderiv ℝ Φ ζ v) from rfl,
    fderiv_clm_apply (hw'.comp z hΦd) (hΦ'.clm_apply (differentiableAt_const v)),
    fderiv_comp z hw' hΦd]
  set H := fderiv ℝ (fderiv ℝ w) (Φ z)
  have hsymm : H I 1 = H 1 I := (hw.isSymmSndFDerivAt (by simp)).eq I 1
  have hH11 : fderiv ℝ (fun η ↦ fderiv ℝ w η 1) (Φ z) 1 = H 1 1 := by
    rw [fderiv_clm_apply hw' (differentiableAt_const 1)]; simp [H]
  have hH1I : fderiv ℝ (fun η ↦ fderiv ℝ w η 1) (Φ z) I = H I 1 := by
    rw [fderiv_clm_apply hw' (differentiableAt_const 1)]; simp [H]
  have hHII : fderiv ℝ (fun η ↦ fderiv ℝ w η I) (Φ z) I = H I I := by
    rw [fderiv_clm_apply hw' (differentiableAt_const I)]; simp [H]
  have hre' : DifferentiableAt ℝ (fderiv ℝ (Complex.re ∘ Φ)) z :=
    ((reCLM.contDiff.contDiffAt.comp z hΦ).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have him' : DifferentiableAt ℝ (fderiv ℝ (Complex.im ∘ Φ)) z :=
    ((imCLM.contDiff.contDiffAt.comp z hΦ).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have hsecond_Φ : fderiv ℝ (fun ζ ↦ fderiv ℝ Φ ζ v) z v =
      (fderiv ℝ (fun ζ ↦ fderiv ℝ (Complex.re ∘ Φ) ζ v) z v : ℝ) • (1 : ℂ) +
        (fderiv ℝ (fun ζ ↦ fderiv ℝ (Complex.im ∘ Φ) ζ v) z v : ℝ) • I := by
    have hfeq : (fun ζ ↦ fderiv ℝ Φ ζ v) =ᶠ[𝓝 z]
        fun ζ ↦ (fderiv ℝ (Complex.re ∘ Φ) ζ v : ℝ) • (1 : ℂ) +
          (fderiv ℝ (Complex.im ∘ Φ) ζ v : ℝ) • I :=
      ((hΦ.eventually (by simp)).mono fun _ hζ ↦ hζ.differentiableAt (by norm_num)).mono
        fun _ hζ ↦ fderiv_complex_decomp hζ
    have hd_sum : HasFDerivAt
        (fun ζ ↦ (fderiv ℝ (Complex.re ∘ Φ) ζ v : ℝ) • (1 : ℂ) +
          (fderiv ℝ (Complex.im ∘ Φ) ζ v : ℝ) • I)
        ((fderiv ℝ (fun ζ ↦ fderiv ℝ (Complex.re ∘ Φ) ζ v) z).smulRight 1 +
          (fderiv ℝ (fun ζ ↦ fderiv ℝ (Complex.im ∘ Φ) ζ v) z).smulRight I) z :=
      ((hre'.clm_apply (differentiableAt_const v)).hasFDerivAt.smul_const (1 : ℂ)).add
        ((him'.clm_apply (differentiableAt_const v)).hasFDerivAt.smul_const I)
    rw [hfeq.fderiv_eq, hd_sum.fderiv]
    simp
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply]
  rw [hsecond_Φ, fderiv_complex_decomp hΦd, map_add, map_smul, map_smul]
  simp only [_root_.add_apply, _root_.smul_apply, map_add, map_smul, smul_eq_mul, hH11, hH1I,
    hHII, hsymm]
  ring

/-- **Full second-order planar chain rule for the Laplacian** (lines 381–385): for
$\Phi = (f, g) : \mathbb{C} \to \mathbb{C}$ $C^2$ at $z$ and $w : \mathbb{C} \to \mathbb{R}$ $C^2$
at $\Phi(z)$,
$$\Delta(w \circ \Phi)(z) = (f_x^2 + f_y^2) w_{x_1 x_1}(\Phi(z)) +
  2(f_x g_x + f_y g_y) w_{x_1 y_1}(\Phi(z)) + (g_x^2 + g_y^2) w_{y_1 y_1}(\Phi(z)) +
  \Delta f(z)\, w_{x_1}(\Phi(z)) + \Delta g(z)\, w_{y_1}(\Phi(z)).$$ -/
theorem laplacian_comp_plane {Φ : ℂ → ℂ} {w : ℂ → ℝ} {z : ℂ}
    (hΦ : ContDiffAt ℝ 2 Φ z) (hw : ContDiffAt ℝ 2 w (Φ z)) :
    let f : ℂ → ℝ := Complex.re ∘ Φ
    let g : ℂ → ℝ := Complex.im ∘ Φ
    Δ (w ∘ Φ) z =
      ((fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z I) ^ 2) *
          fderiv ℝ (fun η ↦ fderiv ℝ w η 1) (Φ z) 1 +
        2 * (fderiv ℝ f z 1 * fderiv ℝ g z 1 + fderiv ℝ f z I * fderiv ℝ g z I) *
          fderiv ℝ (fun η ↦ fderiv ℝ w η 1) (Φ z) I +
        ((fderiv ℝ g z 1) ^ 2 + (fderiv ℝ g z I) ^ 2) *
          fderiv ℝ (fun η ↦ fderiv ℝ w η I) (Φ z) I +
        Δ f z * fderiv ℝ w (Φ z) 1 + Δ g z * fderiv ℝ w (Φ z) I := by
  dsimp only
  have hcomp' : DifferentiableAt ℝ (fderiv ℝ (w ∘ Φ)) z :=
    ((hw.comp z hΦ).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hre' : DifferentiableAt ℝ (fderiv ℝ (Complex.re ∘ Φ)) z :=
    ((reCLM.contDiff.contDiffAt.comp z hΦ).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have him' : DifferentiableAt ℝ (fderiv ℝ (Complex.im ∘ Φ)) z :=
    ((imCLM.contDiff.contDiffAt.comp z hΦ).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hcomp',
    second_dir_deriv_comp_plane hΦ hw, second_dir_deriv_comp_plane hΦ hw,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hre',
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I him']
  ring

/-- **Conformal-harmonic Laplacian covariance**: under `\label{Eqfg}`
(`IsPlaneConformalHarmonicPairAt Φ z`), the planar Laplacian transforms cleanly by the conformal
metric factor $f_x^2 + f_y^2$:
$\Delta(w \circ \Phi)(z) = (f_x(z)^2 + f_y(z)^2)\,\Delta w(\Phi(z))$. -/
theorem laplacian_comp_of_eqfg {Φ : ℂ → ℂ} {w : ℂ → ℝ} {z : ℂ}
    (hΦ : ContDiffAt ℝ 2 Φ z) (hw : ContDiffAt ℝ 2 w (Φ z))
    (heqfg : IsPlaneConformalHarmonicPairAt Φ z) :
    Δ (w ∘ Φ) z =
      ((fderiv ℝ (Complex.re ∘ Φ) z 1) ^ 2 + (fderiv ℝ (Complex.re ∘ Φ) z I) ^ 2) *
        Δ w (Φ z) := by
  rcases heqfg with ⟨hnorm, horth, hΔf, hΔg⟩
  have hw' : DifferentiableAt ℝ (fderiv ℝ w) (Φ z) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [laplacian_comp_plane hΦ hw,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hw',
    ← hnorm, horth, hΔf, hΔg]
  ring

/-- Norm-squared identity for `fderiv ℝ Φ z v`:
$\|D\Phi(z)(v)\|^2 = (Df(z)(v))^2 + (Dg(z)(v))^2$. -/
theorem norm_sq_fderiv_eq_partials {Φ : ℂ → ℂ} {z v : ℂ} (hΦ : DifferentiableAt ℝ Φ z) :
    ‖fderiv ℝ Φ z v‖ ^ 2 =
      (fderiv ℝ (Complex.re ∘ Φ) z v) ^ 2 + (fderiv ℝ (Complex.im ∘ Φ) z v) ^ 2 := by
  rw [fderiv_complex_decomp hΦ, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, sq]

private lemma inner_fderiv_eq_partials {Φ : ℂ → ℂ} {z u v : ℂ} (hΦ : DifferentiableAt ℝ Φ z) :
    ⟪fderiv ℝ Φ z u, fderiv ℝ Φ z v⟫ =
      fderiv ℝ (Complex.re ∘ Φ) z u * fderiv ℝ (Complex.re ∘ Φ) z v +
        fderiv ℝ (Complex.im ∘ Φ) z u * fderiv ℝ (Complex.im ∘ Φ) z v := by
  change (fderiv ℝ Φ z v * starRingEnd ℂ (fderiv ℝ Φ z u)).re = _
  rw [fderiv_complex_decomp hΦ, fderiv_complex_decomp hΦ]
  simp [mul_comm]

/-- Under `h : ConformalAt Φ z`, the conformal factor `conformalFactorAt h` coincides with
$f_x(z)^2 + f_y(z)^2$. -/
theorem conformalFactorAt_eq_partials {Φ : ℂ → ℂ} {z : ℂ} (h : ConformalAt Φ z) :
    conformalFactorAt h =
      (fderiv ℝ (Complex.re ∘ Φ) z 1) ^ 2 + (fderiv ℝ (Complex.re ∘ Φ) z I) ^ 2 := by
  have hd : DifferentiableAt ℝ Φ z := h.differentiableAt
  have h11 := conformalFactorAt_inner_eq_mul_inner' h 1 1
  have hII := conformalFactorAt_inner_eq_mul_inner' h I I
  have h1I := conformalFactorAt_inner_eq_mul_inner' h 1 I
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one,
    norm_sq_fderiv_eq_partials hd] at h11
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_I, one_pow, mul_one,
    norm_sq_fderiv_eq_partials hd] at hII
  have h1I_zero : (⟪(1 : ℂ), I⟫ : ℝ) = 0 := by simp [Complex.inner]
  rw [inner_fderiv_eq_partials hd, h1I_zero, mul_zero] at h1I
  set a := fderiv ℝ (Complex.re ∘ Φ) z 1
  set b := fderiv ℝ (Complex.im ∘ Φ) z 1
  set c := fderiv ℝ (Complex.re ∘ Φ) z I
  set d := fderiv ℝ (Complex.im ∘ Φ) z I
  have hb2 : b ^ 2 * conformalFactorAt h = c ^ 2 * conformalFactorAt h := by
    have hdb : b * d = -(a * c) := by linarith [h1I]
    calc b ^ 2 * conformalFactorAt h
        = b ^ 2 * (c ^ 2 + d ^ 2) := by rw [← hII]
      _ = b ^ 2 * c ^ 2 + (-(a * c)) ^ 2 := by rw [← hdb]; ring
      _ = c ^ 2 * conformalFactorAt h := by rw [← h11]; ring
  have hbc : b ^ 2 = c ^ 2 := mul_right_cancel₀ (conformalFactorAt_pos h).ne' hb2
  linarith

private lemma conformalAt_of_fderiv_comp_id {Φ Ψ : ℂ → ℂ} {w : ℂ}
    (hΨd : DifferentiableAt ℝ Ψ w) (hΦ_conf : ConformalAt Φ (Ψ w))
    (hcomp : Φ ∘ Ψ =ᶠ[𝓝 w] fun η ↦ η) :
    ∃ hΨ_conf : ConformalAt Ψ w,
      conformalFactorAt hΦ_conf * conformalFactorAt hΨ_conf = 1 := by
  have hfderiv_comp : (fderiv ℝ Φ (Ψ w)).comp (fderiv ℝ Ψ w) = ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_comp w hΦ_conf.differentiableAt hΨd, hcomp.fderiv_eq, fderiv_fun_id]
  have hΨ_conf : ConformalAt Ψ w := by
    rw [conformalAt_iff']
    set lam := conformalFactorAt hΦ_conf
    refine ⟨lam⁻¹, inv_pos.mpr (conformalFactorAt_pos hΦ_conf), fun ξ₁ ξ₂ ↦ ?_⟩
    have hinner := conformalFactorAt_inner_eq_mul_inner' hΦ_conf
      (fderiv ℝ Ψ w ξ₁) (fderiv ℝ Ψ w ξ₂)
    rw [show fderiv ℝ Φ (Ψ w) (fderiv ℝ Ψ w ξ₁) = ξ₁ from DFunLike.congr_fun hfderiv_comp ξ₁,
      show fderiv ℝ Φ (Ψ w) (fderiv ℝ Ψ w ξ₂) = ξ₂ from DFunLike.congr_fun hfderiv_comp ξ₂]
      at hinner
    have hlam_ne : lam ≠ 0 := (conformalFactorAt_pos hΦ_conf).ne'
    change ⟪fderiv ℝ Ψ w ξ₁, fderiv ℝ Ψ w ξ₂⟫ = lam⁻¹ * ⟪ξ₁, ξ₂⟫
    calc ⟪fderiv ℝ Ψ w ξ₁, fderiv ℝ Ψ w ξ₂⟫
        = lam⁻¹ * (lam * ⟪fderiv ℝ Ψ w ξ₁, fderiv ℝ Ψ w ξ₂⟫) := by field_simp
      _ = lam⁻¹ * ⟪ξ₁, ξ₂⟫ := by rw [← hinner]
  refine ⟨hΨ_conf, ?_⟩
  have h1 := conformalFactorAt_inner_eq_mul_inner' hΦ_conf (fderiv ℝ Ψ w 1) (fderiv ℝ Ψ w 1)
  have h2 := conformalFactorAt_inner_eq_mul_inner' hΨ_conf 1 1
  rw [show fderiv ℝ Φ (Ψ w) (fderiv ℝ Ψ w 1) = 1 from DFunLike.congr_fun hfderiv_comp 1,
    h2, real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one] at h1
  exact h1.symm

/-- **Two-dimensional wave pullback under `\label{Eqfg}` and `\label{c=c1}`** (lines 369–393):
if $\Phi : \mathbb{C} \to \mathbb{C}$ maps an open domain $U$ into an open domain $V$, is $C^2$ on
$U$, and satisfies `\label{Eqfg}` (`IsPlaneConformalHarmonicPairAt Φ z`) and `\label{c=c1}`
($c^2(z)(f_x(z)^2 + f_y(z)^2) = c_1^2(\Phi(z))$) for every $z \in U$, then for every open time set
$T \subseteq \mathbb{R}$ and every solution $v$ of $v_{tt} = c_1^2 \Delta v$ on
$T \times V$, the pullback $u(t, z) = v(t, \Phi(z))$ solves
$u_{tt} = c^2 \Delta u$ on $T \times U$. -/
theorem wave2D_pullback_of_eqfg {cSq c₁Sq : ℂ → ℝ} {Φ : ℂ → ℂ} {U V : Set ℂ} {T : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hT : IsOpen T)
    (hmaps : MapsTo Φ U V) (hΦ : ContDiffOn ℝ 2 Φ U)
    (heqfg : ∀ z ∈ U, IsPlaneConformalHarmonicPairAt Φ z)
    (hc : ∀ z ∈ U,
      cSq z * ((fderiv ℝ (Complex.re ∘ Φ) z 1) ^ 2 + (fderiv ℝ (Complex.re ∘ Φ) z I) ^ 2) =
        c₁Sq (Φ z))
    {v : ℝ → ℂ → ℝ} (hv : IsAcousticWaveSolutionOn c₁Sq v (T ×ˢ V)) :
    IsAcousticWaveSolutionOn cSq (fun t z ↦ v t (Φ z)) (T ×ˢ U) := by
  rw [isAcousticWaveSolutionOn_iff] at hv ⊢
  rcases hv with ⟨hv_reg, hv_eq⟩
  have hmap_prod : MapsTo (fun q : ℝ × ℂ ↦ (q.1, Φ q.2)) (T ×ˢ U) (T ×ˢ V) :=
    fun _ hq ↦ ⟨hq.1, hmaps hq.2⟩
  have hmap_reg : ContDiffOn ℝ 2 (fun q : ℝ × ℂ ↦ (q.1, Φ q.2)) (T ×ˢ U) :=
    contDiffOn_fst.prodMk (hΦ.comp contDiffOn_snd fun _ hq ↦ hq.2)
  refine ⟨hv_reg.comp hmap_reg hmap_prod, fun ⟨t, z⟩ ⟨ht, hz⟩ ↦ ?_⟩
  have hv_at : ContDiffAt ℝ 2 (Function.uncurry v) (t, Φ z) :=
    hv_reg.contDiffAt ((hT.prod hV).mem_nhds ⟨ht, hmaps hz⟩)
  have htime : timeDeriv2 (fun s ζ ↦ v s (Φ ζ)) t z = timeDeriv2 v t (Φ z) := by
    simp only [timeDeriv2_apply]
  rw [htime, hv_eq (t, Φ z) ⟨ht, hmaps hz⟩]
  change _ = cSq z * Δ (v t ∘ Φ) z
  rw [laplacian_comp_of_eqfg (hΦ.contDiffAt (hU.mem_nhds hz))
    (contDiffAt_space_of_uncurry hv_at) (heqfg z hz), ← mul_assoc, hc z hz]

/-- **Bidirectional two-dimensional conformal diffeomorphism equivalence** between `\label{u2D}`
and `\label{v2D}`: if $\Phi, \Psi : \mathbb{C} \to \mathbb{C}$ are $C^2$ conformal maps between
open sets $U, V \subseteq \mathbb{C}$ with $\Phi \circ \Psi = \mathrm{id}$ on $V$, satisfying
`\label{Eqfg}` and `\label{c=c1}`
($c^2(z) \cdot \mathrm{conformalFactorAt}(h_\Phi(z)) = c_1^2(\Phi(z))$), then $v$ solves
`\label{v2D}` on $T \times V$ if and only if $u(t, z) = v(t, \Phi(z))$ solves `\label{u2D}` on
$T \times U$. -/
theorem wave2D_equiv_of_conformalDiffeo {cSq c₁Sq : ℂ → ℝ} {Φ Ψ : ℂ → ℂ} {U V : Set ℂ}
    {T : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) (hT : IsOpen T)
    (hΦ_maps : MapsTo Φ U V) (hΨ_maps : MapsTo Ψ V U)
    (hright : ∀ w ∈ V, Φ (Ψ w) = w)
    (hΦ_reg : ContDiffOn ℝ 2 Φ U) (hΨ_reg : ContDiffOn ℝ 2 Ψ V)
    (hΦ_conf : ∀ z ∈ U, ConformalAt Φ z)
    (hΦ_eqfg : ∀ z ∈ U, IsPlaneConformalHarmonicPairAt Φ z)
    (hΨ_eqfg : ∀ w ∈ V, IsPlaneConformalHarmonicPairAt Ψ w)
    (hc : ∀ z (hz : z ∈ U), cSq z * conformalFactorAt (hΦ_conf z hz) = c₁Sq (Φ z))
    {v : ℝ → ℂ → ℝ} :
    IsAcousticWaveSolutionOn c₁Sq v (T ×ˢ V) ↔
      IsAcousticWaveSolutionOn cSq (fun t z ↦ v t (Φ z)) (T ×ˢ U) := by
  refine ⟨fun hv ↦ wave2D_pullback_of_eqfg hU hV hT hΦ_maps hΦ_reg hΦ_eqfg (fun z hz ↦ ?_) hv,
    fun hu ↦ ?_⟩
  · rw [← conformalFactorAt_eq_partials (hΦ_conf z hz)]; exact hc z hz
  · have hc_inv : ∀ w ∈ V,
        c₁Sq w * ((fderiv ℝ (Complex.re ∘ Ψ) w 1) ^ 2 + (fderiv ℝ (Complex.re ∘ Ψ) w I) ^ 2) =
          cSq (Ψ w) := by
      intro w hw
      have hzU : Ψ w ∈ U := hΨ_maps hw
      have hcomp_id : Φ ∘ Ψ =ᶠ[𝓝 w] fun η ↦ η :=
        Filter.eventually_of_mem (hV.mem_nhds hw) fun η hη ↦ hright η hη
      have hΨd : DifferentiableAt ℝ Ψ w :=
        (hΨ_reg.contDiffAt (hV.mem_nhds hw)).differentiableAt (by norm_num)
      rcases conformalAt_of_fderiv_comp_id hΨd (hΦ_conf (Ψ w) hzU) hcomp_id with ⟨hΨc, hprod⟩
      rw [← conformalFactorAt_eq_partials hΨc]
      have hcw := hc (Ψ w) hzU
      rw [hright w hw] at hcw
      calc c₁Sq w * conformalFactorAt hΨc
          = cSq (Ψ w) * (conformalFactorAt (hΦ_conf (Ψ w) hzU) * conformalFactorAt hΨc) := by
              rw [← hcw]; ring
        _ = cSq (Ψ w) := by rw [hprod, mul_one]
    have hpull := wave2D_pullback_of_eqfg hV hU hT hΨ_maps hΨ_reg hΨ_eqfg hc_inv hu
    rw [isAcousticWaveSolutionOn_iff] at hpull ⊢
    rcases hpull with ⟨hpull_reg, hpull_eq⟩
    have heqOn : EqOn (Function.uncurry fun t w ↦ v t (Φ (Ψ w))) (Function.uncurry v) (T ×ˢ V) :=
      fun ⟨t, w⟩ hq ↦ by dsimp; rw [hright w hq.2]
    refine ⟨hpull_reg.congr heqOn.symm, fun ⟨t, w⟩ hq ↦ ?_⟩
    have heq_t : (fun τ ↦ v τ (Φ (Ψ w))) = fun τ ↦ v τ w := funext fun τ ↦ by rw [hright w hq.2]
    have heq_space : (fun η ↦ v t (Φ (Ψ η))) =ᶠ[𝓝 w] v t :=
      Filter.eventually_of_mem (hV.mem_nhds hq.2) fun η hη ↦ congrArg (v t) (hright η hη)
    have hlap : Δ (fun η ↦ v t (Φ (Ψ η))) w = Δ (v t) w :=
      (laplacian_congr_nhds heq_space).eq_of_nhds
    have htd : timeDeriv2 (fun s η ↦ v s (Φ (Ψ η))) t w = timeDeriv2 v t w := by
      simp only [timeDeriv2_apply, heq_t]
    rw [← htd, ← hlap]
    exact hpull_eq (t, w) hq

end PlaneWavePullback

/-! ### 2. Repaired Cauchy–Riemann Characterization, Automatic Harmonicity, and Local Inverse -/

section CauchyRiemannAndInverse

/-- Repaired Cauchy–Riemann / anti-Cauchy–Riemann condition (`\label{CR}`, lines 396–398) for a
planar map $\Phi = (f, g) : \mathbb{C} \to \mathbb{C}$ at $z \in \mathbb{C}$:
either $(f_x = g_y \wedge f_y = -g_x)$ (conformal of the first kind / holomorphic differential) or
$(f_x = -g_y \wedge f_y = g_x)$ (conformal of the second kind / antiholomorphic differential). -/
def SatisfiesCRAt (Φ : ℂ → ℂ) (z : ℂ) : Prop :=
  let f : ℂ → ℝ := Complex.re ∘ Φ
  let g : ℂ → ℝ := Complex.im ∘ Φ
  (fderiv ℝ f z 1 = fderiv ℝ g z I ∧ fderiv ℝ f z I = -fderiv ℝ g z 1) ∨
    (fderiv ℝ f z 1 = -fderiv ℝ g z I ∧ fderiv ℝ f z I = fderiv ℝ g z 1)

lemma satisfiesCRAt_def (Φ : ℂ → ℂ) (z : ℂ) :
    SatisfiesCRAt Φ z =
      ((fderiv ℝ (Complex.re ∘ Φ) z 1 = fderiv ℝ (Complex.im ∘ Φ) z I ∧
          fderiv ℝ (Complex.re ∘ Φ) z I = -fderiv ℝ (Complex.im ∘ Φ) z 1) ∨
        (fderiv ℝ (Complex.re ∘ Φ) z 1 = -fderiv ℝ (Complex.im ∘ Φ) z I ∧
          fderiv ℝ (Complex.re ∘ Φ) z I = fderiv ℝ (Complex.im ∘ Φ) z 1)) := by
  rfl

@[simp, grind =]
theorem satisfiesCRAt_iff {Φ : ℂ → ℂ} {z : ℂ} :
    SatisfiesCRAt Φ z ↔
      (fderiv ℝ (Complex.re ∘ Φ) z 1 = fderiv ℝ (Complex.im ∘ Φ) z I ∧
          fderiv ℝ (Complex.re ∘ Φ) z I = -fderiv ℝ (Complex.im ∘ Φ) z 1) ∨
        (fderiv ℝ (Complex.re ∘ Φ) z 1 = -fderiv ℝ (Complex.im ∘ Φ) z I ∧
          fderiv ℝ (Complex.re ∘ Φ) z I = fderiv ℝ (Complex.im ∘ Φ) z 1) := by
  rfl

private lemma eqfg_algebraic_iff_cr (a b c d : ℝ) :
    (a ^ 2 + c ^ 2 = b ^ 2 + d ^ 2 ∧ a * b + c * d = 0) ↔
      (a = d ∧ c = -b) ∨ (a = -d ∧ c = b) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hfactor : ((a - d) ^ 2 + (c + b) ^ 2) * ((a + d) ^ 2 + (c - b) ^ 2) = 0 := by
      calc ((a - d) ^ 2 + (c + b) ^ 2) * ((a + d) ^ 2 + (c - b) ^ 2)
          = (a ^ 2 + c ^ 2 - (b ^ 2 + d ^ 2)) ^ 2 + 4 * (a * b + c * d) ^ 2 := by ring
        _ = 0 := by rw [h1, h2]; ring
    rcases mul_eq_zero.mp hfactor with hleft | hright
    · left
      exact ⟨by nlinarith [sq_nonneg (a - d), sq_nonneg (c + b)],
        by nlinarith [sq_nonneg (a - d), sq_nonneg (c + b)]⟩
    · right
      exact ⟨by nlinarith [sq_nonneg (a + d), sq_nonneg (c - b)],
        by nlinarith [sq_nonneg (a + d), sq_nonneg (c - b)]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> ring

/-- **Repaired Cauchy–Riemann characterization of conformality** (`\label{CR}`, lines 395–399):
for a map $\Phi = (f, g) : \mathbb{C} \to \mathbb{C}$ that is $C^2$ at $z$, the nondegenerate
first-order part of `\label{Eqfg}` is equivalent both to the repaired Cauchy–Riemann /
anti-Cauchy–Riemann system `SatisfiesCRAt Φ z ∧ fderiv ℝ Φ z ≠ 0` and to `ConformalAt Φ z`. -/
theorem eqfg_nondeg_iff_CR_and_iff_conformalAt {Φ : ℂ → ℂ} {z : ℂ}
    (hΦ : ContDiffAt ℝ 2 Φ z) :
    let f : ℂ → ℝ := Complex.re ∘ Φ
    let g : ℂ → ℝ := Complex.im ∘ Φ
    (((fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z I) ^ 2 =
        (fderiv ℝ g z 1) ^ 2 + (fderiv ℝ g z I) ^ 2 ∧
      fderiv ℝ f z 1 * fderiv ℝ g z 1 + fderiv ℝ f z I * fderiv ℝ g z I = 0 ∧
      fderiv ℝ Φ z ≠ 0) ↔
        (SatisfiesCRAt Φ z ∧ fderiv ℝ Φ z ≠ 0)) ∧
      ((SatisfiesCRAt Φ z ∧ fderiv ℝ Φ z ≠ 0) ↔ ConformalAt Φ z) := by
  dsimp only
  have hd : DifferentiableAt ℝ Φ z := hΦ.differentiableAt (by norm_num)
  have hfun_conj : Φ ∘ starRingEnd ℂ = Φ ∘ conjCLE := by ext w; simp
  have hd' : DifferentiableAt ℝ Φ (conjCLE (starRingEnd ℂ z)) := by
    rwa [conjCLE_apply, Complex.conj_conj]
  have hfd_conj : ∀ v : ℂ, fderiv ℝ (Φ ∘ starRingEnd ℂ) (starRingEnd ℂ z) v =
      fderiv ℝ Φ z (starRingEnd ℂ v) := fun v ↦ by
    rw [hfun_conj, fderiv_comp _ hd' conjCLE.differentiableAt, conjCLE.fderiv]
    simp
  refine ⟨⟨fun ⟨h1, h2, hne⟩ ↦
      ⟨satisfiesCRAt_iff.mpr ((eqfg_algebraic_iff_cr _ _ _ _).mp ⟨h1, h2⟩), hne⟩,
    fun ⟨hcr, hne⟩ ↦
      let ⟨h1, h2⟩ := (eqfg_algebraic_iff_cr _ _ _ _).mpr (satisfiesCRAt_iff.mp hcr)
      ⟨h1, h2, hne⟩⟩, ?_⟩
  constructor
  · rintro ⟨hcr, hne⟩
    rw [conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj]
    refine ⟨?_, hne⟩
    rcases satisfiesCRAt_iff.mp hcr with ⟨hc1, hc2⟩ | ⟨ha1, ha2⟩
    · left
      rw [differentiableAt_complex_iff_differentiableAt_real]
      refine ⟨hd, ?_⟩
      rw [fderiv_complex_decomp hd, fderiv_complex_decomp hd, hc1, hc2]
      apply Complex.ext <;> simp
    · right
      rw [differentiableAt_complex_iff_differentiableAt_real]
      refine ⟨by rw [hfun_conj]; exact hd'.comp _ conjCLE.differentiableAt, ?_⟩
      rw [hfd_conj I, hfd_conj 1, conj_I, map_one, map_neg,
        fderiv_complex_decomp hd, fderiv_complex_decomp hd, ha1, ha2]
      apply Complex.ext <;> simp
  · intro hconf
    rcases conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp hconf with
      ⟨hhol | hanti, hne⟩
    · rw [differentiableAt_complex_iff_differentiableAt_real] at hhol
      have hI := hhol.2
      rw [fderiv_complex_decomp hd, fderiv_complex_decomp hd] at hI
      have hre : fderiv ℝ (Complex.re ∘ Φ) z I = -fderiv ℝ (Complex.im ∘ Φ) z 1 := by
        simpa using congrArg Complex.re hI
      have him : fderiv ℝ (Complex.im ∘ Φ) z I = fderiv ℝ (Complex.re ∘ Φ) z 1 := by
        simpa using congrArg Complex.im hI
      exact ⟨satisfiesCRAt_iff.mpr (Or.inl ⟨him.symm, hre⟩), hne⟩
    · rw [differentiableAt_complex_iff_differentiableAt_real] at hanti
      have hI := hanti.2
      rw [hfd_conj I, hfd_conj 1, conj_I, map_one, map_neg,
        fderiv_complex_decomp hd, fderiv_complex_decomp hd] at hI
      have hre : -fderiv ℝ (Complex.re ∘ Φ) z I = -fderiv ℝ (Complex.im ∘ Φ) z 1 := by
        simpa using congrArg Complex.re hI
      have him : -fderiv ℝ (Complex.im ∘ Φ) z I = fderiv ℝ (Complex.re ∘ Φ) z 1 := by
        simpa using congrArg Complex.im hI
      exact ⟨satisfiesCRAt_iff.mpr (Or.inr ⟨by linarith, by linarith⟩), hne⟩

private lemma laplacian_zero_of_signed_cr_nhds {f g : ℂ → ℝ} {ζ : ℂ} {s : ℝ} (hs : s ^ 2 = 1)
    (hf2 : ContDiffAt ℝ 2 f ζ) (hg2 : ContDiffAt ℝ 2 g ζ)
    (hnhd : ∀ᶠ η in 𝓝 ζ,
      fderiv ℝ f η 1 = s * fderiv ℝ g η I ∧ fderiv ℝ f η I = -s * fderiv ℝ g η 1) :
    Δ f ζ = 0 ∧ Δ g ζ = 0 := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) ζ :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) ζ :=
    (hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he1 : (fun η ↦ fderiv ℝ f η 1) =ᶠ[𝓝 ζ] fun η ↦ s * fderiv ℝ g η I :=
    hnhd.mono fun _ h ↦ h.1
  have he2 : (fun η ↦ fderiv ℝ f η I) =ᶠ[𝓝 ζ] fun η ↦ (-s) * fderiv ℝ g η 1 :=
    hnhd.mono fun _ h ↦ by linarith [h.2]
  have he3 : (fun η ↦ fderiv ℝ g η 1) =ᶠ[𝓝 ζ] fun η ↦ (-s) * fderiv ℝ f η I :=
    hnhd.mono fun η h ↦ by
      calc fderiv ℝ g η 1 = s ^ 2 * fderiv ℝ g η 1 := by rw [hs, one_mul]
        _ = (-s) * (-s * fderiv ℝ g η 1) := by ring
        _ = (-s) * fderiv ℝ f η I := by rw [← h.2]
  have he4 : (fun η ↦ fderiv ℝ g η I) =ᶠ[𝓝 ζ] fun η ↦ s * fderiv ℝ f η 1 :=
    hnhd.mono fun η h ↦ by
      calc fderiv ℝ g η I = s ^ 2 * fderiv ℝ g η I := by rw [hs, one_mul]
        _ = s * (s * fderiv ℝ g η I) := by ring
        _ = s * fderiv ℝ f η 1 := by rw [← h.1]
  have hsymm_g : fderiv ℝ (fderiv ℝ g) ζ 1 I = fderiv ℝ (fderiv ℝ g) ζ I 1 :=
    (hg2.isSymmSndFDerivAt (by simp)).eq 1 I
  have hsymm_f : fderiv ℝ (fderiv ℝ f) ζ 1 I = fderiv ℝ (fderiv ℝ f) ζ I 1 :=
    (hf2.isSymmSndFDerivAt (by simp)).eq 1 I
  have hd_gI : fderiv ℝ (fun η ↦ s * fderiv ℝ g η I) ζ =
      s • fderiv ℝ (fun η ↦ fderiv ℝ g η I) ζ :=
    ((hg'.clm_apply (differentiableAt_const I)).hasFDerivAt.const_mul s).fderiv
  have hd_g1 : fderiv ℝ (fun η ↦ (-s) * fderiv ℝ g η 1) ζ =
      (-s) • fderiv ℝ (fun η ↦ fderiv ℝ g η 1) ζ :=
    ((hg'.clm_apply (differentiableAt_const 1)).hasFDerivAt.const_mul (-s)).fderiv
  have hd_fI : fderiv ℝ (fun η ↦ (-s) * fderiv ℝ f η I) ζ =
      (-s) • fderiv ℝ (fun η ↦ fderiv ℝ f η I) ζ :=
    ((hf'.clm_apply (differentiableAt_const I)).hasFDerivAt.const_mul (-s)).fderiv
  have hd_f1 : fderiv ℝ (fun η ↦ s * fderiv ℝ f η 1) ζ =
      s • fderiv ℝ (fun η ↦ fderiv ℝ f η 1) ζ :=
    ((hf'.clm_apply (differentiableAt_const 1)).hasFDerivAt.const_mul s).fderiv
  constructor
  · rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hf',
      he1.fderiv_eq, he2.fderiv_eq, hd_gI, hd_g1,
      fderiv_clm_apply hg' (differentiableAt_const I),
      fderiv_clm_apply hg' (differentiableAt_const 1)]
    simp [hsymm_g]
  · rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hg',
      he3.fderiv_eq, he4.fderiv_eq, hd_fI, hd_f1,
      fderiv_clm_apply hf' (differentiableAt_const I),
      fderiv_clm_apply hf' (differentiableAt_const 1)]
    simp [hsymm_f]

/-- **Automatic harmonicity from Cauchy–Riemann / anti-Cauchy–Riemann** (line 400): if
$\Phi = (f, g) : \mathbb{C} \to \mathbb{C}$ is $C^2$ at $z$ and satisfies the repaired system
`SatisfiesCRAt Φ` in a neighborhood of $z$, then both $f = \mathrm{Re} \circ \Phi$ and
$g = \mathrm{Im} \circ \Phi$ are harmonic at $z$, so the third and fourth equations of
`\label{Eqfg}` hold automatically. -/
theorem harmonicAt_re_im_of_satisfiesCRAt_nhds {Φ : ℂ → ℂ} {z : ℂ}
    (hΦ : ContDiffAt ℝ 2 Φ z) (hcr : ∀ᶠ ζ in 𝓝 z, SatisfiesCRAt Φ ζ) :
    HarmonicAt (Complex.re ∘ Φ) z ∧ HarmonicAt (Complex.im ∘ Φ) z ∧
      IsPlaneConformalHarmonicPairAt Φ z := by
  set f : ℂ → ℝ := Complex.re ∘ Φ
  set g : ℂ → ℝ := Complex.im ∘ Φ
  have hf_at : ∀ ζ, ContDiffAt ℝ 2 Φ ζ → ContDiffAt ℝ 2 f ζ :=
    fun ζ h ↦ reCLM.contDiff.contDiffAt.comp ζ h
  have hg_at : ∀ ζ, ContDiffAt ℝ 2 Φ ζ → ContDiffAt ℝ 2 g ζ :=
    fun ζ h ↦ imCLM.contDiff.contDiffAt.comp ζ h
  have hre2 : ContDiffAt ℝ 2 f z := hf_at z hΦ
  have him2 : ContDiffAt ℝ 2 g z := hg_at z hΦ
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp ((hΦ.eventually (by simp)).and hcr)
  set W := ball z r
  have hW_open : IsOpen W := isOpen_ball
  have hzW : z ∈ W := mem_ball_self hr_pos
  have hf_on : ContDiffOn ℝ 2 f W := fun ζ hζ ↦ (hf_at ζ (hr_sub hζ).1).contDiffWithinAt
  have hg_on : ContDiffOn ℝ 2 g W := fun ζ hζ ↦ (hg_at ζ (hr_sub hζ).1).contDiffWithinAt
  have hΔf_cont : ContinuousOn (Δ f) W := hf_on.continuousOn_laplacian hW_open
  have hΔg_cont : ContinuousOn (Δ g) W := hg_on.continuousOn_laplacian hW_open
  have hcont_f : ∀ v : ℂ, ContinuousOn (fun η ↦ fderiv ℝ f η v) W := fun v η hη ↦
    (((hf_at η (hr_sub hη).1).fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hcont_g : ∀ v : ℂ, ContinuousOn (fun η ↦ fderiv ℝ g η v) W := fun v η hη ↦
    (((hg_at η (hr_sub hη).1).fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hΔ_zero_on_W : ∀ ζ ∈ W, Δ f ζ = 0 ∧ Δ g ζ = 0 := by
    intro ζ hζ
    by_contra hne
    have hpos_norm : 0 < |Δ f ζ| + |Δ g ζ| := by
      rcases not_and_or.mp hne with h1 | h2
      · exact add_pos_of_pos_of_nonneg (abs_pos.mpr h1) (abs_nonneg _)
      · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr h2)
    have hcont_abs : ContinuousAt (fun η ↦ |Δ f η| + |Δ g η|) ζ :=
      ((hΔf_cont.continuousAt (hW_open.mem_nhds hζ)).abs).add
        ((hΔg_cont.continuousAt (hW_open.mem_nhds hζ)).abs)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp
      (Filter.Eventually.and (hW_open.mem_nhds hζ)
        (hcont_abs.eventually (eventually_gt_nhds hpos_norm)))
    set B := ball ζ δ
    have hBW : B ⊆ W := fun η hη ↦ (hδ η hη).1
    by_cases hall1 : ∀ η ∈ B, fderiv ℝ f η 1 = fderiv ℝ g η I ∧ fderiv ℝ f η I = -fderiv ℝ g η 1
    · refine hne (laplacian_zero_of_signed_cr_nhds (s := 1) (by norm_num)
        (hf_at ζ (hr_sub hζ).1) (hg_at ζ (hr_sub hζ).1) ?_)
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with η hη
      simpa using hall1 η hη
    · push Not at hall1
      rcases hall1 with ⟨η₀, hη₀B, hfail1⟩
      have hη₀W : η₀ ∈ W := hBW hη₀B
      have hopen_fail1 : ∀ᶠ η in 𝓝 η₀,
          ¬(fderiv ℝ f η 1 = fderiv ℝ g η I ∧ fderiv ℝ f η I = -fderiv ℝ g η 1) := by
        by_cases h1 : fderiv ℝ f η₀ 1 = fderiv ℝ g η₀ I
        · have hne2 : fderiv ℝ f η₀ I ≠ -fderiv ℝ g η₀ 1 := hfail1 h1
          have hsum_ne : fderiv ℝ f η₀ I + fderiv ℝ g η₀ 1 ≠ 0 := fun hs ↦ hne2 (by linarith)
          have hc2 : ContinuousAt (fun η ↦ fderiv ℝ f η I + fderiv ℝ g η 1) η₀ :=
            ((hcont_f I).continuousAt (hW_open.mem_nhds hη₀W)).add
              ((hcont_g 1).continuousAt (hW_open.mem_nhds hη₀W))
          filter_upwards [hc2.eventually_ne hsum_ne] with η hη h
          exact hη (by linarith [h.2])
        · have hc1 : ContinuousAt (fun η ↦ fderiv ℝ f η 1 - fderiv ℝ g η I) η₀ :=
            ((hcont_f 1).continuousAt (hW_open.mem_nhds hη₀W)).sub
              ((hcont_g I).continuousAt (hW_open.mem_nhds hη₀W))
          filter_upwards [hc1.eventually_ne (sub_ne_zero.mpr h1)] with η hη h
          exact hη (sub_eq_zero.mpr h.1)
      have h0 := laplacian_zero_of_signed_cr_nhds (s := -1) (by norm_num)
        (hf_at η₀ (hr_sub hη₀W).1) (hg_at η₀ (hr_sub hη₀W).1) (by
          filter_upwards [isOpen_ball.mem_nhds hη₀B, hopen_fail1] with η hηB hnot1
          rcases satisfiesCRAt_iff.mp (hr_sub (hBW hηB)).2 with hc | ha
          · exact False.elim (hnot1 hc)
          · simpa using ha)
      have hgt := (hδ η₀ hη₀B).2
      rw [h0.1, h0.2, abs_zero, add_zero] at hgt
      exact lt_irrefl 0 hgt
  rcases (eqfg_algebraic_iff_cr _ _ _ _).mpr (satisfiesCRAt_iff.mp hcr.self_of_nhds) with ⟨h1, h2⟩
  exact ⟨⟨hre2, Filter.eventually_of_mem (hW_open.mem_nhds hzW) fun ζ hζ ↦ (hΔ_zero_on_W ζ hζ).1⟩,
    ⟨him2, Filter.eventually_of_mem (hW_open.mem_nhds hzW) fun ζ hζ ↦ (hΔ_zero_on_W ζ hζ).2⟩,
    h1, h2, (hΔ_zero_on_W z hzW).1, (hΔ_zero_on_W z hzW).2⟩

/-- Corollary of `harmonicAt_re_im_of_satisfiesCRAt_nhds`: any $C^2$ map conformal in a
neighborhood of $z$ automatically satisfies `HarmonicAt (re ∘ Φ) z`, `HarmonicAt (im ∘ Φ) z`, and
`IsPlaneConformalHarmonicPairAt Φ z`. -/
theorem isPlaneConformalHarmonicPairAt_of_conformalAt_nhds {Φ : ℂ → ℂ} {z : ℂ}
    (hΦ : ContDiffAt ℝ 2 Φ z) (hconf : ∀ᶠ ζ in 𝓝 z, ConformalAt Φ ζ) :
    HarmonicAt (Complex.re ∘ Φ) z ∧ HarmonicAt (Complex.im ∘ Φ) z ∧
      IsPlaneConformalHarmonicPairAt Φ z := by
  refine harmonicAt_re_im_of_satisfiesCRAt_nhds hΦ ?_
  filter_upwards [hΦ.eventually (by simp), hconf] with ζ hΦζ hconfζ
  exact ((eqfg_nondeg_iff_CR_and_iff_conformalAt hΦζ).2.mpr hconfζ).1

/-- Any holomorphic map $\Phi : \mathbb{C} \to \mathbb{C}$ on an open set $U$ is $C^\infty$ over
$\mathbb{R}$ and satisfies `IsPlaneConformalHarmonicPairAt Φ z` at every
$z \in U$, with $f_x^2 + f_y^2 = \|\Phi'(z)\|^2$. -/
theorem isPlaneConformalHarmonicPairAt_of_differentiableOn_complex {Φ : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) {z : ℂ} (hz : z ∈ U) :
    ContDiffAt ℝ 2 Φ z ∧ IsPlaneConformalHarmonicPairAt Φ z ∧
      (fderiv ℝ (Complex.re ∘ Φ) z 1) ^ 2 + (fderiv ℝ (Complex.re ∘ Φ) z I) ^ 2 =
        ‖deriv Φ z‖ ^ 2 := by
  have hreg : ContDiffAt ℝ 2 Φ z :=
    ((hΦ.analyticAt (hU.mem_nhds hz)).contDiffAt (n := 2)).restrict_scalars ℝ
  have hcr : ∀ᶠ ζ in 𝓝 z, SatisfiesCRAt Φ ζ := by
    filter_upwards [hU.mem_nhds hz] with ζ hζ
    have hdζ : DifferentiableAt ℂ Φ ζ := hΦ.differentiableAt (hU.mem_nhds hζ)
    have hdr : DifferentiableAt ℝ Φ ζ := hdζ.restrictScalars ℝ
    have hI := (differentiableAt_complex_iff_differentiableAt_real.mp hdζ).2
    rw [fderiv_complex_decomp hdr, fderiv_complex_decomp hdr] at hI
    have hre : fderiv ℝ (Complex.re ∘ Φ) ζ I = -fderiv ℝ (Complex.im ∘ Φ) ζ 1 := by
      simpa using congrArg Complex.re hI
    have him : fderiv ℝ (Complex.im ∘ Φ) ζ I = fderiv ℝ (Complex.re ∘ Φ) ζ 1 := by
      simpa using congrArg Complex.im hI
    exact satisfiesCRAt_iff.mpr (Or.inl ⟨him.symm, hre⟩)
  refine ⟨hreg, (harmonicAt_re_im_of_satisfiesCRAt_nhds hreg hcr).2.2, ?_⟩
  have hd_c : DifferentiableAt ℂ Φ z := hΦ.differentiableAt (hU.mem_nhds hz)
  have hd_r : DifferentiableAt ℝ Φ z := hd_c.restrictScalars ℝ
  rw [complexOfReal_deriv hd_r (differentiableAt_complex_iff_differentiableAt_real.mp hd_c).2,
    norm_sq_fderiv_eq_partials hd_r]
  have him_eq : (fderiv ℝ (Complex.im ∘ Φ) z 1) ^ 2 = (fderiv ℝ (Complex.re ∘ Φ) z I) ^ 2 := by
    rcases satisfiesCRAt_iff.mp hcr.self_of_nhds with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [h2]; ring
    · rw [h2]
  linarith

/-- **Counterexample to the printed exponent on line 397**: line 397 prints
$f_x^2 = \pm g_y, f_y = \mp g_x$ instead of $f_x = \pm g_y, f_y = \mp g_x$. For the genuine
planar conformal homothety $\Phi(z) = (2 : \mathbb{R}) \bullet z$ at $z = 0$, `ConformalAt Φ 0`
and `\label{Eqfg}` (`IsPlaneConformalHarmonicPairAt Φ 0`) hold, whereas
$f_x(0)^2 = 4 \neq \pm 2 = \pm g_y(0)$. -/
theorem not_line397_printed_CR :
    ∃ Φ : ℂ → ℂ, ContDiff ℝ ∞ Φ ∧ ConformalAt Φ 0 ∧ IsPlaneConformalHarmonicPairAt Φ 0 ∧
      ¬((fderiv ℝ (Complex.re ∘ Φ) 0 1) ^ 2 = fderiv ℝ (Complex.im ∘ Φ) 0 I ∧
          fderiv ℝ (Complex.re ∘ Φ) 0 I = -fderiv ℝ (Complex.im ∘ Φ) 0 1 ∨
        (fderiv ℝ (Complex.re ∘ Φ) 0 1) ^ 2 = -fderiv ℝ (Complex.im ∘ Φ) 0 I ∧
          fderiv ℝ (Complex.re ∘ Φ) 0 I = fderiv ℝ (Complex.im ∘ Φ) 0 1) := by
  refine ⟨fun z : ℂ ↦ (2 : ℝ) • z, contDiff_id.const_smul (2 : ℝ),
    conformalAt_const_smul (by norm_num : (2 : ℝ) ≠ 0) 0,
    (isPlaneConformalHarmonicPairAt_of_conformalAt_nhds
      (contDiff_id.const_smul (2 : ℝ)).contDiffAt
      (Filter.Eventually.of_forall fun ζ ↦
        conformalAt_const_smul (by norm_num : (2 : ℝ) ≠ 0) ζ)).2.2, ?_⟩
  have hre_eq : (Complex.re ∘ fun z : ℂ ↦ (2 : ℝ) • z) = fun z : ℂ ↦ (2 : ℝ) * reCLM z := by
    ext z; simp
  have him_eq : (Complex.im ∘ fun z : ℂ ↦ (2 : ℝ) • z) = fun z : ℂ ↦ (2 : ℝ) * imCLM z := by
    ext z; simp
  have hfx : fderiv ℝ (Complex.re ∘ fun z : ℂ ↦ (2 : ℝ) • z) 0 1 = 2 := by
    rw [hre_eq, (reCLM.hasFDerivAt.const_mul (2 : ℝ)).fderiv]; simp
  have hgy : fderiv ℝ (Complex.im ∘ fun z : ℂ ↦ (2 : ℝ) • z) 0 I = 2 := by
    rw [him_eq, (imCLM.hasFDerivAt.const_mul (2 : ℝ)).fderiv]; simp
  rw [hfx, hgy]; norm_num

/-- Continuous linear equivalence of `fderiv ℝ Φ z` when `ConformalAt Φ z`. -/
noncomputable def conformalFDerivEquiv {Φ : ℂ → ℂ} {z : ℂ} (h : ConformalAt Φ z) : ℂ ≃L[ℝ] ℂ :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ Φ z).toLinearMap
    (conformalAt_iff_isConformalMap_fderiv.mp h).injective).toContinuousLinearEquiv

@[simp]
theorem conformalFDerivEquiv_coe {Φ : ℂ → ℂ} {z : ℂ} (h : ConformalAt Φ z) :
    (conformalFDerivEquiv h : ℂ →L[ℝ] ℂ) = fderiv ℝ Φ z := by
  ext v; rfl

@[simp]
theorem conformalFDerivEquiv_apply {Φ : ℂ → ℂ} {z : ℂ} (h : ConformalAt Φ z) (v : ℂ) :
    conformalFDerivEquiv h v = fderiv ℝ Φ z v := by
  rfl

/-- `HasFDerivAt` witness packaged with `conformalFDerivEquiv` for `ContDiffAt.localInverse`. -/
theorem hasFDerivAt_conformalFDerivEquiv {Φ : ℂ → ℂ} {z : ℂ} (h : ConformalAt Φ z) :
    HasFDerivAt Φ (conformalFDerivEquiv h : ℂ →L[ℝ] ℂ) z := by
  rw [conformalFDerivEquiv_coe]; exact h.differentiableAt.hasFDerivAt

/-- **Local inverse of a $C^2$ conformal map is $C^2$ and conformal** (line 402). -/
theorem contDiffAt_localInverse_conformalAt {Φ : ℂ → ℂ} {z₀ : ℂ}
    (hΦ : ContDiffAt ℝ 2 Φ z₀) (hconf : ConformalAt Φ z₀) :
    let Ψ : ℂ → ℂ := hΦ.localInverse (hasFDerivAt_conformalFDerivEquiv hconf) (by norm_num)
    ContDiffAt ℝ 2 Ψ (Φ z₀) ∧ ConformalAt Ψ (Φ z₀) ∧
      (∀ᶠ w in 𝓝 (Φ z₀), Φ (Ψ w) = w) ∧ (∀ᶠ z in 𝓝 z₀, Ψ (Φ z) = z) := by
  dsimp only
  have hf' := hasFDerivAt_conformalFDerivEquiv hconf
  have hstrict := hΦ.hasStrictFDerivAt hf' (by norm_num)
  set Ψ := hΦ.localInverse hf' (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hΨ_reg : ContDiffAt ℝ 2 Ψ (Φ z₀) := hΦ.to_localInverse hf' (by norm_num)
  have hΨ_z₀ : Ψ (Φ z₀) = z₀ := hstrict.eventually_left_inverse.self_of_nhds
  have hconf_z₀ : ConformalAt Φ (Ψ (Φ z₀)) := by rwa [hΨ_z₀]
  exact ⟨hΨ_reg, (conformalAt_of_fderiv_comp_id (hΨ_reg.differentiableAt (by norm_num))
    hconf_z₀ hstrict.eventually_right_inverse).1,
    hstrict.eventually_right_inverse, hstrict.eventually_left_inverse⟩

/-- **Wave-equation reduction via the local inverse of a conformal mapping** (line 402): if
$\Phi : \mathbb{C} \to \mathbb{C}$ is $C^2$ and conformal on an open neighborhood $U$ of $z_0$,
then its local inverse $\Psi$ is $C^2$ and conformal on an open neighborhood $V$ of $\Phi(z_0)$
mapped into $U$, and transforms solutions $u$ of the standard wave equation $u_{tt} = \Delta u$
on $T \times U$ into solutions $v(t, w) = u(t, \Psi(w))$ of
$v_{tt} = c_1^2(w)\,\Delta v$, where
$c_1^2(w) = (\Psi_x(w)^2 + \Psi_y(w)^2)^{-1}$. -/
theorem wave2D_of_wave_via_localInverse {Φ : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (hΦ : ContDiffOn ℝ 2 Φ U) (hconf : ∀ z ∈ U, ConformalAt Φ z) :
    let hΦ₀ : ContDiffAt ℝ 2 Φ z₀ := hΦ.contDiffAt (hU.mem_nhds hz₀)
    let Ψ : ℂ → ℂ :=
      hΦ₀.localInverse (hasFDerivAt_conformalFDerivEquiv (hconf z₀ hz₀)) (by norm_num)
    ∃ V : Set ℂ, IsOpen V ∧ Φ z₀ ∈ V ∧ MapsTo Ψ V U ∧
      (∀ w ∈ V, Φ (Ψ w) = w) ∧
      (∀ w ∈ V, ConformalAt Ψ w ∧ IsPlaneConformalHarmonicPairAt Ψ w) ∧
      ∀ T : Set ℝ, IsOpen T → ∀ u : ℝ → ℂ → ℝ,
        IsAcousticWaveSolutionOn (fun _ ↦ 1) u (T ×ˢ U) →
        IsAcousticWaveSolutionOn
          (fun w ↦ (((fderiv ℝ (Complex.re ∘ Ψ) w 1) ^ 2 +
            (fderiv ℝ (Complex.re ∘ Ψ) w I) ^ 2))⁻¹)
          (fun t w ↦ u t (Ψ w)) (T ×ˢ V) := by
  dsimp only
  set hΦ₀ : ContDiffAt ℝ 2 Φ z₀ := hΦ.contDiffAt (hU.mem_nhds hz₀)
  have hf' := hasFDerivAt_conformalFDerivEquiv (hconf z₀ hz₀)
  have hstrict := hΦ₀.hasStrictFDerivAt hf' (by norm_num)
  set Ψ := hΦ₀.localInverse hf' (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hΨ_reg₀ : ContDiffAt ℝ 2 Ψ (Φ z₀) := hΦ₀.to_localInverse hf' (by norm_num)
  have hU_ev : ∀ᶠ w in 𝓝 (Φ z₀), Ψ w ∈ U := by
    refine hstrict.localInverse_continuousAt.eventually ?_
    rw [hstrict.localInverse_apply_image]; exact hU.mem_nhds hz₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    ((hΨ_reg₀.eventually (by simp)).and (hU_ev.and hstrict.eventually_right_inverse))
  set V := ball (Φ z₀) r
  have hV_open : IsOpen V := isOpen_ball
  have hmaps : MapsTo Ψ V U := fun w hw ↦ (hr_sub hw).2.1
  have hright : ∀ w ∈ V, Φ (Ψ w) = w := fun w hw ↦ (hr_sub hw).2.2
  have hΨ_reg_V : ContDiffOn ℝ 2 Ψ V := fun w hw ↦ (hr_sub hw).1.contDiffWithinAt
  have hΨ_conf_V : ∀ w ∈ V, ConformalAt Ψ w := fun w hw ↦
    (conformalAt_of_fderiv_comp_id ((hr_sub hw).1.differentiableAt (by norm_num))
      (hconf (Ψ w) (hmaps hw))
      (Filter.eventually_of_mem (hV_open.mem_nhds hw) fun η hη ↦ hright η hη)).1
  have hΨ_eqfg_V : ∀ w ∈ V, IsPlaneConformalHarmonicPairAt Ψ w := fun w hw ↦
    (isPlaneConformalHarmonicPairAt_of_conformalAt_nhds (hr_sub hw).1
      (Filter.eventually_of_mem (hV_open.mem_nhds hw) hΨ_conf_V)).2.2
  refine ⟨V, hV_open, mem_ball_self hr_pos, hmaps, hright,
    fun w hw ↦ ⟨hΨ_conf_V w hw, hΨ_eqfg_V w hw⟩, fun T hT u hu ↦ ?_⟩
  refine wave2D_pullback_of_eqfg hV_open hU hT hmaps hΨ_reg_V hΨ_eqfg_V (fun w hw ↦ ?_) hu
  have hpos : 0 < (fderiv ℝ (Complex.re ∘ Ψ) w 1) ^ 2 + (fderiv ℝ (Complex.re ∘ Ψ) w I) ^ 2 := by
    rw [← conformalFactorAt_eq_partials (hΨ_conf_V w hw)]
    exact conformalFactorAt_pos (hΨ_conf_V w hw)
  exact inv_mul_cancel₀ hpos.ne'

end CauchyRiemannAndInverse

/-! ### 3. Unit-Circle Inversion and $v_{tt} = (x_1^2 + y_1^2)^2 \Delta v$ -/

section CircleInversionExample

private lemma sin_add_clm_isAcousticWaveSolutionOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (ℓ : E →L[ℝ] ℝ)
    (hnorm : ‖(InnerProductSpace.toDual ℝ E).symm ℓ‖ = 1) :
    IsAcousticWaveSolutionOn (fun _ : E ↦ 1) (fun t x ↦ Real.sin (t + ℓ x)) univ := by
  rw [isAcousticWaveSolutionOn_iff]
  have hreg : ContDiff ℝ 2 (fun q : ℝ × E ↦ Real.sin (q.1 + ℓ q.2)) :=
    Real.contDiff_sin.comp (contDiff_fst.add (ℓ.contDiff.comp contDiff_snd))
  refine ⟨hreg.contDiffOn, fun ⟨t, x⟩ _ ↦ ?_⟩
  dsimp only
  have hdt1 : ∀ s : ℝ, deriv (fun τ : ℝ ↦ Real.sin (τ + ℓ x)) s = Real.cos (s + ℓ x) := fun s ↦ by
    rw [(hasDerivAt_id' s |>.add_const (ℓ x)).sin.deriv]; ring
  have hdt2 : timeDeriv2 (fun τ y ↦ Real.sin (τ + ℓ y)) t x = -Real.sin (t + ℓ x) := by
    rw [timeDeriv2_apply, show (fun s ↦ deriv (fun τ ↦ Real.sin (τ + ℓ x)) s) =
      fun s ↦ Real.cos (s + ℓ x) from funext hdt1,
      (hasDerivAt_id' t |>.add_const (ℓ x)).cos.deriv]
    ring
  have hlap : Δ (fun y : E ↦ Real.sin (t + ℓ y)) x = -Real.sin (t + ℓ x) := by
    let g : ℝ → ℝ := fun r ↦ Real.sin (t + r)
    have hg : ContDiff ℝ 2 g := Real.contDiff_sin.comp (contDiff_const.add contDiff_id)
    change Δ (g ∘ ℓ) x = -Real.sin (t + ℓ x)
    rw [hg.contDiffAt.laplacian_comp ℓ.contDiff.contDiffAt]
    have hΔℓ : Δ (ℓ : E → ℝ) x = 0 := by
      rw [TauCeti.laplacian_eq_traceL,
        show fderiv ℝ (ℓ : E → ℝ) = fun _ ↦ ℓ from funext fun _ ↦ ℓ.fderiv]
      simp
    have hgrad : ‖∇ (ℓ : E → ℝ) x‖ ^ 2 = 1 := by
      rw [gradient, ℓ.fderiv, hnorm, one_pow]
    have hg' : ∀ r : ℝ, deriv g r = Real.cos (t + r) := fun r ↦ by
      change deriv (fun s : ℝ ↦ Real.sin (t + s)) r = Real.cos (t + r)
      rw [(hasDerivAt_id' r |>.const_add t).sin.deriv]; ring
    have hg'' : deriv (deriv g) (ℓ x) = -Real.sin (t + ℓ x) := by
      rw [funext hg', (hasDerivAt_id' (ℓ x) |>.const_add t).cos.deriv]; ring
    rw [hΔℓ, hgrad, hg'']; ring
  exact hdt2.trans (by rw [hlap, one_mul])

/-- Unit-circle inversion $z \mapsto 1 / \bar{z}$ (lines 409–412), an antiholomorphic conformal
involution on $\mathbb{C} \setminus \{0\}$. -/
noncomputable def circleInversion (z : ℂ) : ℂ := (starRingEnd ℂ z)⁻¹

lemma circleInversion_def : circleInversion = fun z : ℂ ↦ (starRingEnd ℂ z)⁻¹ := by
  rfl

@[simp, grind =]
theorem circleInversion_apply (z : ℂ) : circleInversion z = (starRingEnd ℂ z)⁻¹ := by
  rfl

/-- Real and imaginary parts of `circleInversion` (lines 410–412):
$\mathrm{Re}(1 / \bar{z}) = \frac{x}{x^2 + y^2}$ and
$\mathrm{Im}(1 / \bar{z}) = \frac{y}{x^2 + y^2}$. -/
theorem circleInversion_re_im (z : ℂ) :
    (circleInversion z).re = z.re / (z.re ^ 2 + z.im ^ 2) ∧
      (circleInversion z).im = z.im / (z.re ^ 2 + z.im ^ 2) := by
  simp only [circleInversion_apply, Complex.inv_re, Complex.inv_im, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply, neg_neg, sq]
  exact ⟨by ring, by ring⟩

/-- Norm of `circleInversion`: $\|1 / \bar{z}\| = \|z\|^{-1}$. -/
theorem norm_circleInversion (z : ℂ) : ‖circleInversion z‖ = ‖z‖⁻¹ := by
  simp [circleInversion_apply]

/-- `circleInversion` is nonzero iff `z ≠ 0`. -/
theorem circleInversion_ne_zero {z : ℂ} (hz : z ≠ 0) : circleInversion z ≠ 0 := by
  simp [circleInversion_apply, hz]

/-- `circleInversion` is an involution on $\mathbb{C}$ (and in particular on $\{z \neq 0\}$). -/
theorem circleInversion_involutive (z : ℂ) : circleInversion (circleInversion z) = z := by
  simp [circleInversion_apply]

/-- Smoothness and conformality of `circleInversion` at every $z \neq 0$, together with its
conformal factor $f_x^2 + f_y^2 = \|z\|^{-4} = \|\mathrm{circleInversion}(z)\|^4$ (line 414). -/
theorem conformalAt_circleInversion {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 circleInversion z ∧
      ∃ hconf : ConformalAt circleInversion z,
        IsPlaneConformalHarmonicPairAt circleInversion z ∧
        conformalFactorAt hconf = 1 / ‖z‖ ^ 4 ∧
        conformalFactorAt hconf = ‖circleInversion z‖ ^ 4 := by
  have heq : circleInversion = (fun w : ℂ ↦ w⁻¹) ∘ conjCLE := by
    ext w; simp [circleInversion_apply]
  have hinv_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ w⁻¹) {w : ℂ | w ≠ 0} :=
    DifferentiableOn.analyticOnNhd (fun w (hw : w ≠ 0) ↦
      (differentiableAt_inv hw).differentiableWithinAt) isOpen_ne
  have hcz_ne : conjCLE z ≠ 0 := by simp [hz]
  have hreg : ContDiffAt ℝ 2 circleInversion z := by
    rw [heq]
    exact (((hinv_an (conjCLE z) hcz_ne).contDiffAt (n := 2)).restrict_scalars ℝ).comp z
      conjCLE.contDiff.contDiffAt
  have hconf_at : ∀ ζ : ℂ, ζ ≠ 0 → ConformalAt circleInversion ζ := by
    intro ζ hζ
    have hcζ : conjCLE ζ ≠ 0 := by simp [hζ]
    have hconf_inv : ConformalAt (fun w : ℂ ↦ w⁻¹) (conjCLE ζ) :=
      (differentiableAt_inv hcζ).conformalAt
        (by rw [deriv_inv]; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hcζ)))
    have hconf_conj : ConformalAt (conjCLE : ℂ → ℂ) ζ :=
      (conformalAt_iff conjCLE.hasFDerivAt).mpr ⟨1, zero_lt_one, fun u v ↦ by simp⟩
    rw [heq]; exact hconf_inv.comp ζ hconf_conj
  have hconf : ConformalAt circleInversion z := hconf_at z hz
  have heqfg : IsPlaneConformalHarmonicPairAt circleInversion z :=
    (isPlaneConformalHarmonicPairAt_of_conformalAt_nhds hreg
      ((eventually_ne_nhds hz).mono hconf_at)).2.2
  have hfac : conformalFactorAt hconf = 1 / ‖z‖ ^ 4 := by
    have h11 := conformalFactorAt_inner_eq_mul_inner' hconf 1 1
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one] at h11
    let L : ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.toSpanSingleton ℂ (-((conjCLE z) ^ 2)⁻¹)).restrictScalars ℝ
    have hf_comp : HasFDerivAt circleInversion (L.comp (conjCLE : ℂ →L[ℝ] ℂ)) z := by
      rw [heq]
      exact ((hasDerivAt_inv hcz_ne).hasFDerivAt.restrictScalars ℝ).comp z conjCLE.hasFDerivAt
    have hfd : fderiv ℝ circleInversion z 1 = -((starRingEnd ℂ z) ^ 2)⁻¹ := by
      rw [hf_comp.fderiv]; simp [L]
    rw [hfd, norm_neg, norm_inv, norm_pow, Complex.norm_conj] at h11
    exact h11.symm.trans (by ring)
  refine ⟨hreg, hconf, heqfg, hfac, ?_⟩
  rw [hfac, norm_circleInversion, inv_pow, one_div]

/-- Planar travelling wave $u(t, z) = \sin(t + \mathrm{Re}\,z)$ solves the homogeneous 2D wave
equation $u_{tt} = \Delta u$ on $\mathbb{R} \times \mathbb{C}$. -/
theorem sin_add_re_isAcousticWaveSolutionOn :
    IsAcousticWaveSolutionOn (fun _ : ℂ ↦ 1) (fun t z ↦ Real.sin (t + z.re)) univ := by
  have hdual : (InnerProductSpace.toDual ℝ ℂ).symm reCLM = 1 := by
    apply ext_inner_right ℝ; intro v
    rw [InnerProductSpace.toDual_symm_apply]; simp [Complex.inner]
  exact sin_add_clm_isAcousticWaveSolutionOn reCLM (by rw [hdual, norm_one])

/-- **Bidirectional equivalence under unit-circle inversion** (`\label{x^2}`, lines 409–419): on
$T \times (\mathbb{C} \setminus \{0\})$ (for any open $T \subseteq \mathbb{R}$), $u$ solves the
homogeneous 2D wave equation $u_{tt} = \Delta u$ if and only if
$v(t, z_1) = u(t, 1 / \bar{z}_1)$ solves
$v_{tt} = \|z_1\|^4 \Delta v = (x_1^2 + y_1^2)^2 (v_{x_1 x_1} + v_{y_1 y_1})$. -/
theorem wave2D_circleInversion_iff {T : Set ℝ} (hT : IsOpen T) {u : ℝ → ℂ → ℝ} :
    IsAcousticWaveSolutionOn (fun _ : ℂ ↦ 1) u (T ×ˢ {z : ℂ | z ≠ 0}) ↔
      IsAcousticWaveSolutionOn (fun z₁ : ℂ ↦ ‖z₁‖ ^ 4)
        (fun t z₁ ↦ u t (circleInversion z₁)) (T ×ˢ {z : ℂ | z ≠ 0}) := by
  set U : Set ℂ := {z : ℂ | z ≠ 0}
  have hmaps : MapsTo circleInversion U U := fun _ hz ↦ circleInversion_ne_zero hz
  have hreg : ContDiffOn ℝ 2 circleInversion U :=
    fun z hz ↦ (conformalAt_circleInversion hz).1.contDiffWithinAt
  have hconf : ∀ z ∈ U, ConformalAt circleInversion z :=
    fun z hz ↦ (conformalAt_circleInversion hz).2.choose
  have heqfg : ∀ z ∈ U, IsPlaneConformalHarmonicPairAt circleInversion z :=
    fun z hz ↦ (conformalAt_circleInversion hz).2.choose_spec.1
  have hc : ∀ z (hz : z ∈ U),
      (‖z‖ ^ 4) * conformalFactorAt (hconf z hz) = (fun _ : ℂ ↦ (1 : ℝ)) (circleInversion z) := by
    intro z hz
    change ‖z‖ ^ 4 * conformalFactorAt (hconf z hz) = 1
    rw [(conformalAt_circleInversion hz).2.choose_spec.2.1]
    exact mul_one_div_cancel (pow_pos (norm_pos_iff.mpr hz) 4).ne'
  exact wave2D_equiv_of_conformalDiffeo (cSq := fun z₁ ↦ ‖z₁‖ ^ 4) (c₁Sq := fun _ ↦ 1)
    isOpen_ne isOpen_ne hT hmaps hmaps (fun w _ ↦ circleInversion_involutive w)
    hreg hreg hconf heqfg heqfg hc (v := u)

/-- **Concrete non-constant wave witness for `\label{x^2}`**: pushing forward
$u(t, z) = \sin(t + \mathrm{Re}\,z)$ via `circleInversion` produces the explicit non-constant
solution $v(t, z_1) = \sin(t + \mathrm{Re}\,z_1 / \|z_1\|^2)$ of
$v_{tt} = \|z_1\|^4 \Delta v$ on $\mathbb{R} \times (\mathbb{C} \setminus \{0\})$. -/
theorem exists_nonconst_wave2D_circleInversion :
    let v : ℝ → ℂ → ℝ := fun t z₁ ↦ Real.sin (t + z₁.re / ‖z₁‖ ^ 2)
    IsAcousticWaveSolutionOn (fun z₁ : ℂ ↦ ‖z₁‖ ^ 4) v
        (univ ×ˢ {z : ℂ | z ≠ 0}) ∧
      ∃ z₁ z₂ : ℂ, z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ v 0 z₁ ≠ v 0 z₂ := by
  dsimp only
  have hu : IsAcousticWaveSolutionOn (fun _ : ℂ ↦ 1) (fun t z ↦ Real.sin (t + z.re))
      (univ ×ˢ {z : ℂ | z ≠ 0}) := by
    rw [isAcousticWaveSolutionOn_iff]
    rcases isAcousticWaveSolutionOn_iff.mp sin_add_re_isAcousticWaveSolutionOn with ⟨hreg, heq⟩
    exact ⟨hreg.mono (subset_univ _), fun q _ ↦ heq q (mem_univ q)⟩
  have hv' := (wave2D_circleInversion_iff isOpen_univ).mp hu
  have heq_v : (fun t (z₁ : ℂ) ↦ Real.sin (t + (circleInversion z₁).re)) =
      fun t (z₁ : ℂ) ↦ Real.sin (t + z₁.re / ‖z₁‖ ^ 2) := by
    ext t z₁
    rw [(circleInversion_re_im z₁).1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [heq_v] at hv'
  refine ⟨hv', 1, -1, one_ne_zero, neg_ne_zero.mpr one_ne_zero, ?_⟩
  simp only [Complex.neg_re, Complex.one_re, norm_neg, norm_one, one_pow, div_one, zero_add,
    Real.sin_neg]
  intro h
  have hpos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  linarith

end CircleInversionExample

/-! ### 4. Complex Exponential and $v_{tt} = (x_1^2 + y_1^2) \Delta v$ -/

section ComplexExponentialExample

/-- Real and imaginary parts of `Complex.exp` (`\label{Exp}`, lines 423–427):
$e^{x + i y} = e^x \cos y + i e^x \sin y$. -/
theorem exp_plane_re_im (x y : ℝ) :
    (Complex.exp ((x : ℂ) + I * (y : ℂ))).re = Real.exp x * Real.cos y ∧
      (Complex.exp ((x : ℂ) + I * (y : ℂ))).im = Real.exp x * Real.sin y := by
  rw [mul_comm I (y : ℂ), Complex.exp_add_mul_I]
  simp [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Conformality, `\label{Eqfg}` satisfaction, and conformal factor
$f_x^2 + f_y^2 = e^{2 \mathrm{Re}\,z} = \|e^z\|^2$ of `Complex.exp` at every $z \in \mathbb{C}$
(line 429). -/
theorem conformalAt_exp (z : ℂ) :
    ∃ hconf : ConformalAt Complex.exp z,
      IsPlaneConformalHarmonicPairAt Complex.exp z ∧
      conformalFactorAt hconf = Real.exp (2 * z.re) ∧
      conformalFactorAt hconf = ‖Complex.exp z‖ ^ 2 := by
  have hconf : ConformalAt Complex.exp z :=
    Complex.differentiableAt_exp.conformalAt
      (by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero z)
  have hhol := isPlaneConformalHarmonicPairAt_of_differentiableOn_complex isOpen_univ
    Complex.differentiable_exp.differentiableOn (mem_univ z)
  have hfac1 : conformalFactorAt hconf = ‖Complex.exp z‖ ^ 2 := by
    rw [conformalFactorAt_eq_partials hconf, hhol.2.2, Complex.deriv_exp]
  have hfac2 : ‖Complex.exp z‖ ^ 2 = Real.exp (2 * z.re) := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_ofNat]
  exact ⟨hconf, hhol.2.1, hfac1.trans hfac2, hfac1⟩

/-- **Pullback under `Complex.exp`** (`\label{Exp}`, lines 422–434): for any open
$V \subseteq \mathbb{C}$ and open $T \subseteq \mathbb{R}$, if $v$ solves
$v_{tt} = \|z_1\|^2 \Delta v = (x_1^2 + y_1^2)(v_{x_1 x_1} + v_{y_1 y_1})$ on
$T \times V$, then $u(t, z) = v(t, e^z)$ solves the homogeneous wave equation
$u_{tt} = \Delta u$ on $T \times (\exp^{-1}(V))$. -/
theorem wave2D_exp_of_vx {V : Set ℂ} {T : Set ℝ} (hV : IsOpen V) (hT : IsOpen T)
    {v : ℝ → ℂ → ℝ} (hv : IsAcousticWaveSolutionOn (fun z₁ : ℂ ↦ ‖z₁‖ ^ 2) v (T ×ˢ V)) :
    IsAcousticWaveSolutionOn (fun _ : ℂ ↦ 1) (fun t z ↦ v t (Complex.exp z))
      (T ×ˢ (Complex.exp ⁻¹' V)) := by
  refine wave2D_pullback_of_eqfg (hV.preimage Complex.continuous_exp) hV hT (fun _ hz ↦ hz)
    (Complex.contDiff_exp (𝕜 := ℝ) (n := 2)).contDiffOn
    (fun z _ ↦ (conformalAt_exp z).choose_spec.1) (fun z _ ↦ ?_) hv
  rcases conformalAt_exp z with ⟨hconf, _, _, hfac⟩
  rw [one_mul, ← conformalFactorAt_eq_partials hconf, hfac]

/-- **Bidirectional equivalence on the horizontal strip $\{z : |\mathrm{Im}\,z| < \pi\}$ and
`Complex.slitPlane`** (`\label{Exp}`, lines 422–434): $u$ solves $u_{tt} = \Delta u$ on $T
\times \{z \in \mathbb{C} : \mathrm{Im}\,z \in (-\pi, \pi)\}$ iff
$v(t, z_1) = u(t, \log z_1)$ solves $v_{tt} = \|z_1\|^2 \Delta v$ on
$T \times \mathrm{slitPlane}$. -/
theorem wave2D_vx_of_exp_slitPlane {T : Set ℝ} (hT : IsOpen T) {u : ℝ → ℂ → ℝ} :
    IsAcousticWaveSolutionOn (fun _ : ℂ ↦ 1) u (T ×ˢ {z : ℂ | z.im ∈ Ioo (-Real.pi) Real.pi}) ↔
      IsAcousticWaveSolutionOn (fun z₁ : ℂ ↦ ‖z₁‖ ^ 2)
        (fun t z₁ ↦ u t (Complex.log z₁)) (T ×ˢ Complex.slitPlane) := by
  set U : Set ℂ := {z : ℂ | z.im ∈ Ioo (-Real.pi) Real.pi}
  set V : Set ℂ := Complex.slitPlane
  have hU : IsOpen U := isOpen_Ioo.preimage Complex.continuous_im
  have hV : IsOpen V := Complex.isOpen_slitPlane
  have hlog_hol : DifferentiableOn ℂ Complex.log V :=
    fun w hw ↦ (Complex.differentiableAt_log hw).differentiableWithinAt
  have hlog_conf : ∀ w ∈ V, ConformalAt Complex.log w := fun w hw ↦
    (Complex.differentiableAt_log hw).conformalAt
      (by rw [Complex.deriv_log hw]; exact inv_ne_zero (Complex.slitPlane_ne_zero hw))
  have hc : ∀ w (hw : w ∈ V),
      (‖w‖ ^ 2) * conformalFactorAt (hlog_conf w hw) = (fun _ : ℂ ↦ (1 : ℝ)) (Complex.log w) := by
    intro w hw
    rw [conformalFactorAt_eq_partials (hlog_conf w hw),
      (isPlaneConformalHarmonicPairAt_of_differentiableOn_complex hV hlog_hol hw).2.2,
      Complex.deriv_log hw, norm_inv, inv_pow]
    exact mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero hw)))
  exact wave2D_equiv_of_conformalDiffeo (cSq := fun z₁ ↦ ‖z₁‖ ^ 2) (c₁Sq := fun _ ↦ 1)
    hV hU hT (fun _ hw ↦ Complex.expOpenPartialHomeomorph.map_target hw)
    (fun _ hz ↦ Complex.expOpenPartialHomeomorph.map_source hz)
    (fun _ hz ↦ Complex.log_exp hz.1 hz.2.le)
    (fun _ hw ↦ ((isPlaneConformalHarmonicPairAt_of_differentiableOn_complex hV hlog_hol
      hw).1).contDiffWithinAt)
    (Complex.contDiff_exp (𝕜 := ℝ) (n := 2)).contDiffOn hlog_conf
    (fun _ hw ↦ (isPlaneConformalHarmonicPairAt_of_differentiableOn_complex hV hlog_hol hw).2.1)
    (fun z _ ↦ (conformalAt_exp z).choose_spec.1) hc (v := u)

/-- **Concrete non-constant wave witness for `\label{vx}`**: pushing forward
$u(t, z) = \sin(t + \mathrm{Re}\,z)$ via `Complex.log` yields the explicit non-constant solution
$v(t, z_1) = \sin(t + \log \|z_1\|)$ of $v_{tt} = \|z_1\|^2 \Delta v$ on
$\mathbb{R} \times \mathrm{slitPlane}$. -/
theorem exists_nonconst_wave2D_exp_slitPlane :
    let v : ℝ → ℂ → ℝ := fun t z₁ ↦ Real.sin (t + Real.log ‖z₁‖)
    IsAcousticWaveSolutionOn (fun z₁ : ℂ ↦ ‖z₁‖ ^ 2) v (univ ×ˢ Complex.slitPlane) ∧
      ∃ z₁ z₂ : ℂ, z₁ ∈ Complex.slitPlane ∧ z₂ ∈ Complex.slitPlane ∧ v 0 z₁ ≠ v 0 z₂ := by
  dsimp only
  have hu : IsAcousticWaveSolutionOn (fun _ : ℂ ↦ 1) (fun t z ↦ Real.sin (t + z.re))
      (univ ×ˢ {z : ℂ | z.im ∈ Ioo (-Real.pi) Real.pi}) := by
    rw [isAcousticWaveSolutionOn_iff]
    rcases isAcousticWaveSolutionOn_iff.mp sin_add_re_isAcousticWaveSolutionOn with ⟨hreg, heq⟩
    exact ⟨hreg.mono (subset_univ _), fun q _ ↦ heq q (mem_univ q)⟩
  have hv' := (wave2D_vx_of_exp_slitPlane isOpen_univ).mp hu
  have heq_v : (fun t (z₁ : ℂ) ↦ Real.sin (t + (Complex.log z₁).re)) =
      fun t (z₁ : ℂ) ↦ Real.sin (t + Real.log ‖z₁‖) := by ext t z₁; rw [Complex.log_re]
  rw [heq_v] at hv'
  refine ⟨hv', 1, (Real.exp 1 : ℂ), Complex.one_mem_slitPlane,
    Complex.ofReal_mem_slitPlane.mpr (Real.exp_pos 1), ?_⟩
  rw [norm_one, Real.log_one, add_zero, Real.sin_zero, Complex.norm_of_nonneg (Real.exp_pos 1).le,
    Real.log_exp, zero_add]
  exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne

end ComplexExponentialExample

/-! ### 5. Three-Dimensional Kelvin Transformation and Wave Equivalence -/

section KelvinWave3D

/-- Real dimension of `EuclideanSpace ℝ (Fin 3)` is $3$. -/
theorem finrank_euclideanSpace_fin3 :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 :=
  finrank_euclideanSpace_fin

/-- Explicit radial evaluation of `InnerProductSpace.kelvinTransform` on
`EuclideanSpace ℝ (Fin 3)` away from the origin:
$\mathcal{K}[u](x) = \|x\|^{-1} u\bigl(\mathrm{inversion}(0, 1)(x)\bigr) =
  \|x\|^{-1} u\bigl(\|x\|^{-2} x\bigr)$. -/
theorem kelvinTransform_fin3_of_ne_zero (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    InnerProductSpace.kelvinTransform u x =
      ‖x‖⁻¹ * u (inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x) ∧
    InnerProductSpace.kelvinTransform u x =
      ‖x‖⁻¹ * u ((‖x‖ ^ 2)⁻¹ • x) := by
  have hexp : (2 : ℝ) - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = -1 := by
    rw [finrank_euclideanSpace_fin3]; norm_num
  have hrpow : ‖x‖ ^ (-1 : ℝ) = ‖x‖⁻¹ := Real.rpow_neg_one ‖x‖
  exact ⟨by rw [InnerProductSpace.kelvinTransform_of_ne_zero u hx, hexp, hrpow, smul_eq_mul],
    by rw [InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq u hx, hexp, hrpow, smul_eq_mul]⟩

private lemma wave3D_kelvinTransform_forward {T : Set ℝ} (hT : IsOpen T)
    {cSq : EuclideanSpace ℝ (Fin 3) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsAcousticWaveSolutionOn cSq u (T ×ˢ {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0})) :
    IsAcousticWaveSolutionOn
      (fun x₁ : EuclideanSpace ℝ (Fin 3) ↦
        ‖x₁‖ ^ 4 * cSq (inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁))
      (fun t x₁ ↦ InnerProductSpace.kelvinTransform (u t) x₁)
      (T ×ˢ {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0}) := by
  have hU : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} := isOpen_ne
  rw [isAcousticWaveSolutionOn_iff] at hu ⊢
  rcases hu with ⟨hu_reg, hu_eq⟩
  have hK_reg : ContDiffOn ℝ 2
      (Function.uncurry fun t (x₁ : EuclideanSpace ℝ (Fin 3)) ↦
        InnerProductSpace.kelvinTransform (u t) x₁)
      (T ×ˢ {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0}) := by
    intro ⟨t, x₁⟩ ⟨ht, hx₁⟩
    have hx₁_ne : x₁ ≠ 0 := hx₁
    have hι_ne : inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁ ≠ 0 := by simp [hx₁_ne]
    have hmem_ι : (t, inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁) ∈
        T ×ˢ {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} := ⟨ht, hι_ne⟩
    have hu_at_ι : ContDiffAt ℝ 2 (Function.uncurry u)
        (t, inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁) :=
      hu_reg.contDiffAt ((hT.prod hU).mem_nhds hmem_ι)
    have hinv_snd : ContDiffAt ℝ 2
        ((inversion (0 : EuclideanSpace ℝ (Fin 3)) 1) ∘ Prod.snd) (t, x₁) :=
      (contDiffAt_inversion hx₁_ne).comp (t, x₁) contDiffAt_snd
    have hmap : ContDiffAt ℝ 2
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          (p.1, inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 p.2)) (t, x₁) :=
      contDiffAt_fst.prodMk hinv_snd
    have hu_comp : ContDiffAt ℝ 2
        (Function.uncurry u ∘ fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          (p.1, inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 p.2)) (t, x₁) :=
      hu_at_ι.comp (t, x₁) hmap
    have hw : ContDiffAt ℝ 2
        ((fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖⁻¹) ∘ Prod.snd) (t, x₁) :=
      ((contDiffAt_norm ℝ hx₁_ne).inv (norm_ne_zero_iff.mpr hx₁_ne)).comp (t, x₁) contDiffAt_snd
    have heq_nhd :
        (Function.uncurry fun s (y : EuclideanSpace ℝ (Fin 3)) ↦
          InnerProductSpace.kelvinTransform (u s) y) =ᶠ[𝓝 (t, x₁)]
        fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          ((fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖⁻¹) ∘ Prod.snd) p *
            (Function.uncurry u ∘ fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
              (q.1, inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 q.2)) p :=
      Filter.eventually_of_mem ((hT.prod hU).mem_nhds ⟨ht, hx₁⟩) fun ⟨s, y⟩ hp ↦
        (kelvinTransform_fin3_of_ne_zero (u s) hp.2).1
    exact ((hw.mul hu_comp).congr_of_eventuallyEq heq_nhd).contDiffWithinAt
  refine ⟨hK_reg, fun ⟨t, x₁⟩ ⟨ht, hx₁⟩ ↦ ?_⟩
  dsimp only
  have hx₁_ne : x₁ ≠ 0 := hx₁
  have hι_ne : inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁ ≠ 0 := by simp [hx₁_ne]
  have hmem_ι : (t, inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁) ∈
      T ×ˢ {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} := ⟨ht, hι_ne⟩
  have hu_at : ContDiffAt ℝ 2 (Function.uncurry u)
      (t, inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁) :=
    hu_reg.contDiffAt ((hT.prod hU).mem_nhds hmem_ι)
  have hut_time : ContDiffAt ℝ 2
      (fun τ ↦ u τ (inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁)) t :=
    contDiffAt_time_of_uncurry hu_at
  have hd2 : DifferentiableAt ℝ
      (deriv fun τ ↦ u τ (inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁)) t :=
    (hut_time.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have htime : timeDeriv2 (fun s y ↦ InnerProductSpace.kelvinTransform (u s) y) t x₁ =
      ‖x₁‖⁻¹ * timeDeriv2 u t (inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁) := by
    have hfun : (fun τ ↦ InnerProductSpace.kelvinTransform (u τ) x₁) =
        fun τ ↦ ‖x₁‖⁻¹ * u τ (inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁) :=
      funext fun τ ↦ (kelvinTransform_fin3_of_ne_zero (u τ) hx₁_ne).1
    have hd1_eq : (fun s ↦ deriv (fun τ ↦
          ‖x₁‖⁻¹ * u τ (inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁)) s) =ᶠ[𝓝 t]
        fun s ↦ ‖x₁‖⁻¹ * deriv (fun τ ↦
          u τ (inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁)) s :=
      ((hut_time.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)).mono
        fun _ hs ↦ deriv_const_mul ‖x₁‖⁻¹ hs
    rw [timeDeriv2_apply, hfun, hd1_eq.deriv_eq, deriv_const_mul ‖x₁‖⁻¹ hd2, ← timeDeriv2_apply]
  have hlap : Δ (InnerProductSpace.kelvinTransform (u t)) x₁ =
      ‖x₁‖ ^ (-5 : ℝ) * Δ (u t) (inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁) := by
    rw [(contDiffAt_space_of_uncurry hu_at).laplacian_kelvinTransform hx₁_ne,
      finrank_euclideanSpace_fin3]
    norm_num [smul_eq_mul]
  have hrpow5 : ‖x₁‖ ^ 4 * ‖x₁‖ ^ (-5 : ℝ) = ‖x₁‖⁻¹ := by
    rw [← Real.rpow_natCast ‖x₁‖ 4, ← Real.rpow_add (norm_pos_iff.mpr hx₁_ne)]
    norm_num; exact Real.rpow_neg_one ‖x₁‖
  have hts := htime.trans
    (congrArg (‖x₁‖⁻¹ * ·) (hu_eq (t, inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁) ⟨ht, hι_ne⟩))
  dsimp only at hts
  exact hts.trans (by
    change ‖x₁‖⁻¹ * (cSq (inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁) *
        Δ (u t) (inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁)) =
      ‖x₁‖ ^ 4 * cSq (inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁) *
        Δ (InnerProductSpace.kelvinTransform (u t)) x₁
    rw [hlap, ← hrpow5]; ring)

/-- **Three-dimensional Kelvin transformation wave equivalence** (`\label{3Dwave}`,
lines 452–460): for any open time set $T \subseteq \mathbb{R}$, $u$ solves the homogeneous
three-dimensional wave equation $u_{tt} = \Delta u$ on $T \times (\mathbb{R}^3 \setminus \{0\})$
if and only if its spatial Kelvin transform
$v(t, x_1) = \mathcal{K}[u(t)](x_1) = \|x_1\|^{-1} u(t, \|x_1\|^{-2} x_1)$ solves
$v_{tt} = \|x_1\|^4 \Delta v = (x_1^2 + y_1^2 + z_1^2)^2(v_{x_1 x_1} + v_{y_1 y_1} + v_{z_1 z_1})$
on $T \times (\mathbb{R}^3 \setminus \{0\})$. -/
theorem wave3D_kelvinTransform_iff {T : Set ℝ} (hT : IsOpen T)
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} :
    IsAcousticWaveSolutionOn (fun _ ↦ 1) u
        (T ×ˢ {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0}) ↔
      IsAcousticWaveSolutionOn (fun x₁ ↦ ‖x₁‖ ^ 4)
        (fun t x₁ ↦ InnerProductSpace.kelvinTransform (u t) x₁)
        (T ×ˢ {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0}) := by
  constructor
  · intro hu
    simpa only [mul_one] using wave3D_kelvinTransform_forward hT hu
  · intro hv
    have hinv := wave3D_kelvinTransform_forward hT hv
    rw [isAcousticWaveSolutionOn_iff] at hinv ⊢
    rcases hinv with ⟨hKK_reg, hKK_eq⟩
    have heqOn : EqOn
        (Function.uncurry fun t (x : EuclideanSpace ℝ (Fin 3)) ↦
          InnerProductSpace.kelvinTransform (InnerProductSpace.kelvinTransform (u t)) x)
        (Function.uncurry u) (T ×ˢ {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0}) :=
      fun ⟨t, x⟩ hq ↦ InnerProductSpace.kelvinTransform_kelvinTransform_of_ne_zero (u t) hq.2
    refine ⟨hKK_reg.congr heqOn.symm, fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ?_⟩
    dsimp only
    have hx_ne : x ≠ 0 := hx
    have hspeed : ‖x‖ ^ 4 * ‖inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x‖ ^ 4 = 1 := by
      rw [norm_inversion_zero_one, inv_pow]
      exact mul_inv_cancel₀ (pow_ne_zero 4 (norm_ne_zero_iff.mpr hx_ne))
    have heq_t : (fun τ ↦
        InnerProductSpace.kelvinTransform (InnerProductSpace.kelvinTransform (u τ)) x) =
        fun τ ↦ u τ x :=
      funext fun τ ↦ InnerProductSpace.kelvinTransform_kelvinTransform_of_ne_zero (u τ) hx_ne
    have heq_space :
        InnerProductSpace.kelvinTransform (InnerProductSpace.kelvinTransform (u t)) =ᶠ[𝓝 x]
          u t :=
      (eventually_ne_nhds hx_ne).mono fun _ hy ↦
        InnerProductSpace.kelvinTransform_kelvinTransform_of_ne_zero (u t) hy
    have htd : timeDeriv2 (fun s y ↦
        InnerProductSpace.kelvinTransform (InnerProductSpace.kelvinTransform (u s)) y) t x =
        timeDeriv2 u t x := by simp only [timeDeriv2_apply, heq_t]
    have hlap :
        Δ (InnerProductSpace.kelvinTransform (InnerProductSpace.kelvinTransform (u t))) x =
          Δ (u t) x := (laplacian_congr_nhds heq_space).eq_of_nhds
    have heq_pt := hKK_eq (t, x) ⟨ht, hx⟩
    dsimp only at heq_pt
    exact htd.symm.trans (heq_pt.trans (by rw [hspeed, hlap]))

/-- **Counterexample to the uninverted formula $v = u / r$ printed on line 454**: line 454 writes
$x_1 = x / r^2, y_1 = y / r^2, z_1 = z / r^2, v = u / r$ with $r = \|x\| = \|x_1\|^{-1}$, so in
$(t, x_1)$-coordinates $v_{\mathrm{printed}}(t, x_1) = \|x_1\|\,u(t, \|x_1\|^{-2} x_1)$ (instead
of the Kelvin transform $\|x_1\|^{-1} u(t, \|x_1\|^{-2} x_1)$). For the constant solution
$u \equiv 1$ of $u_{tt} = \Delta u$ on $\mathbb{R} \times \mathbb{R}^3$,
$v_{\mathrm{printed}}(t, x_1) = \|x_1\|$ has $(v_{\mathrm{printed}})_{tt} = 0$ while
$\|x_1\|^4 \Delta(\|x_1\|) = 2 \|x_1\|^3 \neq 0$ for all $x_1 \neq 0$, refuting
`IsAcousticWaveSolutionOn (fun x₁ ↦ ‖x₁‖ ^ 4)` on
$\mathbb{R} \times (\mathbb{R}^3 \setminus \{0\})$. -/
theorem not_wave3D_printed_div_norm :
    let u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ 1
    let vPrinted : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun t x₁ ↦ ‖x₁‖ * u t (inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₁)
    IsAcousticWaveSolutionOn (fun _ ↦ 1) u univ ∧
      (∀ t : ℝ, ∀ x₁ : EuclideanSpace ℝ (Fin 3), x₁ ≠ 0 →
        timeDeriv2 vPrinted t x₁ = 0 ∧
          ‖x₁‖ ^ 4 * Δ (vPrinted t) x₁ = 2 * ‖x₁‖ ^ 3 ∧
          timeDeriv2 vPrinted t x₁ ≠ ‖x₁‖ ^ 4 * Δ (vPrinted t) x₁) ∧
      ¬IsAcousticWaveSolutionOn (fun x₁ ↦ ‖x₁‖ ^ 4) vPrinted
        (univ ×ˢ {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0}) := by
  dsimp only
  have hu : IsAcousticWaveSolutionOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ 1)
      (fun _ _ ↦ (1 : ℝ)) univ := by
    rw [isAcousticWaveSolutionOn_iff]
    exact ⟨contDiffOn_const, fun ⟨_, _⟩ _ ↦ by simp [timeDeriv2_apply, laplacian_const]⟩
  have hpt : ∀ t : ℝ, ∀ x₁ : EuclideanSpace ℝ (Fin 3), x₁ ≠ 0 →
      timeDeriv2 (fun _ y ↦ ‖y‖ * 1) t x₁ = 0 ∧
        ‖x₁‖ ^ 4 * Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ * 1) x₁ = 2 * ‖x₁‖ ^ 3 ∧
        timeDeriv2 (fun _ y ↦ ‖y‖ * 1) t x₁ ≠
          ‖x₁‖ ^ 4 * Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ * 1) x₁ := by
    intro t x₁ hx₁
    have ht0 : timeDeriv2 (fun _ (y : EuclideanSpace ℝ (Fin 3)) ↦ ‖y‖ * 1) t x₁ = 0 := by
      simp [timeDeriv2_apply]
    have hlap : Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ * 1) x₁ = 2 * ‖x₁‖⁻¹ := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ * 1) =
          fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ (1 : ℝ) by ext y; simp,
        TauCeti.laplacian_norm_rpow_of_ne 1 hx₁, finrank_euclideanSpace_fin3,
        show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      ring
    have hpos : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁
    have hmul : ‖x₁‖ ^ 4 * (2 * ‖x₁‖⁻¹) = 2 * ‖x₁‖ ^ 3 := by field_simp
    rw [ht0, hlap, hmul]
    exact ⟨rfl, rfl, (by positivity : 0 < 2 * ‖x₁‖ ^ 3).ne⟩
  refine ⟨hu, hpt, fun hsol ↦ ?_⟩
  rw [isAcousticWaveSolutionOn_iff] at hsol
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    norm_num [e₀] at this
  exact (hpt 0 e₀ he₀).2.2 (hsol.2 (0, e₀) ⟨mem_univ 0, he₀⟩)

/-- **Concrete non-constant time-dependent 3D Kelvin wave witness**: the planar wave
$u(t, x) = \sin(t + x_0)$ solves $u_{tt} = \Delta u$ on $\mathbb{R} \times \mathbb{R}^3$, so its
Kelvin transform $v(t, x_1) = \mathcal{K}[u(t)](x_1) = \|x_1\|^{-1} \sin(t + (x_1)_0 / \|x_1\|^2)$
solves $v_{tt} = \|x_1\|^4 \Delta v$ on
$\mathbb{R} \times (\mathbb{R}^3 \setminus \{0\})$ and is genuinely time- and space-dependent. -/
theorem exists_nonconst_wave3D_kelvinTransform :
    let u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦ Real.sin (t + x 0)
    let v : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun t x₁ ↦ InnerProductSpace.kelvinTransform (u t) x₁
    IsAcousticWaveSolutionOn (fun _ ↦ 1) u univ ∧
      IsAcousticWaveSolutionOn (fun x₁ ↦ ‖x₁‖ ^ 4) v
        (univ ×ˢ {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0}) ∧
      (∃ x₁ x₂ : EuclideanSpace ℝ (Fin 3), x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ v 0 x₁ ≠ v 0 x₂) ∧
      (∃ t₁ t₂ : ℝ, ∃ x₁ : EuclideanSpace ℝ (Fin 3), x₁ ≠ 0 ∧ v t₁ x₁ ≠ v t₂ x₁) := by
  dsimp only
  let proj0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm proj0 =
      EuclideanSpace.single 0 1 := by
    apply ext_inner_right ℝ; intro w
    rw [InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_left]
    simp [proj0]
  have hu : IsAcousticWaveSolutionOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ 1)
      (fun t x ↦ Real.sin (t + x 0)) univ :=
    sin_add_clm_isAcousticWaveSolutionOn proj0 (by rw [hdual]; simp [PiLp.norm_single])
  have hu_sub : IsAcousticWaveSolutionOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ 1)
      (fun t x ↦ Real.sin (t + x 0)) (univ ×ˢ {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0}) := by
    rw [isAcousticWaveSolutionOn_iff]
    rcases isAcousticWaveSolutionOn_iff.mp hu with ⟨hreg, heq⟩
    exact ⟨hreg.mono (subset_univ _), fun q _ ↦ heq q (mem_univ q)⟩
  have hv := (wave3D_kelvinTransform_iff isOpen_univ).mp hu_sub
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
  have he₁_ne : e₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₁_norm]; exact one_ne_zero)
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have he₁0 : e₁ 0 = 0 := by simp [e₁]
  refine ⟨hu, hv, ⟨e₀, e₁, he₀_ne, he₁_ne, ?_⟩, ⟨0, -1, e₀, he₀_ne, ?_⟩⟩
  · rw [InnerProductSpace.kelvinTransform_of_norm_eq_one _ he₀_norm,
      InnerProductSpace.kelvinTransform_of_norm_eq_one _ he₁_norm,
      he₀0, he₁0, zero_add, zero_add, Real.sin_zero]
    exact hsin1_pos.ne'
  · rw [InnerProductSpace.kelvinTransform_of_norm_eq_one _ he₀_norm,
      InnerProductSpace.kelvinTransform_of_norm_eq_one _ he₀_norm,
      he₀0, zero_add, neg_add_cancel, Real.sin_zero]
    exact hsin1_pos.ne'

end KelvinWave3D

end Papers.arxiv_2410_13197
