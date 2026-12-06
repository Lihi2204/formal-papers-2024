module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Sharp pointwise estimate of
   $\alpha-$harmonic functions", arXiv:2402.16062, https://arxiv.org/abs/2402.16062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16062.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# $\alpha$-Poisson Kernel PDE, First-Order Derivative Formula, and $\alpha$-Harmonicity

Differentiability, Wirtinger calculus, PDE annihilation, and differentiation under the integral
sign for the $\alpha$-Poisson kernel and $\alpha$-Poisson integral in David Kalaj, *Sharp
pointwise estimate of $\alpha$-harmonic functions* (`arXiv:2402.16062`), proved under standard
Lean axioms:

1. Real-valued Wirtinger derivative identities, conjugation rules, and Schwarz symmetry
   $\partial_{\bar z} \partial_z = \partial_z \partial_{\bar z}$ on $C^2$ functions, yielding
   preservation of `IsAlphaHarmonic` under conjugation and taking the real part.
2. $C^2$-smoothness of the $\alpha$-Poisson kernel $K_\alpha$ on `Complex.openUnitDisk`, explicit
   formulas for $\partial_z K_\alpha$ and $\partial_{\bar z} K_\alpha$, the exact kernel gradient
   identity for $2\partial_{\bar z}(K_\alpha(z\bar\zeta))$, and verification that
   $T_\alpha[w \mapsto K_\alpha(w\bar\zeta)](z) = 0$.
3. Differentiation under the integral sign for $P_\alpha[f^\ast]$: explicit Fréchet derivative
   `hasFDerivAt_alphaPoissonIntegral` and `fderiv_alphaPoissonIntegral_apply`, the Hölder gradient
   bound `norm_fderiv_alphaPoissonIntegral_le`, and $\alpha$-harmonicity
   `isAlphaHarmonic_alphaPoissonIntegral`.

## Main declarations

* `Papers.arxiv_2402_16062.planarWirtingerDeriv_ofReal_eq_star_bar`,
  `Papers.arxiv_2402_16062.fderiv_ofReal_apply`,
  `Papers.arxiv_2402_16062.planarWirtingerDerivBar_planarWirtingerDeriv_eq`,
  `Papers.arxiv_2402_16062.IsAlphaHarmonic.conj`,
  `Papers.arxiv_2402_16062.IsAlphaHarmonic.re`.
* `Papers.arxiv_2402_16062.contDiffOn_alphaPoissonKernel`,
  `Papers.arxiv_2402_16062.planarWirtingerDeriv_alphaPoissonKernel`,
  `Papers.arxiv_2402_16062.planarWirtingerDerivBar_alphaPoissonKernel`,
  `Papers.arxiv_2402_16062.two_mul_planarWirtingerDerivBar_alphaPoissonKernel_mul_star`,
  `Papers.arxiv_2402_16062.alphaHarmonicOp_alphaPoissonKernel`.
* `Papers.arxiv_2402_16062.hasFDerivAt_alphaPoissonIntegral`,
  `Papers.arxiv_2402_16062.fderiv_alphaPoissonIntegral_apply`,
  `Papers.arxiv_2402_16062.norm_fderiv_alphaPoissonIntegral_le`,
  `Papers.arxiv_2402_16062.isAlphaHarmonic_alphaPoissonIntegral`.

## Source correspondence

* `main.tex` (`arXiv:2402.16062`):
  - Section 1:
    `contDiffOn_alphaPoissonKernel`, `alphaHarmonicOp_alphaPoissonKernel`,
    `isAlphaHarmonic_alphaPoissonIntegral`.
  - Section 2, Proof of Theorem 1.2 (`\label{weget}` and display at line 282):
    `two_mul_planarWirtingerDerivBar_alphaPoissonKernel_mul_star`,
    `hasFDerivAt_alphaPoissonIntegral`, `fderiv_alphaPoissonIntegral_apply`,
    `norm_fderiv_alphaPoissonIntegral_le`.
  - Section 2, Schwarz lemma reduction to real-valued $\alpha$-harmonic functions:
    `IsAlphaHarmonic.conj`, `IsAlphaHarmonic.re`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2402_16062

/-! ### 1. Wirtinger Calculus Helpers, Conjugation, and Schwarz Symmetry -/

section WirtingerSymmetry

private def mulLeftCLM (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ

private lemma mulLeftCLM_apply (c v : ℂ) : mulLeftCLM c v = c * v := by
  simp [mulLeftCLM]

private def wirtingerCLM : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (mulLeftCLM (2 : ℂ)⁻¹).comp
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) -
      (mulLeftCLM I).comp (ContinuousLinearMap.apply ℝ ℂ I))

private def wirtingerBarCLM : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (mulLeftCLM (2 : ℂ)⁻¹).comp
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) +
      (mulLeftCLM I).comp (ContinuousLinearMap.apply ℝ ℂ I))

private lemma wirtingerCLM_apply (T : ℂ →L[ℝ] ℂ) :
    wirtingerCLM T = (2 : ℂ)⁻¹ * (T 1 - I * T I) := by
  simp [wirtingerCLM, mulLeftCLM_apply]; ring

private lemma wirtingerBarCLM_apply (T : ℂ →L[ℝ] ℂ) :
    wirtingerBarCLM T = (2 : ℂ)⁻¹ * (T 1 + I * T I) := by
  simp [wirtingerBarCLM, mulLeftCLM_apply]; ring

private lemma planarWirtingerDeriv_const_mul {c : ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    planarWirtingerDeriv (fun w ↦ c * f w) z = c * planarWirtingerDeriv f z := by
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv,
    show (fun w ↦ c * f w) = c • f from rfl, fderiv_const_smul hf]
  simp only [smul_apply, smul_eq_mul]; ring

private lemma planarWirtingerDerivBar_const_mul {c : ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    planarWirtingerDerivBar (fun w ↦ c * f w) z = c * planarWirtingerDerivBar f z := by
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
    show (fun w ↦ c * f w) = c • f from rfl, fderiv_const_smul hf]
  simp only [smul_apply, smul_eq_mul]; ring

private lemma planarWirtingerDeriv_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDeriv (fun w ↦ f w * g w) z =
      f z * planarWirtingerDeriv g z + g z * planarWirtingerDeriv f z := by
  have hmul : HasFDerivAt (fun w ↦ f w * g w)
      (f z • fderiv ℝ g z + g z • fderiv ℝ f z) z :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv,
    planarWirtingerDeriv_eq_fderiv, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma planarWirtingerDerivBar_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDerivBar (fun w ↦ f w * g w) z =
      f z * planarWirtingerDerivBar g z + g z * planarWirtingerDerivBar f z := by
  have hmul : HasFDerivAt (fun w ↦ f w * g w)
      (f z • fderiv ℝ g z + g z • fderiv ℝ f z) z :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
    planarWirtingerDerivBar_eq_fderiv, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma planarWirtingerDerivBar_comp_mul_const {f : ℂ → ℂ} {c z : ℂ}
    (hf : DifferentiableAt ℝ f (z * c)) :
    planarWirtingerDerivBar (fun w ↦ f (w * c)) z =
      star c * planarWirtingerDerivBar f (z * c) := by
  let M : ℂ →L[ℝ] ℂ := mulLeftCLM c
  have hmul : HasFDerivAt (fun w : ℂ ↦ w * c) M z := by
    have hM : (fun w : ℂ ↦ w * c) = fun w ↦ M w := by
      ext w; simp [M, mulLeftCLM_apply, mul_comm]
    rw [hM]; exact M.hasFDerivAt
  have hcomp : fderiv ℝ (fun w ↦ f (w * c)) z = (fderiv ℝ f (z * c)).comp M :=
    (hf.hasFDerivAt.comp (f := fun w : ℂ ↦ w * c) z hmul).fderiv
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hcomp]
  simp only [ContinuousLinearMap.comp_apply, M, mulLeftCLM_apply, mul_one]
  have hC : fderiv ℝ f (z * c) c =
      planarWirtingerDeriv f (z * c) * c + planarWirtingerDerivBar f (z * c) * star c := by
    simpa [RCLike.star_def] using
      fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f (z * c) c
  have hCI : fderiv ℝ f (z * c) (c * I) =
      planarWirtingerDeriv f (z * c) * (c * I) +
        planarWirtingerDerivBar f (z * c) * star (c * I) := by
    simpa [RCLike.star_def] using
      fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f (z * c) (c * I)
  rw [hC, hCI]
  simp only [star_mul', RCLike.star_def, conj_I, ← planarWirtingerDerivBar_eq_fderiv]
  ring_nf
  rw [I_sq]
  ring

private lemma planarWirtingerDeriv_ofReal_rpow {φ : ℂ → ℝ} {p : ℝ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hpos : 0 < φ z) :
    planarWirtingerDeriv (fun w ↦ ((φ w ^ p : ℝ) : ℂ)) z =
      ((p * φ z ^ (p - 1) : ℝ) : ℂ) * planarWirtingerDeriv (fun w ↦ (φ w : ℂ)) z := by
  have h1 : HasFDerivAt (fun w ↦ (φ w : ℂ)) (ofRealCLM.comp (fderiv ℝ φ z)) z :=
    ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt
  have hr : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * φ z ^ (p - 1)) (φ z) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have h2 : HasFDerivAt (fun w ↦ ((φ w ^ p : ℝ) : ℂ))
      (ofRealCLM.comp ((p * φ z ^ (p - 1)) • fderiv ℝ φ z)) z :=
    ofRealCLM.hasFDerivAt.comp z (hr.comp_hasFDerivAt z hφ.hasFDerivAt)
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ofRealCLM_apply, smul_eq_mul, ofReal_mul]
  ring

private lemma planarWirtingerDerivBar_ofReal_rpow {φ : ℂ → ℝ} {p : ℝ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hpos : 0 < φ z) :
    planarWirtingerDerivBar (fun w ↦ ((φ w ^ p : ℝ) : ℂ)) z =
      ((p * φ z ^ (p - 1) : ℝ) : ℂ) * planarWirtingerDerivBar (fun w ↦ (φ w : ℂ)) z := by
  have h1 : HasFDerivAt (fun w ↦ (φ w : ℂ)) (ofRealCLM.comp (fderiv ℝ φ z)) z :=
    ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt
  have hr : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * φ z ^ (p - 1)) (φ z) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have h2 : HasFDerivAt (fun w ↦ ((φ w ^ p : ℝ) : ℂ))
      (ofRealCLM.comp ((p * φ z ^ (p - 1)) • fderiv ℝ φ z)) z :=
    ofRealCLM.hasFDerivAt.comp z (hr.comp_hasFDerivAt z hφ.hasFDerivAt)
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ofRealCLM_apply, smul_eq_mul, ofReal_mul]
  ring

/-- For a real-valued function $g : \mathbb{C} \to \mathbb{R}$, its Wirtinger derivatives satisfy
$\partial_z g = \overline{\partial_{\bar z} g}$. -/
theorem planarWirtingerDeriv_ofReal_eq_star_bar (g : ℂ → ℝ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ (g w : ℂ)) z =
      star (planarWirtingerDerivBar (fun w ↦ (g w : ℂ)) z) := by
  by_cases hg : DifferentiableAt ℝ g z
  · have hfd : fderiv ℝ (fun w ↦ (g w : ℂ)) z = ofRealCLM.comp (fderiv ℝ g z) :=
      (ofRealCLM.hasFDerivAt.comp z hg.hasFDerivAt).fderiv
    rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hfd]
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, RCLike.star_def,
      map_mul, map_add, map_inv₀, map_ofNat, conj_ofReal, conj_I]
    ring
  · have hG : ¬ DifferentiableAt ℝ (fun w ↦ (g w : ℂ)) z := by
      intro h
      exact hg (by simpa [Function.comp_def] using reCLM.differentiableAt.comp z h)
    rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
      fderiv_zero_of_not_differentiableAt hG]
    simp

/-- Real-valued directional derivative formula: for $g : \mathbb{C} \to \mathbb{R}$,
$Dg(z)h = \Re(2\partial_{\bar z} g(z)\,\bar h)$. -/
theorem fderiv_ofReal_apply (g : ℂ → ℝ) (z h : ℂ) :
    fderiv ℝ (fun w ↦ (g w : ℂ)) z h =
      ((2 * planarWirtingerDerivBar (fun w ↦ (g w : ℂ)) z * star h).re : ℂ) := by
  rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
    planarWirtingerDeriv_ofReal_eq_star_bar]
  set b : ℂ := planarWirtingerDerivBar (fun u ↦ (g u : ℂ)) z
  apply Complex.ext
  · simp [RCLike.star_def]; ring
  · simp [RCLike.star_def]; ring

/-- Conjugation rule for $\partial_z$: $\partial_z(\overline{f}) = \overline{\partial_{\bar z} f}$.
-/
theorem planarWirtingerDeriv_conj_comp (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ conj (f w)) z = conj (planarWirtingerDerivBar f z) := by
  by_cases hf : DifferentiableAt ℝ f z
  · have hfd : fderiv ℝ (fun w ↦ conj (f w)) z =
        conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) :=
      (conjCLE.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
    rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hfd]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
      map_mul, map_add, map_inv₀, map_ofNat, conj_I]
    ring
  · have hfc : ¬ DifferentiableAt ℝ (fun w ↦ conj (f w)) z := by
      intro h
      exact hf (by simpa [Function.comp_def] using conjCLE.differentiableAt.comp z h)
    rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
      fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hfc]
    simp

/-- Conjugation rule for $\partial_{\bar z}$:
$\partial_{\bar z}(\overline{f}) = \overline{\partial_z f}$. -/
theorem planarWirtingerDerivBar_conj_comp (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ conj (f w)) z = conj (planarWirtingerDeriv f z) := by
  by_cases hf : DifferentiableAt ℝ f z
  · have hfd : fderiv ℝ (fun w ↦ conj (f w)) z =
        conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) :=
      (conjCLE.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
    rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hfd]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
      map_mul, map_sub, map_inv₀, map_ofNat, conj_I]
    ring
  · have hfc : ¬ DifferentiableAt ℝ (fun w ↦ conj (f w)) z := by
      intro h
      exact hf (by simpa [Function.comp_def] using conjCLE.differentiableAt.comp z h)
    rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDeriv_eq_fderiv,
      fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hfc]
    simp

/-- Schwarz symmetry of mixed Wirtinger derivatives on $C^2$ functions:
$\partial_{\bar z}\partial_z f(z) = \partial_z\partial_{\bar z} f(z)$. -/
theorem planarWirtingerDerivBar_planarWirtingerDeriv_eq {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    planarWirtingerDerivBar (planarWirtingerDeriv f) z =
      planarWirtingerDeriv (planarWirtingerDerivBar f) z := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ f) z 1 I = fderiv ℝ (fderiv ℝ f) z I 1 :=
    (hf.isSymmSndFDerivAt (by simp)).eq 1 I
  have hdz_eq : planarWirtingerDeriv f = fun w ↦ wirtingerCLM (fderiv ℝ f w) := by
    ext w; rw [planarWirtingerDeriv_eq_fderiv, wirtingerCLM_apply]
  have hdzbar_eq : planarWirtingerDerivBar f = fun w ↦ wirtingerBarCLM (fderiv ℝ f w) := by
    ext w; rw [planarWirtingerDerivBar_eq_fderiv, wirtingerBarCLM_apply]
  have h1 : fderiv ℝ (planarWirtingerDeriv f) z =
      wirtingerCLM.comp (fderiv ℝ (fderiv ℝ f) z) := by
    rw [hdz_eq]
    exact (wirtingerCLM.hasFDerivAt.comp z hf'.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (planarWirtingerDerivBar f) z =
      wirtingerBarCLM.comp (fderiv ℝ (fderiv ℝ f) z) := by
    rw [hdzbar_eq]
    exact (wirtingerBarCLM.hasFDerivAt.comp z hf'.hasFDerivAt).fderiv
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDeriv_eq_fderiv, h1, h2]
  simp only [ContinuousLinearMap.comp_apply, wirtingerCLM_apply, wirtingerBarCLM_apply, hsymm]
  ring

/-- Conjugation equivariance of the $\alpha$-harmonic operator on $C^2$ functions:
$T_\alpha[\overline{f}](z) = \overline{T_\alpha[f](z)}$. -/
theorem alphaHarmonicOp_conj (α : ℝ) {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    alphaHarmonicOp α (fun w ↦ conj (f w)) z = conj (alphaHarmonicOp α f z) := by
  have hbar_fun : planarWirtingerDerivBar (fun w ↦ conj (f w)) =
      fun w ↦ conj (planarWirtingerDeriv f w) :=
    funext (planarWirtingerDerivBar_conj_comp f)
  rw [alphaHarmonicOp_def, alphaHarmonicOp_def,
    planarWirtingerDeriv_conj_comp, planarWirtingerDerivBar_conj_comp,
    hbar_fun, planarWirtingerDeriv_conj_comp,
    planarWirtingerDerivBar_planarWirtingerDeriv_eq hf]
  simp only [map_add, map_mul, map_neg, conj_ofReal, RCLike.star_def, conj_conj]
  ring

/-- The complex conjugate of an $\alpha$-harmonic function is $\alpha$-harmonic. -/
theorem IsAlphaHarmonic.conj {α : ℝ} {f : ℂ → ℂ} (hf : IsAlphaHarmonic α f) :
    IsAlphaHarmonic α (fun z ↦ conj (f z)) := by
  rw [isAlphaHarmonic_iff]
  refine ⟨conjCLE.contDiff.comp_contDiffOn hf.contDiffOn, fun z hz ↦ ?_⟩
  rw [alphaHarmonicOp_conj α (hf.contDiffOn.contDiffAt (isOpen_openUnitDisk.mem_nhds hz)),
    hf.op_eq_zero hz, map_zero]

/-- The real part of an $\alpha$-harmonic function is $\alpha$-harmonic. -/
theorem IsAlphaHarmonic.re {α : ℝ} {f : ℂ → ℂ} (hf : IsAlphaHarmonic α f) :
    IsAlphaHarmonic α (fun z ↦ ((f z).re : ℂ)) := by
  have hre : (fun z ↦ ((f z).re : ℂ)) = fun z ↦ (2 : ℂ)⁻¹ * (f z + conj (f z)) := by
    ext z
    rw [Complex.add_conj]
    push_cast
    ring
  rw [hre]
  exact (hf.add hf.conj).smul (2 : ℂ)⁻¹

end WirtingerSymmetry

/-! ### 2. Smoothness, Wirtinger Derivatives, and PDE for the $\alpha$-Poisson Kernel -/

section KernelDerivatives

private lemma differentiableAt_one_sub_norm_sq (z : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ ↦ 1 - ‖w‖ ^ 2) z := by
  have h : (fun w : ℂ ↦ 1 - ‖w‖ ^ 2) = fun w ↦ 1 - (w.re ^ 2 + w.im ^ 2) := by
    ext w; rw [← normSq_eq_norm_sq, normSq_apply]; ring
  rw [h]
  exact (differentiableAt_const _).sub
    ((reCLM.differentiableAt.pow 2).add (imCLM.differentiableAt.pow 2))

private lemma differentiableAt_norm_sq_one_sub (z : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ ↦ ‖1 - w‖ ^ 2) z := by
  have h : (fun w : ℂ ↦ ‖1 - w‖ ^ 2) = fun w ↦ (1 - w.re) ^ 2 + (-w.im) ^ 2 := by
    ext w; rw [← normSq_eq_norm_sq, normSq_apply]; simp [sub_re, sub_im]; ring
  rw [h]
  exact (((differentiableAt_const _).sub reCLM.differentiableAt).pow 2).add
    (imCLM.differentiableAt.neg.pow 2)

private lemma ofReal_one_sub_norm_sq (w : ℂ) : ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) = 1 - w * star w := by
  rw [RCLike.star_def, mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

private lemma ofReal_norm_sq_one_sub (w : ℂ) :
    ((‖1 - w‖ ^ 2 : ℝ) : ℂ) = (1 - w) * (1 - star w) := by
  rw [RCLike.star_def, show 1 - conj w = conj (1 - w) from by simp,
    mul_conj, Complex.normSq_eq_norm_sq]

private lemma hasFDerivAt_one_sub_mul_star (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ 1 - w * star w)
      (-((mulLeftCLM z).comp conjCLE.toContinuousLinearMap + mulLeftCLM (star z))) z := by
  have hid : HasFDerivAt (fun w : ℂ ↦ w) (ContinuousLinearMap.id ℝ ℂ) z := hasFDerivAt_id z
  have hconj : HasFDerivAt (fun w : ℂ ↦ star w) conjCLE.toContinuousLinearMap z :=
    conjCLE.hasFDerivAt
  convert (hasFDerivAt_const (1 : ℂ) z).sub (hid.mul hconj) using 1
  ext v; simp [mulLeftCLM_apply, mul_comm]

private lemma planarWirtingerDeriv_one_sub_norm_sq (z : ℂ) :
    planarWirtingerDeriv (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z = -star z := by
  have h : (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) = fun w ↦ 1 - w * star w :=
    funext ofReal_one_sub_norm_sq
  rw [h, planarWirtingerDeriv_eq_fderiv, (hasFDerivAt_one_sub_mul_star z).fderiv]
  simp [RCLike.star_def, mulLeftCLM_apply]
  ring_nf
  rw [I_sq]
  ring

private lemma planarWirtingerDerivBar_one_sub_norm_sq (z : ℂ) :
    planarWirtingerDerivBar (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z = -z := by
  have h : (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) = fun w ↦ 1 - w * star w :=
    funext ofReal_one_sub_norm_sq
  rw [h, planarWirtingerDerivBar_eq_fderiv, (hasFDerivAt_one_sub_mul_star z).fderiv]
  simp [RCLike.star_def, mulLeftCLM_apply]
  ring_nf
  rw [I_sq]
  ring

private lemma planarWirtingerDeriv_norm_sq_one_sub (z : ℂ) :
    planarWirtingerDeriv (fun w : ℂ ↦ ((‖1 - w‖ ^ 2 : ℝ) : ℂ)) z = -(1 - star z) := by
  have h : (fun w : ℂ ↦ ((‖1 - w‖ ^ 2 : ℝ) : ℂ)) = fun w ↦ (1 - w) * (1 - star w) :=
    funext ofReal_norm_sq_one_sub
  rw [h, planarWirtingerDeriv_mul (f := fun w : ℂ ↦ 1 - w) (g := fun w : ℂ ↦ 1 - star w)
    ((differentiableAt_const 1).sub differentiableAt_id)
    ((differentiableAt_const 1).sub conjCLE.differentiableAt)]
  have hd1 : planarWirtingerDeriv (fun w : ℂ ↦ 1 - w) z = -1 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      convert (hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z) using 1
      · ext w; simp
      · ring
    exact planarWirtingerDeriv_of_hasDerivAt h1
  have hd2 : planarWirtingerDeriv (fun w : ℂ ↦ 1 - star w) z = 0 := by
    have h2 : HasFDerivAt (fun w : ℂ ↦ 1 - star w) (-conjCLE.toContinuousLinearMap) z := by
      convert (hasFDerivAt_const (1 : ℂ) z).sub conjCLE.hasFDerivAt using 1
      · ext v; simp
      · simp
    rw [planarWirtingerDeriv_eq_fderiv, h2.fderiv]
    simp
  rw [hd1, hd2]; ring

private lemma planarWirtingerDerivBar_norm_sq_one_sub (z : ℂ) :
    planarWirtingerDerivBar (fun w : ℂ ↦ ((‖1 - w‖ ^ 2 : ℝ) : ℂ)) z = -(1 - z) := by
  have h : (fun w : ℂ ↦ ((‖1 - w‖ ^ 2 : ℝ) : ℂ)) = fun w ↦ (1 - w) * (1 - star w) :=
    funext ofReal_norm_sq_one_sub
  rw [h, planarWirtingerDerivBar_mul (f := fun w : ℂ ↦ 1 - w) (g := fun w : ℂ ↦ 1 - star w)
    ((differentiableAt_const 1).sub differentiableAt_id)
    ((differentiableAt_const 1).sub conjCLE.differentiableAt)]
  have hd1 : planarWirtingerDerivBar (fun w : ℂ ↦ 1 - w) z = 0 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      convert (hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z) using 1
      · ext w; simp
      · ring
    exact planarWirtingerDerivBar_of_hasDerivAt h1
  have hd2 : planarWirtingerDerivBar (fun w : ℂ ↦ 1 - star w) z = -1 := by
    have h2 : HasFDerivAt (fun w : ℂ ↦ 1 - star w) (-conjCLE.toContinuousLinearMap) z := by
      convert (hasFDerivAt_const (1 : ℂ) z).sub conjCLE.hasFDerivAt using 1
      · ext v; simp
      · simp
    rw [planarWirtingerDerivBar_eq_fderiv, h2.fderiv]
    simp; ring
  rw [hd1, hd2]; ring

private lemma alphaPoissonKernel_eq_rpow_norm_sq (α : ℝ) (z : ℂ) :
    (alphaPoissonKernel α z : ℂ) =
      (alphaPoissonNormConst α : ℂ) *
        (((1 - ‖z‖ ^ 2) ^ (α + 1) : ℝ) : ℂ) *
        (((‖1 - z‖ ^ 2) ^ (-(α / 2 + 1)) : ℝ) : ℂ) := by
  have hexp : (2 : ℝ) * (-(α / 2 + 1)) = -(α + 2) := by ring
  rw [alphaPoissonKernel_def, ← Real.rpow_two ‖1 - z‖,
    ← Real.rpow_mul (norm_nonneg _), hexp, Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
  push_cast; ring

/-- The $\alpha$-Poisson kernel $z \mapsto K_\alpha(z)$ is $C^2$ on `Complex.openUnitDisk`. -/
theorem contDiffOn_alphaPoissonKernel (α : ℝ) :
    ContDiffOn ℝ 2 (fun z ↦ (alphaPoissonKernel α z : ℂ)) openUnitDisk := by
  have heq : EqOn (fun z ↦ (alphaPoissonKernel α z : ℂ))
      (fun z ↦ (alphaPoissonNormConst α : ℂ) *
        (((1 - ‖z‖ ^ 2) ^ (α + 1) : ℝ) : ℂ) *
        (((‖1 - z‖ ^ 2) ^ (-(α / 2 + 1)) : ℝ) : ℂ)) openUnitDisk :=
    fun z _ ↦ alphaPoissonKernel_eq_rpow_norm_sq α z
  refine ContDiffOn.congr ?_ heq
  have hu : ContDiffOn ℝ 2 (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) openUnitDisk := by
    have h : (fun w : ℂ ↦ 1 - ‖w‖ ^ 2) = fun w ↦ 1 - (w.re ^ 2 + w.im ^ 2) := by
      ext w; rw [← normSq_eq_norm_sq, normSq_apply]; ring
    rw [h]
    exact contDiffOn_const.sub ((reCLM.contDiff.contDiffOn.pow 2).add
      (imCLM.contDiff.contDiffOn.pow 2))
  have hv : ContDiffOn ℝ 2 (fun z : ℂ ↦ ‖1 - z‖ ^ 2) openUnitDisk := by
    have h : (fun w : ℂ ↦ ‖1 - w‖ ^ 2) = fun w ↦ (1 - w.re) ^ 2 + (-w.im) ^ 2 := by
      ext w; rw [← normSq_eq_norm_sq, normSq_apply]; simp [sub_re, sub_im]; ring
    rw [h]
    exact ((contDiffOn_const.sub reCLM.contDiff.contDiffOn).pow 2).add
      ((imCLM.contDiff.contDiffOn.neg).pow 2)
  have hu_pos : ∀ z ∈ openUnitDisk, 1 - ‖z‖ ^ 2 ≠ 0 := by
    intro z hz; rw [mem_openUnitDisk_iff] at hz; nlinarith [norm_nonneg z]
  have hv_pos : ∀ z ∈ openUnitDisk, ‖1 - z‖ ^ 2 ≠ 0 := by
    intro z hz; rw [mem_openUnitDisk_iff] at hz
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by rintro rfl; norm_num at hz)))
  exact (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn
    (hu.rpow_const_of_ne hu_pos))).mul
    (ofRealCLM.contDiff.comp_contDiffOn (hv.rpow_const_of_ne hv_pos))

private lemma one_sub_norm_sq_pos_of_mem_openUnitDisk {z : ℂ} (hz : z ∈ openUnitDisk) :
    0 < 1 - ‖z‖ ^ 2 := by
  have hz' : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  nlinarith [norm_nonneg z]

private lemma norm_sq_one_sub_pos_of_mem_openUnitDisk {z : ℂ} (hz : z ∈ openUnitDisk) :
    0 < ‖1 - z‖ ^ 2 := by
  have hz' : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hz')
  exact sq_pos_of_pos (norm_pos_iff.mpr hz1)

private lemma differentiableAt_one_sub_norm_sq_rpow (p : ℝ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    DifferentiableAt ℝ (fun w : ℂ ↦ (((1 - ‖w‖ ^ 2) ^ p : ℝ) : ℂ)) z :=
  ofRealCLM.differentiableAt.comp z
    ((differentiableAt_one_sub_norm_sq z).rpow_const
      (Or.inl (one_sub_norm_sq_pos_of_mem_openUnitDisk hz).ne'))

private lemma differentiableAt_norm_sq_one_sub_rpow (p : ℝ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    DifferentiableAt ℝ (fun w : ℂ ↦ (((‖1 - w‖ ^ 2) ^ p : ℝ) : ℂ)) z :=
  ofRealCLM.differentiableAt.comp z
    ((differentiableAt_norm_sq_one_sub z).rpow_const
      (Or.inl (norm_sq_one_sub_pos_of_mem_openUnitDisk hz).ne'))

/-- Explicit formula for the Wirtinger derivative $\partial_z K_\alpha(z)$ on $\mathbb{D}$. -/
theorem planarWirtingerDeriv_alphaPoissonKernel (α : ℝ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDeriv (fun w ↦ (alphaPoissonKernel α w : ℂ)) z =
      (alphaPoissonNormConst α : ℂ) *
        (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) *
        (((‖1 - z‖ ^ 2) ^ (-(α / 2 + 2)) : ℝ) : ℂ) *
        (-((α + 1 : ℝ) : ℂ) * star z * ((‖1 - z‖ ^ 2 : ℝ) : ℂ) +
          ((α / 2 + 1 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - star z)) := by
  have hu := one_sub_norm_sq_pos_of_mem_openUnitDisk hz
  have hv := norm_sq_one_sub_pos_of_mem_openUnitDisk hz
  let A : ℂ → ℂ := fun w ↦ (((1 - ‖w‖ ^ 2) ^ (α + 1) : ℝ) : ℂ)
  let B : ℂ → ℂ := fun w ↦ (((‖1 - w‖ ^ 2) ^ (-(α / 2 + 1)) : ℝ) : ℂ)
  have hA_diff : DifferentiableAt ℝ A z := differentiableAt_one_sub_norm_sq_rpow (α + 1) hz
  have hB_diff : DifferentiableAt ℝ B z := differentiableAt_norm_sq_one_sub_rpow (-(α / 2 + 1)) hz
  have hA_dz : planarWirtingerDeriv A z =
      (((α + 1) * (1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) * (-star z) := by
    simpa [A, add_sub_cancel_right] using
      (planarWirtingerDeriv_ofReal_rpow (differentiableAt_one_sub_norm_sq z) hu).trans (by
        rw [planarWirtingerDeriv_one_sub_norm_sq]; simp)
  have hB_dz : planarWirtingerDeriv B z =
      ((-(α / 2 + 1) * (‖1 - z‖ ^ 2) ^ (-(α / 2 + 2)) : ℝ) : ℂ) * (-(1 - star z)) := by
    have hexp : -(α / 2 + 1) - 1 = -(α / 2 + 2) := by ring
    rw [show B = fun w ↦ (((‖1 - w‖ ^ 2) ^ (-(α / 2 + 1)) : ℝ) : ℂ) from rfl,
      planarWirtingerDeriv_ofReal_rpow (differentiableAt_norm_sq_one_sub z) hv,
      planarWirtingerDeriv_norm_sq_one_sub, hexp]
  have hAB : (fun w ↦ (alphaPoissonKernel α w : ℂ)) =
      fun w ↦ (alphaPoissonNormConst α : ℂ) * (A w * B w) := by
    ext w; rw [alphaPoissonKernel_eq_rpow_norm_sq]; ring
  rw [hAB, planarWirtingerDeriv_const_mul (f := fun w ↦ A w * B w) (hA_diff.mul hB_diff),
    planarWirtingerDeriv_mul hA_diff hB_diff, hA_dz, hB_dz]
  have hu_pow : (((1 - ‖z‖ ^ 2) ^ (α + 1) : ℝ) : ℂ) =
      (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Real.rpow_add hu, Real.rpow_one]; push_cast; rfl
  have hv_pow : (((‖1 - z‖ ^ 2) ^ (-(α / 2 + 1)) : ℝ) : ℂ) =
      (((‖1 - z‖ ^ 2) ^ (-(α / 2 + 2)) : ℝ) : ℂ) * ((‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
    rw [show -(α / 2 + 1) = -(α / 2 + 2) + 1 by ring, Real.rpow_add hv, Real.rpow_one]
    push_cast; rfl
  simp only [A, B]
  rw [hu_pow, hv_pow]
  push_cast
  ring

/-- Explicit formula for the Wirtinger derivative $\partial_{\bar z} K_\alpha(z)$ on $\mathbb{D}$.
-/
theorem planarWirtingerDerivBar_alphaPoissonKernel (α : ℝ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α w : ℂ)) z =
      (alphaPoissonNormConst α : ℂ) *
        (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) *
        (((‖1 - z‖ ^ 2) ^ (-(α / 2 + 2)) : ℝ) : ℂ) *
        (-((α + 1 : ℝ) : ℂ) * z * ((‖1 - z‖ ^ 2 : ℝ) : ℂ) +
          ((α / 2 + 1 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - z)) := by
  have hu := one_sub_norm_sq_pos_of_mem_openUnitDisk hz
  have hv := norm_sq_one_sub_pos_of_mem_openUnitDisk hz
  let A : ℂ → ℂ := fun w ↦ (((1 - ‖w‖ ^ 2) ^ (α + 1) : ℝ) : ℂ)
  let B : ℂ → ℂ := fun w ↦ (((‖1 - w‖ ^ 2) ^ (-(α / 2 + 1)) : ℝ) : ℂ)
  have hA_diff : DifferentiableAt ℝ A z := differentiableAt_one_sub_norm_sq_rpow (α + 1) hz
  have hB_diff : DifferentiableAt ℝ B z := differentiableAt_norm_sq_one_sub_rpow (-(α / 2 + 1)) hz
  have hA_dzbar : planarWirtingerDerivBar A z =
      (((α + 1) * (1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) * (-z) := by
    simpa [A, add_sub_cancel_right] using
      (planarWirtingerDerivBar_ofReal_rpow (differentiableAt_one_sub_norm_sq z) hu).trans (by
        rw [planarWirtingerDerivBar_one_sub_norm_sq]; simp)
  have hB_dzbar : planarWirtingerDerivBar B z =
      ((-(α / 2 + 1) * (‖1 - z‖ ^ 2) ^ (-(α / 2 + 2)) : ℝ) : ℂ) * (-(1 - z)) := by
    have hexp : -(α / 2 + 1) - 1 = -(α / 2 + 2) := by ring
    rw [show B = fun w ↦ (((‖1 - w‖ ^ 2) ^ (-(α / 2 + 1)) : ℝ) : ℂ) from rfl,
      planarWirtingerDerivBar_ofReal_rpow (differentiableAt_norm_sq_one_sub z) hv,
      planarWirtingerDerivBar_norm_sq_one_sub, hexp]
  have hAB : (fun w ↦ (alphaPoissonKernel α w : ℂ)) =
      fun w ↦ (alphaPoissonNormConst α : ℂ) * (A w * B w) := by
    ext w; rw [alphaPoissonKernel_eq_rpow_norm_sq]; ring
  rw [hAB, planarWirtingerDerivBar_const_mul (f := fun w ↦ A w * B w) (hA_diff.mul hB_diff),
    planarWirtingerDerivBar_mul hA_diff hB_diff, hA_dzbar, hB_dzbar]
  have hu_pow : (((1 - ‖z‖ ^ 2) ^ (α + 1) : ℝ) : ℂ) =
      (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Real.rpow_add hu, Real.rpow_one]; push_cast; rfl
  have hv_pow : (((‖1 - z‖ ^ 2) ^ (-(α / 2 + 1)) : ℝ) : ℂ) =
      (((‖1 - z‖ ^ 2) ^ (-(α / 2 + 2)) : ℝ) : ℂ) * ((‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
    rw [show -(α / 2 + 1) = -(α / 2 + 2) + 1 by ring, Real.rpow_add hv, Real.rpow_one]
    push_cast; rfl
  simp only [A, B]
  rw [hu_pow, hv_pow]
  push_cast
  ring

/-- Closed-form complex gradient of the rotated $\alpha$-Poisson kernel: for $z \in \mathbb{D}$
and $\zeta \in \mathbb{T}$,
$$2\partial_{\bar z}(K_\alpha(z \bar\zeta)) =
  \frac{c_\alpha (1 - |z|^2)^\alpha (2(1 + \alpha)z - \zeta(2 + \alpha + \alpha|z|^2))}
    {|1 - z\bar\zeta|^{\alpha + 2}(\bar z \zeta - 1)}.$$ -/
theorem two_mul_planarWirtingerDerivBar_alphaPoissonKernel_mul_star (α : ℝ)
    {z ζ : ℂ} (hz : z ∈ openUnitDisk) (hζ : ζ ∈ unitCircleSet) :
    2 * planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z =
      ((alphaPoissonNormConst α * (1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) *
        (((2 * (1 + α) : ℝ) : ℂ) * z - ζ * ((2 + α + α * ‖z‖ ^ 2 : ℝ) : ℂ)) /
        (((‖1 - z * star ζ‖ ^ (α + 2) : ℝ) : ℂ) * (star z * ζ - 1)) := by
  have hζ_norm : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
  have hstar_norm : ‖star ζ‖ = 1 := by simp [hζ_norm]
  have hζ_mul : ζ * star ζ = 1 := by
    rw [RCLike.star_def, mul_conj, Complex.normSq_eq_norm_sq, hζ_norm]; simp
  set u : ℂ := z * star ζ
  have hu_norm : ‖u‖ = ‖z‖ := by simp [u, hζ_norm]
  have hu : u ∈ openUnitDisk := by
    rw [mem_openUnitDisk_iff, hu_norm]
    exact mem_openUnitDisk_iff.mp hz
  have hdiff : DifferentiableAt ℝ (fun w ↦ (alphaPoissonKernel α w : ℂ)) u :=
    ((contDiffOn_alphaPoissonKernel α).contDiffAt
      (isOpen_openUnitDisk.mem_nhds hu)).differentiableAt (by norm_num)
  have h1u_pos : 0 < ‖1 - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun heq ↦ by
    have := mem_openUnitDisk_iff.mp hu
    rw [← heq, norm_one] at this
    exact lt_irrefl 1 this))
  have hden1 : (((‖1 - u‖ ^ (α + 2) : ℝ) : ℂ)) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h1u_pos _).ne'
  have hden2 : star z * ζ - 1 ≠ 0 := sub_ne_zero.mpr (fun heq ↦ by
    have hnorm : ‖star z * ζ‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, norm_star, hζ_norm, mul_one] at hnorm
    linarith [mem_openUnitDisk_iff.mp hz])
  have hrpow_mul :
      ((‖1 - u‖ ^ 2) ^ (-(α / 2 + 2)) : ℝ) * (‖1 - u‖ ^ (α + 2)) = (‖1 - u‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_two ‖1 - u‖, ← Real.rpow_mul h1u_pos.le, ← Real.rpow_add h1u_pos,
      show (2 : ℝ) * -(α / 2 + 2) + (α + 2) = -(2 : ℝ) by ring,
      Real.rpow_neg h1u_pos.le, Real.rpow_two]
  have hinv_cancel :
      ((((‖1 - u‖ ^ 2) ^ (-(α / 2 + 2)) : ℝ) : ℂ) * (((‖1 - u‖ ^ (α + 2) : ℝ) : ℂ))) *
        ((‖1 - u‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, hrpow_mul, ← ofReal_mul, inv_mul_cancel₀ (sq_pos_of_pos h1u_pos).ne',
      ofReal_one]
  have hstar_u : star u = star z * ζ := by simp [u, mul_comm]
  have hnormsq_u : ((‖1 - u‖ ^ 2 : ℝ) : ℂ) = -(1 - u) * (star z * ζ - 1) := by
    rw [ofReal_norm_sq_one_sub, hstar_u]; ring
  rw [eq_div_iff (mul_ne_zero hden1 hden2),
    planarWirtingerDerivBar_comp_mul_const hdiff, star_star,
    planarWirtingerDerivBar_alphaPoissonKernel α hu, hu_norm]
  have hfactor :
      (-((α + 1 : ℝ) : ℂ) * u * ((‖1 - u‖ ^ 2 : ℝ) : ℂ) +
        ((α / 2 + 1 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - u)) * (star z * ζ - 1) =
      ((‖1 - u‖ ^ 2 : ℝ) : ℂ) *
        (((α + 1 : ℝ) : ℂ) * u * (1 - star z * ζ) -
          ((α / 2 + 1 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) := by
    rw [hnormsq_u]; ring
  have hpoly :
      2 * ζ * (((α + 1 : ℝ) : ℂ) * u * (1 - star z * ζ) -
          ((α / 2 + 1 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) =
        (((2 * (1 + α) : ℝ) : ℂ) * z - ζ * ((2 + α + α * ‖z‖ ^ 2 : ℝ) : ℂ)) := by
    have hzu : ζ * u = z := by
      dsimp only [u]; rw [← mul_assoc, mul_comm ζ z, mul_assoc, hζ_mul, mul_one]
    have hzz : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      rw [RCLike.star_def, mul_conj, Complex.normSq_eq_norm_sq]
    have hzz' : ((‖z‖ : ℂ) ^ 2) = z * star z := by
      simpa [ofReal_pow] using hzz
    push_cast
    rw [hzz']
    linear_combination (2 * ((α : ℂ) + 1) * (1 - star z * ζ)) * hzu
  have hmain :
      2 * (ζ * ((alphaPoissonNormConst α : ℂ) * (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) *
        (((‖1 - u‖ ^ 2) ^ (-(α / 2 + 2)) : ℝ) : ℂ) *
        (-((α + 1 : ℝ) : ℂ) * u * ((‖1 - u‖ ^ 2 : ℝ) : ℂ) +
          ((α / 2 + 1 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - u)))) *
        ((((‖1 - u‖ ^ (α + 2) : ℝ) : ℂ)) * (star z * ζ - 1)) =
      (alphaPoissonNormConst α : ℂ) * (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) *
        ((((‖1 - u‖ ^ 2) ^ (-(α / 2 + 2)) : ℝ) : ℂ) * (((‖1 - u‖ ^ (α + 2) : ℝ) : ℂ)) *
          ((‖1 - u‖ ^ 2 : ℝ) : ℂ)) *
        (2 * ζ * (((α + 1 : ℝ) : ℂ) * u * (1 - star z * ζ) -
          ((α / 2 + 1 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ))) := by
    linear_combination
      (2 * ζ * (alphaPoissonNormConst α : ℂ) * (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) *
        (((‖1 - u‖ ^ 2) ^ (-(α / 2 + 2)) : ℝ) : ℂ) * (((‖1 - u‖ ^ (α + 2) : ℝ) : ℂ))) * hfactor
  rw [hmain, hinv_cancel, mul_one, hpoly, ← ofReal_mul]

private lemma planarWirtingerDeriv_planarWirtingerDerivBar_alphaPoissonKernel
    (α : ℝ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDeriv (planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α w : ℂ))) z =
      (alphaPoissonNormConst α : ℂ) *
        (((1 - ‖z‖ ^ 2) ^ (α - 1) : ℝ) : ℂ) *
        (((‖1 - z‖ ^ 2) ^ (-(α / 2 + 3)) : ℝ) : ℂ) *
        ((α ^ 2 / 4 : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * ((‖1 - z‖ ^ 2 : ℝ) : ℂ) ^ 2 -
          (α / 2 : ℂ) * ((‖1 - z‖ ^ 2 : ℝ) : ℂ) *
            (z * (-((α + 1 : ℝ) : ℂ) * star z * ((‖1 - z‖ ^ 2 : ℝ) : ℂ) +
              ((α / 2 + 1 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - star z)) +
             star z * (-((α + 1 : ℝ) : ℂ) * z * ((‖1 - z‖ ^ 2 : ℝ) : ℂ) +
              ((α / 2 + 1 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - z)))) := by
  have hu := one_sub_norm_sq_pos_of_mem_openUnitDisk hz
  have hv := norm_sq_one_sub_pos_of_mem_openUnitDisk hz
  let A : ℂ → ℂ := fun w ↦ (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ)
  let B : ℂ → ℂ := fun w ↦ (((‖1 - w‖ ^ 2) ^ (-(α / 2 + 2)) : ℝ) : ℂ)
  let P : ℂ → ℂ := fun w ↦
    -((α + 1 : ℝ) : ℂ) * w * ((‖1 - w‖ ^ 2 : ℝ) : ℂ) +
      ((α / 2 + 1 : ℝ) : ℂ) * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (1 - w)
  have heq : planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α w : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ (alphaPoissonNormConst α : ℂ) * (A w * (B w * P w)) := by
    filter_upwards [isOpen_openUnitDisk.mem_nhds hz] with w hw
    rw [planarWirtingerDerivBar_alphaPoissonKernel α hw]
    simp only [A, B, P]; ring
  have hA_diff : DifferentiableAt ℝ A z := differentiableAt_one_sub_norm_sq_rpow α hz
  have hB_diff : DifferentiableAt ℝ B z := differentiableAt_norm_sq_one_sub_rpow (-(α / 2 + 2)) hz
  have h1 : DifferentiableAt ℝ (fun w ↦ ((‖1 - w‖ ^ 2 : ℝ) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z (differentiableAt_norm_sq_one_sub z)
  have h2 : DifferentiableAt ℝ (fun w ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z (differentiableAt_one_sub_norm_sq z)
  have hP1_diff : DifferentiableAt ℝ
      (fun w ↦ -((α + 1 : ℝ) : ℂ) * w * ((‖1 - w‖ ^ 2 : ℝ) : ℂ)) z :=
    ((differentiableAt_const _).mul differentiableAt_id).mul h1
  have hP2_diff : DifferentiableAt ℝ
      (fun w ↦ ((α / 2 + 1 : ℝ) : ℂ) * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (1 - w)) z :=
    ((differentiableAt_const _).mul h2).mul ((differentiableAt_const 1).sub differentiableAt_id)
  have hP_diff : DifferentiableAt ℝ P z := hP1_diff.add hP2_diff
  have hA_dz : planarWirtingerDeriv A z =
      ((α * (1 - ‖z‖ ^ 2) ^ (α - 1) : ℝ) : ℂ) * (-star z) := by
    rw [show A = fun w ↦ (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ) from rfl,
      planarWirtingerDeriv_ofReal_rpow (differentiableAt_one_sub_norm_sq z) hu,
      planarWirtingerDeriv_one_sub_norm_sq]
  have hB_dz : planarWirtingerDeriv B z =
      ((-(α / 2 + 2) * (‖1 - z‖ ^ 2) ^ (-(α / 2 + 3)) : ℝ) : ℂ) * (-(1 - star z)) := by
    have hexp : -(α / 2 + 2) - 1 = -(α / 2 + 3) := by ring
    rw [show B = fun w ↦ (((‖1 - w‖ ^ 2) ^ (-(α / 2 + 2)) : ℝ) : ℂ) from rfl,
      planarWirtingerDeriv_ofReal_rpow (differentiableAt_norm_sq_one_sub z) hv,
      planarWirtingerDeriv_norm_sq_one_sub, hexp]
  have hP_dz : planarWirtingerDeriv P z =
      -((α + 1 : ℝ) : ℂ) * (1 * ((‖1 - z‖ ^ 2 : ℝ) : ℂ) + z * (-(1 - star z))) +
        ((α / 2 + 1 : ℝ) : ℂ) * ((-star z) * (1 - z) + ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (-1)) := by
    have hid : planarWirtingerDeriv (fun w : ℂ ↦ w) z = 1 := planarWirtingerDeriv_id z
    have h1sub : planarWirtingerDeriv (fun w : ℂ ↦ 1 - w) z = -1 := by
      have hd : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
        convert (hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z) using 1
        · ext w; simp
        · ring
      exact planarWirtingerDeriv_of_hasDerivAt hd
    have hP1 : planarWirtingerDeriv
        (fun w ↦ -((α + 1 : ℝ) : ℂ) * w * ((‖1 - w‖ ^ 2 : ℝ) : ℂ)) z =
        -((α + 1 : ℝ) : ℂ) * (1 * ((‖1 - z‖ ^ 2 : ℝ) : ℂ) + z * (-(1 - star z))) := by
      rw [show (fun w ↦ -((α + 1 : ℝ) : ℂ) * w * ((‖1 - w‖ ^ 2 : ℝ) : ℂ)) =
          fun w ↦ (-((α + 1 : ℝ) : ℂ)) * (w * ((‖1 - w‖ ^ 2 : ℝ) : ℂ)) from by ext; ring,
        planarWirtingerDeriv_const_mul (f := fun w ↦ w * ((‖1 - w‖ ^ 2 : ℝ) : ℂ))
          (differentiableAt_id.mul h1),
        planarWirtingerDeriv_mul (f := fun w : ℂ ↦ w) (g := fun w ↦ ((‖1 - w‖ ^ 2 : ℝ) : ℂ))
          differentiableAt_id h1,
        hid, planarWirtingerDeriv_norm_sq_one_sub]
      ring
    have hP2 : planarWirtingerDeriv
        (fun w ↦ ((α / 2 + 1 : ℝ) : ℂ) * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (1 - w)) z =
        ((α / 2 + 1 : ℝ) : ℂ) * ((-star z) * (1 - z) + ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (-1)) := by
      rw [show (fun w ↦ ((α / 2 + 1 : ℝ) : ℂ) * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (1 - w)) =
          fun w ↦ ((α / 2 + 1 : ℝ) : ℂ) * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (1 - w)) from by ext; ring,
        planarWirtingerDeriv_const_mul (f := fun w ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (1 - w))
          (h2.mul ((differentiableAt_const 1).sub differentiableAt_id)),
        planarWirtingerDeriv_mul (f := fun w ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) (g := fun w ↦ 1 - w)
          h2 ((differentiableAt_const 1).sub differentiableAt_id),
        h1sub, planarWirtingerDeriv_one_sub_norm_sq]
      ring
    rw [show P = fun w ↦ (-((α + 1 : ℝ) : ℂ) * w * ((‖1 - w‖ ^ 2 : ℝ) : ℂ)) +
        (((α / 2 + 1 : ℝ) : ℂ) * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (1 - w)) from rfl,
      planarWirtingerDeriv_add hP1_diff hP2_diff, hP1, hP2]
  rw [heq.planarWirtingerDeriv,
    planarWirtingerDeriv_const_mul (f := fun w ↦ A w * (B w * P w))
      (hA_diff.mul (hB_diff.mul hP_diff)),
    planarWirtingerDeriv_mul (f := A) (g := fun w ↦ B w * P w) hA_diff (hB_diff.mul hP_diff),
    planarWirtingerDeriv_mul (f := B) (g := P) hB_diff hP_diff, hA_dz, hB_dz, hP_dz]
  have hu_pow_real : (1 - ‖z‖ ^ 2) ^ α = (1 - ‖z‖ ^ 2) ^ (α - 1) * (1 - ‖z‖ ^ 2) := by
    rw [← Real.rpow_add_one hu.ne', sub_add_cancel]
  have hu_pow : (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) =
      (((1 - ‖z‖ ^ 2) ^ (α - 1) : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [hu_pow_real]; push_cast; rfl
  have hv_pow : (((‖1 - z‖ ^ 2) ^ (-(α / 2 + 2)) : ℝ) : ℂ) =
      (((‖1 - z‖ ^ 2) ^ (-(α / 2 + 3)) : ℝ) : ℂ) * ((‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
    rw [show -(α / 2 + 2) = -(α / 2 + 3) + 1 by ring, Real.rpow_add hv, Real.rpow_one]
    push_cast; rfl
  simp only [A, B, P]
  rw [hu_pow, hv_pow, ofReal_one_sub_norm_sq, ofReal_norm_sq_one_sub]
  push_cast
  ring

private lemma alphaHarmonicOp_alphaPoissonKernel_one (α : ℝ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    alphaHarmonicOp α (fun w ↦ (alphaPoissonKernel α w : ℂ)) z = 0 := by
  have hu := one_sub_norm_sq_pos_of_mem_openUnitDisk hz
  have hv := norm_sq_one_sub_pos_of_mem_openUnitDisk hz
  rw [alphaHarmonicOp_def, alphaPoissonKernel_eq_rpow_norm_sq,
    planarWirtingerDeriv_alphaPoissonKernel α hz,
    planarWirtingerDerivBar_alphaPoissonKernel α hz,
    planarWirtingerDeriv_planarWirtingerDerivBar_alphaPoissonKernel α hz]
  have h1 : (1 - ‖z‖ ^ 2) ^ (-α - 1) * (1 - ‖z‖ ^ 2) ^ (α + 1) = 1 := by
    rw [← Real.rpow_add hu]; simp
  have h2 : (1 - ‖z‖ ^ 2) ^ (-α - 1) * (1 - ‖z‖ ^ 2) ^ α = (1 - ‖z‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_add hu, show (-α - 1) + α = -1 by ring, Real.rpow_neg hu.le, Real.rpow_one]
  have h3 : (1 - ‖z‖ ^ 2) ^ (-α) * (1 - ‖z‖ ^ 2) ^ (α - 1) = (1 - ‖z‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_add hu, show (-α) + (α - 1) = -1 by ring, Real.rpow_neg hu.le, Real.rpow_one]
  have hv_split : (‖1 - z‖ ^ 2) ^ (-(α / 2 + 1)) =
      (‖1 - z‖ ^ 2) ^ (-(α / 2 + 3)) * (‖1 - z‖ ^ 2) ^ 2 := by
    rw [← Real.rpow_natCast (‖1 - z‖ ^ 2) 2, ← Real.rpow_add hv]
    congr 1; ring
  have hv_split2 : (‖1 - z‖ ^ 2) ^ (-(α / 2 + 2)) =
      (‖1 - z‖ ^ 2) ^ (-(α / 2 + 3)) * (‖1 - z‖ ^ 2) := by
    rw [show -(α / 2 + 2) = -(α / 2 + 3) + 1 by ring, Real.rpow_add hv, Real.rpow_one]
  have hc1 : ((((1 - ‖z‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) *
      (((1 - ‖z‖ ^ 2) ^ (α + 1) : ℝ) : ℂ)) = 1 := by
    rw [← ofReal_mul, h1, ofReal_one]
  have hc2 : ((((1 - ‖z‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) *
      (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ)) = (((1 - ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [← ofReal_mul, h2]
  have hc3 : ((((1 - ‖z‖ ^ 2) ^ (-α) : ℝ) : ℂ) *
      (((1 - ‖z‖ ^ 2) ^ (α - 1) : ℝ) : ℂ)) = (((1 - ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [← ofReal_mul, h3]
  have h_common : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (((1 - ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, mul_inv_cancel₀ hu.ne', ofReal_one]
  rw [hv_split, hv_split2]
  push_cast at hc1 hc2 hc3 h_common ⊢
  set c : ℂ := (alphaPoissonNormConst α : ℂ)
  set v3 : ℂ := (((‖1 - z‖ ^ 2) ^ (-(α / 2 + 3)) : ℝ) : ℂ)
  set uC : ℂ := 1 - (‖z‖ : ℂ) ^ 2
  set vC : ℂ := (‖1 - z‖ : ℂ) ^ 2
  set X : ℂ :=
    z * (-((α : ℂ) + 1) * star z * vC + ((α : ℂ) / 2 + 1) * uC * (1 - star z)) +
      star z * (-((α : ℂ) + 1) * z * vC + ((α : ℂ) / 2 + 1) * uC * (1 - z))
  linear_combination
    (-(c * ((α : ℂ) ^ 2 / 4) * v3 * vC ^ 2)) * hc1 +
    (c * ((α : ℂ) / 2) * v3 * vC * X) * hc2 +
    (c * v3 * (((α : ℂ) ^ 2 / 4) * uC * vC ^ 2 - ((α : ℂ) / 2) * vC * X)) * hc3 +
    (c * v3 * ((α : ℂ) ^ 2 / 4) * vC ^ 2) * h_common

/-- The rotated $\alpha$-Poisson kernel $w \mapsto K_\alpha(w \bar\zeta)$ is annihilated by
$T_\alpha$ on $\mathbb{D}$ for every $\zeta \in \mathbb{T}$. -/
theorem alphaHarmonicOp_alphaPoissonKernel (α : ℝ) {z ζ : ℂ}
    (hz : z ∈ openUnitDisk) (hζ : ζ ∈ unitCircleSet) :
    alphaHarmonicOp α (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z = 0 := by
  have hstar_norm : ‖star ζ‖ = 1 := by
    simpa [norm_star] using mem_unitCircleSet_iff.mp hζ
  have hmem : z * star ζ ∈ openUnitDisk := by
    rw [mem_openUnitDisk_iff, norm_mul, hstar_norm, mul_one]
    exact mem_openUnitDisk_iff.mp hz
  have hcont : ContDiffAt ℝ 2 (fun w ↦ (alphaPoissonKernel α w : ℂ)) (z * star ζ) :=
    (contDiffOn_alphaPoissonKernel α).contDiffAt (isOpen_openUnitDisk.mem_nhds hmem)
  rw [alphaHarmonicOp_comp_mul_unit α hstar_norm hcont]
  exact alphaHarmonicOp_alphaPoissonKernel_one α hmem

end KernelDerivatives

/-! ### 3. Differentiation Under the Integral, Gradient Bound, and $\alpha$-Harmonicity -/

section PoissonIntegralPDE

private def alphaKernelPair (α : ℝ) (p : ℂ × ℂ) : ℂ :=
  (alphaPoissonKernel α (p.1 * star p.2) : ℂ)

private def alphaKernelOpenDomain : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | p.1 * star p.2 ∈ openUnitDisk}

private lemma isOpen_alphaKernelOpenDomain : IsOpen alphaKernelOpenDomain :=
  isOpen_openUnitDisk.preimage (continuous_fst.mul (conjCLE.continuous.comp continuous_snd))

private lemma contDiffOn_alphaKernelPair (α : ℝ) :
    ContDiffOn ℝ 2 (alphaKernelPair α) alphaKernelOpenDomain := by
  have hmul : ContDiff ℝ 2 (fun p : ℂ × ℂ ↦ p.1 * star p.2) :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.mul
      (conjCLE.toContinuousLinearMap.contDiff.comp (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff)
  exact (contDiffOn_alphaPoissonKernel α).comp hmul.contDiffOn (fun _ hp ↦ hp)

private def alphaKernelD1 (α : ℝ) (w ζ : ℂ) : ℂ →L[ℝ] ℂ :=
  (fderiv ℝ (alphaKernelPair α) (w, ζ)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)

private lemma differentiableAt_alphaKernelPair_fst (α : ℝ) {w ζ : ℂ}
    (hp : (w, ζ) ∈ alphaKernelOpenDomain) :
    DifferentiableAt ℝ (fun u ↦ alphaKernelPair α (u, ζ)) w := by
  have hdiff : DifferentiableAt ℝ (alphaKernelPair α) (w, ζ) :=
    ((contDiffOn_alphaKernelPair α).contDiffAt
      (isOpen_alphaKernelOpenDomain.mem_nhds hp)).differentiableAt (by norm_num)
  have hinl : HasFDerivAt (fun u : ℂ ↦ (u, ζ)) (ContinuousLinearMap.inl ℝ ℂ ℂ) w := by
    convert (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt.add_const ((0 : ℂ), ζ) using 1
    ext u <;> simp
  exact (hdiff.hasFDerivAt.comp (f := fun u : ℂ ↦ (u, ζ)) w hinl).differentiableAt

private lemma fderiv_alphaKernelPair_fst (α : ℝ) {w ζ : ℂ}
    (hp : (w, ζ) ∈ alphaKernelOpenDomain) :
    fderiv ℝ (fun u ↦ alphaKernelPair α (u, ζ)) w = alphaKernelD1 α w ζ := by
  have hdiff : DifferentiableAt ℝ (alphaKernelPair α) (w, ζ) :=
    ((contDiffOn_alphaKernelPair α).contDiffAt
      (isOpen_alphaKernelOpenDomain.mem_nhds hp)).differentiableAt (by norm_num)
  have hinl : HasFDerivAt (fun u : ℂ ↦ (u, ζ)) (ContinuousLinearMap.inl ℝ ℂ ℂ) w := by
    convert (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt.add_const ((0 : ℂ), ζ) using 1
    ext u <;> simp
  exact (hdiff.hasFDerivAt.comp (f := fun u : ℂ ↦ (u, ζ)) w hinl).fderiv

private lemma contDiffOn_alphaKernelD1 (α : ℝ) :
    ContDiffOn ℝ 1 (fun p : ℂ × ℂ ↦ alphaKernelD1 α p.1 p.2) alphaKernelOpenDomain := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ (alphaKernelPair α)) alphaKernelOpenDomain := fun p hp ↦
    (((contDiffOn_alphaKernelPair α).contDiffAt
      (isOpen_alphaKernelOpenDomain.mem_nhds hp)).fderiv_right (m := 1) le_rfl).contDiffWithinAt
  have hcompL : ContDiff ℝ 1
      (fun L : (ℂ × ℂ) →L[ℝ] ℂ ↦ L.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) :=
    ((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℂ).flip
      (ContinuousLinearMap.inl ℝ ℂ ℂ)).contDiff
  exact hcompL.comp_contDiffOn hfd

private def alphaKernelD2 (α : ℝ) (w ζ : ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (fderiv ℝ (fun p : ℂ × ℂ ↦ alphaKernelD1 α p.1 p.2) (w, ζ)).comp
    (ContinuousLinearMap.inl ℝ ℂ ℂ)

private lemma differentiableAt_alphaKernelD1_fst (α : ℝ) {w ζ : ℂ}
    (hp : (w, ζ) ∈ alphaKernelOpenDomain) :
    DifferentiableAt ℝ (fun u ↦ alphaKernelD1 α u ζ) w := by
  have hdiff : DifferentiableAt ℝ (fun p : ℂ × ℂ ↦ alphaKernelD1 α p.1 p.2) (w, ζ) :=
    ((contDiffOn_alphaKernelD1 α).contDiffAt
      (isOpen_alphaKernelOpenDomain.mem_nhds hp)).differentiableAt one_ne_zero
  have hinl : HasFDerivAt (fun u : ℂ ↦ (u, ζ)) (ContinuousLinearMap.inl ℝ ℂ ℂ) w := by
    convert (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt.add_const ((0 : ℂ), ζ) using 1
    ext u <;> simp
  exact (hdiff.hasFDerivAt.comp (f := fun u : ℂ ↦ (u, ζ)) w hinl).differentiableAt

private lemma fderiv_alphaKernelD1_fst (α : ℝ) {w ζ : ℂ} (hp : (w, ζ) ∈ alphaKernelOpenDomain) :
    fderiv ℝ (fun u ↦ alphaKernelD1 α u ζ) w = alphaKernelD2 α w ζ := by
  have hdiff : DifferentiableAt ℝ (fun p : ℂ × ℂ ↦ alphaKernelD1 α p.1 p.2) (w, ζ) :=
    ((contDiffOn_alphaKernelD1 α).contDiffAt
      (isOpen_alphaKernelOpenDomain.mem_nhds hp)).differentiableAt one_ne_zero
  have hinl : HasFDerivAt (fun u : ℂ ↦ (u, ζ)) (ContinuousLinearMap.inl ℝ ℂ ℂ) w := by
    convert (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt.add_const ((0 : ℂ), ζ) using 1
    ext u <;> simp
  exact (hdiff.hasFDerivAt.comp (f := fun u : ℂ ↦ (u, ζ)) w hinl).fderiv

private lemma continuousOn_alphaKernelD2 (α : ℝ) :
    ContinuousOn (fun p : ℂ × ℂ ↦ alphaKernelD2 α p.1 p.2) alphaKernelOpenDomain := by
  have hfd : ContinuousOn (fderiv ℝ (fun p : ℂ × ℂ ↦ alphaKernelD1 α p.1 p.2))
      alphaKernelOpenDomain := fun p hp ↦
    (((contDiffOn_alphaKernelD1 α).contDiffAt
      (isOpen_alphaKernelOpenDomain.mem_nhds hp)).fderiv_right
      (m := 0) le_rfl).continuousAt.continuousWithinAt
  exact ((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) (ℂ →L[ℝ] ℂ)).flip
    (ContinuousLinearMap.inl ℝ ℂ ℂ)).continuous.comp_continuousOn hfd

private lemma mem_alphaKernelOpenDomain_of_mem_disk_circle {z ζ : ℂ}
    (hz : z ∈ openUnitDisk) (hζ : ζ ∈ unitCircleSet) :
    (z, ζ) ∈ alphaKernelOpenDomain := by
  simp only [alphaKernelOpenDomain, mem_ofPred_eq, mem_openUnitDisk_iff, norm_mul, norm_star,
    mem_unitCircleSet_iff.mp hζ, mul_one]
  exact mem_openUnitDisk_iff.mp hz

private lemma aestronglyMeasurable_of_continuousOn_unitCircleSet {E : Type*}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] {g : ℂ → E}
    (hg : ContinuousOn g unitCircleSet) :
    AEStronglyMeasurable g unitCircleMeasure := by
  have hsub : AEStronglyMeasurable g (unitCircleMeasure.restrict unitCircleSet) :=
    hg.aestronglyMeasurable measurableSet_unitCircleSet
  rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_unitCircleSet] at hsub

/-- Continuity in $\zeta \in \mathbb{T}$ of $\partial_{\bar z}(K_\alpha(z\bar\zeta))$ for fixed
$z \in \mathbb{D}$. -/
theorem continuousOn_planarWirtingerDerivBar_alphaPoissonKernel_mul_star (α : ℝ)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ContinuousOn
      (fun ζ ↦ planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z)
      unitCircleSet := by
  have hcont : ContinuousOn (fun ζ ↦ wirtingerBarCLM (alphaKernelD1 α z ζ)) unitCircleSet :=
    wirtingerBarCLM.continuous.comp_continuousOn
      ((contDiffOn_alphaKernelD1 α).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun ζ hζ ↦ mem_alphaKernelOpenDomain_of_mem_disk_circle hz hζ)
  refine hcont.congr fun ζ hζ ↦ ?_
  have hmem := mem_alphaKernelOpenDomain_of_mem_disk_circle hz hζ
  dsimp only
  rw [planarWirtingerDerivBar_eq_fderiv, show (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) =
      fun w ↦ alphaKernelPair α (w, ζ) from rfl,
    fderiv_alphaKernelPair_fst α hmem, wirtingerBarCLM_apply]

/-- For every $z \in \mathbb{D}$, $u \in \mathbb{C}$, and $q \in [0, \infty]$, the real kernel
directional derivative $\zeta \mapsto \Re(2\partial_{\bar z}(K_\alpha(z\bar\zeta))\,u)$ lies in
$L^q(\mathbb{T})$. -/
theorem memLp_realDeriv_alphaPoissonKernel (α : ℝ) (q : ℝ≥0∞) {z : ℂ} (hz : z ∈ openUnitDisk)
    (u : ℂ) :
    MemLp (fun ζ ↦ (((2 * planarWirtingerDerivBar
      (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z * u).re : ℝ) : ℂ))
      q unitCircleMeasure := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hcont : ContinuousOn (fun ζ ↦ (((2 * planarWirtingerDerivBar
      (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z * u).re : ℝ) : ℂ)) unitCircleSet :=
    ofRealCLM.continuous.comp_continuousOn
      (reCLM.continuous.comp_continuousOn
        (((continuousOn_const.mul
          (continuousOn_planarWirtingerDerivBar_alphaPoissonKernel_mul_star α hz)).mul
          continuousOn_const)))
  obtain ⟨C, hC⟩ := isCompact_unitCircleSet.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound (aestronglyMeasurable_of_continuousOn_unitCircleSet hcont) C ?_
  filter_upwards [ae_mem_unitCircleSet] with ζ hζ
  exact hC ζ hζ

/-- For every $z \in \mathbb{D}$ and $u \in \mathbb{C}$, the real kernel directional derivative
$\zeta \mapsto \Re(2\partial_{\bar z}(K_\alpha(z\bar\zeta))\,u)$ is integrable against
`Complex.unitCircleMeasure`. -/
theorem integrable_realDeriv_alphaPoissonKernel (α : ℝ) {z : ℂ} (hz : z ∈ openUnitDisk) (u : ℂ) :
    Integrable (fun ζ ↦ (((2 * planarWirtingerDerivBar
      (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z * u).re : ℝ) : ℂ))
      unitCircleMeasure :=
  memLp_one_iff_integrable.mp (memLp_realDeriv_alphaPoissonKernel α 1 hz u)

private lemma integrable_smul_fderiv_alphaPoissonKernel (α : ℝ) {f : ℂ → ℂ}
    (hf : Integrable f unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    Integrable (fun ζ ↦ f ζ • fderiv ℝ (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z)
      unitCircleMeasure := by
  have hcont : ContinuousOn (fun ζ ↦ alphaKernelD1 α z ζ) unitCircleSet :=
    (contDiffOn_alphaKernelD1 α).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun ζ hζ ↦ mem_alphaKernelOpenDomain_of_mem_disk_circle hz hζ
  obtain ⟨C, hC⟩ := isCompact_unitCircleSet.exists_bound_of_continuousOn hcont
  have hmeas : AEStronglyMeasurable (fun ζ ↦ f ζ • alphaKernelD1 α z ζ) unitCircleMeasure :=
    hf.aestronglyMeasurable.smul (aestronglyMeasurable_of_continuousOn_unitCircleSet hcont)
  have hintD1 : Integrable (fun ζ ↦ f ζ • alphaKernelD1 α z ζ) unitCircleMeasure := by
    refine Integrable.mono' (hf.norm.const_mul C) hmeas ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    rw [norm_smul, mul_comm C ‖f ζ‖]
    exact mul_le_mul_of_nonneg_left (hC ζ hζ) (norm_nonneg _)
  refine hintD1.congr ?_
  filter_upwards [ae_mem_unitCircleSet] with ζ hζ
  rw [show (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) =
      fun w ↦ alphaKernelPair α (w, ζ) from rfl,
    fderiv_alphaKernelPair_fst α (mem_alphaKernelOpenDomain_of_mem_disk_circle hz hζ)]

private lemma alphaPoissonIntegral_at_aux (α : ℝ) {f : ℂ → ℂ}
    (hf : Integrable f unitCircleMeasure) (z₀ : ℂ) (hz₀ : z₀ ∈ openUnitDisk) :
    HasFDerivAt (alphaPoissonIntegral α f)
        (∫ ζ, f ζ • fderiv ℝ (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z₀
          ∂unitCircleMeasure) z₀ ∧
      ContDiffAt ℝ 2 (alphaPoissonIntegral α f) z₀ ∧
      alphaHarmonicOp α (alphaPoissonIntegral α f) z₀ = 0 := by
  have hz₀_norm : ‖z₀‖ < 1 := mem_openUnitDisk_iff.mp hz₀
  let R : ℝ := (1 + ‖z₀‖) / 2
  have hR_nonneg : 0 ≤ R := by dsimp [R]; positivity
  have hR0 : ‖z₀‖ < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  let s : Set ℂ := ball 0 R
  have hs_mem : s ∈ 𝓝 z₀ := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hR0)
  let K : Set (ℂ × ℂ) := closedBall 0 R ×ˢ unitCircleSet
  have hK_compact : IsCompact K := (isCompact_closedBall 0 R).prod isCompact_unitCircleSet
  have hK_sub : K ⊆ alphaKernelOpenDomain := by
    rintro ⟨w, ζ⟩ ⟨hw, hζ⟩
    exact mem_alphaKernelOpenDomain_of_mem_disk_circle
      (mem_openUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt hR1)) hζ
  obtain ⟨C₀, hC₀⟩ := hK_compact.exists_bound_of_continuousOn
    ((contDiffOn_alphaKernelPair α).continuousOn.mono hK_sub)
  obtain ⟨C₁, hC₁⟩ := hK_compact.exists_bound_of_continuousOn
    ((contDiffOn_alphaKernelD1 α).continuousOn.mono hK_sub)
  obtain ⟨C₂, hC₂⟩ := hK_compact.exists_bound_of_continuousOn
    ((continuousOn_alphaKernelD2 α).mono hK_sub)
  let F : ℂ → ℂ → ℂ := fun w ζ ↦ alphaKernelPair α (w, ζ) * f ζ
  let F₁ : ℂ → ℂ → (ℂ →L[ℝ] ℂ) := fun w ζ ↦ f ζ • alphaKernelD1 α w ζ
  let F₂ : ℂ → ℂ → (ℂ →L[ℝ] (ℂ →L[ℝ] ℂ)) := fun w ζ ↦ f ζ • alphaKernelD2 α w ζ
  have hF_meas : ∀ w ∈ s, AEStronglyMeasurable (F w) unitCircleMeasure := fun w hw ↦
    (aestronglyMeasurable_of_continuousOn_unitCircleSet
      ((contDiffOn_alphaKernelPair α).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun ζ hζ ↦ hK_sub ⟨ball_subset_closedBall hw, hζ⟩)).mul hf.aestronglyMeasurable
  have hF₁_meas : ∀ w ∈ s, AEStronglyMeasurable (F₁ w) unitCircleMeasure := fun w hw ↦
    hf.aestronglyMeasurable.smul
      (aestronglyMeasurable_of_continuousOn_unitCircleSet
        ((contDiffOn_alphaKernelD1 α).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun ζ hζ ↦ hK_sub ⟨ball_subset_closedBall hw, hζ⟩))
  have hF₂_meas : ∀ w ∈ s, AEStronglyMeasurable (F₂ w) unitCircleMeasure := fun w hw ↦
    hf.aestronglyMeasurable.smul
      (aestronglyMeasurable_of_continuousOn_unitCircleSet
        ((continuousOn_alphaKernelD2 α).comp (continuous_const.prodMk continuous_id).continuousOn
          fun ζ hζ ↦ hK_sub ⟨ball_subset_closedBall hw, hζ⟩))
  have hF_int : ∀ w ∈ s, Integrable (F w) unitCircleMeasure := fun w hw ↦ by
    refine Integrable.mono' (hf.norm.const_mul C₀) (hF_meas w hw) ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    calc ‖F w ζ‖ = ‖alphaKernelPair α (w, ζ)‖ * ‖f ζ‖ := norm_mul _ _
      _ ≤ C₀ * ‖f ζ‖ := mul_le_mul_of_nonneg_right
          (hC₀ (w, ζ) ⟨ball_subset_closedBall hw, hζ⟩) (norm_nonneg _)
  have hF₁_int : ∀ w ∈ s, Integrable (F₁ w) unitCircleMeasure := fun w hw ↦ by
    refine Integrable.mono' (hf.norm.const_mul C₁) (hF₁_meas w hw) ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    rw [norm_smul, mul_comm C₁ ‖f ζ‖]
    exact mul_le_mul_of_nonneg_left (hC₁ (w, ζ) ⟨ball_subset_closedBall hw, hζ⟩) (norm_nonneg _)
  have hF₂_int : ∀ w ∈ s, Integrable (F₂ w) unitCircleMeasure := fun w hw ↦ by
    refine Integrable.mono' (hf.norm.const_mul C₂) (hF₂_meas w hw) ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    rw [norm_smul, mul_comm C₂ ‖f ζ‖]
    exact mul_le_mul_of_nonneg_left (hC₂ (w, ζ) ⟨ball_subset_closedBall hw, hζ⟩) (norm_nonneg _)
  have hP_eq : alphaPoissonIntegral α f = fun w ↦ ∫ ζ, F w ζ ∂unitCircleMeasure :=
    funext fun w ↦ alphaPoissonIntegral_def α f w
  have hF₁_deriv : ∀ w ∈ s, HasFDerivAt (alphaPoissonIntegral α f)
      (∫ ζ, F₁ w ζ ∂unitCircleMeasure) w := by
    intro w hw
    rw [hP_eq]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F₁)
      (isOpen_ball.mem_nhds hw) ?_ (hF_int w hw) (hF₁_meas w hw) ?_ (hf.norm.const_mul C₁) ?_
    · filter_upwards [isOpen_ball.mem_nhds hw] with y hy using hF_meas y hy
    · filter_upwards [ae_mem_unitCircleSet] with ζ hζ y hy
      rw [norm_smul, mul_comm C₁ ‖f ζ‖]
      exact mul_le_mul_of_nonneg_left (hC₁ (y, ζ) ⟨ball_subset_closedBall hy, hζ⟩) (norm_nonneg _)
    · filter_upwards [ae_mem_unitCircleSet] with ζ hζ y hy
      have hmem : (y, ζ) ∈ alphaKernelOpenDomain := hK_sub ⟨ball_subset_closedBall hy, hζ⟩
      have hmul_eq : (fun u ↦ F u ζ) = fun u ↦ f ζ • alphaKernelPair α (u, ζ) := by
        ext u; simp [F, smul_eq_mul, mul_comm]
      dsimp only [F₁]
      rw [hmul_eq, ← fderiv_alphaKernelPair_fst α hmem]
      exact (differentiableAt_alphaKernelPair_fst α hmem).hasFDerivAt.const_smul (f ζ)
  let g₁ : ℂ → (ℂ →L[ℝ] ℂ) := fun w ↦ ∫ ζ, F₁ w ζ ∂unitCircleMeasure
  let g₂ : ℂ → (ℂ →L[ℝ] (ℂ →L[ℝ] ℂ)) := fun w ↦ ∫ ζ, F₂ w ζ ∂unitCircleMeasure
  have hF₂_deriv : ∀ w ∈ s, HasFDerivAt g₁ (g₂ w) w := by
    intro w hw
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F₁) (F' := F₂)
      (isOpen_ball.mem_nhds hw) ?_ (hF₁_int w hw) (hF₂_meas w hw) ?_ (hf.norm.const_mul C₂) ?_
    · filter_upwards [isOpen_ball.mem_nhds hw] with y hy using hF₁_meas y hy
    · filter_upwards [ae_mem_unitCircleSet] with ζ hζ y hy
      rw [norm_smul, mul_comm C₂ ‖f ζ‖]
      exact mul_le_mul_of_nonneg_left (hC₂ (y, ζ) ⟨ball_subset_closedBall hy, hζ⟩) (norm_nonneg _)
    · filter_upwards [ae_mem_unitCircleSet] with ζ hζ y hy
      have hmem : (y, ζ) ∈ alphaKernelOpenDomain := hK_sub ⟨ball_subset_closedBall hy, hζ⟩
      dsimp only [F₁, F₂]
      rw [← fderiv_alphaKernelD1_fst α hmem]
      exact (differentiableAt_alphaKernelD1_fst α hmem).hasFDerivAt.const_smul (f ζ)
  have hg₂_cont : ContinuousOn g₂ s := by
    refine continuousOn_of_dominated (bound := fun ζ ↦ C₂ * ‖f ζ‖) ?_ ?_ (hf.norm.const_mul C₂) ?_
    · intro w hw; exact hF₂_meas w hw
    · intro w hw
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      rw [norm_smul, mul_comm C₂ ‖f ζ‖]
      exact mul_le_mul_of_nonneg_left (hC₂ (w, ζ) ⟨ball_subset_closedBall hw, hζ⟩) (norm_nonneg _)
    · filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      have hcontD₂ : ContinuousOn (fun u ↦ alphaKernelD2 α u ζ) s :=
        (continuousOn_alphaKernelD2 α).comp (continuous_id.prodMk continuous_const).continuousOn
          fun u hu ↦ hK_sub ⟨ball_subset_closedBall hu, hζ⟩
      exact (continuousOn_const (c := f ζ)).smul hcontD₂
  have hg₁_contDiff : ContDiffAt ℝ 1 g₁ z₀ :=
    contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨g₂, ⟨s, hs_mem, hF₂_deriv⟩, contDiffAt_zero.mpr ⟨s, hs_mem, hg₂_cont⟩⟩
  have hg_contDiff : ContDiffAt ℝ 2 (alphaPoissonIntegral α f) z₀ :=
    contDiffAt_succ_iff_hasFDerivAt.mpr ⟨g₁, ⟨s, hs_mem, hF₁_deriv⟩, hg₁_contDiff⟩
  have hmem_z₀ : z₀ ∈ s := mem_ball_zero_iff.mpr hR0
  have hhas_z₀ : HasFDerivAt (alphaPoissonIntegral α f)
      (∫ ζ, f ζ • fderiv ℝ (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z₀
        ∂unitCircleMeasure) z₀ := by
    convert hF₁_deriv z₀ hmem_z₀ using 1
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hmem : (z₀, ζ) ∈ alphaKernelOpenDomain := hK_sub ⟨ball_subset_closedBall hmem_z₀, hζ⟩
    dsimp only [F₁]
    rw [show (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) =
        fun w ↦ alphaKernelPair α (w, ζ) from rfl,
      fderiv_alphaKernelPair_fst α hmem]
  refine ⟨hhas_z₀, hg_contDiff, ?_⟩
  have hfd_z₀ : fderiv ℝ (alphaPoissonIntegral α f) z₀ = g₁ z₀ :=
    (hF₁_deriv z₀ hmem_z₀).fderiv
  have hdz_g : planarWirtingerDeriv (alphaPoissonIntegral α f) z₀ =
      ∫ ζ, planarWirtingerDeriv (fun w ↦ F w ζ) z₀ ∂unitCircleMeasure := by
    rw [planarWirtingerDeriv_eq_fderiv, hfd_z₀, ← wirtingerCLM_apply,
      ← wirtingerCLM.integral_comp_comm (hF₁_int z₀ hmem_z₀)]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hmem : (z₀, ζ) ∈ alphaKernelOpenDomain := hK_sub ⟨ball_subset_closedBall hmem_z₀, hζ⟩
    have hmul_eq : (fun u ↦ F u ζ) = fun u ↦ f ζ • alphaKernelPair α (u, ζ) := by
      ext u; simp [F, smul_eq_mul, mul_comm]
    have hderivF : fderiv ℝ (fun u ↦ F u ζ) z₀ = F₁ z₀ ζ := by
      dsimp only [F₁]
      rw [hmul_eq, ← fderiv_alphaKernelPair_fst α hmem]
      exact ((differentiableAt_alphaKernelPair_fst α hmem).hasFDerivAt.const_smul (f ζ)).fderiv
    rw [wirtingerCLM_apply, ← hderivF, ← planarWirtingerDeriv_eq_fderiv]
  have hdzbar_g : planarWirtingerDerivBar (alphaPoissonIntegral α f) z₀ =
      ∫ ζ, planarWirtingerDerivBar (fun w ↦ F w ζ) z₀ ∂unitCircleMeasure := by
    rw [planarWirtingerDerivBar_eq_fderiv, hfd_z₀, ← wirtingerBarCLM_apply,
      ← wirtingerBarCLM.integral_comp_comm (hF₁_int z₀ hmem_z₀)]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hmem : (z₀, ζ) ∈ alphaKernelOpenDomain := hK_sub ⟨ball_subset_closedBall hmem_z₀, hζ⟩
    have hmul_eq : (fun u ↦ F u ζ) = fun u ↦ f ζ • alphaKernelPair α (u, ζ) := by
      ext u; simp [F, smul_eq_mul, mul_comm]
    have hderivF : fderiv ℝ (fun u ↦ F u ζ) z₀ = F₁ z₀ ζ := by
      dsimp only [F₁]
      rw [hmul_eq, ← fderiv_alphaKernelPair_fst α hmem]
      exact ((differentiableAt_alphaKernelPair_fst α hmem).hasFDerivAt.const_smul (f ζ)).fderiv
    rw [wirtingerBarCLM_apply, ← hderivF, ← planarWirtingerDerivBar_eq_fderiv]
  have hbar_nhds : planarWirtingerDerivBar (alphaPoissonIntegral α f) =ᶠ[𝓝 z₀]
      fun w ↦ wirtingerBarCLM (g₁ w) := by
    filter_upwards [hs_mem] with w hw
    rw [planarWirtingerDerivBar_eq_fderiv, (hF₁_deriv w hw).fderiv, wirtingerBarCLM_apply]
  have hbar_F_deriv : ∀ ζ ∈ unitCircleSet,
      planarWirtingerDeriv (planarWirtingerDerivBar (fun w ↦ F w ζ)) z₀ =
        wirtingerCLM (wirtingerBarCLM.comp (F₂ z₀ ζ)) := by
    intro ζ hζ
    have hmem0 : (z₀, ζ) ∈ alphaKernelOpenDomain := hK_sub ⟨ball_subset_closedBall hmem_z₀, hζ⟩
    have hmem_nhds : ∀ᶠ w in 𝓝 z₀, (w, ζ) ∈ alphaKernelOpenDomain :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (isOpen_alphaKernelOpenDomain.mem_nhds hmem0)
    have hbar_F_nhds : planarWirtingerDerivBar (fun u ↦ F u ζ) =ᶠ[𝓝 z₀]
        fun w ↦ wirtingerBarCLM (F₁ w ζ) := by
      filter_upwards [hmem_nhds] with w hw
      have hmul_eq : (fun u ↦ F u ζ) = fun u ↦ f ζ • alphaKernelPair α (u, ζ) := by
        ext u; simp [F, smul_eq_mul, mul_comm]
      have hderivF : fderiv ℝ (fun u ↦ F u ζ) w = F₁ w ζ := by
        dsimp only [F₁]
        rw [hmul_eq, ← fderiv_alphaKernelPair_fst α hw]
        exact ((differentiableAt_alphaKernelPair_fst α hw).hasFDerivAt.const_smul (f ζ)).fderiv
      rw [planarWirtingerDerivBar_eq_fderiv, hderivF, wirtingerBarCLM_apply]
    have hF₁_has : HasFDerivAt (fun w ↦ wirtingerBarCLM (F₁ w ζ))
        (wirtingerBarCLM.comp (F₂ z₀ ζ)) z₀ := by
      dsimp only [F₁, F₂]
      rw [← fderiv_alphaKernelD1_fst α hmem0]
      exact wirtingerBarCLM.hasFDerivAt.comp z₀
        ((differentiableAt_alphaKernelD1_fst α hmem0).hasFDerivAt.const_smul (f ζ))
    rw [hbar_F_nhds.planarWirtingerDeriv, planarWirtingerDeriv_eq_fderiv, hF₁_has.fderiv,
      wirtingerCLM_apply]
  have hF₂_int1 : Integrable (fun ζ ↦ F₂ z₀ ζ 1) unitCircleMeasure :=
    (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℂ) (1 : ℂ)).integrable_comp (φ := fun ζ ↦ F₂ z₀ ζ)
      (hF₂_int z₀ hmem_z₀)
  have hF₂_intI : Integrable (fun ζ ↦ F₂ z₀ ζ I) unitCircleMeasure :=
    (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℂ) I).integrable_comp (φ := fun ζ ↦ F₂ z₀ ζ)
      (hF₂_int z₀ hmem_z₀)
  have hdz_dzbar_g : planarWirtingerDeriv (planarWirtingerDerivBar (alphaPoissonIntegral α f)) z₀ =
      ∫ ζ, planarWirtingerDeriv (planarWirtingerDerivBar (fun w ↦ F w ζ)) z₀
        ∂unitCircleMeasure := by
    have hhas : HasFDerivAt (fun w ↦ wirtingerBarCLM (g₁ w))
        (wirtingerBarCLM.comp (g₂ z₀)) z₀ :=
      wirtingerBarCLM.hasFDerivAt.comp z₀ (hF₂_deriv z₀ hmem_z₀)
    rw [hbar_nhds.planarWirtingerDeriv, planarWirtingerDeriv_eq_fderiv, hhas.fderiv,
      ← wirtingerCLM_apply]
    have hcomp_eval : ∀ v : ℂ, (wirtingerBarCLM.comp (g₂ z₀)) v =
        ∫ ζ, wirtingerBarCLM (F₂ z₀ ζ v) ∂unitCircleMeasure := by
      intro v
      simp only [ContinuousLinearMap.comp_apply, g₂]
      have hcomm := wirtingerBarCLM.integral_comp_comm
        ((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℂ) v).integrable_comp
          (φ := fun ζ ↦ F₂ z₀ ζ) (hF₂_int z₀ hmem_z₀))
      simp only [ContinuousLinearMap.apply_apply] at hcomm
      rw [ContinuousLinearMap.integral_apply (hF₂_int z₀ hmem_z₀) v, ← hcomm]
    have hInt1 : Integrable (fun ζ ↦ wirtingerBarCLM (F₂ z₀ ζ 1)) unitCircleMeasure :=
      wirtingerBarCLM.integrable_comp hF₂_int1
    have hIntI : Integrable (fun ζ ↦ wirtingerBarCLM (F₂ z₀ ζ I)) unitCircleMeasure :=
      wirtingerBarCLM.integrable_comp hF₂_intI
    rw [wirtingerCLM_apply, hcomp_eval 1, hcomp_eval I, ← integral_const_mul I,
      ← integral_sub hInt1 (hIntI.const_mul I), ← integral_const_mul (2 : ℂ)⁻¹]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    rw [hbar_F_deriv ζ hζ, wirtingerCLM_apply]
    simp only [ContinuousLinearMap.comp_apply]
  have hdz_int : Integrable (fun ζ ↦ planarWirtingerDeriv (fun w ↦ F w ζ) z₀)
      unitCircleMeasure := by
    refine (wirtingerCLM.integrable_comp (hF₁_int z₀ hmem_z₀)).congr ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hmem : (z₀, ζ) ∈ alphaKernelOpenDomain := hK_sub ⟨ball_subset_closedBall hmem_z₀, hζ⟩
    have hmul_eq : (f ζ • fun u ↦ alphaKernelPair α (u, ζ)) = fun u ↦ F u ζ := by
      ext u; simp [F, smul_eq_mul, mul_comm]
    dsimp only [F₁]
    rw [wirtingerCLM_apply, ← fderiv_alphaKernelPair_fst α hmem,
      ← ((differentiableAt_alphaKernelPair_fst α hmem).hasFDerivAt.const_smul (f ζ)).fderiv,
      hmul_eq, ← planarWirtingerDeriv_eq_fderiv]
  have hdzbar_int : Integrable (fun ζ ↦ planarWirtingerDerivBar (fun w ↦ F w ζ) z₀)
      unitCircleMeasure := by
    refine (wirtingerBarCLM.integrable_comp (hF₁_int z₀ hmem_z₀)).congr ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hmem : (z₀, ζ) ∈ alphaKernelOpenDomain := hK_sub ⟨ball_subset_closedBall hmem_z₀, hζ⟩
    have hmul_eq : (f ζ • fun u ↦ alphaKernelPair α (u, ζ)) = fun u ↦ F u ζ := by
      ext u; simp [F, smul_eq_mul, mul_comm]
    dsimp only [F₁]
    rw [wirtingerBarCLM_apply, ← fderiv_alphaKernelPair_fst α hmem,
      ← ((differentiableAt_alphaKernelPair_fst α hmem).hasFDerivAt.const_smul (f ζ)).fderiv,
      hmul_eq, ← planarWirtingerDerivBar_eq_fderiv]
  have hdz_dzbar_int : Integrable
      (fun ζ ↦ planarWirtingerDeriv (planarWirtingerDerivBar (fun w ↦ F w ζ)) z₀)
      unitCircleMeasure := by
    have h1 : Integrable (fun ζ ↦ wirtingerBarCLM (F₂ z₀ ζ 1)) unitCircleMeasure :=
      wirtingerBarCLM.integrable_comp hF₂_int1
    have hI : Integrable (fun ζ ↦ wirtingerBarCLM (F₂ z₀ ζ I)) unitCircleMeasure :=
      wirtingerBarCLM.integrable_comp hF₂_intI
    refine ((h1.sub (hI.const_mul I)).const_mul (2 : ℂ)⁻¹).congr ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    dsimp only [Pi.sub_apply]
    rw [hbar_F_deriv ζ hζ, wirtingerCLM_apply]
    simp only [ContinuousLinearMap.comp_apply]
  rw [alphaHarmonicOp_def, hdz_g, hdzbar_g, hdz_dzbar_g, alphaPoissonIntegral_def]
  have hT1 : Integrable (fun ζ ↦ -(((α ^ 2 / 4 : ℝ) * (1 - ‖z₀‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) *
      F z₀ ζ) unitCircleMeasure := (hF_int z₀ hmem_z₀).const_mul _
  have hT2 : Integrable (fun ζ ↦ (((α / 2 : ℝ) * (1 - ‖z₀‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) *
      (z₀ * planarWirtingerDeriv (fun w ↦ F w ζ) z₀ +
        star z₀ * planarWirtingerDerivBar (fun w ↦ F w ζ) z₀)) unitCircleMeasure :=
    ((hdz_int.const_mul z₀).add (hdzbar_int.const_mul (star z₀))).const_mul _
  have hT3 : Integrable (fun ζ ↦ (((1 - ‖z₀‖ ^ 2) ^ (-α) : ℝ) : ℂ) *
      planarWirtingerDeriv (planarWirtingerDerivBar (fun w ↦ F w ζ)) z₀) unitCircleMeasure :=
    hdz_dzbar_int.const_mul _
  simp_rw [← integral_const_mul,
    ← integral_add (hdz_int.const_mul z₀) (hdzbar_int.const_mul (star z₀)),
    ← integral_const_mul]
  change (∫ ζ, -(((α ^ 2 / 4 : ℝ) * (1 - ‖z₀‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) * F z₀ ζ
        ∂unitCircleMeasure) +
      (∫ ζ, (((α / 2 : ℝ) * (1 - ‖z₀‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) *
        (z₀ * planarWirtingerDeriv (fun w ↦ F w ζ) z₀ +
          star z₀ * planarWirtingerDerivBar (fun w ↦ F w ζ) z₀) ∂unitCircleMeasure) +
      (∫ ζ, (((1 - ‖z₀‖ ^ 2) ^ (-α) : ℝ) : ℂ) *
        planarWirtingerDeriv (planarWirtingerDerivBar (fun w ↦ F w ζ)) z₀ ∂unitCircleMeasure) = 0
  rw [← integral_add hT1 hT2, ← integral_add (show Integrable (fun a : ℂ ↦
      -(((α ^ 2 / 4 : ℝ) * (1 - ‖z₀‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) * F z₀ a +
        (((α / 2 : ℝ) * (1 - ‖z₀‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) *
          (z₀ * planarWirtingerDeriv (fun w ↦ F w a) z₀ +
            star z₀ * planarWirtingerDerivBar (fun w ↦ F w a) z₀)) unitCircleMeasure from
      hT1.add hT2) hT3]
  trans ∫ _ : ℂ, (0 : ℂ) ∂unitCircleMeasure
  · refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hmem0 : (z₀, ζ) ∈ alphaKernelOpenDomain := hK_sub ⟨ball_subset_closedBall hmem_z₀, hζ⟩
    have hmem_nhds : ∀ᶠ w in 𝓝 z₀, (w, ζ) ∈ alphaKernelOpenDomain :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (isOpen_alphaKernelOpenDomain.mem_nhds hmem0)
    have hdiffG := differentiableAt_alphaKernelPair_fst α hmem0
    have hbar_eq : planarWirtingerDerivBar (fun w ↦ F w ζ) =ᶠ[𝓝 z₀]
        fun w ↦ f ζ * planarWirtingerDerivBar (fun u ↦ alphaKernelPair α (u, ζ)) w := by
      filter_upwards [hmem_nhds] with w hw
      rw [show (fun u ↦ F u ζ) = fun u ↦ f ζ * alphaKernelPair α (u, ζ) from by
        ext u; simp [F, mul_comm]]
      exact planarWirtingerDerivBar_const_mul (differentiableAt_alphaKernelPair_fst α hw)
    have hGbar_diff : DifferentiableAt ℝ
        (planarWirtingerDerivBar (fun u ↦ alphaKernelPair α (u, ζ))) z₀ := by
      have hbarG_nhds : planarWirtingerDerivBar (fun u ↦ alphaKernelPair α (u, ζ)) =ᶠ[𝓝 z₀]
          fun w ↦ wirtingerBarCLM (alphaKernelD1 α w ζ) := by
        filter_upwards [hmem_nhds] with w hw
        rw [planarWirtingerDerivBar_eq_fderiv, fderiv_alphaKernelPair_fst α hw,
          wirtingerBarCLM_apply]
      exact (wirtingerBarCLM.differentiableAt.comp z₀
        (differentiableAt_alphaKernelD1_fst α hmem0)).congr_of_eventuallyEq hbarG_nhds
    have hop := alphaHarmonicOp_alphaPoissonKernel α hz₀ hζ
    rw [alphaHarmonicOp_def] at hop
    rw [hbar_eq.planarWirtingerDeriv,
      planarWirtingerDeriv_const_mul
        (f := planarWirtingerDerivBar (fun u ↦ alphaKernelPair α (u, ζ))) hGbar_diff,
      show (fun w ↦ F w ζ) = fun w ↦ f ζ * alphaKernelPair α (w, ζ) from by
        ext w; simp [F, mul_comm],
      planarWirtingerDeriv_const_mul hdiffG,
      planarWirtingerDerivBar_const_mul hdiffG]
    dsimp only [F, alphaKernelPair] at hop ⊢
    linear_combination f ζ * hop
  · simp

/-- Differentiation under the integral sign for the $\alpha$-Poisson integral $P_\alpha[f^\ast]$
at any $z \in \mathbb{D}$. -/
theorem hasFDerivAt_alphaPoissonIntegral (α : ℝ) {f : ℂ → ℂ}
    (hf : Integrable f unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    HasFDerivAt (alphaPoissonIntegral α f)
      (∫ ζ, f ζ • fderiv ℝ (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z
        ∂unitCircleMeasure) z :=
  (alphaPoissonIntegral_at_aux α hf z hz).1

/-- Directional derivative formula for the $\alpha$-Poisson integral:
$$DP_\alpha[f^\ast](z)h = \int_{\mathbb{T}}
  \Re\bigl(2\partial_{\bar z}(K_\alpha(z\bar\zeta))\,\bar h\bigr) f^\ast(\zeta)\,d\sigma(\zeta).$$
-/
theorem fderiv_alphaPoissonIntegral_apply (α : ℝ) {f : ℂ → ℂ}
    (hf : Integrable f unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) (h : ℂ) :
    fderiv ℝ (alphaPoissonIntegral α f) z h =
      ∫ ζ, ((2 * planarWirtingerDerivBar
        (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z * star h).re : ℂ) * f ζ
        ∂unitCircleMeasure := by
  rw [(hasFDerivAt_alphaPoissonIntegral α hf hz).fderiv,
    ContinuousLinearMap.integral_apply (integrable_smul_fderiv_alphaPoissonKernel α hf hz) h]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  simp only [smul_apply, smul_eq_mul,
    fderiv_ofReal_apply (fun w ↦ alphaPoissonKernel α (w * star ζ)) z h]
  ring

/-- Pointwise gradient estimate for $P_\alpha[f^\ast]$ via Hölder's inequality over conjugate
exponents $p, q \in [1, \infty]$. -/
theorem norm_fderiv_alphaPoissonIntegral_le {α : ℝ} {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {f : ℂ → ℂ} (hf : MemLp f p unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ τ : ℝ, circleLpNorm q (fun ζ ↦
      (((2 * planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z *
        unitCircleParam (-τ)).re : ℝ) : ℂ)) ≤ M) :
    ‖fderiv ℝ (alphaPoissonIntegral α f) z‖ ≤ M * circleLpNorm p f := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hf_int : Integrable f unitCircleMeasure :=
    hf.integrable (ENNReal.HolderConjugate.one_le (p := p) (q := q))
  refine norm_fderiv_le_of_unitCircleParam (alphaPoissonIntegral α f) z
    (mul_nonneg hM (circleLpNorm_nonneg p f)) fun τ ↦ ?_
  rw [fderiv_alphaPoissonIntegral_apply α hf_int hz (unitCircleParam τ), star_unitCircleParam]
  let g : ℂ → ℂ := fun ζ ↦
    (((2 * planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z *
      unitCircleParam (-τ)).re : ℝ) : ℂ)
  have hcomm : (∫ ζ, g ζ * f ζ ∂unitCircleMeasure) = ∫ ζ, f ζ * g ζ ∂unitCircleMeasure := by
    congr 1; ext ζ; ring
  rw [show (∫ ζ, (((2 * planarWirtingerDerivBar
      (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z * unitCircleParam (-τ)).re : ℝ) : ℂ) *
      f ζ ∂unitCircleMeasure) = ∫ ζ, f ζ * g ζ ∂unitCircleMeasure from hcomm]
  have hg : MemLp g q unitCircleMeasure :=
    memLp_realDeriv_alphaPoissonKernel α q hz (unitCircleParam (-τ))
  calc ‖∫ ζ, f ζ * g ζ ∂unitCircleMeasure‖
      ≤ circleLpNorm p f * circleLpNorm q g := norm_integral_mul_le_circleLpNorm hf hg
    _ ≤ circleLpNorm p f * M :=
        mul_le_mul_of_nonneg_left (hbound τ) (circleLpNorm_nonneg p f)
    _ = M * circleLpNorm p f := mul_comm _ _

/-- Pointwise gradient estimate for $P_\alpha[f^\ast]$ with $f^\ast \in L^1(\mathbb{T})$ and
$L^\infty$ kernel-gradient bound. -/
theorem norm_fderiv_alphaPoissonIntegral_le_of_integrable {α : ℝ}
    {f : ℂ → ℂ} (hf : Integrable f unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ τ : ℝ, circleLpNorm ⊤ (fun ζ ↦
      (((2 * planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z *
        unitCircleParam (-τ)).re : ℝ) : ℂ)) ≤ M) :
    ‖fderiv ℝ (alphaPoissonIntegral α f) z‖ ≤ M * circleLpNorm 1 f :=
  norm_fderiv_alphaPoissonIntegral_le (p := 1) (q := ⊤) (memLp_one_iff_integrable.mpr hf) hz
    hM hbound

/-- For every $\alpha \in \mathbb{R}$ and $f^\ast \in L^1(\mathbb{T})$, the $\alpha$-Poisson
integral $P_\alpha[f^\ast]$ is $\alpha$-harmonic on $\mathbb{D}$. -/
theorem isAlphaHarmonic_alphaPoissonIntegral (α : ℝ) {f : ℂ → ℂ}
    (hf : Integrable f unitCircleMeasure) :
    IsAlphaHarmonic α (alphaPoissonIntegral α f) :=
  (isAlphaHarmonic_iff α (alphaPoissonIntegral α f)).mpr
    ⟨isOpen_openUnitDisk.contDiffOn_iff.mpr
      (fun z hz ↦ (alphaPoissonIntegral_at_aux α hf z hz).2.1),
     fun z hz ↦ (alphaPoissonIntegral_at_aux α hf z hz).2.2⟩

end PoissonIntegralPDE

end Papers.arxiv_2402_16062
