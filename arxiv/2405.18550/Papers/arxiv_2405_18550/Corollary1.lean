module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvise Sommariva, Marco Vianello, "Unisolvence of unsymmetric random Kansa collocation by
Gaussians and other analytic RBF vanishing at infinity", arXiv:2405.18550 (v1),
https://arxiv.org/abs/2405.18550v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.Analysis.SpecialFunctions.MaternKernel
public import PaperLib.NumericalAnalysis.Approximation.Multiquadric
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import Papers.arxiv_2405_18550.Theorem1

import PaperLib.NumericalAnalysis.ScatteredData.ScaleMixture

/-!
# Unsymmetric Random Kansa Collocation: Applications to Classical RBFs (Corollary 1)

This module formalizes Corollary 1 of `arXiv:2405.18550v1`
(`main.tex`, lines 222–246), specializing Theorem 1 to the three
positive-definite radial basis function families treated in the paper, together with an explicit
joint intended-domain witness:

1. **Gaussian RBF (`kansaMatrix_nonsingular_ae_gaussian`,
   `kansaCollocation_existsUnique_ae_gaussian`,
   `infinitePi_densityMeasure_kansaMatrix_nonsingular_ae_gaussian`)**:
   $\phi(r) = e^{-r^2}$ with $\ell(r) = 4 e^{-r^2}(r^2 - 1)$ and
   $\lim_{r \to 0^+} \ell(r) = -4 \ne 0$.
2. **Generalized Inverse Multiquadric (GIMQ) RBF (`kansaMatrix_nonsingular_ae_gimq`,
   `kansaMatrix_nonsingular_ae_gimq_one`, `kansaCollocation_existsUnique_ae_gimq_one`,
   `infinitePi_densityMeasure_kansaMatrix_nonsingular_ae_gimq_one`,
   `kansaMatrix_nonsingular_ae_imq`, `kansaMatrix_nonsingular_ae_iq`)**:
   $\phi(r) = (c^2 + r^2)^\beta$ for $\beta < 0$, $c \ne 0$ (and unit shift $c = 1$, including
   standard IMQ $\beta = -1/2$ and Inverse Quadratic $\beta = -1$).
3. **Matérn RBF (`kansaMatrix_nonsingular_ae_matern`,
   `kansaMatrix_nonsingular_ae_matern_one`, `kansaCollocation_existsUnique_ae_matern_one`,
   `infinitePi_densityMeasure_kansaMatrix_nonsingular_ae_matern_one`,
   `kansaMatrix_nonsingular_ae_matern_halfInt`)**:
   $\phi(r) = \frac{2^{1-\nu}}{\Gamma(\nu)} (a r)^\nu K_\nu(a r)$ for $\nu > 1$ and $a > 0$
   (and unit scale $a = 1$, including half-integer smoothness $\nu = k + 1/2$ for $k \ge 1$).
4. **Joint intended-domain inhabitation (`intended_domain_kansa_unisolvence_witness`)**:
   concrete realization on the open unit ball $\Omega = B(0, 1) \subset \mathbb{R}^2$ with uniform
   probability density, boundary center on $\partial\Omega$, and `Measure.infinitePi`.

## Main declarations

* `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_gaussian`,
  `Papers.arxiv_2405_18550.kansaCollocation_existsUnique_ae_gaussian`,
  `Papers.arxiv_2405_18550.infinitePi_densityMeasure_kansaMatrix_nonsingular_ae_gaussian`
* `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_gimq`,
  `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_gimq_one`,
  `Papers.arxiv_2405_18550.kansaCollocation_existsUnique_ae_gimq_one`,
  `Papers.arxiv_2405_18550.infinitePi_densityMeasure_kansaMatrix_nonsingular_ae_gimq_one`,
  `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_imq`,
  `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_iq`
* `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_matern`,
  `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_matern_one`,
  `Papers.arxiv_2405_18550.kansaCollocation_existsUnique_ae_matern_one`,
  `Papers.arxiv_2405_18550.infinitePi_densityMeasure_kansaMatrix_nonsingular_ae_matern_one`,
  `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_matern_halfInt`
* `Papers.arxiv_2405_18550.intended_domain_kansa_unisolvence_witness`

## Source correspondence

`main.tex` (`arXiv:2405.18550v1`):
* Section 2 (Corollary 1, Gaussian item, lines 222–230):
  `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_gaussian`,
  `Papers.arxiv_2405_18550.kansaCollocation_existsUnique_ae_gaussian`,
  `Papers.arxiv_2405_18550.infinitePi_densityMeasure_kansaMatrix_nonsingular_ae_gaussian`.
* Section 2 (Corollary 1, Generalized Inverse MultiQuadric item, lines 222–232):
  `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_gimq`,
  `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_gimq_one`,
  `Papers.arxiv_2405_18550.kansaCollocation_existsUnique_ae_gimq_one`,
  `Papers.arxiv_2405_18550.infinitePi_densityMeasure_kansaMatrix_nonsingular_ae_gimq_one`,
  `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_imq`,
  `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_iq`.
* Section 2 (Corollary 1, Matérn item, lines 222–244):
  `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_matern`,
  `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_matern_one`,
  `Papers.arxiv_2405_18550.kansaCollocation_existsUnique_ae_matern_one`,
  `Papers.arxiv_2405_18550.infinitePi_densityMeasure_kansaMatrix_nonsingular_ae_matern_one`,
  `Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_matern_halfInt`.

## Formalization Notes

In `main.tex` line 230, the Gaussian item of Corollary 1 states
`ℓ(0) = 4` for `φ(r) = exp(-r^2)`, whereas `lim_{r → 0⁺} ℓ(r) = -4 ≠ 0` (see
`Papers.arxiv_2405_18550.erratum2_gaussian_origin_limit_sign` in `Counterexamples.lean`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Laplacian ENNReal

namespace Papers.arxiv_2405_18550

open RadialBasis

/-! ### 1. Gaussian Radial Basis Functions (`φ(r) = exp(-r^2)`) -/

section Gaussian

private lemma gaussian_rbfInterpMatrix_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ε : ℝ} (hε : 0 < ε) {m : ℕ} (R : Fin m → E)
    (hR : Function.Injective R) :
    (rbfInterpMatrix (fun r : ℝ ↦ Real.exp (-r ^ 2)) ε R).det ≠ 0 := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hspd := isStrictlyPosDefKernel_gaussianKernel (V := E) hε2
  have hmat : rbfInterpMatrix (fun r : ℝ ↦ Real.exp (-r ^ 2)) ε R =
      Matrix.of fun h k ↦ gaussianKernel (ε ^ 2) (R h) (R k) := by
    ext h k
    rw [rbfInterpMatrix_apply, kansaBasis_def, Matrix.of_apply, gaussianKernel_def]
    congr 1
    ring
  rw [hmat]
  exact (hspd.posDef_of_injective hR).det_pos.ne'

/-- **Corollary 1 (Gaussian RBF)**: for `d ≥ 2`, `ε > 0`, injective boundary nodes `Q`, and
i.i.d. interior nodes `P` with law `densityMeasure volume Ω σ`, the Kansa collocation matrix
formed with the Gaussian profile `φ(r) = exp(-r^2)` is almost surely nonsingular for every `n`. -/
theorem kansaMatrix_nonsingular_ae_gaussian
    {d m : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (P : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ProbabilityTheory.iIndepFun P μ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP_law : ∀ i, μ₀.map (P i) = densityMeasure volume Ω σ) :
    ∀ n : ℕ, ∀ᵐ ω ∂μ₀,
      (kansaMatrix (fun r : ℝ ↦ Real.exp (-r ^ 2)) ε (fun i : Fin n ↦ P i ω) Q).det ≠ 0 :=
  kansaMatrix_nonsingular_ae hd hε contDiff_exp_neg_sq.contDiffOn
    (analyticOnNhd_exp_neg_sq.mono (subset_univ _)) tendsto_exp_neg_sq_atTop
    (by norm_num : (-4 : ℝ) ≠ 0) tendsto_radialLaplacian2D_exp_neg_sq_nhdsGT_zero
    tendsto_radialLaplacian2D_exp_neg_sq_atTop
    (fun _ R hR ↦ gaussian_rbfInterpMatrix_det_ne_zero hε R hR) Q hQ μ₀ P hP_meas hP_indep hP_law

/-- **Almost-sure Kansa unisolvence for Gaussian RBFs**: almost surely every Poisson–Dirichlet
pair `(f, g)` admits a unique `kansaTrial` solution for `φ(r) = exp(-r^2)`. -/
theorem kansaCollocation_existsUnique_ae_gaussian
    {d m : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (P : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ProbabilityTheory.iIndepFun P μ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP_law : ∀ i, μ₀.map (P i) = densityMeasure volume Ω σ) :
    ∀ n : ℕ, ∀ᵐ ω ∂μ₀, ∀ f g : EuclideanSpace ℝ (Fin d) → ℝ,
      ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
        (∀ i : Fin n,
            Δ (kansaTrial (fun r : ℝ ↦ Real.exp (-r ^ 2)) ε
              (fun i : Fin n ↦ P i ω) Q cd.1 cd.2) (P i ω) = f (P i ω)) ∧
          ∀ h, kansaTrial (fun r : ℝ ↦ Real.exp (-r ^ 2)) ε
            (fun i : Fin n ↦ P i ω) Q cd.1 cd.2 (Q h) = g (Q h) :=
  kansaCollocation_existsUnique_ae hd hε contDiff_exp_neg_sq.contDiffOn
    (analyticOnNhd_exp_neg_sq.mono (subset_univ _)) tendsto_exp_neg_sq_atTop
    (by norm_num : (-4 : ℝ) ≠ 0) tendsto_radialLaplacian2D_exp_neg_sq_nhdsGT_zero
    tendsto_radialLaplacian2D_exp_neg_sq_atTop
    (fun _ R hR ↦ gaussian_rbfInterpMatrix_det_ne_zero hε R hR) Q hQ μ₀ P hP_meas hP_indep hP_law

/-- **Canonical product-space witness for Corollary 1 (Gaussian RBF)**. -/
theorem infinitePi_densityMeasure_kansaMatrix_nonsingular_ae_gaussian
    {d m : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ_meas : AEMeasurable σ (volume.restrict Ω)) (hσ_nn : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : IntegrableOn σ Ω volume) (hσ_prob : ∫ x in Ω, σ x ∂volume = 1) :
    ∀ n : ℕ, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ densityMeasure volume Ω σ),
      (kansaMatrix (fun r : ℝ ↦ Real.exp (-r ^ 2)) ε (fun i : Fin n ↦ ω i) Q).det ≠ 0 :=
  infinitePi_densityMeasure_kansaMatrix_nonsingular_ae hd hε contDiff_exp_neg_sq.contDiffOn
    (analyticOnNhd_exp_neg_sq.mono (subset_univ _)) tendsto_exp_neg_sq_atTop
    (by norm_num : (-4 : ℝ) ≠ 0) tendsto_radialLaplacian2D_exp_neg_sq_nhdsGT_zero
    tendsto_radialLaplacian2D_exp_neg_sq_atTop
    (fun _ R hR ↦ gaussian_rbfInterpMatrix_det_ne_zero hε R hR) Q hQ hΩ hσ_meas hσ_nn hσ_int
    hσ_prob

end Gaussian

/-! ### 2. Generalized Inverse Multiquadrics (`φ(r) = (c^2 + r^2)^β`, `β < 0`) -/

section GeneralizedInverseMultiquadric

private lemma gimq_rbfInterpMatrix_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {β c ε : ℝ} (hβ : β < 0) (hc : c ≠ 0) (hε : 0 < ε)
    {m : ℕ} (R : Fin m → E) (hR : Function.Injective R) :
    (rbfInterpMatrix (unnormalizedMultiquadric (2 * β) c) ε R).det ≠ 0 := by
  have h2β : 2 * β < 0 := by linarith
  have hspd := isStrictlyPosDefKernel_unnormalizedMultiquadricKernel (V := E) h2β hc
  have hinj : Function.Injective (fun x : E ↦ ε • x) := smul_right_injective E hε.ne'
  have hmat : rbfInterpMatrix (unnormalizedMultiquadric (2 * β) c) ε R =
      Matrix.of fun h k ↦ unnormalizedMultiquadricKernel (2 * β) c (ε • R h) (ε • R k) := by
    ext h k
    rw [rbfInterpMatrix_apply, kansaBasis_def, Matrix.of_apply,
      unnormalizedMultiquadricKernel_def, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  rw [hmat]
  exact ((hspd.comp_injective hinj).posDef_of_injective hR).det_pos.ne'

/-- **Corollary 1 (Generalized Inverse Multiquadric RBF, general shift `c ≠ 0`)**:
for `d ≥ 2`, `β < 0`, `c ≠ 0`, `ε > 0`, injective boundary nodes `Q`, and i.i.d. interior nodes `P`
with law `densityMeasure volume Ω σ`, the Kansa collocation matrix formed with
`φ(r) = (c^2 + r^2)^β` is almost surely nonsingular for every `n`. -/
theorem kansaMatrix_nonsingular_ae_gimq
    {d m : ℕ} (hd : 2 ≤ d) {β c ε : ℝ} (hβ : β < 0) (hc : c ≠ 0) (hε : 0 < ε)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (P : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ProbabilityTheory.iIndepFun P μ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP_law : ∀ i, μ₀.map (P i) = densityMeasure volume Ω σ) :
    ∀ n : ℕ, ∀ᵐ ω ∂μ₀,
      (kansaMatrix (unnormalizedMultiquadric (2 * β) c) ε (fun i : Fin n ↦ P i ω) Q).det ≠ 0 := by
  have hL_ne : 4 * β * (c ^ 2) ^ (β - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hβ.ne)
      (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hc) _).ne'
  exact kansaMatrix_nonsingular_ae hd hε
    (contDiff_unnormalizedMultiquadric (2 * β) hc).contDiffOn
    ((analyticOnNhd_unnormalizedMultiquadric (2 * β) hc).mono (subset_univ _))
    (tendsto_unnormalizedMultiquadric_atTop (by linarith) c) hL_ne
    (tendsto_radialLaplacian2D_unnormalizedMultiquadric_nhdsGT_zero_of_ne_zero β hc)
    (tendsto_radialLaplacian2D_unnormalizedMultiquadric_atTop hβ hc)
    (fun _ R hR ↦ gimq_rbfInterpMatrix_det_ne_zero hβ hc hε R hR) Q hQ μ₀ P hP_meas hP_indep
    hP_law

/-- **Corollary 1 (Generalized Inverse Multiquadric RBF, unit shift `c = 1`)**:
for `d ≥ 2`, `β < 0`, and `ε > 0`, the Kansa collocation matrix formed with `φ(r) = (1 + r^2)^β`
is almost surely nonsingular for every `n`. -/
theorem kansaMatrix_nonsingular_ae_gimq_one
    {d m : ℕ} (hd : 2 ≤ d) {β ε : ℝ} (hβ : β < 0) (hε : 0 < ε)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (P : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ProbabilityTheory.iIndepFun P μ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP_law : ∀ i, μ₀.map (P i) = densityMeasure volume Ω σ) :
    ∀ n : ℕ, ∀ᵐ ω ∂μ₀,
      (kansaMatrix (fun r : ℝ ↦ (1 + r ^ 2) ^ β) ε (fun i : Fin n ↦ P i ω) Q).det ≠ 0 := by
  have hfun : (fun r : ℝ ↦ (1 + r ^ 2) ^ β) = unnormalizedMultiquadric (2 * β) 1 := by
    ext r
    rw [unnormalizedMultiquadric_def, one_pow, mul_div_cancel_left₀ _ two_ne_zero]
  rw [hfun]
  exact kansaMatrix_nonsingular_ae_gimq hd hβ one_ne_zero hε Q hQ μ₀ P hP_meas hP_indep hP_law

/-- **Almost-sure Kansa unisolvence for Generalized Inverse Multiquadric RBFs (`c = 1`)**. -/
theorem kansaCollocation_existsUnique_ae_gimq_one
    {d m : ℕ} (hd : 2 ≤ d) {β ε : ℝ} (hβ : β < 0) (hε : 0 < ε)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (P : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ProbabilityTheory.iIndepFun P μ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP_law : ∀ i, μ₀.map (P i) = densityMeasure volume Ω σ) :
    ∀ n : ℕ, ∀ᵐ ω ∂μ₀, ∀ f g : EuclideanSpace ℝ (Fin d) → ℝ,
      ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
        (∀ i : Fin n,
            Δ (kansaTrial (fun r : ℝ ↦ (1 + r ^ 2) ^ β) ε
              (fun i : Fin n ↦ P i ω) Q cd.1 cd.2) (P i ω) = f (P i ω)) ∧
          ∀ h, kansaTrial (fun r : ℝ ↦ (1 + r ^ 2) ^ β) ε
            (fun i : Fin n ↦ P i ω) Q cd.1 cd.2 (Q h) = g (Q h) := by
  have hfun : (fun r : ℝ ↦ (1 + r ^ 2) ^ β) = unnormalizedMultiquadric (2 * β) 1 := by
    ext r
    rw [unnormalizedMultiquadric_def, one_pow, mul_div_cancel_left₀ _ two_ne_zero]
  rw [hfun]
  exact kansaCollocation_existsUnique_ae hd hε
    (contDiff_unnormalizedMultiquadric (2 * β) one_ne_zero).contDiffOn
    ((analyticOnNhd_unnormalizedMultiquadric (2 * β) one_ne_zero).mono (subset_univ _))
    (tendsto_unnormalizedMultiquadric_atTop (by linarith) 1)
    (mul_ne_zero (by norm_num) hβ.ne)
    (tendsto_radialLaplacian2D_unnormalizedMultiquadric_one_nhdsGT_zero β)
    (tendsto_radialLaplacian2D_unnormalizedMultiquadric_atTop hβ one_ne_zero)
    (fun _ R hR ↦ gimq_rbfInterpMatrix_det_ne_zero hβ one_ne_zero hε R hR)
    Q hQ μ₀ P hP_meas hP_indep hP_law

/-- **Canonical product-space witness for Corollary 1 (GIMQ RBF, `c = 1`)**. -/
theorem infinitePi_densityMeasure_kansaMatrix_nonsingular_ae_gimq_one
    {d m : ℕ} (hd : 2 ≤ d) {β ε : ℝ} (hβ : β < 0) (hε : 0 < ε)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ_meas : AEMeasurable σ (volume.restrict Ω)) (hσ_nn : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : IntegrableOn σ Ω volume) (hσ_prob : ∫ x in Ω, σ x ∂volume = 1) :
    ∀ n : ℕ, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ densityMeasure volume Ω σ),
      (kansaMatrix (fun r : ℝ ↦ (1 + r ^ 2) ^ β) ε (fun i : Fin n ↦ ω i) Q).det ≠ 0 := by
  have hfun : (fun r : ℝ ↦ (1 + r ^ 2) ^ β) = unnormalizedMultiquadric (2 * β) 1 := by
    ext r
    rw [unnormalizedMultiquadric_def, one_pow, mul_div_cancel_left₀ _ two_ne_zero]
  rw [hfun]
  exact infinitePi_densityMeasure_kansaMatrix_nonsingular_ae hd hε
    (contDiff_unnormalizedMultiquadric (2 * β) one_ne_zero).contDiffOn
    ((analyticOnNhd_unnormalizedMultiquadric (2 * β) one_ne_zero).mono (subset_univ _))
    (tendsto_unnormalizedMultiquadric_atTop (by linarith) 1)
    (mul_ne_zero (by norm_num) hβ.ne)
    (tendsto_radialLaplacian2D_unnormalizedMultiquadric_one_nhdsGT_zero β)
    (tendsto_radialLaplacian2D_unnormalizedMultiquadric_atTop hβ one_ne_zero)
    (fun _ R hR ↦ gimq_rbfInterpMatrix_det_ne_zero hβ one_ne_zero hε R hR)
    Q hQ hΩ hσ_meas hσ_nn hσ_int hσ_prob

/-- **Corollary 1 specialization: standard Inverse Multiquadric (`β = -1/2`)**. -/
theorem kansaMatrix_nonsingular_ae_imq
    {d m : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (P : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ProbabilityTheory.iIndepFun P μ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP_law : ∀ i, μ₀.map (P i) = densityMeasure volume Ω σ) :
    ∀ n : ℕ, ∀ᵐ ω ∂μ₀,
      (kansaMatrix (fun r : ℝ ↦ (1 + r ^ 2) ^ (-(1 / 2 : ℝ))) ε
        (fun i : Fin n ↦ P i ω) Q).det ≠ 0 :=
  kansaMatrix_nonsingular_ae_gimq_one hd (by norm_num) hε Q hQ μ₀ P hP_meas hP_indep hP_law

/-- **Corollary 1 specialization: Inverse Quadratic (`β = -1`)**. -/
theorem kansaMatrix_nonsingular_ae_iq
    {d m : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (P : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ProbabilityTheory.iIndepFun P μ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP_law : ∀ i, μ₀.map (P i) = densityMeasure volume Ω σ) :
    ∀ n : ℕ, ∀ᵐ ω ∂μ₀,
      (kansaMatrix (fun r : ℝ ↦ (1 + r ^ 2) ^ (-1 : ℝ)) ε
        (fun i : Fin n ↦ P i ω) Q).det ≠ 0 :=
  kansaMatrix_nonsingular_ae_gimq_one hd (by norm_num) hε Q hQ μ₀ P hP_meas hP_indep hP_law

end GeneralizedInverseMultiquadric

/-! ### 3. General Matérn RBFs (`ν > 1`) -/

section Matern

private lemma matern_rbfInterpMatrix_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν a ε : ℝ} (hν : 0 < ν) (ha : 0 < a) (hε : 0 < ε)
    {m : ℕ} (R : Fin m → E) (hR : Function.Injective R) :
    (rbfInterpMatrix (fun r : ℝ ↦ Real.maternCorrelation ν a r) ε R).det ≠ 0 := by
  have haε : 0 < a * ε := mul_pos ha hε
  have hspd := Real.isStrictlyPosDefKernel_maternCorrelation (V := E) hν haε
  have hmat : rbfInterpMatrix (fun r : ℝ ↦ Real.maternCorrelation ν a r) ε R =
      Matrix.of fun h k ↦ Real.maternCorrelation ν (a * ε) (R h - R k) := by
    ext h k
    rw [rbfInterpMatrix_apply, kansaBasis_def, Matrix.of_apply]
    rcases eq_or_ne (R h) (R k) with hhk | hhk
    · simp [hhk]
    · have hnorm : ‖R h - R k‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hhk)
      rw [Real.maternCorrelation_of_ne_zero ν a (mul_ne_zero hε.ne' hnorm),
        Real.maternCorrelation_of_ne_zero ν (a * ε) (sub_ne_zero.mpr hhk),
        Real.norm_of_nonneg (mul_nonneg hε.le (norm_nonneg _))]
      simp only [mul_assoc]
  rw [hmat]
  exact (hspd.posDef_of_injective hR).det_pos.ne'

/-- **Corollary 1 (Matérn RBF, general scale `a > 0` and smoothness `ν > 1`)**:
for `d ≥ 2`, `1 < ν`, `0 < a`, `0 < ε`, injective boundary nodes `Q`, and i.i.d. interior nodes
`P` with law `densityMeasure volume Ω σ`, the Kansa collocation matrix formed with
`φ(r) = Real.maternCorrelation ν a r` is almost surely nonsingular for every `n`. -/
theorem kansaMatrix_nonsingular_ae_matern
    {d m : ℕ} (hd : 2 ≤ d) {ν a ε : ℝ} (hν : 1 < ν) (ha : 0 < a) (hε : 0 < ε)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (P : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ProbabilityTheory.iIndepFun P μ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP_law : ∀ i, μ₀.map (P i) = densityMeasure volume Ω σ) :
    ∀ n : ℕ, ∀ᵐ ω ∂μ₀,
      (kansaMatrix (fun r : ℝ ↦ Real.maternCorrelation ν a r) ε
        (fun i : Fin n ↦ P i ω) Q).det ≠ 0 := by
  have hν0 : 0 < ν := by linarith
  have hL_ne : a ^ 2 / (1 - ν) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 ha.ne') (by linarith)
  exact kansaMatrix_nonsingular_ae hd hε
    (Real.contDiff_maternCorrelation hν ha).contDiffOn
    (Real.analyticOnNhd_maternCorrelation_Ioi hν0 ha)
    (Real.tendsto_maternCorrelation_atTop hν0 ha) hL_ne
    (Real.tendsto_radialLaplacian2D_maternCorrelation_nhdsGT_zero hν ha)
    (Real.tendsto_radialLaplacian2D_maternCorrelation_atTop hν ha)
    (fun _ R hR ↦ matern_rbfInterpMatrix_det_ne_zero hν0 ha hε R hR)
    Q hQ μ₀ P hP_meas hP_indep hP_law

/-- **Corollary 1 (Matérn RBF, unit scale `a = 1` and smoothness `ν > 1`)**:
for `d ≥ 2`, `1 < ν`, and `0 < ε`, the Kansa collocation matrix formed with
`φ(r) = Real.maternCorrelation ν 1 r` (equal to `2^(1 - ν) / Γ(ν) * r^ν * K_ν(r)` for `r > 0` and
`1` at `r = 0`) is almost surely nonsingular for every `n`. -/
theorem kansaMatrix_nonsingular_ae_matern_one
    {d m : ℕ} (hd : 2 ≤ d) {ν ε : ℝ} (hν : 1 < ν) (hε : 0 < ε)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (P : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ProbabilityTheory.iIndepFun P μ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP_law : ∀ i, μ₀.map (P i) = densityMeasure volume Ω σ) :
    ∀ n : ℕ, ∀ᵐ ω ∂μ₀,
      (kansaMatrix (fun r : ℝ ↦ Real.maternCorrelation ν 1 r) ε
        (fun i : Fin n ↦ P i ω) Q).det ≠ 0 :=
  kansaMatrix_nonsingular_ae_matern hd hν one_pos hε Q hQ μ₀ P hP_meas hP_indep hP_law

/-- **Almost-sure Kansa unisolvence for Matérn RBFs (`ν > 1`, `a = 1`)**. -/
theorem kansaCollocation_existsUnique_ae_matern_one
    {d m : ℕ} (hd : 2 ≤ d) {ν ε : ℝ} (hν : 1 < ν) (hε : 0 < ε)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (P : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ProbabilityTheory.iIndepFun P μ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP_law : ∀ i, μ₀.map (P i) = densityMeasure volume Ω σ) :
    ∀ n : ℕ, ∀ᵐ ω ∂μ₀, ∀ f g : EuclideanSpace ℝ (Fin d) → ℝ,
      ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
        (∀ i : Fin n,
            Δ (kansaTrial (fun r : ℝ ↦ Real.maternCorrelation ν 1 r) ε
              (fun i : Fin n ↦ P i ω) Q cd.1 cd.2) (P i ω) = f (P i ω)) ∧
          ∀ h, kansaTrial (fun r : ℝ ↦ Real.maternCorrelation ν 1 r) ε
            (fun i : Fin n ↦ P i ω) Q cd.1 cd.2 (Q h) = g (Q h) := by
  have hν0 : 0 < ν := by linarith
  exact kansaCollocation_existsUnique_ae hd hε
    (Real.contDiff_maternCorrelation hν one_pos).contDiffOn
    (Real.analyticOnNhd_maternCorrelation_Ioi hν0 one_pos)
    (Real.tendsto_maternCorrelation_atTop hν0 one_pos)
    (div_ne_zero one_ne_zero (by linarith))
    (Real.tendsto_radialLaplacian2D_maternCorrelation_one_nhdsGT_zero hν)
    (Real.tendsto_radialLaplacian2D_maternCorrelation_atTop hν one_pos)
    (fun _ R hR ↦ matern_rbfInterpMatrix_det_ne_zero hν0 one_pos hε R hR)
    Q hQ μ₀ P hP_meas hP_indep hP_law

/-- **Canonical product-space witness for Corollary 1 (Matérn RBF, `ν > 1`, `a = 1`)**. -/
theorem infinitePi_densityMeasure_kansaMatrix_nonsingular_ae_matern_one
    {d m : ℕ} (hd : 2 ≤ d) {ν ε : ℝ} (hν : 1 < ν) (hε : 0 < ε)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ_meas : AEMeasurable σ (volume.restrict Ω)) (hσ_nn : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : IntegrableOn σ Ω volume) (hσ_prob : ∫ x in Ω, σ x ∂volume = 1) :
    ∀ n : ℕ, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ densityMeasure volume Ω σ),
      (kansaMatrix (fun r : ℝ ↦ Real.maternCorrelation ν 1 r) ε
        (fun i : Fin n ↦ ω i) Q).det ≠ 0 := by
  have hν0 : 0 < ν := by linarith
  exact infinitePi_densityMeasure_kansaMatrix_nonsingular_ae hd hε
    (Real.contDiff_maternCorrelation hν one_pos).contDiffOn
    (Real.analyticOnNhd_maternCorrelation_Ioi hν0 one_pos)
    (Real.tendsto_maternCorrelation_atTop hν0 one_pos)
    (div_ne_zero one_ne_zero (by linarith))
    (Real.tendsto_radialLaplacian2D_maternCorrelation_one_nhdsGT_zero hν)
    (Real.tendsto_radialLaplacian2D_maternCorrelation_atTop hν one_pos)
    (fun _ R hR ↦ matern_rbfInterpMatrix_det_ne_zero hν0 one_pos hε R hR)
    Q hQ hΩ hσ_meas hσ_nn hσ_int hσ_prob

/-- **Corollary 1 specialization: half-integer Matérn RBF (`ν = k + 1/2`, `k ≥ 1`)**. -/
theorem kansaMatrix_nonsingular_ae_matern_halfInt
    {d m k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (Q : Fin m → EuclideanSpace ℝ (Fin d)) (hQ : Function.Injective Q)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (P : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ProbabilityTheory.iIndepFun P μ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP_law : ∀ i, μ₀.map (P i) = densityMeasure volume Ω σ) :
    ∀ n : ℕ, ∀ᵐ ω ∂μ₀,
      (kansaMatrix (fun r : ℝ ↦ Real.maternCorrelation ((k : ℝ) + 1 / 2) 1 r) ε
        (fun i : Fin n ↦ P i ω) Q).det ≠ 0 := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  exact kansaMatrix_nonsingular_ae_matern_one hd (by linarith) hε Q hQ μ₀ P hP_meas hP_indep hP_law

end Matern

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- **Joint intended-domain inhabitation witness**: on the bounded connected open unit ball
`Ω = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` equipped with the uniform probability density
`σ(x) = (volume Ω).toReal⁻¹`, boundary point `Q₀ = EuclideanSpace.single 0 1 ∈ frontier Ω`, and
countably infinite product measure `Measure.infinitePi (fun _ ↦ densityMeasure volume Ω σ)`:
1. `Ω` is open, connected, and bounded in `EuclideanSpace ℝ (Fin 2)`, and `Q` is an injective
   family on `frontier Ω`;
2. `densityMeasure volume Ω σ` is a probability measure supported on `Ω`, so almost every i.i.d.
   sequence `ω : ℕ → EuclideanSpace ℝ (Fin 2)` satisfies `ω i ∈ Ω` for all `i : ℕ`;
3. For every `n : ℕ`, the Kansa collocation matrices `K_n` for the Gaussian, standard IMQ
   (`β = -1/2`), and Matérn-`3/2` radial basis functions are simultaneously almost surely
   nonsingular. -/
theorem intended_domain_kansa_unisolvence_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let Ω : Set E := Metric.ball 0 1
    let σ : E → ℝ := fun _ ↦ (volume Ω).toReal⁻¹
    let Q₀ : E := EuclideanSpace.single 0 1
    let Q : Fin 1 → E := fun _ ↦ Q₀
    let μ := Measure.infinitePi (fun _ : ℕ ↦ densityMeasure volume Ω σ)
    IsOpen Ω ∧
    IsConnected Ω ∧
    Bornology.IsBounded Ω ∧
    Q₀ ∈ frontier Ω ∧
    Function.Injective Q ∧
    IsProbabilityMeasure (densityMeasure volume Ω σ) ∧
    (∀ᵐ ω ∂μ, ∀ i : ℕ, ω i ∈ Ω) ∧
    (∀ n : ℕ, ∀ᵐ ω ∂μ,
      (kansaMatrix (fun r : ℝ ↦ Real.exp (-r ^ 2)) 1 (fun i : Fin n ↦ ω i) Q).det ≠ 0) ∧
    (∀ n : ℕ, ∀ᵐ ω ∂μ,
      (kansaMatrix (fun r : ℝ ↦ (1 + r ^ 2) ^ (-(1 / 2 : ℝ))) 1
        (fun i : Fin n ↦ ω i) Q).det ≠ 0) ∧
    (∀ n : ℕ, ∀ᵐ ω ∂μ,
      (kansaMatrix (fun r : ℝ ↦ Real.maternCorrelation (3 / 2) 1 r) 1
        (fun i : Fin n ↦ ω i) Q).det ≠ 0) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let Ω : Set E := Metric.ball 0 1
  let σ : E → ℝ := fun _ ↦ (volume Ω).toReal⁻¹
  let Q₀ : E := EuclideanSpace.single 0 1
  let Q : Fin 1 → E := fun _ ↦ Q₀
  have hΩ_meas : MeasurableSet Ω := Metric.isOpen_ball.measurableSet
  have hΩ_conn : IsConnected Ω :=
    (convex_ball (0 : E) 1).isConnected (Metric.nonempty_ball.mpr one_pos)
  have hΩ_pos : 0 < volume Ω :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr one_pos)
  have hΩ_lt_top : volume Ω < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hΩ_pos.ne' hΩ_lt_top.ne
  have hσ_meas : AEMeasurable σ (volume.restrict Ω) := aemeasurable_const
  have hσ_nn : ∀ x ∈ Ω, 0 ≤ σ x := fun _ _ ↦ inv_nonneg.mpr hvol_pos.le
  have hσ_int : IntegrableOn σ Ω volume := integrableOn_const hΩ_lt_top.ne
  have hσ_prob : ∫ x in Ω, σ x ∂volume = 1 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, mul_inv_cancel₀ hvol_pos.ne']
  have hQ₀_front : Q₀ ∈ frontier Ω := by
    rw [show frontier Ω = Metric.sphere (0 : E) 1 from frontier_ball 0 one_ne_zero,
      mem_sphere_zero_iff_norm]
    dsimp [Q₀]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
  have hQ_inj : Function.Injective Q := Function.injective_of_subsingleton Q
  have hprob : IsProbabilityMeasure (densityMeasure volume Ω σ) :=
    isProbabilityMeasure_densityMeasure hΩ_meas hσ_meas hσ_nn hσ_int hσ_prob
  have h_imq : ∀ n : ℕ,
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ densityMeasure volume Ω σ),
        (kansaMatrix (fun r : ℝ ↦ (1 + r ^ 2) ^ (-(1 / 2 : ℝ))) 1
          (fun i : Fin n ↦ ω i) Q).det ≠ 0 :=
    infinitePi_densityMeasure_kansaMatrix_nonsingular_ae_gimq_one (le_refl 2) (by norm_num)
      one_pos Q hQ_inj hΩ_meas hσ_meas hσ_nn hσ_int hσ_prob
  refine ⟨Metric.isOpen_ball, hΩ_conn, Metric.isBounded_ball, hQ₀_front, hQ_inj, hprob,
    infinitePi_densityMeasure_ae_mem hΩ_meas hσ_meas hσ_nn hσ_int hσ_prob,
    infinitePi_densityMeasure_kansaMatrix_nonsingular_ae_gaussian (le_refl 2) one_pos Q hQ_inj
      hΩ_meas hσ_meas hσ_nn hσ_int hσ_prob,
    h_imq,
    infinitePi_densityMeasure_kansaMatrix_nonsingular_ae_matern_one (le_refl 2) (by norm_num)
      one_pos Q hQ_inj hΩ_meas hσ_meas hσ_nn hσ_int hσ_prob⟩

end NonVacuity

end Papers.arxiv_2405_18550
