module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v1), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.SlepianBangs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2406_15945.MaximumLikelihood

/-!
# Fisher Information Matrix and General Cramér-Rao Bound

This module formalizes the Section III.A $3 \times 3$ Slepian-Bangs Fisher information matrix
(FIM) for $\boldsymbol{\zeta} = (\theta, \mathfrak{R}\alpha, \mathfrak{I}\alpha)$, its explicit
Schur-complement inverse, and the general Cramér-Rao bound (CRB) for multi-sector intelligent
surface (IS) self-sensing.

## Main declarations

* `Papers.arxiv_2406_15945.signalParamMean`, `hasDerivAt_signalParamMean_theta`,
  `hasDerivAt_signalParamMean_re`, `hasDerivAt_signalParamMean_im`, `signalJacobian`,
  `slepianBangsFim_eq_fimMatrix`, `fimMatrix`, `fimMatrix_isSymm`,
  `fimMatrix_eq_slepianBangsFim`, `cramerRaoBoundGeneral`, `fimMatrixInv`,
  `fimMatrixInv_zero_zero`, `fimMatrix_mul_fimMatrixInv`, `fimMatrix_inv_zero_zero`:
  Real $3 \times 3$ Slepian-Bangs Fisher information matrix for $\boldsymbol{\zeta} =
  (\theta, \mathfrak{R}\alpha, \mathfrak{I}\alpha)$ and Schur-complement proof that
  $[\mathbb{F}^{-1}(\boldsymbol{\zeta})]_{0, 0}$ equals the general CRB.

## Source correspondence

* Section III, Section III.A:
  `\label{eq_FIM}`, `\label{eq_CRB_conclusion}`:
  Fisher information matrix and general Cramér-Rao bound.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

open scoped Matrix ComplexConjugate

/-! ### Section III.A: Fisher Information Matrix and General Cramér-Rao Bound -/

/-- Parameterized noiseless observation mean $[\alpha \boldsymbol{\mu}(\theta)]_i =
(\alpha_{\mathrm{R}} + j \alpha_{\mathrm{I}}) \mu_i(\theta)$ as a function of the real parameter
triple $\boldsymbol{\zeta} = (\theta, \alpha_{\mathrm{R}}, \alpha_{\mathrm{I}})$. -/
noncomputable def signalParamMean {ι : Type*} (μ_fn : ℝ → ι → ℂ) (θ α_re α_im : ℝ) (i : ι) : ℂ :=
  ((α_re : ℂ) + Complex.I * (α_im : ℂ)) * μ_fn θ i

/-- Definitional expansion of `signalParamMean`. -/
theorem signalParamMean_def {ι : Type*} (μ_fn : ℝ → ι → ℂ) (θ α_re α_im : ℝ) (i : ι) :
    signalParamMean μ_fn θ α_re α_im i =
      ((α_re : ℂ) + Complex.I * (α_im : ℂ)) * μ_fn θ i := rfl

/-- Partial derivative of `signalParamMean` with respect to target angle $\theta$. -/
theorem hasDerivAt_signalParamMean_theta {ι : Type*} (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ)
    (θ α_re α_im : ℝ) (i : ι) (hμ : HasDerivAt (fun t ↦ μ_fn t i) (dμ i) θ) :
    HasDerivAt (fun t ↦ signalParamMean μ_fn t α_re α_im i)
      (((α_re : ℂ) + Complex.I * (α_im : ℂ)) * dμ i) θ :=
  hμ.const_mul ((α_re : ℂ) + Complex.I * (α_im : ℂ))

/-- Partial derivative of `signalParamMean` with respect to $\alpha_{\mathrm{R}} =
\mathfrak{R}\alpha$. -/
theorem hasDerivAt_signalParamMean_re {ι : Type*} (μ_fn : ℝ → ι → ℂ) (θ α_re α_im : ℝ) (i : ι) :
    HasDerivAt (fun r : ℝ ↦ signalParamMean μ_fn θ r α_im i) (μ_fn θ i) α_re := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + Complex.I * (α_im : ℂ)) 1 α_re := by
    simpa using (hasDerivAt_id α_re).ofReal_comp.add_const (Complex.I * (α_im : ℂ))
  simpa only [signalParamMean_def, one_mul] using h1.mul_const (μ_fn θ i)

/-- Partial derivative of `signalParamMean` with respect to $\alpha_{\mathrm{I}} =
\mathfrak{I}\alpha$. -/
theorem hasDerivAt_signalParamMean_im {ι : Type*} (μ_fn : ℝ → ι → ℂ) (θ α_re α_im : ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ ↦ signalParamMean μ_fn θ α_re s i) (Complex.I * μ_fn θ i) α_im := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (α_re : ℂ) + Complex.I * (s : ℂ)) Complex.I α_im := by
    simpa using ((hasDerivAt_id α_im).ofReal_comp.const_mul Complex.I).const_add (α_re : ℂ)
  simpa only [signalParamMean_def] using h1.mul_const (μ_fn θ i)

/-- Jacobian matrix $\frac{\partial (\alpha \boldsymbol{\mu}(\theta))}{\partial \boldsymbol{\zeta}}
= [\alpha \dot{\boldsymbol{\mu}}(\theta), \boldsymbol{\mu}(\theta), j \boldsymbol{\mu}(\theta)]
\in \mathbb{C}^{\iota \times 3}$ with respect to $\boldsymbol{\zeta} = (\theta, \mathfrak{R}\alpha,
\mathfrak{I}\alpha)$. -/
noncomputable def signalJacobian {ι : Type*} (α : ℂ) (μ dμ : ι → ℂ) : Matrix ι (Fin 3) ℂ :=
  Matrix.of fun i ↦ ![α * dμ i, μ i, Complex.I * μ i]

/-- Definitional expansion of `signalJacobian`. -/
theorem signalJacobian_def {ι : Type*} (α : ℂ) (μ dμ : ι → ℂ) :
    signalJacobian α μ dμ = Matrix.of fun i ↦ ![α * dμ i, μ i, Complex.I * μ i] := rfl

/-- Real $3 \times 3$ Fisher information matrix $\mathbb{F}(\boldsymbol{\zeta})$ for the unknown
parameter vector $\boldsymbol{\zeta} = (\theta, \mathfrak{R}\alpha, \mathfrak{I}\alpha)$. -/
noncomputable def fimMatrix {ι : Type*} [Fintype ι] (σ_sq : ℝ) (α : ℂ) (μ dμ : ι → ℂ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ![![(2 / σ_sq) * (‖α‖ ^ 2 * ∑ i : ι, ‖dμ i‖ ^ 2),
      (2 / σ_sq) * (star α * ∑ i : ι, star (dμ i) * μ i).re,
      (2 / σ_sq) * (Complex.I * star α * ∑ i : ι, star (dμ i) * μ i).re],
    ![(2 / σ_sq) * (star α * ∑ i : ι, star (dμ i) * μ i).re,
      (2 / σ_sq) * (∑ i : ι, ‖μ i‖ ^ 2),
      0],
    ![(2 / σ_sq) * (Complex.I * star α * ∑ i : ι, star (dμ i) * μ i).re,
      0,
      (2 / σ_sq) * (∑ i : ι, ‖μ i‖ ^ 2)]]

/-- Definitional expansion of `fimMatrix`. -/
theorem fimMatrix_def {ι : Type*} [Fintype ι] (σ_sq : ℝ) (α : ℂ) (μ dμ : ι → ℂ) :
    fimMatrix σ_sq α μ dμ =
      ![![(2 / σ_sq) * (‖α‖ ^ 2 * ∑ i : ι, ‖dμ i‖ ^ 2),
          (2 / σ_sq) * (star α * ∑ i : ι, star (dμ i) * μ i).re,
          (2 / σ_sq) * (Complex.I * star α * ∑ i : ι, star (dμ i) * μ i).re],
        ![(2 / σ_sq) * (star α * ∑ i : ι, star (dμ i) * μ i).re,
          (2 / σ_sq) * (∑ i : ι, ‖μ i‖ ^ 2),
          0],
        ![(2 / σ_sq) * (Complex.I * star α * ∑ i : ι, star (dμ i) * μ i).re,
          0,
          (2 / σ_sq) * (∑ i : ι, ‖μ i‖ ^ 2)]] := rfl

/-- The $(1, 0)$ entry $\mathfrak{R}\{\alpha \boldsymbol{\mu}(\theta)^H
\dot{\boldsymbol{\mu}}(\theta)\}$ of the conjugate-transposed off-diagonal block equals the
$(0, 1)$ entry $\mathfrak{R}\{\alpha^* \dot{\boldsymbol{\mu}}(\theta)^H
\boldsymbol{\mu}(\theta)\}$. -/
theorem fim_offDiag_re_symm {ι : Type*} [Fintype ι] (α : ℂ) (μ dμ : ι → ℂ) :
    (α * ∑ i : ι, star (μ i) * dμ i).re =
      (star α * ∑ i : ι, star (dμ i) * μ i).re := by
  have h : α * (∑ i : ι, star (μ i) * dμ i) =
      star (star α * ∑ i : ι, star (dμ i) * μ i) := by
    simp only [star_sum, star_mul, star_star]
    rw [mul_comm]
  rw [h, Complex.star_def, Complex.conj_re]

/-- The $(2, 0)$ entry $\mathfrak{R}\{-j \alpha \boldsymbol{\mu}(\theta)^H
\dot{\boldsymbol{\mu}}(\theta)\}$ of the conjugate-transposed off-diagonal block equals the
$(0, 2)$ entry $\mathfrak{R}\{j \alpha^* \dot{\boldsymbol{\mu}}(\theta)^H
\boldsymbol{\mu}(\theta)\}$. -/
theorem fim_offDiag_im_symm {ι : Type*} [Fintype ι] (α : ℂ) (μ dμ : ι → ℂ) :
    (-Complex.I * α * ∑ i : ι, star (μ i) * dμ i).re =
      (Complex.I * star α * ∑ i : ι, star (dμ i) * μ i).re := by
  have h : -Complex.I * α * (∑ i : ι, star (μ i) * dμ i) =
      star (Complex.I * star α * ∑ i : ι, star (dμ i) * μ i) := by
    simp only [star_sum, star_mul, star_star]
    simp only [Complex.star_def, Complex.conj_I]
    ring
  rw [h, Complex.star_def, Complex.conj_re]

private theorem vec3_zero {α : Type*} (a b c : α) : ![a, b, c] (0 : Fin 3) = a := rfl
private theorem vec3_one {α : Type*} (a b c : α) : ![a, b, c] (1 : Fin 3) = b := rfl
private theorem vec3_two {α : Type*} (a b c : α) : ![a, b, c] (2 : Fin 3) = c := rfl
private theorem fin3_mk_two (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

/-- Slepian-Bangs identity $\frac{2}{\sigma^2} \mathfrak{R}\left\{\left(\frac{\partial (\alpha
\boldsymbol{\mu}(\theta))}{\partial \boldsymbol{\zeta}}\right)^H \frac{\partial (\alpha
\boldsymbol{\mu}(\theta))}{\partial \boldsymbol{\zeta}}\right\} = \mathbb{F}(\boldsymbol{\zeta})$
evaluating the Gram matrix of `signalJacobian` into `fimMatrix`. -/
theorem slepianBangsFim_eq_fimMatrix {ι : Type*} [Fintype ι] (σ_sq : ℝ) (α : ℂ) (μ dμ : ι → ℂ) :
    Matrix.of (fun r s ↦
      (2 / σ_sq) * (((signalJacobian α μ dμ)ᴴ * signalJacobian α μ dμ) r s).re) =
      fimMatrix σ_sq α μ dμ := by
  ext r s
  rw [Matrix.of_apply, Matrix.mul_apply]
  fin_cases r <;> fin_cases s <;>
    simp only [signalJacobian, fimMatrix, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, fin3_mk_two, Fin.isValue, vec3_zero, vec3_one, vec3_two]
  · congr 1
    have h_entry : ∀ i : ι, star (α * dμ i) * (α * dμ i) = ((‖α‖ ^ 2 * ‖dμ i‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      calc star (α * dμ i) * (α * dμ i)
          = (star α * α) * (star (dμ i) * dμ i) := by simp only [star_mul]; ring
        _ = ((‖α‖ ^ 2 * ‖dμ i‖ ^ 2 : ℝ) : ℂ) := by
          rw [star_mul_self_eq_ofReal_norm_sq, star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_mul]
    simp_rw [h_entry, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.mul_sum]
  · congr 1
    have h_entry : ∀ i : ι, star (α * dμ i) * μ i = star α * (star (dμ i) * μ i) := fun i ↦ by
      simp only [star_mul]; ring
    simp_rw [h_entry, ← Finset.mul_sum]
  · congr 1
    have h_entry : ∀ i : ι, star (α * dμ i) * (Complex.I * μ i) =
        (Complex.I * star α) * (star (dμ i) * μ i) := fun i ↦ by
      simp only [star_mul]; ring
    simp_rw [h_entry, ← Finset.mul_sum]
  · congr 1
    have h_entry : ∀ i : ι, star (μ i) * (α * dμ i) = α * (star (μ i) * dμ i) := fun _ ↦ by ring
    simp_rw [h_entry, ← Finset.mul_sum]
    exact fim_offDiag_re_symm α μ dμ
  · congr 1
    simp_rw [star_mul_self_eq_ofReal_norm_sq, ← Complex.ofReal_sum, Complex.ofReal_re]
  · have h_entry : ∀ i : ι, star (μ i) * (Complex.I * μ i) =
        Complex.I * ((‖μ i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
      rw [← mul_left_comm, star_mul_self_eq_ofReal_norm_sq]
    simp_rw [h_entry, ← Finset.mul_sum, ← Complex.ofReal_sum, Complex.I_mul_re,
      Complex.ofReal_im, neg_zero, mul_zero]
  · congr 1
    have h_entry : ∀ i : ι, star (Complex.I * μ i) * (α * dμ i) =
        (-Complex.I * α) * (star (μ i) * dμ i) := fun i ↦ by
      simp only [star_mul, Complex.star_def, Complex.conj_I]; ring
    simp_rw [h_entry, ← Finset.mul_sum]
    exact fim_offDiag_im_symm α μ dμ
  · have h_entry : ∀ i : ι, star (Complex.I * μ i) * μ i =
        (-Complex.I) * ((‖μ i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
      calc star (Complex.I * μ i) * μ i
          = star Complex.I * (star (μ i) * μ i) := by simp only [star_mul]; ring
        _ = (-Complex.I) * ((‖μ i‖ ^ 2 : ℝ) : ℂ) := by
          rw [star_mul_self_eq_ofReal_norm_sq, Complex.star_def, Complex.conj_I]
    simp_rw [h_entry, ← Finset.mul_sum, ← Complex.ofReal_sum, neg_mul, Complex.neg_re,
      Complex.I_mul_re, Complex.ofReal_im, neg_zero, mul_zero]
  · congr 1
    have h_entry : ∀ i : ι, star (Complex.I * μ i) * (Complex.I * μ i) =
        ((‖μ i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
      rw [star_mul_self_eq_ofReal_norm_sq, norm_mul, Complex.norm_I, one_mul]
    simp_rw [h_entry, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- The Fisher information matrix `fimMatrix` is symmetric. -/
theorem fimMatrix_isSymm {ι : Type*} [Fintype ι] (σ_sq : ℝ) (α : ℂ) (μ dμ : ι → ℂ) :
    (fimMatrix σ_sq α μ dμ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Bridge to canonical `InformationTheory.slepianBangsFim` and
`InformationTheory.slepianBangsEntry`: `fimMatrix` equals `(1 / σ_sq) •
InformationTheory.slepianBangsFim F₁₁ F₁₂ F₂₂` for the one-column Jacobian blocks
$d\mu_\theta = \alpha \dot{\boldsymbol{\mu}}(\theta)$ and $d\mu_{\alpha_R} =
  \boldsymbol{\mu}(\theta)$. -/
theorem fimMatrix_eq_slepianBangsFim {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ_sq : ℝ) (α : ℂ) (μ dμ : ι → ℂ) :
    let dmuTheta : Matrix ι (Fin 1) ℂ := Matrix.of fun i _ ↦ α * dμ i
    let dmuAlphaR : Matrix ι (Fin 1) ℂ := Matrix.of fun i _ ↦ μ i
    fimMatrix σ_sq α μ dμ =
      (1 / σ_sq) •
        InformationTheory.slepianBangsFim
          (InformationTheory.slepianBangsEntry (1 : Matrix ι ι ℂ) dmuTheta dmuTheta)
          (InformationTheory.slepianBangsEntry (1 : Matrix ι ι ℂ) dmuTheta dmuAlphaR)
          (InformationTheory.slepianBangsEntry (1 : Matrix ι ι ℂ) dmuAlphaR dmuAlphaR) := by
  intro dmuTheta dmuAlphaR
  have h11 :
      (InformationTheory.slepianBangsEntry (1 : Matrix ι ι ℂ) dmuTheta dmuTheta).re =
        ‖α‖ ^ 2 * ∑ i : ι, ‖dμ i‖ ^ 2 := by
    rw [InformationTheory.slepianBangsEntry_def, Matrix.trace]
    simp only [dmuTheta, Matrix.diag_apply, Matrix.mul_one, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Complex.re_sum]
    have h_term : ∀ i : ι, (star (α * dμ i) * (α * dμ i)).re = ‖α‖ ^ 2 * ‖dμ i‖ ^ 2 := fun i ↦ by
      calc (star (α * dμ i) * (α * dμ i)).re
          = (((star α * α) * (star (dμ i) * dμ i) : ℂ)).re := by
              congr 1; simp only [star_mul]; ring
        _ = ‖α‖ ^ 2 * ‖dμ i‖ ^ 2 := by
              rw [star_mul_self_eq_ofReal_norm_sq, star_mul_self_eq_ofReal_norm_sq,
                ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [h_term, ← Finset.mul_sum]
  have h12 :
      InformationTheory.slepianBangsEntry (1 : Matrix ι ι ℂ) dmuTheta dmuAlphaR =
        star α * ∑ i : ι, star (dμ i) * μ i := by
    rw [InformationTheory.slepianBangsEntry_def, Matrix.trace]
    simp only [dmuTheta, dmuAlphaR, Matrix.diag_apply, Matrix.mul_one, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [star_mul]; ring
  have h22 :
      (InformationTheory.slepianBangsEntry (1 : Matrix ι ι ℂ) dmuAlphaR dmuAlphaR).re =
        ∑ i : ι, ‖μ i‖ ^ 2 := by
    rw [InformationTheory.slepianBangsEntry_def, Matrix.trace]
    simp only [dmuAlphaR, Matrix.diag_apply, Matrix.mul_one, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_re]
  have h22_im :
      (InformationTheory.slepianBangsEntry (1 : Matrix ι ι ℂ) dmuAlphaR dmuAlphaR).im = 0 := by
    rw [InformationTheory.slepianBangsEntry_def, Matrix.trace]
    simp only [dmuAlphaR, Matrix.diag_apply, Matrix.mul_one, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_im]
  have h12_im :
      -(InformationTheory.slepianBangsEntry (1 : Matrix ι ι ℂ) dmuTheta dmuAlphaR).im =
        (Complex.I * star α * ∑ i : ι, star (dμ i) * μ i).re := by
    rw [h12, mul_assoc, Complex.I_mul_re]
  ext r s
  rw [Matrix.smul_apply, smul_eq_mul, InformationTheory.slepianBangsFim_apply]
  fin_cases r <;> fin_cases s <;>
    simp only [fimMatrix, Fin.zero_eta, Fin.mk_one, fin3_mk_two, Fin.isValue, vec3_zero,
      vec3_one, vec3_two]
  · rw [h11]; ring
  · rw [h12]; ring
  · rw [h12_im]; ring
  · rw [h12]; ring
  · rw [h22]; ring
  · rw [h22_im]; ring
  · rw [h12_im]; ring
  · rw [h22_im]; ring
  · rw [h22]; ring

/-- General Cramér-Rao bound
$\mathrm{CRB}(\theta) = \frac{\sigma^2}{2 |\alpha|^2}
\left(\|\dot{\boldsymbol{\mu}}(\theta)\|^2 -
\frac{|\dot{\boldsymbol{\mu}}(\theta)^H \boldsymbol{\mu}(\theta)|^2}
{\|\boldsymbol{\mu}(\theta)\|^2}\right)^{-1}$ for target angle estimation. -/
noncomputable def cramerRaoBoundGeneral {ι : Type*} [Fintype ι] (σ_sq : ℝ) (α : ℂ)
    (μ dμ : ι → ℂ) : ℝ :=
  (σ_sq / (2 * ‖α‖ ^ 2)) *
    ((∑ i : ι, ‖dμ i‖ ^ 2) - ‖∑ i : ι, star (dμ i) * μ i‖ ^ 2 / (∑ i : ι, ‖μ i‖ ^ 2))⁻¹

/-- Definitional expansion of `cramerRaoBoundGeneral`. -/
theorem cramerRaoBoundGeneral_def {ι : Type*} [Fintype ι] (σ_sq : ℝ) (α : ℂ)
    (μ dμ : ι → ℂ) :
    cramerRaoBoundGeneral σ_sq α μ dμ =
      (σ_sq / (2 * ‖α‖ ^ 2)) *
        ((∑ i : ι, ‖dμ i‖ ^ 2) -
          ‖∑ i : ι, star (dμ i) * μ i‖ ^ 2 / (∑ i : ι, ‖μ i‖ ^ 2))⁻¹ := rfl

/-- Explicit $3 \times 3$ inverse matrix $\mathbb{F}^{-1}(\boldsymbol{\zeta})$ of `fimMatrix`
computed via the Schur complement with respect to the bottom-right $2 \times 2$ scalar block
$\frac{2}{\sigma^2} \|\boldsymbol{\mu}(\theta)\|^2 \mathbf{I}_2$. -/
noncomputable def fimMatrixInv {ι : Type*} [Fintype ι] (σ_sq : ℝ) (α : ℂ)
    (μ dμ : ι → ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let m := ∑ i : ι, ‖μ i‖ ^ 2
  let z := ∑ i : ι, star (dμ i) * μ i
  let b₁ := (star α * z).re
  let b₂ := (Complex.I * star α * z).re
  let d := ‖α‖ ^ 2 * ((∑ i : ι, ‖dμ i‖ ^ 2) - ‖z‖ ^ 2 / m)
  ![![(σ_sq / 2) * d⁻¹,
      (σ_sq / 2) * (-b₁ / (m * d)),
      (σ_sq / 2) * (-b₂ / (m * d))],
    ![(σ_sq / 2) * (-b₁ / (m * d)),
      (σ_sq / 2) * (1 / m + b₁ ^ 2 / (m ^ 2 * d)),
      (σ_sq / 2) * (b₁ * b₂ / (m ^ 2 * d))],
    ![(σ_sq / 2) * (-b₂ / (m * d)),
      (σ_sq / 2) * (b₁ * b₂ / (m ^ 2 * d)),
      (σ_sq / 2) * (1 / m + b₂ ^ 2 / (m ^ 2 * d))]]

/-- Definitional expansion of `fimMatrixInv`. -/
theorem fimMatrixInv_def {ι : Type*} [Fintype ι] (σ_sq : ℝ) (α : ℂ) (μ dμ : ι → ℂ) :
    fimMatrixInv σ_sq α μ dμ =
      let m := ∑ i : ι, ‖μ i‖ ^ 2
      let z := ∑ i : ι, star (dμ i) * μ i
      let b₁ := (star α * z).re
      let b₂ := (Complex.I * star α * z).re
      let d := ‖α‖ ^ 2 * ((∑ i : ι, ‖dμ i‖ ^ 2) - ‖z‖ ^ 2 / m)
      ![![(σ_sq / 2) * d⁻¹,
          (σ_sq / 2) * (-b₁ / (m * d)),
          (σ_sq / 2) * (-b₂ / (m * d))],
        ![(σ_sq / 2) * (-b₁ / (m * d)),
          (σ_sq / 2) * (1 / m + b₁ ^ 2 / (m ^ 2 * d)),
          (σ_sq / 2) * (b₁ * b₂ / (m ^ 2 * d))],
        ![(σ_sq / 2) * (-b₂ / (m * d)),
          (σ_sq / 2) * (b₁ * b₂ / (m ^ 2 * d)),
          (σ_sq / 2) * (1 / m + b₂ ^ 2 / (m ^ 2 * d))]] := rfl

/-- The $(0, 0)$ entry of `fimMatrixInv` equals `cramerRaoBoundGeneral`. -/
theorem fimMatrixInv_zero_zero {ι : Type*} [Fintype ι] (σ_sq : ℝ) (α : ℂ) (μ dμ : ι → ℂ) :
    fimMatrixInv σ_sq α μ dμ 0 0 = cramerRaoBoundGeneral σ_sq α μ dμ := by
  unfold fimMatrixInv cramerRaoBoundGeneral
  dsimp only [Fin.isValue, Matrix.cons_val_zero]
  rw [mul_inv]
  ring

private theorem sq_re_add_sq_I_re (α z : ℂ) :
    (star α * z).re ^ 2 + (Complex.I * star α * z).re ^ 2 = ‖α‖ ^ 2 * ‖z‖ ^ 2 := by
  have h1 : (Complex.I * star α * z).re = -(star α * z).im := by
    rw [mul_assoc, Complex.I_mul_re]
  rw [h1, neg_sq, ← complex_norm_sq_eq, norm_mul, norm_star, mul_pow]

private def blockFim (c a b₁ b₂ m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![c * a, c * b₁, c * b₂],
    ![c * b₁, c * m, 0],
    ![c * b₂, 0, c * m]]

private noncomputable def blockFimInv (c_inv b₁ b₂ m d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![c_inv * d⁻¹, c_inv * (-b₁ / (m * d)), c_inv * (-b₂ / (m * d))],
    ![c_inv * (-b₁ / (m * d)), c_inv * (1 / m + b₁ ^ 2 / (m ^ 2 * d)),
      c_inv * (b₁ * b₂ / (m ^ 2 * d))],
    ![c_inv * (-b₂ / (m * d)), c_inv * (b₁ * b₂ / (m ^ 2 * d)),
      c_inv * (1 / m + b₂ ^ 2 / (m ^ 2 * d))]]

private theorem blockFim_mul_blockFimInv (c c_inv a b₁ b₂ m d : ℝ)
    (hc : c * c_inv = 1) (hm : m ≠ 0) (hd : d ≠ 0)
    (hd_eq : a * m - (b₁ ^ 2 + b₂ ^ 2) = d * m) :
    blockFim c a b₁ b₂ m * blockFimInv c_inv b₁ b₂ m d = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [blockFim, blockFimInv, Fin.zero_eta, Fin.mk_one, fin3_mk_two, Fin.isValue,
      vec3_zero, vec3_one, vec3_two, zero_mul] <;>
    dsimp
  · -- (0, 0)
    have h1 :
        c * a * (c_inv * d⁻¹) + c * b₁ * (c_inv * (-b₁ / (m * d))) +
          c * b₂ * (c_inv * (-b₂ / (m * d))) =
        (c * c_inv) * ((a * m - (b₁ ^ 2 + b₂ ^ 2)) / (d * m)) := by
      field_simp [hm, hd]
      ring
    rw [h1, hc, one_mul, hd_eq, div_self (mul_ne_zero hd hm)]
  · -- (0, 1)
    have h1 :
        c * a * (c_inv * (-b₁ / (m * d))) +
          c * b₁ * (c_inv * (1 / m + b₁ ^ 2 / (m ^ 2 * d))) +
          c * b₂ * (c_inv * (b₁ * b₂ / (m ^ 2 * d))) =
        (c * c_inv) * (b₁ * (d * m - (a * m - (b₁ ^ 2 + b₂ ^ 2))) / (m ^ 2 * d)) := by
      field_simp [hm, hd]
      ring
    rw [h1, hd_eq, sub_self, mul_zero, zero_div, mul_zero]
  · -- (0, 2)
    have h1 :
        c * a * (c_inv * (-b₂ / (m * d))) +
          c * b₁ * (c_inv * (b₁ * b₂ / (m ^ 2 * d))) +
          c * b₂ * (c_inv * (1 / m + b₂ ^ 2 / (m ^ 2 * d))) =
        (c * c_inv) * (b₂ * (d * m - (a * m - (b₁ ^ 2 + b₂ ^ 2))) / (m ^ 2 * d)) := by
      field_simp [hm, hd]
      ring
    rw [h1, hd_eq, sub_self, mul_zero, zero_div, mul_zero]
  · -- (1, 0)
    field_simp [hm, hd]
    ring
  · -- (1, 1)
    have h1 :
        c * b₁ * (c_inv * (-b₁ / (m * d))) +
          c * m * (c_inv * (1 / m + b₁ ^ 2 / (m ^ 2 * d))) + 0 =
        (c * c_inv) * ((m ^ 2 * d) / (m ^ 2 * d)) := by
      field_simp [hm, hd]
      ring
    rw [h1, hc, one_mul, div_self (mul_ne_zero (pow_ne_zero 2 hm) hd)]
  · -- (1, 2)
    field_simp [hm, hd]
    ring
  · -- (2, 0)
    field_simp [hm, hd]
    ring
  · -- (2, 1)
    field_simp [hm, hd]
    ring
  · -- (2, 2)
    have h1 :
        c * b₂ * (c_inv * (-b₂ / (m * d))) + 0 +
          c * m * (c_inv * (1 / m + b₂ ^ 2 / (m ^ 2 * d))) =
        (c * c_inv) * ((m ^ 2 * d) / (m ^ 2 * d)) := by
      field_simp [hm, hd]
      ring
    rw [h1, hc, one_mul, div_self (mul_ne_zero (pow_ne_zero 2 hm) hd)]

/-- Exact right-inverse verification $\mathbb{F}(\boldsymbol{\zeta})
\mathbb{F}^{-1}(\boldsymbol{\zeta}) = \mathbf{I}_3$ when $\sigma^2 \neq 0$, $\alpha \neq 0$,
$\|\boldsymbol{\mu}(\theta)\|^2 \neq 0$, and the Schur-complement Fisher information is nonzero. -/
theorem fimMatrix_mul_fimMatrixInv {ι : Type*} [Fintype ι] (σ_sq : ℝ) (α : ℂ) (μ dμ : ι → ℂ)
    (hσ : σ_sq ≠ 0) (hα : α ≠ 0) (hμ : (∑ i : ι, ‖μ i‖ ^ 2) ≠ 0)
    (h_info : (∑ i : ι, ‖dμ i‖ ^ 2) -
      ‖∑ i : ι, star (dμ i) * μ i‖ ^ 2 / (∑ i : ι, ‖μ i‖ ^ 2) ≠ 0) :
    fimMatrix σ_sq α μ dμ * fimMatrixInv σ_sq α μ dμ = 1 := by
  set m : ℝ := ∑ i : ι, ‖μ i‖ ^ 2
  set a : ℝ := ‖α‖ ^ 2 * ∑ i : ι, ‖dμ i‖ ^ 2
  set z : ℂ := ∑ i : ι, star (dμ i) * μ i
  set b₁ : ℝ := (star α * z).re
  set b₂ : ℝ := (Complex.I * star α * z).re
  set s : ℝ := (∑ i : ι, ‖dμ i‖ ^ 2) - ‖z‖ ^ 2 / m
  set d : ℝ := ‖α‖ ^ 2 * s
  have hα_sq : ‖α‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hα)
  have hd : d ≠ 0 := mul_ne_zero hα_sq h_info
  have hc : (2 / σ_sq) * (σ_sq / 2) = 1 := by field_simp [hσ]
  have hd_eq : a * m - (b₁ ^ 2 + b₂ ^ 2) = d * m := by
    rw [sq_re_add_sq_I_re α z]
    dsimp [a, d, s]
    field_simp [hμ]
  exact blockFim_mul_blockFimInv (2 / σ_sq) (σ_sq / 2) a b₁ b₂ m d hc hμ hd hd_eq

/-- The $(0, 0)$ entry $[\mathbb{F}^{-1}(\boldsymbol{\zeta})]_{0, 0}$ of the inverse Fisher
information matrix equals `cramerRaoBoundGeneral`. -/
theorem fimMatrix_inv_zero_zero {ι : Type*} [Fintype ι] (σ_sq : ℝ) (α : ℂ) (μ dμ : ι → ℂ)
    (hσ : σ_sq ≠ 0) (hα : α ≠ 0) (hμ : (∑ i : ι, ‖μ i‖ ^ 2) ≠ 0)
    (h_info : (∑ i : ι, ‖dμ i‖ ^ 2) -
      ‖∑ i : ι, star (dμ i) * μ i‖ ^ 2 / (∑ i : ι, ‖μ i‖ ^ 2) ≠ 0) :
    (fimMatrix σ_sq α μ dμ)⁻¹ 0 0 = cramerRaoBoundGeneral σ_sq α μ dμ := by
  rw [Matrix.inv_eq_right_inv (fimMatrix_mul_fimMatrixInv σ_sq α μ dμ hσ hα hμ h_info),
    fimMatrixInv_zero_zero]

end Papers.arxiv_2406_15945
