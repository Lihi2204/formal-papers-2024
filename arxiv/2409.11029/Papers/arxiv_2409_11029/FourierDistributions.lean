module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asghar Qadir, Aamina Jamshaid, "New
   identities for the family of Zeta function by using distributional representations",
   arXiv:2409.11029v1, https://arxiv.org/abs/2409.11029v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11029.ZetaFamily
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Fourier Transform Representations and Distributional Pairings

This module formalizes Section 1 (Eqs. (2)–(6)), Section 3 (Eqs. (15)–(33)), and the inner
product pairing identities of Section 4 (Eqs. (34), (36)–(37), (39)–(41), (43)–(45)) of Asghar
Qadir and Aamina Jamshaid, *New identities for the family of Zeta function by using
distributional representations* (`arXiv:2409.11029v1`).

## Main declarations

- `Papers.arxiv_2409_11029.paperFourierTransform`,
  `Papers.arxiv_2409_11029.paperFourierTransform_eq_fourierIntegral`: the paper's Fourier
  transform $\mathcal{F}[f; \tau] = \int_{-\infty}^\infty e^{\iota \tau x} f(x)\,dx$ and its
  exact identification with Mathlib's `Real.fourierIntegral`.
- `Papers.arxiv_2409_11029.gammaFTRKernel`, `Papers.arxiv_2409_11029.gammaFTRKernelExt`,
  `Papers.arxiv_2409_11029.vKernelExt`, `Papers.arxiv_2409_11029.vKernel`,
  `Papers.arxiv_2409_11029.hKernelExt`, `Papers.arxiv_2409_11029.hKernel`,
  `Papers.arxiv_2409_11029.gKernelExt`, `Papers.arxiv_2409_11029.gKernel`: the FTR kernel
  functions $f_\sigma$, $v_{a\sigma}^b$, $v_{a\sigma}$, $h_{a\sigma}^b$, $h_\sigma$,
  $g_\sigma^b$, and $g_\sigma$ (Eqs. (2), (5), (16), (18), (20), (22), (24), (26)).
- `Papers.arxiv_2409_11029.gamma_eq_paperFourierTransform`,
  `Papers.arxiv_2409_11029.extendedGamma_eq_paperFourierTransform`,
  `Papers.arxiv_2409_11029.extendedHurwitzLerchZeta_eq_paperFourierTransform`,
  `Papers.arxiv_2409_11029.hurwitzLerchZeta_eq_paperFourierTransform`,
  `Papers.arxiv_2409_11029.extendedHurwitzZeta_eq_paperFourierTransform`,
  `Papers.arxiv_2409_11029.hurwitzZetaIntegral_eq_paperFourierTransform`,
  `Papers.arxiv_2409_11029.extendedRiemannZeta_eq_paperFourierTransform`,
  `Papers.arxiv_2409_11029.riemannZeta_eq_paperFourierTransform`: Fourier transform
  representations via the substitution $t = e^x$ (Eqs. (2), (5), (15), (17), (19), (21), (23),
  (25)).
- `Papers.arxiv_2409_11029.gammaDRPairing`, `Papers.arxiv_2409_11029.zetaDRPairing`,
  `Papers.arxiv_2409_11029.extZetaDRPairing`, `Papers.arxiv_2409_11029.hurwitzDRPairing`,
  `Papers.arxiv_2409_11029.extHurwitzDRPairing`, `Papers.arxiv_2409_11029.lerchDRPairing`,
  `Papers.arxiv_2409_11029.extLerchDRPairing`: distributional inner product pairings
  (Eqs. (4), (6), (27)–(34), (37), (41), (45)).
- `Papers.arxiv_2409_11029.zetaDRPairing_exp`, `Papers.arxiv_2409_11029.zetaDRPairing_one`,
  `Papers.arxiv_2409_11029.zetaDRPairing_eta_multiplier`,
  `Papers.arxiv_2409_11029.extZetaDRPairing_one`: convergent series evaluations of the
  distributional inner products (Eqs. (36), (39)–(40), and Theorem 5's $2\pi / (e + 1)$ reduction).

## Source correspondence

- `main.tex` (`arXiv:2409.11029v1`, lines 88–114, Eqs. (2)–(6)):
  `paperFourierTransform`, `gammaFTRKernel`, `gammaFTRKernelExt`,
  `gamma_eq_paperFourierTransform`, `extendedGamma_eq_paperFourierTransform`, `gammaDRPairing`.
- `main.tex` (`arXiv:2409.11029v1`, lines 188–300, Eqs. (15)–(33)):
  `vKernelExt`, `vKernel`, `hKernelExt`, `hKernel`, `gKernelExt`, `gKernel`, FTR identities, and
  DR inner product pairings.
- `main.tex` (`arXiv:2409.11029v1`, lines 308–413, Eqs. (34)–(45)):
  `zetaDRPairing_exp`, `zetaDRPairing_one`, `zetaDRPairing_eta_multiplier`,
  `extZetaDRPairing_one`.

## Formalization notes

- In `main.tex` (`arXiv:2409.11029v1`, Eqs. (27)–(33) and (36),
  (39)–(40), (43)–(44)), expanding $(1 - e^{-e^x})^{-1} = \sum_{n=0}^\infty e^{-n e^x}$ and
  applying $\mathcal{F}[e^{(\sigma + r)x}; \tau] = 2\pi\delta(\tau - \iota(\sigma + r))$ produces
  a sum starting at $n = 0$ (whose $m = 0, n = 0$ term contributes $+1$ via $0^0 = 1$), whereas
  the true Mellin/Dirichlet series for $\zeta(s)$ and $\zeta(s, q)$ sums over $(n + 1)^{-s}$ and
  $(n + q)^{-s}$. In addition, Eq. (33) repeats the summation index $m$ twice (`\sum_{m=0}^\infty
  \sum_{n=0}^\infty \sum_{k=0}^\infty \sum_{m=0}^\infty`) where the fourth index is $l$.
-/

public section

namespace Papers.arxiv_2409_11029

open Complex MeasureTheory Set
open scoped FourierTransform Real Topology

/-! ### Fourier Transform Convention and FTR Kernels -/

/-- Fourier transform in the convention of `arXiv:2409.11029v1` (`Eqs. (2)–(3), (15)`):
$\mathcal{F}[f; \tau] = \int_{-\infty}^\infty e^{\iota \tau x} f(x)\,dx$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def paperFourierTransform (f : ℝ → ℂ) (τ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ)) * f x

/-- Definitional unfolding of `paperFourierTransform`. -/
theorem paperFourierTransform_def (f : ℝ → ℂ) (τ : ℝ) :
    paperFourierTransform f τ =
      ∫ x : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ)) * f x := rfl

/-- Exact bridge between `paperFourierTransform` and Mathlib's `Real.fourierIntegral` (`𝓕`):
$\mathcal{F}[f; \tau] = \widehat{f}(-\tau / (2\pi))$. -/
theorem paperFourierTransform_eq_fourierIntegral (f : ℝ → ℂ) (τ : ℝ) :
    paperFourierTransform f τ = 𝓕 f (-τ / (2 * Real.pi)) := by
  rw [paperFourierTransform, Real.fourier_real_eq_integral_exp_smul]
  congr 1 with x
  rw [smul_eq_mul]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- Gamma FTR kernel $f_\sigma(x) = e^{\sigma x} e^{-e^x}$ (`arXiv:2409.11029v1`, Eqs. (2), (4)). -/
@[nolint defsWithUnderscore]
noncomputable def gammaFTRKernel (σ x : ℝ) : ℂ :=
  Complex.exp ((σ : ℂ) * (x : ℂ) - Complex.exp (x : ℂ))

/-- Extended gamma FTR kernel $f_\sigma^b(x) = e^{\sigma x} e^{-e^x - b e^{-x}}$
(`arXiv:2409.11029v1`, Eq. (5)). -/
@[nolint defsWithUnderscore]
noncomputable def gammaFTRKernelExt (σ b x : ℝ) : ℂ :=
  Complex.exp ((σ : ℂ) * (x : ℂ) - Complex.exp (x : ℂ) - (b : ℂ) * Complex.exp (-(x : ℂ)))

/-- Extended Hurwitz–Lerch FTR kernel
$v_{a\sigma}^b(x, z) := \frac{e^{\sigma x} e^{-a e^x - b e^{-x}}}{1 - z e^{-e^x}}$
(`arXiv:2409.11029v1`, Eq. (16)). -/
@[nolint defsWithUnderscore]
noncomputable def vKernelExt (a : ℂ) (σ b : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp ((σ : ℂ) * (x : ℂ)) *
    Complex.exp (-a * Complex.exp (x : ℂ) - (b : ℂ) * Complex.exp (-(x : ℂ))) /
    (1 - z * Complex.exp (-Complex.exp (x : ℂ)))

/-- Hurwitz–Lerch FTR kernel
$v_{a\sigma}(x, z) := \frac{e^{\sigma x} e^{-a e^x}}{1 - z e^{-e^x}}$
(`arXiv:2409.11029v1`, Eq. (18)). -/
@[nolint defsWithUnderscore]
noncomputable def vKernel (a : ℂ) (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp ((σ : ℂ) * (x : ℂ)) * Complex.exp (-a * Complex.exp (x : ℂ)) /
    (1 - z * Complex.exp (-Complex.exp (x : ℂ)))

/-- Extended Hurwitz FTR kernel
$h_{a\sigma}^b(x) := \frac{e^{\sigma x} e^{-a e^x - b e^{-x}}}{1 - e^{-e^x}}$
(`arXiv:2409.11029v1`, Eq. (20)). -/
@[nolint defsWithUnderscore]
noncomputable def hKernelExt (a : ℂ) (σ b : ℝ) (x : ℝ) : ℂ :=
  Complex.exp ((σ : ℂ) * (x : ℂ)) *
    Complex.exp (-a * Complex.exp (x : ℂ) - (b : ℂ) * Complex.exp (-(x : ℂ))) /
    (1 - Complex.exp (-Complex.exp (x : ℂ)))

/-- Hurwitz FTR kernel
$h_\sigma(x) := \frac{e^{\sigma x - a e^x}}{1 - e^{-e^x}}$
(`arXiv:2409.11029v1`, Eq. (22)). -/
@[nolint defsWithUnderscore]
noncomputable def hKernel (a : ℂ) (σ : ℝ) (x : ℝ) : ℂ :=
  Complex.exp ((σ : ℂ) * (x : ℂ) - a * Complex.exp (x : ℂ)) /
    (1 - Complex.exp (-Complex.exp (x : ℂ)))

/-- Extended Riemann zeta FTR kernel
$g_\sigma^b(x) := \frac{e^{\sigma x - b e^{-x} - e^x}}{1 - e^{-e^x}}$
(`arXiv:2409.11029v1`, Eq. (24)). -/
@[nolint defsWithUnderscore]
noncomputable def gKernelExt (σ b : ℝ) (x : ℝ) : ℂ :=
  Complex.exp ((σ : ℂ) * (x : ℂ) - (b : ℂ) * Complex.exp (-(x : ℂ)) - Complex.exp (x : ℂ)) /
    (1 - Complex.exp (-Complex.exp (x : ℂ)))

/-- Riemann zeta FTR kernel
$g_\sigma(x) := \frac{e^{\sigma x - e^x}}{1 - e^{-e^x}}$
(`arXiv:2409.11029v1`, Eq. (26)). -/
@[nolint defsWithUnderscore]
noncomputable def gKernel (σ : ℝ) (x : ℝ) : ℂ :=
  Complex.exp ((σ : ℂ) * (x : ℂ) - Complex.exp (x : ℂ)) /
    (1 - Complex.exp (-Complex.exp (x : ℂ)))

/-! ### Exponential Substitution $t = e^x$ and Fourier Transform Representations -/

private lemma integral_Ioi_eq_integral_univ_exp (F : ℝ → ℂ) :
    (∫ t in Ioi (0 : ℝ), F t) = ∫ x : ℝ, (Real.exp x : ℂ) * F (Real.exp x) := by
  have himg : Real.exp '' univ = Ioi (0 : ℝ) := Set.image_univ.trans Real.range_exp
  rw [← himg,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn F,
    MeasureTheory.Measure.restrict_univ]
  congr 1 with x
  rw [abs_of_pos (Real.exp_pos x), Complex.real_smul]

private lemma exp_sub_one_cpow_mul_exp (σ τ x : ℝ) :
    ((Real.exp x : ℂ) ^ (((σ : ℂ) + Complex.I * (τ : ℂ)) - 1)) * (Real.exp x : ℂ) =
      Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ)) * Complex.exp ((σ : ℂ) * (x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- Fourier transform representation of the extended gamma function (`arXiv:2409.11029v1`, Eq. (5)):
$\Gamma_b(\sigma + \iota\tau) = \mathcal{F}[f_\sigma^b(x); \tau]$. -/
theorem extendedGamma_eq_paperFourierTransform (b σ τ : ℝ) :
    extendedGamma b ((σ : ℂ) + Complex.I * (τ : ℂ)) =
      paperFourierTransform (gammaFTRKernelExt σ b) τ := by
  rw [extendedGamma_def, integral_Ioi_eq_integral_univ_exp, paperFourierTransform]
  congr 1 with x
  dsimp only [gammaFTRKernelExt]
  have hmul :
      (Real.exp x : ℂ) *
          ((Real.exp x : ℂ) ^ (((σ : ℂ) + Complex.I * (τ : ℂ)) - 1) *
            Complex.exp (-(Real.exp x : ℂ) - (b : ℂ) / (Real.exp x : ℂ))) =
        ((Real.exp x : ℂ) ^ (((σ : ℂ) + Complex.I * (τ : ℂ)) - 1) * (Real.exp x : ℂ)) *
          Complex.exp (-(Real.exp x : ℂ) - (b : ℂ) / (Real.exp x : ℂ)) := by ring
  rw [hmul, exp_sub_one_cpow_mul_exp, mul_assoc, ← Complex.exp_add]
  congr 2
  rw [Complex.ofReal_exp, div_eq_mul_inv, ← Complex.exp_neg]
  ring

/-- Fourier transform representation of the gamma function (`arXiv:2409.11029v1`, Eq. (2)):
for $\sigma > 0$, $\Gamma(\sigma + \iota\tau) = \mathcal{F}[f_\sigma(x); \tau]$. -/
theorem gamma_eq_paperFourierTransform {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    Complex.Gamma ((σ : ℂ) + Complex.I * (τ : ℂ)) =
      paperFourierTransform (gammaFTRKernel σ) τ := by
  have hre : 0 < ((σ : ℂ) + Complex.I * (τ : ℂ)).re := by simp [hσ]
  rw [← extendedGamma_zero_eq_Gamma hre, extendedGamma_eq_paperFourierTransform]
  congr 1 with x
  simp [gammaFTRKernelExt, gammaFTRKernel]

/-- Fourier transform representation of the extended Hurwitz–Lerch zeta function
(`arXiv:2409.11029v1`, Eq. (15)):
$\Phi(z, \sigma + \iota\tau, a; b) = \frac{1}{\Gamma(\sigma + \iota\tau)}
\mathcal{F}[v_{a\sigma}^b(x, z); \tau]$. -/
theorem extendedHurwitzLerchZeta_eq_paperFourierTransform (z a : ℂ) (σ τ b : ℝ) :
    extendedHurwitzLerchZeta z ((σ : ℂ) + Complex.I * (τ : ℂ)) a b =
      (Complex.Gamma ((σ : ℂ) + Complex.I * (τ : ℂ)))⁻¹ *
        paperFourierTransform (vKernelExt a σ b z) τ := by
  rw [extendedHurwitzLerchZeta_def, integral_Ioi_eq_integral_univ_exp, paperFourierTransform]
  congr 1
  congr 1 with x
  dsimp only [vKernelExt]
  have hmul :
      (Real.exp x : ℂ) *
          ((Real.exp x : ℂ) ^ (((σ : ℂ) + Complex.I * (τ : ℂ)) - 1) *
            Complex.exp (-a * (Real.exp x : ℂ) - (b : ℂ) / (Real.exp x : ℂ)) /
              (1 - z * (Real.exp (-Real.exp x) : ℂ))) =
        ((Real.exp x : ℂ) ^ (((σ : ℂ) + Complex.I * (τ : ℂ)) - 1) * (Real.exp x : ℂ)) *
          Complex.exp (-a * (Real.exp x : ℂ) - (b : ℂ) / (Real.exp x : ℂ)) /
          (1 - z * (Real.exp (-Real.exp x) : ℂ)) := by ring
  rw [hmul, exp_sub_one_cpow_mul_exp]
  simp only [Complex.ofReal_exp, Complex.ofReal_neg, div_eq_mul_inv, ← Complex.exp_neg]
  ring

/-- Fourier transform representation of the Hurwitz–Lerch zeta function
(`arXiv:2409.11029v1`, Eq. (17)):
$\Phi(z, \sigma + \iota\tau, a) = \frac{1}{\Gamma(\sigma + \iota\tau)}
\mathcal{F}[v_{a\sigma}(x, z); \tau]$. -/
theorem hurwitzLerchZeta_eq_paperFourierTransform (z a : ℂ) (σ τ : ℝ) :
    hurwitzLerchZeta z ((σ : ℂ) + Complex.I * (τ : ℂ)) a =
      (Complex.Gamma ((σ : ℂ) + Complex.I * (τ : ℂ)))⁻¹ *
        paperFourierTransform (vKernel a σ z) τ := by
  rw [← extendedHurwitzLerchZeta_zero, extendedHurwitzLerchZeta_eq_paperFourierTransform]
  congr 2 with x
  simp [vKernelExt, vKernel]

/-- Fourier transform representation of the extended Hurwitz zeta function
(`arXiv:2409.11029v1`, Eq. (19)):
$\zeta_b(\sigma + \iota\tau, a) = \frac{1}{\Gamma(\sigma + \iota\tau)}
\mathcal{F}[h_{a\sigma}^b(x); \tau]$. -/
theorem extendedHurwitzZeta_eq_paperFourierTransform (a : ℂ) (σ τ b : ℝ) :
    extendedHurwitzZeta b ((σ : ℂ) + Complex.I * (τ : ℂ)) a =
      (Complex.Gamma ((σ : ℂ) + Complex.I * (τ : ℂ)))⁻¹ *
        paperFourierTransform (hKernelExt a σ b) τ := by
  rw [← extendedHurwitzLerchZeta_one, extendedHurwitzLerchZeta_eq_paperFourierTransform]
  congr 2 with x
  simp [vKernelExt, hKernelExt]

/-- Fourier transform representation of the Hurwitz zeta function
(`arXiv:2409.11029v1`, Eq. (21)):
$\zeta(\sigma + \iota\tau, a) = \frac{1}{\Gamma(\sigma + \iota\tau)}
\mathcal{F}[h_\sigma(x); \tau]$. -/
theorem hurwitzZetaIntegral_eq_paperFourierTransform (a : ℂ) (σ τ : ℝ) :
    hurwitzZetaIntegral a ((σ : ℂ) + Complex.I * (τ : ℂ)) =
      (Complex.Gamma ((σ : ℂ) + Complex.I * (τ : ℂ)))⁻¹ *
        paperFourierTransform (hKernel a σ) τ := by
  rw [← extendedHurwitzZeta_zero, extendedHurwitzZeta_eq_paperFourierTransform]
  congr 2 with x
  simp [hKernelExt, hKernel, Complex.exp_add, sub_eq_add_neg]

/-- Fourier transform representation of the extended Riemann zeta function
(`arXiv:2409.11029v1`, Eq. (23)):
$\zeta_b(\sigma + \iota\tau) = \frac{1}{\Gamma(\sigma + \iota\tau)}
\mathcal{F}[g_\sigma^b(x); \tau]$. -/
theorem extendedRiemannZeta_eq_paperFourierTransform (σ τ b : ℝ) :
    extendedRiemannZeta b ((σ : ℂ) + Complex.I * (τ : ℂ)) =
      (Complex.Gamma ((σ : ℂ) + Complex.I * (τ : ℂ)))⁻¹ *
        paperFourierTransform (gKernelExt σ b) τ := by
  rw [← extendedHurwitzZeta_one, extendedHurwitzZeta_eq_paperFourierTransform]
  congr 2 with x
  simp only [hKernelExt, gKernelExt, neg_one_mul, ← Complex.exp_add]
  congr 2
  ring

/-- Fourier transform representation of the Riemann zeta function
(`arXiv:2409.11029v1`, Eq. (25)):
for $\sigma > 1$,
$\zeta(\sigma + \iota\tau) = \frac{1}{\Gamma(\sigma + \iota\tau)}
\mathcal{F}[g_\sigma(x); \tau]$. -/
theorem riemannZeta_eq_paperFourierTransform {σ : ℝ} (hσ : 1 < σ) (τ : ℝ) :
    riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) =
      (Complex.Gamma ((σ : ℂ) + Complex.I * (τ : ℂ)))⁻¹ *
        paperFourierTransform (gKernel σ) τ := by
  have hre : 1 < ((σ : ℂ) + Complex.I * (τ : ℂ)).re := by simp [hσ]
  rw [← extendedRiemannZeta_zero_eq_riemannZeta hre, extendedRiemannZeta_eq_paperFourierTransform]
  congr 2 with x
  simp [gKernelExt, gKernel]

/-! ### Distributional Representations and Inner Product Pairings -/

/-- Distributional pairing of the Gamma DR (`arXiv:2409.11029v1`, Eqs. (4), (37), (41), (45)):
$\langle \Gamma(s), \psi(s) \rangle_{\mathrm{DR}} =
2\pi \sum_{m=0}^\infty \frac{(-1)^m}{m!} \psi(-m)$. -/
@[nolint defsWithUnderscore]
noncomputable def gammaDRPairing (ψ : ℂ → ℂ) : ℂ :=
  2 * (Real.pi : ℂ) * ∑' m : ℕ, (-1 : ℂ) ^ m / (m.factorial : ℂ) * ψ (-(m : ℂ))

/-- Distributional pairing of the extended Gamma DR (`arXiv:2409.11029v1`, Eq. (6)):
$\langle \Gamma_b(s), \psi(s) \rangle_{\mathrm{DR}} =
2\pi \sum_{n=0}^\infty \sum_{m=0}^\infty \frac{(-1)^{n+m} b^n}{m! n!} \psi(-(m - n))$. -/
@[nolint defsWithUnderscore]
noncomputable def extendedGammaDRPairing (b : ℝ) (ψ : ℂ → ℂ) : ℂ :=
  2 * (Real.pi : ℂ) *
    ∑' n : ℕ, ∑' m : ℕ,
      (-1 : ℂ) ^ (n + m) * (b : ℂ) ^ n / ((m.factorial : ℂ) * (n.factorial : ℂ)) *
        ψ (-(((m : ℤ) - (n : ℤ) : ℤ) : ℂ))

/-- Distributional pairing of the RZF against $\Gamma(s)\phi(s)$ (`arXiv:2409.11029v1`, Eq. (34)):
$\langle \zeta(s), \Gamma(s)\phi(s) \rangle_{\mathrm{DR}} =
2\pi \sum_{l=0}^\infty \sum_{n=0}^\infty \sum_{m=0}^\infty
(-1)^l \frac{(-n)^m}{l! m!} \phi(-(l + m))$. -/
@[nolint defsWithUnderscore]
noncomputable def zetaDRPairing (ϕ : ℂ → ℂ) : ℂ :=
  2 * (Real.pi : ℂ) *
    ∑' l : ℕ, ∑' n : ℕ, ∑' m : ℕ,
      (-1 : ℂ) ^ l * ((-n : ℂ) ^ m / ((l.factorial : ℂ) * (m.factorial : ℂ))) *
        ϕ (-((l + m : ℕ) : ℂ))

/-- Distributional pairing of the eRZF against $\Gamma(s)\phi(s)$
(`arXiv:2409.11029v1`, Eq. (29)). -/
@[nolint defsWithUnderscore]
noncomputable def extZetaDRPairing (b : ℝ) (ϕ : ℂ → ℂ) : ℂ :=
  2 * (Real.pi : ℂ) *
    ∑' n : ℕ, ∑' k : ℕ, ∑' m : ℕ, ∑' l : ℕ,
      (-1 : ℂ) ^ k * ((-n : ℂ) ^ m * (-(b : ℂ)) ^ l /
        ((k.factorial : ℂ) * (l.factorial : ℂ) * (m.factorial : ℂ))) *
        ϕ (-(((k : ℤ) - (l : ℤ) + (m : ℤ) : ℤ) : ℂ))

/-- Distributional pairing of the HZF against $\Gamma(s)\phi(s)$
(`arXiv:2409.11029v1`, Eq. (30)). -/
@[nolint defsWithUnderscore]
noncomputable def hurwitzDRPairing (q : ℂ) (ϕ : ℂ → ℂ) : ℂ :=
  2 * (Real.pi : ℂ) *
    ∑' n : ℕ, ∑' m : ℕ, ∑' k : ℕ,
      ((-n : ℂ) ^ k * (-q) ^ m / ((n.factorial : ℂ) * (k.factorial : ℂ))) *
        ϕ (-((k + m : ℕ) : ℂ))

/-- Distributional pairing of the eHZF against $\Gamma(s)\phi(s)$
(`arXiv:2409.11029v1`, Eq. (31)). -/
@[nolint defsWithUnderscore]
noncomputable def extHurwitzDRPairing (b : ℝ) (q : ℂ) (ϕ : ℂ → ℂ) : ℂ :=
  2 * (Real.pi : ℂ) *
    ∑' n : ℕ, ∑' l : ℕ, ∑' m : ℕ, ∑' k : ℕ,
      ((-n : ℂ) ^ k * (-(b : ℂ)) ^ l * (-q) ^ m /
        ((n.factorial : ℂ) * (l.factorial : ℂ) * (k.factorial : ℂ))) *
        ϕ (-(((k : ℤ) - (l : ℤ) + (m : ℤ) : ℤ) : ℂ))

/-- Distributional pairing of the HLZF against $\Gamma(s)\phi(s)$
(`arXiv:2409.11029v1`, Eq. (32)). -/
@[nolint defsWithUnderscore]
noncomputable def lerchDRPairing (z a : ℂ) (ϕ : ℂ → ℂ) : ℂ :=
  2 * (Real.pi : ℂ) *
    ∑' n : ℕ, ∑' m : ℕ, ∑' k : ℕ,
      ((-a) ^ n * (-z) ^ k * (m : ℂ) ^ k / ((n.factorial : ℂ) * (k.factorial : ℂ))) *
        ϕ (-((n + k : ℕ) : ℂ))

/-- Distributional pairing of the eHLZF against $\Gamma(s)\phi(s)$
(`arXiv:2409.11029v1`, Eq. (33)). -/
@[nolint defsWithUnderscore]
noncomputable def extLerchDRPairing (z a : ℂ) (b : ℝ) (ϕ : ℂ → ℂ) : ℂ :=
  2 * (Real.pi : ℂ) *
    ∑' m : ℕ, ∑' n : ℕ, ∑' k : ℕ, ∑' l : ℕ,
      ((-a) ^ m * (-(b : ℂ)) ^ l * z ^ n * (-n : ℂ) ^ k /
        ((m.factorial : ℂ) * (k.factorial : ℂ) * (l.factorial : ℂ))) *
        ϕ (-(((n : ℤ) + (k : ℤ) - (l : ℤ) : ℤ) : ℂ))

/-! ### Exact Evaluation of Distributional Pairings on Exponential Test Functions -/

private lemma tsum_pow_div_factorial_eq_exp (w : ℂ) :
    (∑' k : ℕ, w ^ k / (k.factorial : ℂ)) = Complex.exp w := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

private lemma tsum_neg_mul_pow_div_factorial_eq_exp (w : ℂ) :
    (∑' k : ℕ, (-w) ^ k / (k.factorial : ℂ)) = Complex.exp (-w) :=
  tsum_pow_div_factorial_eq_exp (-w)

private noncomputable def zetaDRPairingExpTerm (c : ℝ) (l n m : ℕ) : ℂ :=
  (-1 : ℂ) ^ l * ((-n : ℂ) ^ m / ((l.factorial : ℂ) * (m.factorial : ℂ))) *
    Complex.exp (-(c : ℂ) * (-((l + m : ℕ) : ℂ)))

private lemma zetaDRPairingExpTerm_eq (c : ℝ) (l n m : ℕ) :
    zetaDRPairingExpTerm c l n m =
      ((-1 : ℂ) ^ l * Complex.exp ((c : ℂ) * (l : ℂ)) / (l.factorial : ℂ)) *
        ((-(n : ℂ) * Complex.exp (c : ℂ)) ^ m / (m.factorial : ℂ)) := by
  dsimp only [zetaDRPairingExpTerm]
  have hexp1 : Complex.exp (-(c : ℂ) * (-((l + m : ℕ) : ℂ))) =
      Complex.exp ((c : ℂ) * (l : ℂ)) * Complex.exp (c : ℂ) ^ m := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp1, mul_pow]
  ring

private lemma summable_zetaDRPairingExpTerm_m (c : ℝ) (l n : ℕ) :
    Summable (fun m : ℕ ↦ zetaDRPairingExpTerm c l n m) := by
  simp_rw [zetaDRPairingExpTerm_eq]
  have hsum : Summable (fun m : ℕ ↦ (-(n : ℂ) * Complex.exp (c : ℂ)) ^ m / (m.factorial : ℂ)) := by
    refine Summable.of_norm ?_
    simpa [norm_div, norm_pow] using
      Real.summable_pow_div_factorial ‖-(n : ℂ) * Complex.exp (c : ℂ)‖
  exact hsum.mul_left _

private lemma tsum_zetaDRPairingExpTerm_m (c : ℝ) (l n : ℕ) :
    (∑' m : ℕ, zetaDRPairingExpTerm c l n m) =
      ((-1 : ℂ) ^ l * Complex.exp ((c : ℂ) * (l : ℂ)) / (l.factorial : ℂ)) *
        (Complex.exp (-(Real.exp c : ℂ))) ^ n := by
  simp_rw [zetaDRPairingExpTerm_eq, tsum_mul_left, tsum_pow_div_factorial_eq_exp]
  congr 1
  rw [← Complex.exp_nat_mul, Complex.ofReal_exp]
  congr 1
  ring

private lemma norm_exp_neg_exp_lt_one (c : ℝ) : ‖Complex.exp (-(Real.exp c : ℂ))‖ < 1 := by
  rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff, Left.neg_neg_iff]
  exact Real.exp_pos c

private lemma summable_zetaDRPairingExpTerm_n (c : ℝ) (l : ℕ) :
    Summable (fun n : ℕ ↦ ∑' m : ℕ, zetaDRPairingExpTerm c l n m) := by
  simp_rw [tsum_zetaDRPairingExpTerm_m]
  exact (hasSum_geometric_of_norm_lt_one (norm_exp_neg_exp_lt_one c)).summable.mul_left _

private lemma tsum_zetaDRPairingExpTerm_n (c : ℝ) (l : ℕ) :
    (∑' n : ℕ, ∑' m : ℕ, zetaDRPairingExpTerm c l n m) =
      ((-1 : ℂ) ^ l * Complex.exp ((c : ℂ) * (l : ℂ)) / (l.factorial : ℂ)) *
        (1 - Complex.exp (-(Real.exp c : ℂ)))⁻¹ := by
  simp_rw [tsum_zetaDRPairingExpTerm_m, tsum_mul_left]
  rw [(hasSum_geometric_of_norm_lt_one (norm_exp_neg_exp_lt_one c)).tsum_eq]

private lemma summable_zetaDRPairingExpTerm_l (c : ℝ) :
    Summable (fun l : ℕ ↦ ∑' n : ℕ, ∑' m : ℕ, zetaDRPairingExpTerm c l n m) := by
  simp_rw [tsum_zetaDRPairingExpTerm_n]
  have hsum :
      Summable
        (fun l : ℕ ↦ (-1 : ℂ) ^ l * Complex.exp ((c : ℂ) * (l : ℂ)) / (l.factorial : ℂ)) := by
    have hrew : ∀ l : ℕ,
        (-1 : ℂ) ^ l * Complex.exp ((c : ℂ) * (l : ℂ)) / (l.factorial : ℂ) =
          (-Complex.exp (c : ℂ)) ^ l / (l.factorial : ℂ) := by
      intro l
      congr 1
      calc (-1 : ℂ) ^ l * Complex.exp ((c : ℂ) * (l : ℂ))
          = (-1 : ℂ) ^ l * Complex.exp (c : ℂ) ^ l := by
            rw [← Complex.exp_nat_mul]; congr 2; ring
        _ = (-Complex.exp (c : ℂ)) ^ l := by rw [← mul_pow]; congr 1; ring
    simp_rw [hrew]
    refine Summable.of_norm ?_
    simpa [norm_div, norm_pow] using Real.summable_pow_div_factorial ‖-Complex.exp (c : ℂ)‖
  exact hsum.mul_right _

/-- Evaluation of the RZF distributional pairing `zetaDRPairing` on exponential test functions
$\phi(s) = e^{-c s}$ ($c \in \mathbb{R}$):
$\langle \zeta(s), \Gamma(s) e^{-c s} \rangle_{\mathrm{DR}} = \frac{2\pi}{e^{e^c} - 1}$. -/
theorem zetaDRPairing_exp (c : ℝ) :
    zetaDRPairing (fun s ↦ Complex.exp (-(c : ℂ) * s)) =
      2 * (Real.pi : ℂ) / (Complex.exp (Real.exp c) - 1) := by
  rw [zetaDRPairing, div_eq_mul_inv]
  congr 1
  change (∑' l : ℕ, ∑' n : ℕ, ∑' m : ℕ, zetaDRPairingExpTerm c l n m) = _
  simp_rw [tsum_zetaDRPairingExpTerm_n, tsum_mul_right]
  have hl_sum :
      (∑' l : ℕ, (-1 : ℂ) ^ l * Complex.exp ((c : ℂ) * (l : ℂ)) / (l.factorial : ℂ)) =
        Complex.exp (-(Real.exp c : ℂ)) := by
    have hrew : ∀ l : ℕ,
        (-1 : ℂ) ^ l * Complex.exp ((c : ℂ) * (l : ℂ)) / (l.factorial : ℂ) =
          (-Complex.exp (c : ℂ)) ^ l / (l.factorial : ℂ) := by
      intro l
      congr 1
      calc (-1 : ℂ) ^ l * Complex.exp ((c : ℂ) * (l : ℂ))
          = (-1 : ℂ) ^ l * Complex.exp (c : ℂ) ^ l := by
            rw [← Complex.exp_nat_mul]; congr 2; ring
        _ = (-Complex.exp (c : ℂ)) ^ l := by rw [← mul_pow]; congr 1; ring
    simp_rw [hrew, tsum_pow_div_factorial_eq_exp, Complex.ofReal_exp]
  rw [hl_sum]
  have hexp_ne : Complex.exp (Real.exp c) ≠ 0 := Complex.exp_ne_zero _
  rw [Complex.exp_neg, Complex.ofReal_exp]
  field_simp

/-- Evaluation of Eq. (36) (`arXiv:2409.11029v1`, line 327): for $\phi(s) = 1$,
$\langle \zeta(s), \Gamma(s) \rangle_{\mathrm{DR}} = \frac{2\pi}{e - 1}$. -/
theorem zetaDRPairing_one :
    zetaDRPairing (fun _ ↦ 1) = 2 * (Real.pi : ℂ) / (Complex.exp 1 - 1) := by
  have h := zetaDRPairing_exp 0
  simpa using h

/-- Evaluation of the Dirichlet eta test function $\phi(s) = 1 - 2^{1 - s}$ in Theorem 5
(`arXiv:2409.11029v1`, lines 406–408):
$\langle \zeta(s), \Gamma(s)(1 - 2^{1 - s}) \rangle_{\mathrm{DR}} = \frac{2\pi}{e + 1}$. -/
theorem zetaDRPairing_eta_multiplier :
    zetaDRPairing (fun s ↦ 1 - (2 : ℂ) ^ (1 - s)) =
      2 * (Real.pi : ℂ) / (Complex.exp 1 + 1) := by
  have h0 := zetaDRPairing_exp 0
  have hexp0 : Complex.exp (Real.exp (0 : ℝ)) = Complex.exp 1 := by simp
  rw [hexp0] at h0
  have hlog2 := zetaDRPairing_exp (Real.log 2)
  have hexp_log2 : Complex.exp (Real.exp (Real.log 2)) = Complex.exp 2 := by
    rw [Real.exp_log two_pos]
    push_cast
    rfl
  rw [hexp_log2] at hlog2
  have hsplit :
      zetaDRPairing (fun s ↦ 1 - (2 : ℂ) ^ (1 - s)) =
        zetaDRPairing (fun s ↦ Complex.exp (-(0 : ℝ) * s)) -
          2 * zetaDRPairing (fun s ↦ Complex.exp (-(Real.log 2 : ℝ) * s)) := by
    have hterm_eq : ∀ l n m : ℕ,
        (-1 : ℂ) ^ l * ((-n : ℂ) ^ m / ((l.factorial : ℂ) * (m.factorial : ℂ))) *
            (1 - (2 : ℂ) ^ (1 - (-((l + m : ℕ) : ℂ)))) =
          zetaDRPairingExpTerm 0 l n m - 2 * zetaDRPairingExpTerm (Real.log 2) l n m := by
      intro l n m
      dsimp only [zetaDRPairingExpTerm]
      have h2pow : (2 : ℂ) ^ (1 - (-((l + m : ℕ) : ℂ))) =
          2 * Complex.exp (-(Real.log 2 : ℂ) * (-((l + m : ℕ) : ℂ))) := by
        rw [sub_neg_eq_add, add_comm (1 : ℂ), Complex.cpow_add _ _ two_ne_zero,
          Complex.cpow_one, mul_comm, Complex.cpow_def_of_ne_zero two_ne_zero]
        have hlog2c : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
          rw [← Complex.ofReal_ofNat, Complex.ofReal_log two_pos.le]
        rw [hlog2c]
        congr 2
        ring
      rw [h2pow]
      simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
      ring
    have hm_split : ∀ l n : ℕ,
        (∑' m : ℕ,
          (-1 : ℂ) ^ l * ((-n : ℂ) ^ m / ((l.factorial : ℂ) * (m.factorial : ℂ))) *
            (1 - (2 : ℂ) ^ (1 - (-((l + m : ℕ) : ℂ))))) =
          (∑' m : ℕ, zetaDRPairingExpTerm 0 l n m) -
            2 * ∑' m : ℕ, zetaDRPairingExpTerm (Real.log 2) l n m := by
      intro l n
      simp_rw [hterm_eq]
      rw [Summable.tsum_sub (summable_zetaDRPairingExpTerm_m 0 l n)
        ((summable_zetaDRPairingExpTerm_m (Real.log 2) l n).mul_left 2), tsum_mul_left]
    have hn_split : ∀ l : ℕ,
        (∑' n : ℕ, ∑' m : ℕ,
          (-1 : ℂ) ^ l * ((-n : ℂ) ^ m / ((l.factorial : ℂ) * (m.factorial : ℂ))) *
            (1 - (2 : ℂ) ^ (1 - (-((l + m : ℕ) : ℂ))))) =
          (∑' n : ℕ, ∑' m : ℕ, zetaDRPairingExpTerm 0 l n m) -
            2 * ∑' n : ℕ, ∑' m : ℕ, zetaDRPairingExpTerm (Real.log 2) l n m := by
      intro l
      simp_rw [hm_split]
      rw [Summable.tsum_sub (summable_zetaDRPairingExpTerm_n 0 l)
        ((summable_zetaDRPairingExpTerm_n (Real.log 2) l).mul_left 2), tsum_mul_left]
    have hl_split :
        (∑' l : ℕ, ∑' n : ℕ, ∑' m : ℕ,
          (-1 : ℂ) ^ l * ((-n : ℂ) ^ m / ((l.factorial : ℂ) * (m.factorial : ℂ))) *
            (1 - (2 : ℂ) ^ (1 - (-((l + m : ℕ) : ℂ))))) =
          (∑' l : ℕ, ∑' n : ℕ, ∑' m : ℕ, zetaDRPairingExpTerm 0 l n m) -
            2 * ∑' l : ℕ, ∑' n : ℕ, ∑' m : ℕ, zetaDRPairingExpTerm (Real.log 2) l n m := by
      simp_rw [hn_split]
      rw [Summable.tsum_sub (summable_zetaDRPairingExpTerm_l 0)
        ((summable_zetaDRPairingExpTerm_l (Real.log 2)).mul_left 2), tsum_mul_left]
    simp only [zetaDRPairing]
    rw [hl_split]
    dsimp only [zetaDRPairingExpTerm]
    ring
  rw [hsplit, h0, hlog2]
  have h2 : Complex.exp 2 = Complex.exp 1 ^ 2 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hne1 : Complex.exp 1 - 1 ≠ 0 := by
    intro h
    have h1 : Complex.exp 1 = 1 := sub_eq_zero.mp h
    have hre := congrArg Complex.re h1
    rw [← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
    simp at hre
  have hne2 : Complex.exp 1 + 1 ≠ 0 := by
    intro h
    have h1 : Complex.exp 1 = -1 := eq_neg_of_add_eq_zero_left h
    have hre := congrArg Complex.re h1
    rw [← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
    simp at hre
    linarith [Real.exp_pos (1 : ℝ)]
  have hne3 : Complex.exp 1 ^ 2 - 1 ≠ 0 := by
    intro h
    apply mul_ne_zero hne1 hne2
    linear_combination h
  rw [h2]
  field_simp [hne1, hne2, hne3]
  ring

/-- Evaluation of Eq. (40) (`arXiv:2409.11029v1`, line 355): for $\phi(s) = 1$,
$\langle \zeta_b(s), \Gamma(s) \rangle_{\mathrm{DR}} = 2\pi \frac{e^{-b}}{e - 1}$. -/
theorem extZetaDRPairing_one (b : ℝ) :
    extZetaDRPairing b (fun _ ↦ 1) =
      2 * (Real.pi : ℂ) * Complex.exp (-(b : ℂ)) / (Complex.exp 1 - 1) := by
  have h_l : ∀ n k m : ℕ,
      (∑' l : ℕ,
        (-1 : ℂ) ^ k * ((-n : ℂ) ^ m * (-(b : ℂ)) ^ l /
          ((k.factorial : ℂ) * (l.factorial : ℂ) * (m.factorial : ℂ))) * 1) =
        ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * ((-n : ℂ) ^ m / (m.factorial : ℂ)) *
          Complex.exp (-(b : ℂ)) := by
    intro n k m
    have hrew : ∀ l : ℕ,
        (-1 : ℂ) ^ k * ((-n : ℂ) ^ m * (-(b : ℂ)) ^ l /
          ((k.factorial : ℂ) * (l.factorial : ℂ) * (m.factorial : ℂ))) * 1 =
          (((-1 : ℂ) ^ k / (k.factorial : ℂ)) * ((-n : ℂ) ^ m / (m.factorial : ℂ))) *
            ((-(b : ℂ)) ^ l / (l.factorial : ℂ)) := fun _ ↦ by ring
    simp_rw [hrew, tsum_mul_left, tsum_pow_div_factorial_eq_exp]
  have h_m : ∀ n k : ℕ,
      (∑' m : ℕ, ∑' l : ℕ,
        (-1 : ℂ) ^ k * ((-n : ℂ) ^ m * (-(b : ℂ)) ^ l /
          ((k.factorial : ℂ) * (l.factorial : ℂ) * (m.factorial : ℂ))) * 1) =
        ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * Complex.exp (-(b : ℂ)) *
          (Complex.exp (-1)) ^ n := by
    intro n k
    simp_rw [h_l]
    have hrew : ∀ m : ℕ,
        ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * ((-n : ℂ) ^ m / (m.factorial : ℂ)) *
          Complex.exp (-(b : ℂ)) =
          (((-1 : ℂ) ^ k / (k.factorial : ℂ)) * Complex.exp (-(b : ℂ))) *
            ((-(n : ℂ)) ^ m / (m.factorial : ℂ)) := fun _ ↦ by ring
    simp_rw [hrew, tsum_mul_left, tsum_pow_div_factorial_eq_exp]
    congr 1
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have h_k : ∀ n : ℕ,
      (∑' k : ℕ, ∑' m : ℕ, ∑' l : ℕ,
        (-1 : ℂ) ^ k * ((-n : ℂ) ^ m * (-(b : ℂ)) ^ l /
          ((k.factorial : ℂ) * (l.factorial : ℂ) * (m.factorial : ℂ))) * 1) =
        (Complex.exp (-1) * Complex.exp (-(b : ℂ))) * (Complex.exp (-1)) ^ n := by
    intro n
    simp_rw [h_m]
    have hrew : ∀ k : ℕ,
        ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * Complex.exp (-(b : ℂ)) *
          (Complex.exp (-1)) ^ n =
          (Complex.exp (-(b : ℂ)) * (Complex.exp (-1)) ^ n) *
            ((-1 : ℂ) ^ k / (k.factorial : ℂ)) := fun _ ↦ by ring
    simp_rw [hrew, tsum_mul_left, tsum_pow_div_factorial_eq_exp]
    ring
  have hlt : ‖Complex.exp (-1 : ℂ)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.one_re, Real.exp_lt_one_iff]
    norm_num
  have hexp_ne : Complex.exp (1 : ℂ) ≠ 0 := Complex.exp_ne_zero _
  rw [extZetaDRPairing]
  calc 2 * (Real.pi : ℂ) *
        ∑' n : ℕ, ∑' k : ℕ, ∑' m : ℕ, ∑' l : ℕ,
          (-1 : ℂ) ^ k * ((-n : ℂ) ^ m * (-(b : ℂ)) ^ l /
            ((k.factorial : ℂ) * (l.factorial : ℂ) * (m.factorial : ℂ))) * 1
      = 2 * (Real.pi : ℂ) * ∑' n : ℕ, (Complex.exp (-1) * Complex.exp (-(b : ℂ))) *
          (Complex.exp (-1)) ^ n := by
        congr 2 with n
        exact h_k n
    _ = 2 * (Real.pi : ℂ) *
          ((Complex.exp (-1) * Complex.exp (-(b : ℂ))) * (1 - Complex.exp (-1))⁻¹) := by
        rw [tsum_mul_left, (hasSum_geometric_of_norm_lt_one hlt).tsum_eq]
    _ = 2 * (Real.pi : ℂ) * Complex.exp (-(b : ℂ)) / (Complex.exp 1 - 1) := by
        rw [Complex.exp_neg (1 : ℂ), inv_eq_one_div]
        field_simp [hexp_ne]

end Papers.arxiv_2409_11029
