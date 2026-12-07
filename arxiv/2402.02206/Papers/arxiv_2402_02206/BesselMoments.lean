module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. M. Farrell, D. Eaton, P. Chitnelawong,
   K. Bencheikh, B. P. van Zyl, "Preserving the Hermiticity of the One-Body Density Matrix for a
   Non-Interacting Fermi Gas", arXiv:2402.02206v3, https://arxiv.org/abs/2402.02206, DOI:
   https://doi.org/10.1088/1751-8121/ad74be. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Cylindrical Bessel Recurrences and Multidimensional Oscillatory Gaussian Moments

This module establishes the cylindrical Bessel order-shift recurrences, radial power-derivative
ladder formulas, momentum-reflection invariance, and multidimensional oscillatory Gaussian moments
over $\mathbb{R}^d$ used in the $d$-dimensional Kirzhnits and Wigner--Kirkwood one-body density
matrix derivations of `arXiv:2402.02206v3` under standard Lean axioms.

## Main declarations

* `besselJ_add_two_eq`, `besselJ_sub_two_eq`, `besselJ_sub_three_eq`,
  `besselJ_eq_of_add_two_add_three`: contiguous two- and three-step cylindrical Bessel recurrences.
* `hasDerivAt_rpow_neg_mul_besselJ_of_pos`, `deriv_rpow_neg_mul_besselJ_of_pos`,
  `hasDerivAt_rpow_mul_besselJ_of_pos`, `deriv_rpow_mul_besselJ_of_pos`: positive-ray derivatives
  of $z^{-\nu} J_\nu(z)$ and $z^\nu J_\nu(z)$.
* `integral_momentum_reflection`, `freeMomentumGaussian`, `freeBlochFactor`,
  `integral_mul_freeMomentumGaussian_neg`: momentum reflection $\mathbf{p} \mapsto -\mathbf{p}$
  and free Bloch momentum kernels.
* `integrable_freeMomentumGaussian`, `integral_freeMomentumGaussian`,
  `integrable_inner_mul_freeMomentumGaussian`, `integral_inner_mul_freeMomentumGaussian`,
  `integrable_bilinear_mul_freeMomentumGaussian`, `integral_bilinear_mul_freeMomentumGaussian`,
  `integrable_inner_sq_mul_freeMomentumGaussian`, `integral_inner_sq_mul_freeMomentumGaussian`:
  closed-form zeroth, first, bilinear second, and squared-projection second oscillatory Gaussian
  moments on $\mathbb{R}^d$.

## Source correspondence

* `section_AppendixA.tex`:
  - `\label{Bessel1}`: `besselJ_add_two_eq`, `besselJ_sub_two_eq`.
  - `\label{Bessel2}`: `besselJ_eq_of_add_two_add_three`, `besselJ_sub_three_eq`.
  - `\label{Bessel3}`: `hasDerivAt_rpow_neg_mul_besselJ_of_pos`,
    `deriv_rpow_neg_mul_besselJ_of_pos`, `hasDerivAt_rpow_mul_besselJ_of_pos`,
    `deriv_rpow_mul_besselJ_of_pos`.
* `section_WKODM.tex` & `section_KODM.tex`:
  - `\label{intIdent}`: `integral_momentum_reflection`, `integral_mul_freeMomentumGaussian_neg`.
  - `\label{Bloch0term}`, `\label{BC0}`: `freeMomentumGaussian`,
    `freeBlochFactor`, `integral_freeMomentumGaussian`.
  - `\label{Bloch1term}`, `\label{BC1}`:
    `integral_inner_mul_freeMomentumGaussian`.
  - `\label{Bloch2term}`, `\label{BC2}`: `integral_bilinear_mul_freeMomentumGaussian`,
    `integral_inner_sq_mul_freeMomentumGaussian`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_02206

open Filter Set MeasureTheory
open scoped Nat Topology Real ContDiff InnerProductSpace

/-! ### Bessel Recurrences and Radial Power Derivatives -/

/-- Upward two-step Bessel recurrence $J_{\nu + 2}(z) = \frac{2(\nu + 1)}{z} J_{\nu + 1}(z) -
J_\nu(z)$ for real order $\nu$ and $z \ne 0$. -/
theorem besselJ_add_two_eq {ν z : ℝ} (hz : z ≠ 0) :
    Real.besselJ (ν + 2) z = (2 * (ν + 1) / z) * Real.besselJ (ν + 1) z - Real.besselJ ν z := by
  have h := Real.two_mul_self_mul_besselJ (ν + 1) z
  rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at h
  field_simp [hz]; linear_combination -h

/-- Downward two-step Bessel recurrence $J_{\nu - 2}(z) = \frac{2(\nu - 1)}{z} J_{\nu - 1}(z) -
J_\nu(z)$ for real order $\nu$ and $z \ne 0$. -/
theorem besselJ_sub_two_eq {ν z : ℝ} (hz : z ≠ 0) :
    Real.besselJ (ν - 2) z = (2 * (ν - 1) / z) * Real.besselJ (ν - 1) z - Real.besselJ ν z := by
  have h := Real.two_mul_self_mul_besselJ (ν - 1) z
  rw [show ν - 1 + 1 = ν by ring, show ν - 1 - 1 = ν - 2 by ring] at h
  field_simp [hz]; linear_combination -h

/-- Three-step downward Bessel reduction expressing $J_{\nu - 3}(z)$ as a linear combination of
$J_{\nu - 1}(z)$ and $J_\nu(z)$ for $z \ne 0$. -/
theorem besselJ_sub_three_eq {ν z : ℝ} (hz : z ≠ 0) :
    Real.besselJ (ν - 3) z =
      (4 * (ν - 1) * (ν - 2) / z ^ 2 - 1) * Real.besselJ (ν - 1) z -
        (2 * (ν - 2) / z) * Real.besselJ ν z := by
  have h1 := besselJ_sub_two_eq (ν := ν - 1) hz
  rw [show ν - 1 - 2 = ν - 3 by ring, show ν - 1 - 1 = ν - 2 by ring] at h1
  rw [h1, besselJ_sub_two_eq hz]; field_simp [hz]; ring

/-- Three-step Bessel identity $J_\nu(z) = \bigl((4(\nu + 1)(\nu + 2) - z^2) J_{\nu + 2}(z) -
2 z (\nu + 1) J_{\nu + 3}(z)\bigr) / z^2$ for $z \ne 0$. -/
theorem besselJ_eq_of_add_two_add_three {ν z : ℝ} (hz : z ≠ 0) :
    Real.besselJ ν z =
      ((4 * (ν + 1) * (ν + 2) - z ^ 2) * Real.besselJ (ν + 2) z -
        2 * z * (ν + 1) * Real.besselJ (ν + 3) z) / z ^ 2 := by
  have h := besselJ_sub_three_eq (ν := ν + 3) hz
  rw [show ν + 3 - 3 = ν by ring, show ν + 3 - 1 = ν + 2 by ring,
    show ν + 3 - 2 = ν + 1 by ring] at h
  rw [h]; field_simp [hz]

/-- Positive-ray order-raising derivative $\frac{\mathrm{d}}{\mathrm{d}u}\bigl(u^{-\nu}
J_\nu(u)\bigr)\big|_{u = z} = -z^{-\nu} J_{\nu + 1}(z)$ for $\nu \in \mathbb{R}$ and $z > 0$. -/
theorem hasDerivAt_rpow_neg_mul_besselJ_of_pos (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun u : ℝ ↦ u ^ (-ν) * Real.besselJ ν u)
      (-z ^ (-ν) * Real.besselJ (ν + 1) z) z := by
  refine ((Real.hasDerivAt_rpow_const (p := -ν) (Or.inl hz.ne')).mul
    (Real.hasDerivAt_besselJ ν hz)).congr_deriv ?_
  rw [Real.rpow_sub_one hz.ne' (-ν)]; field_simp [hz.ne']; ring

/-- Pointwise `deriv` form of `hasDerivAt_rpow_neg_mul_besselJ_of_pos` for $z > 0$. -/
theorem deriv_rpow_neg_mul_besselJ_of_pos (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    deriv (fun u : ℝ ↦ u ^ (-ν) * Real.besselJ ν u) z = -z ^ (-ν) * Real.besselJ (ν + 1) z :=
  (hasDerivAt_rpow_neg_mul_besselJ_of_pos ν hz).deriv

/-- Positive-ray order-lowering derivative $\frac{\mathrm{d}}{\mathrm{d}u}\bigl(u^\nu
J_\nu(u)\bigr)\big|_{u = z} = z^\nu J_{\nu - 1}(z)$ for $\nu \in \mathbb{R}$ and $z > 0$. -/
theorem hasDerivAt_rpow_mul_besselJ_of_pos (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun u : ℝ ↦ u ^ ν * Real.besselJ ν u) (z ^ ν * Real.besselJ (ν - 1) z) z := by
  simpa only [sub_add_cancel] using Real.hasDerivAt_rpow_add_one_mul_besselJ_add_one (ν - 1) hz

/-- Pointwise `deriv` form of `hasDerivAt_rpow_mul_besselJ_of_pos` for $z > 0$. -/
theorem deriv_rpow_mul_besselJ_of_pos (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    deriv (fun u : ℝ ↦ u ^ ν * Real.besselJ ν u) z = z ^ ν * Real.besselJ (ν - 1) z :=
  (hasDerivAt_rpow_mul_besselJ_of_pos ν hz).deriv

/-! ### Momentum Reflection and Multidimensional Oscillatory Gaussian Moments -/

/-- Unconditional Bochner momentum-reflection identity $\int_{\mathbb{R}^d} f(\mathbf{p})
\mathrm{e}^{-(\mathrm{i}/\hbar)\langle \mathbf{p}, \mathbf{s}\rangle}\,\mathrm{d}\mathbf{p} =
\int_{\mathbb{R}^d} f(-\mathbf{p})
\mathrm{e}^{(\mathrm{i}/\hbar)\langle \mathbf{p}, \mathbf{s}\rangle}\,\mathrm{d}\mathbf{p}$. -/
theorem integral_momentum_reflection {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (ħ : ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    (∫ p : EuclideanSpace ℝ (Fin d),
        f p * Complex.exp (-(Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ))) =
      ∫ p : EuclideanSpace ℝ (Fin d),
        f (-p) * Complex.exp ((Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) := by
  rw [← (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))).integral_comp
    (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
    (fun p ↦ f p * Complex.exp (-(Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)))]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  change f (-p) * Complex.exp (-(Complex.I / ħ) * (⟪-p, s⟫_ℝ : ℂ)) =
    f (-p) * Complex.exp ((Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ))
  rw [inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]

/-- The free $d$-dimensional oscillatory momentum Gaussian
$\mathrm{e}^{-\beta \|\mathbf{p}\|^2 / (2 m) + (\mathrm{i} / \hbar) \langle \mathbf{p}, \mathbf{s}
\rangle}$. -/
def freeMomentumGaussian {d : ℕ} (m ħ : ℝ) (β : ℂ) (s p : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (-β * ((‖p‖ : ℂ) ^ 2 / (2 * m)) + (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ))

theorem freeMomentumGaussian_def {d : ℕ} (m ħ : ℝ) (β : ℂ) (s : EuclideanSpace ℝ (Fin d)) :
    freeMomentumGaussian m ħ β s = fun p ↦
      Complex.exp (-β * ((‖p‖ : ℂ) ^ 2 / (2 * m)) + (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) := by rfl

@[simp, grind =]
theorem freeMomentumGaussian_apply {d : ℕ} (m ħ : ℝ) (β : ℂ) (s p : EuclideanSpace ℝ (Fin d)) :
    freeMomentumGaussian m ħ β s p =
      Complex.exp (-β * ((‖p‖ : ℂ) ^ 2 / (2 * m)) + (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) := by rfl

/-- Momentum-reflection identity specialized to integrands weighted by the free kinetic Gaussian
$\mathrm{e}^{-\beta \|\mathbf{p}\|^2 / (2 m)}$. -/
theorem integral_mul_freeMomentumGaussian_neg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (m ħ : ℝ) (β : ℂ) (s : EuclideanSpace ℝ (Fin d)) :
    (∫ p : EuclideanSpace ℝ (Fin d),
        f p * Complex.exp (-β * ((‖p‖ : ℂ) ^ 2 / (2 * m)) - (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ))) =
      ∫ p : EuclideanSpace ℝ (Fin d), f (-p) * freeMomentumGaussian m ħ β s p := by
  have h := integral_momentum_reflection
    (fun p ↦ f p * Complex.exp (-β * ((‖p‖ : ℂ) ^ 2 / (2 * m)))) ħ s
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p ↦ ?_))
    (h.trans (integral_congr_ae (Eventually.of_forall fun p ↦ ?_)))
  · dsimp only; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  · dsimp only; rw [norm_neg, mul_assoc, ← Complex.exp_add, freeMomentumGaussian_apply]

/-- Normalized $d$-dimensional free Bloch prefactor
$(m / (2 \pi \hbar^2))^{d / 2} \beta^{-d / 2} \mathrm{e}^{-m \|\mathbf{s}\|^2 / (2 \hbar^2 \beta)}$.
-/
def freeBlochFactor (d : ℕ) (m ħ : ℝ) (β : ℂ) (s : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((m / (2 * Real.pi * ħ ^ 2) : ℝ) : ℂ) ^ ((d : ℂ) / 2) * β ^ (-((d : ℂ) / 2)) *
    Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β)

theorem freeBlochFactor_def (d : ℕ) (m ħ : ℝ) (β : ℂ) (s : EuclideanSpace ℝ (Fin d)) :
    freeBlochFactor d m ħ β s =
      ((m / (2 * Real.pi * ħ ^ 2) : ℝ) : ℂ) ^ ((d : ℂ) / 2) * β ^ (-((d : ℂ) / 2)) *
        Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β) := by rfl

@[simp, grind =]
theorem freeBlochFactor_apply (d : ℕ) (m ħ : ℝ) (β : ℂ) (s : EuclideanSpace ℝ (Fin d)) :
    freeBlochFactor d m ħ β s =
      ((m / (2 * Real.pi * ħ ^ 2) : ℝ) : ℂ) ^ ((d : ℂ) / 2) * β ^ (-((d : ℂ) / 2)) *
        Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β) := by rfl

private lemma re_div_two_mul_pos {m : ℝ} {β : ℂ} (hm : 0 < m) (hβ : 0 < β.re) :
    0 < (β / (2 * (m : ℂ))).re := by
  rw [show β / (2 * (m : ℂ)) = (((2 * m)⁻¹ : ℝ) : ℂ) * β by push_cast; ring, Complex.re_ofReal_mul]
  positivity

private lemma ofReal_pos_mul_cpow {a : ℝ} (ha : 0 < a) (z w : ℂ) :
    ((a : ℂ) * z) ^ w = (a : ℂ) ^ w * z ^ w := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_ne w 0 with rfl | hw
    · simp
    · simp [Complex.zero_cpow hw]
  have hlog : Complex.log ((a : ℂ) * z) = Complex.log (a : ℂ) + Complex.log z := by
    apply Complex.ext
    · simp only [Complex.log_re, Complex.add_re, norm_mul, Complex.norm_of_nonneg ha.le]
      exact Real.log_mul ha.ne' (norm_ne_zero_iff.mpr hz)
    · simp only [Complex.log_im, Complex.add_im, Complex.arg_ofReal_of_nonneg ha.le, zero_add]
      exact Complex.arg_real_mul z ha
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hz), Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero hz, hlog, add_mul, Complex.exp_add]

private lemma gaussian_prefactor_eq {d : ℕ} {m ħ : ℝ} {β : ℂ} (hm : 0 < m) (hħ : 0 < ħ)
    (hβ : 0 < β.re) :
    (1 / (2 * Real.pi * ħ) ^ d : ℂ) *
        ((Real.pi : ℂ) / (β / (2 * (m : ℂ)))) ^ ((d : ℂ) / 2) =
      ((m / (2 * Real.pi * ħ ^ 2) : ℝ) : ℂ) ^ ((d : ℂ) / 2) * β ^ (-((d : ℂ) / 2)) := by
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  have hβ_arg : β.arg ≠ Real.pi :=
    Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_iff.mpr (Or.inl hβ))
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have h2πm : 0 < 2 * Real.pi * m := by positivity
  have hdiv : (Real.pi : ℂ) / (β / (2 * (m : ℂ))) = ((2 * Real.pi * m : ℝ) : ℂ) * β⁻¹ := by
    push_cast; field_simp [hβ0, hm0]
  have hd_cast : ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hreal : (1 / (2 * Real.pi * ħ) ^ d : ℝ) * (2 * Real.pi * m) ^ ((d : ℝ) / 2) =
      (m / (2 * Real.pi * ħ ^ 2)) ^ ((d : ℝ) / 2) := by
    have hpow : (2 * Real.pi * ħ) ^ d = ((2 * Real.pi * ħ) ^ 2) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast (2 * Real.pi * ħ) 2,
        ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi * ħ),
        show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hpow, one_div_mul_eq_div, ← Real.div_rpow (by positivity) (by positivity)]
    congr 1; field_simp [Real.pi_ne_zero, hħ.ne']
  rw [hdiv, ofReal_pos_mul_cpow h2πm, Complex.inv_cpow β _ hβ_arg, ← Complex.cpow_neg, hd_cast,
    ← Complex.ofReal_cpow h2πm.le, ← Complex.ofReal_cpow (by positivity), ← mul_assoc]
  congr 1; exact_mod_cast hreal

/-- Bochner integrability of `freeMomentumGaussian m ħ β s` on $\mathbb{R}^d$ for $m > 0$ and
$\mathrm{Re}\,\beta > 0$. -/
theorem integrable_freeMomentumGaussian {d : ℕ} {m ħ : ℝ} {β : ℂ} (hm : 0 < m) (hβ : 0 < β.re)
    (s : EuclideanSpace ℝ (Fin d)) :
    Integrable (freeMomentumGaussian m ħ β s) := by
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (re_div_two_mul_pos hm hβ) (Complex.I / ħ) s).congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [freeMomentumGaussian_apply, real_inner_comm s p]; congr 1; ring

/-- Zeroth oscillatory Gaussian moment over $\mathbb{R}^d$:
$(2 \pi \hbar)^{-d} \int_{\mathbb{R}^d} \mathrm{e}^{-\beta \|\mathbf{p}\|^2 / (2 m) +
(\mathrm{i}/\hbar)\langle \mathbf{p}, \mathbf{s}\rangle}\,\mathrm{d}\mathbf{p} =
\mathrm{freeBlochFactor}(d, m, \hbar, \beta, \mathbf{s})$ for $m > 0$, $\hbar > 0$, and
$\mathrm{Re}\,\beta > 0$. -/
theorem integral_freeMomentumGaussian {d : ℕ} {m ħ : ℝ} {β : ℂ} (hm : 0 < m) (hħ : 0 < ħ)
    (hβ : 0 < β.re) (s : EuclideanSpace ℝ (Fin d)) :
    (1 / (2 * Real.pi * ħ) ^ d : ℂ) *
        (∫ p : EuclideanSpace ℝ (Fin d), freeMomentumGaussian m ħ β s p) =
      freeBlochFactor d m ħ β s := by
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hħ0 : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have heq : (∫ p : EuclideanSpace ℝ (Fin d), freeMomentumGaussian m ħ β s p) =
      ∫ p : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(β / (2 * (m : ℂ))) * (‖p‖ : ℂ) ^ 2 + (Complex.I / ħ) * (⟪s, p⟫_ℝ : ℂ)) :=
    integral_congr_ae (Eventually.of_forall fun p ↦ by
      rw [freeMomentumGaussian_apply, real_inner_comm s p]; congr 1; ring)
  rw [heq, GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (re_div_two_mul_pos hm hβ), Fintype.card_fin, ← mul_assoc, gaussian_prefactor_eq hm hħ hβ,
    freeBlochFactor_apply]
  congr 2; push_cast; field_simp [hβ0, hm0, hħ0]; rw [Complex.I_sq]; ring

/-! #### 1D Polynomial-Weighted Oscillatory Gaussian Helpers -/

private lemma integrable_pow_mul_cexp_quadratic {b : ℂ} (hb : 0 < b.re) (c : ℂ) (k : ℕ) :
    Integrable fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (-b * (x : ℂ) ^ 2 + c * (x : ℂ)) := by
  have hb' : 0 < ((b.re : ℝ) : ℂ).re := by simpa using hb
  have hdom : Integrable fun x : ℝ ↦ (k.factorial : ℝ) *
      (‖Complex.exp (-((b.re : ℝ) : ℂ) * (x : ℂ) ^ 2 + ((c.re + 1 : ℝ) : ℂ) * (x : ℂ) + 0)‖ +
       ‖Complex.exp (-((b.re : ℝ) : ℂ) * (x : ℂ) ^ 2 + ((c.re - 1 : ℝ) : ℂ) * (x : ℂ) + 0)‖) :=
    (((integrable_cexp_quadratic hb' _ 0).norm).add
      ((integrable_cexp_quadratic hb' _ 0).norm)).const_mul _
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.norm_exp,
    Complex.norm_exp]
  have hre0 : (-b * (x : ℂ) ^ 2 + c * (x : ℂ)).re = -b.re * x ^ 2 + c.re * x := by simp [sq]
  have hre1 : (-((b.re : ℝ) : ℂ) * (x : ℂ) ^ 2 + ((c.re + 1 : ℝ) : ℂ) * (x : ℂ) + 0).re =
      (-b.re * x ^ 2 + c.re * x) + x := by simp [sq]; ring
  have hre2 : (-((b.re : ℝ) : ℂ) * (x : ℂ) ^ 2 + ((c.re - 1 : ℝ) : ℂ) * (x : ℂ) + 0).re =
      (-b.re * x ^ 2 + c.re * x) + (-x) := by simp [sq]; ring
  rw [hre0, hre1, hre2, Real.exp_add (-b.re * x ^ 2 + c.re * x) x,
    Real.exp_add (-b.re * x ^ 2 + c.re * x) (-x)]
  have hpow : |x| ^ k ≤ (k.factorial : ℝ) * Real.exp |x| := by
    have h := (div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)).mp
      (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k)
    linarith
  have hexp_abs : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  have hle : |x| ^ k ≤ (k.factorial : ℝ) * (Real.exp x + Real.exp (-x)) :=
    hpow.trans (mul_le_mul_of_nonneg_left hexp_abs (Nat.cast_nonneg _))
  nlinarith [Real.exp_pos (-b.re * x ^ 2 + c.re * x)]

private lemma integral_mul_cexp_quadratic {b : ℂ} (hb : 0 < b.re) (c : ℂ) :
    (∫ x : ℝ, (x : ℂ) * Complex.exp (-b * (x : ℂ) ^ 2 + c * (x : ℂ))) =
      (c / (2 * b)) * ∫ x : ℝ, Complex.exp (-b * (x : ℂ) ^ 2 + c * (x : ℂ)) := by
  have hb0 : b ≠ 0 := by contrapose! hb; simp [hb]
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-b * (x : ℂ) ^ 2 + c * (x : ℂ))
  have hg_int : Integrable g := by simpa [g] using integrable_pow_mul_cexp_quadratic hb c 0
  have hxg_int : Integrable fun x : ℝ ↦ (x : ℂ) * g x := by
    simpa [g] using integrable_pow_mul_cexp_quadratic hb c 1
  have hderiv : ∀ x : ℝ, HasDerivAt g ((-2 * b) * ((x : ℂ) * g x) + c * g x) x := fun x ↦ by
    have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hquad : HasDerivAt (fun y : ℝ ↦ -b * (y : ℂ) ^ 2 + c * (y : ℂ))
        (-2 * b * (x : ℂ) + c) x := by
      convert ((hid.pow 2).const_mul (-b)).add (hid.const_mul c) using 1; ring
    exact hquad.cexp.congr_deriv (by dsimp only [g]; ring)
  have hf'_int : Integrable fun x : ℝ ↦ (-2 * b) * ((x : ℂ) * g x) + c * g x :=
    (hxg_int.const_mul (-2 * b)).add (hg_int.const_mul c)
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf'_int hg_int
  rw [integral_add (hxg_int.const_mul _) (hg_int.const_mul _),
    integral_const_mul, integral_const_mul] at hzero
  change ∫ x : ℝ, (x : ℂ) * g x = (c / (2 * b)) * ∫ x : ℝ, g x
  set I₀ := ∫ x : ℝ, g x
  set I₁ := ∫ x : ℝ, (x : ℂ) * g x
  field_simp [hb0]; linear_combination -hzero

private lemma integral_sq_mul_cexp_quadratic {b : ℂ} (hb : 0 < b.re) (c : ℂ) :
    (∫ x : ℝ, (x : ℂ) ^ 2 * Complex.exp (-b * (x : ℂ) ^ 2 + c * (x : ℂ))) =
      (1 / (2 * b) + c ^ 2 / (4 * b ^ 2)) *
        ∫ x : ℝ, Complex.exp (-b * (x : ℂ) ^ 2 + c * (x : ℂ)) := by
  have hb0 : b ≠ 0 := by contrapose! hb; simp [hb]
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-b * (x : ℂ) ^ 2 + c * (x : ℂ))
  have hg_int : Integrable g := by simpa [g] using integrable_pow_mul_cexp_quadratic hb c 0
  have hxg_int : Integrable fun x : ℝ ↦ (x : ℂ) * g x := by
    simpa [g] using integrable_pow_mul_cexp_quadratic hb c 1
  have hx2g_int : Integrable fun x : ℝ ↦ (x : ℂ) ^ 2 * g x := by
    simpa [g] using integrable_pow_mul_cexp_quadratic hb c 2
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (y : ℂ) * g y)
      ((g x + (-2 * b) * ((x : ℂ) ^ 2 * g x)) + c * ((x : ℂ) * g x)) x := fun x ↦ by
    have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hquad : HasDerivAt (fun y : ℝ ↦ -b * (y : ℂ) ^ 2 + c * (y : ℂ))
        (-2 * b * (x : ℂ) + c) x := by
      convert ((hid.pow 2).const_mul (-b)).add (hid.const_mul c) using 1; ring
    exact (hid.mul hquad.cexp).congr_deriv (by dsimp only [g]; ring)
  have hf'1 : Integrable fun x : ℝ ↦ g x + (-2 * b) * ((x : ℂ) ^ 2 * g x) :=
    hg_int.add (hx2g_int.const_mul (-2 * b))
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (hf'1.add (hxg_int.const_mul c)) hxg_int
  rw [integral_add hf'1 (hxg_int.const_mul _), integral_add hg_int (hx2g_int.const_mul _),
    integral_const_mul, integral_const_mul] at hzero
  have h1 : (∫ x : ℝ, (x : ℂ) * g x) = (c / (2 * b)) * ∫ x : ℝ, g x :=
    integral_mul_cexp_quadratic hb c
  rw [h1] at hzero
  change (∫ x : ℝ, (x : ℂ) ^ 2 * g x) = (1 / (2 * b) + c ^ 2 / (4 * b ^ 2)) * ∫ x : ℝ, g x
  set I₀ := ∫ x : ℝ, g x
  set I₂ := ∫ x : ℝ, (x : ℂ) ^ 2 * g x
  have hzero' : 2 * b * I₀ - 4 * b ^ 2 * I₂ + c ^ 2 * I₀ = 0 := by
    field_simp [hb0] at hzero; linear_combination hzero
  field_simp [hb0]; linear_combination -2 * hzero'

private lemma freeMomentumGaussian_toLp_eq_prod {d : ℕ} (m ħ : ℝ) (β : ℂ)
    (s : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ) :
    freeMomentumGaussian m ħ β s (WithLp.toLp 2 u) =
      ∏ i : Fin d, Complex.exp (-(β / (2 * (m : ℂ))) * (u i : ℂ) ^ 2 +
        ((Complex.I / ħ) * (s i : ℂ)) * (u i : ℂ)) := by
  rw [freeMomentumGaussian_apply, ← Complex.exp_sum]
  congr 1
  have hnorm : (‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ : ℂ) ^ 2 =
      ∑ i : Fin d, (u i : ℂ) ^ 2 := by
    have hreal : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ i : Fin d, (u i) ^ 2 := by
      simp [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact_mod_cast hreal
  have hinner : (⟪(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)), s⟫_ℝ : ℂ) =
      ∑ i : Fin d, (u i : ℂ) * (s i : ℂ) := by simp [PiLp.inner_apply, mul_comm]
  rw [hnorm, hinner, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma integrable_coord_mul_coord_mul_freeMomentumGaussian {d : ℕ} {m ħ : ℝ} {β : ℂ}
    (hm : 0 < m) (hβ : 0 < β.re) (s : EuclideanSpace ℝ (Fin d)) (i : Option (Fin d))
    (j : Option (Fin d)) :
    Integrable fun p : EuclideanSpace ℝ (Fin d) ↦
      (match i with | some idx => (p idx : ℂ) | none => 1) *
        (match j with | some jdx => (p jdx : ℂ) | none => 1) *
          freeMomentumGaussian m ħ β s p := by
  have hb := re_div_two_mul_pos hm hβ
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  let g : Fin d → ℝ → ℂ := fun k x ↦
    Complex.exp (-(β / (2 * (m : ℂ))) * (x : ℂ) ^ 2 + ((Complex.I / ħ) * (s k : ℂ)) * (x : ℂ))
  let factor : Fin d → ℝ → ℂ := fun k x ↦
    (if i = some k then (x : ℂ) else 1) * (if j = some k then (x : ℂ) else 1) * g k x
  refine (Integrable.fintype_prod (f := factor) fun k ↦ ?_).congr (Eventually.of_forall fun u ↦ ?_)
  · dsimp only [factor]
    by_cases hki : i = some k <;> by_cases hkj : j = some k
    · simp only [hki, hkj, ↓reduceIte, ← sq]
      simpa [g] using integrable_pow_mul_cexp_quadratic hb _ 2
    · simp only [hki, hkj, ↓reduceIte, mul_one]
      simpa [g] using integrable_pow_mul_cexp_quadratic hb _ 1
    · simp only [hki, hkj, ↓reduceIte, one_mul]
      simpa [g] using integrable_pow_mul_cexp_quadratic hb _ 1
    · simp only [hki, hkj, ↓reduceIte, one_mul]
      simpa [g] using integrable_pow_mul_cexp_quadratic hb _ 0
  · dsimp only [Function.comp_apply, factor]
    change (∏ k : Fin d, (if i = some k then (u k : ℂ) else 1) *
        (if j = some k then (u k : ℂ) else 1) * g k (u k)) =
      (match i with | some idx => (u idx : ℂ) | none => 1) *
        (match j with | some jdx => (u jdx : ℂ) | none => 1) *
          freeMomentumGaussian m ħ β s (WithLp.toLp 2 u)
    rw [freeMomentumGaussian_toLp_eq_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 2
    · cases i <;> simp
    · cases j <;> simp

private lemma integral_coord_mul_freeMomentumGaussian {d : ℕ} {m ħ : ℝ} {β : ℂ} (hm : 0 < m)
    (hħ : 0 < ħ) (hβ : 0 < β.re) (s : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∫ p : EuclideanSpace ℝ (Fin d), (p i : ℂ) * freeMomentumGaussian m ħ β s p) =
      (Complex.I * m / (ħ * β)) * (s i : ℂ) *
        ∫ p : EuclideanSpace ℝ (Fin d), freeMomentumGaussian m ħ β s p := by
  have hb := re_div_two_mul_pos hm hβ
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hħ0 : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  let b : ℂ := β / (2 * (m : ℂ))
  let g : Fin d → ℝ → ℂ := fun j x ↦
    Complex.exp (-b * (x : ℂ) ^ 2 + ((Complex.I / ħ) * (s j : ℂ)) * (x : ℂ))
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding,
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  change (∫ u : Fin d → ℝ, (u i : ℂ) * freeMomentumGaussian m ħ β s (WithLp.toLp 2 u)) =
    (Complex.I * m / (ħ * β)) * (s i : ℂ) *
      ∫ u : Fin d → ℝ, freeMomentumGaussian m ħ β s (WithLp.toLp 2 u)
  have heq1 : (∫ u : Fin d → ℝ, (u i : ℂ) * freeMomentumGaussian m ħ β s (WithLp.toLp 2 u)) =
      ∫ u : Fin d → ℝ, ∏ j : Fin d, ((if j = i then (u j : ℂ) else 1) * g j (u j)) := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [freeMomentumGaussian_toLp_eq_prod, Finset.prod_mul_distrib]; simp [g, b]
  have heq0 : (∫ u : Fin d → ℝ, freeMomentumGaussian m ħ β s (WithLp.toLp 2 u)) =
      ∫ u : Fin d → ℝ, ∏ j : Fin d, g j (u j) :=
    integral_congr_ae (Eventually.of_forall fun u ↦ freeMomentumGaussian_toLp_eq_prod m ħ β s u)
  let factor1 : Fin d → ℝ → ℂ := fun j x ↦ (if j = i then (x : ℂ) else 1) * g j x
  rw [heq1, heq0, integral_fintype_prod_volume_eq_prod (f := factor1),
    integral_fintype_prod_volume_eq_prod (f := g)]
  have hterm : ∀ j : Fin d, (∫ x : ℝ, factor1 j x) =
      (if j = i then (((Complex.I / ħ) * (s i : ℂ)) / (2 * b)) else 1) * ∫ x : ℝ, g j x := by
    intro j; dsimp only [factor1]; split_ifs with hji
    · subst hji; exact integral_mul_cexp_quadratic hb _
    · simp
  simp_rw [hterm, Finset.prod_mul_distrib]; simp only [Finset.prod_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  congr 1; dsimp only [b]; field_simp [hβ0, hm0, hħ0]

private lemma integral_coord_mul_coord_mul_freeMomentumGaussian {d : ℕ} {m ħ : ℝ} {β : ℂ}
    (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) (s : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    (∫ p : EuclideanSpace ℝ (Fin d),
        (p i : ℂ) * (p j : ℂ) * freeMomentumGaussian m ħ β s p) =
      ((if i = j then m / β else 0) - (m ^ 2 / (ħ ^ 2 * β ^ 2)) * (s i : ℂ) * (s j : ℂ)) *
        ∫ p : EuclideanSpace ℝ (Fin d), freeMomentumGaussian m ħ β s p := by
  have hb := re_div_two_mul_pos hm hβ
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hħ0 : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  let b : ℂ := β / (2 * (m : ℂ))
  let c : Fin d → ℂ := fun k ↦ (Complex.I / ħ) * (s k : ℂ)
  let g : Fin d → ℝ → ℂ := fun k x ↦ Complex.exp (-b * (x : ℂ) ^ 2 + c k * (x : ℂ))
  let factor : Fin d → ℝ → ℂ := fun k x ↦
    (if k = i then (x : ℂ) else 1) * (if k = j then (x : ℂ) else 1) * g k x
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding,
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  change (∫ u : Fin d → ℝ,
      (u i : ℂ) * (u j : ℂ) * freeMomentumGaussian m ħ β s (WithLp.toLp 2 u)) =
    ((if i = j then m / β else 0) - (m ^ 2 / (ħ ^ 2 * β ^ 2)) * (s i : ℂ) * (s j : ℂ)) *
      ∫ u : Fin d → ℝ, freeMomentumGaussian m ħ β s (WithLp.toLp 2 u)
  have heq2 : (∫ u : Fin d → ℝ,
        (u i : ℂ) * (u j : ℂ) * freeMomentumGaussian m ħ β s (WithLp.toLp 2 u)) =
      ∫ u : Fin d → ℝ, ∏ k : Fin d, factor k (u k) := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [factor]; rw [freeMomentumGaussian_toLp_eq_prod, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib]; simp [g, b, c]
  have heq0 : (∫ u : Fin d → ℝ, freeMomentumGaussian m ħ β s (WithLp.toLp 2 u)) =
      ∫ u : Fin d → ℝ, ∏ k : Fin d, g k (u k) :=
    integral_congr_ae (Eventually.of_forall fun u ↦ freeMomentumGaussian_toLp_eq_prod m ħ β s u)
  rw [heq2, heq0, integral_fintype_prod_volume_eq_prod (f := factor),
    integral_fintype_prod_volume_eq_prod (f := g)]
  by_cases hij : i = j
  · subst hij
    have hterm : ∀ k : Fin d, (∫ x : ℝ, factor k x) =
        (if k = i then 1 / (2 * b) + c i ^ 2 / (4 * b ^ 2) else 1) * ∫ x : ℝ, g k x := by
      intro k; dsimp only [factor]; split_ifs with hki
      · subst hki; simpa only [← sq] using integral_sq_mul_cexp_quadratic hb (c k)
      · simp
    simp_rw [hterm, Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1; dsimp only [b, c]; field_simp [hβ0, hm0, hħ0]; rw [Complex.I_sq]; ring
  · have hterm : ∀ k : Fin d, (∫ x : ℝ, factor k x) =
        (if k = i then c i / (2 * b) else 1) * (if k = j then c j / (2 * b) else 1) *
          ∫ x : ℝ, g k x := by
      intro k; dsimp only [factor]; by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, hij, mul_one]
        exact integral_mul_cexp_quadratic hb (c k)
      · by_cases hkj : k = j
        · subst hkj; simp only [hki, ↓reduceIte, one_mul]
          exact integral_mul_cexp_quadratic hb (c k)
        · simp [hki, hkj]
    simp_rw [hterm, Finset.prod_mul_distrib]
    simp only [hij, ↓reduceIte, Finset.prod_ite_eq', Finset.mem_univ, zero_sub]
    congr 1; dsimp only [b, c]; field_simp [hβ0, hm0, hħ0]; rw [Complex.I_sq]; ring

private lemma inner_mul_freeMomentumGaussian_eq {d : ℕ} (m ħ : ℝ) (β : ℂ)
    (v s : EuclideanSpace ℝ (Fin d)) :
    (fun p : EuclideanSpace ℝ (Fin d) ↦ (⟪p, v⟫_ℝ : ℂ) * freeMomentumGaussian m ħ β s p) =
      fun p ↦ ∑ i : Fin d, (v i : ℂ) * ((p i : ℂ) * freeMomentumGaussian m ħ β s p) := by
  ext p; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Bochner integrability of $\mathbf{p} \mapsto \langle \mathbf{p}, \mathbf{v}\rangle
\,\mathrm{freeMomentumGaussian}(m, \hbar, \beta, \mathbf{s}, \mathbf{p})$ for $m > 0$ and
$\mathrm{Re}\,\beta > 0$. -/
theorem integrable_inner_mul_freeMomentumGaussian {d : ℕ} {m ħ : ℝ} {β : ℂ} (hm : 0 < m)
    (hβ : 0 < β.re) (v s : EuclideanSpace ℝ (Fin d)) :
    Integrable fun p : EuclideanSpace ℝ (Fin d) ↦
      (⟪p, v⟫_ℝ : ℂ) * freeMomentumGaussian m ħ β s p := by
  rw [inner_mul_freeMomentumGaussian_eq]; refine integrable_finsetSum _ fun i _ ↦ ?_
  simpa using (integrable_coord_mul_coord_mul_freeMomentumGaussian hm hβ s (some i) none
    ).const_mul (v i : ℂ)

/-- First oscillatory Gaussian moment over $\mathbb{R}^d$:
$(2 \pi \hbar)^{-d} \int_{\mathbb{R}^d} \langle \mathbf{p}, \mathbf{v}\rangle
\,\mathrm{freeMomentumGaussian}(m, \hbar, \beta, \mathbf{s}, \mathbf{p})\,\mathrm{d}\mathbf{p} =
\frac{\mathrm{i} m}{\hbar \beta} \langle \mathbf{v}, \mathbf{s}\rangle
\,\mathrm{freeBlochFactor}(d, m, \hbar, \beta, \mathbf{s})$. -/
theorem integral_inner_mul_freeMomentumGaussian {d : ℕ} {m ħ : ℝ} {β : ℂ} (hm : 0 < m) (hħ : 0 < ħ)
    (hβ : 0 < β.re) (v s : EuclideanSpace ℝ (Fin d)) :
    (1 / (2 * Real.pi * ħ) ^ d : ℂ) *
        (∫ p : EuclideanSpace ℝ (Fin d), (⟪p, v⟫_ℝ : ℂ) * freeMomentumGaussian m ħ β s p) =
      (Complex.I * m / (ħ * β)) * (⟪v, s⟫_ℝ : ℂ) * freeBlochFactor d m ħ β s := by
  rw [inner_mul_freeMomentumGaussian_eq, integral_finsetSum _ fun i _ ↦ by
    simpa using (integrable_coord_mul_coord_mul_freeMomentumGaussian hm hβ s (some i) none
      ).const_mul (v i : ℂ)]
  simp_rw [integral_const_mul, integral_coord_mul_freeMomentumGaussian hm hħ hβ s]
  have hsum : (∑ i : Fin d, (v i : ℂ) * ((Complex.I * m / (ħ * β)) * (s i : ℂ) *
        ∫ p : EuclideanSpace ℝ (Fin d), freeMomentumGaussian m ħ β s p)) =
      (Complex.I * m / (ħ * β)) * (⟪v, s⟫_ℝ : ℂ) *
        ∫ p : EuclideanSpace ℝ (Fin d), freeMomentumGaussian m ħ β s p := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, ← integral_freeMomentumGaussian hm hħ hβ s]; ring

private lemma bilinear_diag_eq_sum {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    B p p = ∑ i : Fin d, ∑ j : Fin d,
      p i * p j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hp : p = ∑ i : Fin d, p i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hp]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma bilinear_mul_freeMomentumGaussian_eq {d : ℕ} (m ħ : ℝ) (β : ℂ)
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    (fun p : EuclideanSpace ℝ (Fin d) ↦ (B p p : ℂ) * freeMomentumGaussian m ħ β s p) =
      fun p ↦ ∑ i : Fin d, ∑ j : Fin d,
        (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) : ℂ) *
          ((p i : ℂ) * (p j : ℂ) * freeMomentumGaussian m ħ β s p) := by
  ext p; rw [bilinear_diag_eq_sum B p]; push_cast; simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Bochner integrability of $\mathbf{p} \mapsto B(\mathbf{p}, \mathbf{p})
\,\mathrm{freeMomentumGaussian}(m, \hbar, \beta, \mathbf{s}, \mathbf{p})$ for any bilinear form $B$
on $\mathbb{R}^d$, $m > 0$, and $\mathrm{Re}\,\beta > 0$. -/
theorem integrable_bilinear_mul_freeMomentumGaussian {d : ℕ} {m ħ : ℝ} {β : ℂ} (hm : 0 < m)
    (hβ : 0 < β.re) (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    Integrable fun p : EuclideanSpace ℝ (Fin d) ↦
      (B p p : ℂ) * freeMomentumGaussian m ħ β s p := by
  rw [bilinear_mul_freeMomentumGaussian_eq]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_coord_mul_coord_mul_freeMomentumGaussian hm hβ s (some i) (some j)).const_mul _

/-- Second bilinear oscillatory Gaussian moment over $\mathbb{R}^d$: for any bilinear map
$B : \mathbb{R}^d \to \mathbb{R}^d \to \mathbb{R}$, $m > 0$, $\hbar > 0$, and $\mathrm{Re}\,\beta >
0$,
$(2 \pi \hbar)^{-d} \int_{\mathbb{R}^d} B(\mathbf{p}, \mathbf{p})
\,\mathrm{freeMomentumGaussian}(m, \hbar, \beta, \mathbf{s}, \mathbf{p})\,\mathrm{d}\mathbf{p} =
\bigl(\frac{m}{\beta} \sum_i B(\mathbf{e}_i, \mathbf{e}_i) - \frac{m^2}{\hbar^2 \beta^2}
B(\mathbf{s}, \mathbf{s})\bigr) \mathrm{freeBlochFactor}(d, m, \hbar, \beta, \mathbf{s})$. -/
theorem integral_bilinear_mul_freeMomentumGaussian {d : ℕ} {m ħ : ℝ} {β : ℂ} (hm : 0 < m)
    (hħ : 0 < ħ) (hβ : 0 < β.re)
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    (1 / (2 * Real.pi * ħ) ^ d : ℂ) *
        (∫ p : EuclideanSpace ℝ (Fin d), (B p p : ℂ) * freeMomentumGaussian m ħ β s p) =
      ((m / β) *
          ((∑ i : Fin d, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) : ℝ) : ℂ) -
        (m ^ 2 / (ħ ^ 2 * β ^ 2)) * (B s s : ℂ)) * freeBlochFactor d m ħ β s := by
  have hint2 : ∀ (i j : Fin d), Integrable fun p : EuclideanSpace ℝ (Fin d) ↦
      (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) : ℂ) *
        ((p i : ℂ) * (p j : ℂ) * freeMomentumGaussian m ħ β s p) := fun i j ↦
    (integrable_coord_mul_coord_mul_freeMomentumGaussian hm hβ s (some i) (some j)).const_mul _
  rw [bilinear_mul_freeMomentumGaussian_eq,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint2 i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint2 _ j, integral_const_mul,
    integral_coord_mul_coord_mul_freeMomentumGaussian hm hħ hβ s]
  have hsum : (∑ i : Fin d, ∑ j : Fin d,
      (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) : ℂ) *
        (((if i = j then (m : ℂ) / β else 0) -
            ((m : ℂ) ^ 2 / ((ħ : ℂ) ^ 2 * β ^ 2)) * (s i : ℂ) * (s j : ℂ)) *
          ∫ p : EuclideanSpace ℝ (Fin d), freeMomentumGaussian m ħ β s p)) =
      (((m : ℂ) / β) *
          ((∑ i : Fin d, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) : ℝ) : ℂ) -
        ((m : ℂ) ^ 2 / ((ħ : ℂ) ^ 2 * β ^ 2)) * (B s s : ℂ)) *
        ∫ p : EuclideanSpace ℝ (Fin d), freeMomentumGaussian m ħ β s p := by
    rw [bilinear_diag_eq_sum B s]; push_cast
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [mul_assoc, mul_left_comm, mul_comm]
      · intro j _ hji; simp [Ne.symm hji]
      · simp
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, ← integral_freeMomentumGaussian hm hħ hβ s]; ring

private def innerRankOneBilinear {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ)
    (fun _ _ _ ↦ by simp [inner_add_left, add_mul])
    (fun _ _ _ ↦ by simp [inner_smul_left, mul_assoc])
    (fun _ _ _ ↦ by simp [inner_add_left, mul_add])
    (fun _ _ _ ↦ by simp [inner_smul_left, mul_left_comm])

/-- Bochner integrability of $\mathbf{p} \mapsto \langle \mathbf{p}, \mathbf{w}\rangle^2
\,\mathrm{freeMomentumGaussian}(m, \hbar, \beta, \mathbf{s}, \mathbf{p})$ for $m > 0$ and
$\mathrm{Re}\,\beta > 0$. -/
theorem integrable_inner_sq_mul_freeMomentumGaussian {d : ℕ} {m ħ : ℝ} {β : ℂ} (hm : 0 < m)
    (hβ : 0 < β.re) (w s : EuclideanSpace ℝ (Fin d)) :
    Integrable fun p : EuclideanSpace ℝ (Fin d) ↦
      (⟪p, w⟫_ℝ : ℂ) ^ 2 * freeMomentumGaussian m ħ β s p :=
  (integrable_bilinear_mul_freeMomentumGaussian (ħ := ħ) hm hβ (innerRankOneBilinear w) s).congr
    (Eventually.of_forall fun p ↦ by simp [innerRankOneBilinear, sq])

/-- Second squared-projection oscillatory Gaussian moment over $\mathbb{R}^d$:
$(2 \pi \hbar)^{-d} \int_{\mathbb{R}^d} \langle \mathbf{p}, \mathbf{w}\rangle^2
\,\mathrm{freeMomentumGaussian}(m, \hbar, \beta, \mathbf{s}, \mathbf{p})\,\mathrm{d}\mathbf{p} =
\bigl(\frac{m}{\beta} \|\mathbf{w}\|^2 - \frac{m^2}{\hbar^2 \beta^2}
\langle \mathbf{w}, \mathbf{s}\rangle^2\bigr)
\mathrm{freeBlochFactor}(d, m, \hbar, \beta, \mathbf{s})$. -/
theorem integral_inner_sq_mul_freeMomentumGaussian {d : ℕ} {m ħ : ℝ} {β : ℂ} (hm : 0 < m)
    (hħ : 0 < ħ) (hβ : 0 < β.re) (w s : EuclideanSpace ℝ (Fin d)) :
    (1 / (2 * Real.pi * ħ) ^ d : ℂ) *
        (∫ p : EuclideanSpace ℝ (Fin d), (⟪p, w⟫_ℝ : ℂ) ^ 2 * freeMomentumGaussian m ħ β s p) =
      ((m / β) * (‖w‖ : ℂ) ^ 2 - (m ^ 2 / (ħ ^ 2 * β ^ 2)) * (⟪w, s⟫_ℝ : ℂ) ^ 2) *
        freeBlochFactor d m ħ β s := by
  let B := innerRankOneBilinear w
  have hB_diag : ∑ i : Fin d, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      ‖w‖ ^ 2 := by
    simp only [B, innerRankOneBilinear, LinearMap.mk₂_apply, EuclideanSpace.inner_single_left,
      one_mul, conj_trivial, ← sq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.norm_eq_abs, sq_abs]
  have hB_ss : (B s s : ℂ) = (⟪w, s⟫_ℝ : ℂ) ^ 2 := by
    simp [B, innerRankOneBilinear, real_inner_comm s w, sq]
  have hcongr : (∫ p : EuclideanSpace ℝ (Fin d),
        (⟪p, w⟫_ℝ : ℂ) ^ 2 * freeMomentumGaussian m ħ β s p) =
      ∫ p : EuclideanSpace ℝ (Fin d), (B p p : ℂ) * freeMomentumGaussian m ħ β s p :=
    integral_congr_ae (Eventually.of_forall fun p ↦ by simp [B, innerRankOneBilinear, sq])
  rw [hcongr, integral_bilinear_mul_freeMomentumGaussian hm hħ hβ B s, hB_diag, hB_ss]
  push_cast; rfl


end Papers.arxiv_2402_02206

end
