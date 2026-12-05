module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iñaki Garay, Etera R. Livine, "Geometric
   Formula for 2d Ising Zeros: Examples & Numerics", arXiv:2409.11109v2,
   https://arxiv.org/abs/2409.11109v2, DOI: https://doi.org/10.1016/j.geomphys.2024.105406.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.Linarith

/-!
# Kramers–Wannier Involution and Hyperbolic High/Low-Temperature Duality

This module formalizes the Kramers–Wannier Möbius involution $\mathcal{D}[Y] = (1 - Y)/(1 + Y)$
relating high-temperature and low-temperature effective Ising couplings, its fixed-point quadratic
$Y^2 + 2Y - 1 = 0$, complex-conjugation equivariance, hyperbolic duality with
$Y^*(\tilde{y}) = \exp(-2\tilde{y})$, the unit-circle / imaginary-axis equivalence
$|\mathcal{D}[Y]| = 1 \iff \mathrm{Re}(Y) = 0$, and the exact resolution of the inverted Möbius
ratio $(1 + Y^*)/(1 - Y^*) = (\tanh y)^{-1}$, using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_11109.kramersWannier`: Kramers–Wannier Möbius map
  $Y \mapsto (1 - Y)/(1 + Y)$ on complex Boltzmann weights.
- `Papers.arxiv_2409_11109.dualLowTempCoupling`: low-temperature effective coupling
  $Y^*(\tilde{y}) = \exp(-2\tilde{y})$ for $\tilde{y} \in \mathbb{C}$.
- `Papers.arxiv_2409_11109.one_add_kramersWannier`,
  `Papers.arxiv_2409_11109.one_add_kramersWannier_ne_zero`,
  `Papers.arxiv_2409_11109.kramersWannier_kramersWannier`,
  `Papers.arxiv_2409_11109.kramersWannier_eq_iff`,
  `Papers.arxiv_2409_11109.kramersWannier_eq_self_iff`,
  `Papers.arxiv_2409_11109.kramersWannier_star`: algebraic involution properties, fixed-point
  quadratic $Y^2 + 2Y - 1 = 0$, and conjugation equivariance away from the pole $1 + Y = 0$.
- `Papers.arxiv_2409_11109.kramersWannier_tanh`,
  `Papers.arxiv_2409_11109.tanh_eq_kramersWannier_dualLowTempCoupling`,
  `Papers.arxiv_2409_11109.kramersWannier_real_tanh`: complex and real hyperbolic duality
  identities between $\tanh\tilde{y}$ and $\exp(-2\tilde{y})$.
- `Papers.arxiv_2409_11109.add_div_sub_dualLowTempCoupling_eq_inv_tanh`,
  `Papers.arxiv_2409_11109.tanh_ne_add_div_sub_dualLowTempCoupling`,
  `Papers.arxiv_2409_11109.tanh_one_ne_add_div_sub_dualLowTempCoupling`: evaluation of the
  sign-inverted ratio $(1 + \exp(-2y))/(1 - \exp(-2y)) = (\tanh y)^{-1}$ and concrete
  ferromagnetic counterexample at $y = 1$.
- `Papers.arxiv_2409_11109.norm_kramersWannier_eq_one_iff_re_eq_zero`: unit-modulus equivalence
  $\|\mathcal{D}[Y]\| = 1 \iff \mathrm{Re}(Y) = 0$ away from $1 + Y = 0$.

## Source correspondence

In `arXiv:2409.11109v2` (`IsingCheck-arxiv-vf.tex`):
- Section I.B, equation (20) and Kramers–Wannier duality discussion (lines 961–965, 999–1033):
  `kramersWannier`, `kramersWannier_def`, `kramersWannier_zero`, `kramersWannier_one`,
  `one_add_kramersWannier`, `one_add_kramersWannier_ne_zero`, `kramersWannier_kramersWannier`,
  `kramersWannier_eq_iff`, `kramersWannier_eq_self_iff`, `kramersWannier_star`,
  `norm_kramersWannier_eq_one_iff_re_eq_zero`.
- Section I.B, Footnote 2 high/low-temperature coupling relation (lines 982–997):
  `dualLowTempCoupling`, `dualLowTempCoupling_def`, `dualLowTempCoupling_zero`,
  `dualLowTempCoupling_ne_zero`, `kramersWannier_tanh`,
  `tanh_eq_kramersWannier_dualLowTempCoupling`, `kramersWannier_real_tanh`,
  `add_div_sub_dualLowTempCoupling_eq_inv_tanh`, `tanh_ne_add_div_sub_dualLowTempCoupling`,
  `tanh_one_ne_add_div_sub_dualLowTempCoupling`.

## Formalization Notes

In `arXiv:2409.11109v2` (`IsingCheck-arxiv-vf.tex`), Section I.B,
Footnote 2 (line 996), the map between $Y_\ell = \tanh y_\ell$ and $Y^*_\ell = e^{-2y_\ell}$ is
written $Y_\ell = (1 + Y^*_\ell)/(1 - Y^*_\ell)$, which equals $\coth y_\ell = (\tanh y_\ell)^{-1}$
(`add_div_sub_dualLowTempCoupling_eq_inv_tanh`) and differs from $\tanh y_\ell$ whenever
$\cosh y_\ell \neq 0$ and $\sinh y_\ell \neq 0$ (`tanh_ne_add_div_sub_dualLowTempCoupling`,
witnessed at $y_\ell = 1$ by `tanh_one_ne_add_div_sub_dualLowTempCoupling`). The exact relation is
$Y_\ell = (1 - Y^*_\ell)/(1 + Y^*_\ell) = \mathcal{D}[Y^*_\ell]$
(`tanh_eq_kramersWannier_dualLowTempCoupling`), matching equation (20) (line 963).
-/

public section

namespace Papers.arxiv_2409_11109

/-- Kramers–Wannier Möbius map $Y \mapsto \frac{1 - Y}{1 + Y}$ on complex Boltzmann weights. -/
noncomputable def kramersWannier (Y : ℂ) : ℂ := (1 - Y) / (1 + Y)

/-- Definitional unfolding of `kramersWannier`. -/
theorem kramersWannier_def (Y : ℂ) : kramersWannier Y = (1 - Y) / (1 + Y) := by rfl

/-- Evaluation of `kramersWannier` at $0$. -/
@[simp, grind =] theorem kramersWannier_zero : kramersWannier 0 = 1 := by simp [kramersWannier_def]

/-- Evaluation of `kramersWannier` at $1$. -/
@[simp, grind =] theorem kramersWannier_one : kramersWannier 1 = 0 := by simp [kramersWannier_def]

/-- Low-temperature Boltzmann weight $x(\tilde{y}) = \exp(-2\tilde{y})$ associated to a dual edge
coupling $\tilde{y} \in \mathbb{C}$. -/
noncomputable def dualLowTempCoupling (yTilde : ℂ) : ℂ := Complex.exp (-2 * yTilde)

/-- Definitional unfolding of `dualLowTempCoupling`. -/
theorem dualLowTempCoupling_def (yTilde : ℂ) :
    dualLowTempCoupling yTilde = Complex.exp (-2 * yTilde) := by rfl

/-- At zero dual coupling, the low-temperature parameter equals $1$. -/
@[simp, grind =]
theorem dualLowTempCoupling_zero : dualLowTempCoupling 0 = 1 := by simp [dualLowTempCoupling_def]

/-- The low-temperature parameter $\exp(-2\tilde{y})$ never vanishes on $\mathbb{C}$. -/
theorem dualLowTempCoupling_ne_zero (yTilde : ℂ) : dualLowTempCoupling yTilde ≠ 0 :=
  Complex.exp_ne_zero _

/-- Identity $1 + \frac{1 - Y}{1 + Y} = \frac{2}{1 + Y}$ away from the pole $Y = -1$. -/
theorem one_add_kramersWannier {Y : ℂ} (hY : 1 + Y ≠ 0) :
    1 + kramersWannier Y = 2 / (1 + Y) := by
  rw [kramersWannier_def]
  field_simp [hY]
  ring

/-- Away from $1 + Y = 0$, the Kramers–Wannier image also avoids the pole $-1$. -/
theorem one_add_kramersWannier_ne_zero {Y : ℂ} (hY : 1 + Y ≠ 0) :
    1 + kramersWannier Y ≠ 0 := by
  rw [one_add_kramersWannier hY]
  exact div_ne_zero two_ne_zero hY

/-- Involutive property $\mathrm{KW}(\mathrm{KW}(Y)) = Y$ away from the pole $1 + Y = 0$. -/
theorem kramersWannier_kramersWannier {Y : ℂ} (hY : 1 + Y ≠ 0) :
    kramersWannier (kramersWannier Y) = Y := by
  have hKW := one_add_kramersWannier_ne_zero hY
  rw [kramersWannier_def] at hKW
  rw [kramersWannier_def, kramersWannier_def]
  field_simp [hY, hKW]
  ring

/-- Symmetry $\mathrm{KW}(Y) = x \iff Y = \mathrm{KW}(x)$ on $\mathbb{C} \setminus \{-1\}$. -/
theorem kramersWannier_eq_iff {Y x : ℂ} (hY : 1 + Y ≠ 0) (hx : 1 + x ≠ 0) :
    kramersWannier Y = x ↔ Y = kramersWannier x :=
  ⟨fun h ↦ by rw [← h, kramersWannier_kramersWannier hY],
    fun h ↦ by rw [h, kramersWannier_kramersWannier hx]⟩

/-- Fixed-point characterization of the Kramers–Wannier involution away from $Y = -1$:
$\mathrm{KW}(Y) = Y \iff Y^2 + 2Y - 1 = 0$. -/
theorem kramersWannier_eq_self_iff {Y : ℂ} (hY : 1 + Y ≠ 0) :
    kramersWannier Y = Y ↔ Y ^ 2 + 2 * Y - 1 = 0 := by
  rw [kramersWannier_def, div_eq_iff hY]
  exact ⟨fun h ↦ by
      calc Y ^ 2 + 2 * Y - 1 = Y * (1 + Y) - (1 - Y) := by ring
        _ = 0 := sub_eq_zero.mpr h.symm,
    fun h ↦ by
      calc 1 - Y = Y * (1 + Y) - (Y ^ 2 + 2 * Y - 1) := by ring
        _ = Y * (1 + Y) := by rw [h, sub_zero]⟩

/-- Complex conjugation commutes with the Kramers–Wannier map. -/
theorem kramersWannier_star (Y : ℂ) :
    kramersWannier (star Y) = star (kramersWannier Y) := by simp [kramersWannier_def]

@[simp] theorem kramersWannier_conj (Y : ℂ) :
    kramersWannier (starRingEnd ℂ Y) = starRingEnd ℂ (kramersWannier Y) :=
  kramersWannier_star Y

/-- Hyperbolic Kramers–Wannier identity
$\frac{1 - \tanh\tilde{y}}{1 + \tanh\tilde{y}} = \exp(-2\tilde{y})$ when $\cosh\tilde{y} \neq 0$. -/
theorem kramersWannier_tanh (yTilde : ℂ) (hc : Complex.cosh yTilde ≠ 0) :
    kramersWannier (Complex.tanh yTilde) = dualLowTempCoupling yTilde := by
  rw [kramersWannier_def, dualLowTempCoupling_def, Complex.tanh_eq_sinh_div_cosh]
  have hnum : 1 - Complex.sinh yTilde / Complex.cosh yTilde =
      Complex.exp (-yTilde) / Complex.cosh yTilde := by rw [one_sub_div hc, Complex.cosh_sub_sinh]
  have hden : 1 + Complex.sinh yTilde / Complex.cosh yTilde =
      Complex.exp yTilde / Complex.cosh yTilde := by rw [one_add_div hc, Complex.cosh_add_sinh]
  rw [hnum, hden, div_div_div_cancel_right₀ hc, ← Complex.exp_sub]
  congr 1; ring

/-- Inverse hyperbolic Kramers–Wannier identity
$\tanh\tilde{y} = \frac{1 - \exp(-2\tilde{y})}{1 + \exp(-2\tilde{y})}$ whenever
$1 + \exp(-2\tilde{y}) \neq 0$. -/
theorem tanh_eq_kramersWannier_dualLowTempCoupling (yTilde : ℂ)
    (h : 1 + dualLowTempCoupling yTilde ≠ 0) :
    Complex.tanh yTilde = kramersWannier (dualLowTempCoupling yTilde) := by
  have hc : Complex.cosh yTilde ≠ 0 := by
    have hch : 2 * Complex.cosh yTilde =
        Complex.exp yTilde * (1 + dualLowTempCoupling yTilde) := by
      have hexp : yTilde + -2 * yTilde = -yTilde := by ring
      rw [dualLowTempCoupling_def, mul_add, mul_one, ← Complex.exp_add, hexp, Complex.cosh]; ring
    exact fun hc0 ↦ mul_ne_zero (Complex.exp_ne_zero yTilde) h (by rw [← hch, hc0, mul_zero])
  have h1 : 1 + Complex.tanh yTilde ≠ 0 := by
    rw [Complex.tanh_eq_sinh_div_cosh, one_add_div hc, Complex.cosh_add_sinh]
    exact div_ne_zero (Complex.exp_ne_zero yTilde) hc
  rw [← kramersWannier_tanh yTilde hc, kramersWannier_kramersWannier h1]

/-- Real hyperbolic Kramers–Wannier identity
$\frac{1 - \tanh\tilde{y}}{1 + \tanh\tilde{y}} = \exp(-2\tilde{y})$, valid unconditionally for all
$\tilde{y} \in \mathbb{R}$. -/
theorem kramersWannier_real_tanh (yTilde : ℝ) :
    (1 - Real.tanh yTilde) / (1 + Real.tanh yTilde) = Real.exp (-2 * yTilde) := by
  have hc : Real.cosh yTilde ≠ 0 := (Real.cosh_pos yTilde).ne'
  rw [Real.tanh_eq_sinh_div_cosh, one_sub_div hc, one_add_div hc, Real.cosh_sub_sinh,
    Real.cosh_add_sinh, div_div_div_cancel_right₀ hc, ← Real.exp_sub]
  congr 1; ring

/-- The inverted Möbius ratio $\frac{1 + \exp(-2y)}{1 - \exp(-2y)}$ equals $(\tanh y)^{-1}$ whenever
$\sinh y \neq 0$. -/
theorem add_div_sub_dualLowTempCoupling_eq_inv_tanh {y : ℂ} (hsinh : Complex.sinh y ≠ 0) :
    (1 + dualLowTempCoupling y) / (1 - dualLowTempCoupling y) = (Complex.tanh y)⁻¹ := by
  have hexp : y + -2 * y = -y := by ring
  have hch : Complex.exp y * (1 + dualLowTempCoupling y) = 2 * Complex.cosh y := by
    rw [dualLowTempCoupling_def, mul_add, mul_one, ← Complex.exp_add, hexp, Complex.cosh]; ring
  have hsh : Complex.exp y * (1 - dualLowTempCoupling y) = 2 * Complex.sinh y := by
    rw [dualLowTempCoupling_def, mul_sub, mul_one, ← Complex.exp_add, hexp, Complex.sinh]; ring
  have hsub : 1 - dualLowTempCoupling y ≠ 0 :=
    fun h0 ↦ mul_ne_zero two_ne_zero hsinh (by rw [← hsh, h0, mul_zero])
  rw [Complex.tanh_eq_sinh_div_cosh, inv_div, div_eq_div_iff hsub hsinh]
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (Complex.exp_ne_zero y)) ?_
  calc 2 * Complex.exp y * ((1 + dualLowTempCoupling y) * Complex.sinh y)
      = 2 * (Complex.exp y * (1 + dualLowTempCoupling y)) * Complex.sinh y := by ring
    _ = 2 * Complex.cosh y * (Complex.exp y * (1 - dualLowTempCoupling y)) := by rw [hch, hsh]; ring
    _ = 2 * Complex.exp y * (Complex.cosh y * (1 - dualLowTempCoupling y)) := by ring

/-- Whenever $\cosh y \neq 0$ and $\sinh y \neq 0$, $\tanh y$ differs from the inverted ratio
$\frac{1 + \exp(-2y)}{1 - \exp(-2y)}$. -/
theorem tanh_ne_add_div_sub_dualLowTempCoupling {y : ℂ} (hcosh : Complex.cosh y ≠ 0)
    (hsinh : Complex.sinh y ≠ 0) :
    Complex.tanh y ≠ (1 + dualLowTempCoupling y) / (1 - dualLowTempCoupling y) := by
  rw [add_div_sub_dualLowTempCoupling_eq_inv_tanh hsinh]
  intro heq
  have htanh_ne : Complex.tanh y ≠ 0 := by
    rw [Complex.tanh_eq_sinh_div_cosh]; exact div_ne_zero hsinh hcosh
  have hsq1 : Complex.tanh y * Complex.tanh y = 1 := by
    nth_rw 1 [heq]; exact inv_mul_cancel₀ htanh_ne
  rw [← sq, Complex.tanh_eq_sinh_div_cosh, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hcosh)] at hsq1
  have hid := Complex.cosh_sq_sub_sinh_sq y
  rw [hsq1, sub_self] at hid
  exact zero_ne_one hid

/-- Concrete ferromagnetic evaluation at $y = 1$ showing non-degeneracy of both denominators and
$\tanh 1 \neq \frac{1 + \exp(-2)}{1 - \exp(-2)}$. -/
theorem tanh_one_ne_add_div_sub_dualLowTempCoupling :
    Complex.cosh (1 : ℂ) ≠ 0 ∧ 1 - dualLowTempCoupling (1 : ℂ) ≠ 0 ∧
      Complex.tanh (1 : ℂ) ≠
        (1 + dualLowTempCoupling (1 : ℂ)) / (1 - dualLowTempCoupling (1 : ℂ)) := by
  have hcosh : Complex.cosh (1 : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos 1).ne'
  have hsh_real : 0 < Real.sinh 1 := by
    rw [Real.sinh_eq]
    have h1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hsinh : Complex.sinh (1 : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr hsh_real.ne'
  have hsub : 1 - dualLowTempCoupling (1 : ℂ) ≠ 0 := by
    rw [dualLowTempCoupling_def]
    have heq : (1 : ℂ) - Complex.exp (-2 * 1) = ((1 - Real.exp (-2) : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by norm_num)).ne')
  exact ⟨hcosh, hsub, tanh_ne_add_div_sub_dualLowTempCoupling hcosh hsinh⟩

/-- Unit-circle / imaginary-axis equivalence for the Kramers–Wannier Cayley transform: away from
the pole $1 + Y = 0$, the dual parameter satisfies $|\mathrm{KW}(Y)| = 1$ if and only if
$\mathrm{Re}(Y) = 0$. -/
theorem norm_kramersWannier_eq_one_iff_re_eq_zero {Y : ℂ} (hY : 1 + Y ≠ 0) :
    ‖kramersWannier Y‖ = 1 ↔ Y.re = 0 := by
  have hnorm_ne : ‖1 + Y‖ ≠ 0 := norm_ne_zero_iff.mpr hY
  rw [kramersWannier_def, norm_div, div_eq_one_iff_eq hnorm_ne,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
    Complex.add_re, Complex.add_im, zero_add]
  constructor
  · intro h
    linarith
  · intro h
    linarith

end Papers.arxiv_2409_11109
