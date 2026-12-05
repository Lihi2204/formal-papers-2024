module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution
   equations of parabolic type", arXiv:2401.04196, https://arxiv.org/abs/2401.04196v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo González,
and Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution equations of
parabolic type", arXiv:2401.04196 (v1), https://arxiv.org/abs/2401.04196v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_04196/README.md.
-/

public import Papers.arxiv_2401_04196.CompositionOrder

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Concrete Fourth-Order Triple-Jump Schemes and Fifth-Order Error Constants

Concrete fourth-order 4-stage triple-jump Strang composition splitting schemes, parabolic
positivity versus instability classifications, and fifth-order principal error constant enclosures
for linear evolution equations $u'(t) = (A + B) u(t)$, formalizing the fourth-order scheme
constructions in Section 4 and Table 1 of Blanes, Casas, González, and Thalhammer
(arXiv:2401.04196v1).

## Main declarations

- `yoshidaRealGamma`, `yoshidaRealScheme`: standard real symmetric fourth-order 4-stage Yoshida
  triple-jump scheme, consistency, symmetry, negative central real part (`a_2 < 0`, violating
  `HasNonnegRealParts`), classical order four, and fifth-order principal error bounds
  $5.29 < |2 \gamma^{-5} + (1 - 2 \gamma^{-1})^5| < 5.30$.
- `yoshidaComplexGamma`, `yoshidaComplexSymmScheme`: fourth-order 4-stage complex symmetric
  triple-jump scheme with strictly positive stage real parts, failure of symmetric-conjugacy,
  classical order four, and fifth-order principal error bounds
  $0.024 < \|2 \gamma^{-5} + (1 - 2 \gamma^{-1})^5\| < 0.025$.
- `fourthOrderSymmConjAlpha1`, `fourthOrderSymmConjScheme`: fourth-order 4-stage
  symmetric-conjugate triple-jump scheme with strictly positive stage real parts, failure of strict
  palindromic symmetry, classical order four, exact fifth-order principal error constant
  $\|\alpha_1^5 + (1/2)^5 + \overline{\alpha_1}^5\| = 1 / 36$, and decimal enclosure
  $0.027 < 1 / 36 < 0.028$.

## Source correspondence

- Concrete fourth-order triple-jump schemes `\label{eq:SchemesOrder4}`, fifth-order
  principal error quantities, and `\label{tab:Table1}` (Section 4, lines 845–886; Table 1, lines
  1150–1172): `yoshidaRealGamma`, `yoshidaRealScheme`, `yoshidaRealScheme_isConsistent`,
  `yoshidaRealScheme_isSymmetric`, `yoshidaRealScheme_a_two_re_neg`,
  `yoshidaRealScheme_not_hasNonnegRealParts`, `yoshidaRealScheme_hasClassicalOrderOn`,
  `yoshidaRealGamma_err5_bounds`, `yoshidaComplexGamma`, `yoshidaComplexSymmScheme`,
  `yoshidaComplexSymmScheme_isConsistent`, `yoshidaComplexSymmScheme_isSymmetric`,
  `yoshidaComplexSymmScheme_not_isSymmetricConjugate`,
  `yoshidaComplexSymmScheme_hasPositiveRealParts`, `yoshidaComplexSymmScheme_hasClassicalOrderOn`,
  `yoshidaComplexGamma_err5_bounds`, `fourthOrderSymmConjAlpha1`, `fourthOrderSymmConjScheme`,
  `fourthOrderSymmConjScheme_isConsistent`, `fourthOrderSymmConjScheme_isSymmetricConjugate`,
  `fourthOrderSymmConjScheme_not_isSymmetric`, `fourthOrderSymmConjScheme_hasPositiveRealParts`,
  `fourthOrderSymmConjScheme_hasClassicalOrderOn`, `fourthOrderSymmConjAlpha1_err5_eq`,
  `fourthOrderSymmConjAlpha1_err5_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Topology BigOperators Nat

namespace Papers.arxiv_2401_04196

/-! ### Concrete Fourth-Order Triple-Jump Schemes and Principal Error Constants -/

private lemma cbrt_two_cubed : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma cbrt_two_bounds :
    (1.2599 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) ∧ (2 : ℝ) ^ (1 / 3 : ℝ) < 1.26 := by
  set r : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ); have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  refine ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩
  · have hp := pow_le_pow_left₀ hr0 (not_lt.mp h) 3; rw [cbrt_two_cubed] at hp; norm_num at hp
  · have hp := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 3; rw [cbrt_two_cubed] at hp
    norm_num at hp

/-- Real denominator $\gamma = 2 - 2^{1/3}$ defining the fourth-order symmetric Yoshida scheme. -/
noncomputable def yoshidaRealGamma : ℝ := 2 - (2 : ℝ) ^ (1 / 3 : ℝ)

lemma yoshidaRealGamma_def : yoshidaRealGamma = 2 - (2 : ℝ) ^ (1 / 3 : ℝ) := rfl

/-- Standard real symmetric fourth-order 4-stage Yoshida triple-jump splitting scheme. -/
noncomputable def yoshidaRealScheme : SplittingScheme 4 :=
  tripleJumpStrangScheme (yoshidaRealGamma⁻¹ : ℂ) ((1 - 2 * yoshidaRealGamma⁻¹ : ℝ) : ℂ)
    (yoshidaRealGamma⁻¹ : ℂ)

lemma yoshidaRealScheme_def :
    yoshidaRealScheme =
      tripleJumpStrangScheme (yoshidaRealGamma⁻¹ : ℂ) ((1 - 2 * yoshidaRealGamma⁻¹ : ℝ) : ℂ)
        (yoshidaRealGamma⁻¹ : ℂ) := rfl

private lemma yoshidaRealGamma_pos : 0 < yoshidaRealGamma := by
  rw [yoshidaRealGamma_def]; linarith [cbrt_two_bounds.2]

private lemma yoshidaRealGamma_sum_cubes :
    (yoshidaRealGamma⁻¹ : ℂ) ^ 3 + ((1 - 2 * yoshidaRealGamma⁻¹ : ℝ) : ℂ) ^ 3 +
      (yoshidaRealGamma⁻¹ : ℂ) ^ 3 = 0 := by
  have hg_ne : (yoshidaRealGamma : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr yoshidaRealGamma_pos.ne'
  have hr3 : ((2 : ℂ) - (yoshidaRealGamma : ℂ)) ^ 3 = 2 := by
    exact_mod_cast (show (2 - yoshidaRealGamma) ^ 3 = (2 : ℝ) by
      rw [yoshidaRealGamma_def, sub_sub_cancel]; exact cbrt_two_cubed)
  push_cast; field_simp [hg_ne]; linear_combination -hr3

/-- `yoshidaRealScheme` satisfies the consistency condition. -/
theorem yoshidaRealScheme_isConsistent : yoshidaRealScheme.IsConsistent := by
  rw [yoshidaRealScheme_def, tripleJumpStrangScheme_isConsistent_iff]; push_cast; ring

/-- `yoshidaRealScheme` is palindromically symmetric. -/
theorem yoshidaRealScheme_isSymmetric : yoshidaRealScheme.IsSymmetric := by
  rw [yoshidaRealScheme_def]; exact tripleJumpStrangScheme_isSymmetric_of_eq rfl

/-- The central $A$-stage coefficient of `yoshidaRealScheme` has strictly negative real part. -/
theorem yoshidaRealScheme_a_two_re_neg : (yoshidaRealScheme.a 2).re < 0 := by
  rw [yoshidaRealScheme_def, tripleJumpStrangScheme_a_two, Complex.ofReal_re]
  linarith [(one_lt_inv₀ yoshidaRealGamma_pos).mpr
    (show yoshidaRealGamma < 1 by rw [yoshidaRealGamma_def]; linarith [cbrt_two_bounds.1])]

/-- `yoshidaRealScheme` violates the parabolic nonnegativity condition `HasNonnegRealParts`. -/
theorem yoshidaRealScheme_not_hasNonnegRealParts : ¬ yoshidaRealScheme.HasNonnegRealParts := by
  intro ⟨ha, _⟩; linarith [ha 2, yoshidaRealScheme_a_two_re_neg]

/-- `yoshidaRealScheme` achieves classical nonstiff order four in any complete normed
$\mathbb{C}$-algebra. -/
theorem yoshidaRealScheme_hasClassicalOrderOn {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) : yoshidaRealScheme.HasClassicalOrderOn A B 4 := by
  rw [yoshidaRealScheme_def]
  exact tripleJumpStrangScheme_hasClassicalOrderOn_four
    ((tripleJumpStrangScheme_isConsistent_iff _ _ _).mp yoshidaRealScheme_isConsistent)
    yoshidaRealGamma_sum_cubes (Or.inl rfl) A B

/-- Tight fifth-order principal error constant enclosure for `yoshidaRealScheme`:
$5.29 < |2 \gamma^{-5} + (1 - 2 \gamma^{-1})^5| < 5.30$. -/
theorem yoshidaRealGamma_err5_bounds :
    5.29 < |2 * (yoshidaRealGamma⁻¹) ^ 5 + (1 - 2 * yoshidaRealGamma⁻¹) ^ 5| ∧
      |2 * (yoshidaRealGamma⁻¹) ^ 5 + (1 - 2 * yoshidaRealGamma⁻¹) ^ 5| < 5.30 := by
  set r : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ); obtain ⟨hr_lo, hr_hi⟩ := cbrt_two_bounds
  have hg_pos : 0 < 2 - r := by linarith
  have hval : 2 * (yoshidaRealGamma⁻¹) ^ 5 + (1 - 2 * yoshidaRealGamma⁻¹) ^ 5 =
      -(2 * (r ^ 2 - 1) / (2 - r) ^ 5) := by
    rw [yoshidaRealGamma_def]
    change 2 * ((2 - r)⁻¹) ^ 5 + (1 - 2 * (2 - r)⁻¹) ^ 5 = -(2 * (r ^ 2 - 1) / (2 - r) ^ 5)
    field_simp [hg_pos.ne']
    calc 2 + (2 - r - 2) ^ 5 = 2 - r ^ 2 * r ^ 3 := by ring
      _ = 2 - r ^ 2 * 2 := by rw [cbrt_two_cubed]
      _ = -(2 * (r ^ 2 - 1)) := by ring
  rw [hval, abs_neg, abs_of_pos (div_pos (by nlinarith) (pow_pos hg_pos 5))]
  have hden_hi : (2 - r) ^ 5 < (2 - 1.2599 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ (by linarith) hg_pos.le (by decide)
  have hden_lo : (2 - 1.26 : ℝ) ^ 5 < (2 - r) ^ 5 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  refine ⟨(lt_div_iff₀ (pow_pos hg_pos 5)).mpr ?_, (div_lt_iff₀ (pow_pos hg_pos 5)).mpr ?_⟩
  · nlinarith [mul_lt_mul_of_pos_left hden_hi (by norm_num : (0 : ℝ) < 5.29)]
  · nlinarith [mul_lt_mul_of_pos_left hden_lo (by norm_num : (0 : ℝ) < 5.30)]

/-- Complex denominator $\gamma = 2 - 2^{1/3} e^{2 \pi \mathrm{i} / 3}$ defining the fourth-order
complex symmetric triple-jump scheme. -/
noncomputable def yoshidaComplexGamma : ℂ :=
  2 - (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

lemma yoshidaComplexGamma_def :
    yoshidaComplexGamma =
      2 - (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) := rfl

/-- Fourth-order 4-stage complex symmetric triple-jump splitting scheme with strictly positive
real parts. -/
noncomputable def yoshidaComplexSymmScheme : SplittingScheme 4 :=
  tripleJumpStrangScheme yoshidaComplexGamma⁻¹ (1 - 2 * yoshidaComplexGamma⁻¹)
    yoshidaComplexGamma⁻¹

lemma yoshidaComplexSymmScheme_def :
    yoshidaComplexSymmScheme =
      tripleJumpStrangScheme yoshidaComplexGamma⁻¹ (1 - 2 * yoshidaComplexGamma⁻¹)
        yoshidaComplexGamma⁻¹ := rfl

private lemma exp_two_pi_I_div_three :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) =
      -1 / 2 + Complex.I * (Real.sqrt 3 : ℂ) / 2 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I,
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_sub, Real.sin_pi_div_three]
  push_cast; ring

private lemma yoshidaComplexGamma_re_im :
    let r : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
    yoshidaComplexGamma.re = 2 + r / 2 ∧
      yoshidaComplexGamma.im = -(r * Real.sqrt 3 / 2) ∧
      Complex.normSq yoshidaComplexGamma = 4 + 2 * r + r ^ 2 := by
  dsimp only; set r : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hexp : yoshidaComplexGamma =
      ((2 + r / 2 : ℝ) : ℂ) - Complex.I * ((r * Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [yoshidaComplexGamma_def, exp_two_pi_I_div_three]
    change 2 - (r : ℂ) * (-1 / 2 + Complex.I * (Real.sqrt 3 : ℂ) / 2) = _; push_cast; ring
  have hre : yoshidaComplexGamma.re = 2 + r / 2 := by rw [hexp]; simp
  have him : yoshidaComplexGamma.im = -(r * Real.sqrt 3 / 2) := by rw [hexp]; simp
  refine ⟨hre, him, ?_⟩
  rw [Complex.normSq_apply, hre, him]; nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma yoshidaComplexGamma_ne_zero : yoshidaComplexGamma ≠ 0 := by
  intro h0; have hre := yoshidaComplexGamma_re_im.1; rw [h0, Complex.zero_re] at hre
  linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 3 : ℝ)]

private lemma yoshidaComplexGamma_sub_two_cubed : (2 - yoshidaComplexGamma) ^ 3 = 2 := by
  rw [yoshidaComplexGamma_def, sub_sub_cancel, mul_pow, ← Complex.ofReal_pow, cbrt_two_cubed,
    ← Complex.exp_nat_mul, show (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) =
      2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
  norm_num

private lemma yoshidaComplexGamma_sum_cubes :
    (yoshidaComplexGamma⁻¹) ^ 3 + (1 - 2 * yoshidaComplexGamma⁻¹) ^ 3 +
      (yoshidaComplexGamma⁻¹) ^ 3 = 0 := by
  field_simp [yoshidaComplexGamma_ne_zero]; linear_combination -yoshidaComplexGamma_sub_two_cubed

/-- `yoshidaComplexSymmScheme` satisfies the consistency condition. -/
theorem yoshidaComplexSymmScheme_isConsistent : yoshidaComplexSymmScheme.IsConsistent := by
  rw [yoshidaComplexSymmScheme_def, tripleJumpStrangScheme_isConsistent_iff]; ring

/-- `yoshidaComplexSymmScheme` is palindromically symmetric. -/
theorem yoshidaComplexSymmScheme_isSymmetric : yoshidaComplexSymmScheme.IsSymmetric := by
  rw [yoshidaComplexSymmScheme_def]; exact tripleJumpStrangScheme_isSymmetric_of_eq rfl

/-- `yoshidaComplexSymmScheme` is not symmetric-conjugate. -/
theorem yoshidaComplexSymmScheme_not_isSymmetricConjugate :
    ¬ yoshidaComplexSymmScheme.IsSymmetricConjugate := by
  intro ⟨_, _, ha, _⟩; have h31 := ha 1 (by decide)
  change yoshidaComplexSymmScheme.a 3 = star (yoshidaComplexSymmScheme.a 1) at h31
  rw [yoshidaComplexSymmScheme_def, tripleJumpStrangScheme_a_three,
    tripleJumpStrangScheme_a_one] at h31
  have him0 : (yoshidaComplexGamma⁻¹).im = 0 := Complex.conj_eq_iff_im.mp h31.symm
  obtain ⟨_, him, hnsq⟩ := yoshidaComplexGamma_re_im
  rw [Complex.inv_im, him, hnsq, neg_neg] at him0
  have hr_pos : 0 < (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  linarith [show 0 < ((2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt 3 / 2) /
    (4 + 2 * (2 : ℝ) ^ (1 / 3 : ℝ) + ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2) by positivity]

/-- `yoshidaComplexSymmScheme` has strictly positive real parts on all active stages. -/
theorem yoshidaComplexSymmScheme_hasPositiveRealParts :
    yoshidaComplexSymmScheme.HasPositiveRealParts := by
  set r : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ); have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨hre, _, hnsq⟩ := yoshidaComplexGamma_re_im
  have hden_pos : 0 < 4 + 2 * r + r ^ 2 := by positivity
  have ha1_re : (yoshidaComplexGamma⁻¹).re = (2 + r / 2) / (4 + 2 * r + r ^ 2) := by
    rw [Complex.inv_re, hre, hnsq]
  have ha1_pos : 0 < (yoshidaComplexGamma⁻¹).re := by rw [ha1_re]; positivity
  have ha2_pos : 0 < (1 - 2 * yoshidaComplexGamma⁻¹).re := by
    rw [Complex.sub_re, Complex.one_re, show (2 * yoshidaComplexGamma⁻¹).re =
        2 * (yoshidaComplexGamma⁻¹).re by simp, ha1_re, show 1 - 2 * ((2 + r / 2) /
        (4 + 2 * r + r ^ 2)) = (r + r ^ 2) / (4 + 2 * r + r ^ 2) by
      field_simp [hden_pos.ne']; ring]; positivity
  have hb1_pos : 0 < ((yoshidaComplexGamma⁻¹ + (1 - 2 * yoshidaComplexGamma⁻¹)) / 2).re := by
    rw [show yoshidaComplexGamma⁻¹ + (1 - 2 * yoshidaComplexGamma⁻¹) =
        1 - yoshidaComplexGamma⁻¹ by ring, Complex.div_ofNat_re, Complex.sub_re,
      Complex.one_re, ha1_re, show (1 - (2 + r / 2) / (4 + 2 * r + r ^ 2)) / 2 =
        (2 + 3 * r / 2 + r ^ 2) / (2 * (4 + 2 * r + r ^ 2)) by
      field_simp [hden_pos.ne']; ring]; positivity
  rw [yoshidaComplexSymmScheme_def, SplittingScheme.hasPositiveRealParts_iff]
  refine ⟨fun j hj ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j <;> simp_all
  · fin_cases j
    · simpa [tripleJumpStrangScheme_b_zero, Complex.div_ofNat_re] using half_pos ha1_pos
    · exact hb1_pos
    · simpa [add_comm] using hb1_pos
    · simpa [tripleJumpStrangScheme_b_three, Complex.div_ofNat_re] using half_pos ha1_pos

/-- `yoshidaComplexSymmScheme` has nonnegative real parts on all stages. -/
theorem yoshidaComplexSymmScheme_hasNonnegRealParts :
    yoshidaComplexSymmScheme.HasNonnegRealParts :=
  yoshidaComplexSymmScheme_hasPositiveRealParts.hasNonnegRealParts (fun _ ↦ rfl)

/-- `yoshidaComplexSymmScheme` achieves classical nonstiff order four in any complete normed
$\mathbb{C}$-algebra. -/
theorem yoshidaComplexSymmScheme_hasClassicalOrderOn {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    yoshidaComplexSymmScheme.HasClassicalOrderOn A B 4 := by
  rw [yoshidaComplexSymmScheme_def]
  exact tripleJumpStrangScheme_hasClassicalOrderOn_four
    ((tripleJumpStrangScheme_isConsistent_iff _ _ _).mp yoshidaComplexSymmScheme_isConsistent)
    yoshidaComplexGamma_sum_cubes (Or.inl rfl) A B

/-- Tight fifth-order principal error constant enclosure for `yoshidaComplexSymmScheme`:
$0.024 < \|2 \gamma^{-5} + (1 - 2 \gamma^{-1})^5\| < 0.025$. -/
theorem yoshidaComplexGamma_err5_bounds :
    0.024 < ‖2 * (yoshidaComplexGamma⁻¹) ^ 5 + (1 - 2 * yoshidaComplexGamma⁻¹) ^ 5‖ ∧
      ‖2 * (yoshidaComplexGamma⁻¹) ^ 5 + (1 - 2 * yoshidaComplexGamma⁻¹) ^ 5‖ < 0.025 := by
  set r : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ); obtain ⟨hr_lo, hr_hi⟩ := cbrt_two_bounds
  set z : ℂ := 2 - yoshidaComplexGamma
  have hval : 2 * (yoshidaComplexGamma⁻¹) ^ 5 + (1 - 2 * yoshidaComplexGamma⁻¹) ^ 5 =
      2 * (1 - z ^ 2) / yoshidaComplexGamma ^ 5 := by
    field_simp [yoshidaComplexGamma_ne_zero]
    rw [show yoshidaComplexGamma = 2 - z by dsimp [z]; ring]
    linear_combination (-z ^ 2) * yoshidaComplexGamma_sub_two_cubed
  obtain ⟨hre_g, him_g, hnsq_g⟩ := yoshidaComplexGamma_re_im
  have hnsq_gr : Complex.normSq yoshidaComplexGamma = 4 + 2 * r + r ^ 2 := hnsq_g
  have hzre : z.re = -(r / 2) := by
    change (2 - yoshidaComplexGamma).re = _; rw [Complex.sub_re, Complex.re_ofNat, hre_g]; ring
  have hzim : z.im = r * Real.sqrt 3 / 2 := by
    change (2 - yoshidaComplexGamma).im = _; rw [Complex.sub_im, Complex.im_ofNat, him_g]; ring
  have hnum_nsq : Complex.normSq (1 - z ^ 2) = 1 + r ^ 2 + r ^ 4 := by
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hre2 : (1 - z ^ 2).re = 1 + r ^ 2 / 2 := by
      rw [sq, Complex.sub_re, Complex.one_re, Complex.mul_re, hzre, hzim]; nlinarith [hsq3]
    have him2 : (1 - z ^ 2).im = r ^ 2 * Real.sqrt 3 / 2 := by
      rw [sq, Complex.sub_im, Complex.one_im, Complex.mul_im, hzre, hzim]; ring
    rw [Complex.normSq_apply, hre2, him2]; nlinarith [hsq3]
  have hnsq_val : ‖2 * (yoshidaComplexGamma⁻¹) ^ 5 + (1 - 2 * yoshidaComplexGamma⁻¹) ^ 5‖ ^ 2 =
      4 * (1 + r ^ 2 + r ^ 4) / (4 + 2 * r + r ^ 2) ^ 5 := by
    rw [hval, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, div_pow, mul_pow, Complex.sq_norm,
      hnum_nsq, show (‖yoshidaComplexGamma‖ ^ 5) ^ 2 = (Complex.normSq yoshidaComplexGamma) ^ 5 by
        rw [← Complex.sq_norm]; ring, hnsq_gr]; norm_num
  set E := ‖2 * (yoshidaComplexGamma⁻¹) ^ 5 + (1 - 2 * yoshidaComplexGamma⁻¹) ^ 5‖
  have hden_pos : 0 < (4 + 2 * r + r ^ 2) ^ 5 := by positivity
  have hr2_lo : (1.2599 : ℝ) ^ 2 < r ^ 2 := by nlinarith
  have hr4_lo : (1.2599 : ℝ) ^ 4 < r ^ 4 := by nlinarith
  have hr2_hi : r ^ 2 < (1.26 : ℝ) ^ 2 := by nlinarith
  have hr4_hi : r ^ 4 < (1.26 : ℝ) ^ 4 := by nlinarith
  have hden_hi : (4 + 2 * r + r ^ 2) ^ 5 < (4 + 2 * 1.26 + (1.26 : ℝ) ^ 2) ^ 5 :=
    pow_lt_pow_left₀ (by nlinarith) (by positivity) (by decide)
  have hden_lo : (4 + 2 * 1.2599 + (1.2599 : ℝ) ^ 2) ^ 5 < (4 + 2 * r + r ^ 2) ^ 5 :=
    pow_lt_pow_left₀ (by nlinarith) (by norm_num) (by decide)
  have hsq_lo : (0.024 : ℝ) ^ 2 < E ^ 2 := by
    rw [hnsq_val, lt_div_iff₀ hden_pos]
    nlinarith [mul_lt_mul_of_pos_left hden_hi (by norm_num : (0 : ℝ) < (0.024 : ℝ) ^ 2)]
  have hsq_hi : E ^ 2 < (0.025 : ℝ) ^ 2 := by
    rw [hnsq_val, div_lt_iff₀ hden_pos]
    nlinarith [mul_lt_mul_of_pos_left hden_lo (by norm_num : (0 : ℝ) < (0.025 : ℝ) ^ 2)]
  exact ⟨by_contra fun h ↦ by have := pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp h) 2; linarith,
    by_contra fun h ↦ by have := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 2; linarith⟩

/-- First jump weight $\alpha_1 = \frac{1}{4} + \frac{\mathrm{i}\sqrt{15}}{12}$ of the fourth-order
4-stage symmetric-conjugate triple-jump splitting scheme. -/
noncomputable def fourthOrderSymmConjAlpha1 : ℂ :=
  1 / 4 + Complex.I * (Real.sqrt 15 : ℂ) / 12

lemma fourthOrderSymmConjAlpha1_def :
    fourthOrderSymmConjAlpha1 = 1 / 4 + Complex.I * (Real.sqrt 15 : ℂ) / 12 := rfl

/-- Fourth-order 4-stage symmetric-conjugate triple-jump splitting scheme with strictly positive
real parts and central jump $\alpha_2 = 1 / 2$. -/
noncomputable def fourthOrderSymmConjScheme : SplittingScheme 4 :=
  tripleJumpStrangScheme fourthOrderSymmConjAlpha1 (1 / 2) (star fourthOrderSymmConjAlpha1)

lemma fourthOrderSymmConjScheme_def :
    fourthOrderSymmConjScheme =
      tripleJumpStrangScheme fourthOrderSymmConjAlpha1 (1 / 2) (star fourthOrderSymmConjAlpha1) :=
  rfl

private lemma fourthOrderSymmConjAlpha1_star :
    star fourthOrderSymmConjAlpha1 = 1 / 4 - Complex.I * (Real.sqrt 15 : ℂ) / 12 := by
  rw [fourthOrderSymmConjAlpha1_def]; simp [sub_eq_add_neg]; ring

private lemma fourthOrderSymmConjAlpha1_sum_cubes :
    fourthOrderSymmConjAlpha1 ^ 3 + (1 / 2 : ℂ) ^ 3 + (star fourthOrderSymmConjAlpha1) ^ 3 = 0 := by
  rw [fourthOrderSymmConjAlpha1_star, fourthOrderSymmConjAlpha1_def]
  set s : ℂ := (Real.sqrt 15 : ℂ)
  have hsq : s ^ 2 = 15 := by
    dsimp [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  calc (1 / 4 + Complex.I * s / 12) ^ 3 + (1 / 2 : ℂ) ^ 3 + (1 / 4 - Complex.I * s / 12) ^ 3
      = 5 / 32 + (1 / 96 : ℂ) * Complex.I ^ 2 * s ^ 2 := by ring
    _ = 5 / 32 + (1 / 96 : ℂ) * (-1) * 15 := by rw [Complex.I_sq, hsq]
    _ = 0 := by norm_num

/-- `fourthOrderSymmConjScheme` satisfies the consistency condition. -/
theorem fourthOrderSymmConjScheme_isConsistent : fourthOrderSymmConjScheme.IsConsistent := by
  rw [fourthOrderSymmConjScheme_def, tripleJumpStrangScheme_isConsistent_iff,
    fourthOrderSymmConjAlpha1_star, fourthOrderSymmConjAlpha1_def]; ring

/-- `fourthOrderSymmConjScheme` is symmetric-conjugate. -/
theorem fourthOrderSymmConjScheme_isSymmetricConjugate :
    fourthOrderSymmConjScheme.IsSymmetricConjugate := by
  rw [fourthOrderSymmConjScheme_def]
  exact tripleJumpStrangScheme_isSymmetricConjugate_of_conj rfl (by simp)

/-- `fourthOrderSymmConjScheme` is not palindromically symmetric. -/
theorem fourthOrderSymmConjScheme_not_isSymmetric : ¬ fourthOrderSymmConjScheme.IsSymmetric := by
  intro ⟨_, _, ha, _⟩; have h31 := ha 1 (by decide)
  change fourthOrderSymmConjScheme.a 3 = fourthOrderSymmConjScheme.a 1 at h31
  rw [fourthOrderSymmConjScheme_def, tripleJumpStrangScheme_a_three,
    tripleJumpStrangScheme_a_one, fourthOrderSymmConjAlpha1_star,
    fourthOrderSymmConjAlpha1_def] at h31
  have him := congr_arg Complex.im h31
  simp only [Complex.add_im, Complex.sub_im, Complex.div_ofNat_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, one_div, Complex.inv_im,
    Complex.im_ofNat, zero_mul, one_mul, zero_add] at him
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 15)]

/-- `fourthOrderSymmConjScheme` has strictly positive real parts on all active stages. -/
theorem fourthOrderSymmConjScheme_hasPositiveRealParts :
    fourthOrderSymmConjScheme.HasPositiveRealParts := by
  rw [fourthOrderSymmConjScheme_def, SplittingScheme.hasPositiveRealParts_iff]
  refine ⟨fun j hj ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j <;> simp_all [fourthOrderSymmConjAlpha1_def]
  · fin_cases j <;> simp [fourthOrderSymmConjAlpha1_def]; all_goals norm_num

/-- `fourthOrderSymmConjScheme` has nonnegative real parts on all stages. -/
theorem fourthOrderSymmConjScheme_hasNonnegRealParts :
    fourthOrderSymmConjScheme.HasNonnegRealParts :=
  fourthOrderSymmConjScheme_hasPositiveRealParts.hasNonnegRealParts (fun _ ↦ rfl)

/-- `fourthOrderSymmConjScheme` achieves classical nonstiff order four in any complete normed
$\mathbb{C}$-algebra. -/
theorem fourthOrderSymmConjScheme_hasClassicalOrderOn {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    fourthOrderSymmConjScheme.HasClassicalOrderOn A B 4 := by
  rw [fourthOrderSymmConjScheme_def]
  exact tripleJumpStrangScheme_hasClassicalOrderOn_four
    ((tripleJumpStrangScheme_isConsistent_iff _ _ _).mp fourthOrderSymmConjScheme_isConsistent)
    fourthOrderSymmConjAlpha1_sum_cubes (Or.inr rfl) A B

/-- Exact fifth-order principal error constant of `fourthOrderSymmConjScheme`:
$\|\alpha_1^5 + (1/2)^5 + \overline{\alpha_1}^5\| = 1 / 36$. -/
theorem fourthOrderSymmConjAlpha1_err5_eq :
    ‖fourthOrderSymmConjAlpha1 ^ 5 + (1 / 2 : ℂ) ^ 5 + (star fourthOrderSymmConjAlpha1) ^ 5‖ =
      1 / 36 := by
  have hsum5 :
      fourthOrderSymmConjAlpha1 ^ 5 + (1 / 2 : ℂ) ^ 5 + (star fourthOrderSymmConjAlpha1) ^ 5 =
        (1 / 36 : ℂ) := by
    rw [fourthOrderSymmConjAlpha1_star, fourthOrderSymmConjAlpha1_def]
    set s : ℂ := (Real.sqrt 15 : ℂ)
    have hsq : s ^ 2 = 15 := by
      dsimp [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
    calc (1 / 4 + Complex.I * s / 12) ^ 5 + (1 / 2 : ℂ) ^ 5 + (1 / 4 - Complex.I * s / 12) ^ 5
        = 17 / 512 + (5 / 2304 : ℂ) * Complex.I ^ 2 * s ^ 2 +
            (5 / 41472 : ℂ) * (Complex.I ^ 2) ^ 2 * (s ^ 2) ^ 2 := by ring
      _ = 17 / 512 + (5 / 2304 : ℂ) * (-1) * 15 + (5 / 41472 : ℂ) * (-1) ^ 2 * 15 ^ 2 := by
          rw [Complex.I_sq, hsq]
      _ = 1 / 36 := by norm_num
  rw [hsum5]; norm_num

/-- Decimal enclosure $0.027 < \|\alpha_1^5 + (1/2)^5 + \overline{\alpha_1}^5\| < 0.028$ for the
fifth-order principal error constant of `fourthOrderSymmConjScheme`. -/
theorem fourthOrderSymmConjAlpha1_err5_bounds :
    0.027 <
        ‖fourthOrderSymmConjAlpha1 ^ 5 + (1 / 2 : ℂ) ^ 5 +
          (star fourthOrderSymmConjAlpha1) ^ 5‖ ∧
      ‖fourthOrderSymmConjAlpha1 ^ 5 + (1 / 2 : ℂ) ^ 5 +
        (star fourthOrderSymmConjAlpha1) ^ 5‖ < 0.028 := by
  rw [fourthOrderSymmConjAlpha1_err5_eq]; norm_num

end Papers.arxiv_2401_04196
