module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariángeles Gómez-Molleda, Joan-C. Lario,
   "Ruler and compass constructions in the Lemniscate and the 17-gon", arXiv:2410.14349 (v1),
   https://arxiv.org/abs/2410.14349v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2410_14349.ComplexLemniscateMul
public import Papers.arxiv_2410_14349.GaussPeriods17

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Division Values, Radical Expressions, and $\varphi(2\omega/17)$ for the Lemniscate 17-gon

Formalization of the division values and radical expressions in Section 3.1 (lines 691--718) and
Section 3.2 (lines 829--835) of Gómez-Molleda and Lario (`arXiv:2410.14349v1`):

1. Verification that $\varphi_{\mathbb{C}}(k\omega / (1 + 4i))^4$ for every
   $[k] \in (\mathbb{Z}[i] / (1 + 4i)\mathbb{Z}[i])^{\times}$ (i.e., $(1 + 4i) \nmid k$ in
   $\mathbb{Z}[i]$) is a root of Abel's polynomial $P(z)$, identification of all four distinct
   roots at $k = 1, 2, 3, 6$ with the four radical branches of $P(z)$, and identification of
   $U = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^4$ with Abel's radical expression
   $$(-3 + 5i) - 3i\sqrt{1 + 4i} + (4 + i)\sqrt[4]{1 + 4i} + (-2 + i)\sqrt[4]{(1 + 4i)^3}.$$
2. Conjugation symmetry $\varphi_{\mathbb{C}}(\omega / (1 - 4i)) =
   \overline{\varphi_{\mathbb{C}}(\omega / (1 + 4i))}$, the Fagnano--Abel addition identity for
   $\varphi(2\omega/17)$ (equation (1)), and the real square-root formula
   $$\varphi\left(\frac{2\omega}{17}\right) =
   \frac{2\mathrm{Re}\left(\sqrt{W - m\overline{W}}\right)}{1 + m}$$
   with $W = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^2$ and $m = \|U\|$.

## Main declarations

* `Papers.arxiv_2410_14349.lemniscateDivisionU`,
  `Papers.arxiv_2410_14349.lemniscateDivisionW`,
  `Papers.arxiv_2410_14349.abelPolyP_lemniscateSin_div_one_add_four_I_pow_four_of_not_dvd`,
  `Papers.arxiv_2410_14349.abelPolyP_lemniscateSin_div_one_add_four_I_pow_four_nat`,
  `Papers.arxiv_2410_14349.abelPolyP_lemniscateSin_div_one_add_four_I_pow_four`,
  `Papers.arxiv_2410_14349.abelPolyP_lemniscateDivisionU`,
  `Papers.arxiv_2410_14349.oneAddFourIFourthRoot`,
  `Papers.arxiv_2410_14349.uRadicalFormula`,
  `Papers.arxiv_2410_14349.abelPolyP_uRadicalFormula`,
  `Papers.arxiv_2410_14349.lemniscateDivisionU_eq_uRadicalFormula`,
  `Papers.arxiv_2410_14349.abelPolyP_four_roots_pairwise_ne`,
  `Papers.arxiv_2410_14349.abelPolyP_eq_prod_lemniscateSin`,
  `Papers.arxiv_2410_14349.abelPolyP_root_iff_exists_gaussianInt`:
  all roots of $P(z)$ for $[k] \in (\mathbb{Z}[i]/(1+4i)\mathbb{Z}[i])^\times$ and Abel's
  radical expression for $U = \varphi_{\mathbb{C}}(\omega/(1+4i))^4$.
* `Papers.arxiv_2410_14349.complexLemniscateSin_omega_div_one_sub_four_I`,
  `Papers.arxiv_2410_14349.lemniscateSin_two_omega_div_seventeen_eq_fagnano`,
  `Papers.arxiv_2410_14349.lemniscateSin_two_omega_div_seventeen_eq_re_sqrt`:
  Fagnano--Abel identity and real square-root formula for $\varphi(2\omega/17)$.

## Source correspondence

* Section 3.1 (lines 691--718) and Section 3.2 (lines 829--835) of
  `Arxiv_main_lemniscate.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_14349

open Real Set MeasureTheory TauCeti.Real

/-! ### Division points, radical formula, and $\varphi(2\omega/17)$ -/

/-- The division value $U = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^4$ (paper line 829). -/
@[expose] noncomputable def lemniscateDivisionU : ℂ :=
  complexLemniscateSin ((lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4

/-- Definitional unfolding of `lemniscateDivisionU`. -/
lemma lemniscateDivisionU_def :
    lemniscateDivisionU =
      complexLemniscateSin ((lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4 :=
  rfl

/-- The division value $W = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^2$ (paper line 830). -/
@[expose] noncomputable def lemniscateDivisionW : ℂ :=
  complexLemniscateSin ((lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 2

/-- Definitional unfolding of `lemniscateDivisionW`. -/
lemma lemniscateDivisionW_def :
    lemniscateDivisionW =
      complexLemniscateSin ((lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 2 :=
  rfl

private lemma complexLemniscateSin_den_pos_of_abs_lt_one {z : ℂ} (hx : |lemniscateSin z.re| < 1) :
    0 < 1 - lemniscateSin z.re ^ 2 * lemniscateSin z.im ^ 2 := by
  have hx2 : lemniscateSin z.re ^ 2 < 1 := by
    have : |lemniscateSin z.re| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hx (abs_nonneg _) (by norm_num)
    rwa [sq_abs, one_pow] at this
  have hy2 : lemniscateSin z.im ^ 2 ≤ 1 := lemniscateSin_sq_le_one z.im
  nlinarith only [hx2, hy2, sq_nonneg (lemniscateSin z.re), sq_nonneg (lemniscateSin z.im)]

private lemma complexLemniscateSin_den_ne_zero_of_abs_lt_one {z : ℂ}
    (hx : |lemniscateSin z.re| < 1) :
    1 - ((lemniscateSin z.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin z.im : ℝ) : ℂ) ^ 2 ≠ 0 := by
  exact_mod_cast (complexLemniscateSin_den_pos_of_abs_lt_one hx).ne'

private lemma complexLemniscateSin_petalLength_sub (z : ℂ) :
    complexLemniscateSin ((lemniscatePetalLength : ℂ) - z) = complexLemniscateSin z := by
  have hsin : lemniscateSin (lemniscatePetalLength - z.re) = lemniscateSin z.re := by
    have h := lemniscateSin_antiperiodic (-z.re)
    rw [neg_add_eq_sub] at h
    rw [h, lemniscateSin_neg, neg_neg]
  have hderiv : lemniscateSinDeriv (lemniscatePetalLength - z.re) = -lemniscateSinDeriv z.re := by
    have h := lemniscateSinDeriv_antiperiodic (-z.re)
    rw [neg_add_eq_sub] at h
    rw [h, lemniscateSinDeriv_neg]
  simp only [complexLemniscateSin_def, Complex.sub_re, Complex.ofReal_re,
    Complex.sub_im, Complex.ofReal_im, zero_sub, hsin, hderiv,
    lemniscateSin_neg, lemniscateSinDeriv_neg, Complex.ofReal_neg,
    neg_mul, mul_neg, neg_neg, neg_sq]

private lemma div_one_add_four_I_re_im (k : ℕ) :
    ((k : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)).re =
      (k : ℝ) * lemniscatePetalLength / 17 ∧
    ((k : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)).im =
      -(4 * (k : ℝ) * lemniscatePetalLength / 17) := by
  have h : (k : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I) =
      (((k : ℝ) * lemniscatePetalLength / 17 : ℝ) : ℂ) +
        ((-(4 * (k : ℝ) * lemniscatePetalLength / 17) : ℝ) : ℂ) * Complex.I := by
    push_cast
    have hne : (1 + 4 * Complex.I : ℂ) ≠ 0 := by
      intro h0; have := congr_arg Complex.re h0; simp at this
    field_simp [hne]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [h]
  constructor <;> simp

private lemma gaussianPi17_dvd_iff (k : GaussianInt) :
    gaussianPi17 ∣ k ↔ (17 : ℤ) ∣ k.re + 4 * k.im := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q.re, ?_⟩
    rw [gaussianPi17_def, Zsqrtd.re_mul, Zsqrtd.im_mul]
    simp; ring
  · rintro ⟨c, hc⟩
    refine ⟨⟨c, k.im - 4 * c⟩, ?_⟩
    rw [gaussianPi17_def]
    ext <;> simp; omega

private lemma seventeen_dvd_im_mul_iff (k : GaussianInt) :
    (17 : ℤ) ∣ k.im - 4 * k.re ↔ (17 : ℤ) ∣ k.re + 4 * k.im := by
  constructor
  · rintro ⟨c, hc⟩; refine ⟨k.re + 4 * c, ?_⟩; linarith
  · rintro ⟨c, hc⟩; refine ⟨k.im - 4 * c, ?_⟩; linarith

private lemma div_one_add_four_I_gaussian_re_im (k : GaussianInt) :
    ((k : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)).re =
      ((k.re + 4 * k.im : ℤ) : ℝ) * lemniscatePetalLength / 17 ∧
    ((k : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)).im =
      ((k.im - 4 * k.re : ℤ) : ℝ) * lemniscatePetalLength / 17 := by
  have h : (k : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I) =
      ((((k.re + 4 * k.im : ℤ) : ℝ) * lemniscatePetalLength / 17 : ℝ) : ℂ) +
        ((((k.im - 4 * k.re : ℤ) : ℝ) * lemniscatePetalLength / 17 : ℝ) : ℂ) * Complex.I := by
    rw [GaussianInt.toComplex_def]
    push_cast
    have hne : (1 + 4 * Complex.I : ℂ) ≠ 0 := by
      intro h0; have := congr_arg Complex.re h0; simp at this
    rw [div_eq_iff hne]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [h]
  constructor <;> simp

private lemma abs_lemniscateSin_add_int_mul_petalLength (x : ℝ) (q : ℤ) :
    |lemniscateSin (x + (q : ℝ) * lemniscatePetalLength)| = |lemniscateSin x| := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    have hstep : x + (((q : ℤ) + 1 : ℤ) : ℝ) * lemniscatePetalLength =
        (x + ((q : ℤ) : ℝ) * lemniscatePetalLength) + lemniscatePetalLength := by
      simp only [Int.cast_add, Int.cast_one]; ring
    rw [hstep, lemniscateSin_antiperiodic, abs_neg, ih]
  | pred q ih =>
    have hstep : (x + ((-((q : ℤ)) - 1 : ℤ) : ℝ) * lemniscatePetalLength) +
        lemniscatePetalLength = x + ((-((q : ℤ)) : ℤ) : ℝ) * lemniscatePetalLength := by
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]; ring
    rw [← hstep, lemniscateSin_antiperiodic, abs_neg] at ih
    exact ih

private lemma lemniscateSin_abs_lt_one_int_mul_div_seventeen (m : ℤ) :
    |lemniscateSin ((m : ℝ) * lemniscatePetalLength / 17)| < 1 := by
  set q : ℤ := (m + 8) / 17
  set r : ℤ := (m + 8) % 17 - 8
  have hm : m = 17 * q + r := by omega
  have hr_lo : (-8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : -8 ≤ r)
  have hr_hi : (r : ℝ) ≤ 8 := by exact_mod_cast (by omega : r ≤ 8)
  have harg : (m : ℝ) * lemniscatePetalLength / 17 =
      (r : ℝ) * lemniscatePetalLength / 17 + (q : ℝ) * lemniscatePetalLength := by
    have hmR : (m : ℝ) = 17 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hm
    rw [hmR]; ring
  rw [harg, abs_lemniscateSin_add_int_mul_petalLength]
  have hω := lemniscatePetalLength_pos
  exact lemniscateSin_abs_lt_one_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩

private lemma lemniscateSin_ne_zero_int_mul_div_seventeen {m : ℤ} (hm : ¬ (17 : ℤ) ∣ m) :
    lemniscateSin ((m : ℝ) * lemniscatePetalLength / 17) ≠ 0 := by
  set q : ℤ := (m + 8) / 17
  set r : ℤ := (m + 8) % 17 - 8
  have hm_eq : m = 17 * q + r := by omega
  have hr_ne : r ≠ 0 := by
    intro hr0
    apply hm
    exact ⟨q, by omega⟩
  have hr_lo : (-8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : -8 ≤ r)
  have hr_hi : (r : ℝ) ≤ 8 := by exact_mod_cast (by omega : r ≤ 8)
  have harg : (m : ℝ) * lemniscatePetalLength / 17 =
      (r : ℝ) * lemniscatePetalLength / 17 + (q : ℝ) * lemniscatePetalLength := by
    have hmR : (m : ℝ) = 17 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hm_eq
    rw [hmR]; ring
  rw [← abs_ne_zero, harg, abs_lemniscateSin_add_int_mul_petalLength, abs_ne_zero]
  have hω := lemniscatePetalLength_pos
  have h0_mem : (0 : ℝ) ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith, by linarith⟩
  have hr_mem : (r : ℝ) * lemniscatePetalLength / 17 ∈
      Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by nlinarith, by nlinarith⟩
  rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos
  · have hr_negR : (r : ℝ) < 0 := by exact_mod_cast hr_neg
    have hlt := strictMonoOn_lemniscateSin hr_mem h0_mem (by nlinarith)
    rw [lemniscateSin_zero] at hlt
    exact hlt.ne
  · have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    have hlt := strictMonoOn_lemniscateSin h0_mem hr_mem (by nlinarith)
    rw [lemniscateSin_zero] at hlt
    exact hlt.ne'

private lemma complexLemniscateSin_neg (z : ℂ) :
    complexLemniscateSin (-z) = -complexLemniscateSin z := by
  simp only [complexLemniscateSin_def, Complex.neg_re, Complex.neg_im, lemniscateSin_neg,
    lemniscateSinDeriv_neg, Complex.ofReal_neg, neg_mul, mul_neg, neg_sq]
  ring

private lemma gaussian_mul_petalLength_decomp (q : GaussianInt) :
    (∃ m n : ℤ,
      (q : ℂ) * (lemniscatePetalLength : ℂ) =
        (m : ℂ) * ((1 + Complex.I) * (lemniscatePetalLength : ℂ)) +
          (n : ℂ) * ((1 - Complex.I) * (lemniscatePetalLength : ℂ))) ∨
    (∃ m n : ℤ,
      (q : ℂ) * (lemniscatePetalLength : ℂ) =
        (lemniscatePetalLength : ℂ) +
          (m : ℂ) * ((1 + Complex.I) * (lemniscatePetalLength : ℂ)) +
          (n : ℂ) * ((1 - Complex.I) * (lemniscatePetalLength : ℂ))) := by
  rcases Int.even_or_odd (q.re + q.im) with ⟨c, hc⟩ | ⟨c, hc⟩
  · left
    refine ⟨c, q.re - c, ?_⟩
    have hre : ((c + (q.re - c) : ℤ) : ℂ) = (q.re : ℂ) :=
      by exact_mod_cast (by omega : c + (q.re - c) = q.re)
    have him : ((c - (q.re - c) : ℤ) : ℂ) = (q.im : ℂ) :=
      by exact_mod_cast (by omega : c - (q.re - c) = q.im)
    rw [GaussianInt.toComplex_def]
    calc ((q.re : ℂ) + (q.im : ℂ) * Complex.I) * (lemniscatePetalLength : ℂ)
        = (((c + (q.re - c) : ℤ) : ℂ) + ((c - (q.re - c) : ℤ) : ℂ) * Complex.I) *
            (lemniscatePetalLength : ℂ) := by rw [hre, him]
      _ = _ := by push_cast; ring
  · right
    refine ⟨c, q.re - 1 - c, ?_⟩
    have hre : ((1 + c + (q.re - 1 - c) : ℤ) : ℂ) = (q.re : ℂ) := by
      exact_mod_cast (by omega : 1 + c + (q.re - 1 - c) = q.re)
    have him : ((c - (q.re - 1 - c) : ℤ) : ℂ) = (q.im : ℂ) := by
      exact_mod_cast (by omega : c - (q.re - 1 - c) = q.im)
    rw [GaussianInt.toComplex_def]
    calc ((q.re : ℂ) + (q.im : ℂ) * Complex.I) * (lemniscatePetalLength : ℂ)
        = (((1 + c + (q.re - 1 - c) : ℤ) : ℂ) +
            ((c - (q.re - 1 - c) : ℤ) : ℂ) * Complex.I) * (lemniscatePetalLength : ℂ) := by
          rw [hre, him]
      _ = _ := by push_cast; ring

private lemma complexLemniscateSin_gaussian_mul_petalLength (q : GaussianInt) :
    complexLemniscateSin ((q : ℂ) * (lemniscatePetalLength : ℂ)) = 0 := by
  rcases gaussian_mul_petalLength_decomp q with ⟨m, n, h⟩ | ⟨m, n, h⟩
  · have hz : (q : ℂ) * (lemniscatePetalLength : ℂ) =
        0 + (m : ℂ) * ((1 + Complex.I) * (lemniscatePetalLength : ℂ)) +
          (n : ℂ) * ((1 - Complex.I) * (lemniscatePetalLength : ℂ)) := by
      linear_combination h
    rw [hz, complexLemniscateSin_add_lattice]
    simp [complexLemniscateSin_def]
  · rw [h, complexLemniscateSin_add_lattice, complexLemniscateSin_ofReal, lemniscateSin_petalLength,
      Complex.ofReal_zero]

private lemma complexLemniscateSin_gaussian_mul_petalLength_sub_sq (q : GaussianInt) (z : ℂ) :
    complexLemniscateSin ((q : ℂ) * (lemniscatePetalLength : ℂ) - z) ^ 2 =
      complexLemniscateSin z ^ 2 := by
  rcases gaussian_mul_petalLength_decomp q with ⟨m, n, h⟩ | ⟨m, n, h⟩
  · have hsub : (q : ℂ) * (lemniscatePetalLength : ℂ) - z =
        (-z) + (m : ℂ) * ((1 + Complex.I) * (lemniscatePetalLength : ℂ)) +
          (n : ℂ) * ((1 - Complex.I) * (lemniscatePetalLength : ℂ)) := by
      linear_combination h
    rw [hsub, complexLemniscateSin_add_lattice, complexLemniscateSin_neg, neg_sq]
  · have hsub : (q : ℂ) * (lemniscatePetalLength : ℂ) - z =
        ((lemniscatePetalLength : ℂ) - z) +
          (m : ℂ) * ((1 + Complex.I) * (lemniscatePetalLength : ℂ)) +
          (n : ℂ) * ((1 - Complex.I) * (lemniscatePetalLength : ℂ)) := by
      linear_combination h
    rw [hsub, complexLemniscateSin_add_lattice, complexLemniscateSin_petalLength_sub]

/-- For every unit residue class $[k] \in (\mathbb{Z}[i] / (1 + 4i)\mathbb{Z}[i])^{\times}$
(equivalently $(1 + 4i) \nmid k$ in $\mathbb{Z}[i]$), $\varphi_{\mathbb{C}}(k\omega / (1 + 4i))^4$
is a root of Abel's polynomial $P(z)$ (paper line 715). -/
theorem abelPolyP_lemniscateSin_div_one_add_four_I_pow_four_of_not_dvd (k : GaussianInt)
    (hk : ¬ gaussianPi17 ∣ k) :
    abelPolyP (complexLemniscateSin
      ((k : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4) = 0 := by
  set zk : ℂ := (k : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)
  obtain ⟨hre1, him1⟩ := div_one_add_four_I_gaussian_re_im k
  set m : ℤ := k.re + 4 * k.im
  set n : ℤ := k.im - 4 * k.re
  have hm_ndvd : ¬ (17 : ℤ) ∣ m := fun h ↦ hk ((gaussianPi17_dvd_iff k).mpr h)
  have hn_ndvd : ¬ (17 : ℤ) ∣ n := fun h ↦ hm_ndvd ((seventeen_dvd_im_mul_iff k).mp h)
  have hd1 := complexLemniscateSin_den_ne_zero_of_abs_lt_one (by
    rw [hre1]; exact lemniscateSin_abs_lt_one_int_mul_div_seventeen m)
  have hd2 := complexLemniscateSin_den_ne_zero_of_abs_lt_one (by
    have hre2 : (2 * zk).re = ((2 * m : ℤ) : ℝ) * lemniscatePetalLength / 17 := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      rw [hre1]; push_cast; ring
    rw [hre2]; exact lemniscateSin_abs_lt_one_int_mul_div_seventeen (2 * m))
  have hd4 := complexLemniscateSin_den_ne_zero_of_abs_lt_one (by
    have hre4 : (4 * zk).re = ((4 * m : ℤ) : ℝ) * lemniscatePetalLength / 17 := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      rw [hre1]; push_cast; ring
    rw [hre4]; exact lemniscateSin_abs_lt_one_int_mul_div_seventeen (4 * m))
  have h14_zk : (1 + 4 * Complex.I) * zk = (k : ℂ) * (lemniscatePetalLength : ℂ) := by
    dsimp [zk]
    exact mul_div_cancel₀ _ (by intro h0; have := congr_arg Complex.re h0; simp at this)
  have hre_kω :
      ((k : ℂ) * (lemniscatePetalLength : ℂ)).re = (k.re : ℝ) * lemniscatePetalLength := by
    rw [GaussianInt.toComplex_def]
    simp
  have hd5 := complexLemniscateSin_den_ne_zero_of_abs_lt_one (z := (1 + 4 * Complex.I) * zk) (by
    have hre5 : ((1 + 4 * Complex.I) * zk).re =
        ((17 * k.re : ℤ) : ℝ) * lemniscatePetalLength / 17 := by
      rw [h14_zk, hre_kω]; push_cast; ring
    rw [hre5]
    exact lemniscateSin_abs_lt_one_int_mul_div_seventeen (17 * k.re))
  have h1s4 := one_add_complexLemniscateSin_pow_four_ne_zero hd1 hd2
  have h4_rel : complexLemniscateSin (4 * zk) ^ 2 = -(complexLemniscateSin zk ^ 2) := by
    have hphi := congr_arg (fun w ↦ complexLemniscateSin w ^ 2)
      (show Complex.I * (4 * zk) = (k : ℂ) * (lemniscatePetalLength : ℂ) - zk by
        linear_combination h14_zk)
    rw [complexLemniscateSin_I_mul,
      complexLemniscateSin_gaussian_mul_petalLength_sub_sq] at hphi
    calc complexLemniscateSin (4 * zk) ^ 2
        = -(-1 * complexLemniscateSin (4 * zk) ^ 2) := by ring
      _ = -(Complex.I ^ 2 * complexLemniscateSin (4 * zk) ^ 2) := by rw [Complex.I_sq]
      _ = -(Complex.I * complexLemniscateSin (4 * zk)) ^ 2 := by ring
      _ = -(complexLemniscateSin zk ^ 2) := by rw [hphi]
  set s : ℂ := complexLemniscateSin zk
  set sp : ℂ := complexLemniscateSinDeriv zk
  set t : ℂ := s ^ 4
  set D4 : ℂ := 1 + 20 * t - 26 * t ^ 2 + 20 * t ^ 3 + t ^ 4
  set R : ℂ := starRingEnd ℂ (abelPolyQ (starRingEnd ℂ t))
  have hsp2 : sp ^ 2 = 1 - t := complexLemniscateSinDeriv_sq zk hd1
  have h4z : (4 : ℂ) * zk = 2 * (2 * zk) := by ring
  have hd4' : 1 - ((lemniscateSin (2 * (2 * zk)).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (2 * (2 * zk)).im : ℝ) : ℂ) ^ 2 ≠ 0 := by rwa [← h4z]
  have h1s2_4 := one_add_complexLemniscateSin_pow_four_ne_zero hd2 hd4'
  have hD4_ne : D4 ≠ 0 := by
    rw [complexLemniscateSin_two_mul zk hd1 hd2] at h1s2_4
    change 1 + (2 * s * sp / (1 + t)) ^ 4 ≠ 0 at h1s2_4
    intro h0
    apply h1s2_4
    field_simp [h1s4]
    have hsp4 : sp ^ 4 = (1 - t) ^ 2 := by linear_combination (sp ^ 2 + 1 - t) * hsp2
    have h24 : 2 ^ 4 * s ^ 4 * sp ^ 4 = 16 * t * sp ^ 4 := by dsimp [t]; ring
    have hD4_id : (1 + t) ^ 4 + 16 * t * sp ^ 4 = D4 := by dsimp [D4]; rw [hsp4]; ring
    rw [h24, hD4_id, h0]
    ring
  have hQR_ne : abelPolyQ t * R ≠ 0 := by
    have h1_sub : 1 - s ^ 2 * complexLemniscateSin (4 * zk) ^ 2 = 1 + t := by
      rw [h4_rel]; dsimp [t]; ring
    rw [complexLemniscateSin_four_mul zk hd1 hd2 hd4] at h1_sub
    change 1 - s ^ 2 * (4 * s * sp * (1 + t) * (1 - 6 * t + t ^ 2) / D4) ^ 2 = 1 + t at h1_sub
    intro h0
    apply h1s4
    rw [← h1_sub]
    field_simp [pow_ne_zero 2 hD4_ne]
    have hR_eq : R = (1 - 4 * Complex.I) * t ^ 4 - (20 - 12 * Complex.I) * t ^ 3 -
        (10 + 28 * Complex.I) * t ^ 2 + (12 + 20 * Complex.I) * t + 1 := by
      dsimp [R]
      rw [abelPolyQ_def]
      simp only [map_add, map_sub, map_mul, map_pow, map_one, Complex.conj_I, Complex.conj_ofNat,
        starRingEnd_self_apply]
      ring
    have hid : D4 ^ 2 - s ^ 4 * 4 ^ 2 * sp ^ 2 * (1 + t) ^ 2 * (1 - t * 6 + t ^ 2) ^ 2 =
        abelPolyQ t * R := by
      rw [hR_eq, abelPolyQ_def]
      dsimp [D4]
      have hsq : s ^ 4 * 4 ^ 2 * sp ^ 2 * (1 + t) ^ 2 * (1 - t * 6 + t ^ 2) ^ 2 =
          16 * t * sp ^ 2 * (1 + t) ^ 2 * (1 - 6 * t + t ^ 2) ^ 2 := by dsimp [t]; ring
      rw [hsq, hsp2]
      linear_combination (400 * t ^ 2 - 1120 * t ^ 3 + 1264 * t ^ 4 - 832 * t ^ 5 +
        368 * t ^ 6 - 96 * t ^ 7 + 16 * t ^ 8) * Complex.I_sq
    rw [hid, h0]
    ring
  have habel := complexLemniscateSin_one_add_four_I_mul zk hd1 hd2 hd4 hd5
    (mul_ne_zero_iff.mp hQR_ne).1 (mul_ne_zero_iff.mp hQR_ne).2
  rw [h14_zk, complexLemniscateSin_gaussian_mul_petalLength] at habel
  have hnum0 : s * abelPolyP t = 0 :=
    (div_eq_zero_iff.mp habel.symm).resolve_right (mul_ne_zero_iff.mp hQR_ne).1
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hnum_s :
        (((lemniscateSin zk.re * lemniscateSinDeriv zk.im : ℝ) : ℂ) +
          Complex.I * ((lemniscateSin zk.im * lemniscateSinDeriv zk.re : ℝ) : ℂ)) = 0 :=
      (div_eq_zero_iff.mp hs0).resolve_right hd1
    have him_prod : lemniscateSin zk.im * lemniscateSinDeriv zk.re = 0 := by
      have := congr_arg Complex.im hnum_s
      simpa using this
    have hre_abs : |lemniscateSin zk.re| < 1 := by
      rw [hre1]; exact lemniscateSin_abs_lt_one_int_mul_div_seventeen m
    have hderiv_ne : lemniscateSinDeriv zk.re ≠ 0 := by
      have h4 : lemniscateSin zk.re ^ 4 < 1 := by
        have h2 : lemniscateSin zk.re ^ 2 < 1 := by
          have : |lemniscateSin zk.re| ^ 2 < 1 ^ 2 :=
            pow_lt_pow_left₀ hre_abs (abs_nonneg _) (by norm_num)
          rwa [sq_abs, one_pow] at this
        nlinarith [sq_nonneg (lemniscateSin zk.re)]
      have hsq := lemniscateSinDeriv_sq zk.re
      intro hd0
      rw [hd0] at hsq
      linarith
    have hsin_im_ne : lemniscateSin zk.im ≠ 0 := by
      rw [him1]
      exact lemniscateSin_ne_zero_int_mul_div_seventeen hn_ndvd
    exact mul_ne_zero hsin_im_ne hderiv_ne him_prod
  exact (mul_eq_zero.mp hnum0).resolve_left hs_ne

/-- For any natural number $k$ not divisible by $17$, $\varphi_{\mathbb{C}}(k\omega / (1 + 4i))^4$
is a root of Abel's polynomial $P(z)$ (paper line 715). -/
theorem abelPolyP_lemniscateSin_div_one_add_four_I_pow_four_nat (k : ℕ) (hk : ¬ 17 ∣ k) :
    abelPolyP (complexLemniscateSin
      ((k : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4) = 0 := by
  have hk' : ¬ gaussianPi17 ∣ (k : GaussianInt) := by
    rw [gaussianPi17_dvd_iff]
    intro h
    apply hk
    have hre : ((k : GaussianInt) : GaussianInt).re = k := by simp
    have him : ((k : GaussianInt) : GaussianInt).im = 0 := by simp
    rw [hre, him, mul_zero, add_zero] at h
    exact Int.natCast_dvd_natCast.mp h
  simpa using abelPolyP_lemniscateSin_div_one_add_four_I_pow_four_of_not_dvd (k : GaussianInt) hk'

/-- For $1 \le k \le 4$, $\varphi_{\mathbb{C}}(k\omega / (1 + 4i))^4$ is a root of Abel's
polynomial $P(z)$ (paper line 715). -/
theorem abelPolyP_lemniscateSin_div_one_add_four_I_pow_four (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    abelPolyP (complexLemniscateSin
      ((k : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4) = 0 :=
  abelPolyP_lemniscateSin_div_one_add_four_I_pow_four_nat k (fun ⟨m, hm⟩ ↦ by omega)

/-- $U = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^4$ is a root of $P(z)$ (paper line 712). -/
theorem abelPolyP_lemniscateDivisionU : abelPolyP lemniscateDivisionU = 0 := by
  simpa [lemniscateDivisionU] using
    abelPolyP_lemniscateSin_div_one_add_four_I_pow_four 1 le_rfl (by norm_num)

/-- Principal fourth root $\sqrt[4]{1 + 4i} = \exp(\frac{1}{4}\log(1 + 4i))$. -/
@[expose] noncomputable def oneAddFourIFourthRoot : ℂ :=
  Complex.exp (Complex.log (1 + 4 * Complex.I) / 4)

/-- Definitional unfolding of `oneAddFourIFourthRoot`. -/
lemma oneAddFourIFourthRoot_def :
    oneAddFourIFourthRoot = Complex.exp (Complex.log (1 + 4 * Complex.I) / 4) :=
  rfl

/-- Abel's radical expression $(-3 + 5i) - 3i\sqrt{1 + 4i} + (4 + i)\sqrt[4]{1 + 4i} +
(-2 + i)\sqrt[4]{(1 + 4i)^3}$ for $U = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^4$
(paper line 717). -/
@[expose] noncomputable def uRadicalFormula : ℂ :=
  (-3 + 5 * Complex.I) - 3 * Complex.I * oneAddFourIFourthRoot ^ 2 +
    (4 + Complex.I) * oneAddFourIFourthRoot + (-2 + Complex.I) * oneAddFourIFourthRoot ^ 3

/-- Definitional unfolding of `uRadicalFormula`. -/
lemma uRadicalFormula_def :
    uRadicalFormula =
      (-3 + 5 * Complex.I) - 3 * Complex.I * oneAddFourIFourthRoot ^ 2 +
        (4 + Complex.I) * oneAddFourIFourthRoot + (-2 + Complex.I) * oneAddFourIFourthRoot ^ 3 :=
  rfl

private lemma oneAddFourIFourthRoot_pow_four : oneAddFourIFourthRoot ^ 4 = 1 + 4 * Complex.I := by
  rw [oneAddFourIFourthRoot, ← Complex.exp_nat_mul,
    show (4 : ℕ) * (Complex.log (1 + 4 * Complex.I) / 4) = Complex.log (1 + 4 * Complex.I) by
      push_cast; ring,
    Complex.exp_log (by intro h0; have := congr_arg Complex.re h0; simp at this)]

private noncomputable def abelRadicalBranch (w : ℂ) : ℂ :=
  (-3 + 5 * Complex.I) - 3 * Complex.I * w ^ 2 + (4 + Complex.I) * w + (-2 + Complex.I) * w ^ 3

private lemma abelPolyP_eq_prod_branches (z : ℂ) :
    abelPolyP z =
      (z - abelRadicalBranch oneAddFourIFourthRoot) *
        (z - abelRadicalBranch (Complex.I * oneAddFourIFourthRoot)) *
        (z - abelRadicalBranch (-oneAddFourIFourthRoot)) *
        (z - abelRadicalBranch (-Complex.I * oneAddFourIFourthRoot)) := by
  set w := oneAddFourIFourthRoot
  have hw4 : w ^ 4 = 1 + 4 * Complex.I := oneAddFourIFourthRoot_pow_four
  have hw6 : w ^ 6 = (1 + 4 * Complex.I) * w ^ 2 := by linear_combination w ^ 2 * hw4
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  have hI5 : Complex.I ^ 5 = Complex.I := by linear_combination Complex.I * hI4
  have hI6 : Complex.I ^ 6 = -1 := by linear_combination Complex.I ^ 2 * hI4 + Complex.I_sq
  have hI7 : Complex.I ^ 7 = -Complex.I := by linear_combination Complex.I ^ 3 * hI4 + hI3
  have hI8 : Complex.I ^ 8 = 1 := by linear_combination (Complex.I ^ 4 + 1) * hI4
  have hI9 : Complex.I ^ 9 = Complex.I := by linear_combination Complex.I * hI8
  have hq1 : (z - abelRadicalBranch w) * (z - abelRadicalBranch (-w)) =
      z ^ 2 + (6 - 10 * Complex.I + 6 * Complex.I * w ^ 2) * z +
        ((9 + 2 * Complex.I) + (-4 + 2 * Complex.I) * w ^ 2) := by
    unfold abelRadicalBranch
    ring_nf
    rw [hw6, hw4]
    ring_nf
    rw [hI3, Complex.I_sq]
    ring
  have hq2 : (z - abelRadicalBranch (Complex.I * w)) * (z - abelRadicalBranch (-Complex.I * w)) =
      z ^ 2 + (6 - 10 * Complex.I - 6 * Complex.I * w ^ 2) * z +
        ((9 + 2 * Complex.I) + (4 - 2 * Complex.I) * w ^ 2) := by
    unfold abelRadicalBranch
    ring_nf
    rw [hw6, hw4]
    ring_nf
    rw [hI9, hI8, hI7, hI6, hI5, hI4, hI3, Complex.I_sq]
    ring
  have hreord : (z - abelRadicalBranch w) * (z - abelRadicalBranch (Complex.I * w)) *
      (z - abelRadicalBranch (-w)) * (z - abelRadicalBranch (-Complex.I * w)) =
      ((z - abelRadicalBranch w) * (z - abelRadicalBranch (-w))) *
      ((z - abelRadicalBranch (Complex.I * w)) * (z - abelRadicalBranch (-Complex.I * w))) := by
    ring
  rw [hreord, hq1, hq2, abelPolyP_def]
  ring_nf
  rw [hw4]
  ring_nf
  rw [hI3, Complex.I_sq]
  ring

/-- Abel's radical expression `uRadicalFormula` is a root of $P(z)$. -/
theorem abelPolyP_uRadicalFormula : abelPolyP uRadicalFormula = 0 := by
  rw [abelPolyP_eq_prod_branches]
  unfold uRadicalFormula abelRadicalBranch
  ring

private lemma lemniscatePetalLength_bounds :
    (2 : ℝ) ≤ lemniscatePetalLength ∧ lemniscatePetalLength ≤ 33 / 10 := by
  rw [lemniscatePetalLength_def, lemniscateConstant_eq_pi_div_agm]
  have hM_pos : (0 : ℝ) < NNReal.agm 1 (NNReal.sqrt 2) :=
    NNReal.coe_pos.mpr (NNReal.agm_pos zero_lt_one (NNReal.sqrt_pos.mpr zero_lt_two))
  have h1_le_s2 : (1 : NNReal) ≤ NNReal.sqrt 2 := by
    rw [← NNReal.sqrt_one]
    exact NNReal.sqrt_le_sqrt.mpr one_le_two
  have hM_ge1 : (1 : ℝ) ≤ NNReal.agm 1 (NNReal.sqrt 2) := by
    have hmin : min (1 : NNReal) (NNReal.sqrt 2) ≤ NNReal.agm 1 (NNReal.sqrt 2) :=
      NNReal.min_le_agm
    rw [min_eq_left h1_le_s2] at hmin
    exact_mod_cast hmin
  have hs2_le : (NNReal.sqrt 2 : ℝ) ≤ 3 / 2 := by
    have h : NNReal.sqrt 2 ≤ (3 / 2 : NNReal) := by
      have hsq : NNReal.sqrt 2 ^ 2 ≤ (3 / 2 : NNReal) ^ 2 := by
        rw [NNReal.sq_sqrt]
        exact_mod_cast (by norm_num : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2)
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
    exact h
  have hM_le_s2 : (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) ≤ 3 / 2 := by
    have hmax : NNReal.agm 1 (NNReal.sqrt 2) ≤ max (1 : NNReal) (NNReal.sqrt 2) :=
      NNReal.agm_le_max
    rw [max_eq_right h1_le_s2] at hmax
    have hmax' : (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) ≤ (NNReal.sqrt 2 : ℝ) := hmax
    linarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hM_pos]
    nlinarith [Real.pi_gt_three]
  · rw [div_le_iff₀ hM_pos]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]

private lemma lemniscateSin_le_of_mem_Ico {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < lemniscatePetalLength / 2) : lemniscateSin t ≤ t := by
  have hmem : t ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith [lemniscatePetalLength_pos], ht1.le⟩
  have hr_nn : 0 ≤ lemniscateSin t := by
    have h0 : (0 : ℝ) ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
      ⟨by linarith [lemniscatePetalLength_pos], by linarith [lemniscatePetalLength_pos]⟩
    simpa using strictMonoOn_lemniscateSin.monotoneOn h0 hmem ht0
  have hr_lt : lemniscateSin t < 1 :=
    (abs_lt.mp (lemniscateSin_abs_lt_one_of_mem_Ioo
      ⟨by linarith [lemniscatePetalLength_pos], ht1⟩)).2
  have h1 := intervalIntegral.integral_mono_on hr_nn (intervalIntegrable_const (c := (1 : ℝ)))
    (intervalIntegrable_one_sub_pow_four_rpow.mono_set
      (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
        (by rw [uIcc_of_le zero_le_one]; exact ⟨hr_nn, hr_lt.le⟩)))
    (fun x hx ↦ by
      have hx2 : x ^ 2 < 1 := by nlinarith only [hx.1, hx.2, hr_lt]
      have hx4 : x ^ 4 < 1 := by nlinarith only [hx2, sq_nonneg x]
      have hpos : 0 < 1 - x ^ 4 := by linarith
      rw [show (-1 / 2 : ℝ) = -((1 / 2 : ℝ)) by norm_num, rpow_neg hpos.le,
        one_le_inv₀ (rpow_pos_of_pos hpos _)]
      exact rpow_le_one hpos.le (by nlinarith only [hx.1, sq_nonneg x]) (by norm_num))
  simpa [← lemniscateArcLength_def, lemniscateArcLength_lemniscateSin hmem] using h1

private lemma complex_ofReal_add_mul_I_pow_four (u v : ℝ) :
    ((u : ℂ) + (v : ℂ) * Complex.I) ^ 4 =
      (((u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4 : ℝ) : ℂ)) +
        (((4 * u * v * (u ^ 2 - v ^ 2) : ℝ) : ℂ)) * Complex.I := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  push_cast
  ring_nf
  rw [hI4, hI3, Complex.I_sq]
  ring

private lemma lemniscateDivisionU_bounds :
    lemniscateDivisionU.re < 1 ∧ 0 < lemniscateDivisionU.im ∧
      Complex.normSq lemniscateDivisionU < 2 := by
  set z₁ : ℂ := (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)
  obtain ⟨hω_lo, hω_hi⟩ := lemniscatePetalLength_bounds
  obtain ⟨hre, him⟩ := div_one_add_four_I_re_im 1
  simp only [Nat.cast_one, one_mul] at hre him
  have hx_icc : z₁.re ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith, by linarith⟩
  have hy_icc : -z₁.im ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith, by linarith⟩
  have ha_pos : 0 < lemniscateSin z₁.re := by
    simpa using strictMonoOn_lemniscateSin h0_mem hx_icc (by linarith)
  have ha_le : lemniscateSin z₁.re ≤ 1 / 5 := by
    have h1 := lemniscateSin_le_of_mem_Ico (t := z₁.re) (by linarith) (by linarith)
    linarith
  have hnb_pos : 0 < -lemniscateSin z₁.im := by
    rw [← lemniscateSin_neg]
    simpa using strictMonoOn_lemniscateSin h0_mem hy_icc (by linarith)
  have hnb_le : -lemniscateSin z₁.im ≤ 4 / 5 := by
    rw [← lemniscateSin_neg]
    have h1 := lemniscateSin_le_of_mem_Ico (t := -z₁.im) (by linarith) (by linarith)
    linarith
  have hnb_ge : 7 / 20 ≤ -lemniscateSin z₁.im := by
    rw [← lemniscateSin_neg]
    set r := lemniscateSin (-z₁.im)
    have hr_nn : 0 ≤ r := by dsimp [r]; rw [lemniscateSin_neg]; exact hnb_pos.le
    have hr_le : r ≤ 4 / 5 := by dsimp [r]; rw [lemniscateSin_neg]; exact hnb_le
    have harc := lemniscateArcLength_lemniscateSin hy_icc
    change lemniscateArcLength r = -z₁.im at harc
    rw [lemniscateArcLength_def] at harc
    have h1 := intervalIntegral.integral_mono_on hr_nn
      (intervalIntegrable_one_sub_pow_four_rpow.mono_set
        (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
          (by rw [uIcc_of_le zero_le_one]; exact ⟨hr_nn, by linarith⟩)))
      (intervalIntegrable_const (c := (4 / 3 : ℝ))) (fun t ht ↦ by
        have ht2 : t ^ 2 ≤ 16 / 25 := by nlinarith only [ht.1, ht.2, hr_le]
        have ht4 : t ^ 4 ≤ 256 / 625 := by nlinarith only [ht2, sq_nonneg t]
        have hpos : 0 < 1 - t ^ 4 := by linarith
        have hge : (9 / 16 : ℝ) ≤ 1 - t ^ 4 := by linarith
        rw [show (-1 / 2 : ℝ) = -((1 / 2 : ℝ)) by norm_num, rpow_neg hpos.le,
          show (4 / 3 : ℝ) = ((3 / 4 : ℝ))⁻¹ by norm_num]
        refine inv_anti₀ (by norm_num) ?_
        calc (3 / 4 : ℝ) = ((9 / 16 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← sqrt_eq_rpow, show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
          _ ≤ (1 - t ^ 4) ^ (1 / 2 : ℝ) := rpow_le_rpow (by norm_num) hge (by norm_num))
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    linarith
  have ha2 : lemniscateSin z₁.re ^ 2 ≤ 1 / 25 := by nlinarith only [ha_pos, ha_le]
  have hb2 : lemniscateSin z₁.im ^ 2 ≤ 16 / 25 := by nlinarith only [hnb_pos, hnb_le]
  have hspx_pos : 0 < lemniscateSinDeriv z₁.re :=
    (lemniscateSinDeriv_nonneg_of_mem_Icc hx_icc).lt_of_ne' (by
      intro h0; have := lemniscateSinDeriv_sq z₁.re
      nlinarith only [h0, this, ha2, sq_nonneg (lemniscateSin z₁.re ^ 2)])
  have hspy_pos : 0 < lemniscateSinDeriv z₁.im :=
    (lemniscateSinDeriv_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩).lt_of_ne' (by
      intro h0; have := lemniscateSinDeriv_sq z₁.im
      nlinarith only [h0, this, hb2, sq_nonneg (lemniscateSin z₁.im ^ 2)])
  have hspx_bounds : 99 / 100 ≤ lemniscateSinDeriv z₁.re ∧ lemniscateSinDeriv z₁.re ≤ 1 := by
    have hsq := lemniscateSinDeriv_sq z₁.re
    refine ⟨?_, ?_⟩ <;> nlinarith only [hsq, ha2, sq_nonneg (lemniscateSin z₁.re ^ 2), hspx_pos]
  have hspy_bounds : 3 / 5 ≤ lemniscateSinDeriv z₁.im ∧ lemniscateSinDeriv z₁.im ≤ 1 := by
    have hsq := lemniscateSinDeriv_sq z₁.im
    refine ⟨?_, ?_⟩ <;> nlinarith only [hsq, hb2, sq_nonneg (lemniscateSin z₁.im ^ 2), hspy_pos]
  have hden_bounds : 97 / 100 ≤ 1 - lemniscateSin z₁.re ^ 2 * lemniscateSin z₁.im ^ 2 ∧
      1 - lemniscateSin z₁.re ^ 2 * lemniscateSin z₁.im ^ 2 ≤ 1 := by
    refine ⟨?_, ?_⟩ <;>
      nlinarith only [ha2, hb2, sq_nonneg (lemniscateSin z₁.re), sq_nonneg (lemniscateSin z₁.im)]
  set sx := lemniscateSin z₁.re
  set sy := lemniscateSin z₁.im
  set spx := lemniscateSinDeriv z₁.re
  set spy := lemniscateSinDeriv z₁.im
  set den : ℝ := 1 - sx ^ 2 * sy ^ 2
  set u := sx * spy / den
  set v := sy * spx / den
  have hu_bounds : 0 < u ∧ u < 1 / 4 := by
    dsimp [u, den, sx, spy]
    refine ⟨div_pos (mul_pos ha_pos hspy_pos) (by linarith), ?_⟩
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hv_bounds : -(9 / 10 : ℝ) < v ∧ v < -(34 / 100 : ℝ) := by
    dsimp [v, den, sy, spx]
    exact ⟨by rw [lt_div_iff₀ (by linarith)]; nlinarith,
      by rw [div_lt_iff₀ (by linarith)]; nlinarith⟩
  have hden_ne : (1 - (sx : ℂ) ^ 2 * (sy : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by linarith : den ≠ 0)
  have hdivU_val : lemniscateDivisionU = ((u : ℂ) + (v : ℂ) * Complex.I) ^ 4 := by
    have h1 : ((u : ℂ) + (v : ℂ) * Complex.I) =
        ((sx : ℂ) * (spy : ℂ) + Complex.I * ((sy : ℂ) * (spx : ℂ))) /
          (1 - (sx : ℂ) ^ 2 * (sy : ℂ) ^ 2) := by
      dsimp [u, v, den]
      push_cast
      field_simp [hden_ne]
    rw [lemniscateDivisionU, complexLemniscateSin_def, h1]
    dsimp only [sx, sy, spx, spy, z₁]
    push_cast
    rfl
  have hre_im : lemniscateDivisionU.re = u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4 ∧
      lemniscateDivisionU.im = 4 * u * v * (u ^ 2 - v ^ 2) := by
    rw [hdivU_val, complex_ofReal_add_mul_I_pow_four]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im]
    simp
  have hnsq : Complex.normSq lemniscateDivisionU = (u ^ 2 + v ^ 2) ^ 4 := by
    rw [Complex.normSq_apply, hre_im.1, hre_im.2]; ring
  have hu2 : 0 < u ^ 2 ∧ u ^ 2 < 1 / 16 :=
    ⟨sq_pos_of_pos hu_bounds.1, by nlinarith only [hu_bounds.1, hu_bounds.2]⟩
  have hv2 : 1 / 10 < v ^ 2 ∧ v ^ 2 < 81 / 100 :=
    ⟨by nlinarith only [hv_bounds.2], by nlinarith only [hv_bounds.1, hv_bounds.2]⟩
  have huv : u * v < 0 := by nlinarith only [hu_bounds.1, hv_bounds.2]
  have hs2 : 0 ≤ u ^ 2 + v ^ 2 ∧ u ^ 2 + v ^ 2 < 9 / 10 :=
    ⟨by linarith [hu2.1, hv2.1], by linarith [hu2.2, hv2.2]⟩
  have hs4 : (u ^ 2 + v ^ 2) ^ 2 < 81 / 100 := by nlinarith only [hs2.1, hs2.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hre_im.1]; nlinarith only [hu2.1, hu2.2, hv2.1, hv2.2]
  · rw [hre_im.2]; nlinarith only [huv, hu2.2, hv2.1]
  · rw [hnsq]; nlinarith only [hs4]

private lemma fourth_root_coords_aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hre4 : x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4 = 1) (him4 : 4 * x * y * (x ^ 2 - y ^ 2) = 4) :
    (1347 / 1000 : ℝ) < x ∧ x < 1348 / 1000 ∧ (462 / 1000 : ℝ) < y ∧ y < 465 / 1000 := by
  have hpd : (2 * x * y) * (x ^ 2 - y ^ 2) = 2 := by linarith
  have hxy2 : 0 < 2 * x * y := by positivity
  have hd_pos : 0 < x ^ 2 - y ^ 2 := by nlinarith only [hpd, hxy2]
  have hs4 : (x ^ 2 + y ^ 2) ^ 4 = 17 := by
    calc (x ^ 2 + y ^ 2) ^ 4
        = (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4) ^ 2 + (4 * x * y * (x ^ 2 - y ^ 2)) ^ 2 := by ring
      _ = 17 := by rw [hre4, him4]; norm_num
  have hs_pos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hs2_sq : ((x ^ 2 + y ^ 2) ^ 2) ^ 2 = 17 := by linear_combination hs4
  have hs2_lo : (4123 / 1000 : ℝ) < (x ^ 2 + y ^ 2) ^ 2 := by
    nlinarith only [hs2_sq, sq_nonneg (x ^ 2 + y ^ 2)]
  have hs2_hi : (x ^ 2 + y ^ 2) ^ 2 < 4124 / 1000 := by
    nlinarith only [hs2_sq, sq_nonneg (x ^ 2 + y ^ 2)]
  have hp2_d2 : (2 * x * y) ^ 2 + (x ^ 2 - y ^ 2) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 := by ring
  have hsum_pos : 0 < 2 * x * y + (x ^ 2 - y ^ 2) := by nlinarith only [hd_pos, hx, hy]
  have hsum_sq : (2 * x * y + (x ^ 2 - y ^ 2)) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 + 4 := by
    linear_combination hp2_d2 + 2 * hpd
  have hsum_lo : (28500 / 10000 : ℝ) < 2 * x * y + (x ^ 2 - y ^ 2) := by
    nlinarith only [hsum_sq, hs2_lo, hsum_pos]
  have hsum_hi : 2 * x * y + (x ^ 2 - y ^ 2) < 28503 / 10000 := by
    nlinarith only [hsum_sq, hs2_hi, hsum_pos]
  have hdiff_sq : ((x ^ 2 - y ^ 2) - 2 * x * y) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 - 4 := by
    linear_combination hp2_d2 - 2 * hpd
  have hdiff_pos : 0 < (x ^ 2 - y ^ 2) - 2 * x * y := by
    have hprod : ((x ^ 2 - y ^ 2) - 2 * x * y) * (2 * x * y + (x ^ 2 - y ^ 2)) = 1 := by
      linear_combination hre4
    nlinarith only [hprod, hsum_pos]
  have hdiff_lo : (3507 / 10000 : ℝ) < (x ^ 2 - y ^ 2) - 2 * x * y := by
    nlinarith only [hdiff_sq, hs2_lo, hdiff_pos]
  have hdiff_hi : (x ^ 2 - y ^ 2) - 2 * x * y < 3522 / 10000 := by
    nlinarith only [hdiff_sq, hs2_hi, hdiff_pos]
  have hs_lo : (2030 / 1000 : ℝ) < x ^ 2 + y ^ 2 := by
    nlinarith only [hs2_lo, hs_pos]
  have hs_hi : x ^ 2 + y ^ 2 < 2031 / 1000 := by
    nlinarith only [hs2_hi, hs_pos]
  have hx2_lo : (1815 / 1000 : ℝ) < x ^ 2 := by linarith
  have hx2_hi : x ^ 2 < 1817 / 1000 := by linarith
  have hy2_lo : (214 / 1000 : ℝ) < y ^ 2 := by linarith
  have hy2_hi : y ^ 2 < 216 / 1000 := by linarith
  refine ⟨by nlinarith only [hx2_lo, hx], by nlinarith only [hx2_hi, hx],
    by nlinarith only [hy2_lo, hy], by nlinarith only [hy2_hi, hy]⟩

private lemma oneAddFourIFourthRoot_coords :
    (1347 / 1000 : ℝ) < oneAddFourIFourthRoot.re ∧ oneAddFourIFourthRoot.re < 1348 / 1000 ∧
      (462 / 1000 : ℝ) < oneAddFourIFourthRoot.im ∧ oneAddFourIFourthRoot.im < 465 / 1000 := by
  have hne0 : (1 + 4 * Complex.I) ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    norm_num at this
  have harg_gt : 0 < (1 + 4 * Complex.I).arg := by
    have hsin_pos : 0 < Real.sin (1 + 4 * Complex.I).arg := by
      rw [Complex.sin_arg]
      have : (1 + 4 * Complex.I).im = 4 := by simp
      rw [this]
      exact div_pos (by norm_num) (norm_pos_iff.mpr hne0)
    by_contra hle
    push Not at hle
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle
      (Complex.arg_mem_Ioc (1 + 4 * Complex.I)).1.le]
  have harg_le : (1 + 4 * Complex.I).arg ≤ Real.pi := (Complex.arg_mem_Ioc (1 + 4 * Complex.I)).2
  have him_div : (Complex.log (1 + 4 * Complex.I) / 4).im = (1 + 4 * Complex.I).arg / 4 := by
    rw [Complex.div_ofNat_im, Complex.log_im]
  have hre_pos : 0 < oneAddFourIFourthRoot.re := by
    rw [oneAddFourIFourthRoot, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    rw [him_div]
    constructor <;> linarith [Real.two_le_pi]
  have him_pos : 0 < oneAddFourIFourthRoot.im := by
    rw [oneAddFourIFourthRoot, Complex.exp_im, him_div]
    refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) ?_)
    linarith [Real.pi_pos]
  have hw4 := oneAddFourIFourthRoot_pow_four
  rw [(Complex.re_add_im oneAddFourIFourthRoot).symm,
    complex_ofReal_add_mul_I_pow_four] at hw4
  have h4re : (4 : ℂ).re = 4 := by simp
  have h4im : (4 : ℂ).im = 0 := by simp
  have hre4 : oneAddFourIFourthRoot.re ^ 4 - 6 * oneAddFourIFourthRoot.re ^ 2 *
      oneAddFourIFourthRoot.im ^ 2 + oneAddFourIFourthRoot.im ^ 4 = 1 := by
    have h := congr_arg Complex.re hw4
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_self, add_zero, Complex.one_re, h4im] at h
    exact h
  have him4 : 4 * oneAddFourIFourthRoot.re * oneAddFourIFourthRoot.im *
      (oneAddFourIFourthRoot.re ^ 2 - oneAddFourIFourthRoot.im ^ 2) = 4 := by
    have h := congr_arg Complex.im hw4
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, zero_add, Complex.one_im, h4re] at h
    exact h
  exact fourth_root_coords_aux _ _ hre_pos him_pos hre4 him4

private lemma branch_reject_aux (x y : ℝ)
    (hx_lo : 1347 / 1000 < x) (hx_hi : x < 1348 / 1000)
    (hy_lo : 462 / 1000 < y) (hy_hi : y < 465 / 1000) :
    2 ≤ (-3 - 6 * x * y - 4 * y - x + 2 * y ^ 3 - 6 * x ^ 2 * y - 3 * x * y ^ 2 + x ^ 3) ^ 2 ∧
    1 ≤ -3 + 6 * x * y - 4 * x + y + 2 * x ^ 3 - 6 * x * y ^ 2 + 3 * x ^ 2 * y - y ^ 3 ∧
    5 + 3 * x ^ 2 - 3 * y ^ 2 - 4 * x + y - 2 * x ^ 3 + 6 * x * y ^ 2 -
      3 * x ^ 2 * y + y ^ 3 ≤ 0 ∧
    1 < 5 - 3 * y ^ 2 + 3 * x ^ 2 + 4 * x - y - y ^ 3 +
      3 * x ^ 2 * y + 2 * x ^ 3 - 6 * x * y ^ 2 ∧
    0 < 5 - 3 * x ^ 2 + 3 * y ^ 2 - x - 4 * y - x ^ 3 +
      3 * x * y ^ 2 + 6 * x ^ 2 * y - 2 * y ^ 3 ∧
    (-3 - 6 * x * y - 4 * y - x + 2 * y ^ 3 - 6 * x ^ 2 * y - 3 * x * y ^ 2 + x ^ 3) ≤
      -3 / 2 := by
  have hx2_lo : (1814 / 1000 : ℝ) < x ^ 2 := by nlinarith only [hx_lo]
  have hx2_hi : x ^ 2 < 1818 / 1000 := by nlinarith only [hx_lo, hx_hi]
  have hy2_lo : (213 / 1000 : ℝ) < y ^ 2 := by nlinarith only [hy_lo]
  have hy2_hi : y ^ 2 < 217 / 1000 := by nlinarith only [hy_lo, hy_hi]
  have hxy_lo : (622 / 1000 : ℝ) < x * y := by nlinarith only [hx_lo, hy_lo]
  have hxy_hi : x * y < 627 / 1000 := by nlinarith only [hx_lo, hx_hi, hy_lo, hy_hi]
  have hx3_lo : (2443 / 1000 : ℝ) < x ^ 3 := by nlinarith only [hx_lo, hx2_lo]
  have hx3_hi : x ^ 3 < 2451 / 1000 := by nlinarith only [hx_lo, hx_hi, hx2_hi]
  have hy3_lo : (98 / 1000 : ℝ) < y ^ 3 := by nlinarith only [hy_lo, hy2_lo]
  have hy3_hi : y ^ 3 < 101 / 1000 := by nlinarith only [hy_lo, hy_hi, hy2_hi]
  have hx2y_lo : (838 / 1000 : ℝ) < x ^ 2 * y := by nlinarith only [hx2_lo, hy_lo]
  have hx2y_hi : x ^ 2 * y < 846 / 1000 := by nlinarith only [hx2_lo, hx2_hi, hy_lo, hy_hi]
  have hxy2_lo : (286 / 1000 : ℝ) < x * y ^ 2 := by nlinarith only [hx_lo, hy2_lo]
  have hxy2_hi : x * y ^ 2 < 293 / 1000 := by nlinarith only [hx_lo, hx_hi, hy2_lo, hy2_hi]
  have hle : -3 - 6 * x * y - 4 * y - x + 2 * y ^ 3 - 6 * x ^ 2 * y - 3 * x * y ^ 2 + x ^ 3 ≤
      -3 / 2 := by linarith
  exact ⟨by nlinarith only [hle], by linarith, by linarith, by linarith, by linarith, hle⟩

private lemma abelRadicalBranch_I_mul_re (w : ℂ) :
    (abelRadicalBranch (Complex.I * w)).re =
      -3 - 6 * w.re * w.im - 4 * w.im - w.re + 2 * w.im ^ 3 -
        6 * w.re ^ 2 * w.im - 3 * w.re * w.im ^ 2 + w.re ^ 3 := by
  conv_lhs => rw [(Complex.re_add_im w).symm, abelRadicalBranch]
  simp [Complex.mul_re, Complex.mul_im, sq, pow_three]; ring

private lemma abelRadicalBranch_I_mul_im (w : ℂ) :
    (abelRadicalBranch (Complex.I * w)).im =
      5 - 3 * w.im ^ 2 + 3 * w.re ^ 2 + 4 * w.re - w.im - w.im ^ 3 +
        3 * w.re ^ 2 * w.im + 2 * w.re ^ 3 - 6 * w.re * w.im ^ 2 := by
  conv_lhs => rw [(Complex.re_add_im w).symm, abelRadicalBranch]
  simp [Complex.mul_re, Complex.mul_im, sq, pow_three]; ring

private lemma abelRadicalBranch_neg_re (w : ℂ) :
    (abelRadicalBranch (-w)).re =
      -3 + 6 * w.re * w.im - 4 * w.re + w.im + 2 * w.re ^ 3 -
        6 * w.re * w.im ^ 2 + 3 * w.re ^ 2 * w.im - w.im ^ 3 := by
  conv_lhs => rw [(Complex.re_add_im w).symm, abelRadicalBranch]
  simp [Complex.mul_re, Complex.mul_im, sq, pow_three]; ring

private lemma abelRadicalBranch_neg_im (w : ℂ) :
    (abelRadicalBranch (-w)).im =
      5 - 3 * w.re ^ 2 + 3 * w.im ^ 2 - w.re - 4 * w.im - w.re ^ 3 +
        3 * w.re * w.im ^ 2 + 6 * w.re ^ 2 * w.im - 2 * w.im ^ 3 := by
  conv_lhs => rw [(Complex.re_add_im w).symm, abelRadicalBranch]
  simp [Complex.mul_re, Complex.mul_im, sq, pow_three]; ring

private lemma abelRadicalBranch_neg_I_mul_im (w : ℂ) :
    (abelRadicalBranch (-Complex.I * w)).im =
      5 + 3 * w.re ^ 2 - 3 * w.im ^ 2 - 4 * w.re + w.im - 2 * w.re ^ 3 +
        6 * w.re * w.im ^ 2 - 3 * w.re ^ 2 * w.im + w.im ^ 3 := by
  conv_lhs => rw [(Complex.re_add_im w).symm, abelRadicalBranch]
  simp [Complex.mul_re, Complex.mul_im, sq, pow_three]; ring

/-- Identification of $U = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^4$ with Abel's radical
expression `uRadicalFormula` (paper line 717). -/
theorem lemniscateDivisionU_eq_uRadicalFormula :
    lemniscateDivisionU = uRadicalFormula := by
  have hP := abelPolyP_lemniscateDivisionU
  rw [abelPolyP_eq_prod_branches] at hP
  obtain ⟨hU_re, hU_im, hU_nsq⟩ := lemniscateDivisionU_bounds
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩ := oneAddFourIFourthRoot_coords
  obtain ⟨hb2, hb3, hb4, _⟩ := branch_reject_aux _ _ hx_lo hx_hi hy_lo hy_hi
  set w := oneAddFourIFourthRoot
  rcases mul_eq_zero.mp hP with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact sub_eq_zero.mp h1
      · exfalso
        rw [sub_eq_zero.mp h2, Complex.normSq_apply, abelRadicalBranch_I_mul_re] at hU_nsq
        nlinarith [sq_nonneg (abelRadicalBranch (Complex.I * w)).im]
    · exfalso
      rw [sub_eq_zero.mp h3, abelRadicalBranch_neg_re] at hU_re
      linarith
  · exfalso
    rw [sub_eq_zero.mp h4, abelRadicalBranch_neg_I_mul_im] at hU_im
    linarith

private lemma one_add_ne_zero_of_abelPolyP_eq_zero {z : ℂ} (hz : abelPolyP z = 0) :
    1 + z ≠ 0 := by
  intro h0
  have hz1 : z = -1 := by linear_combination h0
  rw [hz1, abelPolyP_def] at hz
  have him : (((-1 : ℂ) ^ 4 + (12 - 20 * Complex.I) * (-1 : ℂ) ^ 3 -
      (10 - 28 * Complex.I) * (-1 : ℂ) ^ 2 - (20 + 12 * Complex.I) * (-1 : ℂ) +
      (1 + 4 * Complex.I)).im) = 0 := by rw [hz]; simp
  norm_num at him

private lemma dup_abelRadicalBranch_eq (t : ℂ) (ht : t ^ 4 = 1 + 4 * Complex.I) :
    16 * abelRadicalBranch t * (1 - abelRadicalBranch t) ^ 2 =
      abelRadicalBranch (-t) * (1 + abelRadicalBranch t) ^ 4 := by
  have ht5 : t ^ 5 = (1 + 4 * Complex.I) * t := by linear_combination t * ht
  have ht6 : t ^ 6 = (1 + 4 * Complex.I) * t ^ 2 := by linear_combination t ^ 2 * ht
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hom_sq : (1 - abelRadicalBranch t) ^ 2 =
      (-52 - 144 * Complex.I) + (-84 + 68 * Complex.I) * t +
        (64 + 40 * Complex.I) * t ^ 2 + (12 - 52 * Complex.I) * t ^ 3 := by
    unfold abelRadicalBranch; ring_nf; rw [ht6, ht5, ht]; ring_nf; rw [hI3, Complex.I_sq]; ring
  have hlhs : 16 * abelRadicalBranch t * (1 - abelRadicalBranch t) ^ 2 =
      (58048 + 13504 * Complex.I) + (-4288 - 41600 * Complex.I) * t +
        (-26624 + 12352 * Complex.I) * t ^ 2 + (14272 + 14848 * Complex.I) * t ^ 3 := by
    rw [hom_sq]; unfold abelRadicalBranch; ring_nf; rw [ht6, ht5, ht]
    ring_nf; rw [hI3, Complex.I_sq]; ring
  have hop_sq : (1 + abelRadicalBranch t) ^ 2 =
      (-64 - 124 * Complex.I) + (-68 + 72 * Complex.I) * t +
        (64 + 28 * Complex.I) * t ^ 2 + (4 - 48 * Complex.I) * t ^ 3 := by
    unfold abelRadicalBranch; ring_nf; rw [ht6, ht5, ht]; ring_nf; rw [hI3, Complex.I_sq]; ring
  have hop_four : (1 + abelRadicalBranch t) ^ 4 =
      (-44352 + 65280 * Complex.I) + (53440 + 14528 * Complex.I) * t +
        (-2560 - 38784 * Complex.I) * t ^ 2 + (-25152 + 10560 * Complex.I) * t ^ 3 := by
    calc (1 + abelRadicalBranch t) ^ 4 = ((1 + abelRadicalBranch t) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hop_sq]; ring_nf; rw [ht6, ht5, ht]; ring_nf; rw [hI3, Complex.I_sq]; ring
  have hrhs : abelRadicalBranch (-t) * (1 + abelRadicalBranch t) ^ 4 =
      (58048 + 13504 * Complex.I) + (-4288 - 41600 * Complex.I) * t +
        (-26624 + 12352 * Complex.I) * t ^ 2 + (14272 + 14848 * Complex.I) * t ^ 3 := by
    rw [hop_four]; unfold abelRadicalBranch; ring_nf; rw [ht6, ht5, ht]
    ring_nf; rw [hI3, Complex.I_sq]; ring
  rw [hlhs, hrhs]

private lemma complexLemniscateSin_two_mul_pow_four (z : ℂ)
    (hd1 : 1 - ((lemniscateSin z.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin z.im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hd2 : 1 - ((lemniscateSin (2 * z).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (2 * z).im : ℝ) : ℂ) ^ 2 ≠ 0) :
    complexLemniscateSin (2 * z) ^ 4 =
      16 * complexLemniscateSin z ^ 4 * (1 - complexLemniscateSin z ^ 4) ^ 2 /
        (1 + complexLemniscateSin z ^ 4) ^ 4 := by
  rw [complexLemniscateSin_two_mul z hd1 hd2]
  have hsp2 : complexLemniscateSinDeriv z ^ 2 = 1 - complexLemniscateSin z ^ 4 :=
    complexLemniscateSinDeriv_sq z hd1
  have hsp4 : complexLemniscateSinDeriv z ^ 4 = (1 - complexLemniscateSin z ^ 4) ^ 2 := by
    linear_combination (complexLemniscateSinDeriv z ^ 2 + 1 - complexLemniscateSin z ^ 4) * hsp2
  rw [div_pow, mul_pow, mul_pow, hsp4]
  ring

private lemma branch_pairwise_ne :
    abelRadicalBranch oneAddFourIFourthRoot ≠
      abelRadicalBranch (Complex.I * oneAddFourIFourthRoot) ∧
    abelRadicalBranch oneAddFourIFourthRoot ≠ abelRadicalBranch (-oneAddFourIFourthRoot) ∧
    abelRadicalBranch oneAddFourIFourthRoot ≠
      abelRadicalBranch (-Complex.I * oneAddFourIFourthRoot) ∧
    abelRadicalBranch (Complex.I * oneAddFourIFourthRoot) ≠
      abelRadicalBranch (-oneAddFourIFourthRoot) ∧
    abelRadicalBranch (Complex.I * oneAddFourIFourthRoot) ≠
      abelRadicalBranch (-Complex.I * oneAddFourIFourthRoot) ∧
    abelRadicalBranch (-oneAddFourIFourthRoot) ≠
      abelRadicalBranch (-Complex.I * oneAddFourIFourthRoot) := by
  obtain ⟨hU_re, hU_im, hU_nsq⟩ := lemniscateDivisionU_bounds
  rw [lemniscateDivisionU_eq_uRadicalFormula] at hU_re hU_im hU_nsq
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩ := oneAddFourIFourthRoot_coords
  obtain ⟨_, hb3_re, hb4_im, hb2_im, hb3_im, hb2_re⟩ :=
    branch_reject_aux _ _ hx_lo hx_hi hy_lo hy_hi
  set w := oneAddFourIFourthRoot
  set b1 := abelRadicalBranch w
  set b2 := abelRadicalBranch (Complex.I * w)
  set b3 := abelRadicalBranch (-w)
  set b4 := abelRadicalBranch (-Complex.I * w)
  have hb1_eq : b1 = uRadicalFormula := rfl
  rw [← hb1_eq] at hU_re hU_im hU_nsq
  have hb2_re' : b2.re ≤ -3 / 2 := by rw [abelRadicalBranch_I_mul_re]; exact hb2_re
  have hb2_im' : 0 < b2.im := by rw [abelRadicalBranch_I_mul_im]; linarith
  have hb3_re' : 1 ≤ b3.re := by rw [abelRadicalBranch_neg_re]; exact hb3_re
  have hb3_im' : 0 < b3.im := by rw [abelRadicalBranch_neg_im]; exact hb3_im
  have hb4_im' : b4.im ≤ 0 := by rw [abelRadicalBranch_neg_I_mul_im]; exact hb4_im
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hns : b1.re ^ 2 + b1.im ^ 2 = b2.re ^ 2 + b2.im ^ 2 := by
      simpa [sq, Complex.normSq_apply] using congr_arg Complex.normSq h
    rw [Complex.normSq_apply, ← sq, ← sq] at hU_nsq
    have : 2 ≤ b2.re ^ 2 := by nlinarith only [hb2_re']
    nlinarith only [hU_nsq, hns, this, sq_nonneg b2.im]
  · have hre := congr_arg Complex.re h; linarith
  · have him := congr_arg Complex.im h; linarith
  · have hre := congr_arg Complex.re h; linarith
  · have him := congr_arg Complex.im h; linarith
  · have him := congr_arg Complex.im h; linarith

private lemma lemniscateSin_three_div_one_add_four_I_pow_four_im_neg :
    (complexLemniscateSin ((3 : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4).im <
      0 := by
  set z₃ : ℂ := (3 : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)
  have hω := lemniscatePetalLength_pos
  obtain ⟨hre3, him3⟩ := div_one_add_four_I_re_im 3
  simp only [Nat.cast_ofNat] at hre3 him3
  have him_shift : z₃.im = 5 * lemniscatePetalLength / 17 - lemniscatePetalLength := by
    rw [him3]; ring
  have hsin_im : lemniscateSin z₃.im = -lemniscateSin (5 * lemniscatePetalLength / 17) := by
    have h1 := lemniscateSin_antiperiodic (5 * lemniscatePetalLength / 17 - lemniscatePetalLength)
    rw [sub_add_cancel] at h1; rw [him_shift]; linarith
  have hderiv_im :
      lemniscateSinDeriv z₃.im = -lemniscateSinDeriv (5 * lemniscatePetalLength / 17) := by
    have h1 := lemniscateSinDeriv_antiperiodic
      (5 * lemniscatePetalLength / 17 - lemniscatePetalLength)
    rw [sub_add_cancel] at h1; rw [him_shift]; linarith
  set sx := lemniscateSin (3 * lemniscatePetalLength / 17)
  set spx := lemniscateSinDeriv (3 * lemniscatePetalLength / 17)
  set sy' := lemniscateSin (5 * lemniscatePetalLength / 17)
  set spy' := lemniscateSinDeriv (5 * lemniscatePetalLength / 17)
  have h0_mem : (0 : ℝ) ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith, by linarith⟩
  have hx_mem : 3 * lemniscatePetalLength / 17 ∈
      Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) := ⟨by linarith, by linarith⟩
  have hy_mem : 5 * lemniscatePetalLength / 17 ∈
      Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) := ⟨by linarith, by linarith⟩
  have hsx_pos : 0 < sx := by
    simpa [sx, lemniscateSin_zero] using strictMonoOn_lemniscateSin h0_mem hx_mem (by linarith)
  have hsy'_lt1 : sy' < 1 :=
    (abs_lt.mp (lemniscateSin_abs_lt_one_of_mem_Ioo ⟨by linarith, by linarith⟩)).2
  have hsx_lt_sy' : sx < sy' := strictMonoOn_lemniscateSin hx_mem hy_mem (by linarith)
  have hsy'_sq : sy' ^ 2 < 1 := by nlinarith only [hsx_pos, hsx_lt_sy', hsy'_lt1]
  have hsx_sq : sx ^ 2 < 1 := by nlinarith only [hsx_pos, hsx_lt_sy', hsy'_lt1]
  have hspx_pos : 0 < spx :=
    (lemniscateSinDeriv_nonneg_of_mem_Icc hx_mem).lt_of_ne' (by
      intro h0; have hsq := lemniscateSinDeriv_sq (3 * lemniscatePetalLength / 17)
      change spx ^ 2 = 1 - sx ^ 4 at hsq; change spx = 0 at h0; rw [h0] at hsq
      have : sx ^ 4 < 1 := by nlinarith only [hsx_sq, sq_nonneg sx]
      linarith)
  have hspy'_pos : 0 < spy' :=
    (lemniscateSinDeriv_nonneg_of_mem_Icc hy_mem).lt_of_ne' (by
      intro h0; have hsq := lemniscateSinDeriv_sq (5 * lemniscatePetalLength / 17)
      change spy' ^ 2 = 1 - sy' ^ 4 at hsq; change spy' = 0 at h0; rw [h0] at hsq
      have : sy' ^ 4 < 1 := by nlinarith only [hsy'_sq, sq_nonneg sy']
      linarith)
  set den : ℝ := 1 - sx ^ 2 * sy' ^ 2
  have hden_pos : 0 < den := by
    have : sx ^ 2 * sy' ^ 2 < 1 := by nlinarith only [hsx_sq, hsy'_sq, sq_nonneg sx, sq_nonneg sy']
    dsimp [den]; linarith
  have hden_ne : (1 - ((sx : ℝ) : ℂ) ^ 2 * ((-(sy' : ℝ) : ℝ) : ℂ) ^ 2) ≠ 0 := by
    push_cast
    have : (1 - (sx : ℂ) ^ 2 * (-(sy' : ℂ)) ^ 2) = (den : ℂ) := by dsimp [den]; push_cast; ring
    rw [this]; exact_mod_cast hden_pos.ne'
  set u : ℝ := -(sx * spy') / den
  set v : ℝ := -(sy' * spx) / den
  have hu_neg : u < 0 := div_neg_of_neg_of_pos (by nlinarith only [hsx_pos, hspy'_pos]) hden_pos
  have hv_neg : v < 0 :=
    div_neg_of_neg_of_pos (by nlinarith only [hsx_pos, hsx_lt_sy', hspx_pos]) hden_pos
  have hphi_eq : complexLemniscateSin z₃ = (u : ℂ) + (v : ℂ) * Complex.I := by
    rw [complexLemniscateSin_def, hre3, hsin_im, hderiv_im]
    change (((sx * (-spy') : ℝ) : ℂ) + Complex.I * (((-sy') * spx : ℝ) : ℂ)) /
        (1 - (sx : ℂ) ^ 2 * ((-(sy' : ℝ) : ℝ) : ℂ) ^ 2) = (u : ℂ) + (v : ℂ) * Complex.I
    dsimp [u, v, den]; push_cast; field_simp [hden_ne]
  have him_pow : (complexLemniscateSin z₃ ^ 4).im = 4 * u * v * (u ^ 2 - v ^ 2) := by
    rw [hphi_eq, complex_ofReal_add_mul_I_pow_four]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re]
    ring
  have hspx_sq : spx ^ 2 = 1 - sx ^ 4 := lemniscateSinDeriv_sq _
  have hspy'_sq : spy' ^ 2 = 1 - sy' ^ 4 := lemniscateSinDeriv_sq _
  have huv_diff : u ^ 2 - v ^ 2 = (sx ^ 2 - sy' ^ 2) * (1 + sx ^ 2 * sy' ^ 2) / den ^ 2 := by
    dsimp [u, v]; field_simp [hden_pos.ne']
    linear_combination sx ^ 2 * hspy'_sq - sy' ^ 2 * hspx_sq
  have huv_diff_neg : u ^ 2 - v ^ 2 < 0 := by
    rw [huv_diff]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hden_pos)
    exact mul_neg_of_neg_of_pos (by nlinarith only [hsx_pos, hsx_lt_sy']) (by positivity)
  rw [him_pow]
  exact mul_neg_of_pos_of_neg (by nlinarith only [hu_neg, hv_neg]) huv_diff_neg

private lemma lemniscateSin_two_div_one_add_four_I_pow_four_eq :
    complexLemniscateSin ((2 : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4 =
      abelRadicalBranch (-oneAddFourIFourthRoot) := by
  set z₁ : ℂ := (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)
  obtain ⟨hre1, _⟩ := div_one_add_four_I_re_im 1
  simp only [Nat.cast_one, one_mul] at hre1
  have hd1 := complexLemniscateSin_den_ne_zero_of_abs_lt_one (by
    rw [hre1]; simpa using lemniscateSin_abs_lt_one_int_mul_div_seventeen 1)
  have hd2 := complexLemniscateSin_den_ne_zero_of_abs_lt_one (by
    have hre2 : (2 * z₁).re = ((2 : ℤ) : ℝ) * lemniscatePetalLength / 17 := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      rw [hre1]; push_cast; ring
    rw [hre2]; exact lemniscateSin_abs_lt_one_int_mul_div_seventeen 2)
  have hz2_eq : (2 : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I) = 2 * z₁ := by ring
  rw [hz2_eq, complexLemniscateSin_two_mul_pow_four z₁ hd1 hd2]
  have hU : complexLemniscateSin z₁ ^ 4 = abelRadicalBranch oneAddFourIFourthRoot := by
    simpa [lemniscateDivisionU, uRadicalFormula, abelRadicalBranch] using
      lemniscateDivisionU_eq_uRadicalFormula
  have h1U : 1 + complexLemniscateSin z₁ ^ 4 ≠ 0 := by
    apply one_add_ne_zero_of_abelPolyP_eq_zero
    simpa [lemniscateDivisionU] using abelPolyP_lemniscateDivisionU
  rw [hU] at h1U ⊢
  rw [div_eq_iff (pow_ne_zero 4 h1U)]
  exact dup_abelRadicalBranch_eq oneAddFourIFourthRoot oneAddFourIFourthRoot_pow_four

private lemma lemniscateSin_three_div_one_add_four_I_pow_four_eq :
    complexLemniscateSin ((3 : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4 =
      abelRadicalBranch (-Complex.I * oneAddFourIFourthRoot) := by
  have hP := abelPolyP_lemniscateSin_div_one_add_four_I_pow_four 3 (by norm_num) (by norm_num)
  norm_num at hP
  rw [abelPolyP_eq_prod_branches] at hP
  have him_neg := lemniscateSin_three_div_one_add_four_I_pow_four_im_neg
  obtain ⟨_, hU_im, _⟩ := lemniscateDivisionU_bounds
  rw [lemniscateDivisionU_eq_uRadicalFormula] at hU_im
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩ := oneAddFourIFourthRoot_coords
  obtain ⟨_, _, _, hb2_im, hb3_im, _⟩ := branch_reject_aux _ _ hx_lo hx_hi hy_lo hy_hi
  have hb2_im' : 0 < (abelRadicalBranch (Complex.I * oneAddFourIFourthRoot)).im := by
    rw [abelRadicalBranch_I_mul_im]; linarith
  have hb3_im' : 0 < (abelRadicalBranch (-oneAddFourIFourthRoot)).im := by
    rw [abelRadicalBranch_neg_im]; exact hb3_im
  rcases mul_eq_zero.mp hP with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exfalso; rw [sub_eq_zero.mp h1] at him_neg; exact absurd him_neg (not_lt_of_gt hU_im)
      · exfalso; rw [sub_eq_zero.mp h2] at him_neg; exact absurd him_neg (not_lt_of_gt hb2_im')
    · exfalso; rw [sub_eq_zero.mp h3] at him_neg; exact absurd him_neg (not_lt_of_gt hb3_im')
  · exact sub_eq_zero.mp h4

private lemma lemniscateSin_six_div_one_add_four_I_pow_four_eq :
    complexLemniscateSin ((6 : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4 =
      abelRadicalBranch (Complex.I * oneAddFourIFourthRoot) := by
  set z₃ : ℂ := (3 : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)
  obtain ⟨hre3, _⟩ := div_one_add_four_I_re_im 3
  simp only [Nat.cast_ofNat] at hre3
  have hd3 := complexLemniscateSin_den_ne_zero_of_abs_lt_one (by
    rw [hre3, show 3 * lemniscatePetalLength / 17 =
      ((3 : ℤ) : ℝ) * lemniscatePetalLength / 17 by push_cast; ring]
    exact lemniscateSin_abs_lt_one_int_mul_div_seventeen 3)
  have hd6 := complexLemniscateSin_den_ne_zero_of_abs_lt_one (by
    have hre6 : (2 * z₃).re = ((6 : ℤ) : ℝ) * lemniscatePetalLength / 17 := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      rw [hre3]; push_cast; ring
    rw [hre6]; exact lemniscateSin_abs_lt_one_int_mul_div_seventeen 6)
  have hz6_eq : (6 : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I) = 2 * z₃ := by ring
  rw [hz6_eq, complexLemniscateSin_two_mul_pow_four z₃ hd3 hd6]
  have hr3 : complexLemniscateSin z₃ ^ 4 = abelRadicalBranch (-Complex.I * oneAddFourIFourthRoot) :=
    lemniscateSin_three_div_one_add_four_I_pow_four_eq
  have h1r3 : 1 + complexLemniscateSin z₃ ^ 4 ≠ 0 := by
    apply one_add_ne_zero_of_abelPolyP_eq_zero
    exact abelPolyP_lemniscateSin_div_one_add_four_I_pow_four 3 (by norm_num) (by norm_num)
  rw [hr3] at h1r3 ⊢
  rw [div_eq_iff (pow_ne_zero 4 h1r3)]
  have ht4 : (-Complex.I * oneAddFourIFourthRoot) ^ 4 = 1 + 4 * Complex.I := by
    calc (-Complex.I * oneAddFourIFourthRoot) ^ 4
        = (Complex.I ^ 2) ^ 2 * oneAddFourIFourthRoot ^ 4 := by ring
      _ = 1 + 4 * Complex.I := by rw [Complex.I_sq, oneAddFourIFourthRoot_pow_four]; ring
  have hdup := dup_abelRadicalBranch_eq (-Complex.I * oneAddFourIFourthRoot) ht4
  rwa [show -(-Complex.I * oneAddFourIFourthRoot) = Complex.I * oneAddFourIFourthRoot by ring]
    at hdup

/-- The four roots $\varphi_{\mathbb{C}}(k\omega / (1 + 4i))^4$ for $k = 1, 2, 3, 6$
(representing the four cosets of $4$-th powers in $(\mathbb{Z}[i] / (1 + 4i)\mathbb{Z}[i])^\times$)
are pairwise distinct (paper line 715). -/
theorem abelPolyP_four_roots_pairwise_ne :
    let r1 := complexLemniscateSin ((lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4
    let r2 := complexLemniscateSin
      ((2 : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4
    let r3 := complexLemniscateSin
      ((3 : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4
    let r6 := complexLemniscateSin
      ((6 : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4
    r1 ≠ r2 ∧ r1 ≠ r3 ∧ r1 ≠ r6 ∧ r2 ≠ r3 ∧ r2 ≠ r6 ∧ r3 ≠ r6 := by
  have h1 : complexLemniscateSin ((lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4 =
      abelRadicalBranch oneAddFourIFourthRoot := by
    simpa [lemniscateDivisionU, uRadicalFormula, abelRadicalBranch] using
      lemniscateDivisionU_eq_uRadicalFormula
  have h2 := lemniscateSin_two_div_one_add_four_I_pow_four_eq
  have h3 := lemniscateSin_three_div_one_add_four_I_pow_four_eq
  have h6 := lemniscateSin_six_div_one_add_four_I_pow_four_eq
  obtain ⟨h16, h12, h13, h62, h63, h23⟩ := branch_pairwise_ne
  dsimp only
  rw [h1, h2, h3, h6]
  exact ⟨h12, h13, h16, h23, h62.symm, h63.symm⟩

/-- Complete linear factorization of Abel's polynomial $P(z)$ over the four division values
$\varphi_{\mathbb{C}}(k\omega / (1 + 4i))^4$ for $k = 1, 2, 3, 6$ (paper line 715). -/
theorem abelPolyP_eq_prod_lemniscateSin (z : ℂ) :
    abelPolyP z =
      (z - complexLemniscateSin ((lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4) *
        (z - complexLemniscateSin
          ((2 : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4) *
        (z - complexLemniscateSin
          ((3 : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4) *
        (z - complexLemniscateSin
          ((6 : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4) := by
  have h1 : complexLemniscateSin ((lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4 =
      abelRadicalBranch oneAddFourIFourthRoot := by
    simpa [lemniscateDivisionU, uRadicalFormula, abelRadicalBranch] using
      lemniscateDivisionU_eq_uRadicalFormula
  have h2 := lemniscateSin_two_div_one_add_four_I_pow_four_eq
  have h3 := lemniscateSin_three_div_one_add_four_I_pow_four_eq
  have h6 := lemniscateSin_six_div_one_add_four_I_pow_four_eq
  rw [abelPolyP_eq_prod_branches, h1, h2, h3, h6]
  ring

/-- Complete characterization of the roots of Abel's polynomial $P(z)$ (paper line 715):
$P(z) = 0$ if and only if $z = \varphi_{\mathbb{C}}(k\omega / (1 + 4i))^4$ for some unit
residue class $[k] \in (\mathbb{Z}[i] / (1 + 4i)\mathbb{Z}[i])^{\times}$. -/
theorem abelPolyP_root_iff_exists_gaussianInt (z : ℂ) :
    abelPolyP z = 0 ↔
      ∃ k : GaussianInt, ¬ gaussianPi17 ∣ k ∧
        z = complexLemniscateSin
          ((k : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4 := by
  constructor
  · intro hz
    rw [abelPolyP_eq_prod_lemniscateSin] at hz
    rcases mul_eq_zero.mp hz with h123 | h6
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · refine ⟨1, ?_, ?_⟩
          · rw [gaussianPi17_dvd_iff]; decide
          · simpa using sub_eq_zero.mp h1
        · refine ⟨2, ?_, ?_⟩
          · rw [gaussianPi17_dvd_iff]; decide
          · simpa [GaussianInt.toComplex_def] using sub_eq_zero.mp h2
      · refine ⟨3, ?_, ?_⟩
        · rw [gaussianPi17_dvd_iff]; decide
        · simpa [GaussianInt.toComplex_def] using sub_eq_zero.mp h3
    · refine ⟨6, ?_, ?_⟩
      · rw [gaussianPi17_dvd_iff]; decide
      · simpa [GaussianInt.toComplex_def] using sub_eq_zero.mp h6
  · rintro ⟨k, hk, rfl⟩
    exact abelPolyP_lemniscateSin_div_one_add_four_I_pow_four_of_not_dvd k hk

/-- Conjugation symmetry $\varphi_{\mathbb{C}}(\omega / (1 - 4i)) =
\overline{\varphi_{\mathbb{C}}(\omega / (1 + 4i))}$ (paper line 706). -/
theorem complexLemniscateSin_omega_div_one_sub_four_I :
    complexLemniscateSin ((lemniscatePetalLength : ℂ) / (1 - 4 * Complex.I)) =
      starRingEnd ℂ (complexLemniscateSin ((lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I))) := by
  rw [← complexLemniscateSin_conj]
  congr 1
  simp only [map_div₀, map_add, map_one, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_ofNat]
  ring

private lemma complexLemniscateSinDeriv_z1_re_pos :
    0 < (complexLemniscateSinDeriv ((lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I))).re := by
  set z₁ : ℂ := (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)
  have hω := lemniscatePetalLength_pos
  obtain ⟨hre1, him1⟩ := div_one_add_four_I_re_im 1
  simp only [Nat.cast_one, one_mul] at hre1 him1
  have hx1_mem : z₁.re ∈ Ioo (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith, by linarith⟩
  have hy1_mem : z₁.im ∈ Ioo (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith, by linarith⟩
  have hd1 := complexLemniscateSin_den_ne_zero_of_abs_lt_one
    (lemniscateSin_abs_lt_one_of_mem_Ioo hx1_mem)
  have hden_pos := complexLemniscateSin_den_pos_of_abs_lt_one
    (lemniscateSin_abs_lt_one_of_mem_Ioo hx1_mem)
  have hspx_pos : 0 < lemniscateSinDeriv z₁.re :=
    (lemniscateSinDeriv_nonneg_of_mem_Icc (Ioo_subset_Icc_self hx1_mem)).lt_of_ne' (by
      intro h0; have := lemniscateSinDeriv_sq z₁.re
      have habs := lemniscateSin_abs_lt_one_of_mem_Ioo hx1_mem
      have : lemniscateSin z₁.re ^ 2 < 1 := by
        have h := pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num : 2 ≠ 0)
        rwa [sq_abs, one_pow] at h
      nlinarith)
  have hspy_pos : 0 < lemniscateSinDeriv z₁.im :=
    (lemniscateSinDeriv_nonneg_of_mem_Icc (Ioo_subset_Icc_self hy1_mem)).lt_of_ne' (by
      intro h0; have := lemniscateSinDeriv_sq z₁.im
      have habs := lemniscateSin_abs_lt_one_of_mem_Ioo hy1_mem
      have : lemniscateSin z₁.im ^ 2 < 1 := by
        have h := pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num : 2 ≠ 0)
        rwa [sq_abs, one_pow] at h
      nlinarith)
  rw [complexLemniscateSinDeriv_def]
  set sx := lemniscateSin z₁.re
  set spx := lemniscateSinDeriv z₁.re
  set sy := lemniscateSin z₁.im
  set spy := lemniscateSinDeriv z₁.im
  have heq : (((spx : ℂ) * (spy : ℂ) * (1 + (sx : ℂ) ^ 2 * (sy : ℂ) ^ 2) -
      2 * Complex.I * (sx : ℂ) * (sy : ℂ) * ((sx : ℂ) ^ 2 - (sy : ℂ) ^ 2)) /
        (1 - (sx : ℂ) ^ 2 * (sy : ℂ) ^ 2) ^ 2) =
      (((spx * spy * (1 + sx ^ 2 * sy ^ 2) / (1 - sx ^ 2 * sy ^ 2) ^ 2 : ℝ) : ℂ)) +
        (((-2 * sx * sy * (sx ^ 2 - sy ^ 2) / (1 - sx ^ 2 * sy ^ 2) ^ 2 : ℝ) : ℂ)) * Complex.I := by
    push_cast
    field_simp [pow_ne_zero 2 hd1]
    rw [sub_eq_add_neg]
  rw [heq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
  exact div_pos (mul_pos (mul_pos hspx_pos hspy_pos) (by positivity)) (sq_pos_of_pos hden_pos)

/-- **Fagnano--Abel addition identity for $\varphi(2\omega/17)$** (equation (1) on line 703 of
`Arxiv_main_lemniscate.tex`). -/
theorem lemniscateSin_two_omega_div_seventeen_eq_fagnano :
    (lemniscateSin (2 * lemniscatePetalLength / 17) : ℂ) =
      let z₁ := (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)
      let z₂ := (lemniscatePetalLength : ℂ) / (1 - 4 * Complex.I)
      (complexLemniscateSin z₁ * (1 - complexLemniscateSin z₂ ^ 4) ^ (2⁻¹ : ℂ) +
        complexLemniscateSin z₂ * (1 - complexLemniscateSin z₁ ^ 4) ^ (2⁻¹ : ℂ)) /
        (1 + complexLemniscateSin z₁ ^ 2 * complexLemniscateSin z₂ ^ 2) := by
  set z₁ : ℂ := (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)
  set z₂ : ℂ := (lemniscatePetalLength : ℂ) / (1 - 4 * Complex.I)
  have hω := lemniscatePetalLength_pos
  obtain ⟨hre1, _⟩ := div_one_add_four_I_re_im 1
  simp only [Nat.cast_one, one_mul] at hre1
  have hz₂_conj : z₂ = starRingEnd ℂ z₁ := by
    dsimp [z₁, z₂]
    simp only [map_div₀, map_add, map_one, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_ofNat]
    ring
  have hz2_re : z₂.re = z₁.re := by rw [hz₂_conj, Complex.conj_re]
  have hz2_im : z₂.im = -z₁.im := by rw [hz₂_conj, Complex.conj_im]
  have hd1 := complexLemniscateSin_den_ne_zero_of_abs_lt_one
    (lemniscateSin_abs_lt_one_of_mem_Ioo (s := z₁.re) ⟨by linarith, by linarith⟩)
  have hd2 : 1 - ((lemniscateSin z₂.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin z₂.im : ℝ) : ℂ) ^ 2 ≠ 0 := by
    rw [hz2_re, hz2_im, lemniscateSin_neg]; push_cast; simp only [neg_sq]; exact hd1
  have hsum_z : z₁ + z₂ = (((2 * lemniscatePetalLength / 17 : ℝ) : ℂ)) := by
    rw [hz₂_conj, Complex.add_conj, hre1]; push_cast; ring
  have hd12 : 1 - ((lemniscateSin (z₁ + z₂).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (z₁ + z₂).im : ℝ) : ℂ) ^ 2 ≠ 0 := by rw [hsum_z]; simp
  have hden12 : 1 + complexLemniscateSin z₁ ^ 2 * complexLemniscateSin z₂ ^ 2 ≠ 0 := by
    rw [complexLemniscateSin_omega_div_one_sub_four_I]
    have h1 : complexLemniscateSin z₁ * starRingEnd ℂ (complexLemniscateSin z₁) =
        ((Complex.normSq (complexLemniscateSin z₁) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.conj_mul', Complex.normSq_eq_norm_sq]; push_cast; ring
    have hprod : complexLemniscateSin z₁ ^ 2 * (starRingEnd ℂ (complexLemniscateSin z₁)) ^ 2 =
        ((Complex.normSq (complexLemniscateSin z₁) ^ 2 : ℝ) : ℂ) := by
      push_cast
      calc complexLemniscateSin z₁ ^ 2 * (starRingEnd ℂ (complexLemniscateSin z₁)) ^ 2
          = (complexLemniscateSin z₁ * starRingEnd ℂ (complexLemniscateSin z₁)) ^ 2 := by ring
        _ = ((Complex.normSq (complexLemniscateSin z₁) : ℝ) : ℂ) ^ 2 := by rw [h1]
    rw [hprod]
    have hpos : 0 < 1 + Complex.normSq (complexLemniscateSin z₁) ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hderiv2_re : 0 < (complexLemniscateSinDeriv z₂).re := by
    have hpos := complexLemniscateSinDeriv_z1_re_pos
    change 0 < (complexLemniscateSinDeriv z₁).re at hpos
    rw [complexLemniscateSinDeriv_def] at hpos ⊢
    dsimp only at hpos ⊢
    rw [hz2_re, hz2_im, lemniscateSin_neg, lemniscateSinDeriv_neg]
    simp only [Complex.ofReal_neg, neg_mul, mul_neg, neg_sq]
    rw [sub_neg_eq_add]
    set A : ℂ := ((lemniscateSinDeriv z₁.re : ℝ) : ℂ) * ((lemniscateSinDeriv z₁.im : ℝ) : ℂ) *
      (1 + ((lemniscateSin z₁.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin z₁.im : ℝ) : ℂ) ^ 2)
    set B : ℂ := 2 * Complex.I * ((lemniscateSin z₁.re : ℝ) : ℂ) *
      ((lemniscateSin z₁.im : ℝ) : ℂ) *
      (((lemniscateSin z₁.re : ℝ) : ℂ) ^ 2 - ((lemniscateSin z₁.im : ℝ) : ℂ) ^ 2)
    set D : ℂ := (1 - ((lemniscateSin z₁.re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin z₁.im : ℝ) : ℂ) ^ 2) ^ 2
    have hre_plus : ((A + B) / D).re = (A / D).re + (B / D).re := by rw [add_div, Complex.add_re]
    have hre_minus : ((A - B) / D).re = (A / D).re - (B / D).re := by rw [sub_div, Complex.sub_re]
    have hB_re : (B / D).re = 0 := by
      have hB_imag : B = (((2 * lemniscateSin z₁.re * lemniscateSin z₁.im *
          (lemniscateSin z₁.re ^ 2 - lemniscateSin z₁.im ^ 2) : ℝ) : ℂ)) * Complex.I := by
        dsimp [B]; push_cast; ring
      have hD_real :
          D = (((1 - lemniscateSin z₁.re ^ 2 * lemniscateSin z₁.im ^ 2) ^ 2 : ℝ) : ℂ) := by
        dsimp [D]; push_cast; ring
      rw [hB_imag, hD_real, mul_div_right_comm, ← Complex.ofReal_div, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_self]
    linarith
  have hsqrt1 : (1 - complexLemniscateSin z₁ ^ 4) ^ (2⁻¹ : ℂ) = complexLemniscateSinDeriv z₁ := by
    rw [← complexLemniscateSinDeriv_sq z₁ hd1]
    exact Complex.sq_cpow_two_inv complexLemniscateSinDeriv_z1_re_pos
  have hsqrt2 : (1 - complexLemniscateSin z₂ ^ 4) ^ (2⁻¹ : ℂ) = complexLemniscateSinDeriv z₂ := by
    rw [← complexLemniscateSinDeriv_sq z₂ hd2]
    exact Complex.sq_cpow_two_inv hderiv2_re
  dsimp only
  rw [hsqrt1, hsqrt2, ← complexLemniscateSin_add z₁ z₂ hd1 hd2 hd12 hden12,
    hsum_z, complexLemniscateSin_ofReal]

/-- **Real square-root formula for $\varphi(2\omega/17)$** (paper line 835):
$\varphi\left(\frac{2\omega}{17}\right) =
\frac{2\mathrm{Re}\left(\sqrt{W - m\overline{W}}\right)}{1 + m}$,
where $W = \varphi_{\mathbb{C}}(\omega/(1 + 4i))^2$ and $m = \|U\| = \|W\|^2$. -/
theorem lemniscateSin_two_omega_div_seventeen_eq_re_sqrt :
    lemniscateSin (2 * lemniscatePetalLength / 17) =
      2 * ((lemniscateDivisionW -
        (‖lemniscateDivisionU‖ : ℂ) * starRingEnd ℂ lemniscateDivisionW) ^ (2⁻¹ : ℂ)).re /
        (1 + ‖lemniscateDivisionU‖) := by
  set z₁ : ℂ := (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)
  set s : ℂ := complexLemniscateSin z₁
  have hω := lemniscatePetalLength_pos
  obtain ⟨hre1, _⟩ := div_one_add_four_I_re_im 1
  simp only [Nat.cast_one, one_mul] at hre1
  have hd1 := complexLemniscateSin_den_ne_zero_of_abs_lt_one
    (lemniscateSin_abs_lt_one_of_mem_Ioo (s := z₁.re) ⟨by linarith, by linarith⟩)
  have hfag := lemniscateSin_two_omega_div_seventeen_eq_fagnano
  dsimp only at hfag
  rw [complexLemniscateSin_omega_div_one_sub_four_I] at hfag
  change ((lemniscateSin (2 * lemniscatePetalLength / 17) : ℝ) : ℂ) =
    (s * (1 - (starRingEnd ℂ s) ^ 4) ^ (2⁻¹ : ℂ) + starRingEnd ℂ s * (1 - s ^ 4) ^ (2⁻¹ : ℂ)) /
      (1 + s ^ 2 * (starRingEnd ℂ s) ^ 2) at hfag
  have hsqrt1 : (1 - s ^ 4) ^ (2⁻¹ : ℂ) = complexLemniscateSinDeriv z₁ := by
    rw [← complexLemniscateSinDeriv_sq z₁ hd1]
    exact Complex.sq_cpow_two_inv complexLemniscateSinDeriv_z1_re_pos
  have hsqrt2 : (1 - (starRingEnd ℂ s) ^ 4) ^ (2⁻¹ : ℂ) =
      starRingEnd ℂ (complexLemniscateSinDeriv z₁) := by
    have hsq : (starRingEnd ℂ (complexLemniscateSinDeriv z₁)) ^ 2 =
        1 - (starRingEnd ℂ s) ^ 4 := by
      rw [← map_pow, complexLemniscateSinDeriv_sq z₁ hd1]
      simp only [map_sub, map_one, map_pow]
      rfl
    rw [← hsq]
    exact Complex.sq_cpow_two_inv
      (by rw [Complex.conj_re]; exact complexLemniscateSinDeriv_z1_re_pos)
  rw [hsqrt1, hsqrt2] at hfag
  set α : ℂ := complexLemniscateSinDeriv z₁
  have hnormU : ‖lemniscateDivisionU‖ = ‖s‖ ^ 4 := by
    rw [lemniscateDivisionU]; exact norm_pow s 4
  have hs_conj : s * starRingEnd ℂ s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.conj_mul']; push_cast; ring
  have hden_eq : 1 + s ^ 2 * (starRingEnd ℂ s) ^ 2 = ((1 + ‖lemniscateDivisionU‖ : ℝ) : ℂ) := by
    rw [hnormU]; push_cast
    calc 1 + s ^ 2 * (starRingEnd ℂ s) ^ 2 = 1 + (s * starRingEnd ℂ s) ^ 2 := by ring
      _ = 1 + ((‖s‖ : ℝ) : ℂ) ^ 4 := by rw [hs_conj]; push_cast; ring
  have hnum_eq : s * starRingEnd ℂ α + starRingEnd ℂ s * α =
      ((2 * (s * starRingEnd ℂ α).re : ℝ) : ℂ) := by
    have : starRingEnd ℂ s * α = starRingEnd ℂ (s * starRingEnd ℂ α) := by
      simp only [map_mul, starRingEnd_self_apply]
    rw [this, Complex.add_conj]
  rw [hden_eq, hnum_eq] at hfag
  have hre_fag : lemniscateSin (2 * lemniscatePetalLength / 17) =
      2 * (s * starRingEnd ℂ α).re / (1 + ‖lemniscateDivisionU‖) := by
    have h := congr_arg Complex.re hfag
    simp only [Complex.ofReal_re, Complex.div_ofReal_re] at h
    exact h
  have hsin_pos : 0 < lemniscateSin (2 * lemniscatePetalLength / 17) := by
    have h0 : (0 : ℝ) ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
      ⟨by linarith, by linarith⟩
    have hm : 2 * lemniscatePetalLength / 17 ∈
        Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
      ⟨by linarith, by linarith⟩
    simpa using strictMonoOn_lemniscateSin h0 hm (by linarith)
  have hprod_re_pos : 0 < (s * starRingEnd ℂ α).re := by
    have hden_pos : 0 < 1 + ‖lemniscateDivisionU‖ := by positivity
    rw [hre_fag] at hsin_pos
    have : 0 < 2 * (s * starRingEnd ℂ α).re := by
      rcases div_pos_iff.mp hsin_pos with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    linarith
  have hprod_sq : (s * starRingEnd ℂ α) ^ 2 =
      lemniscateDivisionW - (‖lemniscateDivisionU‖ : ℂ) * starRingEnd ℂ lemniscateDivisionW := by
    have hα_sq : (starRingEnd ℂ α) ^ 2 = 1 - (starRingEnd ℂ s) ^ 4 := by
      rw [← map_pow, complexLemniscateSinDeriv_sq z₁ hd1]
      simp only [map_sub, map_one, map_pow]
      rfl
    rw [lemniscateDivisionW, hnormU]
    change (s * starRingEnd ℂ α) ^ 2 = s ^ 2 - ((‖s‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s ^ 2)
    push_cast
    calc (s * starRingEnd ℂ α) ^ 2 = s ^ 2 * (starRingEnd ℂ α) ^ 2 := by ring
      _ = s ^ 2 - (s * starRingEnd ℂ s) ^ 2 * (starRingEnd ℂ s) ^ 2 := by rw [hα_sq]; ring
      _ = s ^ 2 - ((‖s‖ : ℝ) : ℂ) ^ 4 * starRingEnd ℂ (s ^ 2) := by
          rw [hs_conj, map_pow]; push_cast; ring
  have hcpow_prod : (lemniscateDivisionW -
      (‖lemniscateDivisionU‖ : ℂ) * starRingEnd ℂ lemniscateDivisionW) ^ (2⁻¹ : ℂ) =
      s * starRingEnd ℂ α := by
    rw [← hprod_sq]
    exact Complex.sq_cpow_two_inv hprod_re_pos
  rw [hre_fag, hcpow_prod]

end Papers.arxiv_2410_14349
