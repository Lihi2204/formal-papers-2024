module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariángeles Gómez-Molleda, Joan-C. Lario,
   "Ruler and compass constructions in the Lemniscate and the 17-gon", arXiv:2410.14349 (v1),
   https://arxiv.org/abs/2410.14349v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_14349/README.md.
-/

public import Papers.arxiv_2410_14349.ComplexLemniscateMul

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Division Values, Radical Expressions, and $\varphi(2\omega/17)$ for the Lemniscate 17-gon

Formalization of the division values and radical expressions in Section 3.1 (lines 691--718) and
Section 3.2 (lines 829--835) of Gómez-Molleda and Lario (`arXiv:2410.14349v1`):

1. Verification that $\varphi_{\mathbb{C}}(k\omega / (1 + 4i))^4$ ($1 \le k \le 4$) are roots of
   Abel's polynomial $P(z)$, and identification of $U = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^4$
   with Abel's radical expression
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
  `Papers.arxiv_2410_14349.abelPolyP_lemniscateSin_div_one_add_four_I_pow_four`,
  `Papers.arxiv_2410_14349.abelPolyP_lemniscateDivisionU`,
  `Papers.arxiv_2410_14349.oneAddFourIFourthRoot`,
  `Papers.arxiv_2410_14349.uRadicalFormula`,
  `Papers.arxiv_2410_14349.abelPolyP_uRadicalFormula`,
  `Papers.arxiv_2410_14349.lemniscateDivisionU_eq_uRadicalFormula`:
  roots of $P(z)$ and Abel's radical expression for $U = \varphi_{\mathbb{C}}(\omega/(1+4i))^4$.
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

@[expose] public section

namespace Papers.arxiv_2410_14349

open Real Set MeasureTheory TauCeti.Real

/-! ### Division points, radical formula, and $\varphi(2\omega/17)$ -/

/-- The division value $U = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^4$ (paper line 829). -/
noncomputable def lemniscateDivisionU : ℂ :=
  complexLemniscateSin ((lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4

/-- Definitional unfolding of `lemniscateDivisionU`. -/
lemma lemniscateDivisionU_def :
    lemniscateDivisionU =
      complexLemniscateSin ((lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4 :=
  rfl

/-- The division value $W = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^2$ (paper line 830). -/
noncomputable def lemniscateDivisionW : ℂ :=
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

private lemma lemniscateSin_nat_mul_petalLength (n : ℕ) :
    lemniscateSin (n * lemniscatePetalLength) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℝ) * lemniscatePetalLength =
      (n : ℝ) * lemniscatePetalLength + lemniscatePetalLength by push_cast; ring,
      lemniscateSin_antiperiodic, ih, neg_zero]

private lemma complexLemniscateSin_nat_mul_petalLength (n : ℕ) :
    complexLemniscateSin ((n : ℂ) * (lemniscatePetalLength : ℂ)) = 0 := by
  rw [show (n : ℂ) * (lemniscatePetalLength : ℂ) =
      (((n : ℝ) * lemniscatePetalLength : ℝ) : ℂ) by push_cast; rfl,
    complexLemniscateSin_ofReal, lemniscateSin_nat_mul_petalLength, Complex.ofReal_zero]

private lemma complexLemniscateSin_nat_mul_petalLength_sub (n : ℕ) (z : ℂ) :
    complexLemniscateSin ((n : ℂ) * (lemniscatePetalLength : ℂ) - z) =
      (-1 : ℂ) ^ (n + 1) * complexLemniscateSin z := by
  have hsin_shift : ∀ m : ℕ, ∀ x : ℝ,
      lemniscateSin ((m : ℝ) * lemniscatePetalLength - x) =
        (-1 : ℝ) ^ (m + 1) * lemniscateSin x := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : ℝ) * lemniscatePetalLength - x =
        ((m : ℝ) * lemniscatePetalLength - x) + lemniscatePetalLength by push_cast; ring,
        lemniscateSin_antiperiodic, ih, pow_succ]
      ring
  have hderiv_shift : ∀ m : ℕ, ∀ x : ℝ,
      lemniscateSinDeriv ((m : ℝ) * lemniscatePetalLength - x) =
        (-1 : ℝ) ^ m * lemniscateSinDeriv x := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : ℝ) * lemniscatePetalLength - x =
        ((m : ℝ) * lemniscatePetalLength - x) + lemniscatePetalLength by push_cast; ring,
        lemniscateSinDeriv_antiperiodic, ih, pow_succ]
      ring
  have hre : ((n : ℂ) * (lemniscatePetalLength : ℂ) - z).re =
      (n : ℝ) * lemniscatePetalLength - z.re := by simp
  have him : ((n : ℂ) * (lemniscatePetalLength : ℂ) - z).im = -z.im := by simp
  rw [complexLemniscateSin_def, complexLemniscateSin_def, hre, him,
    hsin_shift, hderiv_shift, lemniscateSin_neg, lemniscateSinDeriv_neg]
  push_cast
  have hpow : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [pow_succ (-1 : ℂ) n]
  calc ((-1 : ℂ) ^ n * -1 * ((lemniscateSin z.re : ℝ) : ℂ) * ((lemniscateSinDeriv z.im : ℝ) : ℂ) +
        Complex.I * (-((lemniscateSin z.im : ℝ) : ℂ) *
          ((-1 : ℂ) ^ n * ((lemniscateSinDeriv z.re : ℝ) : ℂ)))) /
      (1 - ((-1 : ℂ) ^ n * -1 * ((lemniscateSin z.re : ℝ) : ℂ)) ^ 2 *
        (-((lemniscateSin z.im : ℝ) : ℂ)) ^ 2)
      = (-1 : ℂ) ^ n * -1 * ((((lemniscateSin z.re : ℝ) : ℂ) *
            ((lemniscateSinDeriv z.im : ℝ) : ℂ) +
          Complex.I * (((lemniscateSin z.im : ℝ) : ℂ) * ((lemniscateSinDeriv z.re : ℝ) : ℂ))) /
        (1 - (((-1 : ℂ) ^ n) ^ 2) * ((lemniscateSin z.re : ℝ) : ℂ) ^ 2 *
          ((lemniscateSin z.im : ℝ) : ℂ) ^ 2)) := by ring
    _ = _ := by rw [hpow, one_mul]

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

/-- For $1 \le k \le 4$, $\varphi_{\mathbb{C}}(k\omega / (1 + 4i))^4$ is a root of Abel's
polynomial $P(z)$ (paper line 715). -/
theorem abelPolyP_lemniscateSin_div_one_add_four_I_pow_four (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    abelPolyP (complexLemniscateSin
      ((k : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)) ^ 4) = 0 := by
  set zk : ℂ := (k : ℂ) * (lemniscatePetalLength : ℂ) / (1 + 4 * Complex.I)
  have hω := lemniscatePetalLength_pos
  have hk_real : (1 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 := ⟨by exact_mod_cast hk1, by exact_mod_cast hk4⟩
  obtain ⟨hre1, him1⟩ := div_one_add_four_I_re_im k
  have hd1 := complexLemniscateSin_den_ne_zero_of_abs_lt_one
    (lemniscateSin_abs_lt_one_of_mem_Ioo ⟨by rw [hre1]; nlinarith, by rw [hre1]; nlinarith⟩)
  have hre2 : (2 * zk).re = 2 * ((k : ℝ) * lemniscatePetalLength / 17) := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    rw [hre1]
  have hd2 := complexLemniscateSin_den_ne_zero_of_abs_lt_one
    (lemniscateSin_abs_lt_one_of_mem_Ioo ⟨by rw [hre2]; nlinarith, by rw [hre2]; nlinarith⟩)
  have habs4 : |lemniscateSin (4 * zk).re| < 1 := by
    have hre4 : (4 * zk).re = 4 * (k : ℝ) * lemniscatePetalLength / 17 := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      rw [hre1]; ring
    rw [hre4]
    by_cases hk12 : k ≤ 2
    · have hk2r : (k : ℝ) ≤ 2 := by exact_mod_cast hk12
      exact lemniscateSin_abs_lt_one_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    · have hk3 : 3 ≤ k := by omega
      have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hk4r : (k : ℝ) ≤ 4 := hk_real.2
      rw [show 4 * (k : ℝ) * lemniscatePetalLength / 17 =
        -(lemniscatePetalLength - 4 * (k : ℝ) * lemniscatePetalLength / 17) +
          lemniscatePetalLength by ring,
        lemniscateSin_antiperiodic, abs_neg, lemniscateSin_neg, abs_neg]
      exact lemniscateSin_abs_lt_one_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hd4 := complexLemniscateSin_den_ne_zero_of_abs_lt_one habs4
  have h14_zk : (1 + 4 * Complex.I) * zk = (k : ℂ) * (lemniscatePetalLength : ℂ) := by
    dsimp [zk]
    exact mul_div_cancel₀ _ (by intro h0; have := congr_arg Complex.re h0; simp at this)
  have hre_kω : ((k : ℂ) * (lemniscatePetalLength : ℂ)).re = (k : ℝ) * lemniscatePetalLength := by
    simp
  have hd5 : 1 - ((lemniscateSin ((1 + 4 * Complex.I) * zk).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin ((1 + 4 * Complex.I) * zk).im : ℝ) : ℂ) ^ 2 ≠ 0 := by
    rw [h14_zk, hre_kω, lemniscateSin_nat_mul_petalLength]; simp
  have h1s4 := one_add_complexLemniscateSin_pow_four_ne_zero hd1 hd2
  have h4_rel : complexLemniscateSin (4 * zk) ^ 2 = -(complexLemniscateSin zk ^ 2) := by
    have hphi := congr_arg complexLemniscateSin
      (show Complex.I * (4 * zk) = (k : ℂ) * (lemniscatePetalLength : ℂ) - zk by
        linear_combination h14_zk)
    rw [complexLemniscateSin_I_mul, complexLemniscateSin_nat_mul_petalLength_sub] at hphi
    have hpow : ((-1 : ℂ) ^ (k + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc complexLemniscateSin (4 * zk) ^ 2
        = -(-1 * complexLemniscateSin (4 * zk) ^ 2) := by ring
      _ = -(Complex.I ^ 2 * complexLemniscateSin (4 * zk) ^ 2) := by rw [Complex.I_sq]
      _ = -(Complex.I * complexLemniscateSin (4 * zk)) ^ 2 := by ring
      _ = -((-1 : ℂ) ^ (k + 1) * complexLemniscateSin zk) ^ 2 := by rw [hphi]
      _ = -(((-1 : ℂ) ^ (k + 1)) ^ 2 * complexLemniscateSin zk ^ 2) := by ring
      _ = -(complexLemniscateSin zk ^ 2) := by rw [hpow, one_mul]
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
  rw [h14_zk, complexLemniscateSin_nat_mul_petalLength] at habel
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
    have hre_mem : zk.re ∈ Ioo (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
      ⟨by rw [hre1]; nlinarith, by rw [hre1]; nlinarith⟩
    have hderiv_ne : lemniscateSinDeriv zk.re ≠ 0 := by
      have habs := lemniscateSin_abs_lt_one_of_mem_Ioo hre_mem
      have h4 : lemniscateSin zk.re ^ 4 < 1 := by
        have h2 : lemniscateSin zk.re ^ 2 < 1 := by
          have : |lemniscateSin zk.re| ^ 2 < 1 ^ 2 :=
            pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num)
          rwa [sq_abs, one_pow] at this
        nlinarith [sq_nonneg (lemniscateSin zk.re)]
      have hsq := lemniscateSinDeriv_sq zk.re
      intro hd0
      rw [hd0] at hsq
      linarith
    have hsin_im_ne : lemniscateSin zk.im ≠ 0 := by
      rw [him1, lemniscateSin_neg, neg_ne_zero]
      have h0_mem : (0 : ℝ) ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
        ⟨by linarith, by linarith⟩
      by_cases hk12 : k ≤ 2
      · have hk2r : (k : ℝ) ≤ 2 := by exact_mod_cast hk12
        have hlt := strictMonoOn_lemniscateSin h0_mem
          ⟨by nlinarith, by nlinarith⟩
          (by nlinarith : (0 : ℝ) < 4 * (k : ℝ) * lemniscatePetalLength / 17)
        rw [lemniscateSin_zero] at hlt
        exact hlt.ne'
      · have hk3 : 3 ≤ k := by omega
        have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        have hk4r : (k : ℝ) ≤ 4 := hk_real.2
        rw [show 4 * (k : ℝ) * lemniscatePetalLength / 17 =
          -(lemniscatePetalLength - 4 * (k : ℝ) * lemniscatePetalLength / 17) +
            lemniscatePetalLength by ring,
          lemniscateSin_antiperiodic, lemniscateSin_neg, neg_neg]
        have hlt := strictMonoOn_lemniscateSin h0_mem
          ⟨by nlinarith, by nlinarith⟩
          (by nlinarith :
            (0 : ℝ) < lemniscatePetalLength - 4 * (k : ℝ) * lemniscatePetalLength / 17)
        rw [lemniscateSin_zero] at hlt
        exact hlt.ne'
    exact mul_ne_zero hsin_im_ne hderiv_ne him_prod
  exact (mul_eq_zero.mp hnum0).resolve_left hs_ne

/-- $U = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^4$ is a root of $P(z)$ (paper line 712). -/
theorem abelPolyP_lemniscateDivisionU : abelPolyP lemniscateDivisionU = 0 := by
  simpa [lemniscateDivisionU] using
    abelPolyP_lemniscateSin_div_one_add_four_I_pow_four 1 le_rfl (by norm_num)

/-- Principal fourth root $\sqrt[4]{1 + 4i} = \exp(\frac{1}{4}\log(1 + 4i))$. -/
noncomputable def oneAddFourIFourthRoot : ℂ :=
  Complex.exp (Complex.log (1 + 4 * Complex.I) / 4)

/-- Definitional unfolding of `oneAddFourIFourthRoot`. -/
lemma oneAddFourIFourthRoot_def :
    oneAddFourIFourthRoot = Complex.exp (Complex.log (1 + 4 * Complex.I) / 4) :=
  rfl

/-- Abel's radical expression $(-3 + 5i) - 3i\sqrt{1 + 4i} + (4 + i)\sqrt[4]{1 + 4i} +
(-2 + i)\sqrt[4]{(1 + 4i)^3}$ for $U = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^4$
(paper line 717). -/
noncomputable def uRadicalFormula : ℂ :=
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
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have hI5 : Complex.I ^ 5 = Complex.I := by
    calc Complex.I ^ 5 = Complex.I ^ 4 * Complex.I := by ring
      _ = Complex.I := by rw [hI4, one_mul]
  have hI6 : Complex.I ^ 6 = -1 := by
    calc Complex.I ^ 6 = Complex.I ^ 4 * Complex.I ^ 2 := by ring
      _ = -1 := by rw [hI4, Complex.I_sq, one_mul]
  have hI7 : Complex.I ^ 7 = -Complex.I := by
    calc Complex.I ^ 7 = Complex.I ^ 4 * Complex.I ^ 3 := by ring
      _ = -Complex.I := by rw [hI4, hI3, one_mul]
  have hI8 : Complex.I ^ 8 = 1 := by
    calc Complex.I ^ 8 = (Complex.I ^ 4) ^ 2 := by ring
      _ = 1 := by rw [hI4, one_pow]
  have hI9 : Complex.I ^ 9 = Complex.I := by
    calc Complex.I ^ 9 = Complex.I ^ 8 * Complex.I := by ring
      _ = Complex.I := by rw [hI8, one_mul]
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
      3 * x ^ 2 * y + y ^ 3 ≤ 0 := by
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
  refine ⟨?_, by linarith, by linarith⟩
  have hle : -3 - 6 * x * y - 4 * y - x + 2 * y ^ 3 - 6 * x ^ 2 * y - 3 * x * y ^ 2 + x ^ 3 ≤
      -3 / 2 := by linarith
  nlinarith only [hle]

/-- Identification of $U = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^4$ with Abel's radical
expression `uRadicalFormula` (paper line 717). -/
theorem lemniscateDivisionU_eq_uRadicalFormula :
    lemniscateDivisionU = uRadicalFormula := by
  have hP := abelPolyP_lemniscateDivisionU
  rw [abelPolyP_eq_prod_branches] at hP
  obtain ⟨hU_re, hU_im, hU_nsq⟩ := lemniscateDivisionU_bounds
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩ := oneAddFourIFourthRoot_coords
  obtain ⟨hb2, hb3, hb4⟩ := branch_reject_aux _ _ hx_lo hx_hi hy_lo hy_hi
  set w := oneAddFourIFourthRoot
  have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  rcases mul_eq_zero.mp hP with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact sub_eq_zero.mp h1
      · exfalso
        have hU : lemniscateDivisionU = abelRadicalBranch (Complex.I * w) := sub_eq_zero.mp h2
        rw [hU, abelRadicalBranch, hw_eq] at hU_nsq
        have hre : ((-3 + 5 * Complex.I) -
            3 * Complex.I * (Complex.I * ((w.re : ℂ) + (w.im : ℂ) * Complex.I)) ^ 2 +
            (4 + Complex.I) * (Complex.I * ((w.re : ℂ) + (w.im : ℂ) * Complex.I)) +
            (-2 + Complex.I) * (Complex.I * ((w.re : ℂ) + (w.im : ℂ) * Complex.I)) ^ 3).re =
            -3 - 6 * w.re * w.im - 4 * w.im - w.re + 2 * w.im ^ 3 -
              6 * w.re ^ 2 * w.im - 3 * w.re * w.im ^ 2 + w.re ^ 3 := by
          simp [Complex.mul_re, Complex.mul_im, sq, pow_three]; ring
        rw [Complex.normSq_apply, hre] at hU_nsq
        nlinarith [sq_nonneg ((-3 + 5 * Complex.I) -
          3 * Complex.I * (Complex.I * ((w.re : ℂ) + (w.im : ℂ) * Complex.I)) ^ 2 +
          (4 + Complex.I) * (Complex.I * ((w.re : ℂ) + (w.im : ℂ) * Complex.I)) +
          (-2 + Complex.I) * (Complex.I * ((w.re : ℂ) + (w.im : ℂ) * Complex.I)) ^ 3).im]
    · exfalso
      have hU : lemniscateDivisionU = abelRadicalBranch (-w) := sub_eq_zero.mp h3
      rw [hU, abelRadicalBranch, hw_eq] at hU_re
      have hre : ((-3 + 5 * Complex.I) -
          3 * Complex.I * (-((w.re : ℂ) + (w.im : ℂ) * Complex.I)) ^ 2 +
          (4 + Complex.I) * (-((w.re : ℂ) + (w.im : ℂ) * Complex.I)) +
          (-2 + Complex.I) * (-((w.re : ℂ) + (w.im : ℂ) * Complex.I)) ^ 3).re =
          -3 + 6 * w.re * w.im - 4 * w.re + w.im + 2 * w.re ^ 3 -
            6 * w.re * w.im ^ 2 + 3 * w.re ^ 2 * w.im - w.im ^ 3 := by
        simp [Complex.mul_re, Complex.mul_im, sq, pow_three]; ring
      linarith
  · exfalso
    have hU : lemniscateDivisionU = abelRadicalBranch (-Complex.I * w) := sub_eq_zero.mp h4
    rw [hU, abelRadicalBranch, hw_eq] at hU_im
    have him : ((-3 + 5 * Complex.I) -
        3 * Complex.I * (-Complex.I * ((w.re : ℂ) + (w.im : ℂ) * Complex.I)) ^ 2 +
        (4 + Complex.I) * (-Complex.I * ((w.re : ℂ) + (w.im : ℂ) * Complex.I)) +
        (-2 + Complex.I) * (-Complex.I * ((w.re : ℂ) + (w.im : ℂ) * Complex.I)) ^ 3).im =
        5 + 3 * w.re ^ 2 - 3 * w.im ^ 2 - 4 * w.re + w.im - 2 * w.re ^ 3 +
          6 * w.re * w.im ^ 2 - 3 * w.re ^ 2 * w.im + w.im ^ 3 := by
      simp [Complex.mul_re, Complex.mul_im, sq, pow_three]; ring
    linarith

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
    have hre_plus : ((A + B) / D).re = (A / D).re + (B / D).re := by
      rw [add_div, Complex.add_re]
    have hre_minus : ((A - B) / D).re = (A / D).re - (B / D).re := by
      rw [sub_div, Complex.sub_re]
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
