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

public import Papers.arxiv_2410_14349.Lemniscate

/-!
# Complex Lemniscate Sine Multiplication and Abel's $(1 + 4i)$-Formula

Formalization of the complex multiplication laws for $\varphi_{\mathbb{C}}(z)$ by $i$, $2$, $4$,
complex addition, and Abel's $(1 + 4i)$-multiplication formula from Section 3.1 of Gómez-Molleda
and Lario (`arXiv:2410.14349v1`, line 710):
$$\varphi_{\mathbb{C}}((1 + 4i)z) =
\varphi_{\mathbb{C}}(z)\frac{P(\varphi_{\mathbb{C}}(z)^4)}{Q(\varphi_{\mathbb{C}}(z)^4)},$$
where $P(z) = z^4 + (12 - 20i)z^3 - (10 - 28i)z^2 - (20 + 12i)z + 1 + 4i$ and
$Q(z) = z^4 P(1/z)$.

## Main declarations

* `Papers.arxiv_2410_14349.complexLemniscateSin_I_mul`,
  `Papers.arxiv_2410_14349.complexLemniscateSinDeriv_I_mul`,
  `Papers.arxiv_2410_14349.complexLemniscateSin_two_mul`,
  `Papers.arxiv_2410_14349.complexLemniscateSinDeriv_two_mul`,
  `Papers.arxiv_2410_14349.complexLemniscateSin_four_mul`:
  complex multiplication formulas for $\varphi_{\mathbb{C}}(z)$ by $i$, $2$, and $4$.
* `Papers.arxiv_2410_14349.abelPolyP`,
  `Papers.arxiv_2410_14349.abelPolyQ`,
  `Papers.arxiv_2410_14349.complexLemniscateSin_add`,
  `Papers.arxiv_2410_14349.complexLemniscateSin_one_add_four_I_mul`:
  complex addition law, Abel's polynomials $P(z)$, $Q(z)$, and $(1 + 4i)$-multiplication formula.

## Source correspondence

* Section 3.1 (lines 709--712) of `Arxiv_main_lemniscate.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_14349

open Real Set MeasureTheory TauCeti.Real

/-! ### Complex lemniscate sine multiplication by $i$, $2$, and $4$ -/

/-- Complex multiplication by $i$: $\varphi_{\mathbb{C}}(i z) = i\,\varphi_{\mathbb{C}}(z)$. -/
theorem complexLemniscateSin_I_mul (z : ℂ) :
    complexLemniscateSin (Complex.I * z) = Complex.I * complexLemniscateSin z := by
  rw [complexLemniscateSin_def, complexLemniscateSin_def, Complex.I_mul_re, Complex.I_mul_im,
    lemniscateSin_neg, lemniscateSinDeriv_neg]
  simp only [Complex.ofReal_neg, neg_mul]
  rw [mul_div_assoc']
  congr 1
  · linear_combination -((lemniscateSin z.im * lemniscateSinDeriv z.re : ℝ) : ℂ) * Complex.I_sq
  · ring

/-- Invariance of $\varphi_{\mathbb{C}}'$ under multiplication by $i$:
$\varphi_{\mathbb{C}}'(i z) = \varphi_{\mathbb{C}}'(z)$. -/
theorem complexLemniscateSinDeriv_I_mul (z : ℂ) :
    complexLemniscateSinDeriv (Complex.I * z) = complexLemniscateSinDeriv z := by
  rw [complexLemniscateSinDeriv_def, complexLemniscateSinDeriv_def, Complex.I_mul_re,
    Complex.I_mul_im, lemniscateSin_neg, lemniscateSinDeriv_neg]
  simp only [Complex.ofReal_neg]
  ring

private lemma lemniscateSin_two_mul_real (x : ℝ) :
    lemniscateSin (2 * x) =
      2 * lemniscateSin x * lemniscateSinDeriv x / (1 + lemniscateSin x ^ 4) := by
  have h := lemniscateSin_add x x
  rw [← two_mul] at h
  rw [h]
  ring

private lemma lemniscateSinDeriv_add_real (a b : ℝ) :
    lemniscateSinDeriv (a + b) =
      (lemniscateSinDeriv a * lemniscateSinDeriv b *
          (1 - lemniscateSin a ^ 2 * lemniscateSin b ^ 2) -
        2 * lemniscateSin a * lemniscateSin b * (lemniscateSin a ^ 2 + lemniscateSin b ^ 2)) /
        (1 + lemniscateSin a ^ 2 * lemniscateSin b ^ 2) ^ 2 := by
  set k : ℝ := 1 / √2
  set u : ℝ := √2 * a
  set v : ℝ := √2 * b
  have hk2 : k ^ 2 = 1 / 2 := by dsimp [k]; norm_num
  have hk : k ^ 2 < 1 := by linarith
  have hda := (jacobiDn_pos hk u).ne'
  have hdb := (jacobiDn_pos hk v).ne'
  have hdab := (jacobiDn_pos hk (u + v)).ne'
  have hden_k : 1 - (1 / 2 : ℝ) * jacobiSn k u ^ 2 * jacobiSn k v ^ 2 ≠ 0 := by
    have h := one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk u v
    rw [hk2] at h
    exact h.ne'
  have hnum_dn_ne : jacobiDn k u * jacobiDn k v -
      (1 / 2 : ℝ) * jacobiSn k u * jacobiCn k u * jacobiSn k v * jacobiCn k v ≠ 0 := by
    intro h0
    apply hdab
    rw [jacobiDn_add hk u v, hk2, h0, zero_div]
  rw [lemniscateSinDeriv_def, lemniscateSinDeriv_def, lemniscateSinDeriv_def,
    lemniscateSin_def, lemniscateSin_def, show √2 * (a + b) = u + v by dsimp [u, v]; ring,
    jacobiCn_add hk u v, jacobiDn_add hk u v, hk2]
  have hsca : jacobiCn k u ^ 2 = 1 - jacobiSn k u ^ 2 := by
    linear_combination jacobiSn_sq_add_jacobiCn_sq k u
  have hscb : jacobiCn k v ^ 2 = 1 - jacobiSn k v ^ 2 := by
    linear_combination jacobiSn_sq_add_jacobiCn_sq k v
  have hdna : jacobiDn k u ^ 2 = 1 - (1 / 2 : ℝ) * jacobiSn k u ^ 2 := by
    simpa [hk2] using jacobiDn_sq hk.le u
  have hdnb : jacobiDn k v ^ 2 = 1 - (1 / 2 : ℝ) * jacobiSn k v ^ 2 := by
    simpa [hk2] using jacobiDn_sq hk.le v
  have hsum_ne : 4 * jacobiDn k u ^ 2 * jacobiDn k v ^ 2 +
      jacobiSn k u ^ 2 * jacobiSn k v ^ 2 ≠ 0 := by positivity
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hda2_db2 : jacobiDn k u ^ 2 * jacobiDn k v ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hda) (pow_ne_zero 2 hdb)
  rw [show (1 / √2 : ℝ) = k from rfl, show √2 * a = u from rfl, show √2 * b = v from rfl,
    div_mul_div_comm]
  set sa := jacobiSn k u
  set ca := jacobiCn k u
  set da := jacobiDn k u
  set sb := jacobiSn k v
  set cb := jacobiCn k v
  set db := jacobiDn k v
  have hR_eq : (ca * cb / (da ^ 2 * db ^ 2) *
        (1 - (sa / (√2 * da)) ^ 2 * (sb / (√2 * db)) ^ 2) -
        2 * (sa / (√2 * da)) * (sb / (√2 * db)) *
          ((sa / (√2 * da)) ^ 2 + (sb / (√2 * db)) ^ 2)) /
      (1 + (sa / (√2 * da)) ^ 2 * (sb / (√2 * db)) ^ 2) ^ 2 =
      4 * (ca * cb * (4 * da ^ 2 * db ^ 2 - sa ^ 2 * sb ^ 2) -
          2 * sa * sb * da * db * (sa ^ 2 * db ^ 2 + sb ^ 2 * da ^ 2)) /
        (4 * da ^ 2 * db ^ 2 + sa ^ 2 * sb ^ 2) ^ 2 := by
    have h1 : (sa / (√2 * da)) ^ 2 = sa ^ 2 / (2 * da ^ 2) := by
      rw [div_pow, mul_pow, hsq2]
    have h2 : (sb / (√2 * db)) ^ 2 = sb ^ 2 / (2 * db ^ 2) := by
      rw [div_pow, mul_pow, hsq2]
    have h3 : 2 * (sa / (√2 * da)) * (sb / (√2 * db)) = sa * sb / (da * db) := by
      calc 2 * (sa / (√2 * da)) * (sb / (√2 * db))
          = 2 * (sa * sb) / ((√2) ^ 2 * da * db) := by ring
        _ = sa * sb / (da * db) := by rw [hsq2]; ring
    rw [h1, h2, h3]
    field_simp [hda, hdb, hda2_db2, hsum_ne]
    ring
  rw [hR_eq]
  field_simp [hden_k, hnum_dn_ne, hsum_ne]
  have hden2 : da * db * 2 - ca * cb * sa * sb ≠ 0 := by
    intro h
    apply hnum_dn_ne
    linear_combination (1 / 2 : ℝ) * h
  rw [div_eq_iff (pow_ne_zero 2 hden2)]
  have hsq_dn : (da * db * 2 - ca * cb * sa * sb) ^ 2 =
      4 * (da ^ 2 * db ^ 2 - sa * sb * ca * cb * (da * db) +
        1 / 4 * sa ^ 2 * sb ^ 2 * ca ^ 2 * cb ^ 2) := by ring
  have hdna3 : da ^ 3 = (1 - 1 / 2 * sa ^ 2) * da := by linear_combination da * hdna
  have hdnb3 : db ^ 3 = (1 - 1 / 2 * sb ^ 2) * db := by linear_combination db * hdnb
  have hdna4 : da ^ 4 = (1 - 1 / 2 * sa ^ 2) ^ 2 := by
    linear_combination (da ^ 2 + 1 - 1 / 2 * sa ^ 2) * hdna
  have hdnb4 : db ^ 4 = (1 - 1 / 2 * sb ^ 2) ^ 2 := by
    linear_combination (db ^ 2 + 1 - 1 / 2 * sb ^ 2) * hdnb
  have hdna5 : da ^ 5 = (1 - 1 / 2 * sa ^ 2) ^ 2 * da := by
    linear_combination (da ^ 3 + (1 - 1 / 2 * sa ^ 2) * da) * hdna
  have hdnb5 : db ^ 5 = (1 - 1 / 2 * sb ^ 2) ^ 2 * db := by
    linear_combination (db ^ 3 + (1 - 1 / 2 * sb ^ 2) * db) * hdnb
  have hsca3 : ca ^ 3 = (1 - sa ^ 2) * ca := by linear_combination ca * hsca
  have hscb3 : cb ^ 3 = (1 - sb ^ 2) * cb := by linear_combination cb * hscb
  rw [hsq_dn]
  ring_nf
  simp only [hdna5, hdna4, hdna3, hdna, hdnb5, hdnb4, hdnb3, hdnb, hsca3, hsca, hscb3, hscb]
  ring

private lemma lemniscateSinDeriv_two_mul_real (x : ℝ) :
    lemniscateSinDeriv (2 * x) =
      (1 - 6 * lemniscateSin x ^ 4 + lemniscateSin x ^ 8) / (1 + lemniscateSin x ^ 4) ^ 2 := by
  have h := lemniscateSinDeriv_add_real x x
  rw [← two_mul] at h
  rw [h]
  have hden1 : (1 + lemniscateSin x ^ 2 * lemniscateSin x ^ 2) ^ 2 ≠ 0 := by positivity
  have hden2 : (1 + lemniscateSin x ^ 4) ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 hden2, ← sq (lemniscateSinDeriv x), lemniscateSinDeriv_sq x]
  ring

private lemma complex_I_pow_three : Complex.I ^ 3 = -Complex.I := by
  linear_combination Complex.I * Complex.I_sq

private lemma complex_I_pow_four : Complex.I ^ 4 = 1 := by
  calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [Complex.I_sq]
    _ = 1 := by norm_num

private lemma complex_mul_pair (x1 y1 x2 y2 : ℂ) :
    (x1 + Complex.I * y1) * (x2 + Complex.I * y2) =
      (x1 * x2 - y1 * y2) + Complex.I * (x1 * y2 + y1 * x2) := by
  linear_combination (y1 * y2) * Complex.I_sq

private lemma complex_sq_pair (x y : ℂ) :
    (x + Complex.I * y) ^ 2 = (x ^ 2 - y ^ 2) + Complex.I * (2 * x * y) := by
  rw [sq, complex_mul_pair]
  ring

private lemma complex_eq_of_re_im_poly {a b c d : ℂ} (hre : a = c) (him : b = d) :
    a + Complex.I * b = c + Complex.I * d := by
  rw [hre, him]

private lemma complex_lin_comb_pow_two (a ap b bp : ℂ)
    (hap : ap ^ 2 = 1 - a ^ 4) (hbp : bp ^ 2 = 1 - b ^ 4) :
    (a * bp + Complex.I * b * ap) ^ 2 =
      (a ^ 2 * (1 - b ^ 4) - b ^ 2 * (1 - a ^ 4)) + Complex.I * (2 * a * b * (ap * bp)) := by
  calc (a * bp + Complex.I * b * ap) ^ 2
      = (a ^ 2 * bp ^ 2 - b ^ 2 * ap ^ 2) + Complex.I * (2 * a * b * (ap * bp)) := by
          linear_combination (b ^ 2 * ap ^ 2) * Complex.I_sq
    _ = (a ^ 2 * (1 - b ^ 4) - b ^ 2 * (1 - a ^ 4)) + Complex.I * (2 * a * b * (ap * bp)) := by
          rw [hap, hbp]

private lemma complex_lin_comb_pow_four (a ap b bp : ℂ)
    (hap : ap ^ 2 = 1 - a ^ 4) (hbp : bp ^ 2 = 1 - b ^ 4) :
    (a * bp + Complex.I * b * ap) ^ 4 =
      (a ^ 4 * (1 - b ^ 4) ^ 2 - 6 * a ^ 2 * b ^ 2 * (1 - a ^ 4) * (1 - b ^ 4) +
        b ^ 4 * (1 - a ^ 4) ^ 2) +
      Complex.I * (4 * a * b * (a ^ 2 * (1 - b ^ 4) - b ^ 2 * (1 - a ^ 4))) * (ap * bp) := by
  have hap4 : ap ^ 4 = (1 - a ^ 4) ^ 2 := by linear_combination (ap ^ 2 + 1 - a ^ 4) * hap
  have hbp4 : bp ^ 4 = (1 - b ^ 4) ^ 2 := by linear_combination (bp ^ 2 + 1 - b ^ 4) * hbp
  calc (a * bp + Complex.I * b * ap) ^ 4
      = a ^ 4 * bp ^ 4 + 4 * Complex.I * a ^ 3 * b * bp ^ 2 * (ap * bp) +
          6 * Complex.I ^ 2 * a ^ 2 * b ^ 2 * ap ^ 2 * bp ^ 2 +
          4 * Complex.I ^ 3 * a * b ^ 3 * ap ^ 2 * (ap * bp) + Complex.I ^ 4 * b ^ 4 * ap ^ 4 := by
          ring
    _ = _ := by
          rw [hap4, hbp4, hap, hbp, complex_I_pow_four, complex_I_pow_three, Complex.I_sq]; ring

private lemma poly_doubling_num_identity (a ap b bp : ℂ)
    (hap : ap ^ 2 = 1 - a ^ 4) (hbp : bp ^ 2 = 1 - b ^ 4) :
    (2 * a * ap * (1 + a ^ 4) * (1 - 6 * b ^ 4 + b ^ 8) +
      2 * Complex.I * b * bp * (1 + b ^ 4) * (1 - 6 * a ^ 4 + a ^ 8)) *
      ((1 - a ^ 2 * b ^ 2) ^ 4 + (a * bp + Complex.I * b * ap) ^ 4) =
      2 * (a * bp + Complex.I * b * ap) *
        (ap * bp * (1 + a ^ 2 * b ^ 2) - 2 * Complex.I * a * b * (a ^ 2 - b ^ 2)) *
        (1 - a ^ 2 * b ^ 2) *
        ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 - 16 * a ^ 2 * ap ^ 2 * b ^ 2 * bp ^ 2) := by
  rw [complex_lin_comb_pow_four a ap b bp hap hbp, hap, hbp]
  set u : ℂ := ap * bp
  have hu2 : u ^ 2 = (1 - a ^ 4) * (1 - b ^ 4) := by
    dsimp [u]; linear_combination bp ^ 2 * hap + (1 - a ^ 4) * hbp
  set L1 : ℂ := 2 * a * (1 + a ^ 4) * (1 - 6 * b ^ 4 + b ^ 8) * ap
  set L2 : ℂ := 2 * b * (1 + b ^ 4) * (1 - 6 * a ^ 4 + a ^ 8) * bp
  set M1 : ℂ := (1 - a ^ 2 * b ^ 2) ^ 4 +
    (a ^ 4 * (1 - b ^ 4) ^ 2 - 6 * a ^ 2 * b ^ 2 * (1 - a ^ 4) * (1 - b ^ 4) +
      b ^ 4 * (1 - a ^ 4) ^ 2)
  set M2 : ℂ := 4 * a * b * (a ^ 2 * (1 - b ^ 4) - b ^ 2 * (1 - a ^ 4)) * u
  set R1 : ℂ := a * bp * u * (1 + a ^ 2 * b ^ 2) + 2 * b * ap * a * b * (a ^ 2 - b ^ 2)
  set I1 : ℂ := b * ap * u * (1 + a ^ 2 * b ^ 2) - 2 * a * bp * a * b * (a ^ 2 - b ^ 2)
  set K : ℂ := 2 * (1 - a ^ 2 * b ^ 2) *
    ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 - 16 * a ^ 2 * (1 - a ^ 4) * b ^ 2 * (1 - b ^ 4))
  have hlhs : (2 * a * ap * (1 + a ^ 4) * (1 - 6 * b ^ 4 + b ^ 8) +
      2 * Complex.I * b * bp * (1 + b ^ 4) * (1 - 6 * a ^ 4 + a ^ 8)) *
      ((1 - a ^ 2 * b ^ 2) ^ 4 +
        ((a ^ 4 * (1 - b ^ 4) ^ 2 - 6 * a ^ 2 * b ^ 2 * (1 - a ^ 4) * (1 - b ^ 4) +
          b ^ 4 * (1 - a ^ 4) ^ 2) +
        Complex.I * (4 * a * b * (a ^ 2 * (1 - b ^ 4) - b ^ 2 * (1 - a ^ 4))) * u)) =
      (L1 * M1 - L2 * M2) + Complex.I * (L1 * M2 + L2 * M1) := by
    rw [show 2 * a * ap * (1 + a ^ 4) * (1 - 6 * b ^ 4 + b ^ 8) +
        2 * Complex.I * b * bp * (1 + b ^ 4) * (1 - 6 * a ^ 4 + a ^ 8) =
        L1 + Complex.I * L2 by dsimp [L1, L2]; ring,
      show (1 - a ^ 2 * b ^ 2) ^ 4 +
        ((a ^ 4 * (1 - b ^ 4) ^ 2 - 6 * a ^ 2 * b ^ 2 * (1 - a ^ 4) * (1 - b ^ 4) +
          b ^ 4 * (1 - a ^ 4) ^ 2) +
        Complex.I * (4 * a * b * (a ^ 2 * (1 - b ^ 4) - b ^ 2 * (1 - a ^ 4))) * u) =
        M1 + Complex.I * M2 by dsimp [M1, M2]; ring,
      complex_mul_pair]
  have hrhs : 2 * (a * bp + Complex.I * b * ap) *
      (u * (1 + a ^ 2 * b ^ 2) - 2 * Complex.I * a * b * (a ^ 2 - b ^ 2)) *
      (1 - a ^ 2 * b ^ 2) *
      ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 - 16 * a ^ 2 * (1 - a ^ 4) * b ^ 2 * (1 - b ^ 4)) =
      (R1 * K) + Complex.I * (I1 * K) := by
    have hprod : (a * bp + Complex.I * b * ap) *
        (u * (1 + a ^ 2 * b ^ 2) - 2 * Complex.I * a * b * (a ^ 2 - b ^ 2)) =
        R1 + Complex.I * I1 := by
      rw [show a * bp + Complex.I * b * ap = (a * bp) + Complex.I * (b * ap) by ring,
        show u * (1 + a ^ 2 * b ^ 2) - 2 * Complex.I * a * b * (a ^ 2 - b ^ 2) =
          (u * (1 + a ^ 2 * b ^ 2)) + Complex.I * (-2 * a * b * (a ^ 2 - b ^ 2)) by ring,
        complex_mul_pair]
      dsimp [R1, I1]
      ring
    calc 2 * (a * bp + Complex.I * b * ap) *
          (u * (1 + a ^ 2 * b ^ 2) - 2 * Complex.I * a * b * (a ^ 2 - b ^ 2)) *
          (1 - a ^ 2 * b ^ 2) *
          ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 - 16 * a ^ 2 * (1 - a ^ 4) * b ^ 2 * (1 - b ^ 4))
        = ((a * bp + Complex.I * b * ap) *
            (u * (1 + a ^ 2 * b ^ 2) - 2 * Complex.I * a * b * (a ^ 2 - b ^ 2))) * K := by
            dsimp [K]; ring
      _ = (R1 + Complex.I * I1) * K := by rw [hprod]
      _ = (R1 * K) + Complex.I * (I1 * K) := by ring
  rw [hlhs, hrhs]
  have hu_bp : bp * u = ap * (1 - b ^ 4) := by dsimp [u]; linear_combination ap * hbp
  have hu_ap : ap * u = bp * (1 - a ^ 4) := by dsimp [u]; linear_combination bp * hap
  apply complex_eq_of_re_im_poly
  · have hL2M2 : L2 * M2 = 2 * b * (1 + b ^ 4) * (1 - 6 * a ^ 4 + a ^ 8) *
        (4 * a * b * (a ^ 2 * (1 - b ^ 4) - b ^ 2 * (1 - a ^ 4))) * (ap * (1 - b ^ 4)) := by
      calc L2 * M2 = 2 * b * (1 + b ^ 4) * (1 - 6 * a ^ 4 + a ^ 8) *
            (4 * a * b * (a ^ 2 * (1 - b ^ 4) - b ^ 2 * (1 - a ^ 4))) * (bp * u) := by
            dsimp [L2, M2]; ring
        _ = _ := by rw [hu_bp]
    have hR1K : R1 * K = (a * (1 + a ^ 2 * b ^ 2) * (ap * (1 - b ^ 4)) +
        2 * b * ap * a * b * (a ^ 2 - b ^ 2)) * K := by
      calc R1 * K = (a * (1 + a ^ 2 * b ^ 2) * (bp * u) +
            2 * b * ap * a * b * (a ^ 2 - b ^ 2)) * K := by dsimp [R1]; ring
        _ = _ := by rw [hu_bp]
    rw [hL2M2, hR1K]
    dsimp [L1, M1, K]
    ring
  · have hL1M2 : L1 * M2 = 2 * a * (1 + a ^ 4) * (1 - 6 * b ^ 4 + b ^ 8) *
        (4 * a * b * (a ^ 2 * (1 - b ^ 4) - b ^ 2 * (1 - a ^ 4))) * (bp * (1 - a ^ 4)) := by
      calc L1 * M2 = 2 * a * (1 + a ^ 4) * (1 - 6 * b ^ 4 + b ^ 8) *
            (4 * a * b * (a ^ 2 * (1 - b ^ 4) - b ^ 2 * (1 - a ^ 4))) * (ap * u) := by
            dsimp [L1, M2]; ring
        _ = _ := by rw [hu_ap]
    have hI1K : I1 * K = (b * (1 + a ^ 2 * b ^ 2) * (bp * (1 - a ^ 4)) -
        2 * a * bp * a * b * (a ^ 2 - b ^ 2)) * K := by
      calc I1 * K = (b * (1 + a ^ 2 * b ^ 2) * (ap * u) -
            2 * a * bp * a * b * (a ^ 2 - b ^ 2)) * K := by dsimp [I1]; ring
        _ = _ := by rw [hu_ap]
    rw [hL1M2, hI1K]
    dsimp [L2, M1, K]
    ring

private lemma poly_deriv_doubling_identity (a ap b bp : ℂ)
    (hap : ap ^ 2 = 1 - a ^ 4) (hbp : bp ^ 2 = 1 - b ^ 4) :
    ((1 - 6 * a ^ 4 + a ^ 8) * (1 - 6 * b ^ 4 + b ^ 8) *
        ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 + 16 * a ^ 2 * ap ^ 2 * b ^ 2 * bp ^ 2) -
      32 * Complex.I * a * ap * (1 + a ^ 4) * b * bp * (1 + b ^ 4) *
        (a ^ 2 * ap ^ 2 * (1 + b ^ 4) ^ 2 - b ^ 2 * bp ^ 2 * (1 + a ^ 4) ^ 2)) *
      ((1 - a ^ 2 * b ^ 2) ^ 4 + (a * bp + Complex.I * b * ap) ^ 4) ^ 2 =
      ((1 - a ^ 2 * b ^ 2) ^ 8 - 6 * (1 - a ^ 2 * b ^ 2) ^ 4 * (a * bp + Complex.I * b * ap) ^ 4 +
        (a * bp + Complex.I * b * ap) ^ 8) *
        ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 - 16 * a ^ 2 * ap ^ 2 * b ^ 2 * bp ^ 2) ^ 2 := by
  rw [show (a * bp + Complex.I * b * ap) ^ 8 = ((a * bp + Complex.I * b * ap) ^ 4) ^ 2 by ring,
    complex_lin_comb_pow_four a ap b bp hap hbp, hap, hbp]
  set u : ℂ := ap * bp
  have hu2 : u ^ 2 = (1 - a ^ 4) * (1 - b ^ 4) := by
    dsimp [u]; linear_combination bp ^ 2 * hap + (1 - a ^ 4) * hbp
  set X : ℂ := (1 - a ^ 2 * b ^ 2) ^ 4 +
    (a ^ 4 * (1 - b ^ 4) ^ 2 - 6 * a ^ 2 * b ^ 2 * (1 - a ^ 4) * (1 - b ^ 4) +
      b ^ 4 * (1 - a ^ 4) ^ 2)
  set Y : ℂ := 4 * a * b * (a ^ 2 * (1 - b ^ 4) - b ^ 2 * (1 - a ^ 4))
  set R1 : ℂ := (1 - 6 * a ^ 4 + a ^ 8) * (1 - 6 * b ^ 4 + b ^ 8) *
    ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 + 16 * a ^ 2 * (1 - a ^ 4) * b ^ 2 * (1 - b ^ 4))
  set I1 : ℂ := 32 * (a * b * u) * (1 + a ^ 4) * (1 + b ^ 4) *
    (a ^ 2 * (1 - a ^ 4) * (1 + b ^ 4) ^ 2 - b ^ 2 * (1 - b ^ 4) * (1 + a ^ 4) ^ 2)
  set R2 : ℂ := X ^ 2 - (Y * u) ^ 2
  set I2 : ℂ := 2 * X * Y * u
  set P0 : ℂ := a ^ 4 * (1 - b ^ 4) ^ 2 -
    6 * a ^ 2 * b ^ 2 * (1 - a ^ 4) * (1 - b ^ 4) + b ^ 4 * (1 - a ^ 4) ^ 2
  set C0 : ℂ := ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 -
    16 * a ^ 2 * (1 - a ^ 4) * b ^ 2 * (1 - b ^ 4)) ^ 2
  have hlhs : ((1 - 6 * a ^ 4 + a ^ 8) * (1 - 6 * b ^ 4 + b ^ 8) *
        ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 + 16 * a ^ 2 * (1 - a ^ 4) * b ^ 2 * (1 - b ^ 4)) -
      32 * Complex.I * a * ap * (1 + a ^ 4) * b * bp * (1 + b ^ 4) *
        (a ^ 2 * (1 - a ^ 4) * (1 + b ^ 4) ^ 2 - b ^ 2 * (1 - b ^ 4) * (1 + a ^ 4) ^ 2)) *
      ((1 - a ^ 2 * b ^ 2) ^ 4 + (P0 + Complex.I * Y * u)) ^ 2 =
      (R1 * R2 + I1 * I2) + Complex.I * (R1 * I2 - I1 * R2) := by
    rw [show (1 - 6 * a ^ 4 + a ^ 8) * (1 - 6 * b ^ 4 + b ^ 8) *
          ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 + 16 * a ^ 2 * (1 - a ^ 4) * b ^ 2 * (1 - b ^ 4)) -
        32 * Complex.I * a * ap * (1 + a ^ 4) * b * bp * (1 + b ^ 4) *
          (a ^ 2 * (1 - a ^ 4) * (1 + b ^ 4) ^ 2 - b ^ 2 * (1 - b ^ 4) * (1 + a ^ 4) ^ 2) =
        R1 + Complex.I * (-I1) by dsimp [R1, I1, u]; ring,
      show (1 - a ^ 2 * b ^ 2) ^ 4 + (P0 + Complex.I * Y * u) = X + Complex.I * (Y * u) by
        dsimp [X, P0]; ring,
      complex_sq_pair,
      show X ^ 2 - (Y * u) ^ 2 + Complex.I * (2 * X * (Y * u)) = R2 + Complex.I * I2 by
        dsimp [R2, I2]; ring,
      complex_mul_pair]
    ring
  have hrhs : ((1 - a ^ 2 * b ^ 2) ^ 8 - 6 * (1 - a ^ 2 * b ^ 2) ^ 4 * (P0 + Complex.I * Y * u) +
      (P0 + Complex.I * Y * u) ^ 2) * C0 =
      (((1 - a ^ 2 * b ^ 2) ^ 8 - 6 * (1 - a ^ 2 * b ^ 2) ^ 4 * P0 +
        (P0 ^ 2 - (Y * u) ^ 2)) * C0) +
      Complex.I * ((-6 * (1 - a ^ 2 * b ^ 2) ^ 4 * Y * u + 2 * P0 * Y * u) * C0) := by
    rw [show P0 + Complex.I * Y * u = P0 + Complex.I * (Y * u) by ring, complex_sq_pair]
    ring
  rw [hlhs, hrhs]
  set A : ℂ := a ^ 2
  set B : ℂ := b ^ 2
  set W : ℂ := a * b * u
  have hW2 : W ^ 2 = A * B * (1 - A ^ 2) * (1 - B ^ 2) := by
    dsimp [W, A, B]
    calc (a * b * u) ^ 2 = a ^ 2 * b ^ 2 * u ^ 2 := by ring
      _ = a ^ 2 * b ^ 2 * ((1 - a ^ 4) * (1 - b ^ 4)) := by rw [hu2]
      _ = _ := by ring
  have hpow : a ^ 4 = A ^ 2 ∧ b ^ 4 = B ^ 2 ∧ a ^ 8 = A ^ 4 ∧ b ^ 8 = B ^ 4 :=
    ⟨by dsimp [A]; ring, by dsimp [B]; ring, by dsimp [A]; ring, by dsimp [B]; ring⟩
  have hsq : a ^ 2 = A ∧ b ^ 2 = B := ⟨rfl, rfl⟩
  apply complex_eq_of_re_im_poly
  · dsimp [R1, I1, R2, I2, X, Y, P0, C0]
    have hYu2 : (4 * a * b * (a ^ 2 * (1 - b ^ 4) - b ^ 2 * (1 - a ^ 4)) * u) ^ 2 =
        16 * W ^ 2 * (A * (1 - B ^ 2) - B * (1 - A ^ 2)) ^ 2 := by
      dsimp [W, A, B]; ring
    have hI1I2 : 32 * (a * b * u) * (1 + a ^ 4) * (1 + b ^ 4) *
        (a ^ 2 * (1 - a ^ 4) * (1 + b ^ 4) ^ 2 - b ^ 2 * (1 - b ^ 4) * (1 + a ^ 4) ^ 2) *
        (2 * ((1 - a ^ 2 * b ^ 2) ^ 4 +
          (a ^ 4 * (1 - b ^ 4) ^ 2 - 6 * a ^ 2 * b ^ 2 * (1 - a ^ 4) * (1 - b ^ 4) +
            b ^ 4 * (1 - a ^ 4) ^ 2)) *
          (4 * a * b * (a ^ 2 * (1 - b ^ 4) - b ^ 2 * (1 - a ^ 4))) * u) =
        256 * W ^ 2 * (1 + A ^ 2) * (1 + B ^ 2) *
          (A * (1 - A ^ 2) * (1 + B ^ 2) ^ 2 - B * (1 - B ^ 2) * (1 + A ^ 2) ^ 2) *
          ((1 - A * B) ^ 4 + (A ^ 2 * (1 - B ^ 2) ^ 2 -
            6 * A * B * (1 - A ^ 2) * (1 - B ^ 2) + B ^ 2 * (1 - A ^ 2) ^ 2)) *
          (A * (1 - B ^ 2) - B * (1 - A ^ 2)) := by
      dsimp [W, A, B]; ring
    rw [hYu2, hI1I2, hW2, hpow.1, hpow.2.1, hpow.2.2.1, hpow.2.2.2, hsq.1, hsq.2]
    ring
  · dsimp [R1, I1, R2, I2, X, Y, P0, C0]
    rw [hsq.1, hsq.2, hpow.1, hpow.2.1, hpow.2.2.1, hpow.2.2.2]
    have hW_eq : a * b * u = W := rfl
    have hY1 : 2 * ((1 - A * B) ^ 4 +
          (A ^ 2 * (1 - B ^ 2) ^ 2 - 6 * A * B * (1 - A ^ 2) * (1 - B ^ 2) +
            B ^ 2 * (1 - A ^ 2) ^ 2)) *
        (4 * a * b * (A * (1 - B ^ 2) - B * (1 - A ^ 2))) * u =
        8 * W * ((1 - A * B) ^ 4 +
          (A ^ 2 * (1 - B ^ 2) ^ 2 - 6 * A * B * (1 - A ^ 2) * (1 - B ^ 2) +
            B ^ 2 * (1 - A ^ 2) ^ 2)) *
        (A * (1 - B ^ 2) - B * (1 - A ^ 2)) := by
      rw [← hW_eq]; ring
    have hY2 : -6 * (1 - A * B) ^ 4 * (4 * a * b * (A * (1 - B ^ 2) - B * (1 - A ^ 2))) * u =
        -24 * W * (1 - A * B) ^ 4 * (A * (1 - B ^ 2) - B * (1 - A ^ 2)) := by
      rw [← hW_eq]; ring
    have hY3 : 2 * (A ^ 2 * (1 - B ^ 2) ^ 2 - 6 * A * B * (1 - A ^ 2) * (1 - B ^ 2) +
          B ^ 2 * (1 - A ^ 2) ^ 2) *
        (4 * a * b * (A * (1 - B ^ 2) - B * (1 - A ^ 2))) * u =
        8 * W * (A ^ 2 * (1 - B ^ 2) ^ 2 - 6 * A * B * (1 - A ^ 2) * (1 - B ^ 2) +
          B ^ 2 * (1 - A ^ 2) ^ 2) *
        (A * (1 - B ^ 2) - B * (1 - A ^ 2)) := by
      rw [← hW_eq]; ring
    have hI1_eq : 32 * (a * b * u) * (1 + A ^ 2) * (1 + B ^ 2) *
        (A * (1 - A ^ 2) * (1 + B ^ 2) ^ 2 - B * (1 - B ^ 2) * (1 + A ^ 2) ^ 2) =
        32 * W * (1 + A ^ 2) * (1 + B ^ 2) *
          (A * (1 - A ^ 2) * (1 + B ^ 2) ^ 2 - B * (1 - B ^ 2) * (1 + A ^ 2) ^ 2) := by
      rw [hW_eq]
    rw [hY1, hY2, hY3, hI1_eq]
    ring_nf
    simp only [hu2, hpow.1, hpow.2.1, hsq.1, hsq.2]
    clear_value W A B
    ring

private lemma poly_add_real_part (a1 a1p b1 b1p a2 a2p b2 b2p : ℂ)
    (ha1p : a1p ^ 2 = 1 - a1 ^ 4) (hb1p : b1p ^ 2 = 1 - b1 ^ 4)
    (ha2p : a2p ^ 2 = 1 - a2 ^ 4) (hb2p : b2p ^ 2 = 1 - b2 ^ 4) :
    ((a1 * a2p + a2 * a1p) * (1 + a1 ^ 2 * a2 ^ 2) *
        (b1p * b2p * (1 - b1 ^ 2 * b2 ^ 2) - 2 * b1 * b2 * (b1 ^ 2 + b2 ^ 2))) *
      ((1 - a1 ^ 2 * b1 ^ 2) ^ 2 * (1 - a2 ^ 2 * b2 ^ 2) ^ 2 +
        (a1 ^ 2 * (1 - b1 ^ 4) - b1 ^ 2 * (1 - a1 ^ 4)) *
          (a2 ^ 2 * (1 - b2 ^ 4) - b2 ^ 2 * (1 - a2 ^ 4)) -
        4 * a1 * b1 * a2 * b2 * (a1p * a2p) * (b1p * b2p)) -
    ((b1 * b2p + b2 * b1p) * (1 + b1 ^ 2 * b2 ^ 2) *
        (a1p * a2p * (1 - a1 ^ 2 * a2 ^ 2) - 2 * a1 * a2 * (a1 ^ 2 + a2 ^ 2))) *
      ((a1 ^ 2 * (1 - b1 ^ 4) - b1 ^ 2 * (1 - a1 ^ 4)) * (2 * a2 * b2 * (a2p * b2p)) +
        2 * a1 * b1 * (a1p * b1p) * (a2 ^ 2 * (1 - b2 ^ 4) - b2 ^ 2 * (1 - a2 ^ 4))) =
    ((1 - a1 ^ 2 * b1 ^ 2) *
        (a1 * b1p * (a2p * b2p) * (1 + a2 ^ 2 * b2 ^ 2) +
          2 * b1 * a1p * a2 * b2 * (a2 ^ 2 - b2 ^ 2)) +
      (1 - a2 ^ 2 * b2 ^ 2) *
        (a2 * b2p * (a1p * b1p) * (1 + a1 ^ 2 * b1 ^ 2) +
          2 * b2 * a2p * a1 * b1 * (a1 ^ 2 - b1 ^ 2))) *
      ((1 + a1 ^ 2 * a2 ^ 2) ^ 2 * (1 + b1 ^ 2 * b2 ^ 2) ^ 2 -
        (a1 ^ 2 * (1 - a2 ^ 4) + a2 ^ 2 * (1 - a1 ^ 4) + 2 * a1 * a2 * (a1p * a2p)) *
          (b1 ^ 2 * (1 - b2 ^ 4) + b2 ^ 2 * (1 - b1 ^ 4) + 2 * b1 * b2 * (b1p * b2p))) := by
  set A1 : ℂ := 1 - a1 ^ 4
  set B1 : ℂ := 1 - b1 ^ 4
  set A2 : ℂ := 1 - a2 ^ 4
  set B2 : ℂ := 1 - b2 ^ 4
  set U2 : ℂ := 1 + a1 ^ 2 * a2 ^ 2
  set V2 : ℂ := 1 + b1 ^ 2 * b2 ^ 2
  set D1 : ℂ := 1 - a1 ^ 2 * b1 ^ 2
  set D2 : ℂ := 1 - a2 ^ 2 * b2 ^ 2
  set C1 : ℂ := a1 ^ 2 * B1 - b1 ^ 2 * A1
  set C2 : ℂ := a2 ^ 2 * B2 - b2 ^ 2 * A2
  set K1 : ℂ := D1 ^ 2 * D2 ^ 2 + C1 * C2
  set Asum : ℂ := a1 ^ 2 * A2 + a2 ^ 2 * A1
  set Bsum : ℂ := b1 ^ 2 * B2 + b2 ^ 2 * B1
  set K2 : ℂ := U2 ^ 2 * V2 ^ 2 - Asum * Bsum
  set Sa : ℂ := 2 * a1 * a2 * (a1 ^ 2 + a2 ^ 2)
  set Sb : ℂ := 2 * b1 * b2 * (b1 ^ 2 + b2 ^ 2)
  set Q1 : ℂ := 2 * b1 * a2 * b2 * (a2 ^ 2 - b2 ^ 2)
  set Q2 : ℂ := 2 * b2 * a1 * b1 * (a1 ^ 2 - b1 ^ 2)
  set Da : ℂ := 1 - a1 ^ 2 * a2 ^ 2
  set Db : ℂ := 1 - b1 ^ 2 * b2 ^ 2
  set E1 : ℂ := 1 + a2 ^ 2 * b2 ^ 2
  set E2 : ℂ := 1 + a1 ^ 2 * b1 ^ 2
  set c : ℂ := 4 * a1 * b1 * a2 * b2
  set p1 : ℂ := 2 * a1 * b1 * C2
  set p2 : ℂ := 2 * a2 * b2 * C1
  set da : ℂ := 2 * a1 * a2
  set db : ℂ := 2 * b1 * b2
  set k0 : ℂ := K2
  set ka : ℂ := -da * Bsum
  set kb : ℂ := -Asum * db
  set kab : ℂ := -da * db
  set L1 : ℂ :=
    U2 * (-a2 * Sb * K1 - a1 * A2 * Db * c * B1 * B2) -
      V2 * (-b2 * B1 * Sa * p1 + b1 * B2 * Da * A2 * p2)
  set L2 : ℂ :=
    U2 * (-a1 * Sb * K1 - a2 * A1 * Db * c * B1 * B2) -
      V2 * (-b1 * B2 * Sa * p2 + b2 * B1 * Da * A1 * p1)
  set L3 : ℂ :=
    U2 * (a2 * Db * K1 + a1 * A2 * Sb * c) - V2 * (-b1 * Sa * p1 + b2 * Da * A2 * p2)
  set L4 : ℂ :=
    U2 * (a1 * Db * K1 + a2 * A1 * Sb * c) - V2 * (-b2 * Sa * p2 + b1 * Da * A1 * p1)
  set R1 : ℂ :=
    D1 * Q1 * k0 + D2 * Q2 * ka * A2 + D2 * a2 * E2 * kb * B1 * B2 +
      D1 * a1 * E1 * kab * A2 * B1 * B2
  set R2 : ℂ :=
    D2 * Q2 * k0 + D1 * Q1 * ka * A1 + D1 * a1 * E1 * kb * B1 * B2 +
      D2 * a2 * E2 * kab * A1 * B1 * B2
  set R3 : ℂ :=
    D2 * a2 * E2 * k0 + D1 * a1 * E1 * ka * A2 + D1 * Q1 * kb + D2 * Q2 * kab * A2
  set R4 : ℂ :=
    D1 * a1 * E1 * k0 + D2 * a2 * E2 * ka * A1 + D2 * Q2 * kb + D1 * Q1 * kab * A1
  have hL_id :
      ((a1 * a2p + a2 * a1p) * U2 * (b1p * b2p * Db - Sb)) *
        (K1 - c * (a1p * a2p) * (b1p * b2p)) -
      ((b1 * b2p + b2 * b1p) * V2 * (a1p * a2p * Da - Sa)) *
        (C1 * (2 * a2 * b2 * (a2p * b2p)) + 2 * a1 * b1 * (a1p * b1p) * C2) =
      L1 * a1p + L2 * a2p + L3 * (a1p * b1p * b2p) + L4 * (a2p * b1p * b2p) := by
    dsimp [L1, L2, L3, L4, p1, p2]
    have ha1p' : a1p ^ 2 = A1 := ha1p
    have hb1p' : b1p ^ 2 = B1 := hb1p
    have ha2p' : a2p ^ 2 = A2 := ha2p
    have hb2p' : b2p ^ 2 = B2 := hb2p
    clear_value A1 B1 A2 B2 U2 V2 K1 Sa Sb Da Db C1 C2 c
    ring_nf
    rw [ha1p', hb1p', ha2p', hb2p']
    ring
  have hR_id :
      (D1 * (a1 * b1p * (a2p * b2p) * E1 + Q1 * a1p) +
        D2 * (a2 * b2p * (a1p * b1p) * E2 + Q2 * a2p)) *
        (U2 ^ 2 * V2 ^ 2 - (Asum + da * (a1p * a2p)) * (Bsum + db * (b1p * b2p))) =
      R1 * a1p + R2 * a2p + R3 * (a1p * b1p * b2p) + R4 * (a2p * b1p * b2p) := by
    dsimp [R1, R2, R3, R4, k0, K2, ka, kb, kab]
    have ha1p' : a1p ^ 2 = A1 := ha1p
    have hb1p' : b1p ^ 2 = B1 := hb1p
    have ha2p' : a2p ^ 2 = A2 := ha2p
    have hb2p' : b2p ^ 2 = B2 := hb2p
    clear_value A1 B1 A2 B2 U2 V2 D1 D2 E1 E2 Q1 Q2 Asum Bsum da db
    ring_nf
    rw [ha1p', hb1p', ha2p', hb2p']
    ring
  have h1 : L1 = R1 := by
    dsimp [L1, R1, k0, ka, kb, kab, c, p1, p2, da, db, K1, K2, U2, V2, D1, D2, C1, C2, Asum, Bsum,
      Sa, Sb, Q1, Q2, Da, Db, E1, E2, A1, B1, A2, B2]
    ring
  have h2 : L2 = R2 := by
    dsimp [L2, R2, k0, ka, kb, kab, c, p1, p2, da, db, K1, K2, U2, V2, D1, D2, C1, C2, Asum, Bsum,
      Sa, Sb, Q1, Q2, Da, Db, E1, E2, A1, B1, A2, B2]
    ring
  have h3 : L3 = R3 := by
    dsimp [L3, R3, k0, ka, kb, kab, c, p1, p2, da, db, K1, K2, U2, V2, D1, D2, C1, C2, Asum, Bsum,
      Sa, Sb, Q1, Q2, Da, Db, E1, E2, A1, B1, A2, B2]
    ring
  have h4 : L4 = R4 := by
    dsimp [L4, R4, k0, ka, kb, kab, c, p1, p2, da, db, K1, K2, U2, V2, D1, D2, C1, C2, Asum, Bsum,
      Sa, Sb, Q1, Q2, Da, Db, E1, E2, A1, B1, A2, B2]
    ring
  rw [show 2 * b1 * a1p * a2 * b2 * (a2 ^ 2 - b2 ^ 2) = Q1 * a1p by dsimp [Q1]; ring,
    show 2 * b2 * a2p * a1 * b1 * (a1 ^ 2 - b1 ^ 2) = Q2 * a2p by dsimp [Q2]; ring,
    hL_id, hR_id, h1, h2, h3, h4]

private lemma poly_add_identity (a1 a1p b1 b1p a2 a2p b2 b2p : ℂ)
    (ha1p : a1p ^ 2 = 1 - a1 ^ 4) (hb1p : b1p ^ 2 = 1 - b1 ^ 4)
    (ha2p : a2p ^ 2 = 1 - a2 ^ 4) (hb2p : b2p ^ 2 = 1 - b2 ^ 4) :
    ((a1 * a2p + a2 * a1p) * (1 + a1 ^ 2 * a2 ^ 2) *
        (b1p * b2p * (1 - b1 ^ 2 * b2 ^ 2) - 2 * b1 * b2 * (b1 ^ 2 + b2 ^ 2)) +
      Complex.I * (b1 * b2p + b2 * b1p) * (1 + b1 ^ 2 * b2 ^ 2) *
        (a1p * a2p * (1 - a1 ^ 2 * a2 ^ 2) - 2 * a1 * a2 * (a1 ^ 2 + a2 ^ 2))) *
      ((1 - a1 ^ 2 * b1 ^ 2) ^ 2 * (1 - a2 ^ 2 * b2 ^ 2) ^ 2 +
        (a1 * b1p + Complex.I * b1 * a1p) ^ 2 * (a2 * b2p + Complex.I * b2 * a2p) ^ 2) =
      ((1 - a1 ^ 2 * b1 ^ 2) * (a1 * b1p + Complex.I * b1 * a1p) *
          (a2p * b2p * (1 + a2 ^ 2 * b2 ^ 2) - 2 * Complex.I * a2 * b2 * (a2 ^ 2 - b2 ^ 2)) +
        (1 - a2 ^ 2 * b2 ^ 2) * (a2 * b2p + Complex.I * b2 * a2p) *
          (a1p * b1p * (1 + a1 ^ 2 * b1 ^ 2) - 2 * Complex.I * a1 * b1 * (a1 ^ 2 - b1 ^ 2))) *
        ((1 + a1 ^ 2 * a2 ^ 2) ^ 2 * (1 + b1 ^ 2 * b2 ^ 2) ^ 2 -
          (a1 * a2p + a2 * a1p) ^ 2 * (b1 * b2p + b2 * b1p) ^ 2) := by
  have hu1 := complex_lin_comb_pow_two a1 a1p b1 b1p ha1p hb1p
  have hu2 := complex_lin_comb_pow_two a2 a2p b2 b2p ha2p hb2p
  have hr1 : (1 - a1 ^ 2 * b1 ^ 2) * (a1 * b1p + Complex.I * b1 * a1p) *
      (a2p * b2p * (1 + a2 ^ 2 * b2 ^ 2) - 2 * Complex.I * a2 * b2 * (a2 ^ 2 - b2 ^ 2)) =
      (1 - a1 ^ 2 * b1 ^ 2) * (a1 * b1p * (a2p * b2p) * (1 + a2 ^ 2 * b2 ^ 2) +
        2 * b1 * a1p * a2 * b2 * (a2 ^ 2 - b2 ^ 2)) +
      Complex.I * ((1 - a1 ^ 2 * b1 ^ 2) * (b1 * a1p * (a2p * b2p) * (1 + a2 ^ 2 * b2 ^ 2) -
        2 * a1 * b1p * a2 * b2 * (a2 ^ 2 - b2 ^ 2))) := by
    rw [show (1 - a1 ^ 2 * b1 ^ 2) * (a1 * b1p + Complex.I * b1 * a1p) =
        ((1 - a1 ^ 2 * b1 ^ 2) * (a1 * b1p)) +
          Complex.I * ((1 - a1 ^ 2 * b1 ^ 2) * (b1 * a1p)) by ring,
      show a2p * b2p * (1 + a2 ^ 2 * b2 ^ 2) - 2 * Complex.I * a2 * b2 * (a2 ^ 2 - b2 ^ 2) =
        (a2p * b2p * (1 + a2 ^ 2 * b2 ^ 2)) +
          Complex.I * (-2 * a2 * b2 * (a2 ^ 2 - b2 ^ 2)) by ring,
      complex_mul_pair]
    ring
  have hr2 : (1 - a2 ^ 2 * b2 ^ 2) * (a2 * b2p + Complex.I * b2 * a2p) *
      (a1p * b1p * (1 + a1 ^ 2 * b1 ^ 2) - 2 * Complex.I * a1 * b1 * (a1 ^ 2 - b1 ^ 2)) =
      (1 - a2 ^ 2 * b2 ^ 2) * (a2 * b2p * (a1p * b1p) * (1 + a1 ^ 2 * b1 ^ 2) +
        2 * b2 * a2p * a1 * b1 * (a1 ^ 2 - b1 ^ 2)) +
      Complex.I * ((1 - a2 ^ 2 * b2 ^ 2) * (b2 * a2p * (a1p * b1p) * (1 + a1 ^ 2 * b1 ^ 2) -
        2 * a2 * b2p * a1 * b1 * (a1 ^ 2 - b1 ^ 2))) := by
    rw [show (1 - a2 ^ 2 * b2 ^ 2) * (a2 * b2p + Complex.I * b2 * a2p) =
        ((1 - a2 ^ 2 * b2 ^ 2) * (a2 * b2p)) +
          Complex.I * ((1 - a2 ^ 2 * b2 ^ 2) * (b2 * a2p)) by ring,
      show a1p * b1p * (1 + a1 ^ 2 * b1 ^ 2) - 2 * Complex.I * a1 * b1 * (a1 ^ 2 - b1 ^ 2) =
        (a1p * b1p * (1 + a1 ^ 2 * b1 ^ 2)) +
          Complex.I * (-2 * a1 * b1 * (a1 ^ 2 - b1 ^ 2)) by ring,
      complex_mul_pair]
    ring
  have h12 : (a1 * a2p + a2 * a1p) ^ 2 =
      a1 ^ 2 * (1 - a2 ^ 4) + a2 ^ 2 * (1 - a1 ^ 4) + 2 * a1 * a2 * (a1p * a2p) := by
    linear_combination a2 ^ 2 * ha1p + a1 ^ 2 * ha2p
  have g12 : (b1 * b2p + b2 * b1p) ^ 2 =
      b1 ^ 2 * (1 - b2 ^ 4) + b2 ^ 2 * (1 - b1 ^ 4) + 2 * b1 * b2 * (b1p * b2p) := by
    linear_combination b2 ^ 2 * hb1p + b1 ^ 2 * hb2p
  rw [hu1, hu2, hr1, hr2, h12, g12]
  set X1 : ℂ := (a1 * a2p + a2 * a1p) * (1 + a1 ^ 2 * a2 ^ 2) *
    (b1p * b2p * (1 - b1 ^ 2 * b2 ^ 2) - 2 * b1 * b2 * (b1 ^ 2 + b2 ^ 2))
  set Y1 : ℂ := (b1 * b2p + b2 * b1p) * (1 + b1 ^ 2 * b2 ^ 2) *
    (a1p * a2p * (1 - a1 ^ 2 * a2 ^ 2) - 2 * a1 * a2 * (a1 ^ 2 + a2 ^ 2))
  set X2 : ℂ := (1 - a1 ^ 2 * b1 ^ 2) ^ 2 * (1 - a2 ^ 2 * b2 ^ 2) ^ 2 +
    (a1 ^ 2 * (1 - b1 ^ 4) - b1 ^ 2 * (1 - a1 ^ 4)) *
      (a2 ^ 2 * (1 - b2 ^ 4) - b2 ^ 2 * (1 - a2 ^ 4)) -
    4 * a1 * b1 * a2 * b2 * (a1p * a2p) * (b1p * b2p)
  set Y2 : ℂ := (a1 ^ 2 * (1 - b1 ^ 4) - b1 ^ 2 * (1 - a1 ^ 4)) * (2 * a2 * b2 * (a2p * b2p)) +
    2 * a1 * b1 * (a1p * b1p) * (a2 ^ 2 * (1 - b2 ^ 4) - b2 ^ 2 * (1 - a2 ^ 4))
  set R_re : ℂ :=
    (1 - a1 ^ 2 * b1 ^ 2) *
      (a1 * b1p * (a2p * b2p) * (1 + a2 ^ 2 * b2 ^ 2) +
        2 * b1 * a1p * a2 * b2 * (a2 ^ 2 - b2 ^ 2)) +
    (1 - a2 ^ 2 * b2 ^ 2) *
      (a2 * b2p * (a1p * b1p) * (1 + a1 ^ 2 * b1 ^ 2) + 2 * b2 * a2p * a1 * b1 * (a1 ^ 2 - b1 ^ 2))
  set R_im : ℂ :=
    (1 - a1 ^ 2 * b1 ^ 2) *
      (b1 * a1p * (a2p * b2p) * (1 + a2 ^ 2 * b2 ^ 2) -
        2 * a1 * b1p * a2 * b2 * (a2 ^ 2 - b2 ^ 2)) +
    (1 - a2 ^ 2 * b2 ^ 2) *
      (b2 * a2p * (a1p * b1p) * (1 + a1 ^ 2 * b1 ^ 2) - 2 * a2 * b2p * a1 * b1 * (a1 ^ 2 - b1 ^ 2))
  set D_den : ℂ := (1 + a1 ^ 2 * a2 ^ 2) ^ 2 * (1 + b1 ^ 2 * b2 ^ 2) ^ 2 -
    (a1 ^ 2 * (1 - a2 ^ 4) + a2 ^ 2 * (1 - a1 ^ 4) + 2 * a1 * a2 * (a1p * a2p)) *
      (b1 ^ 2 * (1 - b2 ^ 4) + b2 ^ 2 * (1 - b1 ^ 4) + 2 * b1 * b2 * (b1p * b2p))
  have hlhs_eq : ((a1 * a2p + a2 * a1p) * (1 + a1 ^ 2 * a2 ^ 2) *
        (b1p * b2p * (1 - b1 ^ 2 * b2 ^ 2) - 2 * b1 * b2 * (b1 ^ 2 + b2 ^ 2)) +
      Complex.I * (b1 * b2p + b2 * b1p) * (1 + b1 ^ 2 * b2 ^ 2) *
        (a1p * a2p * (1 - a1 ^ 2 * a2 ^ 2) - 2 * a1 * a2 * (a1 ^ 2 + a2 ^ 2))) *
      ((1 - a1 ^ 2 * b1 ^ 2) ^ 2 * (1 - a2 ^ 2 * b2 ^ 2) ^ 2 +
        ((a1 ^ 2 * (1 - b1 ^ 4) - b1 ^ 2 * (1 - a1 ^ 4)) +
          Complex.I * (2 * a1 * b1 * (a1p * b1p))) *
        ((a2 ^ 2 * (1 - b2 ^ 4) - b2 ^ 2 * (1 - a2 ^ 4)) +
          Complex.I * (2 * a2 * b2 * (a2p * b2p)))) =
      (X1 * X2 - Y1 * Y2) + Complex.I * (X1 * Y2 + Y1 * X2) := by
    have h1 : (a1 * a2p + a2 * a1p) * (1 + a1 ^ 2 * a2 ^ 2) *
        (b1p * b2p * (1 - b1 ^ 2 * b2 ^ 2) - 2 * b1 * b2 * (b1 ^ 2 + b2 ^ 2)) +
        Complex.I * (b1 * b2p + b2 * b1p) * (1 + b1 ^ 2 * b2 ^ 2) *
        (a1p * a2p * (1 - a1 ^ 2 * a2 ^ 2) - 2 * a1 * a2 * (a1 ^ 2 + a2 ^ 2)) =
        X1 + Complex.I * Y1 := by dsimp [X1, Y1]; ring
    have h2 : (1 - a1 ^ 2 * b1 ^ 2) ^ 2 * (1 - a2 ^ 2 * b2 ^ 2) ^ 2 +
        ((a1 ^ 2 * (1 - b1 ^ 4) - b1 ^ 2 * (1 - a1 ^ 4)) +
          Complex.I * (2 * a1 * b1 * (a1p * b1p))) *
        ((a2 ^ 2 * (1 - b2 ^ 4) - b2 ^ 2 * (1 - a2 ^ 4)) +
          Complex.I * (2 * a2 * b2 * (a2p * b2p))) =
        X2 + Complex.I * Y2 := by
      rw [complex_mul_pair]
      dsimp [X2, Y2]
      ring
    rw [h1, h2, complex_mul_pair]
  have hrhs_eq : (((1 - a1 ^ 2 * b1 ^ 2) *
          (a1 * b1p * (a2p * b2p) * (1 + a2 ^ 2 * b2 ^ 2) +
            2 * b1 * a1p * a2 * b2 * (a2 ^ 2 - b2 ^ 2)) +
        Complex.I * ((1 - a1 ^ 2 * b1 ^ 2) *
          (b1 * a1p * (a2p * b2p) * (1 + a2 ^ 2 * b2 ^ 2) -
            2 * a1 * b1p * a2 * b2 * (a2 ^ 2 - b2 ^ 2)))) +
      ((1 - a2 ^ 2 * b2 ^ 2) *
          (a2 * b2p * (a1p * b1p) * (1 + a1 ^ 2 * b1 ^ 2) +
            2 * b2 * a2p * a1 * b1 * (a1 ^ 2 - b1 ^ 2)) +
        Complex.I * ((1 - a2 ^ 2 * b2 ^ 2) *
          (b2 * a2p * (a1p * b1p) * (1 + a1 ^ 2 * b1 ^ 2) -
            2 * a2 * b2p * a1 * b1 * (a1 ^ 2 - b1 ^ 2))))) * D_den =
      (R_re * D_den) + Complex.I * (R_im * D_den) := by
    dsimp [R_re, R_im]; ring
  rw [hlhs_eq, hrhs_eq]
  have hre_id := poly_add_real_part a1 a1p b1 b1p a2 a2p b2 b2p ha1p hb1p ha2p hb2p
  have him_id := poly_add_real_part b1 b1p a1 a1p b2 b2p a2 a2p hb1p ha1p hb2p ha2p
  apply complex_eq_of_re_im_poly
  · exact hre_id
  · dsimp [X1, Y1, X2, Y2, R_im, D_den]
    linear_combination him_id

/-- Nonvanishing of $1 + \varphi_{\mathbb{C}}(z)^4$ whenever $\varphi_{\mathbb{C}}(z)$ and
$\varphi_{\mathbb{C}}(2z)$ are defined. -/
lemma one_add_complexLemniscateSin_pow_four_ne_zero {z : ℂ}
    (hd1 : 1 - ((lemniscateSin z.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin z.im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hd2 : 1 - ((lemniscateSin (2 * z).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (2 * z).im : ℝ) : ℂ) ^ 2 ≠ 0) :
    1 + complexLemniscateSin z ^ 4 ≠ 0 := by
  have hap2 : ((lemniscateSinDeriv z.re : ℝ) : ℂ) ^ 2 =
      1 - ((lemniscateSin z.re : ℝ) : ℂ) ^ 4 := by
    exact_mod_cast lemniscateSinDeriv_sq z.re
  have hbp2 : ((lemniscateSinDeriv z.im : ℝ) : ℂ) ^ 2 =
      1 - ((lemniscateSin z.im : ℝ) : ℂ) ^ 4 := by
    exact_mod_cast lemniscateSinDeriv_sq z.im
  have ha4_ne : 1 + ((lemniscateSin z.re : ℝ) : ℂ) ^ 4 ≠ 0 := by
    have : 0 < 1 + lemniscateSin z.re ^ 4 := by positivity
    exact_mod_cast this.ne'
  have hb4_ne : 1 + ((lemniscateSin z.im : ℝ) : ℂ) ^ 4 ≠ 0 := by
    have : 0 < 1 + lemniscateSin z.im ^ 4 := by positivity
    exact_mod_cast this.ne'
  have hre : (2 * z).re = 2 * z.re := by simp
  have him : (2 * z).im = 2 * z.im := by simp
  set a : ℂ := ((lemniscateSin z.re : ℝ) : ℂ)
  set ap : ℂ := ((lemniscateSinDeriv z.re : ℝ) : ℂ)
  set b : ℂ := ((lemniscateSin z.im : ℝ) : ℂ)
  set bp : ℂ := ((lemniscateSinDeriv z.im : ℝ) : ℂ)
  have hd2' : (1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 - (2 * a * ap) ^ 2 * (2 * b * bp) ^ 2 ≠ 0 := by
    rw [hre, him, lemniscateSin_two_mul_real, lemniscateSin_two_mul_real] at hd2
    push_cast at hd2
    change 1 - (2 * a * ap / (1 + a ^ 4)) ^ 2 * (2 * b * bp / (1 + b ^ 4)) ^ 2 ≠ 0 at hd2
    intro h0
    apply hd2
    field_simp [ha4_ne, hb4_ne]
    rw [mul_zero]
    linear_combination h0
  have hnorm_id :
      ((1 - a ^ 2 * b ^ 2) ^ 4 + (a * bp + Complex.I * b * ap) ^ 4) *
        ((1 - a ^ 2 * b ^ 2) ^ 4 + (a * bp - Complex.I * b * ap) ^ 4) =
      (1 - a ^ 2 * b ^ 2) ^ 4 *
        ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 - (2 * a * ap) ^ 2 * (2 * b * bp) ^ 2) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI4 : Complex.I ^ 4 = 1 := complex_I_pow_four
    have hap4 : ap ^ 4 = (1 - a ^ 4) ^ 2 := by linear_combination (ap ^ 2 + 1 - a ^ 4) * hap2
    have hbp4 : bp ^ 4 = (1 - b ^ 4) ^ 2 := by linear_combination (bp ^ 2 + 1 - b ^ 4) * hbp2
    have hsum : (a * bp + Complex.I * b * ap) ^ 4 + (a * bp - Complex.I * b * ap) ^ 4 =
        2 * a ^ 4 * bp ^ 4 + 12 * Complex.I ^ 2 * a ^ 2 * b ^ 2 * ap ^ 2 * bp ^ 2 +
          2 * Complex.I ^ 4 * b ^ 4 * ap ^ 4 := by ring
    have hprod : (a * bp + Complex.I * b * ap) ^ 4 * (a * bp - Complex.I * b * ap) ^ 4 =
        (a ^ 2 * bp ^ 2 - Complex.I ^ 2 * b ^ 2 * ap ^ 2) ^ 4 := by ring
    calc ((1 - a ^ 2 * b ^ 2) ^ 4 + (a * bp + Complex.I * b * ap) ^ 4) *
          ((1 - a ^ 2 * b ^ 2) ^ 4 + (a * bp - Complex.I * b * ap) ^ 4)
        = (1 - a ^ 2 * b ^ 2) ^ 8 +
            (1 - a ^ 2 * b ^ 2) ^ 4 *
              ((a * bp + Complex.I * b * ap) ^ 4 + (a * bp - Complex.I * b * ap) ^ 4) +
            (a * bp + Complex.I * b * ap) ^ 4 * (a * bp - Complex.I * b * ap) ^ 4 := by ring
      _ = (1 - a ^ 2 * b ^ 2) ^ 8 +
            (1 - a ^ 2 * b ^ 2) ^ 4 *
              (2 * a ^ 4 * bp ^ 4 + 12 * Complex.I ^ 2 * a ^ 2 * b ^ 2 * ap ^ 2 * bp ^ 2 +
                2 * Complex.I ^ 4 * b ^ 4 * ap ^ 4) +
            (a ^ 2 * bp ^ 2 - Complex.I ^ 2 * b ^ 2 * ap ^ 2) ^ 4 := by rw [hsum, hprod]
      _ = (1 - a ^ 2 * b ^ 2) ^ 4 *
            ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 - 16 * a ^ 2 * b ^ 2 * ap ^ 2 * bp ^ 2) := by
            have hI6 : Complex.I ^ 6 = -1 := by
              calc Complex.I ^ 6 = Complex.I ^ 4 * Complex.I ^ 2 := by ring
                _ = -1 := by rw [hI4, hI2]; norm_num
            have hI8 : Complex.I ^ 8 = 1 := by
              calc Complex.I ^ 8 = (Complex.I ^ 4) ^ 2 := by ring
                _ = 1 := by rw [hI4]; norm_num
            have hap6 : ap ^ 6 = (1 - a ^ 4) ^ 3 := by
              calc ap ^ 6 = ap ^ 4 * ap ^ 2 := by ring
                _ = (1 - a ^ 4) ^ 3 := by rw [hap4, hap2]; ring
            have hbp6 : bp ^ 6 = (1 - b ^ 4) ^ 3 := by
              calc bp ^ 6 = bp ^ 4 * bp ^ 2 := by ring
                _ = (1 - b ^ 4) ^ 3 := by rw [hbp4, hbp2]; ring
            have hap8 : ap ^ 8 = (1 - a ^ 4) ^ 4 := by
              linear_combination (ap ^ 4 + (1 - a ^ 4) ^ 2) * hap4
            have hbp8 : bp ^ 8 = (1 - b ^ 4) ^ 4 := by
              linear_combination (bp ^ 4 + (1 - b ^ 4) ^ 2) * hbp4
            ring_nf
            rw [hI8, hI6, hI4, hI2, hap8, hbp8, hap6, hbp6, hap4, hbp4, hap2, hbp2]
            ring
      _ = (1 - a ^ 2 * b ^ 2) ^ 4 *
            ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 - (2 * a * ap) ^ 2 * (2 * b * bp) ^ 2) := by
            ring
  intro h0
  have hnum0 : (1 - a ^ 2 * b ^ 2) ^ 4 + (a * bp + Complex.I * b * ap) ^ 4 = 0 := by
    rw [complexLemniscateSin_def] at h0
    simp only [Complex.ofReal_mul] at h0
    change 1 + ((a * bp + Complex.I * (b * ap)) / (1 - a ^ 2 * b ^ 2)) ^ 4 = 0 at h0
    rw [show a * bp + Complex.I * (b * ap) = a * bp + Complex.I * b * ap by ring] at h0
    field_simp [hd1] at h0
    rw [mul_zero] at h0
    exact h0
  rw [hnum0, zero_mul] at hnorm_id
  exact mul_ne_zero (pow_ne_zero 4 hd1) hd2' hnorm_id.symm

private lemma complexLemniscateSin_two_mul_aux (z : ℂ)
    (hd1 : 1 - ((lemniscateSin z.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin z.im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hd2 : 1 - ((lemniscateSin (2 * z).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (2 * z).im : ℝ) : ℂ) ^ 2 ≠ 0) :
    complexLemniscateSin (2 * z) =
      2 * complexLemniscateSin z * complexLemniscateSinDeriv z / (1 + complexLemniscateSin z ^ 4) ∧
    complexLemniscateSinDeriv (2 * z) =
      (1 - 6 * complexLemniscateSin z ^ 4 + complexLemniscateSin z ^ 8) /
        (1 + complexLemniscateSin z ^ 4) ^ 2 := by
  have h1s4 := one_add_complexLemniscateSin_pow_four_ne_zero hd1 hd2
  have hap2 : ((lemniscateSinDeriv z.re : ℝ) : ℂ) ^ 2 =
      1 - ((lemniscateSin z.re : ℝ) : ℂ) ^ 4 := by
    exact_mod_cast lemniscateSinDeriv_sq z.re
  have hbp2 : ((lemniscateSinDeriv z.im : ℝ) : ℂ) ^ 2 =
      1 - ((lemniscateSin z.im : ℝ) : ℂ) ^ 4 := by
    exact_mod_cast lemniscateSinDeriv_sq z.im
  have ha4_ne : 1 + ((lemniscateSin z.re : ℝ) : ℂ) ^ 4 ≠ 0 := by
    have : 0 < 1 + lemniscateSin z.re ^ 4 := by positivity
    exact_mod_cast this.ne'
  have hb4_ne : 1 + ((lemniscateSin z.im : ℝ) : ℂ) ^ 4 ≠ 0 := by
    have : 0 < 1 + lemniscateSin z.im ^ 4 := by positivity
    exact_mod_cast this.ne'
  have hre : (2 * z).re = 2 * z.re := by simp
  have him : (2 * z).im = 2 * z.im := by simp
  set a : ℂ := ((lemniscateSin z.re : ℝ) : ℂ)
  set ap : ℂ := ((lemniscateSinDeriv z.re : ℝ) : ℂ)
  set b : ℂ := ((lemniscateSin z.im : ℝ) : ℂ)
  set bp : ℂ := ((lemniscateSinDeriv z.im : ℝ) : ℂ)
  have hd2' : (1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 - (2 * a * ap) ^ 2 * (2 * b * bp) ^ 2 ≠ 0 := by
    rw [hre, him, lemniscateSin_two_mul_real, lemniscateSin_two_mul_real] at hd2
    push_cast at hd2
    change 1 - (2 * a * ap / (1 + a ^ 4)) ^ 2 * (2 * b * bp / (1 + b ^ 4)) ^ 2 ≠ 0 at hd2
    intro h0
    apply hd2
    field_simp [ha4_ne, hb4_ne]
    rw [mul_zero]
    linear_combination h0
  have hden_s4 : (1 - a ^ 2 * b ^ 2) ^ 4 + (a * bp + Complex.I * b * ap) ^ 4 ≠ 0 := by
    rw [complexLemniscateSin_def] at h1s4
    simp only [Complex.ofReal_mul] at h1s4
    change 1 + ((a * bp + Complex.I * (b * ap)) / (1 - a ^ 2 * b ^ 2)) ^ 4 ≠ 0 at h1s4
    rw [show a * bp + Complex.I * (b * ap) = a * bp + Complex.I * b * ap by ring] at h1s4
    intro h0
    apply h1s4
    field_simp [hd1]
    rw [mul_zero]
    exact h0
  have hassoc : a * bp + Complex.I * (b * ap) = a * bp + Complex.I * b * ap := by ring
  refine ⟨?_, ?_⟩
  · rw [complexLemniscateSin_def, hre, him, lemniscateSin_two_mul_real, lemniscateSin_two_mul_real,
      lemniscateSinDeriv_two_mul_real, lemniscateSinDeriv_two_mul_real,
      complexLemniscateSin_def, complexLemniscateSinDeriv_def]
    push_cast
    change ((2 * a * ap / (1 + a ^ 4)) * ((1 - 6 * b ^ 4 + b ^ 8) / (1 + b ^ 4) ^ 2) +
        Complex.I * ((2 * b * bp / (1 + b ^ 4)) * ((1 - 6 * a ^ 4 + a ^ 8) / (1 + a ^ 4) ^ 2))) /
        (1 - (2 * a * ap / (1 + a ^ 4)) ^ 2 * (2 * b * bp / (1 + b ^ 4)) ^ 2) =
      2 * ((a * bp + Complex.I * (b * ap)) / (1 - a ^ 2 * b ^ 2)) *
        ((ap * bp * (1 + a ^ 2 * b ^ 2) - 2 * Complex.I * a * b * (a ^ 2 - b ^ 2)) /
          (1 - a ^ 2 * b ^ 2) ^ 2) /
        (1 + ((a * bp + Complex.I * (b * ap)) / (1 - a ^ 2 * b ^ 2)) ^ 4)
    rw [hassoc]
    have hL_eq : ((2 * a * ap / (1 + a ^ 4)) * ((1 - 6 * b ^ 4 + b ^ 8) / (1 + b ^ 4) ^ 2) +
        Complex.I * ((2 * b * bp / (1 + b ^ 4)) * ((1 - 6 * a ^ 4 + a ^ 8) / (1 + a ^ 4) ^ 2))) /
        (1 - (2 * a * ap / (1 + a ^ 4)) ^ 2 * (2 * b * bp / (1 + b ^ 4)) ^ 2) =
        (2 * a * ap * (1 + a ^ 4) * (1 - 6 * b ^ 4 + b ^ 8) +
          2 * Complex.I * b * bp * (1 + b ^ 4) * (1 - 6 * a ^ 4 + a ^ 8)) /
        ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 - (2 * a * ap) ^ 2 * (2 * b * bp) ^ 2) := by
      field_simp [ha4_ne, hb4_ne, hd2']
    have hR_eq : 2 * ((a * bp + Complex.I * b * ap) / (1 - a ^ 2 * b ^ 2)) *
        ((ap * bp * (1 + a ^ 2 * b ^ 2) - 2 * Complex.I * a * b * (a ^ 2 - b ^ 2)) /
          (1 - a ^ 2 * b ^ 2) ^ 2) /
        (1 + ((a * bp + Complex.I * b * ap) / (1 - a ^ 2 * b ^ 2)) ^ 4) =
        (2 * (a * bp + Complex.I * b * ap) *
          (ap * bp * (1 + a ^ 2 * b ^ 2) - 2 * Complex.I * a * b * (a ^ 2 - b ^ 2)) *
          (1 - a ^ 2 * b ^ 2)) /
        ((1 - a ^ 2 * b ^ 2) ^ 4 + (a * bp + Complex.I * b * ap) ^ 4) := by
      field_simp [hd1, hden_s4]
    rw [hL_eq, hR_eq, div_eq_div_iff hd2' hden_s4]
    have hid := poly_doubling_num_identity a ap b bp hap2 hbp2
    linear_combination hid
  · rw [complexLemniscateSinDeriv_def, hre, him, lemniscateSin_two_mul_real,
      lemniscateSin_two_mul_real, lemniscateSinDeriv_two_mul_real,
      lemniscateSinDeriv_two_mul_real, complexLemniscateSin_def]
    push_cast
    change (((1 - 6 * a ^ 4 + a ^ 8) / (1 + a ^ 4) ^ 2) *
          ((1 - 6 * b ^ 4 + b ^ 8) / (1 + b ^ 4) ^ 2) *
          (1 + (2 * a * ap / (1 + a ^ 4)) ^ 2 * (2 * b * bp / (1 + b ^ 4)) ^ 2) -
        2 * Complex.I * (2 * a * ap / (1 + a ^ 4)) * (2 * b * bp / (1 + b ^ 4)) *
          ((2 * a * ap / (1 + a ^ 4)) ^ 2 - (2 * b * bp / (1 + b ^ 4)) ^ 2)) /
        (1 - (2 * a * ap / (1 + a ^ 4)) ^ 2 * (2 * b * bp / (1 + b ^ 4)) ^ 2) ^ 2 =
      (1 - 6 * ((a * bp + Complex.I * (b * ap)) / (1 - a ^ 2 * b ^ 2)) ^ 4 +
          ((a * bp + Complex.I * (b * ap)) / (1 - a ^ 2 * b ^ 2)) ^ 8) /
        (1 + ((a * bp + Complex.I * (b * ap)) / (1 - a ^ 2 * b ^ 2)) ^ 4) ^ 2
    rw [hassoc]
    have hL_eq : (((1 - 6 * a ^ 4 + a ^ 8) / (1 + a ^ 4) ^ 2) *
          ((1 - 6 * b ^ 4 + b ^ 8) / (1 + b ^ 4) ^ 2) *
          (1 + (2 * a * ap / (1 + a ^ 4)) ^ 2 * (2 * b * bp / (1 + b ^ 4)) ^ 2) -
        2 * Complex.I * (2 * a * ap / (1 + a ^ 4)) * (2 * b * bp / (1 + b ^ 4)) *
          ((2 * a * ap / (1 + a ^ 4)) ^ 2 - (2 * b * bp / (1 + b ^ 4)) ^ 2)) /
        (1 - (2 * a * ap / (1 + a ^ 4)) ^ 2 * (2 * b * bp / (1 + b ^ 4)) ^ 2) ^ 2 =
        ((1 - 6 * a ^ 4 + a ^ 8) * (1 - 6 * b ^ 4 + b ^ 8) *
            ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 + 16 * a ^ 2 * ap ^ 2 * b ^ 2 * bp ^ 2) -
          32 * Complex.I * a * ap * (1 + a ^ 4) * b * bp * (1 + b ^ 4) *
            (a ^ 2 * ap ^ 2 * (1 + b ^ 4) ^ 2 - b ^ 2 * bp ^ 2 * (1 + a ^ 4) ^ 2)) /
        ((1 + a ^ 4) ^ 2 * (1 + b ^ 4) ^ 2 - (2 * a * ap) ^ 2 * (2 * b * bp) ^ 2) ^ 2 := by
      field_simp [ha4_ne, hb4_ne, pow_ne_zero 2 hd2']; ring
    have hR_eq : (1 - 6 * ((a * bp + Complex.I * b * ap) / (1 - a ^ 2 * b ^ 2)) ^ 4 +
          ((a * bp + Complex.I * b * ap) / (1 - a ^ 2 * b ^ 2)) ^ 8) /
        (1 + ((a * bp + Complex.I * b * ap) / (1 - a ^ 2 * b ^ 2)) ^ 4) ^ 2 =
        ((1 - a ^ 2 * b ^ 2) ^ 8 -
            6 * (1 - a ^ 2 * b ^ 2) ^ 4 * (a * bp + Complex.I * b * ap) ^ 4 +
            (a * bp + Complex.I * b * ap) ^ 8) /
        ((1 - a ^ 2 * b ^ 2) ^ 4 + (a * bp + Complex.I * b * ap) ^ 4) ^ 2 := by
      field_simp [hd1, pow_ne_zero 2 hden_s4]
    rw [hL_eq, hR_eq, div_eq_div_iff (pow_ne_zero 2 hd2') (pow_ne_zero 2 hden_s4)]
    have hid := poly_deriv_doubling_identity a ap b bp hap2 hbp2
    linear_combination hid

/-- Doubling formula $\varphi_{\mathbb{C}}(2z) = \frac{2\,\varphi_{\mathbb{C}}(z)\,
\varphi_{\mathbb{C}}'(z)}{1 + \varphi_{\mathbb{C}}(z)^4}$. -/
theorem complexLemniscateSin_two_mul (z : ℂ)
    (hd1 : 1 - ((lemniscateSin z.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin z.im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hd2 : 1 - ((lemniscateSin (2 * z).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (2 * z).im : ℝ) : ℂ) ^ 2 ≠ 0) :
    complexLemniscateSin (2 * z) =
      2 * complexLemniscateSin z * complexLemniscateSinDeriv z / (1 + complexLemniscateSin z ^ 4) :=
  (complexLemniscateSin_two_mul_aux z hd1 hd2).1

/-- Derivative doubling formula $\varphi_{\mathbb{C}}'(2z) = \frac{1 - 6\,\varphi_{\mathbb{C}}(z)^4
+ \varphi_{\mathbb{C}}(z)^8}{(1 + \varphi_{\mathbb{C}}(z)^4)^2}$. -/
theorem complexLemniscateSinDeriv_two_mul (z : ℂ)
    (hd1 : 1 - ((lemniscateSin z.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin z.im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hd2 : 1 - ((lemniscateSin (2 * z).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (2 * z).im : ℝ) : ℂ) ^ 2 ≠ 0) :
    complexLemniscateSinDeriv (2 * z) =
      (1 - 6 * complexLemniscateSin z ^ 4 + complexLemniscateSin z ^ 8) /
        (1 + complexLemniscateSin z ^ 4) ^ 2 :=
  (complexLemniscateSin_two_mul_aux z hd1 hd2).2

private lemma complexLemniscateSin_four_mul_aux (z : ℂ)
    (hd1 : 1 - ((lemniscateSin z.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin z.im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hd2 : 1 - ((lemniscateSin (2 * z).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (2 * z).im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hd4 : 1 - ((lemniscateSin (4 * z).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (4 * z).im : ℝ) : ℂ) ^ 2 ≠ 0) :
    let t := complexLemniscateSin z ^ 4
    complexLemniscateSin (4 * z) =
      4 * complexLemniscateSin z * complexLemniscateSinDeriv z * (1 + t) * (1 - 6 * t + t ^ 2) /
        (1 + 20 * t - 26 * t ^ 2 + 20 * t ^ 3 + t ^ 4) ∧
    complexLemniscateSinDeriv (4 * z) =
      ((1 + t) ^ 8 - 96 * t * (1 - t) ^ 2 * (1 + t) ^ 4 + 256 * t ^ 2 * (1 - t) ^ 4) /
        (1 + 20 * t - 26 * t ^ 2 + 20 * t ^ 3 + t ^ 4) ^ 2 := by
  have h4z : (4 : ℂ) * z = 2 * (2 * z) := by ring
  have hd4' : 1 - ((lemniscateSin (2 * (2 * z)).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (2 * (2 * z)).im : ℝ) : ℂ) ^ 2 ≠ 0 := by rwa [← h4z]
  have h1s4 := one_add_complexLemniscateSin_pow_four_ne_zero hd1 hd2
  have h1s2_4 := one_add_complexLemniscateSin_pow_four_ne_zero hd2 hd4'
  set s : ℂ := complexLemniscateSin z
  set sp : ℂ := complexLemniscateSinDeriv z
  set t : ℂ := s ^ 4
  have hsp2 : sp ^ 2 = 1 - t := complexLemniscateSinDeriv_sq z hd1
  have hsp4 : sp ^ 4 = (1 - t) ^ 2 := by linear_combination (sp ^ 2 + 1 - t) * hsp2
  have hsp8 : sp ^ 8 = (1 - t) ^ 4 := by linear_combination (sp ^ 4 + (1 - t) ^ 2) * hsp4
  have h1s4' : 1 + complexLemniscateSin z ^ 4 ≠ 0 := h1s4
  have hden4 : 1 + 20 * t - 26 * t ^ 2 + 20 * t ^ 3 + t ^ 4 ≠ 0 := by
    rw [complexLemniscateSin_two_mul z hd1 hd2] at h1s2_4
    change 1 + (2 * s * sp / (1 + t)) ^ 4 ≠ 0 at h1s2_4
    intro h0
    apply h1s2_4
    field_simp [h1s4']
    change (1 + t) ^ 4 + 2 ^ 4 * s ^ 4 * sp ^ 4 = (1 + t) ^ 4 * 0
    calc (1 + t) ^ 4 + 2 ^ 4 * s ^ 4 * sp ^ 4 = (1 + t) ^ 4 + 16 * t * sp ^ 4 := by dsimp [t]; ring
      _ = 1 + 20 * t - 26 * t ^ 2 + 20 * t ^ 3 + t ^ 4 := by rw [hsp4]; ring
      _ = (1 + t) ^ 4 * 0 := by rw [h0, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [h4z, complexLemniscateSin_two_mul (2 * z) hd2 hd4',
      complexLemniscateSin_two_mul z hd1 hd2, complexLemniscateSinDeriv_two_mul z hd1 hd2]
    change 2 * (2 * s * sp / (1 + t)) * ((1 - 6 * t + s ^ 8) / (1 + t) ^ 2) /
        (1 + (2 * s * sp / (1 + t)) ^ 4) =
      4 * s * sp * (1 + t) * (1 - 6 * t + t ^ 2) / (1 + 20 * t - 26 * t ^ 2 + 20 * t ^ 3 + t ^ 4)
    have hL_eq : 2 * (2 * s * sp / (1 + t)) * ((1 - 6 * t + s ^ 8) / (1 + t) ^ 2) /
        (1 + (2 * s * sp / (1 + t)) ^ 4) =
        4 * s * sp * (1 + t) * (1 - 6 * t + s ^ 8) / ((1 + t) ^ 4 + (2 * s * sp) ^ 4) := by
      field_simp [h1s4']; ring
    rw [hL_eq, show s ^ 8 = t ^ 2 by dsimp [t]; ring,
      show (2 * s * sp) ^ 4 = 16 * t * sp ^ 4 by dsimp [t]; ring, hsp4]
    congr 1
    ring
  · rw [h4z, complexLemniscateSinDeriv_two_mul (2 * z) hd2 hd4',
      complexLemniscateSin_two_mul z hd1 hd2]
    change (1 - 6 * (2 * s * sp / (1 + t)) ^ 4 + (2 * s * sp / (1 + t)) ^ 8) /
        (1 + (2 * s * sp / (1 + t)) ^ 4) ^ 2 =
      ((1 + t) ^ 8 - 96 * t * (1 - t) ^ 2 * (1 + t) ^ 4 + 256 * t ^ 2 * (1 - t) ^ 4) /
        (1 + 20 * t - 26 * t ^ 2 + 20 * t ^ 3 + t ^ 4) ^ 2
    have hL_eq : (1 - 6 * (2 * s * sp / (1 + t)) ^ 4 + (2 * s * sp / (1 + t)) ^ 8) /
        (1 + (2 * s * sp / (1 + t)) ^ 4) ^ 2 =
        ((1 + t) ^ 8 - 6 * (2 * s * sp) ^ 4 * (1 + t) ^ 4 + (2 * s * sp) ^ 8) /
          ((1 + t) ^ 4 + (2 * s * sp) ^ 4) ^ 2 := by
      field_simp [h1s4']
    rw [hL_eq, show (2 * s * sp) ^ 4 = 16 * t * sp ^ 4 by dsimp [t]; ring,
      show (2 * s * sp) ^ 8 = 256 * t ^ 2 * sp ^ 8 by dsimp [t]; ring, hsp4, hsp8]
    congr 1 <;> ring

/-- Quadrupling formula $\varphi_{\mathbb{C}}(4z)$ in terms of $s = \varphi_{\mathbb{C}}(z)$,
$s' = \varphi_{\mathbb{C}}'(z)$, and $t = s^4$. -/
theorem complexLemniscateSin_four_mul (z : ℂ)
    (hd1 : 1 - ((lemniscateSin z.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin z.im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hd2 : 1 - ((lemniscateSin (2 * z).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (2 * z).im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hd4 : 1 - ((lemniscateSin (4 * z).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (4 * z).im : ℝ) : ℂ) ^ 2 ≠ 0) :
    complexLemniscateSin (4 * z) =
      let t := complexLemniscateSin z ^ 4
      4 * complexLemniscateSin z * complexLemniscateSinDeriv z * (1 + t) * (1 - 6 * t + t ^ 2) /
        (1 + 20 * t - 26 * t ^ 2 + 20 * t ^ 3 + t ^ 4) :=
  (complexLemniscateSin_four_mul_aux z hd1 hd2 hd4).1

/-! ### Abel's $(1 + 4i)$-multiplication formula -/

/-- Abel's numerator polynomial $P(z) = z^4 + (12 - 20i)z^3 - (10 - 28i)z^2 - (20 + 12i)z +
(1 + 4i)$ for multiplication by $1 + 4i$ (paper line 712). -/
@[expose] def abelPolyP (z : ℂ) : ℂ :=
  z ^ 4 + (12 - 20 * Complex.I) * z ^ 3 - (10 - 28 * Complex.I) * z ^ 2 -
    (20 + 12 * Complex.I) * z + (1 + 4 * Complex.I)

/-- Definitional unfolding of `abelPolyP`. -/
lemma abelPolyP_def (z : ℂ) :
    abelPolyP z =
      z ^ 4 + (12 - 20 * Complex.I) * z ^ 3 - (10 - 28 * Complex.I) * z ^ 2 -
        (20 + 12 * Complex.I) * z + (1 + 4 * Complex.I) :=
  rfl

/-- Abel's reciprocal denominator polynomial $Q(z) = z^4 P(1/z) = (1 + 4i)z^4 - (20 + 12i)z^3 -
(10 - 28i)z^2 + (12 - 20i)z + 1$ (paper line 712). -/
@[expose] def abelPolyQ (z : ℂ) : ℂ :=
  (1 + 4 * Complex.I) * z ^ 4 - (20 + 12 * Complex.I) * z ^ 3 -
    (10 - 28 * Complex.I) * z ^ 2 + (12 - 20 * Complex.I) * z + 1

/-- Definitional unfolding of `abelPolyQ`. -/
lemma abelPolyQ_def (z : ℂ) :
    abelPolyQ z =
      (1 + 4 * Complex.I) * z ^ 4 - (20 + 12 * Complex.I) * z ^ 3 -
        (10 - 28 * Complex.I) * z ^ 2 + (12 - 20 * Complex.I) * z + 1 :=
  rfl

/-- Complex addition law $\varphi_{\mathbb{C}}(u + v) =
(\varphi_{\mathbb{C}}(u)\varphi_{\mathbb{C}}'(v) +
\varphi_{\mathbb{C}}(v)\varphi_{\mathbb{C}}'(u)) /
(1 + \varphi_{\mathbb{C}}(u)^2\varphi_{\mathbb{C}}(v)^2)$. -/
theorem complexLemniscateSin_add (u v : ℂ)
    (hdu : 1 - ((lemniscateSin u.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin u.im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hdv : 1 - ((lemniscateSin v.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin v.im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hduv : 1 - ((lemniscateSin (u + v).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (u + v).im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hden : 1 + complexLemniscateSin u ^ 2 * complexLemniscateSin v ^ 2 ≠ 0) :
    complexLemniscateSin (u + v) =
      (complexLemniscateSin u * complexLemniscateSinDeriv v +
        complexLemniscateSin v * complexLemniscateSinDeriv u) /
        (1 + complexLemniscateSin u ^ 2 * complexLemniscateSin v ^ 2) := by
  have ha1p2 : ((lemniscateSinDeriv u.re : ℝ) : ℂ) ^ 2 =
      1 - ((lemniscateSin u.re : ℝ) : ℂ) ^ 4 := by
    exact_mod_cast lemniscateSinDeriv_sq u.re
  have hb1p2 : ((lemniscateSinDeriv u.im : ℝ) : ℂ) ^ 2 =
      1 - ((lemniscateSin u.im : ℝ) : ℂ) ^ 4 := by
    exact_mod_cast lemniscateSinDeriv_sq u.im
  have ha2p2 : ((lemniscateSinDeriv v.re : ℝ) : ℂ) ^ 2 =
      1 - ((lemniscateSin v.re : ℝ) : ℂ) ^ 4 := by
    exact_mod_cast lemniscateSinDeriv_sq v.re
  have hb2p2 : ((lemniscateSinDeriv v.im : ℝ) : ℂ) ^ 2 =
      1 - ((lemniscateSin v.im : ℝ) : ℂ) ^ 4 := by
    exact_mod_cast lemniscateSinDeriv_sq v.im
  have hda : 1 + ((lemniscateSin u.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin v.re : ℝ) : ℂ) ^ 2 ≠ 0 := by
    have : 0 < 1 + lemniscateSin u.re ^ 2 * lemniscateSin v.re ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hdb : 1 + ((lemniscateSin u.im : ℝ) : ℂ) ^ 2 * ((lemniscateSin v.im : ℝ) : ℂ) ^ 2 ≠ 0 := by
    have : 0 < 1 + lemniscateSin u.im ^ 2 * lemniscateSin v.im ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hre : (u + v).re = u.re + v.re := by simp
  have him : (u + v).im = u.im + v.im := by simp
  rw [complexLemniscateSin_def, hre, him, lemniscateSin_add, lemniscateSin_add,
    lemniscateSinDeriv_add_real, lemniscateSinDeriv_add_real,
    complexLemniscateSin_def, complexLemniscateSin_def,
    complexLemniscateSinDeriv_def, complexLemniscateSinDeriv_def]
  push_cast
  set a1 : ℂ := ((lemniscateSin u.re : ℝ) : ℂ)
  set a1p : ℂ := ((lemniscateSinDeriv u.re : ℝ) : ℂ)
  set b1 : ℂ := ((lemniscateSin u.im : ℝ) : ℂ)
  set b1p : ℂ := ((lemniscateSinDeriv u.im : ℝ) : ℂ)
  set a2 : ℂ := ((lemniscateSin v.re : ℝ) : ℂ)
  set a2p : ℂ := ((lemniscateSinDeriv v.re : ℝ) : ℂ)
  set b2 : ℂ := ((lemniscateSin v.im : ℝ) : ℂ)
  set b2p : ℂ := ((lemniscateSinDeriv v.im : ℝ) : ℂ)
  have hduv' : (1 + a1 ^ 2 * a2 ^ 2) ^ 2 * (1 + b1 ^ 2 * b2 ^ 2) ^ 2 -
      (a1 * a2p + a2 * a1p) ^ 2 * (b1 * b2p + b2 * b1p) ^ 2 ≠ 0 := by
    rw [hre, him, lemniscateSin_add, lemniscateSin_add] at hduv
    push_cast at hduv
    change 1 - ((a1 * a2p + a2 * a1p) / (1 + a1 ^ 2 * a2 ^ 2)) ^ 2 *
      ((b1 * b2p + b2 * b1p) / (1 + b1 ^ 2 * b2 ^ 2)) ^ 2 ≠ 0 at hduv
    intro h0
    apply hduv
    field_simp [hda, hdb]
    rw [mul_zero]
    exact h0
  have hden' : (1 - a1 ^ 2 * b1 ^ 2) ^ 2 * (1 - a2 ^ 2 * b2 ^ 2) ^ 2 +
      (a1 * b1p + Complex.I * b1 * a1p) ^ 2 * (a2 * b2p + Complex.I * b2 * a2p) ^ 2 ≠ 0 := by
    rw [complexLemniscateSin_def, complexLemniscateSin_def] at hden
    push_cast at hden
    change 1 + ((a1 * b1p + Complex.I * (b1 * a1p)) / (1 - a1 ^ 2 * b1 ^ 2)) ^ 2 *
      ((a2 * b2p + Complex.I * (b2 * a2p)) / (1 - a2 ^ 2 * b2 ^ 2)) ^ 2 ≠ 0 at hden
    rw [show a1 * b1p + Complex.I * (b1 * a1p) = a1 * b1p + Complex.I * b1 * a1p by ring,
      show a2 * b2p + Complex.I * (b2 * a2p) = a2 * b2p + Complex.I * b2 * a2p by ring] at hden
    intro h0
    apply hden
    field_simp [hdu, hdv]
    rw [mul_zero]
    exact h0
  have hL_eq : (((a1 * a2p + a2 * a1p) / (1 + a1 ^ 2 * a2 ^ 2)) *
        ((b1p * b2p * (1 - b1 ^ 2 * b2 ^ 2) - 2 * b1 * b2 * (b1 ^ 2 + b2 ^ 2)) /
          (1 + b1 ^ 2 * b2 ^ 2) ^ 2) +
      Complex.I * (((b1 * b2p + b2 * b1p) / (1 + b1 ^ 2 * b2 ^ 2)) *
        ((a1p * a2p * (1 - a1 ^ 2 * a2 ^ 2) - 2 * a1 * a2 * (a1 ^ 2 + a2 ^ 2)) /
          (1 + a1 ^ 2 * a2 ^ 2) ^ 2))) /
      (1 - ((a1 * a2p + a2 * a1p) / (1 + a1 ^ 2 * a2 ^ 2)) ^ 2 *
        ((b1 * b2p + b2 * b1p) / (1 + b1 ^ 2 * b2 ^ 2)) ^ 2) =
      ((a1 * a2p + a2 * a1p) * (1 + a1 ^ 2 * a2 ^ 2) *
          (b1p * b2p * (1 - b1 ^ 2 * b2 ^ 2) - 2 * b1 * b2 * (b1 ^ 2 + b2 ^ 2)) +
        Complex.I * (b1 * b2p + b2 * b1p) * (1 + b1 ^ 2 * b2 ^ 2) *
          (a1p * a2p * (1 - a1 ^ 2 * a2 ^ 2) - 2 * a1 * a2 * (a1 ^ 2 + a2 ^ 2))) /
      ((1 + a1 ^ 2 * a2 ^ 2) ^ 2 * (1 + b1 ^ 2 * b2 ^ 2) ^ 2 -
        (a1 * a2p + a2 * a1p) ^ 2 * (b1 * b2p + b2 * b1p) ^ 2) := by
    field_simp [hda, hdb, hduv']
  have hR_eq : (((a1 * b1p + Complex.I * (b1 * a1p)) / (1 - a1 ^ 2 * b1 ^ 2)) *
        ((a2p * b2p * (1 + a2 ^ 2 * b2 ^ 2) - 2 * Complex.I * a2 * b2 * (a2 ^ 2 - b2 ^ 2)) /
          (1 - a2 ^ 2 * b2 ^ 2) ^ 2) +
      ((a2 * b2p + Complex.I * (b2 * a2p)) / (1 - a2 ^ 2 * b2 ^ 2)) *
        ((a1p * b1p * (1 + a1 ^ 2 * b1 ^ 2) - 2 * Complex.I * a1 * b1 * (a1 ^ 2 - b1 ^ 2)) /
          (1 - a1 ^ 2 * b1 ^ 2) ^ 2)) /
      (1 + ((a1 * b1p + Complex.I * (b1 * a1p)) / (1 - a1 ^ 2 * b1 ^ 2)) ^ 2 *
        ((a2 * b2p + Complex.I * (b2 * a2p)) / (1 - a2 ^ 2 * b2 ^ 2)) ^ 2) =
      ((1 - a1 ^ 2 * b1 ^ 2) * (a1 * b1p + Complex.I * b1 * a1p) *
          (a2p * b2p * (1 + a2 ^ 2 * b2 ^ 2) - 2 * Complex.I * a2 * b2 * (a2 ^ 2 - b2 ^ 2)) +
        (1 - a2 ^ 2 * b2 ^ 2) * (a2 * b2p + Complex.I * b2 * a2p) *
          (a1p * b1p * (1 + a1 ^ 2 * b1 ^ 2) - 2 * Complex.I * a1 * b1 * (a1 ^ 2 - b1 ^ 2))) /
      ((1 - a1 ^ 2 * b1 ^ 2) ^ 2 * (1 - a2 ^ 2 * b2 ^ 2) ^ 2 +
        (a1 * b1p + Complex.I * b1 * a1p) ^ 2 * (a2 * b2p + Complex.I * b2 * a2p) ^ 2) := by
    rw [← mul_assoc Complex.I b1 a1p, ← mul_assoc Complex.I b2 a2p]
    field_simp [hdu, hdv, hden']
  rw [hL_eq, hR_eq, div_eq_div_iff hduv' hden']
  exact poly_add_identity a1 a1p b1 b1p a2 a2p b2 b2p ha1p2 hb1p2 ha2p2 hb2p2

/-- **Abel's $(1 + 4i)$-multiplication formula** (paper line 710):
$\varphi_{\mathbb{C}}((1 + 4i)z) =
\varphi_{\mathbb{C}}(z)\frac{P(\varphi_{\mathbb{C}}(z)^4)}{Q(\varphi_{\mathbb{C}}(z)^4)}$. -/
theorem complexLemniscateSin_one_add_four_I_mul (z : ℂ)
    (hd1 : 1 - ((lemniscateSin z.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin z.im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hd2 : 1 - ((lemniscateSin (2 * z).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (2 * z).im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hd4 : 1 - ((lemniscateSin (4 * z).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (4 * z).im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hd5 : 1 - ((lemniscateSin ((1 + 4 * Complex.I) * z).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin ((1 + 4 * Complex.I) * z).im : ℝ) : ℂ) ^ 2 ≠ 0)
    (hQ : abelPolyQ (complexLemniscateSin z ^ 4) ≠ 0)
    (hR : starRingEnd ℂ (abelPolyQ (starRingEnd ℂ (complexLemniscateSin z ^ 4))) ≠ 0) :
    complexLemniscateSin ((1 + 4 * Complex.I) * z) =
      complexLemniscateSin z * abelPolyP (complexLemniscateSin z ^ 4) /
        abelPolyQ (complexLemniscateSin z ^ 4) := by
  have hsplit : (1 + 4 * Complex.I) * z = z + Complex.I * (4 * z) := by ring
  have hdv : 1 - ((lemniscateSin (Complex.I * (4 * z)).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (Complex.I * (4 * z)).im : ℝ) : ℂ) ^ 2 ≠ 0 := by
    rw [Complex.I_mul_re, Complex.I_mul_im, lemniscateSin_neg]
    push_cast
    convert hd4 using 1
    ring
  have hduv : 1 - ((lemniscateSin (z + Complex.I * (4 * z)).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (z + Complex.I * (4 * z)).im : ℝ) : ℂ) ^ 2 ≠ 0 := by rwa [← hsplit]
  have h1s4 := one_add_complexLemniscateSin_pow_four_ne_zero hd1 hd2
  have h4z : (4 : ℂ) * z = 2 * (2 * z) := by ring
  have hd4' : 1 - ((lemniscateSin (2 * (2 * z)).re : ℝ) : ℂ) ^ 2 *
      ((lemniscateSin (2 * (2 * z)).im : ℝ) : ℂ) ^ 2 ≠ 0 := by rwa [← h4z]
  have h1s2_4 := one_add_complexLemniscateSin_pow_four_ne_zero hd2 hd4'
  set s : ℂ := complexLemniscateSin z
  set sp : ℂ := complexLemniscateSinDeriv z
  set t : ℂ := s ^ 4
  set D4 : ℂ := 1 + 20 * t - 26 * t ^ 2 + 20 * t ^ 3 + t ^ 4
  set R : ℂ := starRingEnd ℂ (abelPolyQ (starRingEnd ℂ t))
  have hsp2 : sp ^ 2 = 1 - t := complexLemniscateSinDeriv_sq z hd1
  have hsp4 : sp ^ 4 = (1 - t) ^ 2 := by linear_combination (sp ^ 2 + 1 - t) * hsp2
  have h1s4' : 1 + complexLemniscateSin z ^ 4 ≠ 0 := h1s4
  have hD4_ne : D4 ≠ 0 := by
    rw [complexLemniscateSin_two_mul z hd1 hd2] at h1s2_4
    change 1 + (2 * s * sp / (1 + t)) ^ 4 ≠ 0 at h1s2_4
    intro h0
    apply h1s2_4
    field_simp [h1s4']
    change (1 + t) ^ 4 + 2 ^ 4 * s ^ 4 * sp ^ 4 = (1 + t) ^ 4 * 0
    calc (1 + t) ^ 4 + 2 ^ 4 * s ^ 4 * sp ^ 4 = (1 + t) ^ 4 + 16 * t * sp ^ 4 := by dsimp [t]; ring
      _ = D4 := by dsimp [D4]; rw [hsp4]; ring
      _ = (1 + t) ^ 4 * 0 := by rw [h0, mul_zero]
  have hR_eq : R = (1 - 4 * Complex.I) * t ^ 4 - (20 - 12 * Complex.I) * t ^ 3 -
      (10 + 28 * Complex.I) * t ^ 2 + (12 + 20 * Complex.I) * t + 1 := by
    dsimp [R, abelPolyQ]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, Complex.conj_I,
      Complex.conj_ofNat, starRingEnd_self_apply]
    ring
  have hsq_term : (Complex.I * (4 * s * sp * (1 + t) * (1 - 6 * t + t ^ 2))) ^ 2 * s ^ 2 =
      -16 * t * (1 - t) * (1 + t) ^ 2 * (1 - 6 * t + t ^ 2) ^ 2 := by
    calc (Complex.I * (4 * s * sp * (1 + t) * (1 - 6 * t + t ^ 2))) ^ 2 * s ^ 2
        = Complex.I ^ 2 * 16 * t * sp ^ 2 * (1 + t) ^ 2 * (1 - 6 * t + t ^ 2) ^ 2 := by
            dsimp [t]; ring
      _ = -16 * t * (1 - t) * (1 + t) ^ 2 * (1 - 6 * t + t ^ 2) ^ 2 := by
            rw [Complex.I_sq, hsp2]; ring
  have hid_den : D4 ^ 2 + (Complex.I * (4 * s * sp * (1 + t) * (1 - 6 * t + t ^ 2))) ^ 2 * s ^ 2 =
      abelPolyQ t * R := by
    rw [hsq_term, hR_eq]
    have hQ_split : abelPolyQ t =
        (t ^ 4 - 20 * t ^ 3 - 10 * t ^ 2 + 12 * t + 1) +
        Complex.I * (4 * t ^ 4 - 12 * t ^ 3 + 28 * t ^ 2 - 20 * t) := by
      dsimp [abelPolyQ]; ring
    have hR_split : (1 - 4 * Complex.I) * t ^ 4 - (20 - 12 * Complex.I) * t ^ 3 -
        (10 + 28 * Complex.I) * t ^ 2 + (12 + 20 * Complex.I) * t + 1 =
        (t ^ 4 - 20 * t ^ 3 - 10 * t ^ 2 + 12 * t + 1) +
        Complex.I * (-(4 * t ^ 4 - 12 * t ^ 3 + 28 * t ^ 2 - 20 * t)) := by ring
    rw [hQ_split, hR_split, complex_mul_pair]
    dsimp [D4]
    ring
  have hden_add : 1 + s ^ 2 * complexLemniscateSin (Complex.I * (4 * z)) ^ 2 ≠ 0 := by
    rw [complexLemniscateSin_I_mul, complexLemniscateSin_four_mul z hd1 hd2 hd4]
    change 1 + s ^ 2 * (Complex.I *
      (4 * s * sp * (1 + t) * (1 - 6 * t + t ^ 2) / D4)) ^ 2 ≠ 0
    intro h0
    apply mul_ne_zero hQ hR
    have hnum0 : D4 ^ 2 +
        (Complex.I * (4 * s * sp * (1 + t) * (1 - 6 * t + t ^ 2))) ^ 2 * s ^ 2 = 0 := by
      field_simp [pow_ne_zero 2 hD4_ne] at h0
      rw [mul_zero] at h0
      dsimp [t] at h0 ⊢
      linear_combination h0
    linear_combination hnum0 - hid_den
  obtain ⟨hf4, hdf4⟩ := complexLemniscateSin_four_mul_aux z hd1 hd2 hd4
  rw [hsplit, complexLemniscateSin_add z (Complex.I * (4 * z)) hd1 hdv hduv hden_add,
    complexLemniscateSin_I_mul, complexLemniscateSinDeriv_I_mul, hf4, hdf4]
  change (s * (((1 + t) ^ 8 - 96 * t * (1 - t) ^ 2 * (1 + t) ^ 4 + 256 * t ^ 2 * (1 - t) ^ 4) /
        D4 ^ 2) +
      Complex.I * (4 * s * sp * (1 + t) * (1 - 6 * t + t ^ 2) / D4) * sp) /
      (1 + s ^ 2 * (Complex.I * (4 * s * sp * (1 + t) * (1 - 6 * t + t ^ 2) / D4)) ^ 2) =
    s * abelPolyP t / abelPolyQ t
  have hL_eq : (s * (((1 + t) ^ 8 - 96 * t * (1 - t) ^ 2 * (1 + t) ^ 4 +
        256 * t ^ 2 * (1 - t) ^ 4) / D4 ^ 2) +
      Complex.I * (4 * s * sp * (1 + t) * (1 - 6 * t + t ^ 2) / D4) * sp) /
      (1 + s ^ 2 * (Complex.I * (4 * s * sp * (1 + t) * (1 - 6 * t + t ^ 2) / D4)) ^ 2) =
      (s * ((1 + t) ^ 8 - 96 * t * (1 - t) ^ 2 * (1 + t) ^ 4 + 256 * t ^ 2 * (1 - t) ^ 4) +
        Complex.I * (4 * s * sp * (1 + t) * (1 - 6 * t + t ^ 2)) * sp * D4) /
      (D4 ^ 2 + (Complex.I * (4 * s * sp * (1 + t) * (1 - 6 * t + t ^ 2))) ^ 2 * s ^ 2) := by
    have hD4_ne' : 1 + complexLemniscateSin z ^ 4 * 20 - complexLemniscateSin z ^ 8 * 26 +
        complexLemniscateSin z ^ 12 * 20 + complexLemniscateSin z ^ 16 ≠ 0 := by
      convert hD4_ne using 1; dsimp [D4, t]; ring
    field_simp [hD4_ne']
  rw [hL_eq, hid_den, div_eq_div_iff (mul_ne_zero hQ hR) hQ]
  have hid_num : ((1 + t) ^ 8 - 96 * t * (1 - t) ^ 2 * (1 + t) ^ 4 + 256 * t ^ 2 * (1 - t) ^ 4) +
      Complex.I * (4 * sp ^ 2 * (1 + t) * (1 - 6 * t + t ^ 2)) * D4 = abelPolyP t * R := by
    rw [hsp2, hR_eq]
    have hP_split : abelPolyP t =
        (t ^ 4 + 12 * t ^ 3 - 10 * t ^ 2 - 20 * t + 1) +
        Complex.I * (-20 * t ^ 3 + 28 * t ^ 2 - 12 * t + 4) := by
      dsimp [abelPolyP]; ring
    have hR_split : (1 - 4 * Complex.I) * t ^ 4 - (20 - 12 * Complex.I) * t ^ 3 -
        (10 + 28 * Complex.I) * t ^ 2 + (12 + 20 * Complex.I) * t + 1 =
        (t ^ 4 - 20 * t ^ 3 - 10 * t ^ 2 + 12 * t + 1) +
        Complex.I * (-4 * t ^ 4 + 12 * t ^ 3 - 28 * t ^ 2 + 20 * t) := by ring
    rw [hP_split, hR_split, complex_mul_pair]
    dsimp [D4]
    ring
  calc (s * ((1 + t) ^ 8 - 96 * t * (1 - t) ^ 2 * (1 + t) ^ 4 + 256 * t ^ 2 * (1 - t) ^ 4) +
        Complex.I * (4 * s * sp * (1 + t) * (1 - 6 * t + t ^ 2)) * sp * D4) * abelPolyQ t
      = s * (((1 + t) ^ 8 - 96 * t * (1 - t) ^ 2 * (1 + t) ^ 4 + 256 * t ^ 2 * (1 - t) ^ 4) +
          Complex.I * (4 * sp ^ 2 * (1 + t) * (1 - 6 * t + t ^ 2)) * D4) * abelPolyQ t := by
          ring
    _ = s * (abelPolyP t * R) * abelPolyQ t := by rw [hid_num]
    _ = s * abelPolyP t * (abelPolyQ t * R) := by ring

end Papers.arxiv_2410_14349
