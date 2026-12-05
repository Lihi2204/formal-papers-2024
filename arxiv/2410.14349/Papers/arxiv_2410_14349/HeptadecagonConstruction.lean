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

public import Papers.arxiv_2410_14349.ArcConstructions
public import Papers.arxiv_2410_14349.HeptadecagonAlgebra

/-!
# Ruler-and-Compass Construction of the Regular Lemniscate 17-gon

This module formalizes Section 3.2 of Gómez-Molleda and Lario (`arXiv:2410.14349v1`), proving
that the regular $17$-gon on the Bernoulli lemniscate is constructible with ruler and compass:

1. **Trigonometric rewrite of $U = \varphi_{\mathbb{C}}(\omega/(1 + 4i))^4$** (lines 724--730):
   with $P = -1/2 + i/4$, $Q = 1/4 + i$, $Q^* = -1/4 + i$, $\theta = \arg(P)$, $\phi = \arg(Q)$,
   $s = \frac{1}{2}\sqrt{\|Q\|}$, $r = \sqrt{s}$, $A = \|P\| e^{i(\theta + 3\phi/4)}$,
   $B = s e^{i(3\pi/2 - 3\phi/4)}$, $C = s e^{i(\phi/2 - \pi/2)}$, $D = A - B$, and $E = 8 D$,
   $$U = 4\bigl((E r^3 + C) + (P + C) + (Q^* + C)\bigr) =
   4\Bigl(P + Q^* + \frac{3}{2}\sqrt{\|Q\|} e^{i(\phi/2 - \pi/2)} +
   8\bigl(\|P\| e^{i(\theta + 3\phi/4)} - \frac{1}{2}\sqrt{\|Q\|}
   e^{i(3\pi/2 - 3\phi/4)}\bigr) r^3\Bigr).$$
2. **Nine-step construction of $U$** (lines 740--754, Fig. 13): constructs $P, Q, Q^*, s, r, S, R,
   T, A, B, C, D, E, E r, E r^3$, and $U$.
3. **Seven-step construction of $W$ and $V_1$** (lines 829--851, Fig. 14): constructs
   $W = \varphi_{\mathbb{C}}(\omega/(1 + 4i))^2$, $\overline{W}$, $m = \|U\|$, $m\overline{W}$,
   $X = W - m\overline{W}$, $Y = \sqrt{W - m\overline{W}}$,
   $Z = (2\mathrm{Re}(Y), 0)$, $(0, \varphi(2\omega/17))$, and folds onto the lemniscate to
   obtain the first division vertex $V_1$.
4. **Construction of $V_2, \dots, V_{16}$ and the regular lemniscate $17$-gon** (lines 913--953,
   Fig. 20): constructs $V_2$ (doubling $V_1$), $V_3$ (adding $V_1, V_2$), $V_4$ and $V_6$
   (doubling $V_2, V_3$), $V_8$ and $V_7$ (bisecting $O V_1$ and $O V_3$ and reflecting across
   the $x$-axis), $V_5$ (reflecting $V_6$ across the $x$-axis and doubling), and $V_9, \dots,
   V_{16}$ (reflecting $V_1, \dots, V_8$ across $O$), concluding
   `IsConstructibleLemniscatePolygon 17`.

## Main declarations

* `Papers.arxiv_2410_14349.heptadecagonPointP`,
  `Papers.arxiv_2410_14349.heptadecagonPointQ`,
  `Papers.arxiv_2410_14349.heptadecagonPointQStar`,
  `Papers.arxiv_2410_14349.heptadecagonStepS`,
  `Papers.arxiv_2410_14349.heptadecagonStepR`,
  `Papers.arxiv_2410_14349.heptadecagonPointA`,
  `Papers.arxiv_2410_14349.heptadecagonPointB`,
  `Papers.arxiv_2410_14349.heptadecagonPointC`,
  `Papers.arxiv_2410_14349.heptadecagonPointD`,
  `Papers.arxiv_2410_14349.heptadecagonPointE`:
  geometric points in the 9-step construction of $U$ (Section 3.2, Fig. 13).
* `Papers.arxiv_2410_14349.lemniscateDivisionU_eq_trig_construction`,
  `Papers.arxiv_2410_14349.constructibleComplex_lemniscateDivisionU`,
  `Papers.arxiv_2410_14349.constructibleComplex_lemniscateDivisionW`,
  `Papers.arxiv_2410_14349.constructible_lemniscateHeptadecagonVertex_one`:
  trigonometric identity for $U$ and constructibility of $U$, $W$, and $V_1$.
* `Papers.arxiv_2410_14349.constructible_lemniscateHeptadecagonVertex`,
  `Papers.arxiv_2410_14349.lemniscateHeptadecagon_constructible`:
  constructibility of all 17 division vertices $V_0, \dots, V_{16}$ on the Bernoulli lemniscate.

## Source correspondence

* Section 3.2 (lines 719--954 of
  `Arxiv_main_lemniscate.tex`):
  - Trigonometric rewrite of $U = \varphi^4(\omega/(1 + 4i))$ (lines 724--730):
    `lemniscateDivisionU_eq_trig_construction`.
  - Steps 1--9 constructing $U$ (lines 740--754, Fig. 13):
    `heptadecagonPointP`, `heptadecagonPointQ`, `heptadecagonPointQStar`, `heptadecagonStepS`,
    `heptadecagonStepR`, `heptadecagonPointA`, `heptadecagonPointB`, `heptadecagonPointC`,
    `heptadecagonPointD`, `heptadecagonPointE`, `constructibleComplex_lemniscateDivisionU`.
  - Steps 1--7 constructing $W$ and $V_1$ (lines 829--851, Fig. 14):
    `constructibleComplex_lemniscateDivisionW`,
    `constructible_lemniscateHeptadecagonVertex_one`.
  - Construction of $V_2, \dots, V_{16}$ and the full $17$-gon (lines 913--953, Fig. 20):
    `constructible_lemniscateHeptadecagonVertex`, `lemniscateHeptadecagon_constructible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_14349

open EuclideanGeometry Metric Real Set

/-! ### Section 3.2 (Part 1): Trigonometric rewrite and 9-step construction of $U$ -/

/-- The point $P = -1/2 + i/4$ in Section 3.2 (line 728). -/
noncomputable def heptadecagonPointP : ℂ :=
  -(1 / 2 : ℂ) + (1 / 4 : ℂ) * Complex.I

/-- The point $Q = 1/4 + i$ in Section 3.2 (line 728). -/
noncomputable def heptadecagonPointQ : ℂ :=
  (1 / 4 : ℂ) + Complex.I

/-- The reflected point $Q^* = -1/4 + i$ across the $y$-axis in Section 3.2 (line 729). -/
noncomputable def heptadecagonPointQStar : ℂ :=
  -(1 / 4 : ℂ) + Complex.I

/-- The auxiliary radius $s = \frac{1}{2}\sqrt{\|Q\|}$ in Step 2 of Section 3.2 (line 742). -/
noncomputable def heptadecagonStepS : ℝ :=
  (1 / 2 : ℝ) * √‖heptadecagonPointQ‖

/-- The auxiliary radius $r = \sqrt{s}$ in Step 2 of Section 3.2 (line 742). -/
noncomputable def heptadecagonStepR : ℝ :=
  √heptadecagonStepS

/-- The point $A = \|P\| \exp(i(\arg(P) + \frac{3}{4}\arg(Q)))$ in Step 6 (line 747). -/
noncomputable def heptadecagonPointA : ℂ :=
  (‖heptadecagonPointP‖ : ℂ) *
    Complex.exp ((heptadecagonPointP.arg + 3 * heptadecagonPointQ.arg / 4 : ℝ) * Complex.I)

/-- The point $B = s \exp(i(\frac{3\pi}{2} - \frac{3}{4}\arg(Q)))$ in Step 6 (line 747). -/
noncomputable def heptadecagonPointB : ℂ :=
  (heptadecagonStepS : ℂ) *
    Complex.exp ((3 * Real.pi / 2 - 3 * heptadecagonPointQ.arg / 4 : ℝ) * Complex.I)

/-- The point $C = s \exp(i(\frac{1}{2}\arg(Q) - \frac{\pi}{2}))$ in Step 6 (line 747). -/
noncomputable def heptadecagonPointC : ℂ :=
  (heptadecagonStepS : ℂ) *
    Complex.exp ((heptadecagonPointQ.arg / 2 - Real.pi / 2 : ℝ) * Complex.I)

/-- The translated difference $D = A - B$ in Step 7 (line 748). -/
noncomputable def heptadecagonPointD : ℂ :=
  heptadecagonPointA - heptadecagonPointB

/-- The scaled vector $E = 8 D$ in Step 7 (line 748). -/
noncomputable def heptadecagonPointE : ℂ :=
  8 * heptadecagonPointD

private lemma one_add_four_I_eq_four_mul_Q :
    (1 + 4 * Complex.I : ℂ) = 4 * heptadecagonPointQ := by
  unfold heptadecagonPointQ
  ring

private lemma heptadecagonPointQ_ne_zero : heptadecagonPointQ ≠ 0 := by
  intro h
  have := congr_arg Complex.im h
  simp [heptadecagonPointQ] at this

private lemma heptadecagonPointP_ne_zero : heptadecagonPointP ≠ 0 := by
  intro h
  have := congr_arg Complex.im h
  simp [heptadecagonPointP] at this

private lemma heptadecagonPointQ_arg_eq :
    heptadecagonPointQ.arg = (1 + 4 * Complex.I).arg := by
  rw [one_add_four_I_eq_four_mul_Q]
  exact (Complex.arg_real_mul heptadecagonPointQ (by norm_num : (0 : ℝ) < 4)).symm

private lemma heptadecagonStepS_pos : 0 < heptadecagonStepS := by
  unfold heptadecagonStepS
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (norm_pos_iff.mpr heptadecagonPointQ_ne_zero))

private lemma heptadecagonStepR_pos : 0 < heptadecagonStepR :=
  Real.sqrt_pos.mpr heptadecagonStepS_pos

private lemma heptadecagonStepR_sq : heptadecagonStepR ^ 2 = heptadecagonStepS :=
  Real.sq_sqrt heptadecagonStepS_pos.le

private lemma two_mul_stepR_eq_exp_norm :
    2 * heptadecagonStepR = Real.exp ((Complex.log (1 + 4 * Complex.I)).re / 4) := by
  have h14_ne : (1 + 4 * Complex.I : ℂ) ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this
  have hnorm14 : ‖(1 + 4 * Complex.I : ℂ)‖ = 4 * ‖heptadecagonPointQ‖ := by
    rw [one_add_four_I_eq_four_mul_Q, norm_mul]
    simp
  have hlog_re : (Complex.log (1 + 4 * Complex.I)).re = Real.log (4 * ‖heptadecagonPointQ‖) := by
    rw [Complex.log_re, hnorm14]
  have hpos : 0 < 2 * heptadecagonStepR := by linarith [heptadecagonStepR_pos]
  have h4pow : (2 * heptadecagonStepR) ^ 4 =
      (Real.exp ((Complex.log (1 + 4 * Complex.I)).re / 4)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    have hmul : (4 : ℕ) * ((Complex.log (1 + 4 * Complex.I)).re / 4) =
        (Complex.log (1 + 4 * Complex.I)).re := by push_cast; ring
    rw [hmul, hlog_re,
      Real.exp_log (mul_pos (by norm_num) (norm_pos_iff.mpr heptadecagonPointQ_ne_zero))]
    have hs_sq : heptadecagonStepS ^ 2 = (1 / 4 : ℝ) * ‖heptadecagonPointQ‖ := by
      unfold heptadecagonStepS
      have hq : (√‖heptadecagonPointQ‖) ^ 2 = ‖heptadecagonPointQ‖ := Real.sq_sqrt (norm_nonneg _)
      calc ((1 / 2 : ℝ) * √‖heptadecagonPointQ‖) ^ 2
          = (1 / 4 : ℝ) * (√‖heptadecagonPointQ‖) ^ 2 := by ring
        _ = (1 / 4 : ℝ) * ‖heptadecagonPointQ‖ := by rw [hq]
    calc (2 * heptadecagonStepR) ^ 4 = 16 * (heptadecagonStepR ^ 2) ^ 2 := by ring
      _ = 16 * heptadecagonStepS ^ 2 := by rw [heptadecagonStepR_sq]
      _ = 4 * ‖heptadecagonPointQ‖ := by rw [hs_sq]; ring
  have h2pow : ((2 * heptadecagonStepR) ^ 2) ^ 2 =
      ((Real.exp ((Complex.log (1 + 4 * Complex.I)).re / 4)) ^ 2) ^ 2 := by
    linear_combination h4pow
  have hsq_eq : (2 * heptadecagonStepR) ^ 2 =
      (Real.exp ((Complex.log (1 + 4 * Complex.I)).re / 4)) ^ 2 :=
    (sq_eq_sq₀ (sq_nonneg _) (sq_nonneg _)).mp h2pow
  exact (sq_eq_sq₀ hpos.le (Real.exp_pos _).le).mp hsq_eq

private lemma oneAddFourIFourthRoot_eq_polar :
    oneAddFourIFourthRoot =
      (2 * heptadecagonStepR : ℂ) *
        Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I) := by
  rw [oneAddFourIFourthRoot_def, Complex.exp_eq_exp_re_mul_sin_add_cos]
  have hre : (Complex.log (1 + 4 * Complex.I) / 4).re =
      (Complex.log (1 + 4 * Complex.I)).re / 4 := by simp
  have him : (Complex.log (1 + 4 * Complex.I) / 4).im = heptadecagonPointQ.arg / 4 := by
    rw [heptadecagonPointQ_arg_eq, Complex.div_ofNat_im, Complex.log_im]
  rw [hre, him, ← Complex.ofReal_exp, ← two_mul_stepR_eq_exp_norm, Complex.exp_mul_I]
  push_cast
  ring

/-- **Trigonometric rewrite of $U = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^4$** (Section 3.2,
lines 724--727 and 752):
$$U = 4\bigl((E r^3 + C) + (P + C) + (Q^* + C)\bigr) =
4\Bigl(P + Q^* + \frac{3}{2}\sqrt{\|Q\|} e^{i(\phi/2 - \pi/2)} +
8\bigl(\|P\| e^{i(\theta + 3\phi/4)} - \frac{1}{2}\sqrt{\|Q\|}
e^{i(3\pi/2 - 3\phi/4)}\bigr) r^3\Bigr).$$ -/
theorem lemniscateDivisionU_eq_trig_construction :
    lemniscateDivisionU =
      4 * ((heptadecagonPointE * (heptadecagonStepR : ℂ) ^ 3 + heptadecagonPointC) +
        (heptadecagonPointP + heptadecagonPointC) +
        (heptadecagonPointQStar + heptadecagonPointC)) := by
  rw [lemniscateDivisionU_eq_uRadicalFormula, uRadicalFormula_def]
  set r : ℂ := (heptadecagonStepR : ℂ)
  set s : ℂ := (heptadecagonStepS : ℂ)
  have hrs : r ^ 2 = s := by
    calc r ^ 2 = ((heptadecagonStepR ^ 2 : ℝ) : ℂ) := by dsimp [r]; push_cast; ring
      _ = s := by rw [heptadecagonStepR_sq]
  have hs_sq : s ^ 2 = (1 / 4 : ℂ) * (‖heptadecagonPointQ‖ : ℂ) := by
    have hreal : heptadecagonStepS ^ 2 = (1 / 4 : ℝ) * ‖heptadecagonPointQ‖ := by
      unfold heptadecagonStepS
      have hq := Real.sq_sqrt (norm_nonneg heptadecagonPointQ)
      calc ((1 / 2 : ℝ) * √‖heptadecagonPointQ‖) ^ 2
          = (1 / 4 : ℝ) * (√‖heptadecagonPointQ‖) ^ 2 := by ring
        _ = (1 / 4 : ℝ) * ‖heptadecagonPointQ‖ := by rw [hq]
    calc s ^ 2 = ((heptadecagonStepS ^ 2 : ℝ) : ℂ) := by dsimp [s]; push_cast; ring
      _ = (((1 / 4 : ℝ) * ‖heptadecagonPointQ‖ : ℝ) : ℂ) := by rw [hreal]
      _ = (1 / 4 : ℂ) * (‖heptadecagonPointQ‖ : ℂ) := by push_cast; ring
  have hw := oneAddFourIFourthRoot_eq_polar
  change (-3 + 5 * Complex.I) - 3 * Complex.I * oneAddFourIFourthRoot ^ 2 +
      (4 + Complex.I) * oneAddFourIFourthRoot + (-2 + Complex.I) * oneAddFourIFourthRoot ^ 3 =
    4 * ((heptadecagonPointE * r ^ 3 + heptadecagonPointC) +
      (heptadecagonPointP + heptadecagonPointC) +
      (heptadecagonPointQStar + heptadecagonPointC))
  -- Term 1: `4 * (P + Q^*) = -3 + 5 * I`
  have hterm1 : 4 * (heptadecagonPointP + heptadecagonPointQStar) = -3 + 5 * Complex.I := by
    unfold heptadecagonPointP heptadecagonPointQStar
    ring
  -- Term 2: `4 * (3 * C) = -3 * I * w^2`
  have hexp_neg_pi2 : Complex.exp ((-(Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hterm2 : 4 * (3 * heptadecagonPointC) = -3 * Complex.I * oneAddFourIFourthRoot ^ 2 := by
    rw [hw, heptadecagonPointC]
    have hexp1 : Complex.exp (((heptadecagonPointQ.arg / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I) ^ 2 * (-Complex.I) := by
      rw [← Complex.exp_nat_mul, ← hexp_neg_pi2, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp1]
    calc 4 * (3 * (s * (Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I) ^ 2 *
            (-Complex.I))))
        = -12 * Complex.I * s * Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I) ^ 2 := by
            ring
      _ = -12 * Complex.I * r ^ 2 *
            Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I) ^ 2 := by rw [hrs]
      _ = -3 * Complex.I *
            (2 * r * Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I)) ^ 2 := by ring
  -- Term 3: `32 * A * r^3 = (-2 + I) * w^3`
  have hP_polar : (‖heptadecagonPointP‖ : ℂ) *
      Complex.exp ((heptadecagonPointP.arg : ℝ) * Complex.I) = heptadecagonPointP :=
    Complex.norm_mul_exp_arg_mul_I heptadecagonPointP
  have hterm3 : 32 * heptadecagonPointA * r ^ 3 = (-2 + Complex.I) * oneAddFourIFourthRoot ^ 3 := by
    rw [hw, heptadecagonPointA]
    have hexpA : Complex.exp (((heptadecagonPointP.arg + 3 * heptadecagonPointQ.arg / 4 : ℝ) : ℂ) *
        Complex.I) =
        Complex.exp ((heptadecagonPointP.arg : ℝ) * Complex.I) *
          Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I) ^ 3 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h4P : 4 * heptadecagonPointP = -2 + Complex.I := by
      unfold heptadecagonPointP
      ring
    rw [hexpA]
    calc 32 * ((‖heptadecagonPointP‖ : ℂ) *
            (Complex.exp ((heptadecagonPointP.arg : ℝ) * Complex.I) *
              Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I) ^ 3)) * r ^ 3
        = 4 * (8 * ((‖heptadecagonPointP‖ : ℂ) *
            Complex.exp ((heptadecagonPointP.arg : ℝ) * Complex.I)) * r ^ 3 *
            Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I) ^ 3) := by ring
      _ = 4 * (8 * heptadecagonPointP * r ^ 3 *
            Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I) ^ 3) := by rw [hP_polar]
      _ = (4 * heptadecagonPointP) *
            (2 * r * Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I)) ^ 3 := by ring
      _ = (-2 + Complex.I) *
            (2 * r * Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I)) ^ 3 := by rw [h4P]
  -- Term 4: `-32 * B * r^3 = (4 + I) * w`
  have hQ_polar : (‖heptadecagonPointQ‖ : ℂ) *
      Complex.exp ((heptadecagonPointQ.arg : ℝ) * Complex.I) = heptadecagonPointQ :=
    Complex.norm_mul_exp_arg_mul_I heptadecagonPointQ
  have hQ_conj_polar : (‖heptadecagonPointQ‖ : ℂ) *
      Complex.exp ((-(heptadecagonPointQ.arg : ℝ) : ℂ) * Complex.I) =
      starRingEnd ℂ heptadecagonPointQ := by
    have hconj := congr_arg (starRingEnd ℂ) hQ_polar
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, mul_neg] at hconj
    simpa [neg_mul] using hconj
  have hexp_3pi2 : Complex.exp (((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    have harg : ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi / 2 : ℝ) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp_neg_pi2]
  have hterm4 : -32 * heptadecagonPointB * r ^ 3 = (4 + Complex.I) * oneAddFourIFourthRoot := by
    rw [hw, heptadecagonPointB]
    have hexpB : Complex.exp (((3 * Real.pi / 2 - 3 * heptadecagonPointQ.arg / 4 : ℝ) : ℂ) *
        Complex.I) =
        (-Complex.I) * Complex.exp ((-(heptadecagonPointQ.arg : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I) := by
      rw [← hexp_3pi2, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h4Qconj : 4 * Complex.I * starRingEnd ℂ heptadecagonPointQ = 4 + Complex.I := by
      unfold heptadecagonPointQ
      simp only [map_add, map_div₀, map_one, map_ofNat, Complex.conj_I]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -4 * hI2
    rw [hexpB]
    calc -32 * (s * ((-Complex.I) *
            Complex.exp ((-(heptadecagonPointQ.arg : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I))) * r ^ 3
        = 32 * Complex.I * (s * r ^ 2) *
            Complex.exp ((-(heptadecagonPointQ.arg : ℝ) : ℂ) * Complex.I) *
            (r * Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I)) := by ring
      _ = 32 * Complex.I * s ^ 2 *
            Complex.exp ((-(heptadecagonPointQ.arg : ℝ) : ℂ) * Complex.I) *
            (r * Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I)) := by rw [hrs]; ring
      _ = 8 * Complex.I * ((‖heptadecagonPointQ‖ : ℂ) *
            Complex.exp ((-(heptadecagonPointQ.arg : ℝ) : ℂ) * Complex.I)) *
            (r * Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I)) := by
              rw [hs_sq]; ring
      _ = (4 * Complex.I * starRingEnd ℂ heptadecagonPointQ) *
            (2 * r * Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I)) := by
              rw [hQ_conj_polar]; ring
      _ = (4 + Complex.I) *
            (2 * r * Complex.exp ((heptadecagonPointQ.arg / 4 : ℝ) * Complex.I)) := by
              rw [h4Qconj]
  unfold heptadecagonPointE heptadecagonPointD
  linear_combination -hterm1 - hterm2 - hterm3 - hterm4

private lemma oneAddFourIFourthRoot_eq_complexSqrt :
    oneAddFourIFourthRoot = complexSqrt (complexSqrt (1 + 4 * Complex.I)) := by
  set z : ℂ := 1 + 4 * Complex.I
  set w₂ : ℂ := complexSqrt z
  set w₁ : ℂ := complexSqrt w₂
  have hw₂_sq : w₂ ^ 2 = z := complexSqrt_sq z
  have hw₁_sq : w₁ ^ 2 = w₂ := complexSqrt_sq w₂
  have hz_re : z.re = 1 := by simp [z]
  have hz_im : z.im = 4 := by simp [z]
  have hw₂_re_pos : 0 < w₂.re := by
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr (by intro h; rw [h] at hz_re; norm_num at hz_re)
    dsimp [w₂]
    rw [complexSqrt_def, hz_re]
    exact Real.sqrt_pos.mpr (by linarith)
  have hw₁_re_pos : 0 < w₁.re := by
    have hnorm_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr (by
      intro h; have h0 : w₂.re = 0 := by { rw [h]; simp }; linarith)
    dsimp [w₁]
    rw [complexSqrt_def]
    have hle := (abs_le.mp (Complex.abs_re_le_norm w₂)).1
    exact Real.sqrt_pos.mpr (by linarith)
  have harg_lt_pi : z.arg < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi z) ?_
    intro hpi
    have hsin := Complex.sin_arg z
    rw [hpi, Real.sin_pi, hz_im] at hsin
    have h4 : (4 : ℝ) = 0 := (div_eq_zero_iff.mp hsin.symm).resolve_right
      (norm_ne_zero_iff.mpr (by intro h; rw [h] at hz_re; norm_num at hz_re))
    norm_num at h4
  have h4_re_pos : 0 < oneAddFourIFourthRoot.re := by
    rw [oneAddFourIFourthRoot_def, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have him4 : (Complex.log z / 4).im = z.arg / 4 := by
      rw [Complex.div_ofNat_im, Complex.log_im]
    rw [him4]
    have hneg := Complex.neg_pi_lt_arg z
    exact ⟨by linarith, by linarith⟩
  have h4_sq_re_pos : 0 < (oneAddFourIFourthRoot ^ 2).re := by
    rw [oneAddFourIFourthRoot_def, ← Complex.exp_nat_mul, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have him2 : ((2 : ℕ) * (Complex.log z / 4)).im = z.arg / 2 := by
      have : ((2 : ℕ) : ℂ) * (Complex.log z / 4) = Complex.log z / 2 := by push_cast; ring
      rw [this, Complex.div_ofNat_im, Complex.log_im]
    rw [him2]
    have hneg := Complex.neg_pi_lt_arg z
    exact ⟨by linarith, by linarith⟩
  have h4_pow4 : oneAddFourIFourthRoot ^ 4 = z := by
    rw [oneAddFourIFourthRoot_def, ← Complex.exp_nat_mul]
    have h : (4 : ℕ) * (Complex.log z / 4) = Complex.log z := by push_cast; ring
    rw [h, Complex.exp_log (by intro h; rw [h] at hz_re; norm_num at hz_re)]
  have hsq2_eq : oneAddFourIFourthRoot ^ 2 = w₂ := by
    have hfac : (oneAddFourIFourthRoot ^ 2 - w₂) * (oneAddFourIFourthRoot ^ 2 + w₂) = 0 := by
      linear_combination h4_pow4 - hw₂_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hre := congr_arg Complex.re h2
      simp only [Complex.add_re, Complex.zero_re] at hre
      linarith
  have hfac1 : (oneAddFourIFourthRoot - w₁) * (oneAddFourIFourthRoot + w₁) = 0 := by
    linear_combination hsq2_eq - hw₁_sq
  rcases mul_eq_zero.mp hfac1 with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hre := congr_arg Complex.re h2
    simp only [Complex.add_re, Complex.zero_re] at hre
    linarith

/-- **Constructibility of $U = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^4$** (Section 3.2,
Steps 1--9, Fig. 13): both `uRadicalFormula` and `lemniscateDivisionU` are ruler-and-compass
constructible complex numbers. -/
theorem constructibleComplex_lemniscateDivisionU :
    ConstructibleComplex lemniscateDivisionU := by
  rw [lemniscateDivisionU_eq_uRadicalFormula, uRadicalFormula_def,
    oneAddFourIFourthRoot_eq_complexSqrt]
  have h14 : ConstructibleComplex (1 + 4 * Complex.I) :=
    constructibleComplex_add (by simpa using constructibleComplex_rat 1)
      (constructibleComplex_mul (by simpa using constructibleComplex_rat 4) constructibleComplex_I)
  have hw₂ : ConstructibleComplex (complexSqrt (1 + 4 * Complex.I)) :=
    constructibleComplex_complexSqrt h14
  have hw₁ : ConstructibleComplex (complexSqrt (complexSqrt (1 + 4 * Complex.I))) :=
    constructibleComplex_complexSqrt hw₂
  have hc1 : ConstructibleComplex (-3 + 5 * Complex.I) :=
    constructibleComplex_add (by simpa using constructibleComplex_rat (-3))
      (constructibleComplex_mul (by simpa using constructibleComplex_rat 5) constructibleComplex_I)
  have hc2 : ConstructibleComplex (3 * Complex.I *
      (complexSqrt (complexSqrt (1 + 4 * Complex.I))) ^ 2) := by
    rw [sq]
    exact constructibleComplex_mul
      (constructibleComplex_mul (by simpa using constructibleComplex_rat 3) constructibleComplex_I)
      (constructibleComplex_mul hw₁ hw₁)
  have hc3 : ConstructibleComplex ((4 + Complex.I) *
      complexSqrt (complexSqrt (1 + 4 * Complex.I))) :=
    constructibleComplex_mul
      (constructibleComplex_add (by simpa using constructibleComplex_rat 4) constructibleComplex_I)
      hw₁
  have hc4 : ConstructibleComplex ((-2 + Complex.I) *
      (complexSqrt (complexSqrt (1 + 4 * Complex.I))) ^ 3) := by
    have hcube : ConstructibleComplex ((complexSqrt (complexSqrt (1 + 4 * Complex.I))) ^ 3) := by
      have : (complexSqrt (complexSqrt (1 + 4 * Complex.I))) ^ 3 =
          complexSqrt (complexSqrt (1 + 4 * Complex.I)) *
            (complexSqrt (complexSqrt (1 + 4 * Complex.I)) *
              complexSqrt (complexSqrt (1 + 4 * Complex.I))) := by ring
      rw [this]
      exact constructibleComplex_mul hw₁ (constructibleComplex_mul hw₁ hw₁)
    exact constructibleComplex_mul
      (constructibleComplex_add
        (by simpa using constructibleComplex_rat (-2)) constructibleComplex_I)
      hcube
  exact constructibleComplex_add
    (constructibleComplex_add (constructibleComplex_sub hc1 hc2) hc3) hc4

/-! ### Section 3.2 (Part 2): Construction of $W$, $V_1$, and all 17 division vertices -/

/-- **Constructibility of $W = \varphi_{\mathbb{C}}(\omega / (1 + 4i))^2$** (Section 3.2, line 830,
Fig. 14). -/
theorem constructibleComplex_lemniscateDivisionW :
    ConstructibleComplex lemniscateDivisionW := by
  have hU := constructibleComplex_lemniscateDivisionU
  have hWsq : lemniscateDivisionW ^ 2 = lemniscateDivisionU := by
    rw [lemniscateDivisionW_def, lemniscateDivisionU_def]
    ring
  have hfac : (lemniscateDivisionW - complexSqrt lemniscateDivisionU) *
      (lemniscateDivisionW + complexSqrt lemniscateDivisionU) = 0 := by
    linear_combination hWsq - complexSqrt_sq lemniscateDivisionU
  have hsqU := constructibleComplex_complexSqrt hU
  rcases mul_eq_zero.mp hfac with h1 | h2
  · rw [sub_eq_zero.mp h1]
    exact hsqU
  · rw [eq_neg_of_add_eq_zero_left h2]
    exact constructibleComplex_neg hsqU

/-- **Constructibility of the first division vertex $V_1$ of the lemniscate $17$-gon**
(Section 3.2, Steps 1--7, lines 835--851, Fig. 14). -/
theorem constructible_lemniscateHeptadecagonVertex_one :
    ConstructiblePoint (lemniscateRegularPolygonVertex 17 1) := by
  have hU := constructibleComplex_lemniscateDivisionU
  have hW := constructibleComplex_lemniscateDivisionW
  have hm : ConstructibleReal ‖lemniscateDivisionU‖ := constructibleComplex_norm hU
  set Z : ℂ := lemniscateDivisionW -
    (‖lemniscateDivisionU‖ : ℂ) * starRingEnd ℂ lemniscateDivisionW
  have hZ : ConstructibleComplex Z :=
    constructibleComplex_sub hW
      (constructibleComplex_mul (constructibleComplex_iff_re_im.mpr
        ⟨by simpa using hm, by simpa using constructiblePoint_origin⟩)
        (constructibleComplex_conj hW))
  have hY : ConstructibleComplex (complexSqrt Z) := constructibleComplex_complexSqrt hZ
  have hY_re : ConstructibleReal (complexSqrt Z).re := (constructibleComplex_iff_re_im.mp hY).1
  have hsin_eq := lemniscateSin_two_omega_div_seventeen_eq_re_sqrt
  have hsin_pos : 0 < lemniscateSin (2 * lemniscatePetalLength / 17) := by
    have hω := lemniscatePetalLength_pos
    have h0 : (0 : ℝ) ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
      ⟨by linarith, by linarith⟩
    have hm_mem : 2 * lemniscatePetalLength / 17 ∈
        Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
      ⟨by linarith, by linarith⟩
    simpa using strictMonoOn_lemniscateSin h0 hm_mem (by linarith)
  have hZ_ne : Z ≠ 0 := by
    intro hZ0
    dsimp [Z] at hZ0
    rw [hZ0] at hsin_eq
    have : (0 : ℂ) ^ (2⁻¹ : ℂ) = 0 := Complex.zero_cpow (by norm_num)
    rw [this] at hsin_eq
    simp at hsin_eq
    linarith
  have hcpow_sq : (Z ^ (2⁻¹ : ℂ)) ^ 2 = Z := by
    rw [Complex.cpow_def_of_ne_zero hZ_ne, ← Complex.exp_nat_mul]
    have hmul : (2 : ℕ) * (Complex.log Z * (2⁻¹ : ℂ)) = Complex.log Z := by push_cast; ring
    rw [hmul, Complex.exp_log hZ_ne]
  have hfac : (Z ^ (2⁻¹ : ℂ) - complexSqrt Z) * (Z ^ (2⁻¹ : ℂ) + complexSqrt Z) = 0 := by
    linear_combination hcpow_sq - complexSqrt_sq Z
  have hre_cpow : (Z ^ (2⁻¹ : ℂ)).re = (complexSqrt Z).re := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact congr_arg Complex.re (sub_eq_zero.mp h1)
    · exfalso
      have hre_neg : (Z ^ (2⁻¹ : ℂ)).re = -(complexSqrt Z).re := by
        have := congr_arg Complex.re h2
        simp only [Complex.add_re, Complex.zero_re] at this
        linarith
      have hden_pos : 0 < 1 + ‖lemniscateDivisionU‖ := by positivity
      have hnum_pos : 0 < 2 * (Z ^ (2⁻¹ : ℂ)).re := by
        rw [hsin_eq] at hsin_pos
        exact ((div_pos_iff.mp hsin_pos).resolve_right (fun h ↦ by linarith [h.2])).1
      have hnn := complexSqrt_re_nonneg Z
      linarith
  have htwo : ConstructibleReal 2 := by
    convert constructibleReal_add constructiblePoint_unitX constructiblePoint_unitX using 2
    norm_num
  have hsin_c : ConstructibleReal (lemniscateSin (2 * lemniscatePetalLength / 17)) := by
    rw [hsin_eq, hre_cpow]
    exact constructibleReal_div (constructibleReal_mul htwo hY_re)
      (constructibleReal_add constructiblePoint_unitX hm) (by positivity)
  rw [lemniscateRegularPolygonVertex_def, constructiblePoint_lemniscatePointAtArcLength_iff]
  simpa using hsin_c

/-- **Constructibility of every division vertex $V_k$ ($k \in \mathbb{Z}$) of the regular
lemniscate $17$-gon** (Section 3.2, lines 913--953, Fig. 20), following the paper's explicit
sequence $V_1 \mapsto V_2 \mapsto V_3 \mapsto V_4, V_6 \mapsto V_8, V_7 \mapsto V_5$ and
reflection across $O$ for $V_9, \dots, V_{16}$. -/
theorem constructible_lemniscateHeptadecagonVertex (k : ℤ) :
    ConstructiblePoint (lemniscateRegularPolygonVertex 17 k) := by
  have hω := lemniscatePetalLength_pos
  have hV1 : ConstructiblePoint (lemniscateRegularPolygonVertex 17 1) :=
    constructible_lemniscateHeptadecagonVertex_one
  have hV2 : ConstructiblePoint (lemniscateRegularPolygonVertex 17 2) := by
    have h := constructible_lemniscateDouble hV1
    rw [lemniscateRegularPolygonVertex_def]
    convert h using 2
    push_cast; ring
  have hV3 : ConstructiblePoint (lemniscateRegularPolygonVertex 17 3) := by
    have h := constructible_lemniscateAdd hV1 hV2
    rw [lemniscateRegularPolygonVertex_def]
    convert h using 2
    push_cast; ring
  have hV4 : ConstructiblePoint (lemniscateRegularPolygonVertex 17 4) := by
    have h := constructible_lemniscateDouble hV2
    rw [lemniscateRegularPolygonVertex_def]
    convert h using 2
    push_cast; ring
  have hV6 : ConstructiblePoint (lemniscateRegularPolygonVertex 17 6) := by
    have h := constructible_lemniscateDouble hV3
    rw [lemniscateRegularPolygonVertex_def]
    convert h using 2
    push_cast; ring
  -- `V_8` (arc `16ω/17 = ω - ω/17`): bisect `OV_1` (`2ω/17 -> ω/17`) and reflect across `x`-axis
  have hV8 : ConstructiblePoint (lemniscateRegularPolygonVertex 17 8) := by
    have hmem1 : 2 * lemniscatePetalLength * ((1 : ℤ) : ℝ) / (17 : ℕ) ∈
        Icc 0 (lemniscatePetalLength / 2) := by
      push_cast; exact ⟨by positivity, by linarith⟩
    have hhalf1 := (constructible_lemniscateHalf hmem1 hV1).1
    have hrefl := constructiblePoint_of_coords
      (constructibleReal_fst hhalf1) (constructibleReal_neg (constructibleReal_snd hhalf1))
    rw [← lemniscatePointAtArcLength_petalLength_sub] at hrefl
    rw [lemniscateRegularPolygonVertex_def]
    convert hrefl using 2
    push_cast; ring
  -- `V_7` (arc `14ω/17 = ω - 3ω/17`): bisect `OV_3` (`6ω/17 -> 3ω/17`) and reflect across `x`-axis
  have hV7 : ConstructiblePoint (lemniscateRegularPolygonVertex 17 7) := by
    have hmem3 : 2 * lemniscatePetalLength * ((3 : ℤ) : ℝ) / (17 : ℕ) ∈
        Icc 0 (lemniscatePetalLength / 2) := by
      push_cast; exact ⟨by positivity, by linarith⟩
    have hhalf3 := (constructible_lemniscateHalf hmem3 hV3).1
    have hrefl := constructiblePoint_of_coords
      (constructibleReal_fst hhalf3) (constructibleReal_neg (constructibleReal_snd hhalf3))
    rw [← lemniscatePointAtArcLength_petalLength_sub] at hrefl
    rw [lemniscateRegularPolygonVertex_def]
    convert hrefl using 2
    push_cast; ring
  -- `V_5` (arc `10ω/17 = 2 * (ω - 12ω/17)`): reflect `V_6` across `x`-axis and double
  have hV5 : ConstructiblePoint (lemniscateRegularPolygonVertex 17 5) := by
    have hrefl6 := constructiblePoint_of_coords
      (constructibleReal_fst hV6) (constructibleReal_neg (constructibleReal_snd hV6))
    rw [lemniscateRegularPolygonVertex_def,
      ← lemniscatePointAtArcLength_petalLength_sub] at hrefl6
    have hdup := constructible_lemniscateDouble hrefl6
    rw [lemniscateRegularPolygonVertex_def]
    convert hdup using 2
    push_cast; ring
  -- `V_9, ..., V_{16}`: reflections of `V_1, ..., V_8` across `O` (`s ↦ s + ω`)
  have hreflO : ∀ j : ℤ, ConstructiblePoint (lemniscateRegularPolygonVertex 17 j) →
      ConstructiblePoint (lemniscateRegularPolygonVertex 17 (17 - j)) := by
    intro j hj
    have hneg := constructiblePoint_of_coords
      (constructibleReal_neg (constructibleReal_fst hj))
      (constructibleReal_neg (constructibleReal_snd hj))
    have hneg_eq : planarPoint (-(lemniscateRegularPolygonVertex 17 j) 0)
        (-(lemniscateRegularPolygonVertex 17 j) 1) =
        -lemniscateRegularPolygonVertex 17 j := by
      ext i
      fin_cases i <;> simp
    have h2ω : lemniscateRegularPolygonVertex 17 (17 - j) =
        -lemniscateRegularPolygonVertex 17 j := by
      rw [lemniscateRegularPolygonVertex_def, lemniscateRegularPolygonVertex_def]
      set s_j : ℝ := 2 * lemniscatePetalLength * (j : ℝ) / (17 : ℕ)
      have harg : 2 * lemniscatePetalLength * ((17 - j : ℤ) : ℝ) / (17 : ℕ) =
          -s_j + 2 * lemniscatePetalLength := by
        dsimp [s_j]; push_cast; ring
      have hsin : lemniscateSin (-s_j + 2 * lemniscatePetalLength) = -lemniscateSin s_j := by
        rw [lemniscateSin_periodic, lemniscateSin_neg]
      have hderiv :
          lemniscateSinDeriv (-s_j + 2 * lemniscatePetalLength) = lemniscateSinDeriv s_j := by
        rw [lemniscateSinDeriv_periodic, lemniscateSinDeriv_neg]
      rw [harg]
      ext i
      fin_cases i <;> simp [lemniscatePointAtArcLength_def, hsin, hderiv]
    rw [h2ω, ← hneg_eq]
    exact hneg
  refine (isConstructibleLemniscatePolygon_iff_fin (by norm_num : (17 : ℕ) ≠ 0)).mpr ?_ k
  intro ⟨m, hm⟩
  interval_cases m
  · rw [lemniscateRegularPolygonVertex_def]
    simp only [Int.ofNat_zero, Int.cast_zero, mul_zero, zero_div, lemniscatePointAtArcLength_zero]
    exact constructiblePoint_origin
  · exact hV1
  · exact hV2
  · exact hV3
  · exact hV4
  · exact hV5
  · exact hV6
  · exact hV7
  · exact hV8
  · exact hreflO 8 hV8
  · exact hreflO 7 hV7
  · exact hreflO 6 hV6
  · exact hreflO 5 hV5
  · exact hreflO 4 hV4
  · exact hreflO 3 hV3
  · exact hreflO 2 hV2
  · exact hreflO 1 hV1

/-- **Main Theorem (Gómez-Molleda & Lario, `arXiv:2410.14349v1`, Section 3)**: the regular
$17$-gon on the Bernoulli lemniscate is constructible with ruler and compass. -/
theorem lemniscateHeptadecagon_constructible :
    IsConstructibleLemniscatePolygon 17 :=
  constructible_lemniscateHeptadecagonVertex

end Papers.arxiv_2410_14349
