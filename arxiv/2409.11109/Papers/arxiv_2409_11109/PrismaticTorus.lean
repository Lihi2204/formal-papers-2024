module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iñaki Garay, Etera R. Livine, "Geometric
   Formula for 2d Ising Zeros: Examples & Numerics", arXiv:2409.11109v4,
   https://arxiv.org/abs/2409.11109v4, DOI: https://doi.org/10.1016/j.geomphys.2024.105406.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11109.PrismaticTorusGeometry

import Mathlib.Topology.Algebra.Order.Field

/-!
# Prismatic Torus Non-Vanishing Benchmark and Asymptotic Vanishing Limits

Formalizes the certified non-vanishing of the toroidal loop polynomial and Ising partition function
at `(r, R, h) = (1, 2, 1)` and all three asymptotic vanishing limits (`r → 0⁺`, `R → +∞`, `h →
+∞`) in Section IV (*Topology matters: the Donut pitfall*,
`IsingCheck-arxiv-vf.tex` lines 2285–2428) of `arXiv:2409.11109v4`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations & source correspondence (`IsingCheck-arxiv-vf.tex`, Section IV)

* Lines 2285–2305: `abs_re_loopPolynomial_prismaticTorus_one_two_one_sub_lt`,
  `abs_im_loopPolynomial_prismaticTorus_one_two_one_sub_lt`,
  `abs_norm_loopPolynomial_prismaticTorus_one_two_one_sub_lt`,
  `loopPolynomial_prismaticTorus_one_two_one_ne_zero`,
  `isingPartition_prismaticTorus_one_two_one_ne_zero`,
  `exists_isingPartition_prismaticTorus_one_two_one_ne_zero`.
* Lines 2376–2417:
  `tendsto_loopPolynomial_prismaticTorus_nhdsGT_zero`,
  `tendsto_loopPolynomial_prismaticTorus_outer_atTop`,
  `tendsto_loopPolynomial_prismaticTorus_height_atTop`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11109

open Finset Function Set Graph

/-! ### 1. Donut Pitfall Non-Vanishing Theorem at `(r, R, h) = (1, 2, 1)` -/

private lemma torusSq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma torusSqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private abbrev Z8 := (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)

private def mkZ8 (c0 c1 c2 c3 c4 c5 c6 c7 : ℤ) : Z8 :=
  ((c0, c1, c2, c3), (c4, c5, c6, c7))

private def addZ8 : Z8 → Z8 → Z8
  | ((x0, x1, x2, x3), (x4, x5, x6, x7)), ((y0, y1, y2, y3), (y4, y5, y6, y7)) =>
      mkZ8 (x0 + y0) (x1 + y1) (x2 + y2) (x3 + y3) (x4 + y4) (x5 + y5) (x6 + y6) (x7 + y7)

private def subZ8 : Z8 → Z8 → Z8
  | ((x0, x1, x2, x3), (x4, x5, x6, x7)), ((y0, y1, y2, y3), (y4, y5, y6, y7)) =>
      mkZ8 (x0 - y0) (x1 - y1) (x2 - y2) (x3 - y3) (x4 - y4) (x5 - y5) (x6 - y6) (x7 - y7)

private def mulZ8 : Z8 → Z8 → Z8
  | ((x0, x1, x2, x3), (x4, x5, x6, x7)), ((y0, y1, y2, y3), (y4, y5, y6, y7)) =>
      mkZ8
        (x0 * y0 + 3 * x1 * y1 + 7 * x2 * y2 + 13 * x3 * y3 + 21 * x4 * y4 +
          39 * x5 * y5 + 91 * x6 * y6 + 273 * x7 * y7)
        (x0 * y1 + x1 * y0 + 7 * x2 * y4 + 13 * x3 * y5 + 7 * x4 * y2 +
          13 * x5 * y3 + 91 * x6 * y7 + 91 * x7 * y6)
        (x0 * y2 + 3 * x1 * y4 + x2 * y0 + 13 * x3 * y6 + 3 * x4 * y1 +
          39 * x5 * y7 + 13 * x6 * y3 + 39 * x7 * y5)
        (x0 * y3 + 3 * x1 * y5 + 7 * x2 * y6 + x3 * y0 + 21 * x4 * y7 +
          3 * x5 * y1 + 7 * x6 * y2 + 21 * x7 * y4)
        (x0 * y4 + x1 * y2 + x2 * y1 + 13 * x3 * y7 + x4 * y0 +
          13 * x5 * y6 + 13 * x6 * y5 + 13 * x7 * y3)
        (x0 * y5 + x1 * y3 + 7 * x2 * y7 + x3 * y1 + 7 * x4 * y6 +
          x5 * y0 + 7 * x6 * y4 + 7 * x7 * y2)
        (x0 * y6 + 3 * x1 * y7 + x2 * y3 + x3 * y2 + 3 * x4 * y5 +
          3 * x5 * y4 + x6 * y0 + 3 * x7 * y1)
        (x0 * y7 + x1 * y6 + x2 * y5 + x3 * y4 + x4 * y3 +
          x5 * y2 + x6 * y1 + x7 * y0)

private noncomputable def evalZ8 : Z8 → ℝ
  | ((c0, c1, c2, c3), (c4, c5, c6, c7)) =>
      c0 + c1 * Real.sqrt 3 + c2 * Real.sqrt 7 + c3 * Real.sqrt 13 +
        c4 * (Real.sqrt 3 * Real.sqrt 7) + c5 * (Real.sqrt 3 * Real.sqrt 13) +
        c6 * (Real.sqrt 7 * Real.sqrt 13) + c7 * (Real.sqrt 3 * Real.sqrt 7 * Real.sqrt 13)

private lemma evalZ8_add (x y : Z8) : evalZ8 (addZ8 x y) = evalZ8 x + evalZ8 y := by
  rcases x with ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩
  rcases y with ⟨⟨y0, y1, y2, y3⟩, ⟨y4, y5, y6, y7⟩⟩
  simp only [evalZ8, addZ8, mkZ8]
  push_cast
  ring

private lemma evalZ8_sub (x y : Z8) : evalZ8 (subZ8 x y) = evalZ8 x - evalZ8 y := by
  rcases x with ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩
  rcases y with ⟨⟨y0, y1, y2, y3⟩, ⟨y4, y5, y6, y7⟩⟩
  simp only [evalZ8, subZ8, mkZ8]
  push_cast
  ring

private lemma evalZ8_mul (x y : Z8) : evalZ8 (mulZ8 x y) = evalZ8 x * evalZ8 y := by
  rcases x with ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩
  rcases y with ⟨⟨y0, y1, y2, y3⟩, ⟨y4, y5, y6, y7⟩⟩
  simp only [evalZ8, mulZ8, mkZ8]
  push_cast
  ring_nf
  rw [torusSq_sqrt3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
  ring

private abbrev CZ8 := Z8 × Z8
private def cC (n : ℤ) : CZ8 := (mkZ8 n 0 0 0 0 0 0 0, mkZ8 0 0 0 0 0 0 0 0)
private def aC (z w : CZ8) : CZ8 := (addZ8 z.1 w.1, addZ8 z.2 w.2)
private def sC (z w : CZ8) : CZ8 := (subZ8 z.1 w.1, subZ8 z.2 w.2)
private def mC (z w : CZ8) : CZ8 :=
  (subZ8 (mulZ8 z.1 w.1) (mulZ8 z.2 w.2), addZ8 (mulZ8 z.1 w.2) (mulZ8 z.2 w.1))
private def pC (z : CZ8) : ℕ → CZ8
  | 0 => cC 1
  | n + 1 => mC (pC z n) z

private noncomputable def evalCZ8 (z : CZ8) : ℂ :=
  (evalZ8 z.1 : ℂ) + Complex.I * (evalZ8 z.2 : ℂ)

private lemma evalCZ8_const (n : ℤ) : evalCZ8 (cC n) = (n : ℂ) := by
  simp [evalCZ8, cC, mkZ8, evalZ8]

private lemma evalCZ8_add (z w : CZ8) : evalCZ8 (aC z w) = evalCZ8 z + evalCZ8 w := by
  simp only [evalCZ8, aC, evalZ8_add]
  push_cast
  ring

private lemma evalCZ8_sub (z w : CZ8) : evalCZ8 (sC z w) = evalCZ8 z - evalCZ8 w := by
  simp only [evalCZ8, sC, evalZ8_sub]
  push_cast
  ring

private lemma evalCZ8_mul (z w : CZ8) : evalCZ8 (mC z w) = evalCZ8 z * evalCZ8 w := by
  simp only [evalCZ8, mC, evalZ8_sub, evalZ8_add, evalZ8_mul]
  push_cast
  linear_combination -(evalZ8 z.2 : ℂ) * (evalZ8 w.2 : ℂ) * Complex.I_sq

private lemma evalCZ8_pow (z : CZ8) (n : ℕ) : evalCZ8 (pC z n) = evalCZ8 z ^ n := by
  induction n with
  | zero => simp [pC, evalCZ8_const]
  | succ k ih => rw [pC, evalCZ8_mul, ih, pow_succ]

private def Y_121 : CZ8 := (mkZ8 0 (-3) 2 0 0 0 0 0, mkZ8 0 0 0 0 0 0 0 0)
private def Uhi3_121 : CZ8 := (mkZ8 0 0 0 0 0 0 0 0, mkZ8 (-5) 0 2 0 0 0 0 0)
private def Uhe6_121 : CZ8 := (mkZ8 0 0 0 0 0 0 0 0, mkZ8 (-2) 0 (-1) 2 0 0 1 0)
private def Yvi2_121 : CZ8 := (mkZ8 2 (-1) 0 0 0 0 0 0, mkZ8 3 (-2) 0 0 0 0 0 0)
private def Yve2_121 : CZ8 := (mkZ8 0 (-2) 0 1 0 0 0 0, mkZ8 (-6) 0 0 0 0 1 0 0)

private def cY_121 := aC (mC (sC Y_121 (cC 1)) Y_121) (cC 1)
private def pY2_121 := aC (aC (pC Y_121 2) Y_121) (cC 1)
private def qY_121 :=
  aC (mC Y_121 (sC (mC Y_121 (aC (mC (sC Y_121 (cC 2)) Y_121) (cC 5))) (cC 2))) (cC 1)
private def pY_121 := mC (aC (mC (sC Y_121 (cC 5)) Y_121) (cC 1)) cY_121
private def cYvi4_121 := aC (mC (sC Yvi2_121 (cC 2)) Yvi2_121) (cC 4)
private def pYvi4_121 := aC (aC (pC Yvi2_121 2) (mC (cC 2) Yvi2_121)) (cC 4)
private def cYve4_121 := aC (mC (sC Yve2_121 (cC 2)) Yve2_121) (cC 4)
private def pYve4_121 := aC (aC (pC Yve2_121 2) (mC (cC 2) Yve2_121)) (cC 4)
private def mid16_121 := aC (aC (mC (pC Yve2_121 2) (aC (mC Yvi2_121
  (sC (mC qY_121 Yvi2_121) (mC (cC 2) pY_121))) (mC (cC 4) qY_121))) (mC (mC (cC 2) Yve2_121)
  (sC (mC Yvi2_121 (aC (sC (cC 0) (mC pY_121 Yvi2_121)) (mC (cC 10) qY_121)))
    (mC (cC 4) pY_121)))) (mC (cC 4) (aC (mC Yvi2_121 (sC (mC qY_121 Yvi2_121) (mC (cC 2) pY_121)))
  (mC (cC 4) qY_121)))
private def symV8_121 := aC (mC Yve2_121 (aC (mC Yvi2_121 (aC (aC Yve2_121 Yvi2_121) (cC 4)))
  (cC 4))) (mC (cC 4) Yvi2_121)
private def t6_121 := mC (pC Uhe6_121 3) (mC Uhi3_121 (mC cYve4_121 (aC (aC (mC (pC cY_121 2)
  (mC (pC Uhi3_121 2) cYvi4_121)) (mC (cC 36) (mC Y_121 (mC cY_121 (mC Uhi3_121 Yvi2_121)))))
  (mC (cC 27) (mC (pC Y_121 2) pYvi4_121)))))
private def t4_121 := mC (cC 18) (mC (pC Uhe6_121 2) (aC (aC (aC (mC (cC 36) (mC Y_121 (mC pY2_121
  (mC Uhi3_121 symV8_121)))) (mC (cC 4) (mC Y_121 (mC cY_121 (mC (pC Uhi3_121 3)
  (mC Yve2_121 cYvi4_121)))))) (mC (cC 3) (mC (pC Uhi3_121 2) mid16_121)))
  (mC (cC 27) (mC (pC Y_121 2) (mC pYve4_121 cYvi4_121)))))
private def t2_121 := mC (cC 108) (mC Uhe6_121 (aC (aC (aC (mC (pC Y_121 2) (mC (pC Uhi3_121 3)
  (mC pYve4_121 cYvi4_121))) (mC (cC 12) (mC Y_121 (mC pY2_121 (mC (pC Uhi3_121 2) symV8_121)))))
  (mC (cC 9) (mC Uhi3_121 mid16_121))) (mC (cC 108) (mC Y_121 (mC cY_121
  (mC Yve2_121 cYvi4_121))))))
private def t0_121 := mC (cC 648) (mC cYve4_121 (aC (aC (mC (cC 3) (mC (pC Y_121 2)
  (mC (pC Uhi3_121 2) pYvi4_121))) (mC (cC 36) (mC Y_121 (mC cY_121 (mC Uhi3_121 Yvi2_121)))))
  (mC (cC 9) (mC (pC cY_121 2) cYvi4_121))))
private def p121ScaledCZ8 : CZ8 := mC (pC (aC Y_121 (cC 1)) 2) (mC (aC Yve2_121 (cC 2))
  (mC (aC Yvi2_121 (cC 2)) (aC (aC (aC t6_121 t4_121) t2_121) t0_121)))

private lemma cY_val : cY_121 = (mkZ8 56 3 (-2) 0 (-12) 0 0 0, mkZ8 0 0 0 0 0 0 0 0) := by decide
private lemma pY2_val : pY2_121 = (mkZ8 56 (-3) 2 0 (-12) 0 0 0, mkZ8 0 0 0 0 0 0 0 0) := by decide
private lemma qY_val :
    qY_121 = (mkZ8 6325 672 (-440) 0 (-1380) 0 0 0, mkZ8 0 0 0 0 0 0 0 0) := by decide
private lemma pY_val :
    pY_121 = (mkZ8 6435 2016 (-1320) 0 (-1404) 0 0 0, mkZ8 0 0 0 0 0 0 0 0) := by
  rw [pY_121, cY_val]
  decide
private lemma cYvi4_val : cYvi4_121 = (mkZ8 (-14) 10 0 0 0 0 0 0, mkZ8 18 (-10) 0 0 0 0 0 0) := by
  decide
private lemma pYvi4_val : pYvi4_121 = (mkZ8 (-6) 6 0 0 0 0 0 0, mkZ8 30 (-18) 0 0 0 0 0 0) := by
  decide
private lemma cYve4_val :
    cYve4_121 = (mkZ8 (-46) 4 0 (-2) 0 8 0 0, mkZ8 12 50 0 (-24) 0 (-2) 0 0) := by decide
private lemma pYve4_val :
    pYve4_121 = (mkZ8 (-46) (-4) 0 2 0 8 0 0, mkZ8 (-12) 50 0 (-24) 0 2 0 0) := by decide
private lemma mid16_val : mid16_121 =
    (mkZ8 13541440 (-8962288) 5866048 4420672 (-2954368) (-2218384) 1451968 (-964480),
     mkZ8 1589568 320400 (-209856) (-279744) (-346752) (-179856) 117696 61056) := by
  rw [mid16_121, qY_val, pY_val]
  decide
private lemma symV8_val :
    symV8_121 = (mkZ8 400 (-232) 0 112 0 (-64) 0 0, mkZ8 (-144) 96 0 (-48) 0 24 0 0) := by decide
private lemma t6_val : t6_121 =
    (mkZ8 (-17511084032) (-13124199936) 8597141504 6184570880
      3818178048 2800252416 (-1831921664) (-1350326784),
     mkZ8 29762985984 18089653248 (-11842695168) (-8522870784)
      (-6494759424) (-4867743744) 3186954240 1859710464) := by
  rw [t6_121, cYve4_val, cY_val, cYvi4_val, pYvi4_val]
  decide
private lemma t4_val : t4_121 =
    (mkZ8 (-47691362304) (-25165458432) 16458799104 12196638720
      10416314880 7820623872 (-5124667392) (-2658728448),
     mkZ8 42528669696 36046992384 (-23601623040) (-17368326144)
      (-9278558208) (-6744038400) 4414574592 3790319616) := by
  rw [t4_121, pY2_val, symV8_val, cY_val, cYvi4_val, mid16_val, pYve4_val]
  decide
private lemma t2_val : t2_121 =
    (mkZ8 (-95046856704) 18934788096 (-12376903680) (-8487493632)
      20729654784 14593913856 (-9548845056) 1849277952,
     mkZ8 33570091008 14613654528 (-9562281984) (-7931437056)
      (-7327853568) (-4919657472) 3222042624 1729880064) := by
  rw [t2_121, pYve4_val, cYvi4_val, pY2_val, symV8_val, mid16_val, cY_val]
  decide
private lemma t0_val : t0_121 =
    (mkZ8 56990490624 (-41362223616) 27070930944 20433088512
      (-12432517632) (-9348742656) 6118281216 (-4457700864),
     mkZ8 13862430720 (-544195584) 353839104 (-398628864)
      (-3023308800) (-1800548352) 1177970688 87340032) := by
  rw [t0_121, cYve4_val, pYvi4_val, cY_val, cYvi4_val]
  decide
private lemma p121ScaledCZ8_eq : p121ScaledCZ8 =
    (mkZ8 476003679121408 225496676855808 (-147622167635968) (-104366206210048)
      (-103872521189376) (-78507002548224) 51394878552064 22774575384576,
     mkZ8 17660987928576 52745553063936 (-34530052110336) (-25028871376896)
      (-3853951322112) (-3007261790208) 1968716187648 5461746112512) := by
  rw [p121ScaledCZ8, t6_val, t4_val, t2_val, t0_val]
  decide

private lemma csq_sqrt3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, torusSq_sqrt3]
  norm_num

private lemma exp_pos_pi_div_three : Complex.exp (Complex.I * (Real.pi / 3)) =
    (1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
  rw [mul_comm Complex.I, ← Complex.ofReal_ofNat 3, ← Complex.ofReal_div, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

private lemma exp_neg_pi_div_three : Complex.exp (-Complex.I * (Real.pi / 3)) =
    (1 / 2 : ℂ) - Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
  rw [show -Complex.I * (Real.pi / 3) = ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

private lemma couplings_one_two_one_evalCZ8 :
    torusCouplingY 1 2 = evalCZ8 Y_121 ∧
      2 * torusCouplingYvi 1 1 = evalCZ8 Yvi2_121 ∧
      2 * torusCouplingYve 2 1 = evalCZ8 Yve2_121 ∧
      3 * torusCouplingYhi 1 2 1 ^ 2 = evalCZ8 Uhi3_121 ∧
      6 * torusCouplingYhe 1 2 1 ^ 2 = evalCZ8 Uhe6_121 := by
  have hexp4_sq : Complex.exp (Complex.I * (Real.pi / 4)) ^ 2 = Complex.I := by
    rw [← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.I * (Real.pi / 4)) =
      (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hsqrt4 : Real.sqrt (1 ^ 2 + 3 * (1 : ℝ) ^ 2) = 2 := by
    rw [show (1 : ℝ) ^ 2 + 3 * 1 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hY : torusCouplingY 1 2 = evalCZ8 Y_121 := by
    rw [torusCouplingY_eq zero_lt_one one_lt_two, Y_121, mkZ8, mkZ8, evalCZ8, evalZ8, evalZ8]
    norm_num
    ring
  have hYvi : 2 * torusCouplingYvi 1 1 = evalCZ8 Yvi2_121 := by
    rw [torusCouplingYvi_eq zero_lt_one zero_lt_one, hsqrt4, exp_neg_pi_div_three, Yvi2_121,
      mkZ8, mkZ8, evalCZ8, evalZ8, evalZ8]
    push_cast
    ring_nf
    rw [csq_sqrt3]
    ring
  have hYve : 2 * torusCouplingYve 2 1 = evalCZ8 Yve2_121 := by
    rw [torusCouplingYve_eq zero_lt_two zero_lt_one, show (1 : ℝ) ^ 2 + 3 * 2 ^ 2 = 13 by norm_num,
      exp_pos_pi_div_three, Yve2_121, mkZ8, mkZ8, evalCZ8, evalZ8, evalZ8]
    push_cast
    ring_nf
    rw [csq_sqrt3]
    ring
  have hYhi2 : 3 * torusCouplingYhi 1 2 1 ^ 2 = evalCZ8 Uhi3_121 := by
    rw [torusCouplingYhi_eq zero_lt_one one_lt_two zero_lt_one, mul_pow, hexp4_sq, hsqrt4,
      show (1 : ℝ) ^ 2 + 1 * 2 + 2 ^ 2 = 7 by norm_num, ← Complex.ofReal_pow, div_pow,
      Real.sq_sqrt (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7),
        Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)]), mul_pow, torusSq_sqrt3, Uhi3_121,
      mkZ8, mkZ8, evalCZ8, evalZ8, evalZ8]
    push_cast
    ring
  have hYhe2 : 6 * torusCouplingYhe 1 2 1 ^ 2 = evalCZ8 Uhe6_121 := by
    have hp13 : 0 ≤ -1 + Real.sqrt 13 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13),
        Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 13)]
    rw [torusCouplingYhe_eq zero_lt_one one_lt_two zero_lt_one, mul_pow, hexp4_sq,
      show (1 : ℝ) ^ 2 + 3 * 2 ^ 2 = 13 by norm_num,
      show (1 : ℝ) ^ 2 + 1 * 2 + 2 ^ 2 = 7 by norm_num, ← Complex.ofReal_pow, div_pow,
      Real.sq_sqrt (mul_nonneg hp13 (by positivity)), mul_pow, torusSq_sqrt3, Uhe6_121,
      mkZ8, mkZ8, evalCZ8, evalZ8, evalZ8]
    push_cast
    ring
  exact ⟨hY, hYvi, hYve, hYhi2, hYhe2⟩

private lemma scaled_loopPolynomial_one_two_one_eq :
    (373248 : ℂ) * loopPolynomial prismaticTorusGraph (prismaticTorusGeomWeight 1 2 1) =
      evalCZ8 p121ScaledCZ8 := by
  rw [prismaticTorusGeomWeight_def, loopPolynomial_prismaticTorusGraph]
  obtain ⟨hY, hYvi, hYve, hYhi2, hYhe2⟩ := couplings_one_two_one_evalCZ8
  dsimp only [p121ScaledCZ8, t6_121, t4_121, t2_121, t0_121, cY_121, pY2_121, qY_121, pY_121,
    cYvi4_121, pYvi4_121, cYve4_121, pYve4_121, mid16_121, symV8_121]
  simp only [evalCZ8_mul, evalCZ8_add, evalCZ8_sub, evalCZ8_pow, evalCZ8_const]
  rw [← hY, ← hYvi, ← hYve, ← hYhi2, ← hYhe2, prismaticTorusLoopPoly_def]
  dsimp only
  rw [show torusCouplingYhi 1 2 1 ^ 4 = (torusCouplingYhi 1 2 1 ^ 2) ^ 2 by ring,
    show torusCouplingYhi 1 2 1 ^ 6 = (torusCouplingYhi 1 2 1 ^ 2) ^ 3 by ring,
    show torusCouplingYhe 1 2 1 ^ 4 = (torusCouplingYhe 1 2 1 ^ 2) ^ 2 by ring,
    show torusCouplingYhe 1 2 1 ^ 6 = (torusCouplingYhe 1 2 1 ^ 2) ^ 3 by ring]
  generalize torusCouplingY 1 2 = a, torusCouplingYhi 1 2 1 ^ 2 = b,
    torusCouplingYhe 1 2 1 ^ 2 = c, torusCouplingYvi 1 1 = d, torusCouplingYve 2 1 = e
  push_cast
  ring

private lemma sqrt_rat_bounds :
    ((173205080756887729 / 1e17 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 173205080756887730 / 1e17) ∧
    ((264575131106459059 / 1e17 : ℝ) < Real.sqrt 7 ∧ Real.sqrt 7 < 264575131106459060 / 1e17) ∧
    ((360555127546398929 / 1e17 : ℝ) < Real.sqrt 13 ∧
      Real.sqrt 13 < 360555127546398930 / 1e17) ∧
    ((458257569495584000 / 1e17 : ℝ) < Real.sqrt 3 * Real.sqrt 7 ∧
      Real.sqrt 3 * Real.sqrt 7 < 458257569495584001 / 1e17) ∧
    ((624499799839839820 / 1e17 : ℝ) < Real.sqrt 3 * Real.sqrt 13 ∧
      Real.sqrt 3 * Real.sqrt 13 < 624499799839839821 / 1e17) ∧
    ((953939201416945649 / 1e17 : ℝ) < Real.sqrt 7 * Real.sqrt 13 ∧
      Real.sqrt 7 * Real.sqrt 13 < 953939201416945650 / 1e17) ∧
    ((1652271164185830606 / 1e17 : ℝ) < Real.sqrt 3 * Real.sqrt 7 * Real.sqrt 13 ∧
      Real.sqrt 3 * Real.sqrt 7 * Real.sqrt 13 < 1652271164185830607 / 1e17) := by
  have hb (n lo hi : ℝ) (hhi : 0 < hi) (h1 : lo ^ 2 < n) (h2 : n < hi ^ 2) :
      lo < Real.sqrt n ∧ Real.sqrt n < hi :=
    ⟨Real.lt_sqrt_of_sq_lt h1, (Real.sqrt_lt' hhi).mpr h2⟩
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) 7, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) 13,
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7) 13,
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 * 7) 13]
  refine ⟨hb 3 _ _ (by norm_num) (by norm_num) (by norm_num),
    hb 7 _ _ (by norm_num) (by norm_num) (by norm_num),
    hb 13 _ _ (by norm_num) (by norm_num) (by norm_num),
    hb (3 * 7) _ _ (by norm_num) (by norm_num) (by norm_num),
    hb (3 * 13) _ _ (by norm_num) (by norm_num) (by norm_num),
    hb (7 * 13) _ _ (by norm_num) (by norm_num) (by norm_num),
    hb (3 * 7 * 13) _ _ (by norm_num) (by norm_num) (by norm_num)⟩

private lemma abs_sub_lt_of_scaled {x t : ℝ} {z : Z8} (hs : 373248 * x = evalZ8 z)
    (hbd : |evalZ8 z - 373248 * t| < 373248 * 1e-6) : |x - t| < 1e-6 := by
  have h : |373248 * x - 373248 * t| < 373248 * 1e-6 := hs ▸ hbd
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 373248)] at h
  linarith

/-- Certified `10⁻⁶` error bound on the real part of `P_torus` at `(1, 2, 1)` (`0.0437193`,
Eq. 2289). -/
theorem abs_re_loopPolynomial_prismaticTorus_one_two_one_sub_lt :
    |(loopPolynomial prismaticTorusGraph (prismaticTorusGeomWeight 1 2 1)).re - 0.0437193| <
      1e-6 := by
  refine abs_sub_lt_of_scaled (z := p121ScaledCZ8.1)
    (by simpa [evalCZ8] using congrArg Complex.re scaled_loopPolynomial_one_two_one_eq) ?_
  rw [p121ScaledCZ8_eq]
  dsimp only [mkZ8, evalZ8]
  rw [abs_lt]
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩, ⟨g1, g2⟩⟩ := sqrt_rat_bounds
  push_cast
  constructor
  · linarith
  · linarith

/-- Certified `10⁻⁶` error bound on the imaginary part of `P_torus` at `(1, 2, 1)` (`-0.0318252`,
Eq. 2289). -/
theorem abs_im_loopPolynomial_prismaticTorus_one_two_one_sub_lt :
    |(loopPolynomial prismaticTorusGraph (prismaticTorusGeomWeight 1 2 1)).im - (-0.0318252)| <
      1e-6 := by
  refine abs_sub_lt_of_scaled (z := p121ScaledCZ8.2)
    (by simpa [evalCZ8] using congrArg Complex.im scaled_loopPolynomial_one_two_one_eq) ?_
  rw [p121ScaledCZ8_eq]
  dsimp only [mkZ8, evalZ8]
  rw [abs_lt]
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩, ⟨g1, g2⟩⟩ := sqrt_rat_bounds
  push_cast
  constructor
  · linarith
  · linarith

/-- Certified `10⁻⁵` error bound on `‖P_torus‖` at `(1, 2, 1)` (`0.054076`, Eq. 2295). -/
theorem abs_norm_loopPolynomial_prismaticTorus_one_two_one_sub_lt :
    |‖loopPolynomial prismaticTorusGraph (prismaticTorusGeomWeight 1 2 1)‖ - 0.054076| < 1e-5 := by
  set z := loopPolynomial prismaticTorusGraph (prismaticTorusGeomWeight 1 2 1)
  have hre := abs_lt.mp abs_re_loopPolynomial_prismaticTorus_one_two_one_sub_lt
  have him := abs_lt.mp abs_im_loopPolynomial_prismaticTorus_one_two_one_sub_lt
  have hn : ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring_nf
  rw [hn, abs_lt]
  constructor
  · linarith [Real.lt_sqrt_of_sq_lt
      (by nlinarith : (0.054076 - 1e-5 : ℝ) ^ 2 < z.re ^ 2 + z.im ^ 2)]
  · linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 0.054076 + 1e-5)).mpr
      (by nlinarith : z.re ^ 2 + z.im ^ 2 < (0.054076 + 1e-5) ^ 2)]

/-- Non-vanishing of `loopPolynomial` at `(r, R, h) = (1, 2, 1)` (lines 2285–2305). -/
theorem loopPolynomial_prismaticTorus_one_two_one_ne_zero :
    loopPolynomial prismaticTorusGraph (prismaticTorusGeomWeight 1 2 1) ≠ 0 := by
  intro h0
  have hn := abs_lt.mp abs_norm_loopPolynomial_prismaticTorus_one_two_one_sub_lt
  rw [h0, norm_zero] at hn
  linarith

/-- Non-vanishing of `isingPartition` at `(1, 2, 1)` couplings away from `cosh (y e) = 0`. -/
theorem isingPartition_prismaticTorus_one_two_one_ne_zero (y : E(prismaticTorusGraph) → ℂ)
    (hcosh : ∀ e, Complex.cosh (y e) ≠ 0)
    (htanh : ∀ e, Complex.tanh (y e) = prismaticTorusGeomWeight 1 2 1 e) :
    isingPartition prismaticTorusGraph y ≠ 0 := by
  rw [ne_eq, isingPartition_eq_zero_iff_loopPolynomial_eq_zero prismaticTorusGraph y hcosh,
    funext htanh]
  exact loopPolynomial_prismaticTorus_one_two_one_ne_zero

/-- Non-vacuity witness for `isingPartition_prismaticTorus_one_two_one_ne_zero`: all five geometric
couplings at `(1, 2, 1)` avoid `±1`, so explicit non-singular complex Ising couplings realize
`prismaticTorusGeomWeight 1 2 1` and yield a nonzero toroidal partition function. -/
theorem exists_isingPartition_prismaticTorus_one_two_one_ne_zero :
    ∃ y : E(prismaticTorusGraph) → ℂ,
      (∀ e, Complex.cosh (y e) ≠ 0) ∧
      (∀ e, Complex.tanh (y e) = prismaticTorusGeomWeight 1 2 1 e) ∧
      isingPartition prismaticTorusGraph y ≠ 0 := by
  obtain ⟨hY, hYvi, hYve, hYhi2, hYhe2⟩ := couplings_one_two_one_evalCZ8
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, _, ⟨e1, _⟩, ⟨f1, _⟩, _⟩ := sqrt_rat_bounds
  have hY_re : (torusCouplingY 1 2).re = 2 * Real.sqrt 7 - 3 * Real.sqrt 3 := by
    have h := congrArg Complex.re hY
    simp [Y_121, mkZ8, evalCZ8, evalZ8] at h
    linarith
  have hY_1 : torusCouplingY 1 2 ≠ 1 := fun hEq ↦ by
    rw [hEq, Complex.one_re] at hY_re
    linarith
  have hY_m1 : torusCouplingY 1 2 ≠ -1 := fun hEq ↦ by
    rw [hEq, Complex.neg_re, Complex.one_re] at hY_re
    linarith
  have hYvi_im : 2 * (torusCouplingYvi 1 1).im = 3 - 2 * Real.sqrt 3 := by
    have h := congrArg Complex.im hYvi
    simp [Yvi2_121, mkZ8, evalCZ8, evalZ8] at h
    linarith
  have hYvi_1 : torusCouplingYvi 1 1 ≠ 1 := fun hEq ↦ by
    rw [hEq, Complex.one_im] at hYvi_im
    linarith
  have hYvi_m1 : torusCouplingYvi 1 1 ≠ -1 := fun hEq ↦ by
    rw [hEq, Complex.neg_im, Complex.one_im] at hYvi_im
    linarith
  have hYve_im : 2 * (torusCouplingYve 2 1).im = -6 + Real.sqrt 3 * Real.sqrt 13 := by
    have h := congrArg Complex.im hYve
    simp [Yve2_121, mkZ8, evalCZ8, evalZ8] at h
    linarith
  have hYve_1 : torusCouplingYve 2 1 ≠ 1 := fun hEq ↦ by
    rw [hEq, Complex.one_im] at hYve_im
    linarith
  have hYve_m1 : torusCouplingYve 2 1 ≠ -1 := fun hEq ↦ by
    rw [hEq, Complex.neg_im, Complex.one_im] at hYve_im
    linarith
  have hYhi2_im : 3 * (torusCouplingYhi 1 2 1 ^ 2).im = -5 + 2 * Real.sqrt 7 := by
    have h := congrArg Complex.im hYhi2
    simp [Uhi3_121, mkZ8, evalCZ8, evalZ8] at h
    linarith
  have hYhi_1 : torusCouplingYhi 1 2 1 ≠ 1 := fun hEq ↦ by
    rw [hEq, one_pow, Complex.one_im] at hYhi2_im
    linarith
  have hYhi_m1 : torusCouplingYhi 1 2 1 ≠ -1 := fun hEq ↦ by
    rw [hEq, neg_one_sq, Complex.one_im] at hYhi2_im
    linarith
  have hYhe2_im : 6 * (torusCouplingYhe 1 2 1 ^ 2).im =
      -2 - Real.sqrt 7 + 2 * Real.sqrt 13 + Real.sqrt 7 * Real.sqrt 13 := by
    have h := congrArg Complex.im hYhe2
    simp [Uhe6_121, mkZ8, evalCZ8, evalZ8] at h
    linarith
  have hYhe_1 : torusCouplingYhe 1 2 1 ≠ 1 := fun hEq ↦ by
    rw [hEq, one_pow, Complex.one_im] at hYhe2_im
    linarith
  have hYhe_m1 : torusCouplingYhe 1 2 1 ≠ -1 := fun hEq ↦ by
    rw [hEq, neg_one_sq, Complex.one_im] at hYhe2_im
    linarith
  obtain ⟨y0, hy0_c, hy0_t⟩ := exists_cosh_ne_zero_and_tanh_eq hY_1 hY_m1
  obtain ⟨yhi, hyhi_c, hyhi_t⟩ := exists_cosh_ne_zero_and_tanh_eq hYhi_1 hYhi_m1
  obtain ⟨yhe, hyhe_c, hyhe_t⟩ := exists_cosh_ne_zero_and_tanh_eq hYhe_1 hYhe_m1
  obtain ⟨yvi, hyvi_c, hyvi_t⟩ := exists_cosh_ne_zero_and_tanh_eq hYvi_1 hYvi_m1
  obtain ⟨yve, hyve_c, hyve_t⟩ := exists_cosh_ne_zero_and_tanh_eq hYve_1 hYve_m1
  let y : E(prismaticTorusGraph) → ℂ := prismaticTorusEdgeWeight y0 yhi yhe yvi yve
  have hc : ∀ e, Complex.cosh (y e) ≠ 0 := fun ⟨z, hz⟩ ↦
    Sym2.ind (fun u v huv ↦ by
      change Complex.cosh (prismaticTorusEdgeWeight y0 yhi yhe yvi yve ⟨s(u, v), huv⟩) ≠ 0
      rw [prismaticTorusEdgeWeight_mk]
      split_ifs with h1 h2
      · rcases u with ⟨_, j⟩
        fin_cases j
        · exact hy0_c
        · exact hyvi_c
        · exact hy0_c
        · exact hyve_c
      · exact hyhi_c
      · exact hyhe_c) z hz
  have ht : ∀ e, Complex.tanh (y e) = prismaticTorusGeomWeight 1 2 1 e := fun ⟨z, hz⟩ ↦
    Sym2.ind (fun u v huv ↦ by
      change Complex.tanh (prismaticTorusEdgeWeight y0 yhi yhe yvi yve ⟨s(u, v), huv⟩) =
        prismaticTorusGeomWeight 1 2 1 ⟨s(u, v), huv⟩
      rw [prismaticTorusGeomWeight_apply, prismaticTorusEdgeWeight_mk, prismaticTorusEdgeWeight_mk]
      split_ifs with h1 h2
      · rcases u with ⟨_, j⟩
        fin_cases j
        · exact hy0_t
        · exact hyvi_t
        · exact hy0_t
        · exact hyve_t
      · exact hyhi_t
      · exact hyhe_t) z hz
  exact ⟨y, hc, ht, isingPartition_prismaticTorus_one_two_one_ne_zero y hc ht⟩

/-! ### 2. All Three Asymptotic Vanishing Theorems (`r → 0⁺`, `R → +∞`, `h → +∞`) -/

private lemma tendsto_prismaticTorusLoopPoly {α : Type*} {l : Filter α}
    {fY fYhi fYhe fYvi fYve : α → ℂ} {lY lYhi lYhe lYvi lYve : ℂ}
    (hY : Filter.Tendsto fY l (nhds lY)) (hYhi : Filter.Tendsto fYhi l (nhds lYhi))
    (hYhe : Filter.Tendsto fYhe l (nhds lYhe)) (hYvi : Filter.Tendsto fYvi l (nhds lYvi))
    (hYve : Filter.Tendsto fYve l (nhds lYve)) :
    Filter.Tendsto (fun x ↦ prismaticTorusLoopPoly (fY x) (fYhi x) (fYhe x) (fYvi x) (fYve x))
      l (nhds (prismaticTorusLoopPoly lY lYhi lYhe lYvi lYve)) := by
  simp_rw [prismaticTorusLoopPoly_def]
  have tC {g : α → ℂ} {a : ℂ} (hg : Filter.Tendsto g l (nhds a)) :=
    ((hg.sub_const 1).mul hg).add_const 1
  have tP {g : α → ℂ} {a : ℂ} (hg : Filter.Tendsto g l (nhds a)) := ((hg.pow 2).add hg).add_const 1
  have hcY := tC hY
  have hcYvi := tC hYvi
  have hcYve := tC hYve
  have hpY := tP hY
  have hpYvi := tP hYvi
  have hpYve := tP hYve
  have hmid :=
    let hq := (hY.mul ((hY.mul (((hY.sub_const 2).mul hY).add_const 5)).sub_const 2)).add_const 1
    let hpy := (((hY.sub_const 5).mul hY).add_const 1).mul hcY
    let h1 := hYvi.mul ((hq.mul hYvi).sub hpy)
    let h2 := (hYvi.mul ((hpy.neg.mul hYvi).add (hq.const_mul 5))).sub hpy
    ((((hYve.pow 2).mul (h1.add hq)).add (hYve.mul h2)).add h1).add hq
  have hsym := (hYve.mul ((hYvi.mul ((hYve.add hYvi).add_const 2)).add_const 1)).add hYvi
  have h6 := (((hYhe.pow 6).mul (hYhi.pow 2)).mul hcYve).mul (((((hcY.pow 2).mul (hYhi.pow 4)).mul
    hcYvi).add ((((hY.const_mul 6).mul hcY).mul (hYhi.pow 2)).mul hYvi)).add
    (((hY.pow 2).const_mul 3).mul hpYvi))
  have h4 := ((hYhe.pow 4).const_mul 3).mul (((((((hY.const_mul 2).mul hpY).mul (hYhi.pow 2)).mul
    hsym).add (((((hY.const_mul 2).mul hcY).mul (hYhi.pow 6)).mul hYve).mul hcYvi)).add
    ((hYhi.pow 4).mul hmid)).add (((hY.pow 2).mul hpYve).mul hcYvi))
  have h2 := ((hYhe.pow 2).const_mul 3).mul (((((((hY.pow 2).mul (hYhi.pow 6)).mul hpYve).mul
    hcYvi).add ((((hY.const_mul 2).mul hpY).mul (hYhi.pow 4)).mul hsym)).add
    ((hYhi.pow 2).mul hmid)).add ((((hY.const_mul 2).mul hcY).mul hYve).mul hcYvi))
  have h0 := hcYve.mul (((((hY.pow 2).const_mul 3).mul (hYhi.pow 4)).mul hpYvi).add
    ((((hY.const_mul 6).mul hcY).mul (hYhi.pow 2)).mul hYvi) |>.add ((hcY.pow 2).mul hcYvi))
  exact ((((hY.add_const 1).pow 2).mul (hYve.add_const 1)).mul (hYvi.add_const 1)).mul
    (((h6.add h4).add h2).add h0)

private lemma prismaticTorusLoopPoly_zero_Yhi_exp_neg_pi_div_three (lY lYhe lYve : ℂ) :
    prismaticTorusLoopPoly lY 0 lYhe (Complex.exp (-Complex.I * (Real.pi / 3))) lYve = 0 := by
  have hcycl : (Complex.exp (-Complex.I * (Real.pi / 3)) - 1) *
      Complex.exp (-Complex.I * (Real.pi / 3)) + 1 = 0 := by
    rw [exp_neg_pi_div_three]
    push_cast
    ring_nf
    rw [Complex.I_sq, csq_sqrt3]
    ring
  rw [prismaticTorusLoopPoly_def]
  dsimp only
  linear_combination (lY + 1) ^ 2 * (lYve + 1) * (Complex.exp (-Complex.I * (Real.pi / 3)) + 1) *
    (3 * lYhe ^ 4 * lY ^ 2 * (lYve ^ 2 + lYve + 1) +
      6 * lYhe ^ 2 * lY * ((lY - 1) * lY + 1) * lYve +
      ((lYve - 1) * lYve + 1) * ((lY - 1) * lY + 1) ^ 2) * hcycl

private lemma hsqrt_ratio {a b : ℝ} (ha : 0 < a) :
    Real.sqrt (a ^ 2 + 3 * b ^ 2) = a * Real.sqrt (1 + 3 * (b * a⁻¹) ^ 2) ∧
      -a + Real.sqrt (a ^ 2 + 3 * b ^ 2) =
        3 * b ^ 2 * a⁻¹ / (1 + Real.sqrt (1 + 3 * (b * a⁻¹) ^ 2)) := by
  have hrad : Real.sqrt (a ^ 2 + 3 * b ^ 2) = a * Real.sqrt (1 + 3 * (b * a⁻¹) ^ 2) := by
    rw [show a ^ 2 + 3 * b ^ 2 = a ^ 2 * (1 + 3 * (b * a⁻¹) ^ 2) by field_simp [ha.ne'],
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  refine ⟨hrad, ?_⟩
  have hsq : (-a + Real.sqrt (a ^ 2 + 3 * b ^ 2)) * (a + Real.sqrt (a ^ 2 + 3 * b ^ 2)) =
      3 * b ^ 2 := by linear_combination Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + 3 * b ^ 2)
  rw [eq_div_iff (by positivity)]
  rw [hrad] at hsq ⊢
  field_simp [ha.ne'] at hsq ⊢
  linarith

private lemma tendsto_pi_mul_rat_const (a : ℝ) : Filter.Tendsto
    (fun u : ℝ ↦ Real.sqrt (1 + 3 * (a * u) ^ 2) - Real.sqrt 3 * a * u) (nhds 0) (nhds 1) := by
  have h1 := (((continuous_id.const_mul a).pow 2).const_mul 3 |>.const_add 1).sqrt.tendsto 0
  have h2 := (continuous_id.const_mul (Real.sqrt 3 * a)).tendsto 0
  simpa using h1.sub h2

private lemma tendsto_inv_of_cont {f : ℝ → ℂ} (hc : ContinuousAt f 0) :
    Filter.Tendsto (fun x : ℝ ↦ f x⁻¹) Filter.atTop (nhds (f 0)) :=
  hc.tendsto.comp tendsto_inv_atTop_zero

private lemma tendsto_inv_zero_of_cont {f : ℝ → ℂ} (hc : ContinuousAt f 0) (h0 : f 0 = 0) :
    Filter.Tendsto (fun x : ℝ ↦ f x⁻¹) Filter.atTop (nhds 0) :=
  h0 ▸ tendsto_inv_of_cont hc

/-- First asymptotic vanishing theorem (`\label{table:asympt-torus}`, left): `r → 0⁺`. -/
theorem tendsto_loopPolynomial_prismaticTorus_nhdsGT_zero {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    Filter.Tendsto (fun r ↦ loopPolynomial prismaticTorusGraph (prismaticTorusGeomWeight r R h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let fY (r : ℝ) : ℂ :=
    (((2 * Real.sqrt (r ^ 2 + r * R + R ^ 2) - Real.sqrt 3 * (R + r)) / (R - r) : ℝ) : ℂ)
  let fYhi (r : ℝ) : ℂ := Complex.exp (Complex.I * (Real.pi / 4)) *
    ((Real.sqrt 3 * r / Real.sqrt ((h + Real.sqrt (h ^ 2 + 3 * r ^ 2)) *
      (r + 2 * R + 2 * Real.sqrt (r ^ 2 + r * R + R ^ 2))) : ℝ) : ℂ)
  let fYhe (r : ℝ) : ℂ := Complex.exp (Complex.I * (Real.pi / 4)) * ((Real.sqrt
    ((-h + Real.sqrt (h ^ 2 + 3 * R ^ 2)) * (2 * r + R + 2 * Real.sqrt (r ^ 2 + r * R + R ^ 2))) /
      (Real.sqrt 3 * R) : ℝ) : ℂ)
  let fYvi (r : ℝ) : ℂ := Complex.exp (-Complex.I * (Real.pi / 3)) *
    (((Real.sqrt (h ^ 2 + 3 * r ^ 2) - Real.sqrt 3 * r) / h : ℝ) : ℂ)
  have hev : (fun r ↦ prismaticTorusLoopPoly (fY r) (fYhi r) (fYhe r) (fYvi r)
      (torusCouplingYve R h)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun r ↦ loopPolynomial prismaticTorusGraph (prismaticTorusGeomWeight r R h) := by
    filter_upwards [Ioo_mem_nhdsGT hR] with r ⟨hr0, hrR⟩
    rw [prismaticTorusGeomWeight_def, loopPolynomial_prismaticTorusGraph,
      torusCouplingY_eq hr0 hrR, torusCouplingYhi_eq hr0 hrR hh,
      torusCouplingYhe_eq hr0 hrR hh, torusCouplingYvi_eq hr0 hh]
    congr 2
    dsimp [fYhi]
    congr 2
    set A := h + Real.sqrt (h ^ 2 + 3 * r ^ 2)
    set B := r + 2 * R + 2 * Real.sqrt (r ^ 2 + r * R + R ^ 2)
    have hA : 0 < A := by positivity
    have hB : 0 < B := by positivity
    have h1 : (-h + Real.sqrt (h ^ 2 + 3 * r ^ 2)) * A = 3 * r ^ 2 := by
      dsimp only [A]
      linear_combination Real.sq_sqrt (by positivity : 0 ≤ h ^ 2 + 3 * r ^ 2)
    have h2 : (-r - 2 * R + 2 * Real.sqrt (r ^ 2 + r * R + R ^ 2)) * B = 3 * r ^ 2 := by
      dsimp only [B]
      linear_combination 4 * Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + r * R + R ^ 2)
    have hprod : (-h + Real.sqrt (h ^ 2 + 3 * r ^ 2)) *
        (-r - 2 * R + 2 * Real.sqrt (r ^ 2 + r * R + R ^ 2)) = (9 * r ^ 4) / (A * B) := by
      rw [eq_div_iff (by positivity)]
      calc _ = ((-h + Real.sqrt (h ^ 2 + 3 * r ^ 2)) * A) *
            ((-r - 2 * R + 2 * Real.sqrt (r ^ 2 + r * R + R ^ 2)) * B) := by ring
        _ = 9 * r ^ 4 := by rw [h1, h2]; ring
    rw [hprod, Real.sqrt_div (by positivity), show (9 : ℝ) * r ^ 4 = (3 * r ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity), div_div,
      div_eq_div_iff (Real.sqrt_pos.mpr (mul_pos hA hB)).ne' (by positivity)]
    linear_combination r ^ 2 * Real.sqrt (A * B) * torusSq_sqrt3
  refine Filter.Tendsto.congr' hev ?_
  rw [← prismaticTorusLoopPoly_zero_Yhi_exp_neg_pi_div_three (fY 0) (fYhe 0) (torusCouplingYve R h)]
  refine tendsto_prismaticTorusLoopPoly ?_ ?_ ?_ ?_ tendsto_const_nhds
  · exact (ContinuousAt.tendsto (by dsimp [fY]; fun_prop (disch := linarith))).mono_left
      nhdsWithin_le_nhds
  · have hc : ContinuousAt fYhi 0 := by
      dsimp [fYhi]
      fun_prop (disch := exact (Real.sqrt_pos.mpr (by positivity)).ne')
    have h0 : fYhi 0 = 0 := by
      dsimp [fYhi]
      simp
    rw [← h0]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  · exact (ContinuousAt.tendsto (by dsimp [fYhe]; fun_prop (disch := positivity))).mono_left
      nhdsWithin_le_nhds
  · have hc : ContinuousAt fYvi 0 := by
      dsimp [fYvi]
      fun_prop (disch := exact hh.ne')
    have h0 : fYvi 0 = Complex.exp (-Complex.I * (Real.pi / 3)) := by
      dsimp [fYvi]
      rw [show h ^ 2 + 3 * (0 : ℝ) ^ 2 = h ^ 2 by ring, Real.sqrt_sq hh.le]
      simp [hh.ne']
    rw [← h0]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Second asymptotic vanishing theorem (`\label{table:asympt-torus}`, center): `R → +∞`. -/
theorem tendsto_loopPolynomial_prismaticTorus_outer_atTop {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    Filter.Tendsto (fun R ↦ loopPolynomial prismaticTorusGraph (prismaticTorusGeomWeight r R h))
      Filter.atTop (nhds 0) := by
  let gY (u : ℝ) : ℂ :=
    (((2 * Real.sqrt ((r * u) ^ 2 + r * u + 1) - Real.sqrt 3 * (1 + r * u)) / (1 - r * u) : ℝ) : ℂ)
  let gYhi (u : ℝ) : ℂ := Complex.exp (Complex.I * (Real.pi / 4)) * ((Real.sqrt
    ((-h + Real.sqrt (h ^ 2 + 3 * r ^ 2)) * (3 * r ^ 2 * u / (r * u + 2 +
      2 * Real.sqrt ((r * u) ^ 2 + r * u + 1)))) / (Real.sqrt 3 * r) : ℝ) : ℂ)
  let gYhe (u : ℝ) : ℂ := Complex.exp (Complex.I * (Real.pi / 4)) * ((Real.sqrt
    ((-h * u + Real.sqrt ((h * u) ^ 2 + 3)) * (2 * r * u + 1 +
      2 * Real.sqrt ((r * u) ^ 2 + r * u + 1))) / Real.sqrt 3 : ℝ) : ℂ)
  let gYve (u : ℝ) : ℂ := Complex.exp (Complex.I * (Real.pi / 3)) *
    ((h * u / (Real.sqrt ((h * u) ^ 2 + 3) + Real.sqrt 3) : ℝ) : ℂ)
  have hev : (fun R : ℝ ↦ prismaticTorusLoopPoly (gY R⁻¹) (gYhi R⁻¹) (gYhe R⁻¹)
      (torusCouplingYvi r h) (gYve R⁻¹)) =ᶠ[Filter.atTop]
      fun R ↦ loopPolynomial prismaticTorusGraph (prismaticTorusGeomWeight r R h) := by
    filter_upwards [Filter.eventually_gt_atTop r] with R hrR
    have hR := hr.trans hrR
    have hradR : Real.sqrt (r ^ 2 + r * R + R ^ 2) =
        R * Real.sqrt ((r * R⁻¹) ^ 2 + r * R⁻¹ + 1) := by
      rw [show r ^ 2 + r * R + R ^ 2 = R ^ 2 * ((r * R⁻¹) ^ 2 + r * R⁻¹ + 1) by field_simp [hR.ne'],
        Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
    have hdR : Real.sqrt (h ^ 2 + 3 * R ^ 2) = R * Real.sqrt ((h * R⁻¹) ^ 2 + 3) := by
      rw [show h ^ 2 + 3 * R ^ 2 = R ^ 2 * ((h * R⁻¹) ^ 2 + 3) by field_simp [hR.ne'],
        Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
    rw [prismaticTorusGeomWeight_def, loopPolynomial_prismaticTorusGraph,
      torusCouplingY_eq hr hrR, torusCouplingYhi_eq hr hrR hh,
      torusCouplingYhe_eq hr hrR hh, torusCouplingYve_eq hR hh]
    congr 1
    · dsimp [gY]
      congr 1
      rw [hradR]
      field_simp [hR.ne', (sub_pos.mpr hrR).ne']
    · dsimp [gYhi]
      congr 5
      have hB : 0 < r + 2 * R + 2 * Real.sqrt (r ^ 2 + r * R + R ^ 2) := by positivity
      have h2 : (-r - 2 * R + 2 * Real.sqrt (r ^ 2 + r * R + R ^ 2)) *
          (r + 2 * R + 2 * Real.sqrt (r ^ 2 + r * R + R ^ 2)) = 3 * r ^ 2 := by
        linear_combination 4 * Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + r * R + R ^ 2)
      rw [div_eq_iff (by positivity)]
      rw [hradR] at h2 ⊢
      field_simp [hR.ne'] at h2 ⊢
      linarith
    · dsimp [gYhe]
      congr 1
      rw [hdR, hradR]
      have hfac : (-h + R * Real.sqrt ((h * R⁻¹) ^ 2 + 3)) * (2 * r + R +
          2 * (R * Real.sqrt ((r * R⁻¹) ^ 2 + r * R⁻¹ + 1))) = R ^ 2 * ((-h * R⁻¹ +
          Real.sqrt ((h * R⁻¹) ^ 2 + 3)) * (2 * r * R⁻¹ + 1 +
          2 * Real.sqrt ((r * R⁻¹) ^ 2 + r * R⁻¹ + 1))) := by field_simp [hR.ne']
      rw [hfac, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
      field_simp [hR.ne', torusSqrt3_pos.ne']
    · dsimp [gYve]
      congr 2
      have hsum : 0 < Real.sqrt (h ^ 2 + 3 * R ^ 2) + Real.sqrt 3 * R := by positivity
      have hsq : (Real.sqrt (h ^ 2 + 3 * R ^ 2) - Real.sqrt 3 * R) *
          (Real.sqrt (h ^ 2 + 3 * R ^ 2) + Real.sqrt 3 * R) = h ^ 2 := by
        linear_combination Real.sq_sqrt (by positivity : 0 ≤ h ^ 2 + 3 * R ^ 2) -
          R ^ 2 * torusSq_sqrt3
      rw [div_eq_div_iff (by positivity) hh.ne']
      rw [hdR] at hsq ⊢
      field_simp [hR.ne'] at hsq ⊢
      linarith
  refine Filter.Tendsto.congr' hev ?_
  have hl0 : prismaticTorusLoopPoly (gY 0) 0 (gYhe 0) (torusCouplingYvi r h) 0 = 0 := by
    have hgY0 : gY 0 = ((2 - Real.sqrt 3 : ℝ) : ℂ) := by
      dsimp [gY]
      norm_num
    have hgYhe0_pow : gYhe 0 ^ 4 = -3 := by
      have hg0 : gYhe 0 = Complex.exp (Complex.I * (Real.pi / 4)) *
          ((Real.sqrt (Real.sqrt 3 * 3) / Real.sqrt 3 : ℝ) : ℂ) := by
        dsimp [gYhe]
        norm_num
      rw [hg0, mul_pow, ← Complex.exp_nat_mul, show (4 : ℕ) * (Complex.I * (Real.pi / 4)) =
          Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I, ← Complex.ofReal_pow,
        div_pow, show (Real.sqrt (Real.sqrt 3 * 3)) ^ 4 =
          ((Real.sqrt (Real.sqrt 3 * 3)) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity),
        show Real.sqrt 3 ^ 4 = 9 by linear_combination (Real.sqrt 3 ^ 2 + 3) * torusSq_sqrt3]
      push_cast
      linear_combination (-1 : ℂ) * csq_sqrt3
    have hcY0 : (gY 0 - 1) * gY 0 + 1 = 3 * gY 0 := by
      rw [hgY0]
      push_cast
      linear_combination csq_sqrt3
    rw [prismaticTorusLoopPoly_def]
    dsimp only
    have hcore : 3 * gYhe 0 ^ 4 * gY 0 ^ 2 + ((gY 0 - 1) * gY 0 + 1) ^ 2 = 0 := by
      rw [hgYhe0_pow, hcY0]
      ring
    linear_combination (gY 0 + 1) ^ 2 * (torusCouplingYvi r h + 1) *
      ((torusCouplingYvi r h - 1) * torusCouplingYvi r h + 1) * hcore
  rw [← hl0]
  refine tendsto_prismaticTorusLoopPoly ?_ ?_ ?_ tendsto_const_nhds ?_
  · exact tendsto_inv_of_cont (f := gY) (by dsimp only [gY]; fun_prop (disch := norm_num))
  · exact tendsto_inv_zero_of_cont (f := gYhi)
      (by dsimp only [gYhi]; fun_prop (disch := first | positivity | norm_num))
      (by dsimp only [gYhi]; simp)
  · exact tendsto_inv_of_cont (f := gYhe) (by dsimp only [gYhe]; fun_prop (disch := positivity))
  · exact tendsto_inv_zero_of_cont (f := gYve)
      (by dsimp only [gYve]; fun_prop (disch := positivity)) (by dsimp only [gYve]; simp)

/-- Third asymptotic vanishing theorem (`\label{table:asympt-torus}`, right): `h → +∞`. -/
theorem tendsto_loopPolynomial_prismaticTorus_height_atTop {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    Filter.Tendsto (fun h ↦ loopPolynomial prismaticTorusGraph (prismaticTorusGeomWeight r R h))
      Filter.atTop (nhds 0) := by
  have hR := hr.trans hrR
  let kYhi (u : ℝ) : ℂ := Complex.exp (Complex.I * (Real.pi / 4)) * ((Real.sqrt
    ((3 * r ^ 2 * u / (1 + Real.sqrt (1 + 3 * (r * u) ^ 2))) *
      (-r - 2 * R + 2 * Real.sqrt (r ^ 2 + r * R + R ^ 2))) / (Real.sqrt 3 * r) : ℝ) : ℂ)
  let kYhe (u : ℝ) : ℂ := Complex.exp (Complex.I * (Real.pi / 4)) * ((Real.sqrt
    ((3 * R ^ 2 * u / (1 + Real.sqrt (1 + 3 * (R * u) ^ 2))) *
      (2 * r + R + 2 * Real.sqrt (r ^ 2 + r * R + R ^ 2))) / (Real.sqrt 3 * R) : ℝ) : ℂ)
  let kYvi (u : ℝ) : ℂ := Complex.exp (-Complex.I * (Real.pi / 3)) *
    ((Real.sqrt (1 + 3 * (r * u) ^ 2) - Real.sqrt 3 * r * u : ℝ) : ℂ)
  let kYve (u : ℝ) : ℂ := Complex.exp (Complex.I * (Real.pi / 3)) *
    ((Real.sqrt (1 + 3 * (R * u) ^ 2) - Real.sqrt 3 * R * u : ℝ) : ℂ)
  have hev : (fun h : ℝ ↦ prismaticTorusLoopPoly (torusCouplingY r R) (kYhi h⁻¹) (kYhe h⁻¹)
      (kYvi h⁻¹) (kYve h⁻¹)) =ᶠ[Filter.atTop]
      fun h ↦ loopPolynomial prismaticTorusGraph (prismaticTorusGeomWeight r R h) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with h hh
    rw [prismaticTorusGeomWeight_def, loopPolynomial_prismaticTorusGraph,
      torusCouplingYhi_eq hr hrR hh, torusCouplingYhe_eq hr hrR hh,
      torusCouplingYvi_eq hr hh, torusCouplingYve_eq hR hh]
    congr 1
    · dsimp only [kYhi]
      rw [(hsqrt_ratio hh).2]
    · dsimp only [kYhe]
      rw [(hsqrt_ratio hh).2]
    · dsimp only [kYvi]
      congr 2
      rw [(hsqrt_ratio hh).1]
      field_simp [hh.ne']
    · dsimp only [kYve]
      congr 2
      rw [(hsqrt_ratio hh).1]
      field_simp [hh.ne']
  refine Filter.Tendsto.congr' hev ?_
  rw [← prismaticTorusLoopPoly_zero_Yhi_exp_neg_pi_div_three (torusCouplingY r R) 0
    (Complex.exp (Complex.I * (Real.pi / 3)))]
  refine tendsto_prismaticTorusLoopPoly tendsto_const_nhds ?_ ?_ ?_ ?_
  · exact tendsto_inv_zero_of_cont (by fun_prop (disch := positivity)) (by dsimp only [kYhi]; simp)
  · exact tendsto_inv_zero_of_cont (by fun_prop (disch := positivity)) (by dsimp only [kYhe]; simp)
  · have ht : Filter.Tendsto (fun u ↦ Complex.exp (-Complex.I * (Real.pi / 3)) *
        ((Real.sqrt (1 + 3 * (r * u) ^ 2) - Real.sqrt 3 * r * u : ℝ) : ℂ)) (nhds 0)
        (nhds (Complex.exp (-Complex.I * (Real.pi / 3)) * ((1 : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_pi_mul_rat_const r))
    rw [Complex.ofReal_one, mul_one] at ht
    exact ht.comp tendsto_inv_atTop_zero
  · have ht : Filter.Tendsto (fun u ↦ Complex.exp (Complex.I * (Real.pi / 3)) *
        ((Real.sqrt (1 + 3 * (R * u) ^ 2) - Real.sqrt 3 * R * u : ℝ) : ℂ)) (nhds 0)
        (nhds (Complex.exp (Complex.I * (Real.pi / 3)) * ((1 : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_pi_mul_rat_const R))
    rw [Complex.ofReal_one, mul_one] at ht
    exact ht.comp tendsto_inv_atTop_zero

end Papers.arxiv_2409_11109
