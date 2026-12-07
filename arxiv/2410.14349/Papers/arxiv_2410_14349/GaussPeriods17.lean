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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Gauss Period Tower for $p = 17$ and Gaussian Prime Factorization $17 = (1 + 4i)(1 - 4i)$

This module formalizes the cyclotomic and Gaussian-integer arithmetic background from Section 1
and Section 3.1 of Gómez-Molleda and Lario (`arXiv:2410.14349v1`):

1. **Gauss's period tower for $p = 17$** (Disquisitiones Arithmeticae §354, paper lines 110--122):
   the nested quadratic periods $\alpha_1, \alpha_2, \alpha_3$, the $17$-th root of unity
   $\zeta_{17} = e^{2\pi i / 17}$, their four quadratic equations, the trigonometric evaluation
   $\alpha_3 = 2\cos(2\pi/17)$, Gauss's nested radical formula for $\cos(2\pi/17)$, and the real
   quadratic tower element
   $\varepsilon = 1 + \frac{1}{2}\sqrt{17} - \frac{1}{2}\sqrt{4\sqrt{17} + 17}$
   from the authors' first approach (paper line 189).
2. **Gaussian prime splitting $17 = (1 + 4i)(1 - 4i)$** (paper lines 199 and 713):
   definition of $\pi_{17} = 1 + 4i$ and $\overline{\pi_{17}} = 1 - 4i$ in $\mathbb{Z}[i]$ and
   proof that $1 + 4i$ is prime in $\mathbb{Z}[i]$.

## Main declarations

* `Papers.arxiv_2410_14349.gaussPeriod17Alpha1`,
  `Papers.arxiv_2410_14349.gaussPeriod17Alpha2`,
  `Papers.arxiv_2410_14349.gaussPeriod17Alpha3`,
  `Papers.arxiv_2410_14349.gaussZeta17`,
  `Papers.arxiv_2410_14349.firstApproachEpsilon`:
  Gauss periods, $\zeta_{17}$, and $\varepsilon$.
* `Papers.arxiv_2410_14349.firstApproachEpsilon_pos`,
  `Papers.arxiv_2410_14349.firstApproachEpsilon_sq`,
  `Papers.arxiv_2410_14349.gaussPeriod17Alpha1_sq`,
  `Papers.arxiv_2410_14349.gaussPeriod17Alpha2_sq`,
  `Papers.arxiv_2410_14349.gaussPeriod17Alpha3_sq`,
  `Papers.arxiv_2410_14349.gaussPeriod17Alpha3_eq_two_mul_cos`,
  `Papers.arxiv_2410_14349.gaussZeta17_add_inv`,
  `Papers.arxiv_2410_14349.gaussZeta17_sq`,
  `Papers.arxiv_2410_14349.gaussZeta17_pow_seventeen`,
  `Papers.arxiv_2410_14349.gaussZeta17_ne_one`,
  `Papers.arxiv_2410_14349.cos_two_pi_div_seventeen_eq_nested_radical`:
  quadratic tower relations, $\alpha_3 = 2\cos(2\pi/17)$, and Gauss's nested radical formula.
* `Papers.arxiv_2410_14349.gaussianPi17`,
  `Papers.arxiv_2410_14349.gaussianPi17Conj`,
  `Papers.arxiv_2410_14349.gaussianPi17_mul_conj`,
  `Papers.arxiv_2410_14349.gaussianPi17_prime`:
  Gaussian prime factorization $17 = (1 + 4i)(1 - 4i)$ in $\mathbb{Z}[i]$.

## Source correspondence

* Section 1 (lines 110--122, 188--190, and 199) and Section 3.1 (line 713) of
  `Arxiv_main_lemniscate.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_14349

open Real

/-! ### Section 1: Gauss period tower for $p = 17$ -/

/-- First Gauss period $\alpha_1 = -\frac{1}{2} + \frac{1}{2}\sqrt{17}$ for $p = 17$. -/
noncomputable def gaussPeriod17Alpha1 : ℝ :=
  (-1 / 2 : ℝ) + (1 / 2 : ℝ) * √17

/-- Second Gauss period $\alpha_2 = \frac{1}{2}\alpha_1 + \frac{1}{2}\sqrt{\alpha_1^2 + 4}$. -/
noncomputable def gaussPeriod17Alpha2 : ℝ :=
  (1 / 2 : ℝ) * gaussPeriod17Alpha1 + (1 / 2 : ℝ) * √(gaussPeriod17Alpha1 ^ 2 + 4)

/-- Third Gauss period
$\alpha_3 = \frac{1}{2}\alpha_2 + \frac{1}{2}\sqrt{2\alpha_2^3 + \alpha_2^2 - 12\alpha_2 + 6}$. -/
noncomputable def gaussPeriod17Alpha3 : ℝ :=
  (1 / 2 : ℝ) * gaussPeriod17Alpha2 +
    (1 / 2 : ℝ) * √(2 * gaussPeriod17Alpha2 ^ 3 + gaussPeriod17Alpha2 ^ 2 -
      12 * gaussPeriod17Alpha2 + 6)

/-- Primitive $17$-th root of unity $\zeta_{17} = e^{2\pi i / 17}$. -/
noncomputable def gaussZeta17 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 17)

/-- Real quadratic tower element $\varepsilon = 1 + \frac{1}{2}\sqrt{17} -
\frac{1}{2}\sqrt{4\sqrt{17} + 17}$ from the first approach (paper line 189). -/
noncomputable def firstApproachEpsilon : ℝ :=
  1 + (1 / 2 : ℝ) * √17 - (1 / 2 : ℝ) * √(4 * √17 + 17)

private lemma sq_sqrt_seventeen : (√17 : ℝ) ^ 2 = 17 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt_seventeen_bounds : (4 : ℝ) < √17 ∧ √17 < 42 / 10 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 42 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Positivity $0 < \varepsilon$ of `firstApproachEpsilon`. -/
theorem firstApproachEpsilon_pos : 0 < firstApproachEpsilon := by
  unfold firstApproachEpsilon
  have h17 : 0 ≤ √17 := Real.sqrt_nonneg 17
  have hlt : √(4 * √17 + 17) < 2 + √17 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 + √17)]
    exact Real.sqrt_lt_sqrt (by linarith) (by nlinarith [sq_sqrt_seventeen])
  linarith

/-- Quadratic equation $\varepsilon^2 - (2 + \sqrt{17})\varepsilon + 1 = 0$. -/
theorem firstApproachEpsilon_sq :
    firstApproachEpsilon ^ 2 - (2 + √17) * firstApproachEpsilon + 1 = 0 := by
  unfold firstApproachEpsilon
  have hsq := Real.sq_sqrt (by linarith [Real.sqrt_nonneg 17] : 0 ≤ 4 * √17 + 17)
  linear_combination (1 / 4 : ℝ) * hsq - (1 / 4 : ℝ) * sq_sqrt_seventeen

/-- Quadratic equation $\alpha_1^2 + \alpha_1 - 4 = 0$ (Disquisitiones §354). -/
theorem gaussPeriod17Alpha1_sq : gaussPeriod17Alpha1 ^ 2 + gaussPeriod17Alpha1 - 4 = 0 := by
  unfold gaussPeriod17Alpha1
  linear_combination (1 / 4 : ℝ) * sq_sqrt_seventeen

/-- Quadratic equation $\alpha_2^2 - \alpha_1 \alpha_2 - 1 = 0$ (Disquisitiones §354). -/
theorem gaussPeriod17Alpha2_sq :
    gaussPeriod17Alpha2 ^ 2 - gaussPeriod17Alpha1 * gaussPeriod17Alpha2 - 1 = 0 := by
  unfold gaussPeriod17Alpha2
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ gaussPeriod17Alpha1 ^ 2 + 4)
  linear_combination (1 / 4 : ℝ) * hsq

private lemma gaussPeriod17Alpha1_bounds :
    (3 / 2 : ℝ) < gaussPeriod17Alpha1 ∧ gaussPeriod17Alpha1 < 8 / 5 := by
  obtain ⟨hlo, hhi⟩ := sqrt_seventeen_bounds
  unfold gaussPeriod17Alpha1
  constructor <;> linarith

private lemma gaussPeriod17Alpha2_bounds :
    (2 : ℝ) < gaussPeriod17Alpha2 ∧ gaussPeriod17Alpha2 < 21 / 10 := by
  obtain ⟨h1lo, h1hi⟩ := gaussPeriod17Alpha1_bounds
  have hd_lo : (5 / 2 : ℝ) < √(gaussPeriod17Alpha1 ^ 2 + 4) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  have hd_hi : √(gaussPeriod17Alpha1 ^ 2 + 4) < 13 / 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 5)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  unfold gaussPeriod17Alpha2
  constructor <;> linarith

/-- Quadratic equation $\alpha_3^2 - \alpha_2 \alpha_3 - \frac{3}{2} + 3\alpha_2 -
\frac{1}{2}\alpha_2^3 = 0$ (Disquisitiones §354). -/
theorem gaussPeriod17Alpha3_sq :
    gaussPeriod17Alpha3 ^ 2 - gaussPeriod17Alpha2 * gaussPeriod17Alpha3 -
      3 / 2 + 3 * gaussPeriod17Alpha2 - 1 / 2 * gaussPeriod17Alpha2 ^ 3 = 0 := by
  obtain ⟨h1lo, h1hi⟩ := gaussPeriod17Alpha1_bounds
  obtain ⟨h2lo, h2hi⟩ := gaussPeriod17Alpha2_bounds
  have h1sq : gaussPeriod17Alpha1 ^ 2 = 4 - gaussPeriod17Alpha1 := by
    linear_combination gaussPeriod17Alpha1_sq
  have h2sq : gaussPeriod17Alpha2 ^ 2 = gaussPeriod17Alpha1 * gaussPeriod17Alpha2 + 1 := by
    linear_combination gaussPeriod17Alpha2_sq
  have h2cube : gaussPeriod17Alpha2 ^ 3 =
      (5 - gaussPeriod17Alpha1) * gaussPeriod17Alpha2 + gaussPeriod17Alpha1 := by
    linear_combination (gaussPeriod17Alpha2 + gaussPeriod17Alpha1) * h2sq +
      gaussPeriod17Alpha2 * h1sq
  have hpos : 0 < 2 * gaussPeriod17Alpha2 ^ 3 + gaussPeriod17Alpha2 ^ 2 -
      12 * gaussPeriod17Alpha2 + 6 := by
    rw [h2cube, h2sq]
    nlinarith
  unfold gaussPeriod17Alpha3
  linear_combination (1 / 4 : ℝ) * Real.sq_sqrt hpos.le

private noncomputable def cosPeriod17 (k : ℤ) : ℝ :=
  2 * Real.cos (k * (2 * Real.pi / 17))

private lemma cosPeriod17_neg (k : ℤ) : cosPeriod17 (-k) = cosPeriod17 k := by
  simp [cosPeriod17, neg_mul, Real.cos_neg]

private lemma cosPeriod17_symm {a b : ℤ} (hab : a + b = 17) :
    cosPeriod17 a = cosPeriod17 b := by
  have h1 : cosPeriod17 (-b + 17) = cosPeriod17 (-b) := by
    simp only [cosPeriod17, Int.cast_add, Int.cast_neg, Int.cast_ofNat]
    rw [show (-(b : ℝ) + 17) * (2 * Real.pi / 17) =
      -(b : ℝ) * (2 * Real.pi / 17) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  rw [show a = -b + 17 by omega, h1, cosPeriod17_neg]

private lemma cosPeriod17_mul (a b : ℤ) :
    cosPeriod17 a * cosPeriod17 b = cosPeriod17 (a + b) + cosPeriod17 (a - b) := by
  simp only [cosPeriod17, Int.cast_add, Int.cast_sub]
  rw [show ((a : ℝ) + b) * (2 * Real.pi / 17) =
      (a : ℝ) * (2 * Real.pi / 17) + (b : ℝ) * (2 * Real.pi / 17) by ring,
    show ((a : ℝ) - b) * (2 * Real.pi / 17) =
      (a : ℝ) * (2 * Real.pi / 17) - (b : ℝ) * (2 * Real.pi / 17) by ring,
    Real.cos_add, Real.cos_sub]
  ring

private lemma cosPeriod17_sum_eight :
    cosPeriod17 1 + cosPeriod17 2 + cosPeriod17 3 + cosPeriod17 4 +
      cosPeriod17 5 + cosPeriod17 6 + cosPeriod17 7 + cosPeriod17 8 = -1 := by
  set θ : ℝ := 2 * Real.pi / 17
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
    refine Real.sin_ne_zero_iff.mpr fun n hn ↦ ?_
    have h1 : (n : ℝ) * Real.pi = Real.pi / 17 := by dsimp [θ] at hn; linarith
    have h2 : ((n : ℝ) * 17 - 1) * Real.pi = 0 := by linear_combination 17 * h1
    have h3 : (n : ℝ) * 17 = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right Real.pi_ne_zero)
    exact absurd (by exact_mod_cast h3 : n * 17 = 1) (by omega)
  apply mul_right_cancel₀ hsin_ne
  have htel : ∀ k : ℝ, 2 * Real.cos (k * θ) * Real.sin (θ / 2) =
      Real.sin ((k + 1 / 2) * θ) - Real.sin ((k - 1 / 2) * θ) := fun k ↦ by
    rw [show (k + 1 / 2) * θ = k * θ + θ / 2 by ring,
      show (k - 1 / 2) * θ = k * θ - θ / 2 by ring, Real.sin_add, Real.sin_sub]
    ring
  have h1 := htel 1; have h2 := htel 2; have h3 := htel 3; have h4 := htel 4
  have h5 := htel 5; have h6 := htel 6; have h7 := htel 7; have h8 := htel 8
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8
  have h85 : Real.sin (17 / 2 * θ) = 0 := by
    rw [show 17 / 2 * θ = Real.pi by dsimp [θ]; ring, Real.sin_pi]
  have hhalf : Real.sin (1 / 2 * θ) = Real.sin (θ / 2) := by ring_nf
  have hsum_sin : (cosPeriod17 1 + cosPeriod17 2 + cosPeriod17 3 + cosPeriod17 4 +
      cosPeriod17 5 + cosPeriod17 6 + cosPeriod17 7 + cosPeriod17 8) * Real.sin (θ / 2) =
      -Real.sin (θ / 2) := by
    have hc1 : cosPeriod17 1 = 2 * Real.cos (1 * θ) := by simp [cosPeriod17, θ]
    have hc2 : cosPeriod17 2 = 2 * Real.cos (2 * θ) := by simp [cosPeriod17, θ]
    have hc3 : cosPeriod17 3 = 2 * Real.cos (3 * θ) := by simp [cosPeriod17, θ]
    have hc4 : cosPeriod17 4 = 2 * Real.cos (4 * θ) := by simp [cosPeriod17, θ]
    have hc5 : cosPeriod17 5 = 2 * Real.cos (5 * θ) := by simp [cosPeriod17, θ]
    have hc6 : cosPeriod17 6 = 2 * Real.cos (6 * θ) := by simp [cosPeriod17, θ]
    have hc7 : cosPeriod17 7 = 2 * Real.cos (7 * θ) := by simp [cosPeriod17, θ]
    have hc8 : cosPeriod17 8 = 2 * Real.cos (8 * θ) := by simp [cosPeriod17, θ]
    rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
    simp only [add_mul, one_mul]
    linarith [h1, h2, h3, h4, h5, h6, h7, h8, h85, hhalf]
  simpa using hsum_sin

/-- Gauss's third period equals $2\cos(2\pi/17)$. -/
theorem gaussPeriod17Alpha3_eq_two_mul_cos :
    gaussPeriod17Alpha3 = 2 * Real.cos (2 * Real.pi / 17) := by
  have h9 := cosPeriod17_symm (a := 9) (b := 8) rfl
  have h10 := cosPeriod17_symm (a := 10) (b := 7) rfl
  have h11 := cosPeriod17_symm (a := 11) (b := 6) rfl
  have h12 := cosPeriod17_symm (a := 12) (b := 5) rfl
  have h13 := cosPeriod17_symm (a := 13) (b := 4) rfl
  have h14 := cosPeriod17_symm (a := 14) (b := 3) rfl
  have h15 := cosPeriod17_symm (a := 15) (b := 2) rfl
  have hsum := cosPeriod17_sum_eight
  set p1 := cosPeriod17 1 + cosPeriod17 2 + cosPeriod17 4 + cosPeriod17 8
  set q1 := cosPeriod17 3 + cosPeriod17 5 + cosPeriod17 6 + cosPeriod17 7
  have hp1_prod : p1 * q1 = -4 := by
    have m13 := cosPeriod17_mul 1 3; have m15 := cosPeriod17_mul 1 5
    have m16 := cosPeriod17_mul 1 6; have m17 := cosPeriod17_mul 1 7
    have m23 := cosPeriod17_mul 2 3; have m25 := cosPeriod17_mul 2 5
    have m26 := cosPeriod17_mul 2 6; have m27 := cosPeriod17_mul 2 7
    have m43 := cosPeriod17_mul 4 3; have m45 := cosPeriod17_mul 4 5
    have m46 := cosPeriod17_mul 4 6; have m47 := cosPeriod17_mul 4 7
    have m83 := cosPeriod17_mul 8 3; have m85 := cosPeriod17_mul 8 5
    have m86 := cosPeriod17_mul 8 6; have m87 := cosPeriod17_mul 8 7
    simp only [Int.reduceAdd, Int.reduceSub, cosPeriod17_neg, h9, h10, h11, h13, h14, h15] at *
    have hexp : p1 * q1 = cosPeriod17 1 * cosPeriod17 3 + cosPeriod17 1 * cosPeriod17 5 +
        cosPeriod17 1 * cosPeriod17 6 + cosPeriod17 1 * cosPeriod17 7 +
        cosPeriod17 2 * cosPeriod17 3 + cosPeriod17 2 * cosPeriod17 5 +
        cosPeriod17 2 * cosPeriod17 6 + cosPeriod17 2 * cosPeriod17 7 +
        cosPeriod17 4 * cosPeriod17 3 + cosPeriod17 4 * cosPeriod17 5 +
        cosPeriod17 4 * cosPeriod17 6 + cosPeriod17 4 * cosPeriod17 7 +
        cosPeriod17 8 * cosPeriod17 3 + cosPeriod17 8 * cosPeriod17 5 +
        cosPeriod17 8 * cosPeriod17 6 + cosPeriod17 8 * cosPeriod17 7 := by
      dsimp [p1, q1]; ring
    linarith
  have hp1_eq : p1 = gaussPeriod17Alpha1 := by
    have hpi := Real.pi_pos
    have hc1 : 1 < cosPeriod17 1 := by
      have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
        (show 1 * (2 * Real.pi / 17) < Real.pi / 3 by linarith)
      rw [Real.cos_pi_div_three] at h; dsimp [cosPeriod17]; linarith
    have hc2 : 1 < cosPeriod17 2 := by
      have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
        (show 2 * (2 * Real.pi / 17) < Real.pi / 3 by linarith)
      rw [Real.cos_pi_div_three] at h; dsimp [cosPeriod17]; linarith
    have hc4 : 0 < cosPeriod17 4 := by
      have h := Real.cos_pos_of_mem_Ioo (x := 4 * (2 * Real.pi / 17)) ⟨by linarith, by linarith⟩
      dsimp [cosPeriod17]; linarith
    have hc8 : -2 < cosPeriod17 8 := by
      have hne : Real.cos (8 * (2 * Real.pi / 17)) ≠ -1 := fun hcos ↦ by
        have := Real.injOn_cos ⟨by positivity, by linarith⟩ ⟨by linarith, le_rfl⟩
          (hcos.trans Real.cos_pi.symm)
        linarith
      dsimp [cosPeriod17]
      linarith [lt_of_le_of_ne (Real.neg_one_le_cos (8 * (2 * Real.pi / 17))) (Ne.symm hne)]
    have hsum1 : p1 + q1 = -1 := by
      change (cosPeriod17 1 + cosPeriod17 2 + cosPeriod17 4 + cosPeriod17 8) +
        (cosPeriod17 3 + cosPeriod17 5 + cosPeriod17 6 + cosPeriod17 7) = -1
      linarith
    have hquad : p1 ^ 2 + p1 - 4 = 0 := by
      have h1 := hsum1
      change (cosPeriod17 1 + cosPeriod17 2 + cosPeriod17 4 + cosPeriod17 8) +
        (cosPeriod17 3 + cosPeriod17 5 + cosPeriod17 6 + cosPeriod17 7) = -1 at h1
      dsimp [p1, q1] at hp1_prod ⊢
      linear_combination (cosPeriod17 1 + cosPeriod17 2 + cosPeriod17 4 + cosPeriod17 8) * h1 -
        hp1_prod
    have hfac : (p1 - gaussPeriod17Alpha1) * (p1 + gaussPeriod17Alpha1 + 1) = 0 := by
      linear_combination hquad - gaussPeriod17Alpha1_sq
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact sub_eq_zero.mp h0
    · exfalso; obtain ⟨h1lo, _⟩ := gaussPeriod17Alpha1_bounds; dsimp [p1] at *; linarith
  set p2 := cosPeriod17 1 + cosPeriod17 4
  set q2 := cosPeriod17 2 + cosPeriod17 8
  have hp2_prod : p2 * q2 = -1 := by
    have m12 := cosPeriod17_mul 1 2; have m18 := cosPeriod17_mul 1 8
    have m42 := cosPeriod17_mul 4 2; have m48 := cosPeriod17_mul 4 8
    simp only [Int.reduceAdd, Int.reduceSub, cosPeriod17_neg, h9, h12] at *
    have hexp : p2 * q2 = cosPeriod17 1 * cosPeriod17 2 + cosPeriod17 1 * cosPeriod17 8 +
        cosPeriod17 4 * cosPeriod17 2 + cosPeriod17 4 * cosPeriod17 8 := by
      dsimp [p2, q2]; ring
    linarith
  have hp2_eq : p2 = gaussPeriod17Alpha2 := by
    have hpi := Real.pi_pos
    have hc1 := Real.cos_pos_of_mem_Ioo (x := 1 * (2 * Real.pi / 17)) ⟨by linarith, by linarith⟩
    have hc4 := Real.cos_pos_of_mem_Ioo (x := 4 * (2 * Real.pi / 17)) ⟨by linarith, by linarith⟩
    have hsum2 : p2 + q2 = gaussPeriod17Alpha1 := by
      change (cosPeriod17 1 + cosPeriod17 4) + (cosPeriod17 2 + cosPeriod17 8) = gaussPeriod17Alpha1
      linarith
    have hquad : p2 ^ 2 - gaussPeriod17Alpha1 * p2 - 1 = 0 := by
      linear_combination p2 * hsum2 - hp2_prod
    have hfac : (p2 - gaussPeriod17Alpha2) * (p2 + gaussPeriod17Alpha2 - gaussPeriod17Alpha1) = 0 :=
      by linear_combination hquad - gaussPeriod17Alpha2_sq
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact sub_eq_zero.mp h0
    · exfalso; obtain ⟨_, h1hi⟩ := gaussPeriod17Alpha1_bounds
      obtain ⟨h2lo, _⟩ := gaussPeriod17Alpha2_bounds; dsimp [p2, cosPeriod17] at *; linarith
  have hc1_c4 : cosPeriod17 1 * cosPeriod17 4 = cosPeriod17 3 + cosPeriod17 5 := by
    have m14 := cosPeriod17_mul 1 4
    simp only [Int.reduceAdd, Int.reduceSub, cosPeriod17_neg] at m14; linarith
  have hc35_rel :
      (gaussPeriod17Alpha2 + 1) * (cosPeriod17 3 + cosPeriod17 5) = gaussPeriod17Alpha2 - 1 := by
    have m13 := cosPeriod17_mul 1 3; have m15 := cosPeriod17_mul 1 5
    have m43 := cosPeriod17_mul 4 3; have m45 := cosPeriod17_mul 4 5
    simp only [Int.reduceAdd, Int.reduceSub, cosPeriod17_neg, h9] at *
    have hp2' : p2 = gaussPeriod17Alpha2 := hp2_eq
    have hexp : (gaussPeriod17Alpha2 + 1) * (cosPeriod17 3 + cosPeriod17 5) =
        cosPeriod17 1 * cosPeriod17 3 + cosPeriod17 1 * cosPeriod17 5 +
        cosPeriod17 4 * cosPeriod17 3 + cosPeriod17 4 * cosPeriod17 5 +
        cosPeriod17 3 + cosPeriod17 5 := by
      rw [← hp2']; dsimp [p2]; ring
    dsimp [p1, p2] at *; linarith
  have hc35_val : cosPeriod17 3 + cosPeriod17 5 =
      -3 / 2 + 3 * gaussPeriod17Alpha2 - 1 / 2 * gaussPeriod17Alpha2 ^ 3 := by
    obtain ⟨h2lo, _⟩ := gaussPeriod17Alpha2_bounds
    apply mul_left_cancel₀ (by linarith : gaussPeriod17Alpha2 + 1 ≠ 0)
    rw [hc35_rel]
    linear_combination
      (1 / 2 : ℝ) * (gaussPeriod17Alpha2 ^ 2 +
        (gaussPeriod17Alpha1 + 1) * gaussPeriod17Alpha2 +
        gaussPeriod17Alpha1 ^ 2 + gaussPeriod17Alpha1 - 5) * gaussPeriod17Alpha2_sq +
      (1 / 2 : ℝ) * (gaussPeriod17Alpha1 * gaussPeriod17Alpha2 + 1) * gaussPeriod17Alpha1_sq
  have hc1_quad : cosPeriod17 1 ^ 2 - gaussPeriod17Alpha2 * cosPeriod17 1 -
      3 / 2 + 3 * gaussPeriod17Alpha2 - 1 / 2 * gaussPeriod17Alpha2 ^ 3 = 0 := by
    have hp2' : p2 = gaussPeriod17Alpha2 := hp2_eq; dsimp [p2] at hp2'
    linear_combination cosPeriod17 1 * hp2' - hc1_c4 - hc35_val
  have hc1_gt_c4 : cosPeriod17 4 < cosPeriod17 1 := by
    have hpi := Real.pi_pos
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 1 * (2 * Real.pi / 17))
      (y := 4 * (2 * Real.pi / 17)) (by positivity) (by linarith) (by linarith)
    dsimp [cosPeriod17]; linarith
  have ha3_ge_half : gaussPeriod17Alpha2 / 2 ≤ gaussPeriod17Alpha3 := by
    unfold gaussPeriod17Alpha3
    linarith [Real.sqrt_nonneg (2 * gaussPeriod17Alpha2 ^ 3 + gaussPeriod17Alpha2 ^ 2 -
      12 * gaussPeriod17Alpha2 + 6)]
  have hfac : (cosPeriod17 1 - gaussPeriod17Alpha3) *
      (cosPeriod17 1 + gaussPeriod17Alpha3 - gaussPeriod17Alpha2) = 0 := by
    linear_combination hc1_quad - gaussPeriod17Alpha3_sq
  rcases mul_eq_zero.mp hfac with h0 | h0
  · have : cosPeriod17 1 = gaussPeriod17Alpha3 := sub_eq_zero.mp h0
    dsimp [cosPeriod17] at this; simpa [one_mul] using this.symm
  · exfalso; have hp2' : p2 = gaussPeriod17Alpha2 := hp2_eq; dsimp [p2] at hp2'; linarith

/-- Sum $\zeta_{17} + \zeta_{17}^{-1} = \alpha_3$. -/
theorem gaussZeta17_add_inv : gaussZeta17 + gaussZeta17⁻¹ = (gaussPeriod17Alpha3 : ℂ) := by
  rw [gaussZeta17, ← Complex.exp_neg,
    show 2 * Real.pi * Complex.I / 17 = ((2 * Real.pi / 17 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    show -(((2 * Real.pi / 17 : ℝ) : ℂ) * Complex.I) =
      ((-(2 * Real.pi / 17) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    gaussPeriod17Alpha3_eq_two_mul_cos]
  push_cast; ring

/-- Quadratic equation $\zeta_{17}^2 - \alpha_3 \zeta_{17} + 1 = 0$ (Disquisitiones §354). -/
theorem gaussZeta17_sq : gaussZeta17 ^ 2 - (gaussPeriod17Alpha3 : ℂ) * gaussZeta17 + 1 = 0 := by
  have hne : gaussZeta17 ≠ 0 := Complex.exp_ne_zero _
  calc gaussZeta17 ^ 2 - (gaussPeriod17Alpha3 : ℂ) * gaussZeta17 + 1
      = gaussZeta17 * (gaussZeta17 + gaussZeta17⁻¹ - (gaussPeriod17Alpha3 : ℂ)) := by
          field_simp [hne]; ring
    _ = 0 := by rw [gaussZeta17_add_inv, sub_self, mul_zero]

/-- $\zeta_{17}^{17} = 1$. -/
theorem gaussZeta17_pow_seventeen : gaussZeta17 ^ 17 = 1 := by
  rw [gaussZeta17, ← Complex.exp_nat_mul,
    show (17 : ℕ) * (2 * Real.pi * Complex.I / 17) = 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I]

/-- $\zeta_{17} \neq 1$. -/
theorem gaussZeta17_ne_one : gaussZeta17 ≠ 1 := by
  intro h
  have hre : gaussZeta17.re = (1 : ℂ).re := congr_arg Complex.re h
  rw [gaussZeta17, show 2 * Real.pi * Complex.I / 17 =
    ((2 * Real.pi / 17 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I] at hre
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.one_re] at hre
  have hpi := Real.pi_pos
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi / 17)
    le_rfl (by linarith) (by linarith)
  rw [Real.cos_zero] at hlt; linarith

/-- Gauss's nested radical expression for $\cos(2\pi/17)$ (Disquisitiones §354, paper line 120). -/
theorem cos_two_pi_div_seventeen_eq_nested_radical :
    Real.cos (2 * Real.pi / 17) =
      (-1 + √17 + √(34 - 2 * √17) +
        2 * √(17 + 3 * √17 - √(34 - 2 * √17) - 2 * √(34 + 2 * √17))) / 16 := by
  set A : ℝ := √17
  set B : ℝ := √(34 - 2 * A)
  set C : ℝ := √(34 + 2 * A)
  have hA_lo : (4 : ℝ) < A := sqrt_seventeen_bounds.1
  have hA_hi : A < 42 / 10 := sqrt_seventeen_bounds.2
  have hA_pos : 0 < A := by linarith
  have hA2 : A ^ 2 = 17 := sq_sqrt_seventeen
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by linarith)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by linarith)
  have hB2 : B ^ 2 = 34 - 2 * A := Real.sq_sqrt (by linarith)
  have hC2 : C ^ 2 = 34 + 2 * A := Real.sq_sqrt (by linarith)
  have ha2_eq : gaussPeriod17Alpha2 = (-1 + A + B) / 4 := by
    have hd : √(gaussPeriod17Alpha1 ^ 2 + 4) = B / 2 := by
      have hsq : (B / 2) ^ 2 = gaussPeriod17Alpha1 ^ 2 + 4 := by
        unfold gaussPeriod17Alpha1; linear_combination (1 / 4 : ℝ) * hB2 - (1 / 4 : ℝ) * hA2
      rw [← hsq, Real.sqrt_sq (by linarith)]
    rw [gaussPeriod17Alpha2, hd, gaussPeriod17Alpha1]; dsimp [A]; ring
  set R : ℝ := 17 + 3 * A - B - 2 * C
  have hR_pos : 0 < R := by
    have hB_lt : B < 6 := by nlinarith only [hB2, hB_pos, hA_pos]
    have hC_lt : C < 7 := by nlinarith only [hC2, hC_pos, hA_hi]
    dsimp [R]; linarith
  have h4C : 4 * C = B + A * B := by
    have hsq : (4 * C) ^ 2 = (B + A * B) ^ 2 := by
      linear_combination 16 * hC2 - (1 + A) ^ 2 * hB2 - (30 - 2 * A) * hA2
    have hAB : 0 < A * B := mul_pos hA_pos hB_pos
    nlinarith only [hsq, hAB, hB_pos, hC_pos]
  have hdelta3 : 2 * gaussPeriod17Alpha2 ^ 3 + gaussPeriod17Alpha2 ^ 2 -
      12 * gaussPeriod17Alpha2 + 6 = (√R / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hR_pos.le, ha2_eq]; dsimp [R]
    linear_combination
      ((B + 3 * A - 1) / 32) * hB2 + ((A - 7 + 3 * B) / 32) * hA2 + (1 / 8 : ℝ) * h4C
  have ha3_eq : gaussPeriod17Alpha3 = (-1 + A + B + 2 * √R) / 8 := by
    unfold gaussPeriod17Alpha3; rw [hdelta3, Real.sqrt_sq (by positivity), ha2_eq]; ring
  have hcos := gaussPeriod17Alpha3_eq_two_mul_cos
  linarith

/-! ### Section 2: Gaussian prime factorization $17 = (1 + 4i)(1 - 4i)$ -/

/-- The Gaussian prime $\pi_{17} = 1 + 4i \in \mathbb{Z}[i]$ dividing $17$. -/
@[expose] def gaussianPi17 : GaussianInt := ⟨1, 4⟩

/-- Definitional unfolding of `gaussianPi17`. -/
lemma gaussianPi17_def : gaussianPi17 = ⟨1, 4⟩ := rfl

/-- The conjugate Gaussian prime $\overline{\pi_{17}} = 1 - 4i \in \mathbb{Z}[i]$. -/
def gaussianPi17Conj : GaussianInt := ⟨1, -4⟩

/-- Factorization $17 = (1 + 4i)(1 - 4i)$ in $\mathbb{Z}[i]$ (paper line 199). -/
theorem gaussianPi17_mul_conj : gaussianPi17 * gaussianPi17Conj = 17 := by
  ext <;> decide

/-- $1 + 4i$ is a prime element of the Gaussian integers $\mathbb{Z}[i]$ (paper line 713). -/
theorem gaussianPi17_prime : Prime gaussianPi17 := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime, irreducible_iff]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff] at hu; revert hu; decide
  · have hnorm : gaussianPi17.norm = a.norm * b.norm := by rw [hab, Zsqrtd.norm_mul]
    have h17 : gaussianPi17.norm = 17 := by decide
    have hnat : a.norm.natAbs * b.norm.natAbs = 17 := by
      have h1 : ((a.norm.natAbs * b.norm.natAbs : ℕ) : ℤ) = 17 := by
        rw [Nat.cast_mul, Int.natCast_natAbs, Int.natCast_natAbs,
          abs_of_nonneg (GaussianInt.norm_nonneg a),
          abs_of_nonneg (GaussianInt.norm_nonneg b), ← hnorm, h17]
      exact_mod_cast h1
    rcases (by decide : Nat.Prime 17).eq_one_or_self_of_dvd a.norm.natAbs
      ⟨b.norm.natAbs, hnat.symm⟩ with ha1 | ha17
    · left; rw [← Zsqrtd.norm_eq_one_iff]; exact ha1
    · right; rw [← Zsqrtd.norm_eq_one_iff]; rw [ha17] at hnat; omega

end Papers.arxiv_2410_14349
