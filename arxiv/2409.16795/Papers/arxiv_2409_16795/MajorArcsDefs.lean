module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2409_16795.CubicGauss
public import Papers.arxiv_2409_16795.Dissection
public import Papers.arxiv_2409_16795.Oscillatory
public import Papers.arxiv_2409_16795.QuadraticGauss

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Major-Arc Definitions, Truncated Sums, and Fourier Integral $K(\beta)$

This module defines the dyadic quadratic Weyl sum $g(\alpha_1, \alpha_2; X)$, the truncated
squarefree divisor set $D(\alpha, w)$, the truncated major-arc approximation $F^*_w(\alpha)$, the
two-dimensional oscillatory integral $K(\beta)$, and the truncated major-arc singular series
$\mathscr{S}_0(\alpha, w)$ from Sections 3–5 of Jörg Brüdern and Simon L. Rydin Myerson,
*"Expander estimates for cubes"* (`arXiv:2409.16795`), together with their basic definitional and
Fubini/splitting identities.

## Main declarations

- `Papers.«arxiv-2409.16795».quadWeylSumDyadic`: dyadic quadratic Weyl sum
  $g(\alpha_1, \alpha_2; X) = \sum_{X < x \le 2X} e(\alpha_1 x + \alpha_2 x^2)$.
- `Papers.«arxiv-2409.16795».quadWeylSumDyadic_eq_sub`,
  `Papers.«arxiv-2409.16795».cubicDiffRawSum_eq_sum_dyadicQuadWeylSum`,
  `Papers.«arxiv-2409.16795».cubicDiffWeylSum_eq_sum_divisors_quadWeylSumDyadic`,
  `Papers.«arxiv-2409.16795».dyadicQuadOscIntegral_eq_sub`: difference identities for dyadic
  quadratic sums and integrals and rearrangement `\eqref{38}` of $F_w(\alpha)$.
- `Papers.«arxiv-2409.16795».majorTruncDivisorSet`,
  `Papers.«arxiv-2409.16795».majorTruncCubicSum`: truncated divisor set $D(\alpha, w)$ and sum
  $F^*_w(\alpha)$.
- `Papers.«arxiv-2409.16795».majorArcDoubleIntegral`,
  `Papers.«arxiv-2409.16795».norm_majorArcDoubleIntegral_le_self`,
  `Papers.«arxiv-2409.16795».majorArcDoubleIntegral_eq_integral_dyadicQuadOscIntegral`: major-arc
  double integral $K(\beta)$, trivial bound $|K(\beta)| \le \sqrt{P}\, P$, and iterated integral
  identity in terms of $J$.
- `Papers.«arxiv-2409.16795».majorTruncSingularSeries`: truncated singular series
  $\mathscr{S}_0(\alpha, w)$.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\eqref{37}`, `\eqref{38}`, lines
  461–466): `quadWeylSumDyadic`, `quadWeylSumDyadic_eq_sub`,
  `cubicDiffRawSum_eq_sum_dyadicQuadWeylSum`, `cubicDiffWeylSum_eq_sum_divisors_quadWeylSumDyadic`,
  `dyadicQuadOscIntegral_eq_sub`.
- `expander-accepted-arxiv.tex` (`\eqref{313}`, `\eqref{314-}`,
  lines 519–524): `majorTruncDivisorSet`, `mem_majorTruncDivisorSet_iff`, `majorTruncCubicSum`.
- `expander-accepted-arxiv.tex` (`\eqref{321}`, line 541):
  `majorArcDoubleIntegral`, `norm_majorArcDoubleIntegral_le_self`,
  `majorArcDoubleIntegral_eq_integral_dyadicQuadOscIntegral`.
- `expander-accepted-arxiv.tex` (`\eqref{326}`, lines 702–705):
  `majorTruncSingularSeries`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius

/-! ### Dyadic quadratic Weyl sums, integrals, and rearrangement `\eqref{38}` -/

/-- Dyadic quadratic Weyl sum
$g(\alpha_1, \alpha_2; X) = \sum_{X < x \le 2X} e(\alpha_1 x + \alpha_2 x^2)$ (`\eqref{37}`). -/
noncomputable def quadWeylSumDyadic (α₁ α₂ X : ℝ) : ℂ :=
  ∑ x ∈ dyadicNatInterval X, stdExp (α₁ * (x : ℝ) + α₂ * (x : ℝ) ^ 2)

/-- Definitional equality for `quadWeylSumDyadic`. -/
theorem quadWeylSumDyadic_def (α₁ α₂ X : ℝ) :
    quadWeylSumDyadic α₁ α₂ X =
      ∑ x ∈ dyadicNatInterval X, stdExp (α₁ * (x : ℝ) + α₂ * (x : ℝ) ^ 2) := rfl

/-- Trivial length bound $\|g(\alpha_1, \alpha_2; X)\| \le X + 1$ for $X \ge 0$. -/
theorem norm_quadWeylSumDyadic_le {X : ℝ} (hX : 0 ≤ X) (α₁ α₂ : ℝ) :
    ‖quadWeylSumDyadic α₁ α₂ X‖ ≤ X + 1 := by
  rw [quadWeylSumDyadic_def, dyadicNatInterval_def]
  have h1 : ‖∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, stdExp (α₁ * (x : ℝ) + α₂ * (x : ℝ) ^ 2)‖ ≤
      ((⌊2 * X⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc])
  have hle : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hgt : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  rcases le_total ⌊X⌋₊ ⌊2 * X⌋₊ with h | h
  · rw [Nat.cast_sub h] at h1; linarith
  · simp [Nat.sub_eq_zero_of_le h] at h1
    rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    linarith

/-- Difference formula
$g(\alpha_1, \alpha_2; X) = f(\alpha_1, \alpha_2; 2X) - f(\alpha_1, \alpha_2; X)$ for $X \ge 0$. -/
theorem quadWeylSumDyadic_eq_sub {X : ℝ} (hX : 0 ≤ X) (α₁ α₂ : ℝ) :
    quadWeylSumDyadic α₁ α₂ X = quadWeylSum α₁ α₂ (2 * X) - quadWeylSum α₁ α₂ X := by
  rw [quadWeylSumDyadic_def, dyadicNatInterval_def, quadWeylSum_def, quadWeylSum_def]
  have hfl : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
  have hsplit : Finset.Icc 1 ⌊2 * X⌋₊ = Finset.Icc 1 ⌊X⌋₊ ∪ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 ⌊X⌋₊) (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [Finset.mem_Icc] at hx1; rw [Finset.mem_Ioc] at hx2; omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Factoring the raw cubic difference sum $G(\alpha; X, Y)$ into dyadic quadratic Weyl sums:
$G(\alpha; X, Y) = \sum_{1 \le h \le Y} e(\alpha h^3) g(3 \alpha h^2, 3 \alpha h; X)$. -/
theorem cubicDiffRawSum_eq_sum_dyadicQuadWeylSum (X Y α : ℝ) :
    cubicDiffRawSum X Y α =
      ∑ h ∈ Finset.Icc 1 ⌊Y⌋₊,
        stdExp (α * (h : ℝ) ^ 3) * quadWeylSumDyadic (3 * α * (h : ℝ) ^ 2) (3 * α * (h : ℝ)) X := by
  rw [cubicDiffRawSum_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [quadWeylSumDyadic_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← stdExp_add]
  congr 1; ring

/-- Rearranged divisor expansion (`\eqref{38}`): for $P \ge 0$, $H \ge 0$, and $w \ge 1$,
$F_w(\alpha) = \sum_{d \mid w} \mu(d) \sum_{1 \le h \le H/d}
e(\alpha d^3 h^3) g(3\alpha d^3 h^2, 3\alpha d^3 h; P/d)$. -/
theorem cubicDiffWeylSum_eq_sum_divisors_quadWeylSumDyadic {P H : ℝ} (hP : 0 ≤ P) (hH : 0 ≤ H)
    {w : ℕ} (hw : 1 ≤ w) (α : ℝ) :
    cubicDiffWeylSum P H w α =
      ∑ d ∈ w.divisors, (μ d : ℂ) * ∑ h ∈ Finset.Icc 1 ⌊H / d⌋₊,
        stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
          quadWeylSumDyadic (3 * α * (d : ℝ) ^ 3 * (h : ℝ) ^ 2)
            (3 * α * (d : ℝ) ^ 3 * (h : ℝ)) (P / d) := by
  rw [cubicDiffWeylSum_eq_sum_divisors hP hH hw α]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  rw [cubicDiffRawSum_eq_sum_dyadicQuadWeylSum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  congr 2 <;> ring

/-- Difference formula
$J(\beta_1, \beta_2; X) = I(\beta_1, \beta_2; 2X) - I(\beta_1, \beta_2; X)$
for any $X, \beta_1, \beta_2 \in \mathbb{R}$. -/
theorem dyadicQuadOscIntegral_eq_sub (β₁ β₂ X : ℝ) :
    dyadicQuadOscIntegral β₁ β₂ X =
      quadOscIntegral β₁ β₂ (2 * X) - quadOscIntegral β₁ β₂ X := by
  rw [dyadicQuadOscIntegral_def, quadOscIntegral_def, quadOscIntegral_def]
  have hcont : Continuous (fun u : ℝ ↦ stdExp (β₁ * u + β₂ * u ^ 2)) := by fun_prop
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 X : IntervalIntegrable _ volume 0 X)
    (hcont.intervalIntegrable X (2 * X) : IntervalIntegrable _ volume X (2 * X))
  exact eq_sub_of_add_eq' hadd

/-! ### Truncated major-arc divisor set, $F^*_w(\alpha)$, $K(\beta)$, and $\mathscr{S}_0$ -/

/-- Truncated squarefree divisor set
$D(\alpha, w) = \{d \in \mathbb{N} : \mu^2(d) = 1,\, d \mid w,\, d \le \sqrt{P},\,
d|\beta| \le (48 P^2)^{-1}\}$ (`\eqref{313}`). -/
noncomputable def majorTruncDivisorSet (P β : ℝ) (w : ℕ) : Finset ℕ := by
  classical
  exact w.divisors.filter fun d : ℕ ↦
    Squarefree d ∧ (d : ℝ) ≤ Real.sqrt P ∧ (d : ℝ) * |β| ≤ 1 / (48 * P ^ 2)

/-- Definitional equality for `majorTruncDivisorSet`. -/
theorem majorTruncDivisorSet_def (P β : ℝ) (w : ℕ) :
    majorTruncDivisorSet P β w = by
      classical
      exact w.divisors.filter fun d : ℕ ↦
        Squarefree d ∧ (d : ℝ) ≤ Real.sqrt P ∧ (d : ℝ) * |β| ≤ 1 / (48 * P ^ 2) := rfl

/-- Membership characterization for `majorTruncDivisorSet`. -/
@[simp, grind =]
theorem mem_majorTruncDivisorSet_iff {P β : ℝ} {w d : ℕ} :
    d ∈ majorTruncDivisorSet P β w ↔
      d ∣ w ∧ w ≠ 0 ∧ Squarefree d ∧ (d : ℝ) ≤ Real.sqrt P ∧
        (d : ℝ) * |β| ≤ 1 / (48 * P ^ 2) := by
  rw [majorTruncDivisorSet_def, Finset.mem_filter, Nat.mem_divisors]
  tauto

/-- Every $d \in D(\alpha, w)$ satisfies $1 \le d$. -/
theorem one_le_of_mem_majorTruncDivisorSet {P β : ℝ} {w d : ℕ}
    (hd : d ∈ majorTruncDivisorSet P β w) : 1 ≤ d := by
  rw [mem_majorTruncDivisorSet_iff] at hd
  exact Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hd.2.1)

/-- Truncated major-arc approximation
$F^*_w(\alpha) = \sum_{d \in D} \frac{\mu(d)}{q d} \sum_{1 \le h \le \sqrt{P}/d}
e(\alpha d^3 h^3) S(q, 3 a d^3 h^2, 3 a d^3 h) J(3 h^2 d^2 \beta, 3 h d \beta; P)$
(`\eqref{314-}`). -/
noncomputable def majorTruncCubicSum (P β : ℝ) (w q : ℕ) (a : ℤ) (α : ℝ) : ℂ :=
  ∑ d ∈ majorTruncDivisorSet P β w,
    ((μ d : ℂ) / ((q : ℂ) * (d : ℂ))) * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
      stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
        quadGaussSum q (3 * a * (d : ℤ) ^ 3 * (h : ℤ) ^ 2) (3 * a * (d : ℤ) ^ 3 * (h : ℤ)) *
        dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
          (3 * (h : ℝ) * (d : ℝ) * β) P

/-- Definitional equality for `majorTruncCubicSum`. -/
theorem majorTruncCubicSum_def (P β : ℝ) (w q : ℕ) (a : ℤ) (α : ℝ) :
    majorTruncCubicSum P β w q a α =
      ∑ d ∈ majorTruncDivisorSet P β w,
        ((μ d : ℂ) / ((q : ℂ) * (d : ℂ))) * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
          stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
            quadGaussSum q (3 * a * (d : ℤ) ^ 3 * (h : ℤ) ^ 2) (3 * a * (d : ℤ) ^ 3 * (h : ℤ)) *
            dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
              (3 * (h : ℝ) * (d : ℝ) * β) P := rfl

/-- Major-arc two-dimensional oscillatory integral
$K(\beta) = \int_0^{\sqrt{P}} \int_P^{2P} e(\beta (v^3 + 3 u v^2 + 3 u^2 v))\,du\,dv$
(`\eqref{321}`). -/
noncomputable def majorArcDoubleIntegral (P β : ℝ) : ℂ :=
  ∫ v in (0 : ℝ)..Real.sqrt P,
    ∫ u in P..(2 * P), stdExp (β * (v ^ 3 + 3 * u * v ^ 2 + 3 * u ^ 2 * v))

/-- Definitional equality for `majorArcDoubleIntegral`. -/
theorem majorArcDoubleIntegral_def (P β : ℝ) :
    majorArcDoubleIntegral P β =
      ∫ v in (0 : ℝ)..Real.sqrt P,
        ∫ u in P..(2 * P), stdExp (β * (v ^ 3 + 3 * u * v ^ 2 + 3 * u ^ 2 * v)) := rfl

/-- Factorization of $K(\beta)$ as an integral of `dyadicQuadOscIntegral`:
for every $P, \beta \in \mathbb{R}$,
$K(\beta) = \int_0^{\sqrt{P}} e(\beta v^3) J(3 \beta v^2, 3 \beta v; P)\,dv$. -/
theorem majorArcDoubleIntegral_eq_integral_dyadicQuadOscIntegral (P β : ℝ) :
    majorArcDoubleIntegral P β =
      ∫ v in (0 : ℝ)..Real.sqrt P,
        stdExp (β * v ^ 3) * dyadicQuadOscIntegral (3 * β * v ^ 2) (3 * β * v) P := by
  rw [majorArcDoubleIntegral_def]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  rw [dyadicQuadOscIntegral_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [← stdExp_add]
  congr 1; ring

/-- Trivial bound $|K(\beta)| \le \sqrt{P}\, P$ for $P \ge 0$. -/
theorem norm_majorArcDoubleIntegral_le_self {P : ℝ} (hP : 0 ≤ P) (β : ℝ) :
    ‖majorArcDoubleIntegral P β‖ ≤ Real.sqrt P * P := by
  rw [majorArcDoubleIntegral_eq_integral_dyadicQuadOscIntegral]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := P) fun v _ ↦ ?_).trans_eq ?_
  · rw [norm_mul, norm_stdExp, one_mul]
    exact norm_dyadicQuadOscIntegral_le_self hP (3 * β * v ^ 2) (3 * β * v)
  · rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg P), mul_comm]

/-- Fubini swap for interval integrals of a jointly continuous function on `[a, b] × [c, d]`. -/
theorem intervalIntegral_swap_of_continuous {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
  have hf_int : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_Icc (a := (a, c)) (b := (b, d))).mono_set
      fun p hp ↦ ⟨⟨hp.1.1.le, hp.2.1.le⟩, ⟨hp.1.2, hp.2.2⟩⟩
  exact MeasureTheory.integral_integral_swap hf_int

/-- Reversed-order integral identity for $K(\beta)$:
$K(\beta) = \int_P^{2P} \int_0^{\sqrt{P}} e(\beta (v^3 + 3 u v^2 + 3 u^2 v))\,dv\,du$
for $P \ge 0$. -/
theorem majorArcDoubleIntegral_eq_integral_swap {P : ℝ} (hP : 0 ≤ P) (β : ℝ) :
    majorArcDoubleIntegral P β =
      ∫ u in P..(2 * P),
        ∫ v in (0 : ℝ)..Real.sqrt P,
          stdExp (β * (v ^ 3 + 3 * u * v ^ 2 + 3 * u ^ 2 * v)) := by
  rw [majorArcDoubleIntegral_def]
  exact intervalIntegral_swap_of_continuous
    (f := fun v u ↦ stdExp (β * (v ^ 3 + 3 * u * v ^ 2 + 3 * u ^ 2 * v)))
    (by fun_prop) (Real.sqrt_nonneg P) (by linarith)

/-- Truncated major-arc singular series
$\mathscr{S}_0(\alpha, w) = \sum_{d \in D(\alpha, w)} \frac{\mu(d)}{q^2 d^2} |U(q, a d^3)|^2$
(`\eqref{326}`). -/
noncomputable def majorTruncSingularSeries (P β : ℝ) (q : ℕ) (a : ℤ) (w : ℕ) : ℂ :=
  ∑ d ∈ majorTruncDivisorSet P β w,
    ((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ) ^ 2)) * (‖cubicGaussSum q (a * (d : ℤ) ^ 3)‖ ^ 2 : ℂ)

/-- Definitional equality for `majorTruncSingularSeries`. -/
theorem majorTruncSingularSeries_def (P β : ℝ) (q : ℕ) (a : ℤ) (w : ℕ) :
    majorTruncSingularSeries P β q a w =
      ∑ d ∈ majorTruncDivisorSet P β w,
        ((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ) ^ 2)) *
          (‖cubicGaussSum q (a * (d : ℤ) ^ 3)‖ ^ 2 : ℂ) := rfl

/-! ### Smooth squarefree invariance of $\kappa_w(q)$ -/

/-- `smoothSquarefreePart B w` is always at least $1$. -/
theorem one_le_smoothSquarefreePart (B : ℝ) (w : ℕ) : 1 ≤ smoothSquarefreePart B w := by
  rw [smoothSquarefreePart_def]
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)

/-- For $P \ge 10$, $w \ge 1$, and $1 \le q \le P$, replacing $w$ by its $\sqrt{P}$-smooth
squarefree part leaves $\kappa_w(q)$ unchanged. -/
theorem kappaWeight_smoothSquarefreePart_eq_of_le {P : ℝ} (hP : 10 ≤ P) {w : ℕ} (hw : 1 ≤ w)
    {q : ℕ} (hq1 : 1 ≤ q) (hqP : (q : ℝ) ≤ P) :
    kappaWeight (smoothSquarefreePart (Real.sqrt P) w) q = kappaWeight w q := by
  have hw0 : w ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have hsqrt_gt3 : 3 < Real.sqrt P := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  rw [kappaWeight_def, kappaWeight_def]
  simp only [hq0, ↓reduceIte]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_mem := Nat.mem_primeFactors.mp hp
  have hp_prime : p.Prime := hp_mem.1
  have hp_dvd_q : p ∣ q := hp_mem.2.1
  by_cases hp_le : (p : ℝ) ≤ Real.sqrt P
  · have hdvd_iff : p ∣ smoothSquarefreePart (Real.sqrt P) w ↔ p ∣ w := by
      refine ⟨fun h ↦ (dvd_and_le_of_prime_dvd_smoothSquarefreePart hp_prime h).1, fun hpw ↦ ?_⟩
      rw [smoothSquarefreePart_def]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hpw, hw0⟩, hp_le⟩)
    simp only [kappaPrimePow_def, hdvd_iff]
  · push Not at hp_le
    have hp3 : p ≠ 3 := by
      intro h; subst h; norm_num at hp_le; linarith
    have hv_pos : 1 ≤ q.factorization p := hp_prime.factorization_pos_of_dvd hq0 hp_dvd_q
    have hv_lt2 : q.factorization p < 2 := by
      by_contra! hv2
      have hp2_dvd : p ^ 2 ∣ q := by
        refine (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp_prime.ne_zero) hq0).mp fun r ↦ ?_
        by_cases hrp : r = p
        · subst hrp; simp [hp_prime.factorization_pow, hv2]
        · simp [hp_prime.factorization_pow, hrp]
      have hp2_le : (p : ℝ) ^ 2 ≤ P :=
        (by exact_mod_cast Nat.le_of_dvd hq1 hp2_dvd : (p : ℝ) ^ 2 ≤ (q : ℝ)).trans hqP
      have hP_lt : P < (p : ℝ) ^ 2 := by
        calc P = Real.sqrt P * Real.sqrt P := (Real.mul_self_sqrt (by linarith)).symm
          _ < (p : ℝ) * (p : ℝ) := mul_lt_mul' hp_le.le hp_le (Real.sqrt_nonneg P) (by linarith)
          _ = (p : ℝ) ^ 2 := (sq _).symm
      linarith
    have hv1 : q.factorization p = 1 := by omega
    rw [hv1]
    simp only [kappaPrimePow_def, one_ne_zero, ↓reduceIte, hp3, Nat.sub_self, Nat.zero_div,
      Nat.one_mod, Nat.cast_zero, neg_zero, zero_sub]
    split_ifs <;> rfl

end Papers.arxiv_2409_16795
