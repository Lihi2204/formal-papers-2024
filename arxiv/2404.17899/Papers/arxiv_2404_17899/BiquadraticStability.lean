module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna-Monika Muscas, Daniel Pasca, Cristina
   Stoica, "Stability of the regular $n$-gon rotating equilibria with logarithm interaction",
   arXiv:2404.17899, https://arxiv.org/abs/2404.17899. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Biquadratic Root Criterion and Spectral Linear Stability

This module formalizes the biquadratic purely-imaginary-root criterion used in Sections 4 and 5 of
`arXiv:2404.17899` (`main.tex:819-825`, `1131-1140`): a real biquadratic polynomial
$\lambda^4 + A \lambda^2 + B$ has all complex roots purely imaginary
($\mathrm{Re}(\lambda) = 0$) if and only if $A \ge 0$, $B \ge 0$, and $A^2 - 4B \ge 0$,
together with product-of-polynomials reduction for `IsSpectrallyLinearlyStable`.

## Main declarations

- `biquadraticPoly`: the monic biquadratic `X^4 + C a * X^2 + C b : Polynomial ℂ`.
- `AllRootsPurelyImaginary`: predicate that every complex root `lam` of `P` has `lam.re = 0`.
- `IsSpectrallyLinearlyStable`: predicate that `M.charpoly` has all roots purely imaginary.
- `allRootsPurelyImaginary_prod_iff`: reduction of `AllRootsPurelyImaginary (∏ j, P j)` to factors.
- `biquadratic_allRootsPurelyImaginary_iff`: exact equivalence
  `AllRootsPurelyImaginary (biquadraticPoly a b) ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ a ^ 2 - 4 * b`.
- `biquadratic_allRootsPurelyImaginary_of_nonneg`: specialized equivalence when `0 ≤ a` and
  `0 ≤ a ^ 2 - 4 * b`.

## Source correspondence

Anchored to `main.tex` (Sections 4 and 5):

- `main.tex:819-825`: `biquadraticPoly`, `AllRootsPurelyImaginary`, `IsSpectrallyLinearlyStable`,
  `biquadratic_allRootsPurelyImaginary_iff`, `biquadratic_allRootsPurelyImaginary_of_nonneg`.
- `main.tex:1131-1140`: `biquadratic_allRootsPurelyImaginary_of_nonneg`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2404_17899

public section

/-- Monic biquadratic polynomial `λ^4 + a * λ^2 + b` over `ℂ` with real coefficients `a, b : ℝ`. -/
noncomputable def biquadraticPoly (a b : ℝ) : Polynomial ℂ :=
  Polynomial.X ^ 4 + Polynomial.C (a : ℂ) * Polynomial.X ^ 2 + Polynomial.C (b : ℂ)

/-- Definitional unfolding of `biquadraticPoly`. -/
theorem biquadraticPoly_def (a b : ℝ) :
    biquadraticPoly a b =
      Polynomial.X ^ 4 + Polynomial.C (a : ℂ) * Polynomial.X ^ 2 + Polynomial.C (b : ℂ) := by
  rfl

/-- Root evaluation criterion for `biquadraticPoly a b`. -/
theorem biquadraticPoly_isRoot_iff (a b : ℝ) (lam : ℂ) :
    (biquadraticPoly a b).IsRoot lam ↔ lam ^ 4 + (a : ℂ) * lam ^ 2 + (b : ℂ) = 0 := by
  simp [biquadraticPoly, Polynomial.IsRoot]

/-- Spectral condition that every complex root of `P : Polynomial ℂ` is purely imaginary
(`lam.re = 0`). -/
def AllRootsPurelyImaginary (P : Polynomial ℂ) : Prop :=
  ∀ lam : ℂ, P.IsRoot lam → lam.re = 0

@[simp]
theorem allRootsPurelyImaginary_iff (P : Polynomial ℂ) :
    AllRootsPurelyImaginary P ↔ ∀ lam : ℂ, P.IsRoot lam → lam.re = 0 :=
  Iff.rfl

/-- Spectral linear stability of a complex matrix `M`: every eigenvalue (root of `M.charpoly`) is
purely imaginary (`lam.re = 0`). -/
def IsSpectrallyLinearlyStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : Prop :=
  AllRootsPurelyImaginary M.charpoly

@[simp]
theorem isSpectrallyLinearlyStable_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    IsSpectrallyLinearlyStable M ↔ AllRootsPurelyImaginary M.charpoly :=
  Iff.rfl

/-- `AllRootsPurelyImaginary` distributes over finite products of polynomials. -/
theorem allRootsPurelyImaginary_prod_iff {ι : Type*} (s : Finset ι) (P : ι → Polynomial ℂ) :
    AllRootsPurelyImaginary (∏ j ∈ s, P j) ↔ ∀ j ∈ s, AllRootsPurelyImaginary (P j) := by
  simp only [AllRootsPurelyImaginary, Polynomial.isRoot_prod]
  constructor
  · intro h j hj lam hlam
    exact h lam ⟨j, hj, hlam⟩
  · rintro h lam ⟨j, hj, hlam⟩
    exact h j hj lam hlam

private lemma biquadratic_eval_re_im (a b : ℝ) (lam : ℂ) :
    (lam ^ 4 + (a : ℂ) * lam ^ 2 + (b : ℂ)).re =
      (lam.re ^ 2 - lam.im ^ 2) ^ 2 - 4 * lam.re ^ 2 * lam.im ^ 2 +
        a * (lam.re ^ 2 - lam.im ^ 2) + b ∧
    (lam ^ 4 + (a : ℂ) * lam ^ 2 + (b : ℂ)).im =
      2 * lam.re * lam.im * (2 * (lam.re ^ 2 - lam.im ^ 2) + a) := by
  have h1 : lam ^ 4 + (a : ℂ) * lam ^ 2 + (b : ℂ) =
      (⟨lam.re, lam.im⟩ : ℂ) ^ 4 + (a : ℂ) * (⟨lam.re, lam.im⟩ : ℂ) ^ 2 + (b : ℂ) := by
    simp
  rw [h1]
  constructor <;>
    · simp only [pow_succ, pow_zero, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      ring

private lemma biquadratic_root_of_real_sq {a b s : ℝ} (hs : 0 ≤ s)
    (hquad : s ^ 2 + a * s + b = 0) :
    (biquadraticPoly a b).IsRoot ((Real.sqrt s : ℝ) : ℂ) := by
  rw [biquadraticPoly_isRoot_iff]
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
  have hreal : (Real.sqrt s) ^ 4 + a * (Real.sqrt s) ^ 2 + b = 0 := by
    calc
      (Real.sqrt s) ^ 4 + a * (Real.sqrt s) ^ 2 + b
        = (Real.sqrt s ^ 2) ^ 2 + a * (Real.sqrt s ^ 2) + b := by ring
      _ = s ^ 2 + a * s + b := by rw [hsq]
      _ = 0 := hquad
  exact_mod_cast hreal

private lemma biquadratic_root_of_complex_disc_neg {a b : ℝ} (hb : 0 ≤ b)
    (hdisc : a ^ 2 - 4 * b < 0) :
    ∃ lam : ℂ, (biquadraticPoly a b).IsRoot lam ∧ lam.re ≠ 0 := by
  have hb_pos : 0 < b := by nlinarith [sq_nonneg a]
  have h4b : a ^ 2 < 4 * b := by linarith
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hsb_sq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have h2sb_gt : |a| < 2 * Real.sqrt b := by
    nlinarith [sq_abs a, abs_nonneg a]
  have hu_pos : 0 < (2 * Real.sqrt b - a) / 4 := by
    have := neg_abs_le a
    have := le_abs_self a
    linarith
  have hv_pos : 0 < (2 * Real.sqrt b + a) / 4 := by
    have := neg_abs_le a
    linarith
  set x : ℝ := Real.sqrt ((2 * Real.sqrt b - a) / 4)
  set y : ℝ := Real.sqrt ((2 * Real.sqrt b + a) / 4)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hu_pos
  have hx_sq : x ^ 2 = (2 * Real.sqrt b - a) / 4 := Real.sq_sqrt hu_pos.le
  have hy_sq : y ^ 2 = (2 * Real.sqrt b + a) / 4 := Real.sq_sqrt hv_pos.le
  refine ⟨⟨x, y⟩, ?_, ne_of_gt hx_pos⟩
  rw [biquadraticPoly_isRoot_iff]
  obtain ⟨hre, him⟩ := biquadratic_eval_re_im a b ⟨x, y⟩
  apply Complex.ext
  · simp only [Complex.zero_re]
    rw [hre, hx_sq, hy_sq]
    nlinarith
  · simp only [Complex.zero_im]
    rw [him, hx_sq, hy_sq]
    ring

/-- Exact characterization of when all complex roots of `biquadraticPoly a b` are purely
imaginary: `0 ≤ a`, `0 ≤ b`, and `0 ≤ a ^ 2 - 4 * b`. -/
theorem biquadratic_allRootsPurelyImaginary_iff (a b : ℝ) :
    AllRootsPurelyImaginary (biquadraticPoly a b) ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ a ^ 2 - 4 * b := by
  constructor
  · intro hall
    by_cases hdisc : a ^ 2 - 4 * b < 0
    · by_cases hb : 0 ≤ b
      · obtain ⟨lam, hroot, hre⟩ := biquadratic_root_of_complex_disc_neg hb hdisc
        exact absurd (hall lam hroot) hre
      · have hdisc_pos : 0 < a ^ 2 - 4 * b := by nlinarith [sq_nonneg a]
        set s : ℝ := (-a + Real.sqrt (a ^ 2 - 4 * b)) / 2
        have hsqrt_sq : Real.sqrt (a ^ 2 - 4 * b) ^ 2 = a ^ 2 - 4 * b :=
          Real.sq_sqrt hdisc_pos.le
        have hs_pos : 0 < s := by
          have hsqrt_pos : 0 < Real.sqrt (a ^ 2 - 4 * b) := Real.sqrt_pos.mpr hdisc_pos
          nlinarith
        have hquad : s ^ 2 + a * s + b = 0 := by
          dsimp only [s]
          nlinarith
        have hre := hall _ (biquadratic_root_of_real_sq hs_pos.le hquad)
        simp only [Complex.ofReal_re] at hre
        exact absurd hre (ne_of_gt (Real.sqrt_pos.mpr hs_pos))
    · push Not at hdisc
      have hsqrt_sq : Real.sqrt (a ^ 2 - 4 * b) ^ 2 = a ^ 2 - 4 * b := Real.sq_sqrt hdisc
      have hsqrt_nonneg : 0 ≤ Real.sqrt (a ^ 2 - 4 * b) := Real.sqrt_nonneg _
      have hb : 0 ≤ b := by
        by_contra hb_neg
        push Not at hb_neg
        set s : ℝ := (-a + Real.sqrt (a ^ 2 - 4 * b)) / 2
        have hs_pos : 0 < s := by
          dsimp only [s]
          nlinarith
        have hquad : s ^ 2 + a * s + b = 0 := by
          dsimp only [s]
          nlinarith
        have hre := hall _ (biquadratic_root_of_real_sq hs_pos.le hquad)
        simp only [Complex.ofReal_re] at hre
        exact absurd hre (ne_of_gt (Real.sqrt_pos.mpr hs_pos))
      have ha : 0 ≤ a := by
        by_contra ha_neg
        push Not at ha_neg
        set s : ℝ := (-a + Real.sqrt (a ^ 2 - 4 * b)) / 2
        have hs_pos : 0 < s := by
          dsimp only [s]
          linarith
        have hquad : s ^ 2 + a * s + b = 0 := by
          dsimp only [s]
          nlinarith
        have hre := hall _ (biquadratic_root_of_real_sq hs_pos.le hquad)
        simp only [Complex.ofReal_re] at hre
        exact absurd hre (ne_of_gt (Real.sqrt_pos.mpr hs_pos))
      exact ⟨ha, hb, hdisc⟩
  · rintro ⟨ha, hb, hdisc⟩ lam hroot
    rw [biquadraticPoly_isRoot_iff] at hroot
    obtain ⟨hre, him⟩ := biquadratic_eval_re_im a b lam
    have hre0 : (lam.re ^ 2 - lam.im ^ 2) ^ 2 - 4 * lam.re ^ 2 * lam.im ^ 2 +
        a * (lam.re ^ 2 - lam.im ^ 2) + b = 0 := by
      rw [← hre, hroot, Complex.zero_re]
    have him0 : 2 * lam.re * lam.im * (2 * (lam.re ^ 2 - lam.im ^ 2) + a) = 0 := by
      rw [← him, hroot, Complex.zero_im]
    by_contra hx
    have hx2 : 0 < lam.re ^ 2 := sq_pos_of_ne_zero hx
    have hx4 : 0 < (lam.re ^ 2) ^ 2 := sq_pos_of_ne_zero hx2.ne'
    have hpow : lam.re ^ 4 = (lam.re ^ 2) ^ 2 := by ring
    rcases mul_eq_zero.mp him0 with hxy | hmid
    · rcases mul_eq_zero.mp hxy with hx2' | hy
      · exact hx (by linarith)
      · rw [hy] at hre0
        ring_nf at hre0
        rw [hpow] at hre0
        nlinarith
    · have hy2 : lam.im ^ 2 = lam.re ^ 2 + a / 2 := by linarith
      rw [hy2] at hre0
      ring_nf at hre0
      rw [hpow] at hre0
      nlinarith

/-- Specialized biquadratic criterion when `0 ≤ a` and `0 ≤ a ^ 2 - 4 * b`: all roots of
`biquadraticPoly a b` are purely imaginary iff `0 ≤ b`. -/
theorem biquadratic_allRootsPurelyImaginary_of_nonneg {a b : ℝ} (ha : 0 ≤ a)
    (hdisc : 0 ≤ a ^ 2 - 4 * b) :
    AllRootsPurelyImaginary (biquadraticPoly a b) ↔ 0 ≤ b := by
  rw [biquadratic_allRootsPurelyImaginary_iff]
  exact ⟨fun h ↦ h.2.1, fun hb ↦ ⟨ha, hb, hdisc⟩⟩

end

end Papers.arxiv_2404_17899
