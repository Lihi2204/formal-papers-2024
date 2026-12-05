module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, "Translation-based
   completeness on compact intervals", arXiv:2409.17563, https://arxiv.org/abs/2409.17563v1, DOI:
   https://doi.org/10.1016/j.jat.2024.106104. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17563.Defs

import Papers.arxiv_2409_17563.ArithmeticProgression
import Papers.arxiv_2409_17563.GaussianCompleteness

/-!
# Completeness of Linear Combinations of Polynomial–Gaussian Shifts

This module combines the Müntz–Zalik completeness characterization for polynomial-Gaussian
translates with the arithmetic-progression shift-elimination theorem (`arXiv:2409.17563v1`,
Section 1):

1. **Unconditional completeness of nonzero polynomial-Gaussian shift combinations**: for every
   nonzero complex polynomial `q`, positive Gaussian parameter `c > 0`, non-degenerate step
   `a ≠ 0`, shift offset `b : ℝ`, compact interval `Set.Icc α β`, and nonzero linear combination
   `F ∈ Submodule.span ℂ (translateSet (polyGaussian q c) (arithProg a b))`, the `aℤ`-translates of
   `F` are complete in `C(Set.Icc α β, ℂ)` and in
   `MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))` for all `1 ≤ p < ∞` —
   with no step-size density restriction on `a`.
2. **Concrete non-degenerate synthesis witness**: the two-shift linear combination
   `twoShiftLinearPolyGaussian = translate 0 (polyGaussian (Polynomial.X + 1) 1) +
   translate 1 (polyGaussian (Polynomial.X + 1) 1)` on `[0, 1]` jointly witnesses all hypotheses
   of both main characterizations and generates complete `ℤ`-translation systems in
   `C(Set.Icc 0 1, ℂ)` and `MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Set.Icc 0 1))`.

## Main declarations

- `TranslateCompleteness.isCompleteInContinuous_arithProg_of_mem_span_polyGaussian`: completeness
  in `C(Set.Icc α β, ℂ)` of `aℤ`-translates of any nonzero element of the `(aℤ + b)`-span of
  `polyGaussian q c` (`q ≠ 0`, `c > 0`, `a ≠ 0`).
- `TranslateCompleteness.isCompleteInLp_arithProg_of_mem_span_polyGaussian`: counterpart in
  `MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))` for `1 ≤ p < ∞`.
- `TranslateCompleteness.twoShiftLinearPolyGaussian`,
  `TranslateCompleteness.twoShiftLinearPolyGaussian_def`,
  `TranslateCompleteness.twoShiftLinearPolyGaussian_apply`,
  `TranslateCompleteness.twoShiftLinearPolyGaussian_ne_zero`,
  `TranslateCompleteness.twoShiftLinearPolyGaussian_mem_span`: concrete nonzero two-shift linear
  combination of `polyGaussian (Polynomial.X + 1) 1` along `ℤ`.
- `TranslateCompleteness.intendedDomain_twoShiftLinearPolyGaussian_complete`: joint verification
  of the Müntz–Zalik and arithmetic-progression hypotheses and completeness of `ℤ`-translates of
  `twoShiftLinearPolyGaussian` in `C(Set.Icc 0 1, ℂ)` and `L^2(Set.Icc 0 1)`.

## Source correspondence

- `main.tex` (`arXiv:2409.17563v1`):
  - Section 1, lines 99–100 and 113–127 (combining `\label{thm:1}` and `\label{thm:2}` for linear
    combinations of shifts of polynomial-Gaussian products along `aℤ + b` without step-size
    density restrictions):
    `TranslateCompleteness.isCompleteInContinuous_arithProg_of_mem_span_polyGaussian`,
    `TranslateCompleteness.isCompleteInLp_arithProg_of_mem_span_polyGaussian`,
    `TranslateCompleteness.twoShiftLinearPolyGaussian`,
    `TranslateCompleteness.intendedDomain_twoShiftLinearPolyGaussian_complete`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace TranslateCompleteness

/-! ### 1. Completeness of linear combinations of polynomial-Gaussian shifts -/

/-- For any nonzero complex polynomial `q`, Gaussian parameter `c > 0`, non-degenerate step
`a ≠ 0`, shift offset `b : ℝ`, compact interval endpoints `α β : ℝ`, and nonzero linear combination
`F ∈ Submodule.span ℂ (translateSet (polyGaussian q c) (arithProg a b))`, the `aℤ`-translates of
`F` are complete in `C(Set.Icc α β, ℂ)`. -/
theorem isCompleteInContinuous_arithProg_of_mem_span_polyGaussian {q : Polynomial ℂ} (hq : q ≠ 0)
    {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : a ≠ 0) (b α β : ℝ) {F : ℝ → ℂ}
    (hF : F ∈ Submodule.span ℂ (translateSet (polyGaussian q c) (arithProg a b)))
    (hF_ne : F ≠ 0) :
    IsCompleteInContinuous α β F
      (continuous_of_mem_span_translateSet (continuous_polyGaussian q c) hF) (arithProg a 0) := by
  have hcomp : IsCompleteInContinuous α β (polyGaussian q c) (continuous_polyGaussian q c)
      (arithProg a b) :=
    isCompleteInContinuous_polyGaussian_arithProg hq hc α β ha b
  have hdecay : HasSuperExpDecay (polyGaussian q c) :=
    hasSuperExpDecay_polyGaussian hc q
  exact isCompleteInContinuous_arithProg_of_mem_span_ne_zero ha hdecay hcomp hF hF_ne

/-- For any nonzero complex polynomial `q`, Gaussian parameter `c > 0`, non-degenerate step
`a ≠ 0`, shift offset `b : ℝ`, compact interval endpoints `α β : ℝ`, exponent `1 ≤ p < ∞`, and
nonzero linear combination
`F ∈ Submodule.span ℂ (translateSet (polyGaussian q c) (arithProg a b))`, the `aℤ`-translates of
`F` are complete in `MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))`. -/
theorem isCompleteInLp_arithProg_of_mem_span_polyGaussian {q : Polynomial ℂ} (hq : q ≠ 0)
    {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : a ≠ 0) (b α β : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {F : ℝ → ℂ}
    (hF : F ∈ Submodule.span ℂ (translateSet (polyGaussian q c) (arithProg a b)))
    (hF_ne : F ≠ 0) :
    IsCompleteInLp α β p F
      (continuous_of_mem_span_translateSet (continuous_polyGaussian q c) hF) (arithProg a 0) := by
  have hcomp : IsCompleteInLp α β p (polyGaussian q c) (continuous_polyGaussian q c)
      (arithProg a b) :=
    isCompleteInLp_polyGaussian_arithProg hq hc α β p hp ha b
  have hdecay : HasSuperExpDecay (polyGaussian q c) :=
    hasSuperExpDecay_polyGaussian hc q
  exact isCompleteInLp_arithProg_of_mem_span_ne_zero ha hdecay hcomp hF hF_ne

/-! ### 2. Concrete non-degenerate synthesis witness on `[0, 1]` -/

/-- Concrete two-shift linear combination
`translate 0 (polyGaussian (Polynomial.X + 1) 1) + translate 1 (polyGaussian (Polynomial.X + 1) 1)`
of translates of `(t + 1) exp (-t^2)` at `0` and `1`. -/
noncomputable def twoShiftLinearPolyGaussian : ℝ → ℂ :=
  translate 0 (polyGaussian (Polynomial.X + 1) 1) +
    translate 1 (polyGaussian (Polynomial.X + 1) 1)

/-- Definitional unfolding of `twoShiftLinearPolyGaussian`. -/
theorem twoShiftLinearPolyGaussian_def :
    twoShiftLinearPolyGaussian =
      translate 0 (polyGaussian (Polynomial.X + 1) 1) +
        translate 1 (polyGaussian (Polynomial.X + 1) 1) := by
  rfl

/-- Pointwise evaluation formula for `twoShiftLinearPolyGaussian`. -/
@[simp, grind =]
theorem twoShiftLinearPolyGaussian_apply (t : ℝ) :
    twoShiftLinearPolyGaussian t =
      ((t : ℂ) + 1) * Complex.exp (-(t : ℂ) ^ 2) +
        (t : ℂ) * Complex.exp (-((t : ℂ) - 1) ^ 2) := by
  rw [twoShiftLinearPolyGaussian_def]
  simp

/-- The concrete two-shift combination `twoShiftLinearPolyGaussian` is nonzero on `ℝ`, since
`twoShiftLinearPolyGaussian 0 = 1`. -/
theorem twoShiftLinearPolyGaussian_ne_zero : twoShiftLinearPolyGaussian ≠ 0 := by
  intro hzero
  have h0 : twoShiftLinearPolyGaussian 0 = 0 := congr_fun hzero 0
  simp at h0

/-- The concrete two-shift combination `twoShiftLinearPolyGaussian` lies in the `ℂ`-linear span of
the integer translates (`arithProg 1 0`) of `polyGaussian (Polynomial.X + 1) 1`. -/
theorem twoShiftLinearPolyGaussian_mem_span :
    twoShiftLinearPolyGaussian ∈
      Submodule.span ℂ (translateSet (polyGaussian (Polynomial.X + 1) 1) (arithProg 1 0)) := by
  rw [twoShiftLinearPolyGaussian_def]
  refine add_mem (Submodule.subset_span ?_) (Submodule.subset_span ?_)
  · exact translate_mem_translateSet (mem_arithProg_self 1 0)
  · exact translate_mem_translateSet (mem_arithProg_iff.mpr ⟨1, by norm_num⟩)

/-- Concrete synthesis on `Set.Icc 0 1` (`0 < 1`) with `q = Polynomial.X + 1`, `c = 1`, `a = 1`,
and `b = 0`: the polynomial `X + 1` is nonzero, `polyGaussian (Polynomial.X + 1) 1` is continuous,
nonzero, and has super-exponential decay, the reciprocal series along `ℤ = arithProg 1 0` diverges,
`polyGaussian (Polynomial.X + 1) 1` has complete `ℤ`-translates in `C(Set.Icc 0 1, ℂ)`, and the
nonzero two-shift combination `twoShiftLinearPolyGaussian` has complete `ℤ`-translates in both
`C(Set.Icc 0 1, ℂ)` and `MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Set.Icc 0 1))`. -/
theorem intendedDomain_twoShiftLinearPolyGaussian_complete :
    (Polynomial.X + (1 : Polynomial ℂ)) ≠ 0 ∧
    Continuous (polyGaussian (Polynomial.X + 1) 1) ∧
    HasSuperExpDecay (polyGaussian (Polynomial.X + 1) 1) ∧
    polyGaussian (Polynomial.X + 1) 1 ≠ 0 ∧
    ¬ Summable (fun x : {x : ℝ // x ∈ arithProg 1 0 ∧ x ≠ 0} ↦ 1 / |x.1|) ∧
    IsCompleteInContinuous 0 1 (polyGaussian (Polynomial.X + 1) 1)
      (continuous_polyGaussian (Polynomial.X + 1) 1) (arithProg 1 0) ∧
    twoShiftLinearPolyGaussian ∈
      Submodule.span ℂ (translateSet (polyGaussian (Polynomial.X + 1) 1) (arithProg 1 0)) ∧
    twoShiftLinearPolyGaussian ≠ 0 ∧
    IsCompleteInContinuous 0 1 twoShiftLinearPolyGaussian
      (continuous_of_mem_span_translateSet (continuous_polyGaussian (Polynomial.X + 1) 1)
        twoShiftLinearPolyGaussian_mem_span)
      (arithProg 1 0) ∧
    IsCompleteInLp 0 1 2 twoShiftLinearPolyGaussian
      (continuous_of_mem_span_translateSet (continuous_polyGaussian (Polynomial.X + 1) 1)
        twoShiftLinearPolyGaussian_mem_span)
      (arithProg 1 0) := by
  have hq : (Polynomial.X + (1 : Polynomial ℂ)) ≠ 0 := by
    intro hzero
    have heval := congrArg (Polynomial.eval (0 : ℂ)) hzero
    simp at heval
  have hdiv : ¬ Summable (fun x : {x : ℝ // x ∈ arithProg 1 0 ∧ x ≠ 0} ↦ 1 / |x.1|) :=
    not_summable_inv_abs_arithProg one_ne_zero 0
  have hcomp_base :
      IsCompleteInContinuous 0 1 (polyGaussian (Polynomial.X + 1) 1)
        (continuous_polyGaussian (Polynomial.X + 1) 1) (arithProg 1 0) :=
    (polyGaussian_completeness_continuous_set_iff hq zero_lt_one zero_lt_one (arithProg 1 0)).mpr
      hdiv
  refine ⟨hq, continuous_polyGaussian (Polynomial.X + 1) 1,
    hasSuperExpDecay_polyGaussian zero_lt_one (Polynomial.X + 1),
    polyGaussian_ne_zero hq 1, hdiv, hcomp_base,
    twoShiftLinearPolyGaussian_mem_span, twoShiftLinearPolyGaussian_ne_zero,
    isCompleteInContinuous_arithProg_of_mem_span_polyGaussian hq zero_lt_one one_ne_zero 0 0 1
      twoShiftLinearPolyGaussian_mem_span twoShiftLinearPolyGaussian_ne_zero,
    isCompleteInLp_arithProg_of_mem_span_polyGaussian hq zero_lt_one one_ne_zero 0 0 1 2
      ENNReal.ofNat_ne_top twoShiftLinearPolyGaussian_mem_span
      twoShiftLinearPolyGaussian_ne_zero⟩

end TranslateCompleteness

end
