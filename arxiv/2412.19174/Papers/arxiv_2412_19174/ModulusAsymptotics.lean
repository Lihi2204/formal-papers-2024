module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Asymptotic expansions for the
   generalised trigonometric integral and its zeros", arXiv:2412.19174,
   https://arxiv.org/abs/2412.19174, DOI: https://doi.org/10.1016/j.jmaa.2025.129463. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrigIntegral
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2412_19174.Coefficients
public import Papers.arxiv_2412_19174.Defs

import PaperLib.Analysis.SpecialFunctions.ComplexIncompleteGammaExt
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2412_19174.HalfPlaneCauchy
import Papers.arxiv_2412_19174.TerminantBounds
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Proposition 1.1, Theorem 1.1, Half-Plane Decay Bounds, and Section 5 Real Zeros

This module formalizes Section 2 (`\label{prop1}`, `paper.tex:134-174, 258-329`),
the ray-uniform `basicTerminant` bound on `Complex.slitPlane`, uniform `{0 ≤ z.re}` remainder
and lower-bound estimates for `a < 1`, and Section 5 (`paper.tex:570-575`) real zeros for all
`a : ℝ` together with the `a = 3` phase non-injectivity witness of Gergő Nemes, *Asymptotic
expansions for the generalised trigonometric integral and its zeros*, `arXiv:2412.19174`, under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_19174

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Interval PowerSeries Real

/-! ### 1. Remainder definitions, symmetry, and holomorphy -/

section Remainders

/-- Asymptotic remainder `R_N^{(f)}(a, z)` (`\eqref{fexp}`, `paper.tex:136`). -/
noncomputable def auxFRemainder (N : ℕ) (a z : ℂ) : ℂ :=
  if z = 0 then 0 else z ^ (1 - a) * Complex.genTrigAuxF a z -
    ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * (ascPochhammer ℂ (2 * n)).eval (1 - a) / z ^ (2 * n)

/-- Unfolding lemma for `auxFRemainder`. -/
theorem auxFRemainder_def (N : ℕ) (a z : ℂ) :
    auxFRemainder N a z = if z = 0 then 0 else z ^ (1 - a) * Complex.genTrigAuxF a z -
      ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * (ascPochhammer ℂ (2 * n)).eval (1 - a) / z ^ (2 * n) :=
  by with_unfolding_all rfl

/-- At `z = 0`, `auxFRemainder N a 0 = 0`. -/
@[simp] theorem auxFRemainder_zero_right (N : ℕ) (a : ℂ) : auxFRemainder N a 0 = 0 := by
  simp [auxFRemainder_def]

/-- Off `z = 0`, explicit subtraction formula for `auxFRemainder N a z`. -/
theorem auxFRemainder_of_ne_zero (N : ℕ) (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    auxFRemainder N a z = z ^ (1 - a) * Complex.genTrigAuxF a z -
      ∑ n ∈ Finset.range N,
        (-1 : ℂ) ^ n * (ascPochhammer ℂ (2 * n)).eval (1 - a) / z ^ (2 * n) := by
  rw [auxFRemainder_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz]

/-- Asymptotic remainder `R_N^{(g)}(a, z)` (`\eqref{gexp}`, `paper.tex:140`). -/
noncomputable def auxGRemainder (N : ℕ) (a z : ℂ) : ℂ :=
  if z = 0 then 0 else z ^ (1 - a) * Complex.genTrigAuxG a z -
    ∑ n ∈ Finset.range N,
      (-1 : ℂ) ^ n * (ascPochhammer ℂ (2 * n + 1)).eval (1 - a) / z ^ (2 * n + 1)

/-- Unfolding lemma for `auxGRemainder`. -/
theorem auxGRemainder_def (N : ℕ) (a z : ℂ) :
    auxGRemainder N a z = if z = 0 then 0 else z ^ (1 - a) * Complex.genTrigAuxG a z -
      ∑ n ∈ Finset.range N,
        (-1 : ℂ) ^ n * (ascPochhammer ℂ (2 * n + 1)).eval (1 - a) / z ^ (2 * n + 1) := by
  with_unfolding_all rfl

/-- At `z = 0`, `auxGRemainder N a 0 = 0`. -/
@[simp] theorem auxGRemainder_zero_right (N : ℕ) (a : ℂ) : auxGRemainder N a 0 = 0 := by
  simp [auxGRemainder_def]

/-- Off `z = 0`, explicit subtraction formula for `auxGRemainder N a z`. -/
theorem auxGRemainder_of_ne_zero (N : ℕ) (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    auxGRemainder N a z = z ^ (1 - a) * Complex.genTrigAuxG a z -
      ∑ n ∈ Finset.range N,
        (-1 : ℂ) ^ n * (ascPochhammer ℂ (2 * n + 1)).eval (1 - a) / z ^ (2 * n + 1) := by
  rw [auxGRemainder_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz]

/-- Asymptotic remainder `R_N^{(M)}(a, z)` (`\eqref{Mexp}`, `paper.tex:163`). -/
noncomputable def modulusSqRemainder (N : ℕ) (a z : ℂ) : ℂ :=
  if z = 0 then 0 else z ^ (1 - 2 * a) * modulusSq a z -
    ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * modulusSqCoeff n a / z ^ (2 * n + 1)

/-- Unfolding lemma for `modulusSqRemainder`. -/
theorem modulusSqRemainder_def (N : ℕ) (a z : ℂ) :
    modulusSqRemainder N a z = if z = 0 then 0 else z ^ (1 - 2 * a) * modulusSq a z -
      ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * modulusSqCoeff n a / z ^ (2 * n + 1) := by
  with_unfolding_all rfl

/-- At `z = 0`, `modulusSqRemainder N a 0 = 0`. -/
@[simp] theorem modulusSqRemainder_zero_right (N : ℕ) (a : ℂ) :
    modulusSqRemainder N a 0 = 0 := by
  simp [modulusSqRemainder_def]

/-- Off `z = 0`, explicit subtraction formula for `modulusSqRemainder N a z`. -/
theorem modulusSqRemainder_of_ne_zero (N : ℕ) (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    modulusSqRemainder N a z = z ^ (1 - 2 * a) * modulusSq a z -
      ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * modulusSqCoeff n a / z ^ (2 * n + 1) := by
  rw [modulusSqRemainder_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz]

private lemma conj_cpow {z a : ℂ} (hz0 : z ≠ 0) (hz : z.arg ≠ Real.pi) :
    (starRingEnd ℂ z) ^ (starRingEnd ℂ a) = starRingEnd ℂ (z ^ a) := by
  rw [Complex.cpow_def_of_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hz0),
    Complex.cpow_def_of_ne_zero hz0, Complex.log_conj z hz, ← map_mul, Complex.exp_conj]

private lemma conj_ascPochhammer_eval (m : ℕ) (x : ℂ) :
    (ascPochhammer ℂ m).eval (starRingEnd ℂ x) = starRingEnd ℂ ((ascPochhammer ℂ m).eval x) := by
  induction m with | zero => simp | succ m ih => simp [ascPochhammer_succ_right, ih]

private lemma conj_modulusSqCoeff (n : ℕ) (a : ℂ) :
    modulusSqCoeff n (starRingEnd ℂ a) = starRingEnd ℂ (modulusSqCoeff n a) := by
  rw [modulusSqCoeff_def, modulusSqCoeff_def, Polynomial.aeval_def, Polynomial.aeval_def,
    Polynomial.hom_eval₂, show (starRingEnd ℂ).comp (algebraMap ℤ ℂ) = algebraMap ℤ ℂ from
      RingHom.ext_int _ _, map_sub, map_one]

private lemma star_sum_alt_div (N : ℕ) (c₁ c₂ : ℕ → ℂ) (d : ℕ → ℕ) (z : ℂ)
    (hc : ∀ n, c₁ n = starRingEnd ℂ (c₂ n)) :
    ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * c₁ n / (starRingEnd ℂ z) ^ d n =
      starRingEnd ℂ (∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * c₂ n / z ^ d n) := by
  rw [map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_; simp [hc n]

/-- Schwarz conjugation symmetry of `auxFRemainder` off the branch cut `z.arg = π`. -/
theorem auxFRemainder_conj (N : ℕ) (a : ℂ) {z : ℂ} (hz : z.arg ≠ Real.pi) :
    auxFRemainder N (starRingEnd ℂ a) (starRingEnd ℂ z) =
      starRingEnd ℂ (auxFRemainder N a z) := by
  by_cases hz0 : z = 0; · subst hz0; simp
  rw [auxFRemainder_of_ne_zero N _ ((map_ne_zero (starRingEnd ℂ)).mpr hz0),
    auxFRemainder_of_ne_zero N a hz0, map_sub, map_mul,
    show (1 : ℂ) - starRingEnd ℂ a = starRingEnd ℂ (1 - a) by simp, conj_cpow hz0 hz,
    Complex.genTrigAuxF_of_ne_zero _ ((map_ne_zero (starRingEnd ℂ)).mpr hz0),
    Complex.genTrigAuxF_of_ne_zero _ hz0, Complex.log_conj z hz, Complex.genTrigAuxFSheet_conj,
    star_sum_alt_div N _ _ _ z fun _ ↦ conj_ascPochhammer_eval _ _]

/-- Schwarz conjugation symmetry of `auxGRemainder` off the branch cut `z.arg = π`. -/
theorem auxGRemainder_conj (N : ℕ) (a : ℂ) {z : ℂ} (hz : z.arg ≠ Real.pi) :
    auxGRemainder N (starRingEnd ℂ a) (starRingEnd ℂ z) =
      starRingEnd ℂ (auxGRemainder N a z) := by
  by_cases hz0 : z = 0; · subst hz0; simp
  rw [auxGRemainder_of_ne_zero N _ ((map_ne_zero (starRingEnd ℂ)).mpr hz0),
    auxGRemainder_of_ne_zero N a hz0, map_sub, map_mul,
    show (1 : ℂ) - starRingEnd ℂ a = starRingEnd ℂ (1 - a) by simp, conj_cpow hz0 hz,
    Complex.genTrigAuxG_of_ne_zero _ ((map_ne_zero (starRingEnd ℂ)).mpr hz0),
    Complex.genTrigAuxG_of_ne_zero _ hz0, Complex.log_conj z hz, Complex.genTrigAuxGSheet_conj,
    star_sum_alt_div N _ _ _ z fun _ ↦ conj_ascPochhammer_eval _ _]

/-- Schwarz conjugation symmetry of `modulusSqRemainder` off the branch cut `z.arg = π`. -/
theorem modulusSqRemainder_conj (N : ℕ) (a : ℂ) {z : ℂ} (hz : z.arg ≠ Real.pi) :
    modulusSqRemainder N (starRingEnd ℂ a) (starRingEnd ℂ z) =
      starRingEnd ℂ (modulusSqRemainder N a z) := by
  by_cases hz0 : z = 0; · subst hz0; simp
  rw [modulusSqRemainder_of_ne_zero N _ ((map_ne_zero (starRingEnd ℂ)).mpr hz0),
    modulusSqRemainder_of_ne_zero N a hz0, map_sub, map_mul,
    show (1 : ℂ) - 2 * starRingEnd ℂ a = starRingEnd ℂ (1 - 2 * a) by simp [map_ofNat],
    conj_cpow hz0 hz, modulusSq_conj a hz,
    star_sum_alt_div N _ _ _ z fun n ↦ conj_modulusSqCoeff n a]

private lemma im_eq_zero_of_conj_eq {F : ℂ → ℂ → ℂ}
    (hconj : ∀ a : ℂ, ∀ {z : ℂ}, z.arg ≠ Real.pi →
      F (starRingEnd ℂ a) (starRingEnd ℂ z) = starRingEnd ℂ (F a z))
    (a : ℝ) {x : ℝ} (hx : 0 ≤ x) : (F (a : ℂ) (x : ℂ)).im = 0 := by
  have h := hconj (a : ℂ) (by rw [Complex.arg_ofReal_of_nonneg hx]; exact Real.pi_ne_zero.symm)
  rw [Complex.conj_ofReal, Complex.conj_ofReal] at h; exact Complex.conj_eq_iff_im.mp h.symm

/-- For real `a` and `x ≥ 0`, `auxFRemainder N a x` is real-valued. -/
theorem auxFRemainder_im_eq_zero (N : ℕ) (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (auxFRemainder N (a : ℂ) (x : ℂ)).im = 0 := im_eq_zero_of_conj_eq (auxFRemainder_conj N) a hx

/-- For real `a` and `x ≥ 0`, `auxGRemainder N a x` is real-valued. -/
theorem auxGRemainder_im_eq_zero (N : ℕ) (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (auxGRemainder N (a : ℂ) (x : ℂ)).im = 0 := im_eq_zero_of_conj_eq (auxGRemainder_conj N) a hx

/-- For real `a` and `x ≥ 0`, `modulusSqRemainder N a x` is real-valued. -/
theorem modulusSqRemainder_im_eq_zero (N : ℕ) (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (modulusSqRemainder N (a : ℂ) (x : ℂ)).im = 0 :=
  im_eq_zero_of_conj_eq (modulusSqRemainder_conj N) a hx

private lemma differentiableOn_slitPlane_sum_div (N : ℕ) (c : ℕ → ℂ) (d : ℕ → ℕ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n / z ^ d n) Complex.slitPlane :=
  fun z hz ↦ DifferentiableWithinAt.fun_sum fun _n _ ↦ ((differentiableOn_const _).div
    (differentiableOn_id.pow _) fun _ hw ↦ pow_ne_zero _ (Complex.slitPlane_ne_zero hw)) z hz

/-- `z ↦ auxFRemainder N a z` is holomorphic on `Complex.slitPlane`. -/
@[fun_prop] theorem differentiableOn_auxFRemainder_slitPlane (N : ℕ) (a : ℂ) :
    DifferentiableOn ℂ (auxFRemainder N a) Complex.slitPlane :=
  (((DifferentiableOn.cpow_const differentiableOn_id fun _ hz ↦ hz).mul
    (Complex.differentiableOn_genTrigAuxF_slitPlane a)).sub
    (differentiableOn_slitPlane_sum_div N _ _)).congr
    fun _ hz ↦ auxFRemainder_of_ne_zero N a (Complex.slitPlane_ne_zero hz)

/-- `z ↦ auxGRemainder N a z` is holomorphic on `Complex.slitPlane`. -/
@[fun_prop] theorem differentiableOn_auxGRemainder_slitPlane (N : ℕ) (a : ℂ) :
    DifferentiableOn ℂ (auxGRemainder N a) Complex.slitPlane :=
  (((DifferentiableOn.cpow_const differentiableOn_id fun _ hz ↦ hz).mul
    (Complex.differentiableOn_genTrigAuxG_slitPlane a)).sub
    (differentiableOn_slitPlane_sum_div N _ _)).congr
    fun _ hz ↦ auxGRemainder_of_ne_zero N a (Complex.slitPlane_ne_zero hz)

/-- `z ↦ modulusSqRemainder N a z` is holomorphic on `Complex.slitPlane`. -/
@[fun_prop] theorem differentiableOn_modulusSqRemainder_slitPlane (N : ℕ) (a : ℂ) :
    DifferentiableOn ℂ (modulusSqRemainder N a) Complex.slitPlane :=
  (((DifferentiableOn.cpow_const differentiableOn_id fun _ hz ↦ hz).mul
    (differentiableOn_modulusSq_slitPlane a)).sub
    (differentiableOn_slitPlane_sum_div N _ _)).congr
    fun _ hz ↦ modulusSqRemainder_of_ne_zero N a (Complex.slitPlane_ne_zero hz)

end Remainders

/-! ### 2. Proposition 1.1 (`\label{prop1}`, `paper.tex:134-149, 258-284`) -/

section Proposition11

/-- Truncated asymptotic expansion `\eqref{fexp}` (`paper.tex:136`) for `z ≠ 0`. -/
theorem genTrigAuxF_eq_trunc (N : ℕ) (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Complex.genTrigAuxF a z = z ^ (a - 1) *
      (∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * (ascPochhammer ℂ (2 * n)).eval (1 - a) / z ^ (2 * n) +
        auxFRemainder N a z) := by
  rw [auxFRemainder_of_ne_zero N a hz, add_sub_cancel, ← mul_assoc,
    ← Complex.cpow_add (a - 1) (1 - a) hz, show (a - 1) + (1 - a) = 0 by ring,
    Complex.cpow_zero, one_mul]

/-- Truncated asymptotic expansion `\eqref{gexp}` (`paper.tex:140`) for `z ≠ 0`. -/
theorem genTrigAuxG_eq_trunc (N : ℕ) (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Complex.genTrigAuxG a z = z ^ (a - 1) *
      (∑ n ∈ Finset.range N,
          (-1 : ℂ) ^ n * (ascPochhammer ℂ (2 * n + 1)).eval (1 - a) / z ^ (2 * n + 1) +
        auxGRemainder N a z) := by
  rw [auxGRemainder_of_ne_zero N a hz, add_sub_cancel, ← mul_assoc,
    ← Complex.cpow_add (a - 1) (1 - a) hz, show (a - 1) + (1 - a) = 0 by ring,
    Complex.cpow_zero, one_mul]

private lemma ascPochhammer_eval_succ_left (n : ℕ) (x : ℂ) :
    (ascPochhammer ℂ (n + 1)).eval x = x * (ascPochhammer ℂ n).eval (x + 1) := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

private lemma ascPochhammer_eval_two_succ (k : ℕ) (b : ℂ) :
    (ascPochhammer ℂ (2 * (k + 1))).eval (1 - b) =
      (1 - b) * (2 - b) * (ascPochhammer ℂ (2 * k)).eval (1 - (b - 2)) := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, ascPochhammer_eval_succ_left,
    ascPochhammer_eval_succ_left, show 1 - b + 1 = 2 - b by ring,
    show 2 - b + 1 = 1 - (b - 2) by ring]; ring

/-- **Proposition 1.1**, first part (`\eqref{Rfgexpr}`, `paper.tex:144`):
`R_N^{(f)}(a, z) = (-1)^N * (1 - a)_{2N} / z^{2N} * Π_{2N + 1 - a}(z)` for all `N, a, z`. -/
theorem auxFRemainder_eq_terminant (N : ℕ) (a z : ℂ) :
    auxFRemainder N a z = (-1 : ℂ) ^ N * (ascPochhammer ℂ (2 * N)).eval (1 - a) / z ^ (2 * N) *
      basicTerminant (2 * (N : ℂ) + 1 - a) z := by
  by_cases hz : z = 0; · subst hz; simp
  have hstep (b : ℂ) : z ^ (1 - b) * Complex.genTrigAuxF b z =
      1 - (1 - b) * (2 - b) / z ^ 2 * (z ^ (1 - (b - 2)) * Complex.genTrigAuxF (b - 2) z) := by
    have h1 := Complex.genTrigAuxFSheet_add_one (b - 1) (Complex.log z)
    have h2 := Complex.genTrigAuxGSheet_add_one (b - 2) (Complex.log z)
    rw [sub_add_cancel] at h1; rw [show b - 2 + 1 = b - 1 by ring] at h2
    rw [Complex.genTrigAuxF_of_ne_zero b hz, Complex.genTrigAuxF_of_ne_zero (b - 2) hz, h1, h2,
      mul_add, mul_sub, mul_comm (b - 1) (Complex.log z), ← Complex.cpow_def_of_ne_zero hz,
      show z ^ (1 - b) * z ^ (b - 1) = 1 by
        rw [← Complex.cpow_add _ _ hz, show (1 - b) + (b - 1) = 0 by ring, Complex.cpow_zero],
      show z ^ (1 - (b - 2)) = z ^ 2 * z ^ (1 - b) by
        rw [show 1 - (b - 2) = ((2 : ℕ) : ℂ) + (1 - b) by ring, Complex.cpow_add _ _ hz,
          Complex.cpow_natCast] ]; field_simp [pow_ne_zero 2 hz]; ring
  induction N generalizing a with
  | zero => simp [auxFRemainder_of_ne_zero 0 a hz, basicTerminant_eq_cpow_mul_genTrigAuxF,
      show (1 : ℂ) - ((1 : ℂ) - a) = a by ring]
  | succ N ih =>
    rw [auxFRemainder_of_ne_zero (N + 1) a hz, Finset.sum_range_succ', show 2 * 0 = 0 by rfl,
      pow_zero, one_mul, ascPochhammer_zero, Polynomial.eval_one, pow_zero, div_one, hstep a]
    have hsum : ∑ k ∈ Finset.range N, (-1 : ℂ) ^ (k + 1) *
          (ascPochhammer ℂ (2 * (k + 1))).eval (1 - a) / z ^ (2 * (k + 1)) =
        -(1 - a) * (2 - a) / z ^ 2 * ∑ k ∈ Finset.range N,
          (-1 : ℂ) ^ k * (ascPochhammer ℂ (2 * k)).eval (1 - (a - 2)) / z ^ (2 * k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ascPochhammer_eval_two_succ, pow_succ', show 2 * (k + 1) = 2 + 2 * k by ring, pow_add]
      ring
    rw [show 1 - (1 - a) * (2 - a) / z ^ 2 * (z ^ (1 - (a - 2)) * Complex.genTrigAuxF (a - 2) z)
        - (∑ k ∈ Finset.range N, (-1 : ℂ) ^ (k + 1) *
          (ascPochhammer ℂ (2 * (k + 1))).eval (1 - a) / z ^ (2 * (k + 1)) + 1) =
        -(1 - a) * (2 - a) / z ^ 2 * auxFRemainder N (a - 2) z by
          rw [auxFRemainder_of_ne_zero N (a - 2) hz, hsum]; ring,
      ih (a - 2), ascPochhammer_eval_two_succ, pow_succ', show 2 * (N + 1) = 2 + 2 * N by ring,
      pow_add, show 2 * ((N + 1 : ℕ) : ℂ) + 1 - a = 2 * (N : ℂ) + 1 - (a - 2) by push_cast; ring]
    ring

/-- Exact relation `R_N^{(g)}(a, z) = ((1 - a) / z) * R_N^{(f)}(a - 1, z)`. -/
theorem auxGRemainder_eq_auxFRemainder (N : ℕ) (a z : ℂ) :
    auxGRemainder N a z = (1 - a) / z * auxFRemainder N (a - 1) z := by
  by_cases hz : z = 0; · subst hz; simp
  have hg : Complex.genTrigAuxG a z = (1 - a) * Complex.genTrigAuxF (a - 1) z := by
    have h := Complex.genTrigAuxGSheet_add_one (a - 1) (Complex.log z); rw [sub_add_cancel] at h
    rw [Complex.genTrigAuxG_of_ne_zero a hz, Complex.genTrigAuxF_of_ne_zero (a - 1) hz, h]; ring
  rw [auxGRemainder_of_ne_zero N a hz, auxFRemainder_of_ne_zero N (a - 1) hz, hg, mul_sub,
    show z ^ (1 - a) * ((1 - a) * Complex.genTrigAuxF (a - 1) z) =
        (1 - a) / z * (z ^ (1 - (a - 1)) * Complex.genTrigAuxF (a - 1) z) by
      rw [show 1 - (a - 1) = 1 + (1 - a) by ring, Complex.cpow_add 1 (1 - a) hz, Complex.cpow_one]
      field_simp [hz],
    show (∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * (ascPochhammer ℂ (2 * n + 1)).eval (1 - a) /
          z ^ (2 * n + 1)) = (1 - a) / z * ∑ n ∈ Finset.range N,
          (-1 : ℂ) ^ n * (ascPochhammer ℂ (2 * n)).eval (1 - (a - 1)) / z ^ (2 * n) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [ascPochhammer_eval_succ_left, show 1 - a + 1 = 1 - (a - 1) by ring, pow_succ']
      field_simp [pow_ne_zero (2 * n) hz] ]

/-- **Proposition 1.1**, second part (`\eqref{Rfgexpr}`, `paper.tex:144`):
`R_N^{(g)}(a, z) = (-1)^N * (1 - a)_{2N+1} / z^{2N+1} * Π_{2N + 2 - a}(z)` for all `N, a, z`. -/
theorem auxGRemainder_eq_terminant (N : ℕ) (a z : ℂ) :
    auxGRemainder N a z = (-1 : ℂ) ^ N * (ascPochhammer ℂ (2 * N + 1)).eval (1 - a) /
      z ^ (2 * N + 1) * basicTerminant (2 * (N : ℂ) + 2 - a) z := by
  by_cases hz : z = 0; · subst hz; simp
  rw [auxGRemainder_eq_auxFRemainder, auxFRemainder_eq_terminant, ascPochhammer_eval_succ_left,
    show 1 - a + 1 = 1 - (a - 1) by ring,
    show 2 * (N : ℂ) + 2 - a = 2 * (N : ℂ) + 1 - (a - 1) by ring, pow_succ']
  field_simp [pow_ne_zero (2 * N) hz]

/-- Stieltjes integral representation `(2.11)` (`paper.tex:273`) for `R_N^{(f)}(a, z)` when
`0 < z.re` and `2N + 1 > a.re`. -/
theorem auxFRemainder_eq_stieltjes_integral (N : ℕ) {a z : ℂ} (ha : a.re < 2 * (N : ℝ) + 1)
    (hz : 0 < z.re) :
    auxFRemainder N a z =
      (-1 : ℂ) ^ N * (ascPochhammer ℂ (2 * N)).eval (1 - a) / z ^ (2 * N) *
        (1 / Complex.Gamma (2 * (N : ℂ) + 1 - a) *
          ∫ s in Ioi (0 : ℝ),
            (s : ℂ) ^ (2 * (N : ℂ) - a) * Real.exp (-s) / (1 + ((s : ℂ) / z) ^ 2)) := by
  rw [auxFRemainder_eq_terminant, basicTerminant_eq_stieltjes_integral (by simp; linarith) hz,
    show 2 * (N : ℂ) + 1 - a - 1 = 2 * (N : ℂ) - a by ring]

/-- Stieltjes integral representation `(2.12)` (`paper.tex:277`) for `R_N^{(g)}(a, z)` when
`0 < z.re` and `2N + 2 > a.re`. -/
theorem auxGRemainder_eq_stieltjes_integral (N : ℕ) {a z : ℂ} (ha : a.re < 2 * (N : ℝ) + 2)
    (hz : 0 < z.re) :
    auxGRemainder N a z =
      (-1 : ℂ) ^ N * (ascPochhammer ℂ (2 * N + 1)).eval (1 - a) / z ^ (2 * N + 1) *
        (1 / Complex.Gamma (2 * (N : ℂ) + 2 - a) *
          ∫ s in Ioi (0 : ℝ),
            (s : ℂ) ^ (2 * (N : ℂ) + 1 - a) * Real.exp (-s) / (1 + ((s : ℂ) / z) ^ 2)) := by
  rw [auxGRemainder_eq_terminant, basicTerminant_eq_stieltjes_integral (by simp; linarith) hz,
    show 2 * (N : ℂ) + 2 - a - 1 = 2 * (N : ℂ) + 1 - a by ring]

/-- Counterexample at `N = 2, s = 2, z = 1` refuting the literal `s^{2N}` exponent printed inside
the finite sum of `\eqref{geom}` (`paper.tex:269`; true exponent: `s^{2n}`, proved in
`one_div_one_add_sq_eq_sum_add`). -/
theorem geom_identity_typo_counterexample :
    (1 + ((2 : ℂ) / 1) ^ 2)⁻¹ ≠
      (∑ n ∈ Finset.range 2, (-1 : ℂ) ^ n / (1 : ℂ) ^ (2 * n) * (2 : ℂ) ^ (2 * 2)) +
        (-1 : ℂ) ^ 2 / (1 : ℂ) ^ (2 * 2) * ((2 : ℂ) ^ (2 * 2) / (1 + ((2 : ℂ) / 1) ^ 2)) := by
  norm_num [Finset.sum_range_succ]

private lemma ascPochhammer_eval_pos (m : ℕ) {y : ℝ} (hy : 0 < y) :
    0 < (ascPochhammer ℝ m).eval y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact mul_pos hy (ih (by linarith))

private lemma ofReal_ascPochhammer_eval (m : ℕ) (r : ℝ) :
    (((ascPochhammer ℝ m).eval r : ℝ) : ℂ) = (ascPochhammer ℂ m).eval (r : ℂ) := by
  induction m with | zero => simp | succ m ih => simp [ascPochhammer_succ_right, ih]

private lemma enveloping_summary {R : ℂ} {c_re : ℝ} {c : ℂ} (hc : c = (c_re : ℂ))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (heq : R = (θ : ℂ) * c) :
    (∃ θ' ∈ Set.Ioo (0 : ℝ) 1, R = (θ' : ℂ) * c) ∧ |R.re| ≤ |c_re| ∧ 0 ≤ R.re * c_re := by
  have hre : R.re = θ * c_re := by rw [heq, hc, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact ⟨⟨θ, ⟨hθ0, hθ1⟩, heq⟩,
    by rw [hre, abs_mul, abs_of_pos hθ0]; exact mul_le_of_le_one_left (abs_nonneg _) hθ1.le,
    by rw [hre, mul_assoc]; exact mul_nonneg hθ0.le (mul_self_nonneg _)⟩

private lemma strict_enveloping_of_pos {R c : ℂ} {N : ℕ} {first : ℝ} (hfirst : 0 < first)
    (hc : c = (((-1 : ℝ) ^ N * first : ℝ) : ℂ))
    (hmem : ∃ θ ∈ Set.Ioo (0 : ℝ) 1, R = (θ : ℂ) * c) :
    0 < (-1 : ℝ) ^ N * R.re ∧ (-1 : ℝ) ^ N * R.re < first := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, heq⟩ := hmem
  have hsign : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
  have hprod : (-1 : ℝ) ^ N * R.re = θ * first := by
    rw [heq, hc, ← Complex.ofReal_mul, Complex.ofReal_re]; linear_combination θ * first * hsign
  rw [hprod]; exact ⟨mul_pos hθ0 hfirst, mul_lt_of_lt_one_left hfirst hθ1⟩

private lemma pochhammer_terminant_enveloping (N m : ℕ) {a x : ℝ} (ha : a < (m : ℝ) + 1)
    (hx : 0 < x) :
    let R : ℂ := (-1 : ℂ) ^ N * (ascPochhammer ℂ m).eval (1 - (a : ℂ)) / (x : ℂ) ^ m *
      basicTerminant ((m : ℂ) + 1 - (a : ℂ)) (x : ℂ)
    (∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        R = (θ : ℂ) * ((-1 : ℂ) ^ N * (ascPochhammer ℂ m).eval (1 - (a : ℂ)) / (x : ℂ) ^ m)) ∧
      |R.re| ≤ |(-1 : ℝ) ^ N * (ascPochhammer ℝ m).eval (1 - a) / x ^ m| ∧
      0 ≤ R.re * ((-1 : ℝ) ^ N * (ascPochhammer ℝ m).eval (1 - a) / x ^ m) := by
  obtain ⟨hpos, hlt, him⟩ := basicTerminant_pos_and_lt_one (by linarith : 0 < (m : ℝ) + 1 - a) hx
  set p : ℝ := (m : ℝ) + 1 - a; set θ := (basicTerminant (p : ℂ) (x : ℂ)).re
  exact enveloping_summary (by rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← ofReal_ascPochhammer_eval]; push_cast; rfl) hpos hlt (by
    rw [show (m : ℂ) + 1 - (a : ℂ) = (p : ℂ) by push_cast [p]; ring,
      show basicTerminant (p : ℂ) (x : ℂ) = (θ : ℂ) from Complex.ext rfl him, mul_comm])

/-- Real enveloping of `auxFRemainder` for `x > 0` and `a < 2 * N + 1` (`paper.tex:149`). -/
theorem auxFRemainder_enveloping (N : ℕ) {a x : ℝ} (ha : a < 2 * (N : ℝ) + 1) (hx : 0 < x) :
    (∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        auxFRemainder N (a : ℂ) (x : ℂ) =
          (θ : ℂ) * ((-1 : ℂ) ^ N * (ascPochhammer ℂ (2 * N)).eval (1 - (a : ℂ)) /
            (x : ℂ) ^ (2 * N))) ∧
      |(auxFRemainder N (a : ℂ) (x : ℂ)).re| ≤
        |(-1 : ℝ) ^ N * (ascPochhammer ℝ (2 * N)).eval (1 - a) / x ^ (2 * N)| ∧
      0 ≤ (auxFRemainder N (a : ℂ) (x : ℂ)).re *
        ((-1 : ℝ) ^ N * (ascPochhammer ℝ (2 * N)).eval (1 - a) / x ^ (2 * N)) := by
  simpa only [auxFRemainder_eq_terminant, Nat.cast_mul, Nat.cast_ofNat] using
    pochhammer_terminant_enveloping N (2 * N) (by push_cast; linarith) hx

/-- Strict enveloping of `auxFRemainder` for `a < 1` and `x > 0` (`paper.tex:149`). -/
theorem auxFRemainder_enveloping_lt_one (N : ℕ) {a x : ℝ} (ha : a < 1) (hx : 0 < x) :
    0 < (-1 : ℝ) ^ N * (auxFRemainder N (a : ℂ) (x : ℂ)).re ∧
      (-1 : ℝ) ^ N * (auxFRemainder N (a : ℂ) (x : ℂ)).re <
        (ascPochhammer ℝ (2 * N)).eval (1 - a) / x ^ (2 * N) := by
  refine strict_enveloping_of_pos
    (div_pos (ascPochhammer_eval_pos (2 * N) (sub_pos.mpr ha)) (pow_pos hx _)) ?_
    (auxFRemainder_enveloping N (by linarith [Nat.cast_nonneg (α := ℝ) N]) hx).1
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← ofReal_ascPochhammer_eval]; push_cast; ring

/-- Real enveloping of `auxGRemainder` for `x > 0` and `a < 2 * N + 2` (`paper.tex:149`). -/
theorem auxGRemainder_enveloping (N : ℕ) {a x : ℝ} (ha : a < 2 * (N : ℝ) + 2) (hx : 0 < x) :
    (∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        auxGRemainder N (a : ℂ) (x : ℂ) =
          (θ : ℂ) * ((-1 : ℂ) ^ N * (ascPochhammer ℂ (2 * N + 1)).eval (1 - (a : ℂ)) /
            (x : ℂ) ^ (2 * N + 1))) ∧
      |(auxGRemainder N (a : ℂ) (x : ℂ)).re| ≤
        |(-1 : ℝ) ^ N * (ascPochhammer ℝ (2 * N + 1)).eval (1 - a) / x ^ (2 * N + 1)| ∧
      0 ≤ (auxGRemainder N (a : ℂ) (x : ℂ)).re *
        ((-1 : ℝ) ^ N * (ascPochhammer ℝ (2 * N + 1)).eval (1 - a) / x ^ (2 * N + 1)) := by
  simpa only [auxGRemainder_eq_terminant, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, add_assoc, show (1 : ℂ) + 1 = 2 by norm_num] using
    pochhammer_terminant_enveloping N (2 * N + 1) (by push_cast; linarith) hx

/-- Strict enveloping of `auxGRemainder` (`paper.tex:322`) for `a < 1` and `x > 0`. -/
theorem auxGRemainder_enveloping_lt_one (N : ℕ) {a x : ℝ} (ha : a < 1) (hx : 0 < x) :
    0 < (-1 : ℝ) ^ N * (auxGRemainder N (a : ℂ) (x : ℂ)).re ∧
      (-1 : ℝ) ^ N * (auxGRemainder N (a : ℂ) (x : ℂ)).re <
        (ascPochhammer ℝ (2 * N + 1)).eval (1 - a) / x ^ (2 * N + 1) := by
  refine strict_enveloping_of_pos
    (div_pos (ascPochhammer_eval_pos (2 * N + 1) (sub_pos.mpr ha)) (pow_pos hx _)) ?_
    (auxGRemainder_enveloping N (by linarith [Nat.cast_nonneg (α := ℝ) N]) hx).1
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← ofReal_ascPochhammer_eval]; push_cast; ring

end Proposition11

/-! ### 3. Ray-uniform bound on `basicTerminant` in `Complex.slitPlane` -/

section RayUniformBound

/-- Ray-uniform bound on `basicTerminant`: for `0 < p.re` and `z ∈ Complex.slitPlane`,
`r ↦ ‖basicTerminant p (z * r)‖` is uniformly bounded for all `r > 0`. -/
theorem bounded_basicTerminant_ray {p z : ℂ} (hp : 0 < p.re) (hz : z ∈ Complex.slitPlane) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → ‖basicTerminant p (z * (r : ℂ))‖ ≤ C := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz; set θ := z.arg / 2
  have hθ : |θ| < Real.pi / 2 := by
    rw [abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]; linarith [abs_lt.2
      ⟨Complex.neg_pi_lt_arg z, Complex.arg_lt_pi_iff.mpr
        ((Complex.mem_slitPlane_iff.mp hz).imp le_of_lt id)⟩]
  have hzθ : |z.arg - θ| < Real.pi / 2 := by rw [show z.arg - θ = θ by ring]; exact hθ
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  let z' := z * Complex.exp (-((θ : ℂ) * Complex.I))
  have hz'_arg : z'.arg = θ := by
    have h1 : z' = (‖z‖ : ℂ) * Complex.exp (((z.arg - θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z']; conv_lhs => lhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [h1, Complex.arg_real_mul _ (norm_pos_iff.mpr hz0), Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).2 (by
        have := abs_lt.mp hzθ; constructor <;> linarith [Real.pi_pos])]; ring
  have hz'_re : 0 < z'.re := (Complex.abs_arg_lt_pi_div_two_iff.mp (hz'_arg ▸ hθ)).resolve_right
    (mul_ne_zero hz0 (Complex.exp_ne_zero _))
  let c := if |z'.arg| ≤ Real.pi / 4 then 1 else |Real.sin (2 * z'.arg)|
  have hc_pos : 0 < c := sector_lower_pos (hz'_arg ▸ hθ)
  refine ⟨(‖Complex.exp (p * ((θ : ℂ) * Complex.I))‖ / ‖Complex.Gamma p‖) *
    (c⁻¹ * (Real.cos θ ^ (-p.re) * Real.Gamma p.re)), fun r hr ↦ ?_⟩
  have hzr0 : z * (r : ℂ) ≠ 0 := mul_ne_zero hz0 (Complex.ofReal_ne_zero.mpr hr.ne')
  rw [basicTerminant_of_ne_zero p hzr0, basicTerminantSheet_eq_ray_integral hp hθ
      (by rw [Complex.log_im, mul_comm z, Complex.arg_real_mul _ hr]; exact hzθ),
    Complex.exp_log hzr0]
  have hden_ge (t : ℝ) (ht : 0 ≤ t) :
      c ≤ ‖1 + ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / (z * (r : ℂ))) ^ 2‖ := by
    rw [show (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / (z * (r : ℂ)) =
        ((t / r : ℝ) : ℂ) / z' by
      dsimp only [z']; rw [Complex.exp_neg]; field_simp [hz0, Complex.ofReal_ne_zero.mpr hr.ne',
        Complex.exp_ne_zero _]; rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hr.ne'] ]
    exact norm_one_add_div_sq_ge hz'_re (div_nonneg ht hr.le)
  have hint_re := (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hp hcos le_rfl).mul_const c⁻¹
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (p - 1) * Complex.exp (-((t : ℂ) * Complex.exp
    ((θ : ℂ) * Complex.I))) / (1 + ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) /
      (z * (r : ℂ))) ^ 2)
  have hcont : ContinuousOn f (Ioi 0) :=
    ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦ Complex.ofReal_mem_slitPlane.2
      (mem_Ioi.mp ht)).mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul
        continuous_const).neg)).continuousOn).div (Continuous.continuousOn (by fun_prop))
      fun t ht h0 ↦ by have h := hden_ge t (mem_Ioi.mp ht).le; rw [h0, norm_zero] at h; linarith
  have hbd : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ t ^ (p.re - 1) * Real.exp (-(Real.cos θ * t)) * c⁻¹ := by
    intro t (ht : 0 < t); dsimp only [f]
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
      Complex.one_re, Complex.norm_exp, div_eq_mul_inv, show (-((t : ℂ) * Complex.exp
        ((θ : ℂ) * Complex.I))).re = -(Real.cos θ * t) by
          rw [Complex.neg_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hc_pos (hden_ge t ht.le)) (by positivity)
  have hint_f : IntegrableOn f (Ioi 0) :=
    hint_re.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hbd t ht)
  have hint_le : ‖∫ t in Ioi (0 : ℝ), f t‖ ≤ c⁻¹ * (Real.cos θ ^ (-p.re) * Real.Gamma p.re) :=
    (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint_f.norm hint_re
      measurableSet_Ioi hbd).trans_eq (by
        rw [integral_mul_const, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hp hcos, mul_comm]))
  rw [norm_mul, norm_mul, one_div, norm_inv, mul_comm ‖Complex.Gamma p‖⁻¹, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hint_le (by positivity)

/-- `‖basicTerminant p (z * r)‖` is bounded above on `r ∈ Set.Ici (1 : ℝ)` for `0 < p.re` and
`z ∈ Complex.slitPlane`. -/
theorem bddAbove_norm_basicTerminant_Ici {p z : ℂ} (hp : 0 < p.re) (hz : z ∈ Complex.slitPlane) :
    BddAbove (Set.range fun r : Set.Ici (1 : ℝ) ↦ ‖basicTerminant p (z * ((r : ℝ) : ℂ))‖) :=
  let ⟨C, hC⟩ := bounded_basicTerminant_ray hp hz
  ⟨C, fun _ ⟨r, hr⟩ ↦ hr ▸ hC r.1 (lt_of_lt_of_le zero_lt_one r.2)⟩

end RayUniformBound

/-! ### 4. Theorem 1.1 (`\label{thm1}`, `paper.tex:161-174, 286-329`) and Half-Plane Decay -/

section Theorem11

private noncomputable def auxGSeries : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ (-1 : Polynomial ℤ) ^ n * ascPochhammer ℤ (2 * n + 1)

@[simp] private lemma coeff_auxGSeries (n : ℕ) :
    PowerSeries.coeff n auxGSeries = (-1 : Polynomial ℤ) ^ n * ascPochhammer ℤ (2 * n + 1) :=
  PowerSeries.coeff_mk _ _

private noncomputable def mulDegShift (c : Polynomial ℤ) (S : PowerSeries (Polynomial ℤ)) :
    PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ (c + Polynomial.C (2 * (n : ℤ))) * PowerSeries.coeff n S

@[simp] private lemma coeff_mulDegShift (c : Polynomial ℤ) (S : PowerSeries (Polynomial ℤ))
    (n : ℕ) : PowerSeries.coeff n (mulDegShift c S) =
      (c + Polynomial.C (2 * (n : ℤ))) * PowerSeries.coeff n S := PowerSeries.coeff_mk _ _

private lemma mulDegShift_mul (c₁ c₂ : Polynomial ℤ) (A B : PowerSeries (Polynomial ℤ)) :
    mulDegShift (c₁ + c₂) (A * B) = mulDegShift c₁ A * B + A * mulDegShift c₂ B := by
  refine PowerSeries.ext fun n ↦ ?_; simp only [map_add, coeff_mulDegShift,
    PowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_; have hsum := Finset.mem_antidiagonal.mp hp
  rw [show Polynomial.C (2 * (n : ℤ)) = Polynomial.C (2 * (p.1 : ℤ)) +
    Polynomial.C (2 * (p.2 : ℤ)) by rw [← map_add]; congr 1; omega]; ring

private lemma mulDegShift_X_mul (c : Polynomial ℤ) (S : PowerSeries (Polynomial ℤ)) :
    mulDegShift c (PowerSeries.X * S) = PowerSeries.X * mulDegShift (c + 2) S := by
  refine PowerSeries.ext fun n ↦ ?_; cases n with | zero => simp | succ k => ?_
  simp only [coeff_mulDegShift, PowerSeries.coeff_succ_X_mul, Nat.cast_succ,
    show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, show Polynomial.C (2 * ((k : ℤ) + 1)) =
      Polynomial.C 2 + Polynomial.C (2 * (k : ℤ)) by rw [← map_add]; congr 1; ring]; ring

private lemma mulDegShift_auxFSeries : mulDegShift Polynomial.X auxFSeries = auxGSeries := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_mulDegShift, coeff_auxFSeries, coeff_auxGSeries, ascPochhammer_succ_right,
    ← Polynomial.C_eq_natCast, show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; rfl]; ring

private lemma X_mul_mulDegShift_auxGSeries :
    PowerSeries.X * mulDegShift (Polynomial.X + 1) auxGSeries = 1 - auxFSeries := by
  refine PowerSeries.ext fun n ↦ ?_; cases n with | zero => simp | succ k => ?_
  rw [PowerSeries.coeff_succ_X_mul, coeff_mulDegShift, coeff_auxGSeries, map_sub,
    PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k),
    zero_sub, coeff_auxFSeries, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
    ascPochhammer_succ_right ℤ (2 * k + 1), pow_succ', ← Polynomial.C_eq_natCast,
    show ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 by push_cast; ring, map_add, map_one]; ring

private lemma auxFSeries_sq_add_X_mul_auxGSeries_sq :
    auxFSeries ^ 2 + PowerSeries.X * auxGSeries ^ 2 = modulusSqSeries := by
  have hinj {A B : PowerSeries (Polynomial ℤ)}
      (h : mulDegShift (2 * Polynomial.X) A = mulDegShift (2 * Polynomial.X) B) : A = B := by
    refine PowerSeries.ext fun n ↦ ?_
    have hc := congrArg (PowerSeries.coeff n) h; rw [coeff_mulDegShift, coeff_mulDegShift] at hc
    exact mul_left_cancel₀ (fun h0 ↦ by
      have := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) h0; simp at this) hc
  apply hinj; trans (2 * auxGSeries)
  · rw [show mulDegShift (2 * Polynomial.X) (auxFSeries ^ 2 + PowerSeries.X * auxGSeries ^ 2) =
        mulDegShift (Polynomial.X + Polynomial.X) (auxFSeries * auxFSeries) +
          mulDegShift (2 * Polynomial.X) (PowerSeries.X * (auxGSeries * auxGSeries)) from
        PowerSeries.ext fun n ↦ by simp only [coeff_mulDegShift, map_add, sq]; ring,
      mulDegShift_mul, mulDegShift_auxFSeries, mulDegShift_X_mul,
      show 2 * Polynomial.X + 2 = (Polynomial.X + 1) + (Polynomial.X + 1) by ring,
      mulDegShift_mul, mul_add, mul_left_comm PowerSeries.X auxGSeries,
      ← mul_assoc PowerSeries.X, X_mul_mulDegShift_auxGSeries]; ring
  · refine (PowerSeries.ext fun n ↦ ?_).symm
    conv_rhs => rw [two_mul, map_add, coeff_auxGSeries, ← two_mul]
    rw [coeff_mulDegShift, coeff_modulusSqSeries, show (2 * Polynomial.X +
        Polynomial.C (2 * (n : ℤ))) * ((-1 : Polynomial ℤ) ^ n * pochhammerQuotOdd n) =
      2 * ((-1 : Polynomial ℤ) ^ n * (pochhammerQuotOdd n * (Polynomial.X + Polynomial.C
        (n : ℤ)))) by rw [map_mul, map_ofNat]; ring, pochhammerQuotOdd_mul_X_add]

private noncomputable def truncPoly (S : PowerSeries (Polynomial ℤ)) (N : ℕ) (a : ℂ) :
    Polynomial ℂ :=
  ∑ n ∈ Finset.range N,
    Polynomial.C (Polynomial.aeval (1 - a) (PowerSeries.coeff n S)) * Polynomial.X ^ n

private lemma coeff_truncPoly (S : PowerSeries (Polynomial ℤ)) (N : ℕ) (a : ℂ) (k : ℕ) :
    (truncPoly S N a).coeff k =
      if k < N then Polynomial.aeval (1 - a) (PowerSeries.coeff k S) else 0 := by
  simp only [truncPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm])
      (fun h ↦ absurd (Finset.mem_range.mpr hk) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · exact Finset.sum_eq_zero fun b hb ↦ by simp [show k ≠ b from
      fun h ↦ hk (h ▸ Finset.mem_range.mp hb)]

private lemma eval_truncPoly (S : PowerSeries (Polynomial ℤ)) (N : ℕ) (a y : ℂ) :
    (truncPoly S N a).eval y =
      ∑ n ∈ Finset.range N, Polynomial.aeval (1 - a) (PowerSeries.coeff n S) * y ^ n := by
  simp only [truncPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

private lemma eval_truncPoly_auxF (N : ℕ) (a w : ℂ) :
    (truncPoly auxFSeries N a).eval ((w ^ 2)⁻¹) = ∑ n ∈ Finset.range N,
      (-1 : ℂ) ^ n * (ascPochhammer ℂ (2 * n)).eval (1 - a) / w ^ (2 * n) := by
  rw [eval_truncPoly]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coeff_auxFSeries, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_def,
    ← ascPochhammer_eval₂, inv_pow, ← pow_mul, mul_comm 2 n, div_eq_mul_inv]

private lemma eval_truncPoly_auxG (N : ℕ) (a w : ℂ) :
    w⁻¹ * (truncPoly auxGSeries N a).eval ((w ^ 2)⁻¹) = ∑ n ∈ Finset.range N,
      (-1 : ℂ) ^ n * (ascPochhammer ℂ (2 * n + 1)).eval (1 - a) / w ^ (2 * n + 1) := by
  rw [eval_truncPoly, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coeff_auxGSeries, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_def,
    ← ascPochhammer_eval₂, inv_pow, ← pow_mul, mul_comm 2 n, pow_succ', div_eq_mul_inv]; ring

private lemma eval_truncPoly_modulusSq (N : ℕ) (a : ℂ) {w : ℂ} (hw : w ≠ 0) :
    (truncPoly modulusSqSeries N a).eval ((w ^ 2)⁻¹) =
      w * ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * modulusSqCoeff n a / w ^ (2 * n + 1) := by
  rw [eval_truncPoly, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coeff_modulusSqSeries, map_mul, map_pow, map_neg, map_one, ← modulusSqCoeff_def, inv_pow,
    ← pow_mul, mul_comm 2 n, pow_succ']; field_simp [pow_ne_zero (2 * n) hw]

private lemma coeff_mul_truncPoly (A B : PowerSeries (Polynomial ℤ)) (N : ℕ) (a : ℂ) {m : ℕ}
    (hm : m < N) : (truncPoly A N a * truncPoly B N a).coeff m =
      Polynomial.aeval (1 - a) (PowerSeries.coeff m (A * B)) := by
  rw [Polynomial.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_; have hp_sum := Finset.mem_antidiagonal.mp hp
  rw [coeff_truncPoly, coeff_truncPoly, ite_eq_left_iff.mpr (by omega),
    ite_eq_left_iff.mpr (by omega), map_mul]

private lemma truncPoly_diff_coeff_lt (N : ℕ) (a : ℂ) {k : ℕ} (hk : k < N) :
    ((truncPoly auxFSeries N a ^ 2 + Polynomial.X * truncPoly auxGSeries N a ^ 2) -
        truncPoly modulusSqSeries N a).coeff k = 0 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, sq, sq, coeff_mul_truncPoly _ _ N a hk,
    coeff_truncPoly _ N a k, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
  have hg : (Polynomial.X * (truncPoly auxGSeries N a * truncPoly auxGSeries N a)).coeff k =
      Polynomial.aeval (1 - a) (PowerSeries.coeff k (PowerSeries.X * auxGSeries ^ 2)) := by
    cases k with | zero => simp | succ m =>
      rw [Polynomial.coeff_X_mul, PowerSeries.coeff_succ_X_mul, sq,
        coeff_mul_truncPoly _ _ N a (by omega)]
  rw [hg, ← sq auxFSeries, ← map_add, ← map_add, auxFSeries_sq_add_X_mul_auxGSeries_sq, sub_self]

private lemma norm_truncPoly_comb_sub_le (N : ℕ) (a : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℂ}, 1 ≤ ‖w‖ →
      ‖(truncPoly auxFSeries N a).eval ((w ^ 2)⁻¹) ^ 2 +
          (w⁻¹ * (truncPoly auxGSeries N a).eval ((w ^ 2)⁻¹)) ^ 2 -
          (truncPoly modulusSqSeries N a).eval ((w ^ 2)⁻¹)‖ ≤ C * ‖w‖ ^ (-(2 * (N : ℝ))) := by
  by_cases hN : N = 0; · subst hN; exact ⟨0, le_rfl, fun {w} _ ↦ by simp [truncPoly]⟩
  set P := (truncPoly auxFSeries N a ^ 2 + Polynomial.X * truncPoly auxGSeries N a ^ 2) -
    truncPoly modulusSqSeries N a
  have hnat (S) : (truncPoly S N a).natDegree ≤ N - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_truncPoly, ite_eq_right_iff.mpr (by omega)]
  have hdeg : P.natDegree < 2 * N := by
    have h1 : (truncPoly auxFSeries N a ^ 2).natDegree ≤ 1 + 2 * (N - 1) :=
      (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (hnat auxFSeries))).trans
        (Nat.le_add_left _ 1)
    have h2 := Polynomial.natDegree_mul_le.trans (add_le_add Polynomial.natDegree_X_le
      (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (hnat auxGSeries))))
    have h3 := (Polynomial.natDegree_sub_le (truncPoly auxFSeries N a ^ 2 +
      Polynomial.X * truncPoly auxGSeries N a ^ 2) (truncPoly modulusSqSeries N a)).trans
      (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le h1 h2))
        ((hnat modulusSqSeries).trans (by omega))); dsimp only [P]; omega
  refine ⟨∑ k ∈ Finset.Ico N (2 * N), ‖P.coeff k‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun {w} hw ↦ ?_⟩
  rw [show (truncPoly auxFSeries N a).eval ((w ^ 2)⁻¹) ^ 2 +
        (w⁻¹ * (truncPoly auxGSeries N a).eval ((w ^ 2)⁻¹)) ^ 2 -
        (truncPoly modulusSqSeries N a).eval ((w ^ 2)⁻¹) = P.eval ((w ^ 2)⁻¹) by
      simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_mul, Polynomial.eval_X]; ring,
    Polynomial.eval_eq_sum_range' hdeg, ← Finset.sum_range_add_sum_Ico _ (by omega : N ≤ 2 * N),
    Finset.sum_eq_zero (fun k hk ↦ by
      rw [truncPoly_diff_coeff_lt N a (Finset.mem_range.mp hk), zero_mul]),
    zero_add, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [norm_mul, norm_pow, norm_inv, norm_pow, inv_pow, ← pow_mul, ← Real.rpow_natCast ‖w‖,
    ← Real.rpow_neg (norm_nonneg w)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw (by
    have hkN : (N : ℝ) ≤ k := Nat.cast_le (α := ℝ).mpr (Finset.mem_Ico.mp hk).1
    push_cast; linarith)) (norm_nonneg _)

private lemma norm_truncPoly_eval_le (S : PowerSeries (Polynomial ℤ)) (N : ℕ) (a : ℂ) {w : ℂ}
    (hw : 1 ≤ ‖w‖) : ‖(truncPoly S N a).eval ((w ^ 2)⁻¹)‖ ≤
      ∑ n ∈ Finset.range N, ‖Polynomial.aeval (1 - a) (PowerSeries.coeff n S)‖ := by
  rw [eval_truncPoly]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (by rw [norm_inv, norm_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hw)))

private lemma norm_pochhammer_terminant_mul_le (N m : ℕ) (a : ℂ) {z : ℂ} (hz0 : z ≠ 0)
    {r B : ℝ} (hr : 0 < r) (hbt : ‖basicTerminant ((m : ℂ) + 1 - a) (z * (r : ℂ))‖ ≤ B) :
    ‖(-1 : ℂ) ^ N * (ascPochhammer ℂ m).eval (1 - a) / (z * (r : ℂ)) ^ m *
        basicTerminant ((m : ℂ) + 1 - a) (z * (r : ℂ))‖ ≤
      (‖(ascPochhammer ℂ m).eval (1 - a)‖ * B / ‖z‖ ^ m) * r ^ (-(m : ℝ)) := by
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_pow, Real.rpow_neg hr.le,
    Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left hbt (by positivity)).trans_eq
    (by field_simp [pow_ne_zero m (norm_ne_zero_iff.mpr hz0), pow_ne_zero m hr.ne'])

private lemma norm_auxGRemainder_ray_le (N : ℕ) {a z : ℂ} (hz0 : z ≠ 0) {s B : ℝ}
    (hs : 0 < s) (hbt : ‖basicTerminant (2 * (N : ℂ) + 2 - a) (z * (s : ℂ))‖ ≤ B) :
    ‖auxGRemainder N a (z * (s : ℂ))‖ ≤
      (‖(ascPochhammer ℂ (2 * N + 1)).eval (1 - a)‖ * B / ‖z‖ ^ (2 * N + 1)) *
        s ^ (-(2 * (N : ℝ) + 1)) := by
  have h := norm_pochhammer_terminant_mul_le N (2 * N + 1) a hz0 hs (B := B)
    (by rwa [show ((2 * N + 1 : ℕ) : ℂ) + 1 - a = 2 * (N : ℂ) + 2 - a by push_cast; ring])
  rwa [show ((2 * N + 1 : ℕ) : ℂ) + 1 - a = 2 * (N : ℂ) + 2 - a by push_cast; ring,
    ← auxGRemainder_eq_terminant,
    show (-((2 * N + 1 : ℕ) : ℝ)) = -(2 * (N : ℝ) + 1) by push_cast; rfl] at h

private lemma norm_rem_quad_le {R P : ℂ} {A C S : ℝ} (hA : 0 ≤ A) (hS0 : 0 ≤ S) (hS : S ≤ 1)
    (hR : ‖R‖ ≤ A * S) (hP : ‖P‖ ≤ C) : ‖R * (2 * P + R)‖ ≤ A * (2 * C + A) * S := by
  have h2 : ‖2 * P + R‖ ≤ 2 * C + A := (norm_add_le _ _).trans (add_le_add
    (by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; gcongr)
    (hR.trans (mul_le_of_le_one_right hA hS)))
  exact ((norm_mul_le R _).trans (mul_le_mul hR h2 (norm_nonneg _) (mul_nonneg hA hS0))).trans_eq
    (by ring)

private lemma tendsto_rpow_mul_modulusSqRemainder_atTop (N : ℕ) {a z : ℂ}
    (ha : a.re < (N : ℝ) + 1) (hz : z ∈ Complex.slitPlane) :
    Tendsto (fun S : ℝ ↦ (S : ℂ) ^ (2 * a - 1) * modulusSqRemainder N a ((S : ℂ) * z))
      atTop (𝓝 0) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  obtain ⟨Cf, hCf⟩ := bounded_basicTerminant_ray (p := 2 * (N : ℂ) + 1 - a)
    (by simp; linarith [Nat.cast_nonneg (α := ℝ) N]) hz
  obtain ⟨Cg, hCg⟩ := bounded_basicTerminant_ray (p := 2 * (N : ℂ) + 2 - a)
    (by simp; linarith [Nat.cast_nonneg (α := ℝ) N]) hz
  obtain ⟨CT, _, hCT⟩ := norm_truncPoly_comb_sub_le N a
  set CP := max
    (∑ n ∈ Finset.range N, ‖Polynomial.aeval (1 - a) (PowerSeries.coeff n auxFSeries)‖)
    (∑ n ∈ Finset.range N, ‖Polynomial.aeval (1 - a) (PowerSeries.coeff n auxGSeries)‖)
  set Af := ‖(ascPochhammer ℂ (2 * N)).eval (1 - a)‖ * max 0 Cf / ‖z‖ ^ (2 * N)
  set Ag := ‖(ascPochhammer ℂ (2 * N + 1)).eval (1 - a)‖ * max 0 Cg / ‖z‖ ^ (2 * N + 1)
  set C_all := (CT / ‖z‖ ^ (2 * N) + Af * (2 * CP + Af) + Ag * (2 * (CP / ‖z‖) + Ag)) / ‖z‖
  have hev : ∀ᶠ S : ℝ in atTop, ‖(S : ℂ) ^ (2 * a - 1) * modulusSqRemainder N a ((S : ℂ) * z)‖ ≤
      C_all * S ^ (2 * a.re - 2 * (N : ℝ) - 2) := by
    filter_upwards [eventually_ge_atTop (max 1 ‖z‖⁻¹)] with S hS
    have hS1 : 1 ≤ S := (le_max_left _ _).trans hS; have hS0 : 0 < S := zero_lt_one.trans_le hS1
    set w : ℂ := (S : ℂ) * z
    have hnw : ‖w‖ = S * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS0.le]
    have hw1 : 1 ≤ ‖w‖ := by
      rw [hnw, mul_comm]; exact (inv_le_iff_one_le_mul₀' (norm_pos_iff.mpr hz0)).mp
        ((le_max_right 1 ‖z‖⁻¹).trans hS)
    have hw0 : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hS0.ne') hz0
    have hRf : ‖auxFRemainder N a w‖ ≤ Af * S ^ (-(2 * (N : ℝ))) := by
      have h := norm_pochhammer_terminant_mul_le N (2 * N) a hz0 hS0 (B := max 0 Cf)
        (by push_cast; exact (hCf S hS0).trans (le_max_right 0 Cf))
      push_cast at h; rwa [← auxFRemainder_eq_terminant, mul_comm z (S : ℂ)] at h
    have hRg : ‖auxGRemainder N a w‖ ≤ Ag * S ^ (-(2 * (N : ℝ))) := by
      have h := norm_auxGRemainder_ray_le N hz0 hS0 ((hCg S hS0).trans (le_max_right 0 Cg))
      rw [mul_comm z (S : ℂ)] at h; exact h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hS1 (by linarith)) (by positivity))
    set PF := (truncPoly auxFSeries N a).eval ((w ^ 2)⁻¹)
    set PG := w⁻¹ * (truncPoly auxGSeries N a).eval ((w ^ 2)⁻¹)
    set PM := (truncPoly modulusSqSeries N a).eval ((w ^ 2)⁻¹)
    set RF := auxFRemainder N a w; set RG := auxGRemainder N a w
    have hid : w * modulusSqRemainder N a w =
        (PF ^ 2 + PG ^ 2 - PM) + RF * (2 * PF + RF) + RG * (2 * PG + RG) := by
      dsimp only [PF, PG, PM, RF, RG]
      rw [modulusSqRemainder_of_ne_zero N a hw0, mul_sub, ← mul_assoc,
        show w * w ^ (1 - 2 * a) = (w ^ (1 - a)) ^ 2 by
          conv_lhs => lhs; rw [← Complex.cpow_one w]
          rw [← Complex.cpow_add _ _ hw0, sq, ← Complex.cpow_add _ _ hw0]; congr 1; ring,
        eval_truncPoly_modulusSq N a hw0, modulusSq_eq_genTrigAuxF_sq_add_genTrigAuxG_sq,
        mul_add, ← mul_pow (w ^ (1 - a)), ← mul_pow (w ^ (1 - a)),
        auxFRemainder_of_ne_zero N a hw0, eval_truncPoly_auxF,
        auxGRemainder_of_ne_zero N a hw0, eval_truncPoly_auxG]; ring
    have hT : ‖PF ^ 2 + PG ^ 2 - PM‖ ≤ CT / ‖z‖ ^ (2 * N) * S ^ (-(2 * (N : ℝ))) :=
      (hCT hw1).trans_eq (by
        rw [hnw, Real.mul_rpow hS0.le (norm_nonneg z), Real.rpow_neg (norm_nonneg z),
          show (2 * (N : ℝ)) = ((2 * N : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]; ring)
    have hP1 : ‖PF‖ ≤ CP := (norm_truncPoly_eval_le auxFSeries N a hw1).trans (le_max_left _ _)
    have hP2 : ‖PG‖ ≤ CP / ‖z‖ := by
      rw [norm_mul, norm_inv, div_eq_mul_inv, mul_comm CP]
      exact mul_le_mul (inv_anti₀ (norm_pos_iff.mpr hz0) (hnw ▸ le_mul_of_one_le_left
        (norm_nonneg z) hS1)) ((norm_truncPoly_eval_le auxGSeries N a hw1).trans
        (le_max_right _ _)) (norm_nonneg _) (by positivity)
    have hSneg : S ^ (-(2 * (N : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hS1 (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hnorm_prod : ‖w * modulusSqRemainder N a w‖ ≤ (C_all * ‖z‖) * S ^ (-(2 * (N : ℝ))) := by
      rw [hid, show C_all * ‖z‖ = CT / ‖z‖ ^ (2 * N) + Af * (2 * CP + Af) +
            Ag * (2 * (CP / ‖z‖) + Ag) by
          dsimp only [C_all]; exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz0),
        add_mul, add_mul]
      have hf := norm_rem_quad_le (by positivity) (Real.rpow_nonneg hS0.le _) hSneg hRf hP1
      have hg := norm_rem_quad_le (by positivity) (Real.rpow_nonneg hS0.le _) hSneg hRg hP2
      linarith [norm_add_le (PF ^ 2 + PG ^ 2 - PM + RF * (2 * PF + RF)) (RG * (2 * PG + RG)),
        norm_add_le (PF ^ 2 + PG ^ 2 - PM) (RF * (2 * PF + RF))]
    rw [show (S : ℂ) ^ (2 * a - 1) * modulusSqRemainder N a w =
        ((S : ℂ) ^ (2 * a - 2) / z) * (w * modulusSqRemainder N a w) by
      rw [show 2 * a - 1 = (2 * a - 2) + 1 by ring, Complex.cpow_add _ _
        (Complex.ofReal_ne_zero.mpr hS0.ne'), Complex.cpow_one]; dsimp only [w]; field_simp [hz0],
      norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hS0,
      show (2 * a - 2).re = 2 * a.re - 2 by simp]
    refine (mul_le_mul_of_nonneg_left hnorm_prod (by positivity)).trans_eq (by
      field_simp [norm_ne_zero_iff.mpr hz0]
      rw [mul_right_comm, mul_comm _ C_all, ← Real.rpow_add hS0]; congr 2; ring)
  exact squeeze_zero_norm' hev (by simpa only [mul_zero, neg_neg] using
    (tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * a.re - 2 * (N : ℝ) - 2))).const_mul C_all)

private lemma hasDerivAt_rpow_mul_modulusSqRemainder (N : ℕ) {a z : ℂ}
    (hz : z ∈ Complex.slitPlane) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (2 * a - 1) * modulusSqRemainder N a ((u : ℂ) * z))
      (-2 * (s : ℂ) ^ (2 * a - 2) * auxGRemainder N a ((s : ℂ) * z)) s := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have h1 : HasDerivAt (fun u : ℝ ↦ z ^ (1 - 2 * a) * modulusSq a ((u : ℂ) * z))
      (z ^ (1 - 2 * a) *
        ((-2 * ((s : ℂ) * z) ^ (a - 1) * Complex.genTrigAuxG a ((s : ℂ) * z)) * z)) s :=
    (((hasDerivAt_modulusSq (a := a) (TauCeti.ofReal_mul_mem_slitPlane hs hz)).scomp s
      (((hasDerivAt_id s).ofReal_comp).mul_const z)).const_mul (z ^ (1 - 2 * a))).congr_deriv
      (by simp only [smul_eq_mul, Complex.ofReal_one, one_mul]; ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * modulusSqCoeff n a /
      z ^ (2 * n + 1) * (u : ℂ) ^ (2 * a - 2 - 2 * (n : ℂ))) (∑ n ∈ Finset.range N, (-1 : ℂ) ^ n *
      modulusSqCoeff n a / z ^ (2 * n + 1) * ((2 * a - 2 - 2 * (n : ℂ)) *
      (s : ℂ) ^ (2 * a - 2 - 2 * (n : ℂ) - 1))) s :=
    HasDerivAt.fun_sum fun n _ ↦ by
      simpa only [mul_one, Function.comp_def, id_eq] using (((hasDerivAt_id (s : ℂ)).cpow_const
        (c := 2 * a - 2 - 2 * (n : ℂ)) (Complex.ofReal_mem_slitPlane.2 hs)).comp_ofReal).const_mul
        ((-1 : ℂ) ^ n * modulusSqCoeff n a / z ^ (2 * n + 1))
  refine ((h1.sub h2).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hs] with u (hu : 0 < u)
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    rw [modulusSqRemainder_of_ne_zero N a (mul_ne_zero hu0 hz0), mul_sub, ← mul_assoc,
      TauCeti.ofReal_mul_cpow hu.le z (1 - 2 * a), ← mul_assoc ((u : ℂ) ^ (2 * a - 1)),
      ← Complex.cpow_add _ _ hu0, show (2 * a - 1) + (1 - 2 * a) = 0 by ring, Complex.cpow_zero,
      one_mul, Finset.mul_sum]; dsimp only [Pi.sub_apply]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_pow, ← Complex.cpow_natCast (u : ℂ) (2 * n + 1), mul_div_assoc', mul_div_mul_comm,
      ← Complex.cpow_sub _ _ hu0, show (2 * a - 1) - ((2 * n + 1 : ℕ) : ℂ) =
        2 * a - 2 - 2 * (n : ℂ) by push_cast; ring]; ring
  · have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hp : z ^ (1 - 2 * a) * ((s : ℂ) * z) ^ (a - 1) * z =
        (s : ℂ) ^ (2 * a - 2) * ((s : ℂ) * z) ^ (1 - a) := by
      rw [TauCeti.ofReal_mul_cpow hs.le z (a - 1), TauCeti.ofReal_mul_cpow hs.le z (1 - a),
        show z ^ (1 - 2 * a) * ((s : ℂ) ^ (a - 1) * z ^ (a - 1)) * z = (s : ℂ) ^ (a - 1) *
          (z ^ (1 - 2 * a) * z ^ (a - 1) * z ^ (1 : ℂ)) by rw [Complex.cpow_one]; ring,
        ← Complex.cpow_add _ _ hz0, ← Complex.cpow_add _ _ hz0, ← mul_assoc,
        ← Complex.cpow_add _ _ hs0, show (1 - 2 * a) + (a - 1) + 1 = 1 - a by ring,
        show (2 * a - 2) + (1 - a) = a - 1 by ring]
    have hterm2 : ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * modulusSqCoeff n a / z ^ (2 * n + 1) *
          ((2 * a - 2 - 2 * (n : ℂ)) * (s : ℂ) ^ (2 * a - 2 - 2 * (n : ℂ) - 1)) =
        -2 * (s : ℂ) ^ (2 * a - 2) * ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n *
          (ascPochhammer ℂ (2 * n + 1)).eval (1 - a) / ((s : ℂ) * z) ^ (2 * n + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show 2 * a - 2 - 2 * (n : ℂ) - 1 = (2 * a - 2) - ((2 * n + 1 : ℕ) : ℂ) by
          push_cast; ring, Complex.cpow_sub _ _ hs0, Complex.cpow_natCast, mul_pow]
      linear_combination (-2 * (-1 : ℂ) ^ n * (s : ℂ) ^ (2 * a - 2) /
        ((s : ℂ) ^ (2 * n + 1) * z ^ (2 * n + 1))) * (modulusSqCoeff_mul_sub n a)
    rw [auxGRemainder_of_ne_zero N a (mul_ne_zero hs0 hz0), hterm2]
    linear_combination (-2 * Complex.genTrigAuxG a ((s : ℂ) * z)) * hp

/-- **Theorem 1.1**, truncated expansion `\eqref{Mexp}` (`paper.tex:163`) for `z ≠ 0`. -/
theorem modulusSq_eq_trunc (N : ℕ) (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    modulusSq a z = z ^ (2 * a - 1) *
      (∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * modulusSqCoeff n a / z ^ (2 * n + 1) +
        modulusSqRemainder N a z) := by
  rw [modulusSqRemainder_of_ne_zero N a hz, add_sub_cancel, ← mul_assoc,
    ← Complex.cpow_add (2 * a - 1) (1 - 2 * a) hz, show (2 * a - 1) + (1 - 2 * a) = 0 by ring,
    Complex.cpow_zero, one_mul]

private lemma norm_rpow_mul_auxGRemainder_le (N : ℕ) {a z : ℂ} (hz0 : z ≠ 0) {s B : ℝ}
    (hs : 1 < s) (hbt : ‖basicTerminant (2 * (N : ℂ) + 2 - a) (z * (s : ℂ))‖ ≤ B) :
    ‖(s : ℂ) ^ (2 * a - 2) * auxGRemainder N a (z * (s : ℂ))‖ ≤
      (‖(ascPochhammer ℂ (2 * N + 1)).eval (1 - a)‖ * B / ‖z‖ ^ (2 * N + 1)) *
        s ^ (2 * a.re - 2 * (N : ℝ) - 3) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs0,
    show (2 * a - 2).re = 2 * a.re - 2 by simp]
  refine (mul_le_mul_of_nonneg_left (norm_auxGRemainder_ray_le N hz0 hs0 hbt)
    (Real.rpow_nonneg hs0.le _)).trans_eq
    (by rw [← mul_assoc, mul_comm (s ^ (2 * a.re - 2)), mul_assoc, ← Real.rpow_add hs0]
        congr 2; ring)

private lemma integrableOn_rpow_mul_auxGRemainder (N : ℕ) {a z : ℂ} (ha : a.re < (N : ℝ) + 1)
    (hz : z ∈ Complex.slitPlane) {B : ℝ}
    (hbt : ∀ s ∈ Ioi (1 : ℝ), ‖basicTerminant (2 * (N : ℂ) + 2 - a) (z * (s : ℂ))‖ ≤ B) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (2 * a - 2) * auxGRemainder N a (z * (s : ℂ)))
      (Ioi 1) := by
  set K := ‖(ascPochhammer ℂ (2 * N + 1)).eval (1 - a)‖ * B / ‖z‖ ^ (2 * N + 1)
  refine ((integrableOn_Ioi_rpow_of_lt (show 2 * a.re - 2 * (N : ℝ) - 3 < -1 by linarith)
    zero_lt_one).const_mul K).mono' (((Complex.continuous_ofReal.continuousOn.cpow_const
      fun _ hs ↦ Complex.ofReal_mem_slitPlane.2 (zero_lt_one.trans (mem_Ioi.mp hs))).mul
      ((differentiableOn_auxGRemainder_slitPlane N a).continuousOn.comp
        (continuous_const_mul z |>.comp Complex.continuous_ofReal).continuousOn fun _ hs ↦ by
          dsimp only [Function.comp_def]; rw [mul_comm]
          exact TauCeti.ofReal_mul_mem_slitPlane (zero_lt_one.trans (mem_Ioi.mp hs)) hz)
      ).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
  exact norm_rpow_mul_auxGRemainder_le N (Complex.slitPlane_ne_zero hz) hs (hbt s hs)

/-- **Theorem 1.1**, integral representation `\eqref{RMexpr}` (`paper.tex:167`): for
`z ∈ Complex.slitPlane` and `N + 1 > a.re`,
`R_N^{(M)}(a, z) = 2 * ∫ s in Ioi 1, s^{2a - 2} * R_N^{(g)}(a, z * s)`. -/
theorem modulusSqRemainder_eq_integral (N : ℕ) {a z : ℂ} (ha : a.re < (N : ℝ) + 1)
    (hz : z ∈ Complex.slitPlane) :
    modulusSqRemainder N a z =
      2 * ∫ s in Ioi (1 : ℝ), (s : ℂ) ^ (2 * a - 2) * auxGRemainder N a (z * (s : ℂ)) := by
  obtain ⟨Cg, hCg⟩ := bounded_basicTerminant_ray (p := 2 * (N : ℂ) + 2 - a)
    (by simp; linarith [Nat.cast_nonneg (α := ℝ) N]) hz
  have hftc := congrArg Neg.neg (MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s (hs : 1 ≤ s) ↦ hasDerivAt_rpow_mul_modulusSqRemainder N hz (zero_lt_one.trans_le hs))
    (IntegrableOn.congr_fun ((integrableOn_rpow_mul_auxGRemainder N ha hz
      fun s hs ↦ hCg s (zero_lt_one.trans hs)).const_mul (-2 : ℂ))
      (fun s _ ↦ by rw [mul_comm (s : ℂ) z]; ring) measurableSet_Ioi)
    (tendsto_rpow_mul_modulusSqRemainder_atTop N ha hz))
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul, zero_sub, neg_neg] at hftc
  rw [← integral_neg] at hftc; rw [← hftc, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [mul_comm (s : ℂ) z]; ring

/-- **Theorem 1.1**, sector remainder bound `\eqref{RMbound}` (`paper.tex:171`). -/
theorem norm_modulusSqRemainder_le (N : ℕ) {a z : ℂ} (ha : a.re < (N : ℝ) + 1)
    (hz : z ∈ Complex.slitPlane) :
    ‖modulusSqRemainder N a z‖ ≤
      ‖(ascPochhammer ℂ (2 * N + 1)).eval (1 - a)‖ / ((N : ℝ) + 1 - a.re) /
        ‖z‖ ^ (2 * N + 1) *
        (⨆ r : Set.Ici (1 : ℝ), ‖basicTerminant (2 * (N : ℂ) + 2 - a) (z * (r.1 : ℂ))‖) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hbdd := bddAbove_norm_basicTerminant_Ici (p := 2 * (N : ℂ) + 2 - a)
    (by simp; linarith [Nat.cast_nonneg (α := ℝ) N]) hz
  set S := ⨆ r : Set.Ici (1 : ℝ), ‖basicTerminant (2 * (N : ℂ) + 2 - a) (z * (r.1 : ℂ))‖
  set K := ‖(ascPochhammer ℂ (2 * N + 1)).eval (1 - a)‖ * S / ‖z‖ ^ (2 * N + 1)
  have hexp : 2 * a.re - 2 * (N : ℝ) - 3 < -1 := by linarith
  have hint_f := integrableOn_rpow_mul_auxGRemainder N ha hz
    fun s hs ↦ le_ciSup hbdd ⟨s, (mem_Ioi.mp hs).le⟩
  rw [modulusSqRemainder_eq_integral N ha hz, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hint_f.norm ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul K)
      measurableSet_Ioi fun s hs ↦ norm_rpow_mul_auxGRemainder_le N hz0 (mem_Ioi.mp hs)
        (le_ciSup hbdd ⟨s, (mem_Ioi.mp hs).le⟩))) zero_le_two).trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow,
    show 2 * a.re - 2 * (N : ℝ) - 3 + 1 = -(2 * ((N : ℝ) + 1 - a.re)) by ring]
  dsimp only [K]; field_simp [show (N : ℝ) + 1 - a.re ≠ 0 by linarith]

private lemma setIntegral_Ioi_one_pos {f : ℝ → ℝ} (hint : IntegrableOn f (Ioi 1))
    (hpos : ∀ s ∈ Ioi (1 : ℝ), 0 < f s) : 0 < ∫ s in Ioi (1 : ℝ), f s := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun s hs ↦ (hpos s hs).le)) hint]
  exact (isOpen_Ioi.measure_pos volume ⟨2, one_lt_two⟩).trans_le
    (measure_mono fun s hs ↦ ⟨(hpos s hs).ne', hs⟩)

/-- **Theorem 1.1**, real enveloping (`paper.tex:173, 326`): for `x > 0` and `a < N + 1`. -/
theorem modulusSqRemainder_enveloping (N : ℕ) {a x : ℝ} (ha : a < (N : ℝ) + 1) (hx : 0 < x) :
    (∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        modulusSqRemainder N (a : ℂ) (x : ℂ) =
          (θ : ℂ) * ((-1 : ℂ) ^ N * modulusSqCoeff N (a : ℂ) / (x : ℂ) ^ (2 * N + 1))) ∧
      |(modulusSqRemainder N (a : ℂ) (x : ℂ)).re| ≤
        |(-1 : ℝ) ^ N * (modulusSqCoeff N (a : ℂ)).re / x ^ (2 * N + 1)| ∧
      0 ≤ (modulusSqRemainder N (a : ℂ) (x : ℂ)).re *
        ((-1 : ℝ) ^ N * (modulusSqCoeff N (a : ℂ)).re / x ^ (2 * N + 1)) := by
  let p : ℝ := 2 * (N : ℝ) + 2 - a; let e : ℝ := 2 * a - 2 * (N : ℝ) - 3
  let φ : ℝ → ℝ := fun s ↦ (basicTerminant (p : ℂ) ((x : ℂ) * (s : ℂ))).re
  have hφ_bounds : ∀ s ∈ Ioi (1 : ℝ), 0 < φ s ∧ φ s < 1 ∧
      basicTerminant (2 * (N : ℂ) + 2 - (a : ℂ)) ((x : ℂ) * (s : ℂ)) = (φ s : ℂ) := by
    intro s (hs : 1 < s); obtain ⟨h0, h1, him⟩ := basicTerminant_pos_and_lt_one
      (by linarith [Nat.cast_nonneg (α := ℝ) N] : 0 < p) (mul_pos hx (zero_lt_one.trans hs))
    rw [Complex.ofReal_mul] at h0 h1 him; exact ⟨h0, h1, by
      rw [show 2 * (N : ℂ) + 2 - (a : ℂ) = (p : ℂ) by push_cast [p]; ring]
      exact Complex.ext rfl him⟩
  have hexp : e < -1 := by dsimp only [e]; linarith
  have hint_rpow := integrableOn_Ioi_rpow_of_lt hexp zero_lt_one
  have hint_φ : IntegrableOn (fun s : ℝ ↦ s ^ e * φ s) (Ioi 1) := by
    refine hint_rpow.mono' ((ContinuousOn.mul (continuousOn_of_forall_continuousAt fun s hs ↦
      Real.continuousAt_rpow_const s _ (Or.inl (zero_lt_one.trans (mem_Ioi.mp hs)).ne'))
      (Complex.continuous_re.comp_continuousOn ((differentiableOn_basicTerminant_slitPlane
        (p : ℂ)).continuousOn.comp ((continuous_const_mul (x : ℂ)).comp
          Complex.continuous_ofReal).continuousOn fun s hs ↦ by
            change (x : ℂ) * (s : ℂ) ∈ Complex.slitPlane; rw [← Complex.ofReal_mul]
            exact Complex.ofReal_mem_slitPlane.2
              (mul_pos hx (zero_lt_one.trans (mem_Ioi.mp hs)))))
      ).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
    have hs0 := Real.rpow_nonneg (zero_lt_one.trans hs).le e
    rw [Real.norm_of_nonneg (mul_nonneg hs0 (hφ_bounds s hs).1.le)]
    exact mul_le_of_le_one_right hs0 (hφ_bounds s hs).2.1.le
  set I_val := 2 * ∫ s in Ioi (1 : ℝ), s ^ e * φ s; set θ := ((N : ℝ) + 1 - a) * I_val
  have hθ0 : 0 < θ := mul_pos (by linarith) (mul_pos zero_lt_two
    (setIntegral_Ioi_one_pos hint_φ fun s hs ↦
      mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hs) _) (hφ_bounds s hs).1))
  have hθ1 : θ < 1 := by
    have hI_diff : 0 < ∫ s in Ioi (1 : ℝ), (s ^ e - s ^ e * φ s) :=
      setIntegral_Ioi_one_pos (hint_rpow.sub hint_φ) fun s hs ↦ lt_of_lt_of_eq
        (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hs) _)
          (sub_pos.mpr (hφ_bounds s hs).2.1)) (by ring)
    rw [integral_sub hint_rpow hint_φ, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow,
      show e + 1 = -(2 * ((N : ℝ) + 1 - a)) by dsimp only [e]; ring, neg_div_neg_eq] at hI_diff
    have h2 : 2 * (1 / (2 * ((N : ℝ) + 1 - a))) = 1 / ((N : ℝ) + 1 - a) := by
      field_simp [show (N : ℝ) + 1 - a ≠ 0 by linarith]
    exact (mul_lt_mul_of_pos_left (by linarith : I_val < 1 / ((N : ℝ) + 1 - a))
      (by linarith)).trans_eq (mul_one_div_cancel (by linarith))
  have hrem_int : modulusSqRemainder N (a : ℂ) (x : ℂ) =
      ((-1 : ℂ) ^ N * (ascPochhammer ℂ (2 * N + 1)).eval (1 - (a : ℂ)) /
        (x : ℂ) ^ (2 * N + 1)) * (I_val : ℂ) := by
    rw [modulusSqRemainder_eq_integral N (by simpa using ha) (Complex.ofReal_mem_slitPlane.2 hx),
      show ∫ s in Ioi (1 : ℝ), (s : ℂ) ^ (2 * (a : ℂ) - 2) *
            auxGRemainder N (a : ℂ) ((x : ℂ) * (s : ℂ)) = ((-1 : ℂ) ^ N *
            (ascPochhammer ℂ (2 * N + 1)).eval (1 - (a : ℂ)) / (x : ℂ) ^ (2 * N + 1)) *
            ((∫ s in Ioi (1 : ℝ), s ^ e * φ s : ℝ) : ℂ) by
        rw [← show ∫ s in Ioi (1 : ℝ), ((s ^ e * φ s : ℝ) : ℂ) =
            ((∫ s in Ioi (1 : ℝ), s ^ e * φ s : ℝ) : ℂ) from by
          simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_φ,
          ← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        have hs0 : 0 < s := zero_lt_one.trans hs
        rw [auxGRemainder_eq_terminant, (hφ_bounds s hs).2.2, mul_pow, Complex.ofReal_mul]
        have hrp : (s : ℂ) ^ (2 * (a : ℂ) - 2) / (s : ℂ) ^ (2 * N + 1) = ((s ^ e : ℝ) : ℂ) := by
          rw [show (2 : ℂ) * (a : ℂ) - 2 = ((2 * a - 2 : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_cpow hs0.le, ← Complex.ofReal_pow, ← Complex.ofReal_div,
            ← Real.rpow_natCast s (2 * N + 1), ← Real.rpow_sub hs0]
          congr 2; dsimp only [e]; push_cast; ring
        linear_combination ((-1 : ℂ) ^ N * (ascPochhammer ℂ (2 * N + 1)).eval (1 - (a : ℂ)) /
          (x : ℂ) ^ (2 * N + 1) * (φ s : ℂ)) * hrp]; dsimp only [I_val]; push_cast; ring
  have hcoeff_ne : ((N : ℂ) + 1 - (a : ℂ)) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  have hcr : modulusSqCoeff N (a : ℂ) = ((modulusSqCoeff N (a : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simp [modulusSqCoeff_ofReal_im])
  exact enveloping_summary (by (conv_lhs => rw [hcr]); push_cast; rfl) hθ0 hθ1
    (by rw [hrem_int, show (I_val : ℂ) = (θ : ℂ) / ((N : ℂ) + 1 - (a : ℂ)) by
          rw [eq_div_iff hcoeff_ne]; dsimp only [θ]; push_cast; ring,
        modulusSqCoeff_eq_div hcoeff_ne]; ring)

/-- Strict enveloping of `modulusSqRemainder` (`paper.tex:326`) for `a < 1` and `x > 0`. -/
theorem modulusSqRemainder_enveloping_lt_one (N : ℕ) {a x : ℝ} (ha : a < 1) (hx : 0 < x) :
    0 < (-1 : ℝ) ^ N * (modulusSqRemainder N (a : ℂ) (x : ℂ)).re ∧
      (-1 : ℝ) ^ N * (modulusSqRemainder N (a : ℂ) (x : ℂ)).re <
        (modulusSqCoeff N (a : ℂ)).re / x ^ (2 * N + 1) := by
  have hcoeff_pos : 0 < (modulusSqCoeff N (a : ℂ)).re := by
    have hmul := congrArg Complex.re (modulusSqCoeff_mul_sub N (a : ℂ))
    rw [Complex.mul_re, modulusSqCoeff_ofReal_im N a, zero_mul, sub_zero, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← ofReal_ascPochhammer_eval, Complex.ofReal_re] at hmul
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.ofReal_re] at hmul
    nlinarith [ascPochhammer_eval_pos (2 * N + 1) (sub_pos.mpr ha),
      (by linarith [Nat.cast_nonneg (α := ℝ) N] : 0 < (N : ℝ) + 1 - a)]
  refine strict_enveloping_of_pos (div_pos hcoeff_pos (pow_pos hx _)) ?_
    (modulusSqRemainder_enveloping N (by linarith [Nat.cast_nonneg (α := ℝ) N]) hx).1
  have hcr : modulusSqCoeff N (a : ℂ) = ((modulusSqCoeff N (a : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simp [modulusSqCoeff_ofReal_im])
  (conv_lhs => rw [hcr]); push_cast; ring

private lemma norm_basicTerminant_le_of_re_nonneg {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖basicTerminant (p : ℂ) z‖ ≤ Real.sqrt (Real.exp 1 / 4 * (p + 3 / 2)) := by
  by_cases h4 : |z.arg| ≤ Real.pi / 4
  · refine le_trans ?_ (Real.one_le_sqrt.mpr (by have := Real.exp_one_gt_d9; nlinarith))
    have hle := norm_basicTerminant_le_sectorFactor (p := (p : ℂ)) (by simpa using hp)
      (h4.trans_lt (by linarith [Real.pi_pos]))
    rwa [sectorFactor_of_abs_arg_le h4, mul_one, Complex.Gamma_ofReal, Complex.ofReal_re,
      Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos hp).le,
      div_self (Real.Gamma_pos_of_pos hp).ne'] at hle
  · exact norm_basicTerminant_le_sqrt_exp_div_four hp (lt_of_not_ge h4)
      (Complex.abs_arg_le_pi_div_two_iff.mpr hz)

private lemma norm_terminant_mul_le_re_nonneg (N m : ℕ) {a : ℝ} (ha : a < (m : ℝ) + 1)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(-1 : ℂ) ^ N * (ascPochhammer ℂ m).eval (1 - (a : ℂ)) / z ^ m *
        basicTerminant ((m : ℂ) + 1 - (a : ℂ)) z‖ ≤
      |(ascPochhammer ℝ m).eval (1 - a)| *
        Real.sqrt (Real.exp 1 / 4 * ((m : ℝ) + 1 - a + 3 / 2)) * ‖z‖ ^ (-(m : ℝ)) := by
  set p : ℝ := (m : ℝ) + 1 - a
  rw [show (m : ℂ) + 1 - (a : ℂ) = (p : ℂ) by push_cast [p]; ring, norm_mul, norm_div, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, ← ofReal_ascPochhammer_eval, Complex.norm_real, Real.norm_eq_abs,
    div_eq_mul_inv, ← Real.rpow_natCast ‖z‖ m, ← Real.rpow_neg (norm_nonneg z), mul_right_comm]
  have hbt := norm_basicTerminant_le_of_re_nonneg (by linarith : 0 < p) hz; gcongr

/-- Uniform closed-right-half-plane decay bound `‖R_N^{(f)}(a, z)‖ ≤ C * ‖z‖^{-(2N)}` on
`0 ≤ z.re` for `a < 2 * N + 1`. -/
theorem auxFRemainder_bound_re_nonneg (N : ℕ) {a : ℝ} (ha : a < 2 * (N : ℝ) + 1) :
    ∃ C > 0, ∀ z : ℂ, 0 ≤ z.re →
      ‖auxFRemainder N (a : ℂ) z‖ ≤ C * ‖z‖ ^ (-(2 * (N : ℝ))) := by
  set B := Real.sqrt (Real.exp 1 / 4 * (2 * (N : ℝ) + 1 - a + 3 / 2))
  refine ⟨max 1 (|(ascPochhammer ℝ (2 * N)).eval (1 - a)| * B),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0; · subst hz0; simp only [auxFRemainder_zero_right, norm_zero]; positivity
  have h := norm_terminant_mul_le_re_nonneg N (2 * N) (a := a) (by push_cast; linarith) hz
  rw [show ((2 * N : ℕ) : ℂ) + 1 - (a : ℂ) = 2 * (N : ℂ) + 1 - (a : ℂ) by push_cast; ring,
    ← auxFRemainder_eq_terminant, show ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) by push_cast; rfl] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (norm_nonneg z) _))

/-- Uniform closed-right-half-plane decay bound `‖R_N^{(M)}(a, z)‖ ≤ C * ‖z‖^{-(2N+1)}` on
`0 ≤ z.re` for `a < N + 1`. -/
theorem modulusSqRemainder_bound_re_nonneg (N : ℕ) {a : ℝ} (ha : a < (N : ℝ) + 1) :
    ∃ C > 0, ∀ z : ℂ, 0 ≤ z.re →
      ‖modulusSqRemainder N (a : ℂ) z‖ ≤ C * ‖z‖ ^ (-(2 * (N : ℝ) + 1)) := by
  set p : ℝ := 2 * (N : ℝ) + 2 - a; set B := Real.sqrt (Real.exp 1 / 4 * (p + 3 / 2))
  refine ⟨max 1 (|(ascPochhammer ℝ (2 * N + 1)).eval (1 - a)| / ((N : ℝ) + 1 - a) * B),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; simp only [modulusSqRemainder_zero_right, norm_zero]; positivity
  have hsup : (⨆ r : Set.Ici (1 : ℝ),
        ‖basicTerminant (2 * (N : ℂ) + 2 - (a : ℂ)) (z * (r.1 : ℂ))‖) ≤ B := ciSup_le fun r ↦ by
    rw [show 2 * (N : ℂ) + 2 - (a : ℂ) = (p : ℂ) by push_cast [p]; ring]
    exact norm_basicTerminant_le_of_re_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonneg hz (zero_le_one.trans r.2))
  have hbd := norm_modulusSqRemainder_le N (a := (a : ℂ)) (by simpa using ha)
    (Complex.mem_slitPlane_iff.2 (hz.eq_or_lt.symm.imp id fun hre0 him0 ↦
      hz0 (Complex.ext hre0.symm him0)))
  rw [Complex.ofReal_re, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← ofReal_ascPochhammer_eval, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv (a :=
      |(ascPochhammer ℝ (2 * N + 1)).eval (1 - a)| / ((N : ℝ) + 1 - a)),
    ← Real.rpow_natCast ‖z‖ (2 * N + 1), ← Real.rpow_neg (norm_nonneg z)] at hbd
  refine hbd.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (norm_nonneg z) _)))
  push_cast; rw [mul_right_comm]; gcongr

/-- Uniform large-norm lower bound on `‖modulusSq (a : ℂ) z‖` for `a < 1` and `0 ≤ z.re`:
`∃ R₀ > 0, ∀ z, 0 ≤ z.re → R₀ ≤ ‖z‖ → (1 / 2) * ‖z‖ ^ (2 * a - 2) ≤ ‖modulusSq (a : ℂ) z‖`. -/
theorem modulusSq_large_norm_lower {a : ℝ} (ha : a < 1) :
    ∃ R₀ > 0, ∀ z : ℂ, 0 ≤ z.re → R₀ ≤ ‖z‖ →
      (1 / 2 : ℝ) * ‖z‖ ^ (2 * a - 2) ≤ ‖modulusSq (a : ℂ) z‖ := by
  obtain ⟨C, hC_pos, hC⟩ := modulusSqRemainder_bound_re_nonneg 1 (a := a) (by linarith)
  refine ⟨max 1 (Real.sqrt (2 * C)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun z hz_re hz_norm ↦ ?_⟩
  have hz0 : z ≠ 0 := fun h0 ↦ by
    have := (le_max_left _ _).trans hz_norm; rw [h0, norm_zero] at this; linarith
  have hnorm_z : 0 < ‖z‖ := norm_pos_iff.mpr hz0; have htrunc := modulusSq_eq_trunc 1 (a : ℂ) hz0
  simp only [Finset.sum_range_one, pow_zero, one_mul, modulusSqCoeff_zero, Nat.mul_zero, zero_add,
    pow_one, one_div] at htrunc
  have hR1 : ‖modulusSqRemainder 1 (a : ℂ) z‖ ≤ (1 / 2 : ℝ) * ‖z‖⁻¹ := by
    have hsq : 2 * C ≤ ‖z‖ ^ 2 := (Real.sq_sqrt (by positivity : 0 ≤ 2 * C)).symm ▸
      pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hz_norm) 2
    refine (hC z hz_re).trans ((le_of_eq (by
      rw [show -(2 * ((1 : ℕ) : ℝ) + 1) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnorm_z.le,
        Real.rpow_natCast, show ‖z‖ ^ 3 = ‖z‖ * ‖z‖ ^ 2 by ring, mul_inv])).trans ?_)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq)
      (by positivity)) hC_pos.le).trans_eq (by field_simp [hC_pos.ne'])
  have htri := norm_sub_norm_le z⁻¹ (-modulusSqRemainder 1 (a : ℂ) z)
  rw [sub_neg_eq_add, norm_neg, norm_inv] at htri
  rw [htrunc, norm_mul, show 2 * (a : ℂ) - 1 = ((2 * a - 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_of_ne_zero hz0, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Real.exp_zero, div_one]; refine (mul_le_mul_of_nonneg_left
    (by linarith : (1 / 2 : ℝ) * ‖z‖⁻¹ ≤ ‖z⁻¹ + modulusSqRemainder 1 (a : ℂ) z‖)
    (Real.rpow_nonneg hnorm_z.le _)).trans_eq' ?_
  rw [← Real.rpow_neg_one ‖z‖, mul_left_comm, ← Real.rpow_add hnorm_z, one_div]; congr 2; ring

end Theorem11

/-! ### 5. Section 5 real zeros for ALL `a : ℝ` & `a = 3` non-injectivity witness -/

section Section5Zeros

private lemma tendsto_const_div_ofReal_pow (c : ℂ) {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun x : ℝ ↦ c / (x : ℂ) ^ d) atTop (𝓝 0) :=
  squeeze_zero_norm' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le, div_eq_mul_inv,
      ← inv_pow])
    (by simpa only [zero_pow hd, mul_zero] using (tendsto_inv_atTop_zero.pow d).const_mul ‖c‖)

private lemma choose_floor_nat (a : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ a < 2 * (N : ℝ) + 1 :=
  ⟨Nat.floor (max a 0) + 1, Nat.succ_le_succ (Nat.zero_le _), by
    have := (le_max_left a 0).trans_lt (Nat.lt_floor_add_one (max a 0))
    have : (0 : ℝ) ≤ Nat.floor (max a 0) := Nat.cast_nonneg _; push_cast; linarith⟩

/-- For every `a : ℝ`, `x^{1-a} * f(a, x) → 1` as `x → +∞` (`paper.tex:570-573`). -/
theorem tendsto_cpow_mul_genTrigAuxF_atTop (a : ℝ) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (1 - (a : ℂ)) * Complex.genTrigAuxF (a : ℂ) (x : ℂ))
      atTop (𝓝 1) := by
  obtain ⟨N, hN1, ha⟩ := choose_floor_nat a
  obtain ⟨C, _, hC⟩ := auxFRemainder_bound_re_nonneg N ha
  have hR : Tendsto (fun x : ℝ ↦ auxFRemainder N (a : ℂ) (x : ℂ)) atTop (𝓝 0) :=
    squeeze_zero_norm' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ by
      simpa only [Complex.norm_real, Real.norm_of_nonneg hx.le] using hC (x : ℂ) hx.le)
      (by simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 2 * (N : ℝ))).const_mul C)
  have htail := tendsto_finsetSum (Finset.Ico 1 N) fun n hn ↦
    tendsto_const_div_ofReal_pow ((-1 : ℂ) ^ n * (ascPochhammer ℂ (2 * n)).eval (1 - (a : ℂ)))
      (d := 2 * n) (by have := (Finset.mem_Ico.mp hn).1; omega)
  have hsum : Tendsto (fun x : ℝ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n *
      (ascPochhammer ℂ (2 * n)).eval (1 - (a : ℂ)) / (x : ℂ) ^ (2 * n)) atTop (𝓝 1) := by
    simpa only [Finset.sum_const_zero, add_zero] using
      ((tendsto_const_nhds (x := (1 : ℂ))).add htail).congr fun x ↦ by
        rw [← Finset.sum_range_add_sum_Ico _ hN1, Finset.sum_range_one]; simp
  have htot := hsum.add hR; rw [add_zero] at htot
  refine htot.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x (hx : 0 < x) ↦ ?_)
  rw [auxFRemainder_of_ne_zero N (a : ℂ) (Complex.ofReal_ne_zero.mpr hx.ne')]; ring

/-- For every `a : ℝ`, `x^{1-a} * g(a, x) → 0` as `x → +∞` (`paper.tex:570-573`). -/
theorem tendsto_cpow_mul_genTrigAuxG_atTop (a : ℝ) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (1 - (a : ℂ)) * Complex.genTrigAuxG (a : ℂ) (x : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨N, _, ha⟩ := choose_floor_nat a
  set C := |(ascPochhammer ℝ (2 * N + 1)).eval (1 - a)| *
    Real.sqrt (Real.exp 1 / 4 * (2 * (N : ℝ) + 1 + 1 - a + 3 / 2))
  have hbd : ∀ᶠ x : ℝ in atTop,
      ‖auxGRemainder N (a : ℂ) (x : ℂ)‖ ≤ C * x ^ (-(2 * (N : ℝ) + 1)) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      have h := norm_terminant_mul_le_re_nonneg N (2 * N + 1) (a := a) (by push_cast; linarith)
        (z := (x : ℂ)) (by simpa using hx.le)
      push_cast at h
      rwa [show 2 * (N : ℂ) + 1 + 1 - (a : ℂ) = 2 * (N : ℂ) + 2 - (a : ℂ) by ring,
        ← auxGRemainder_eq_terminant, Complex.norm_real, Real.norm_of_nonneg hx.le] at h
  have hR : Tendsto (fun x : ℝ ↦ auxGRemainder N (a : ℂ) (x : ℂ)) atTop (𝓝 0) :=
    squeeze_zero_norm' hbd (by simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * (N : ℝ) + 1)).const_mul C)
  have hsum : Tendsto (fun x : ℝ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n *
      (ascPochhammer ℂ (2 * n + 1)).eval (1 - (a : ℂ)) / (x : ℂ) ^ (2 * n + 1)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range N) fun n _ ↦
      tendsto_const_div_ofReal_pow _ (Nat.succ_ne_zero _)
  have htot := hsum.add hR; rw [add_zero] at htot
  refine htot.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x (hx : 0 < x) ↦ ?_)
  rw [auxGRemainder_of_ne_zero N (a : ℂ) (Complex.ofReal_ne_zero.mpr hx.ne')]; ring

/-- Section 5 (`paper.tex:570-574`): for ALL real `a, α, R : ℝ`, `ti (a : ℂ) (x : ℂ) α = 0` has a
positive real solution `x > R`. -/
theorem exists_pos_zero_ti_gt (a α R : ℝ) :
    ∃ x > R, 0 < x ∧ ti (a : ℂ) (x : ℂ) α = 0 := by
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp ((Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_cpow_mul_genTrigAuxF_atTop a)).eventually (lt_mem_nhds one_pos))
  obtain ⟨k, hk⟩ := exists_int_gt ((max (max R 1) X₁ - Real.pi * α - Real.pi / 2) / (2 * Real.pi))
  let x₁ : ℝ := Real.pi * α + 2 * Real.pi * (k : ℝ) + Real.pi / 2; let x₂ : ℝ := x₁ + Real.pi
  have hx₁_gt : max (max R 1) X₁ < x₁ := by
    have := (div_lt_iff₀ Real.two_pi_pos).mp hk; dsimp only [x₁]; linarith
  have hx₁_pos : 0 < x₁ :=
    lt_of_lt_of_le (by linarith [le_max_right R 1, le_max_left (max R 1) X₁]) hx₁_gt.le
  have hsign {x : ℝ} (hxX : X₁ ≤ x) (hx : 0 < x) {s : ℝ} (hs0 : s ≠ 0)
      (hsin : Real.sin (x - Real.pi * α) = s) (hcos : Real.cos (x - Real.pi * α) = 0) :
      s * (ti (a : ℂ) (x : ℂ) α).re < 0 := by
    have h := congrArg Complex.re (congrArg ((x : ℂ) ^ (1 - (a : ℂ)) * ·)
      (ti_eq_neg_genTrigAuxF_mul_sin_add_genTrigAuxG_mul_cos a
        (Complex.ofReal_ne_zero.mpr hx.ne') α))
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      hsin, hcos, Complex.ofReal_zero, mul_zero, add_zero, neg_mul, mul_neg,
      mul_comm (Complex.genTrigAuxF (a : ℂ) (x : ℂ)) (s : ℂ), ← mul_assoc,
      mul_comm ((x : ℂ) ^ (1 - (a : ℂ))) (s : ℂ), mul_assoc, Complex.neg_re,
      Complex.re_ofReal_mul] at h
    conv_lhs at h => rw [show (x : ℂ) ^ (1 - (a : ℂ)) = ((x ^ (1 - a) : ℝ) : ℂ) by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx.le],
      Complex.re_ofReal_mul]
    have hf0 : 0 < ((x : ℂ) ^ (1 - (a : ℂ)) * Complex.genTrigAuxF (a : ℂ) (x : ℂ)).re :=
      hX₁ x hxX
    nlinarith [Real.rpow_pos_of_pos hx (1 - a), mul_self_pos.mpr hs0,
      show x ^ (1 - a) * (s * (ti (a : ℂ) (x : ℂ) α).re) = -((s * s) *
        ((x : ℂ) ^ (1 - (a : ℂ)) * Complex.genTrigAuxF (a : ℂ) (x : ℂ)).re) by
          linear_combination s * h]
  have ha1 : x₁ - Real.pi * α = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
    dsimp only [x₁]; ring
  have ha2 : x₂ - Real.pi * α = (Real.pi / 2 + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
    dsimp only [x₂, x₁]; ring
  have hx₁₂ : x₁ ≤ x₂ := by dsimp only [x₂]; linarith [Real.pi_pos]
  have hti_x₁ : (ti (a : ℂ) (x₁ : ℂ) α).re < 0 := by
    linarith [hsign ((le_max_right (max R 1) X₁).trans hx₁_gt.le) hx₁_pos one_ne_zero
      (by rw [ha1, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two])
      (by rw [ha1, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two])]
  have hti_x₂ : 0 < (ti (a : ℂ) (x₂ : ℂ) α).re := by
    linarith [hsign ((le_max_right (max R 1) X₁).trans (hx₁_gt.le.trans hx₁₂))
      (hx₁_pos.trans_le hx₁₂) (neg_ne_zero.mpr one_ne_zero)
      (by rw [ha2, Real.sin_add_int_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two])
      (by rw [ha2, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero])]
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hx₁₂
    (Complex.continuous_re.comp_continuousOn ((differentiableOn_ti_slitPlane (a : ℂ)
      α).continuousOn.comp Complex.continuous_ofReal.continuousOn fun _ hx ↦
        Complex.ofReal_mem_slitPlane.2 (lt_of_lt_of_le hx₁_pos (mem_Icc.mp hx).1)))
    ⟨hti_x₁.le, hti_x₂.le⟩
  exact ⟨x, lt_of_le_of_lt ((le_max_left R 1).trans (le_max_left _ _)) (hx₁_gt.trans_le hx_mem.1),
    lt_of_lt_of_le hx₁_pos hx_mem.1,
    Complex.ext (by simpa using hx_eq) (ti_im_eq_zero a (lt_of_lt_of_le hx₁_pos hx_mem.1).le α)⟩

/-- Section 5 (`paper.tex:570-574`): for ALL real `a, α : ℝ`, `ti (a : ℂ) (x : ℂ) α` has
infinitely many positive real zeros. -/
theorem infinite_pos_zeros_ti (a α : ℝ) :
    {x : ℝ | 0 < x ∧ ti (a : ℂ) (x : ℂ) α = 0}.Infinite :=
  Set.infinite_of_not_bddAbove fun ⟨R, hR⟩ ↦
    let ⟨_, hx_gt, hx_pos, hx_zero⟩ := exists_pos_zero_ti_gt a α R
    absurd (hR ⟨hx_pos, hx_zero⟩) (not_le.mpr hx_gt)

private lemma genTrigAuxFSheet_two {z : ℂ} (hz : z ≠ 0) :
    Complex.genTrigAuxFSheet 2 (Complex.log z) = z := by
  have h := Complex.genTrigAuxFSheet_add_one 1 (Complex.log z)
  rwa [show (1 : ℂ) + 1 = 2 by norm_num, Complex.genTrigAuxGSheet_one_left, mul_zero, zero_add,
    one_mul, Complex.exp_log hz] at h

/-- Section 5 `a = 3` witness (`paper.tex:574-575`): `f(3, x) = x^2 - 2` for `x ≠ 0`. -/
theorem genTrigAuxF_three_left {x : ℝ} (hx : x ≠ 0) :
    Complex.genTrigAuxF 3 (x : ℂ) = ((x ^ 2 - 2 : ℝ) : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hg2 := Complex.genTrigAuxGSheet_add_one 1 (Complex.log (x : ℂ))
  have hf3 := Complex.genTrigAuxFSheet_add_one 2 (Complex.log (x : ℂ))
  rw [show (1 : ℂ) + 1 = 2 by norm_num, Complex.genTrigAuxFSheet_one_left, mul_one] at hg2
  rw [show (2 : ℂ) + 1 = 3 by norm_num, hg2, show Complex.exp (2 * Complex.log (x : ℂ)) =
    (x : ℂ) ^ 2 by rw [two_mul, Complex.exp_add, Complex.exp_log hx0, sq] ] at hf3
  rw [Complex.genTrigAuxF_of_ne_zero 3 hx0, hf3]; push_cast; ring

/-- Section 5 `a = 3` witness (`paper.tex:574-575`): `g(3, x) = -2x` for `x ≠ 0`. -/
theorem genTrigAuxG_three_left {x : ℝ} (hx : x ≠ 0) :
    Complex.genTrigAuxG 3 (x : ℂ) = ((-2 * x : ℝ) : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hg3 := Complex.genTrigAuxGSheet_add_one 2 (Complex.log (x : ℂ))
  rw [show (2 : ℂ) + 1 = 3 by norm_num, genTrigAuxFSheet_two hx0] at hg3
  rw [Complex.genTrigAuxG_of_ne_zero 3 hx0, hg3]; push_cast; ring

/-- Section 5 `a = 3` witness (`paper.tex:574-575`): `M^2(3, x) = x^4 + 4` for `x ≠ 0`. -/
theorem modulusSq_three_left {x : ℝ} (hx : x ≠ 0) :
    modulusSq 3 (x : ℂ) = ((x ^ 4 + 4 : ℝ) : ℂ) := by
  rw [modulusSq_eq_genTrigAuxF_sq_add_genTrigAuxG_sq, genTrigAuxF_three_left hx,
    genTrigAuxG_three_left hx]; push_cast; ring

/-- Section 5 `a = 3` witness (`paper.tex:574-575`): `M(3, x) > 0` for all `x ≠ 0`. -/
theorem modulus_three_pos {x : ℝ} (hx : x ≠ 0) : 0 < modulus 3 x := by
  rw [modulus_def, show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num, modulusSq_three_left hx,
    Complex.ofReal_re]; exact Real.sqrt_pos.mpr (by positivity)

private noncomputable def phaseAtThree (x : ℝ) : ℝ :=
  x + Real.pi - Real.arctan ((x ^ 2 - 2) / (2 * x))

private lemma phaseAtThree_continuousOn : ContinuousOn phaseAtThree (Ioi 0) :=
  (continuousOn_id.add continuousOn_const).sub (Real.continuous_arctan.comp_continuousOn
    (((continuousOn_pow 2).sub continuousOn_const).div (continuousOn_const.mul continuousOn_id)
      fun _ hx ↦ mul_ne_zero two_ne_zero (mem_Ioi.mp hx).ne'))

private lemma phaseAtThree_modulus_identity {x : ℝ} (hx : 0 < x) :
    (modulus 3 x : ℂ) * Complex.exp (Complex.I * (phaseAtThree x : ℂ)) =
      Complex.exp (Real.pi / 2 * Complex.I * 3) *
        Complex.upperGamma 3 ((x : ℂ) * Complex.exp (-(Real.pi / 2 * Complex.I))) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hden : 0 < Real.sqrt (x ^ 4 + 4) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : Real.sqrt (1 + ((x ^ 2 - 2) / (2 * x)) ^ 2) = Real.sqrt (x ^ 4 + 4) / (2 * x) := by
    rw [show 1 + ((x ^ 2 - 2) / (2 * x)) ^ 2 = (x ^ 4 + 4) / (2 * x) ^ 2 by
        field_simp [hx.ne']; ring, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have htheta : (Real.sqrt (x ^ 4 + 4) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi - Real.arctan ((x ^ 2 - 2) / (2 * x)) : ℝ) : ℂ)) =
      ((-2 * x : ℝ) : ℂ) + Complex.I * ((x ^ 2 - 2 : ℝ) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_arctan, Real.sin_arctan, hsqrt, one_div_div,
      show (x ^ 2 - 2) / (2 * x) / (Real.sqrt (x ^ 4 + 4) / (2 * x)) =
          (x ^ 2 - 2) / Real.sqrt (x ^ 4 + 4) by field_simp [hx.ne', hden.ne'],
      mul_add, ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, mul_neg,
      mul_div_cancel₀ _ hden.ne', mul_div_cancel₀ _ hden.ne']; push_cast; ring
  have hgs := congrArg (Complex.exp ((x : ℂ) * Complex.I) * ·)
    (Complex.genTrigAuxGSheet_add_I_mul_genTrigAuxFSheet 3 (Real.log x : ℂ))
  rw [Complex.ofReal_log hx.le, ← Complex.genTrigAuxG_of_ne_zero 3 hx0,
    ← Complex.genTrigAuxF_of_ne_zero 3 hx0, ← Complex.ofReal_log hx.le, ← Complex.ofReal_exp,
    Real.exp_log hx, ← mul_assoc, ← Complex.exp_add, show (x : ℂ) * Complex.I +
      (Real.pi / 2 * Complex.I * 3 - (x : ℂ) * Complex.I) = Real.pi / 2 * Complex.I * 3 by ring]
    at hgs
  rw [modulus_def, show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num, modulusSq_three_left hx.ne',
    Complex.ofReal_re, show Complex.I * (phaseAtThree x : ℂ) = (x : ℂ) * Complex.I +
      Complex.I * ((Real.pi - Real.arctan ((x ^ 2 - 2) / (2 * x)) : ℝ) : ℂ) by
      push_cast [phaseAtThree]; ring, Complex.exp_add, mul_left_comm, htheta,
    ← genTrigAuxG_three_left hx.ne', ← genTrigAuxF_three_left hx.ne', hgs,
    Complex.upperGamma_of_ne_zero _ (mul_ne_zero hx0 (Complex.exp_ne_zero _)),
    show (x : ℂ) * Complex.exp (-(Real.pi / 2 * Complex.I)) =
        Complex.exp ((Real.log x : ℂ) - Real.pi / 2 * Complex.I) by
      rw [sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx],
    Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]

private lemma not_injOn_phaseAtThree : ¬ Set.InjOn phaseAtThree (Ioi 0) := by
  let s := Real.sqrt 2; have hs_pos : 0 < s := Real.sqrt_pos.mpr two_pos
  have hval_s : phaseAtThree s = s + Real.pi := by
    dsimp only [phaseAtThree]; rw [Real.sq_sqrt zero_le_two]; simp
  have hs_lt_pi2 : s < Real.pi / 2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2) |>.mpr
    (by norm_num)).trans (by linarith [Real.pi_gt_three])
  let m := (phaseAtThree s + 3 * Real.pi / 2) / 2
  have hm : phaseAtThree s < m ∧ m < 3 * Real.pi / 2 := by
    dsimp only [m]; exact ⟨by linarith, by linarith⟩
  have hlim0 : Tendsto phaseAtThree (𝓝[>] 0) (𝓝 (3 * Real.pi / 2)) := by
    have h1 : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuousAt_id (x := (0 : ℝ))).div_const 2).tendsto.mono_left
        nhdsWithin_le_nhds
    have harg : Tendsto (fun x : ℝ ↦ (x ^ 2 - 2) / (2 * x)) (𝓝[>] 0) atBot :=
      (h1.add_atBot (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)).congr'
        (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ by
          dsimp [Function.comp_def]; field_simp [hx.ne']; ring)
    change Tendsto (fun x : ℝ ↦ x + Real.pi - Real.arctan ((x ^ 2 - 2) / (2 * x))) (𝓝[>] 0)
      (𝓝 (3 * Real.pi / 2))
    simpa [show Real.pi + Real.pi / 2 = 3 * Real.pi / 2 by ring] using
      (((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).add
        (tendsto_const_nhds (x := Real.pi))).sub
        ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp harg)
  obtain ⟨x₁, hx₁_gt, hx₁_lt⟩ :=
    ((hlim0.eventually (lt_mem_nhds hm.2)).and (Ioo_mem_nhdsGT hs_pos)).exists
  let x₂ := max (s + 1) m; have hx₂_gt : m < phaseAtThree x₂ := by
    have := Real.arctan_lt_pi_div_two ((x₂ ^ 2 - 2) / (2 * x₂))
    have := le_max_right (s + 1) m; dsimp only [phaseAtThree]; linarith [Real.pi_pos]
  obtain ⟨y₁, hy₁_mem, hy₁_eq⟩ := intermediate_value_Icc' hx₁_lt.2.le
    (phaseAtThree_continuousOn.mono fun _ hu ↦ lt_of_lt_of_le hx₁_lt.1 hu.1) ⟨hm.1.le, hx₁_gt.le⟩
  obtain ⟨y₂, hy₂_mem, hy₂_eq⟩ := intermediate_value_Icc
    (lt_of_lt_of_le (by linarith) (le_max_left _ _)).le
    (phaseAtThree_continuousOn.mono fun _ hu ↦ lt_of_lt_of_le hs_pos hu.1) ⟨hm.1.le, hx₂_gt.le⟩
  intro hinj
  have hy1 : y₁ < s := lt_of_le_of_ne hy₁_mem.2 fun h ↦ by rw [h] at hy₁_eq; linarith [hm.1]
  have hy2 : s < y₂ := lt_of_le_of_ne hy₂_mem.1 fun h ↦ by rw [← h] at hy₂_eq; linarith [hm.1]
  exact (hy1.trans hy2).ne (hinj (lt_of_lt_of_le hx₁_lt.1 hy₁_mem.1) (hs_pos.trans hy2)
    (hy₁_eq.trans hy₂_eq.symm))

/-- Section 5 `a = 3` witness (`paper.tex:574-575`): there exists a continuous real phase `ψ`
on `(0, ∞)` satisfying `M(3, x) e^{i ψ(x)} = e^{3πi/2} Γ(3, x e^{-πi/2})` which is not
injective on `(0, ∞)`. -/
theorem exists_phaseAtThree_not_injOn :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Ioi 0) ∧
      (∀ x ∈ Ioi (0 : ℝ),
        (modulus 3 x : ℂ) * Complex.exp (Complex.I * (ψ x : ℂ)) =
          Complex.exp (Real.pi / 2 * Complex.I * 3) *
            Complex.upperGamma 3 ((x : ℂ) * Complex.exp (-(Real.pi / 2 * Complex.I)))) ∧
      ¬ Set.InjOn ψ (Ioi 0) :=
  ⟨phaseAtThree, phaseAtThree_continuousOn, fun _ hx ↦ phaseAtThree_modulus_identity hx,
    not_injOn_phaseAtThree⟩

/-- Section 5 `a = 3` witness (`paper.tex:574-575`): EVERY continuous real phase `ψ : ℝ → ℝ`
on `(0, ∞)` satisfying `M(3, x) e^{i ψ(x)} = e^{3πi/2} Γ(3, x e^{-πi/2})` fails to be
injective on `(0, ∞)`. -/
theorem not_injOn_any_continuous_phase_three {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Ioi 0))
    (heq : ∀ x ∈ Ioi (0 : ℝ),
      (modulus 3 x : ℂ) * Complex.exp (Complex.I * (ψ x : ℂ)) =
        Complex.exp (Real.pi / 2 * Complex.I * 3) *
          Complex.upperGamma 3 ((x : ℂ) * Complex.exp (-(Real.pi / 2 * Complex.I)))) :
    ¬ Set.InjOn ψ (Ioi 0) := by
  let d : ℝ → ℝ := fun x ↦ (ψ x - phaseAtThree x) / (2 * Real.pi)
  have hd_cont := (hcont.sub phaseAtThree_continuousOn).div_const (2 * Real.pi)
  have hd_int : ∀ x ∈ Ioi (0 : ℝ), ∃ k : ℤ, d x = (k : ℝ) := fun x hx ↦ by
    have hexp := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (modulus_three_pos hx.ne').ne')
      ((heq x hx).trans (phaseAtThree_modulus_identity hx).symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (by
      rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)] :
      Complex.exp (Complex.I * ((ψ x - phaseAtThree x : ℝ) : ℂ)) = 1)
    have him : ψ x - phaseAtThree x = k * (2 * Real.pi) := by
      simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im hk
    exact ⟨k, by dsimp only [d]; rw [him]; field_simp [Real.pi_ne_zero]⟩
  obtain ⟨k₀, hk₀⟩ := hd_int 1 zero_lt_one
  have hd_const : ∀ x ∈ Ioi (0 : ℝ), d x = (k₀ : ℝ) := fun x hx ↦ by
    by_contra hne; obtain ⟨k₁, hk₁⟩ := hd_int x hx
    have hk_ne : k₁ ≠ k₀ := fun h ↦ hne (hk₁.trans (congrArg ((↑) : ℤ → ℝ) h))
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) + 1 / 2 ∈ [[d 1, d x]] := by
      rw [hk₀, hk₁]; rcases lt_or_gt_of_ne hk_ne with h | h
      · exact ⟨k₁, Set.mem_uIcc.mpr (Or.inr ⟨by linarith,
          by linarith [(by exact_mod_cast h : (k₁ : ℝ) + 1 ≤ k₀)]⟩)⟩
      · exact ⟨k₀, Set.mem_uIcc.mpr (Or.inl ⟨by linarith,
          by linarith [(by exact_mod_cast h : (k₀ : ℝ) + 1 ≤ k₁)]⟩)⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_uIcc
      (hd_cont.mono fun _ hz ↦ (lt_min zero_lt_one hx).trans_le hz.1) hm
    obtain ⟨k₂, hk₂⟩ := hd_int y ((lt_min zero_lt_one hx).trans_le hy_mem.1)
    exact absurd (Int.cast_injective (α := ℝ) (by push_cast; linarith [hy_eq.symm.trans hk₂] :
      ((2 * m + 1 : ℤ) : ℝ) = ((2 * k₂ : ℤ) : ℝ))) (by omega)
  intro hinj; apply not_injOn_phaseAtThree; intro x₁ hx₁ x₂ hx₂ hphase; apply hinj hx₁ hx₂
  linarith [(div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp (hd_const x₁ hx₁),
    (div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp (hd_const x₂ hx₂)]

end Section5Zeros

end Papers.arxiv_2412_19174
