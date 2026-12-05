module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington, "Phase
   retrieval on circles and lines", arXiv:2403.16255, https://arxiv.org/abs/2403.16255, DOI:
   https://doi.org/10.4153/s0008439524000304. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2403_16255.NevanlinnaAndBlaschke

import PaperLib.Analysis.Complex.DiskSpace.HardyCompositionBounds
import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
import PaperLib.Dynamics.Ergodic.ConservativeRecurrence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2403_16255.MobiusAutomorphisms

/-!
# Counterexample Witnesses for Statement Discrepancies (`arxiv-2403.16255`)

Compiling Lean 4 counterexample witnesses on genuine complex-analytic carriers for the three
compiled statement discrepancies in I. Chalendar and J. R. Partington, *Phase retrieval on circles
and lines* (`arXiv:2403.16255`, `phase_mar27.tex`), proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2403.16255».lemma24CounterexampleFn`,
  `Papers.«arxiv-2403.16255».lemma24CounterexampleFn_def`,
  `Papers.«arxiv-2403.16255».lemma24CounterexampleFn_apply`,
  `Papers.«arxiv-2403.16255».lemma24_printed_statement_counterexample`:
  refutation of the printed sign `-i * θ` in the iterated-derivative conclusion for real values
  along a ray `a_n * exp (i * θ)`.
* `Papers.«arxiv-2403.16255».stripPrintedFn`,
  `Papers.«arxiv-2403.16255».stripPrintedFn_def`,
  `Papers.«arxiv-2403.16255».stripPrintedFn_apply`,
  `Papers.«arxiv-2403.16255».strip_printed_domain_counterexample`,
  `Papers.«arxiv-2403.16255».norm_stripPrintedFn_one_sixth_I_sq`,
  `Papers.«arxiv-2403.16255».strip_printed_formula_counterexample`:
  witnesses showing that `(i - exp (π * s)) / (i + exp (π * s))` does not map the printed vertical
  strip `{s : ℂ | 0 < s.re ∧ s.re < 1}` into `Metric.ball (0 : ℂ) 1` and is not unimodular on the
  imaginary axis `s.re = 0`.
* `Papers.«arxiv-2403.16255».tangent_circle_seq_boundary_counterexample`:
  for every `r ∈ (0, 1)`, explicit inner functions `f, g` in the Nevanlinna class with equal
  boundary modulus almost everywhere on the unit circle and equal modulus along an injective
  sequence `u` in `Metric.sphere (r : ℂ) (1 - r) \ {1}` converging to the boundary tangency point
  `1` that are not unimodular scalar multiples on `Metric.ball (0 : ℂ) 1`.

## Source correspondence

* `phase_mar27.tex`, Subsection 2.1, Lemma 2.4 (`\label{lem:little}`,
  ll. 274–279): `lemma24CounterexampleFn` and `lemma24_printed_statement_counterexample`.
* `phase_mar27.tex`, Subsection 2.3 (ll. 498–515): `stripPrintedFn`,
  `strip_printed_domain_counterexample`, `norm_stripPrintedFn_one_sixth_I_sq`, and
  `strip_printed_formula_counterexample`.
* `phase_mar27.tex`, Subsection 2.3, Remark 2.15 after
  Corollary 2.14 (`\label{cor:fin}`, ll. 584–587): `tangent_circle_seq_boundary_counterexample`.
-/

public section

namespace Papers.arxiv_2403_16255

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate

/-! ### Ray-derivative sign counterexample -/

/-- The entire function `z ↦ z * exp (-i * π / 4)`, serving as a witness showing that
real-valuedness along the ray `a_n * exp (i * θ)` at `θ = π / 4` implies real Taylor
coefficients for `z ↦ h (z * exp (i * θ))` rather than `z ↦ h (z * exp (-i * θ))`. -/
noncomputable def lemma24CounterexampleFn (z : ℂ) : ℂ :=
  z * Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I)

/-- Definitional equation for `lemma24CounterexampleFn`. -/
theorem lemma24CounterexampleFn_def :
    lemma24CounterexampleFn = fun z ↦ z * Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  ext z
  rfl

/-- Evaluation of `lemma24CounterexampleFn` at a complex point `z`. -/
@[simp, grind =]
theorem lemma24CounterexampleFn_apply (z : ℂ) :
    lemma24CounterexampleFn z = z * Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- Taking `h := lemma24CounterexampleFn`, `θ = π / 4`, and `a n = 1 / (n + 1)` yields an entire
function with `h (a n * exp (i * θ)) ∈ ℝ` for all `n`, whereas the first derivative at `0` of
`z ↦ h (z * exp (-i * θ))` has imaginary part `-1 ≠ 0`. -/
theorem lemma24_printed_statement_counterexample :
    ∃ (h : ℂ → ℂ) (θ : ℝ) (a : ℕ → ℝ),
      AnalyticOnNhd ℂ h Set.univ ∧
      θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
      (∀ n : ℕ, a n ≠ 0) ∧
      Filter.Tendsto a Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, (h ((a n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im = 0) ∧
      ¬ (∀ k : ℕ,
          (iteratedDeriv k (fun z ↦ h (z * Complex.exp (-(θ : ℂ) * Complex.I))) 0).im = 0) := by
  refine ⟨lemma24CounterexampleFn, Real.pi / 4, fun n : ℕ ↦ 1 / ((n : ℝ) + 1),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact analyticOnNhd_id.mul analyticOnNhd_const
  · refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · intro n
    positivity
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n
    have hmul :
        ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
        ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
      rw [mul_assoc, ← Complex.exp_add]
      have hexp :
          ((Real.pi / 4 : ℝ) : ℂ) * Complex.I + -((Real.pi / 4 : ℝ) : ℂ) * Complex.I = 0 := by
        ring
      rw [hexp, Complex.exp_zero, mul_one]
    simp only [lemma24CounterexampleFn_apply, hmul, Complex.ofReal_im]
  · intro hall
    have h1 := hall 1
    rw [iteratedDeriv_one] at h1
    have hfn :
        (fun z : ℂ ↦
          lemma24CounterexampleFn (z * Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I))) =
        fun z : ℂ ↦ z * Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      ext z
      simp only [lemma24CounterexampleFn_apply]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hfn, deriv_mul_const_field, deriv_id'', one_mul] at h1
    rw [Complex.exp_mul_I] at h1
    simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
      Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add,
      Real.sin_neg, Real.sin_pi_div_two] at h1
    norm_num at h1

/-! ### Horizontal versus vertical strip domain counterexamples -/

/-- The rational-exponential map `s ↦ (i - exp (π * s)) / (i + exp (π * s))`, which maps the
horizontal strip `{0 < s.im < 1}` onto the open unit disc with unit modulus on `ℝ` and `i + ℝ` and
zeros `{i * (1 / 2 + 2 * n) : n ≥ 0}`, but does not map the vertical strip `{0 < s.re < 1}` into
the open unit disc. -/
noncomputable def stripPrintedFn (s : ℂ) : ℂ :=
  (Complex.I - Complex.exp ((Real.pi : ℂ) * s)) / (Complex.I + Complex.exp ((Real.pi : ℂ) * s))

/-- Definitional equation for `stripPrintedFn`. -/
theorem stripPrintedFn_def :
    stripPrintedFn = fun s ↦
      (Complex.I - Complex.exp ((Real.pi : ℂ) * s)) /
        (Complex.I + Complex.exp ((Real.pi : ℂ) * s)) := by
  ext s
  rfl

/-- Evaluation of `stripPrintedFn` at a complex point `s`. -/
@[simp, grind =]
theorem stripPrintedFn_apply (s : ℂ) :
    stripPrintedFn s =
      (Complex.I - Complex.exp ((Real.pi : ℂ) * s)) /
        (Complex.I + Complex.exp ((Real.pi : ℂ) * s)) := by
  rfl

/-- There exists a point `s₀` in the open vertical strip `{s : ℂ | 0 < s.re ∧ s.re < 1}` (namely
`s₀ = 1 / 2 - (1 / 2) * i`) whose image under `stripPrintedFn` lies outside the open unit disc
`Metric.ball (0 : ℂ) 1`. -/
theorem strip_printed_domain_counterexample :
    ∃ s₀ ∈ {s : ℂ | 0 < s.re ∧ s.re < 1}, stripPrintedFn s₀ ∉ Metric.ball (0 : ℂ) 1 := by
  let s₀ : ℂ := (1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I
  refine ⟨s₀, ?_, ?_⟩
  · dsimp [s₀]
    constructor <;> norm_num
  · have hexp :
        Complex.exp ((Real.pi : ℂ) * s₀) = -((Real.exp (Real.pi / 2) : ℂ) * Complex.I) := by
      have harg :
          (Real.pi : ℂ) * s₀ =
            ((Real.pi / 2 : ℝ) : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        dsimp [s₀]
        push_cast
        ring
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
      push_cast
      ring
    have he_gt : 1 < Real.exp (Real.pi / 2) :=
      Real.one_lt_exp_iff.mpr (div_pos Real.pi_pos zero_lt_two)
    have hval :
        stripPrintedFn s₀ =
          (((1 + Real.exp (Real.pi / 2)) / (1 - Real.exp (Real.pi / 2)) : ℝ) : ℂ) := by
      rw [stripPrintedFn_apply, hexp]
      have hnum :
          Complex.I - -((Real.exp (Real.pi / 2) : ℂ) * Complex.I) =
            ((1 + Real.exp (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hden :
          Complex.I + -((Real.exp (Real.pi / 2) : ℂ) * Complex.I) =
            ((1 - Real.exp (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hnum, hden, mul_div_mul_right _ _ Complex.I_ne_zero]
      push_cast
      rfl
    rw [mem_ball_zero_iff, hval, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by linarith), abs_of_neg (by linarith), not_lt,
      le_div_iff₀ (by linarith)]
    linarith

/-- At `s₀ = (1 / 6) * i` on the imaginary axis, `‖stripPrintedFn s₀‖ ^ 2 = 1 / 3`. -/
theorem norm_stripPrintedFn_one_sixth_I_sq :
    ‖stripPrintedFn (((1 / 6 : ℝ) : ℂ) * Complex.I)‖ ^ 2 = 1 / 3 := by
  have hexp :
      Complex.exp ((Real.pi : ℂ) * (((1 / 6 : ℝ) : ℂ) * Complex.I)) =
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    have harg :
        (Real.pi : ℂ) * (((1 / 6 : ℝ) : ℂ) * Complex.I) =
          ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
  rw [stripPrintedFn_apply, hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_div]
  have hnum :
      Complex.normSq
        (Complex.I - (((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.I_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_im, mul_zero, Complex.ofReal_im, mul_one, sub_self, add_zero, zero_sub,
      Complex.sub_im, Complex.add_im, Complex.mul_im]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hden :
      Complex.normSq
        (Complex.I + (((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)) = 3 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.I_re, Complex.ofReal_re, Complex.mul_re, Complex.I_im,
      mul_zero, Complex.ofReal_im, mul_one, sub_self, add_zero, zero_add, Complex.add_im,
      Complex.mul_im]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  rw [hnum, hden]

/-- At `s₀ = (1 / 6) * i` on the imaginary axis `s.re = 0`, `‖stripPrintedFn s₀‖ ≠ 1`, while the
zeros `(1 / 2 + 2 * n) * i` also satisfy `(((1 / 2 + 2 * n) : ℂ) * i).re = 0` and
`stripPrintedFn (((1 / 2 + 2 * n) : ℂ) * i) = 0`. -/
theorem strip_printed_formula_counterexample :
    ∃ s₀ : ℂ,
      s₀.re = 0 ∧
      ‖stripPrintedFn s₀‖ ≠ 1 ∧
      ∀ n : ℕ,
        (((1 / 2 + 2 * (n : ℝ)) : ℂ) * Complex.I).re = 0 ∧
        stripPrintedFn (((1 / 2 + 2 * (n : ℝ)) : ℂ) * Complex.I) = 0 := by
  refine ⟨((1 / 6 : ℝ) : ℂ) * Complex.I, by simp, ?_, fun n ↦ ⟨by simp, ?_⟩⟩
  · intro hnorm
    have hsq : ‖stripPrintedFn (((1 / 6 : ℝ) : ℂ) * Complex.I)‖ ^ 2 = 1 := by
      rw [hnorm, one_pow]
    linarith [norm_stripPrintedFn_one_sixth_I_sq]
  · rw [stripPrintedFn_apply]
    have hexp :
        Complex.exp ((Real.pi : ℂ) * (((1 / 2 + 2 * (n : ℝ)) : ℂ) * Complex.I)) = Complex.I := by
      have harg :
          (Real.pi : ℂ) * (((1 / 2 + 2 * (n : ℝ)) : ℂ) * Complex.I) =
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I +
              ((n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    rw [hexp, sub_self, zero_div]

/-! ### Boundary-accumulating sequence counterexample on an internally tangent circle -/

private lemma re_add_div_sub_of_sq_eq_one {σ : ℝ} (hσ : σ ^ 2 = 1) {ζ : ℂ}
    (hden : ζ - (σ : ℂ) ≠ 0) :
    ((ζ + (σ : ℂ)) / (ζ - (σ : ℂ))).re = (‖ζ‖ ^ 2 - 1) / ‖ζ - (σ : ℂ)‖ ^ 2 := by
  rw [Complex.div_re, Complex.normSq_eq_norm_sq]
  have hnum :
      (ζ + (σ : ℂ)).re * (ζ - (σ : ℂ)).re + (ζ + (σ : ℂ)).im * (ζ - (σ : ℂ)).im =
        ‖ζ‖ ^ 2 - 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.add_im, Complex.sub_im,
      Complex.ofReal_im, add_zero, sub_zero]
    linear_combination -hσ
  have hden_pos : ‖ζ - (σ : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hden)
  field_simp [hden_pos]
  linarith

private noncomputable def rhpExpModel (σ : ℝ) (z : ℂ) : ℂ :=
  let ζ : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.rightHalfPlaneCayley 0 1 z)
  Complex.exp (-(ζ + (σ : ℂ)) / (ζ - (σ : ℂ)))

private lemma isInnerFunction_rhpExpModel {σ : ℝ} (hσ : σ ^ 2 = 1) :
    Complex.IsInnerFunction (rhpExpModel σ) := by
  have hσ_norm : ‖(σ : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (sq_eq_one_iff.mp (by rwa [sq_abs])).resolve_right (by linarith [abs_nonneg σ])
  have hden_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Complex.exp ((Real.pi : ℂ) * Complex.rightHalfPlaneCayley 0 1 z) - (σ : ℂ) ≠ 0 := by
    intro z hz h0
    have heq := sub_eq_zero.mp h0
    have hn := congrArg norm heq
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hσ_norm] at hn
    have hre : 0 < (Complex.rightHalfPlaneCayley 0 1 z).re :=
      Complex.re_rightHalfPlaneCayley_gt zero_lt_one hz
    have hgt : 1 < Real.exp (Real.pi * (Complex.rightHalfPlaneCayley 0 1 z).re) :=
      Real.one_lt_exp_iff.mpr (mul_pos Real.pi_pos hre)
    linarith
  have hdiff : DifferentiableOn ℂ (rhpExpModel σ) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hcay : DifferentiableAt ℂ (Complex.rightHalfPlaneCayley 0 1) z :=
      (Complex.analyticOnNhd_rightHalfPlaneCayley 0 1 z hz).differentiableAt
    have hζ : DifferentiableAt ℂ
        (fun w ↦ Complex.exp ((Real.pi : ℂ) * Complex.rightHalfPlaneCayley 0 1 w)) z :=
      Complex.differentiable_exp.differentiableAt.comp z (hcay.const_mul (Real.pi : ℂ))
    have hrat : DifferentiableAt ℂ (fun w ↦
        -(Complex.exp ((Real.pi : ℂ) * Complex.rightHalfPlaneCayley 0 1 w) + (σ : ℂ)) /
          (Complex.exp ((Real.pi : ℂ) * Complex.rightHalfPlaneCayley 0 1 w) - (σ : ℂ))) z :=
      ((hζ.add_const (σ : ℂ)).neg).div (hζ.sub_const (σ : ℂ)) (hden_ball z hz)
    exact (Complex.differentiable_exp.differentiableAt.comp z hrat).differentiableWithinAt
  have hmaps : MapsTo (rhpExpModel σ) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff]
    dsimp [rhpExpModel]
    set ζ : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.rightHalfPlaneCayley 0 1 z)
    have hre_pos : 0 < (Complex.rightHalfPlaneCayley 0 1 z).re :=
      Complex.re_rightHalfPlaneCayley_gt zero_lt_one hz
    have hζ_gt : 1 < ‖ζ‖ := by
      dsimp [ζ]
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      exact Real.one_lt_exp_iff.mpr (mul_pos Real.pi_pos hre_pos)
    have hden : ζ - (σ : ℂ) ≠ 0 := hden_ball z hz
    rw [neg_div, Complex.norm_exp, Complex.neg_re, re_add_div_sub_of_sq_eq_one hσ hden]
    have hquot_pos : 0 < (‖ζ‖ ^ 2 - 1) / ‖ζ - (σ : ℂ)‖ ^ 2 :=
      div_pos (by nlinarith) (pow_pos (norm_pos_iff.mpr hden) 2)
    exact Real.exp_lt_one_iff.mpr (by linarith)
  let badSet : Set ℂ :=
    {(-1 : ℂ)} ∪ Set.range (fun m : ℤ ↦ Complex.rightHalfPlaneCayleyInv 0 1 ((m : ℂ) * Complex.I))
  have hbad_count : badSet.Countable :=
    (Set.countable_singleton (-1 : ℂ)).union (Set.countable_range _)
  have : NullSingletonClass Complex.unitCircleMeasure := ⟨Complex.unitCircleMeasure_singleton⟩
  have hae_not_bad : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ξ ∉ badSet :=
    compl_mem_ae_iff.mpr (hbad_count.measure_zero Complex.unitCircleMeasure)
  refine ⟨hdiff, hmaps, ?_⟩
  filter_upwards [Complex.ae_mem_unitCircleSet, hae_not_bad] with ξ hξ hnot_bad
  have h1ξ : 1 + ξ ≠ 0 := fun h0 ↦ hnot_bad (Or.inl (eq_neg_of_add_eq_zero_right h0))
  set ζξ : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.rightHalfPlaneCayley 0 1 ξ)
  have hden_ξ : ζξ - (σ : ℂ) ≠ 0 := by
    intro h0
    have heq : ζξ = (σ : ℂ) := sub_eq_zero.mp h0
    have hsq : ζξ ^ 2 = 1 := by
      rw [heq, ← Complex.ofReal_pow, hσ, Complex.ofReal_one]
    dsimp [ζξ] at hsq
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hsq
    obtain ⟨m, hm⟩ := hsq
    have hpi_ne : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hs_eq : Complex.rightHalfPlaneCayley 0 1 ξ = (m : ℂ) * Complex.I := by
      apply mul_left_cancel₀ hpi_ne
      linear_combination hm
    have hinv := congrArg (Complex.rightHalfPlaneCayleyInv 0 1) hs_eq
    rw [Complex.rightHalfPlaneCayleyInv_rightHalfPlaneCayley one_ne_zero h1ξ] at hinv
    exact hnot_bad (Or.inr ⟨m, hinv.symm⟩)
  have hcont : ContinuousAt (rhpExpModel σ) ξ := by
    have hcay : ContinuousAt (Complex.rightHalfPlaneCayley 0 1) ξ := by
      rw [Complex.rightHalfPlaneCayley_def]
      fun_prop (disch := assumption)
    have hζ : ContinuousAt
        (fun w ↦ Complex.exp ((Real.pi : ℂ) * Complex.rightHalfPlaneCayley 0 1 w)) ξ :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hcay)
    have hrat : ContinuousAt (fun w ↦
        -(Complex.exp ((Real.pi : ℂ) * Complex.rightHalfPlaneCayley 0 1 w) + (σ : ℂ)) /
          (Complex.exp ((Real.pi : ℂ) * Complex.rightHalfPlaneCayley 0 1 w) - (σ : ℂ))) ξ :=
      ((hζ.add continuousAt_const).neg).div (hζ.sub continuousAt_const) hden_ξ
    exact Complex.continuous_exp.continuousAt.comp hrat
  have hξ_norm : ‖ξ‖ = 1 := Complex.mem_unitCircleSet_iff.mp hξ
  have hw_mem : rhpExpModel σ ξ ∈ Complex.unitCircleSet := by
    rw [Complex.mem_unitCircleSet_iff]
    dsimp [rhpExpModel]
    have hre0 : (Complex.rightHalfPlaneCayley 0 1 ξ).re = 0 := by
      rw [Complex.rightHalfPlaneCayley_re h1ξ, hξ_norm]
      ring
    have hζ_norm : ‖ζξ‖ = 1 := by
      dsimp [ζξ]
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, hre0, mul_zero, Real.exp_zero]
    rw [neg_div, Complex.norm_exp, Complex.neg_re, re_add_div_sub_of_sq_eq_one hσ hden_ξ,
      hζ_norm, one_pow, sub_self, zero_div, neg_zero, Real.exp_zero]
  refine ⟨rhpExpModel σ ξ, hw_mem, hcont.tendsto.comp ?_⟩
  have hlim : Tendsto (fun r : ℝ ↦ (r : ℂ) * ξ) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℂ) * ξ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      tendsto_const_nhds
  simpa using hlim

private lemma exists_nevanlinna_ae_eq_norm_of_isInnerFunction {f g : ℂ → ℂ}
    (hf : Complex.IsInnerFunction f) (hg : Complex.IsInnerFunction g) :
    ∃ (hf_nev : IsInNevanlinnaClass f) (hg_nev : IsInNevanlinnaClass g),
      ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
        ‖hf_nev.nevanlinnaBoundaryMap θ‖ = ‖hg_nev.nevanlinnaBoundaryMap θ‖ := by
  have : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  let oneH1 : Complex.DiskHardySpace 1 := Complex.DiskHardySpace.monomial 1 0
  let idH1 : Complex.DiskHardySpace 1 := Complex.DiskHardySpace.monomial 1 1
  have hone_ne : oneH1 ≠ 0 := Complex.DiskHardySpace.monomial_zero_ne_zero 1
  have hf_eq : Set.EqOn (idH1 ∘ f) f (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    dsimp [idH1]
    rw [Complex.DiskHardySpace.monomial_apply_of_mem (p := 1) 1 (hf.mapsTo hz), pow_one]
  have hg_eq : Set.EqOn (idH1 ∘ g) g (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    dsimp [idH1]
    rw [Complex.DiskHardySpace.monomial_apply_of_mem (p := 1) 1 (hg.mapsTo hz), pow_one]
  let fH1 : Complex.DiskHardySpace 1 :=
    Complex.DiskHardySpace.mkOfDifferentiableOn (idH1 ∘ f)
      (hf.differentiableOn.congr fun z hz ↦ hf_eq hz)
      (Complex.DiskHardySpace.satisfiesHardyBound_comp idH1 hf.differentiableOn hf.mapsTo)
  let gH1 : Complex.DiskHardySpace 1 :=
    Complex.DiskHardySpace.mkOfDifferentiableOn (idH1 ∘ g)
      (hg.differentiableOn.congr fun z hz ↦ hg_eq hz)
      (Complex.DiskHardySpace.satisfiesHardyBound_comp idH1 hg.differentiableOn hg.mapsTo)
  have hf_rep : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = fH1 z / oneH1 z := fun z hz ↦ by
    dsimp [fH1, oneH1]
    rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, hf_eq hz,
      Complex.DiskHardySpace.monomial_apply_of_mem (p := 1) 0 hz, pow_zero, div_one]
  have hg_rep : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = gH1 z / oneH1 z := fun z hz ↦ by
    dsimp [gH1, oneH1]
    rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, hg_eq hz,
      Complex.DiskHardySpace.monomial_apply_of_mem (p := 1) 0 hz, pow_zero, div_one]
  let hf_nev : IsInNevanlinnaClass f :=
    ⟨hf.differentiableOn.analyticOnNhd Metric.isOpen_ball, fH1, oneH1, hone_ne, hf_rep⟩
  let hg_nev : IsInNevanlinnaClass g :=
    ⟨hg.differentiableOn.analyticOnNhd Metric.isOpen_ball, gH1, oneH1, hone_ne, hg_rep⟩
  have hf_mul : ∀ z ∈ Metric.ball (0 : ℂ) 1, fH1 z = f z * oneH1 z := fun z hz ↦ by
    dsimp [fH1, oneH1]
    rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, hf_eq hz,
      Complex.DiskHardySpace.monomial_apply_of_mem (p := 1) 0 hz, pow_zero, mul_one]
  have hg_mul : ∀ z ∈ Metric.ball (0 : ℂ) 1, gH1 z = g z * oneH1 z := fun z hz ↦ by
    dsimp [gH1, oneH1]
    rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, hg_eq hz,
      Complex.DiskHardySpace.monomial_apply_of_mem (p := 1) 0 hz, pow_zero, mul_one]
  refine ⟨hf_nev, hg_nev, ?_⟩
  filter_upwards [hf_nev.ae_nevanlinnaBoundaryMap_eq_div hone_ne hf_rep,
    hg_nev.ae_nevanlinnaBoundaryMap_eq_div hone_ne hg_rep,
    ae_norm_boundaryLp_one_mul_diskInner (isDiskInner_of_isInnerFunction hf) hf_mul,
    ae_norm_boundaryLp_one_mul_diskInner (isDiskInner_of_isInnerFunction hg) hg_mul]
    with θ hfb hgb hfn hgn
  rw [hfb, hgb, norm_div, norm_div, hfn, hgn]

/-- For every `r ∈ (0, 1)`, there exist inner functions `f, g : ℂ → ℂ` (belonging to the
Nevanlinna class with equal boundary modulus almost everywhere on the unit circle) and an
injective sequence `u : ℕ → ℂ` in `Metric.sphere (r : ℂ) (1 - r) \ {1}` converging to the
boundary tangency point `1` such that `‖f (u n)‖ = ‖g (u n)‖` for all `n`, yet `f` and `g` differ
by no unimodular constant `c : Circle` on `Metric.ball (0 : ℂ) 1`. -/
theorem tangent_circle_seq_boundary_counterexample {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ (f g : ℂ → ℂ) (u : ℕ → ℂ),
      Complex.IsInnerFunction f ∧
      Complex.IsInnerFunction g ∧
      (∃ (hf : IsInNevanlinnaClass f) (hg : IsInNevanlinnaClass g),
        ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
          ‖hf.nevanlinnaBoundaryMap θ‖ = ‖hg.nevanlinnaBoundaryMap θ‖) ∧
      (∀ n : ℕ, u n ∈ Metric.sphere (r : ℂ) (1 - r) \ {(1 : ℂ)}) ∧
      Function.Injective u ∧
      Tendsto u atTop (𝓝 (1 : ℂ)) ∧
      (∀ n : ℕ, ‖f (u n)‖ = ‖g (u n)‖) ∧
      ∀ c : Circle, ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ (c : ℂ) * g z := by
  let α : ℂ := ((2 * r - 1 : ℝ) : ℂ)
  have hα_ball : α ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  let f : ℂ → ℂ := rhpExpModel 1 ∘ psiOmegaAlpha 1 α
  let g : ℂ → ℂ := rhpExpModel (-1) ∘ psiOmegaAlpha 1 α
  have hf_in : Complex.IsInnerFunction f :=
    (isInnerFunction_rhpExpModel (by norm_num)).comp
      (isInnerFunction_psiOmegaAlpha (by simp) hα_ball)
  have hg_in : Complex.IsInnerFunction g :=
    (isInnerFunction_rhpExpModel (by norm_num)).comp
      (isInnerFunction_psiOmegaAlpha (by simp) hα_ball)
  let ySeq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1 / 2
  let sSeq : ℕ → ℂ := fun n ↦ 1 + (ySeq n : ℂ) * Complex.I
  let wSeq : ℕ → ℂ := fun n ↦ Complex.rightHalfPlaneCayleyInv 0 1 (sSeq n)
  let u : ℕ → ℂ := fun n ↦ psiOmegaAlpha 1 α (wSeq n)
  have hs_re : ∀ n : ℕ, 0 < (sSeq n).re := fun n ↦ by simp [sSeq]
  have hw_ball : ∀ n : ℕ, wSeq n ∈ Metric.ball (0 : ℂ) 1 := fun n ↦
    mem_ball_zero_iff.mpr (Complex.norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one (hs_re n))
  have hcay_w : ∀ n : ℕ, Complex.rightHalfPlaneCayley 0 1 (wSeq n) = sSeq n := fun n ↦
    Complex.rightHalfPlaneCayley_rightHalfPlaneCayleyInv one_ne_zero
      (Complex.add_sub_ne_zero_of_re_gt zero_lt_one (hs_re n))
  have hu_formula : ∀ n : ℕ,
      u n = (((2 * r - 1 : ℝ) : ℂ) + ((r * ySeq n : ℝ) : ℂ) * Complex.I) /
        (1 + ((r * ySeq n : ℝ) : ℂ) * Complex.I) := by
    intro n
    have hden_s : (2 : ℂ) + (ySeq n : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      norm_num at this
    have hw_eq : wSeq n = (-(ySeq n : ℂ) * Complex.I) / (2 + (ySeq n : ℂ) * Complex.I) := by
      dsimp [wSeq, sSeq]
      rw [Complex.rightHalfPlaneCayleyInv_apply]
      congr 1 <;> push_cast <;> ring
    have hden_ry : (1 : ℂ) + ((r * ySeq n : ℝ) : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
    have hden_psi : 1 - starRingEnd ℂ α * wSeq n ≠ 0 := by
      rw [hw_eq]
      dsimp [α]
      simp only [Complex.conj_ofReal]
      intro h0
      have h1 := h0
      field_simp [hden_s] at h1
      have h2 : (2 : ℂ) * (1 + ((r * ySeq n : ℝ) : ℂ) * Complex.I) = 0 := by
        push_cast at h1 ⊢
        linear_combination h1
      exact mul_ne_zero two_ne_zero hden_ry h2
    dsimp only [u]
    rw [psiOmegaAlpha_apply, one_mul, div_eq_div_iff hden_psi hden_ry, hw_eq]
    dsimp [α]
    simp only [Complex.conj_ofReal]
    field_simp [hden_s]
    push_cast
    ring
  have hden_ry : ∀ n : ℕ, (1 : ℂ) + ((r * ySeq n : ℝ) : ℂ) * Complex.I ≠ 0 := fun n h0 ↦ by
    have := congrArg Complex.re h0
    simp at this
  have hu_mem : ∀ n : ℕ, u n ∈ Metric.sphere (r : ℂ) (1 - r) \ {(1 : ℂ)} := by
    intro n
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_iff_norm]
      have hsub : u n - (r : ℂ) =
          -((1 - r : ℝ) : ℂ) * (1 - ((r * ySeq n : ℝ) : ℂ) * Complex.I) /
            (1 + ((r * ySeq n : ℝ) : ℂ) * Complex.I) := by
        rw [hu_formula n, div_sub' (hden_ry n)]
        congr 1
        push_cast
        ring
      have hconj :
          starRingEnd ℂ (1 + ((r * ySeq n : ℝ) : ℂ) * Complex.I) =
            1 - ((r * ySeq n : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hsub, norm_div, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), ← hconj, Complex.norm_conj,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (hden_ry n))]
    · rw [Set.mem_singleton_iff]
      intro hu1
      have hsub1 : u n - 1 =
          ((-2 * (1 - r) : ℝ) : ℂ) / (1 + ((r * ySeq n : ℝ) : ℂ) * Complex.I) := by
        rw [hu_formula n, div_sub_one (hden_ry n)]
        congr 1
        push_cast
        ring
      rw [hu1, sub_self, eq_comm, div_eq_zero_iff, Complex.ofReal_eq_zero] at hsub1
      rcases hsub1 with h0 | h0
      · linarith
      · exact hden_ry n h0
  have hu_inj : Function.Injective u := by
    intro n m hnm
    have hw_eq : wSeq n = wSeq m := by
      have h1 := congrArg (psiOmegaAlpha 1 α) hnm
      dsimp only [u] at h1
      rwa [psiOmegaAlpha_one_involutive hα_ball (Metric.ball_subset_closedBall (hw_ball n)),
        psiOmegaAlpha_one_involutive hα_ball (Metric.ball_subset_closedBall (hw_ball m))] at h1
    have hs_eq : sSeq n = sSeq m := by
      rw [← hcay_w n, ← hcay_w m, hw_eq]
    have him := congrArg Complex.im hs_eq
    simp only [sSeq, ySeq, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add] at him
    have hnat : (n : ℝ) = (m : ℝ) := by linarith
    exact Nat.cast_injective hnat
  refine ⟨f, g, u, hf_in, hg_in, exists_nevanlinna_ae_eq_norm_of_isInnerFunction hf_in hg_in,
    hu_mem, hu_inj, ?_, ?_, ?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    have hlim0 : Tendsto (fun n : ℕ ↦ 4 * (1 - r) / r * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 := (tendsto_const_nhds (x := 4 * (1 - r) / r)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [mul_zero] at h0
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlim0
    rw [dist_eq_norm]
    have hsub1 : u n - 1 =
        ((-2 * (1 - r) : ℝ) : ℂ) / (1 + ((r * ySeq n : ℝ) : ℂ) * Complex.I) := by
      rw [hu_formula n, div_sub_one (hden_ry n)]
      congr 1; push_cast; ring
    rw [hsub1, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    have hy_ge : r * ((n : ℝ) + 1 / 2) ≤ ‖(1 : ℂ) + ((r * ySeq n : ℝ) : ℂ) * Complex.I‖ := by
      have h1 := Complex.abs_im_le_norm ((1 : ℂ) + ((r * ySeq n : ℝ) : ℂ) * Complex.I)
      simp only [ySeq, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add] at h1
      rwa [abs_of_pos (mul_pos hr0 (by positivity))] at h1
    have h2 : r * (((n : ℝ) + 1) / 2) ≤ ‖(1 : ℂ) + ((r * ySeq n : ℝ) : ℂ) * Complex.I‖ :=
      le_trans (by nlinarith) hy_ge
    calc (-(-2 * (1 - r))) / ‖(1 : ℂ) + ((r * ySeq n : ℝ) : ℂ) * Complex.I‖
        ≤ (2 * (1 - r)) / (r * (((n : ℝ) + 1) / 2)) := by
          rw [show -(-2 * (1 - r)) = 2 * (1 - r) by ring]
          exact div_le_div_of_nonneg_left (by linarith) (mul_pos hr0 (by positivity)) h2
      _ = 4 * (1 - r) / r * (1 / ((n : ℝ) + 1)) := by
          field_simp [hr0.ne', (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne']
          ring
  · intro n
    have hpsi : psiOmegaAlpha 1 α (u n) = wSeq n :=
      psiOmegaAlpha_one_involutive hα_ball (Metric.ball_subset_closedBall (hw_ball n))
    dsimp only [f, g, rhpExpModel, Function.comp_apply]
    rw [hpsi, hcay_w n]
    set ζ : ℂ := Complex.exp ((Real.pi : ℂ) * sSeq n)
    have hζ_re : ζ.re = 0 := by
      dsimp [ζ, sSeq, ySeq]
      have harg : (Real.pi : ℂ) * (1 + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.I) =
          (Real.pi : ℂ) + (((n : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero,
        mul_zero]
    have hden1 : ζ - (1 : ℝ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re (sub_eq_zero.mp h0)
      simp [hζ_re] at this
    have hden2 : ζ - (-1 : ℝ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re (sub_eq_zero.mp h0)
      simp [hζ_re] at this
    have hnorm_sq : ‖ζ - (1 : ℝ)‖ ^ 2 = ‖ζ - (-1 : ℝ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp [hζ_re]
    rw [neg_div, neg_div, Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.neg_re,
      re_add_div_sub_of_sq_eq_one (σ := 1) (by norm_num) hden1,
      re_add_div_sub_of_sq_eq_one (σ := -1) (by norm_num) hden2, hnorm_sq]
  · intro c
    refine ⟨α, hα_ball, fun heq ↦ ?_⟩
    have hn := congrArg norm heq
    rw [norm_mul, Circle.norm_coe, one_mul] at hn
    have hpsi0 : psiOmegaAlpha 1 α α = 0 := by simp
    dsimp only [f, g, rhpExpModel, Function.comp_apply] at hn
    rw [hpsi0, Complex.rightHalfPlaneCayley_zero, Complex.ofReal_zero, Complex.ofReal_neg,
      Complex.ofReal_one, zero_add, mul_one, ← Complex.ofReal_exp] at hn
    set e : ℝ := Real.exp Real.pi
    have he1 : 1 < e := Real.one_lt_exp_iff.mpr Real.pi_pos
    have h1 : -((e : ℂ) + 1) / ((e : ℂ) - 1) = ((-(e + 1) / (e - 1) : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : -((e : ℂ) + -1) / ((e : ℂ) - -1) = ((-(e - 1) / (e + 1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_eq_exp] at hn
    have hpos1 : 0 < e - 1 := by linarith
    have hpos2 : 0 < e + 1 := by linarith
    rw [div_eq_div_iff hpos1.ne' hpos2.ne'] at hn
    nlinarith

end Papers.arxiv_2403_16255
