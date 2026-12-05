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

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.PSeries

/-!
# Strip Conformal Maps, Blaschke Divergence, and Entire Counterexamples

Strip biholomorphisms onto the open unit disc, divergence of the half-plane Blaschke sum along
strip zero sequences, and entire phase-retrieval counterexamples on parallel lines, formalizing
the opening discussion of Subsection 2.3 (lines 496–520) of Isabelle Chalendar and
Jonathan R. Partington, *Phase retrieval on circles and lines* (`arXiv:2403.16255`,
`phase_mar27.tex`).

## Main declarations

- `Papers.«arxiv-2403.16255».verticalStripZeroOne`, `Papers.«arxiv-2403.16255».stripConformalMap`,
  `Papers.«arxiv-2403.16255».bijOn_stripConformalMap`: the open vertical strip
  $\mathcal{S} = \{s \in \mathbb{C} \mid 0 < \mathrm{Re}\, s < 1\}$ and its biholomorphism
  `(i - exp(i * π * s)) / (i + exp(i * π * s))` onto `Metric.ball (0 : ℂ) 1`.
- `Papers.«arxiv-2403.16255».horizontalStripZeroOne`,
  `Papers.«arxiv-2403.16255».upperStripConformalMap`,
  `Papers.«arxiv-2403.16255».bijOn_upperStripConformalMap`: the open horizontal strip
  $\{s \in \mathbb{C} \mid 0 < \mathrm{Im}\, s < 1\}$ and the printed conformal map
  `(i - exp(π * s)) / (i + exp(π * s))` onto `Metric.ball (0 : ℂ) 1`, unimodular on $\mathbb{R}$
  and $i + \mathbb{R}$ with zeros `stripUpperZeroSeq n = (1/2 + 2n) * i`.
- `Papers.«arxiv-2403.16255».not_summable_rightHalfPlane_blaschke_zeroSeq`,
  `Papers.«arxiv-2403.16255».not_summable_upperHalfPlane_blaschke_zeroSeq`: failure of the
  half-plane Blaschke zero condition on `stripConformalMapZeroSeq` and `stripUpperZeroSeq`.
- `Papers.«arxiv-2403.16255».stripCounterexampleG`,
  `Papers.«arxiv-2403.16255».stripCounterexampleH`,
  `Papers.«arxiv-2403.16255».stripCounterexampleG_ne_const_mul_H`,
  `Papers.«arxiv-2403.16255».upperStripCounterexampleG`,
  `Papers.«arxiv-2403.16255».upperStripCounterexampleH`,
  `Papers.«arxiv-2403.16255».upperStripCounterexampleG_ne_const_mul_H`: entire functions having
  equal modulus on parallel lines without being scalar multiples of one another.

## Source correspondence

- `phase_mar27.tex`, Subsection 2.3 (lines 496–520): strip
  conformal maps, failure of the half-plane Blaschke condition, and entire counterexamples $G, H$.

## Formalization notes

- At lines 502–515 of `phase_mar27.tex`, the prose combines the vertical strip
  $\{s \in \mathbb{C} : 0 < \mathrm{Re}\, s < 1\}$ with the upper-half-plane horizontal-strip
  formula `(i - exp(π s)) / (i + exp(π s))` (boundary lines $\mathbb{R}$ and $i + \mathbb{R}$,
  zeros $\{i(1/2 + 2n)\}$; witnessed in `Papers/arxiv-2403.16255/ErrataWitnesses.lean`). Both the
  vertical-strip map `stripConformalMap` and the horizontal-strip map `upperStripConformalMap` are
  formalized here.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_16255

open Filter Metric Set Topology
open scoped Real

section StripConformalMap

/-- The open vertical strip $\{s \in \mathbb{C} \mid 0 < \mathrm{Re}\, s < 1\}$. -/
def verticalStripZeroOne : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}

/-- Definitional equation for `verticalStripZeroOne`. -/
theorem verticalStripZeroOne_def :
    verticalStripZeroOne = {s : ℂ | 0 < s.re ∧ s.re < 1} := rfl

/-- Membership characterization for `verticalStripZeroOne`. -/
@[simp, grind =]
theorem mem_verticalStripZeroOne_iff {s : ℂ} :
    s ∈ verticalStripZeroOne ↔ 0 < s.re ∧ s.re < 1 := Iff.rfl

/-- `verticalStripZeroOne` is open in `ℂ`. -/
theorem isOpen_verticalStripZeroOne : IsOpen verticalStripZeroOne :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

/-- The conformal map `s ↦ (i - exp(i * π * s)) / (i + exp(i * π * s))` sending
`verticalStripZeroOne` onto `Metric.ball (0 : ℂ) 1`. -/
def stripConformalMap (s : ℂ) : ℂ :=
  (Complex.I - Complex.exp (Complex.I * Real.pi * s)) /
    (Complex.I + Complex.exp (Complex.I * Real.pi * s))

/-- Definitional equation for `stripConformalMap`. -/
theorem stripConformalMap_def :
    stripConformalMap = fun s ↦
      (Complex.I - Complex.exp (Complex.I * Real.pi * s)) /
        (Complex.I + Complex.exp (Complex.I * Real.pi * s)) := rfl

/-- Pointwise evaluation of `stripConformalMap`. -/
@[simp, grind =]
theorem stripConformalMap_apply (s : ℂ) :
    stripConformalMap s =
      (Complex.I - Complex.exp (Complex.I * Real.pi * s)) /
        (Complex.I + Complex.exp (Complex.I * Real.pi * s)) := rfl

/-- Explicit inverse of `stripConformalMap` on `Metric.ball (0 : ℂ) 1`. -/
def stripConformalMapInv (z : ℂ) : ℂ :=
  -(Complex.I / Real.pi) * Complex.log (Complex.I * ((1 - z) / (1 + z)))

/-- Definitional equation for `stripConformalMapInv`. -/
theorem stripConformalMapInv_def :
    stripConformalMapInv = fun z ↦
      -(Complex.I / Real.pi) * Complex.log (Complex.I * ((1 - z) / (1 + z))) := rfl

/-- Pointwise evaluation of `stripConformalMapInv`. -/
@[simp, grind =]
theorem stripConformalMapInv_apply (z : ℂ) :
    stripConformalMapInv z =
      -(Complex.I / Real.pi) * Complex.log (Complex.I * ((1 - z) / (1 + z))) := rfl

private lemma im_exp_I_mul_pi_mul_pos {s : ℂ} (hs : s ∈ verticalStripZeroOne) :
    0 < (Complex.exp (Complex.I * Real.pi * s)).im := by
  have harg : Complex.I * Real.pi * s =
      ((-Real.pi * s.im : ℝ) : ℂ) + ((Real.pi * s.re : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [sub_eq_add_neg]
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.add_im, Complex.I_im, mul_one, Complex.I_re, zero_add]
  exact mul_pos (Real.exp_pos _)
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1) (by nlinarith [Real.pi_pos, hs.2]))

private lemma denom_stripConformalMap_ne_zero_of_mem {s : ℂ} (hs : s ∈ verticalStripZeroOne) :
    Complex.I + Complex.exp (Complex.I * Real.pi * s) ≠ 0 := fun h0 ↦ by
  have him := congrArg Complex.im h0; simp at him; linarith [im_exp_I_mul_pi_mul_pos hs]

/-- `stripConformalMap` is complex differentiable on `verticalStripZeroOne`. -/
theorem differentiableOn_stripConformalMap :
    DifferentiableOn ℂ stripConformalMap verticalStripZeroOne := fun s hs ↦ by
  rw [stripConformalMap_def]
  have hexp : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (Complex.I * Real.pi * w)) s := by
    fun_prop
  exact (((differentiableAt_const Complex.I).sub hexp).div
    ((differentiableAt_const Complex.I).add hexp)
    (denom_stripConformalMap_ne_zero_of_mem hs)).differentiableWithinAt

/-- `stripConformalMap` maps `verticalStripZeroOne` into `Metric.ball (0 : ℂ) 1`. -/
theorem mapsTo_stripConformalMap :
    MapsTo stripConformalMap verticalStripZeroOne (Metric.ball (0 : ℂ) 1) := by
  intro s hs
  rw [mem_ball_zero_iff, stripConformalMap_apply, norm_div,
    div_lt_one (norm_pos_iff.mpr (denom_stripConformalMap_ne_zero_of_mem hs))]
  have hsq : ‖Complex.I - Complex.exp (Complex.I * Real.pi * s)‖ ^ 2 <
      ‖Complex.I + Complex.exp (Complex.I * Real.pi * s)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.I_re, Complex.add_re, Complex.sub_im, Complex.I_im,
      Complex.add_im]
    linarith [im_exp_I_mul_pi_mul_pos hs]
  nlinarith [norm_nonneg (Complex.I - Complex.exp (Complex.I * Real.pi * s)),
    norm_nonneg (Complex.I + Complex.exp (Complex.I * Real.pi * s))]

private lemma im_I_mul_cayley_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (Complex.I * ((1 - z) / (1 + z))).im := by
  have hre := Complex.re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hz
  rw [Complex.rightHalfPlaneCayley_apply] at hre; simpa using hre

/-- `stripConformalMapInv` maps `Metric.ball (0 : ℂ) 1` into `verticalStripZeroOne`. -/
theorem mapsTo_stripConformalMapInv :
    MapsTo stripConformalMapInv (Metric.ball (0 : ℂ) 1) verticalStripZeroOne := by
  intro z hz
  set w : ℂ := Complex.I * ((1 - z) / (1 + z))
  have hw_im : 0 < w.im := im_I_mul_cayley_pos hz
  have harg_pos : 0 < Complex.arg w := by
    by_contra hle; push Not at hle
    have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg w).le
    rw [Complex.sin_arg] at hsin
    have hpos : 0 < w.im / ‖w‖ := div_pos hw_im (norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hw_im)
    linarith
  have harg_lt : Complex.arg w < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi w) fun hpi ↦ ?_
    have him := Complex.sin_arg w; rw [hpi, Real.sin_pi] at him
    rcases div_eq_zero_iff.mp him.symm with h0 | h0
    · linarith
    · rw [norm_eq_zero] at h0; simp [h0] at hw_im
  have hre : (stripConformalMapInv z).re = Complex.arg w / Real.pi := by
    rw [stripConformalMapInv_apply]
    change (-(Complex.I / (Real.pi : ℂ)) * Complex.log w).re = Complex.arg w / Real.pi
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.div_ofReal_re,
      Complex.I_re, zero_div, neg_zero, zero_mul, Complex.div_ofReal_im, Complex.I_im,
      one_div, zero_sub, Complex.log_im]; ring
  rw [mem_verticalStripZeroOne_iff, hre]
  exact ⟨div_pos harg_pos Real.pi_pos, (div_lt_one Real.pi_pos).mpr harg_lt⟩

/-- Right-inverse identity `stripConformalMap (stripConformalMapInv z) = z` on
`Metric.ball (0 : ℂ) 1`. -/
theorem stripConformalMap_stripConformalMapInv {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    stripConformalMap (stripConformalMapInv z) = z := by
  set w : ℂ := Complex.I * ((1 - z) / (1 + z))
  have hw_im : 0 < w.im := im_I_mul_cayley_pos hz
  have hw_ne : w ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : Complex.I * Real.pi * stripConformalMapInv z = Complex.log w := by
    rw [stripConformalMapInv_apply]
    calc Complex.I * (Real.pi : ℂ) * (-(Complex.I / (Real.pi : ℂ)) * Complex.log w)
        = -(Complex.I * Complex.I) * ((Real.pi : ℂ) / (Real.pi : ℂ)) * Complex.log w := by ring
      _ = Complex.log w := by rw [Complex.I_mul_I, div_self hpi]; ring
  have hden : Complex.I + w ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him; linarith
  rw [stripConformalMap_apply, harg, Complex.exp_log hw_ne, div_eq_iff hden]
  dsimp only [w]; field_simp [Complex.one_add_ne_zero_of_mem_ball hz]; ring

/-- Injectivity of `stripConformalMap` on `verticalStripZeroOne`. -/
theorem injOn_stripConformalMap : InjOn stripConformalMap verticalStripZeroOne := by
  intro s₁ hs₁ s₂ hs₂ heq
  rw [stripConformalMap_apply, stripConformalMap_apply,
    div_eq_div_iff (denom_stripConformalMap_ne_zero_of_mem hs₁)
      (denom_stripConformalMap_ne_zero_of_mem hs₂)] at heq
  have hexp_eq : Complex.exp (Complex.I * Real.pi * s₁) =
      Complex.exp (Complex.I * Real.pi * s₂) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (by linear_combination -heq : 2 * Complex.I * _ = 2 * Complex.I * _)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have hdiff : s₁ - s₂ = (2 * (k : ℝ) : ℂ) := by
    apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    calc Complex.I * (Real.pi : ℂ) * (s₁ - s₂)
        = (k : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hk
      _ = Complex.I * (Real.pi : ℂ) * (2 * (k : ℝ) : ℂ) := by push_cast; ring
  have hre_diff : s₁.re - s₂.re = 2 * (k : ℝ) := by simpa using congrArg Complex.re hdiff
  have hk0 : k = 0 := by
    have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hs₁.2, hs₂.1])
    have hk2 : (-1 : ℤ) < k := by
      exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [hs₁.1, hs₂.2])
    omega
  subst hk0; simpa [sub_eq_zero] using hdiff

/-- `stripConformalMap` maps `verticalStripZeroOne` bijectively onto `Metric.ball (0 : ℂ) 1`. -/
theorem bijOn_stripConformalMap :
    Set.BijOn stripConformalMap verticalStripZeroOne (Metric.ball (0 : ℂ) 1) :=
  ⟨mapsTo_stripConformalMap, injOn_stripConformalMap, fun z hz ↦
    ⟨stripConformalMapInv z, mapsTo_stripConformalMapInv hz,
      stripConformalMap_stripConformalMapInv hz⟩⟩

/-- First entire vertical-strip counterexample `G(s) = exp(i * π * s) - i` on `ℂ`. -/
def stripCounterexampleG (s : ℂ) : ℂ := Complex.exp (Complex.I * Real.pi * s) - Complex.I

/-- Definitional equation for `stripCounterexampleG`. -/
theorem stripCounterexampleG_def :
    stripCounterexampleG = fun s ↦ Complex.exp (Complex.I * Real.pi * s) - Complex.I := rfl

/-- Pointwise evaluation of `stripCounterexampleG`. -/
@[simp, grind =]
theorem stripCounterexampleG_apply (s : ℂ) :
    stripCounterexampleG s = Complex.exp (Complex.I * Real.pi * s) - Complex.I := rfl

/-- Second entire vertical-strip counterexample `H(s) = exp(i * π * s) + i` on `ℂ`. -/
def stripCounterexampleH (s : ℂ) : ℂ := Complex.exp (Complex.I * Real.pi * s) + Complex.I

/-- Definitional equation for `stripCounterexampleH`. -/
theorem stripCounterexampleH_def :
    stripCounterexampleH = fun s ↦ Complex.exp (Complex.I * Real.pi * s) + Complex.I := rfl

/-- Pointwise evaluation of `stripCounterexampleH`. -/
@[simp, grind =]
theorem stripCounterexampleH_apply (s : ℂ) :
    stripCounterexampleH s = Complex.exp (Complex.I * Real.pi * s) + Complex.I := rfl

/-- `stripCounterexampleG` is entire on `ℂ`. -/
theorem differentiable_stripCounterexampleG : Differentiable ℂ stripCounterexampleG := by
  rw [stripCounterexampleG_def]; fun_prop

/-- `stripCounterexampleH` is entire on `ℂ`. -/
theorem differentiable_stripCounterexampleH : Differentiable ℂ stripCounterexampleH := by
  rw [stripCounterexampleH_def]; fun_prop

private lemma exp_I_mul_pi_imag (y : ℝ) :
    Complex.exp (Complex.I * Real.pi * ((y : ℂ) * Complex.I)) =
      (Real.exp (-Real.pi * y) : ℂ) := by
  rw [show Complex.I * (Real.pi : ℂ) * ((y : ℂ) * Complex.I) = ((-Real.pi * y : ℝ) : ℂ) by
    calc Complex.I * (Real.pi : ℂ) * ((y : ℂ) * Complex.I)
        = (Real.pi : ℂ) * (y : ℂ) * (Complex.I * Complex.I) := by ring
      _ = ((-Real.pi * y : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring,
    ← Complex.ofReal_exp]

private lemma exp_I_mul_pi_one_add_imag (y : ℝ) :
    Complex.exp (Complex.I * Real.pi * (1 + (y : ℂ) * Complex.I)) =
      ((-Real.exp (-Real.pi * y) : ℝ) : ℂ) := by
  rw [show Complex.I * (Real.pi : ℂ) * (1 + (y : ℂ) * Complex.I) =
      ((-Real.pi * y : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I by
    calc Complex.I * (Real.pi : ℂ) * (1 + (y : ℂ) * Complex.I)
        = (Real.pi : ℂ) * (y : ℂ) * (Complex.I * Complex.I) + (Real.pi : ℂ) * Complex.I := by ring
      _ = ((-Real.pi * y : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
            rw [Complex.I_mul_I]; push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_mul_I]; push_cast; ring

private lemma stripConformalMap_and_counterexamples_of_exp_real {s : ℂ} {r : ℝ}
    (hexp : Complex.exp (Complex.I * Real.pi * s) = (r : ℂ)) :
    ‖stripConformalMap s‖ = 1 ∧ ‖stripCounterexampleG s‖ = ‖stripCounterexampleH s‖ := by
  have hden : Complex.I + Complex.exp (Complex.I * Real.pi * s) ≠ 0 := by
    rw [hexp]; intro h0; have him := congrArg Complex.im h0; simp at him
  have heq : ‖Complex.I - Complex.exp (Complex.I * Real.pi * s)‖ =
      ‖Complex.I + Complex.exp (Complex.I * Real.pi * s)‖ := by
    rw [hexp, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.I_re, Complex.ofReal_re, Complex.add_re,
      Complex.sub_im, Complex.I_im, Complex.ofReal_im, Complex.add_im]; ring
  refine ⟨by rw [stripConformalMap_apply, norm_div,
    div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]; exact heq, ?_⟩
  have hG : ‖stripCounterexampleG s‖ = ‖Complex.I - Complex.exp (Complex.I * Real.pi * s)‖ := by
    rw [stripCounterexampleG_apply, ← norm_neg]; congr 1; ring
  rw [hG, stripCounterexampleH_apply, add_comm, heq]

/-- On `iℝ`, `stripConformalMap` has unit modulus everywhere. -/
theorem norm_stripConformalMap_imag_eq_one (y : ℝ) :
    ‖stripConformalMap ((y : ℂ) * Complex.I)‖ = 1 :=
  (stripConformalMap_and_counterexamples_of_exp_real (exp_I_mul_pi_imag y)).1

/-- On `1 + iℝ`, `stripConformalMap` has unit modulus everywhere. -/
theorem norm_stripConformalMap_one_add_imag_eq_one (y : ℝ) :
    ‖stripConformalMap (1 + (y : ℂ) * Complex.I)‖ = 1 :=
  (stripConformalMap_and_counterexamples_of_exp_real (exp_I_mul_pi_one_add_imag y)).1

/-- `stripCounterexampleG` and `stripCounterexampleH` have equal modulus on `iℝ`. -/
theorem norm_stripCounterexampleG_eq_H_imag (y : ℝ) :
    ‖stripCounterexampleG ((y : ℂ) * Complex.I)‖ = ‖stripCounterexampleH ((y : ℂ) * Complex.I)‖ :=
  (stripConformalMap_and_counterexamples_of_exp_real (exp_I_mul_pi_imag y)).2

/-- `stripCounterexampleG` and `stripCounterexampleH` have equal modulus on `1 + iℝ`. -/
theorem norm_stripCounterexampleG_eq_H_one_add_imag (y : ℝ) :
    ‖stripCounterexampleG (1 + (y : ℂ) * Complex.I)‖ =
      ‖stripCounterexampleH (1 + (y : ℂ) * Complex.I)‖ :=
  (stripConformalMap_and_counterexamples_of_exp_real (exp_I_mul_pi_one_add_imag y)).2

/-- `stripCounterexampleG` is not a constant multiple of `stripCounterexampleH` on `ℂ_+`. -/
theorem stripCounterexampleG_ne_const_mul_H_on_rightHalfPlane (c : ℂ) :
    ∃ s : ℂ, 0 < s.re ∧ stripCounterexampleG s ≠ c * stripCounterexampleH s := by
  have hhalf : Complex.exp (Complex.I * Real.pi * (1 / 2 : ℂ)) = Complex.I := by
    rw [show Complex.I * (Real.pi : ℂ) * (1 / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hthree : Complex.exp (Complex.I * Real.pi * (3 / 2 : ℂ)) = -Complex.I := by
    rw [show Complex.I * (Real.pi : ℂ) * (3 / 2 : ℂ) =
        (Real.pi : ℂ) * Complex.I + (Real.pi / 2 : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I, neg_one_mul]
  by_cases hc0 : c = 0
  · refine ⟨(3 / 2 : ℂ), by norm_num, ?_⟩
    rw [hc0, zero_mul, stripCounterexampleG_apply, hthree]
    intro h0; have him := congrArg Complex.im h0; simp at him; norm_num at him
  · refine ⟨(1 / 2 : ℂ), by norm_num, ?_⟩
    rw [stripCounterexampleG_apply, stripCounterexampleH_apply, hhalf, sub_self]
    intro h0
    rcases mul_eq_zero.mp (by linear_combination -h0 : c * (2 * Complex.I) = 0) with hc | h2i
    · exact hc0 hc
    · exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2i

/-- `stripCounterexampleG` is not a constant multiple of `stripCounterexampleH`. -/
theorem stripCounterexampleG_ne_const_mul_H (c : ℂ) :
    ∃ s : ℂ, stripCounterexampleG s ≠ c * stripCounterexampleH s := by
  obtain ⟨s, _, hs⟩ := stripCounterexampleG_ne_const_mul_H_on_rightHalfPlane c
  exact ⟨s, hs⟩

/-- The right half-plane zero sequence `z_n = 1/2 + 2n` of `stripConformalMap`. -/
def stripConformalMapZeroSeq (n : ℕ) : ℂ := ((1 / 2 + 2 * (n : ℝ) : ℝ) : ℂ)

/-- Definitional equation for `stripConformalMapZeroSeq`. -/
theorem stripConformalMapZeroSeq_def :
    stripConformalMapZeroSeq = fun n : ℕ ↦ ((1 / 2 + 2 * (n : ℝ) : ℝ) : ℂ) := rfl

/-- Pointwise evaluation of `stripConformalMapZeroSeq`. -/
@[simp, grind =]
theorem stripConformalMapZeroSeq_apply (n : ℕ) :
    stripConformalMapZeroSeq n = ((1 / 2 + 2 * (n : ℝ) : ℝ) : ℂ) := rfl

/-- The upper half-plane zero sequence `w_n = i(1/2 + 2n)` of `(i - exp(π s)) / (i + exp(π s))`. -/
def stripUpperZeroSeq (n : ℕ) : ℂ := ((1 / 2 + 2 * (n : ℝ) : ℝ) : ℂ) * Complex.I

/-- Definitional equation for `stripUpperZeroSeq`. -/
theorem stripUpperZeroSeq_def :
    stripUpperZeroSeq = fun n : ℕ ↦ ((1 / 2 + 2 * (n : ℝ) : ℝ) : ℂ) * Complex.I := rfl

/-- Pointwise evaluation of `stripUpperZeroSeq`. -/
@[simp, grind =]
theorem stripUpperZeroSeq_apply (n : ℕ) :
    stripUpperZeroSeq n = ((1 / 2 + 2 * (n : ℝ) : ℝ) : ℂ) * Complex.I := rfl

/-- Each point `1/2 + 2n` is a zero of `stripConformalMap` in `ℂ_+`. -/
theorem stripConformalMap_apply_zeroSeq (n : ℕ) :
    stripConformalMap (stripConformalMapZeroSeq n) = 0 := by
  have hexp : Complex.exp (Complex.I * Real.pi * stripConformalMapZeroSeq n) = Complex.I := by
    rw [show Complex.I * Real.pi * stripConformalMapZeroSeq n =
        (Real.pi / 2 : ℂ) * Complex.I + (n : ℂ) * (2 * Real.pi * Complex.I) by
      rw [stripConformalMapZeroSeq_apply]; push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one,
      Complex.exp_pi_div_two_mul_I]
  rw [stripConformalMap_apply, hexp, sub_self, zero_div]

private lemma not_summable_half_add_two_mul_div :
    ¬ Summable (fun n : ℕ ↦ (1 / 2 + 2 * (n : ℝ)) / (1 + (1 / 2 + 2 * (n : ℝ)) ^ 2)) := by
  intro hsum
  have hcomp : Summable (fun n : ℕ ↦ (1 / 8 : ℝ) * ((n + 1 : ℝ)⁻¹)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_nat_add_iff 1).mpr hsum)
    have hpos2 : (0 : ℝ) < 1 + (1 / 2 + 2 * ((n + 1 : ℕ) : ℝ)) ^ 2 := by positivity
    rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) hpos2]
    push_cast; nlinarith [sq_nonneg ((n : ℝ) + 1), Nat.cast_nonneg (α := ℝ) n]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp (by
    simpa [Nat.cast_add, Nat.cast_one] using hcomp.mul_left (8 : ℝ)))

/-- Divergence of the right half-plane Blaschke sum on the zero sequence `1/2 + 2n` of
`stripConformalMap`. -/
theorem not_summable_rightHalfPlane_blaschke_zeroSeq :
    ¬ Summable (fun n : ℕ ↦
      (stripConformalMapZeroSeq n).re / (1 + ‖stripConformalMapZeroSeq n‖ ^ 2)) := by
  have heq : (fun n : ℕ ↦
      (stripConformalMapZeroSeq n).re / (1 + ‖stripConformalMapZeroSeq n‖ ^ 2)) =
      fun n : ℕ ↦ (1 / 2 + 2 * (n : ℝ)) / (1 + (1 / 2 + 2 * (n : ℝ)) ^ 2) := by
    funext n; rw [stripConformalMapZeroSeq_apply, Complex.ofReal_re, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [heq]; exact not_summable_half_add_two_mul_div

/-- Divergence of the upper half-plane Blaschke sum on the zero sequence `i(1/2 + 2n)` of
`(i - exp(π s)) / (i + exp(π s))`. -/
theorem not_summable_upperHalfPlane_blaschke_zeroSeq :
    ¬ Summable (fun n : ℕ ↦
      (stripUpperZeroSeq n).im / (1 + ‖stripUpperZeroSeq n‖ ^ 2)) := by
  have heq : (fun n : ℕ ↦
      (stripUpperZeroSeq n).im / (1 + ‖stripUpperZeroSeq n‖ ^ 2)) =
      fun n : ℕ ↦ (1 / 2 + 2 * (n : ℝ)) / (1 + (1 / 2 + 2 * (n : ℝ)) ^ 2) := by
    funext n; rw [stripUpperZeroSeq_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [heq]; exact not_summable_half_add_two_mul_div

/-- The open horizontal strip $\{s \in \mathbb{C} \mid 0 < \mathrm{Im}\, s < 1\}$ in $\mathbb{C}^+$.
-/
def horizontalStripZeroOne : Set ℂ := {s : ℂ | 0 < s.im ∧ s.im < 1}

/-- Definitional equation for `horizontalStripZeroOne`. -/
theorem horizontalStripZeroOne_def :
    horizontalStripZeroOne = {s : ℂ | 0 < s.im ∧ s.im < 1} := rfl

/-- Membership characterization for `horizontalStripZeroOne`. -/
@[simp, grind =]
theorem mem_horizontalStripZeroOne_iff {s : ℂ} :
    s ∈ horizontalStripZeroOne ↔ 0 < s.im ∧ s.im < 1 := Iff.rfl

/-- `horizontalStripZeroOne` is open in `ℂ`. -/
theorem isOpen_horizontalStripZeroOne : IsOpen horizontalStripZeroOne :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

/-- The printed conformal map `s ↦ (i - exp(π * s)) / (i + exp(π * s))` sending
`horizontalStripZeroOne` onto `Metric.ball (0 : ℂ) 1`. -/
def upperStripConformalMap (s : ℂ) : ℂ :=
  (Complex.I - Complex.exp ((Real.pi : ℂ) * s)) /
    (Complex.I + Complex.exp ((Real.pi : ℂ) * s))

/-- Definitional equation for `upperStripConformalMap`. -/
theorem upperStripConformalMap_def :
    upperStripConformalMap = fun s ↦
      (Complex.I - Complex.exp ((Real.pi : ℂ) * s)) /
        (Complex.I + Complex.exp ((Real.pi : ℂ) * s)) := rfl

/-- Pointwise evaluation of `upperStripConformalMap`. -/
@[simp, grind =]
theorem upperStripConformalMap_apply (s : ℂ) :
    upperStripConformalMap s =
      (Complex.I - Complex.exp ((Real.pi : ℂ) * s)) /
        (Complex.I + Complex.exp ((Real.pi : ℂ) * s)) := rfl

/-- Relation `upperStripConformalMap s = stripConformalMap (-i * s)` under rotation by `-i`. -/
theorem upperStripConformalMap_eq_stripConformalMap (s : ℂ) :
    upperStripConformalMap s = stripConformalMap (-Complex.I * s) := by
  have harg : Complex.I * (Real.pi : ℂ) * (-Complex.I * s) = (Real.pi : ℂ) * s := by
    calc Complex.I * (Real.pi : ℂ) * (-Complex.I * s)
        = -(Complex.I * Complex.I) * ((Real.pi : ℂ) * s) := by ring
      _ = (Real.pi : ℂ) * s := by rw [Complex.I_mul_I]; ring
  rw [upperStripConformalMap_apply, stripConformalMap_apply, harg]

/-- Explicit inverse `z ↦ i * stripConformalMapInv z` of `upperStripConformalMap` on
`Metric.ball (0 : ℂ) 1`. -/
def upperStripConformalMapInv (z : ℂ) : ℂ := Complex.I * stripConformalMapInv z

/-- Definitional equation for `upperStripConformalMapInv`. -/
theorem upperStripConformalMapInv_def :
    upperStripConformalMapInv = fun z ↦ Complex.I * stripConformalMapInv z := rfl

/-- Pointwise evaluation of `upperStripConformalMapInv`. -/
@[simp, grind =]
theorem upperStripConformalMapInv_apply (z : ℂ) :
    upperStripConformalMapInv z = Complex.I * stripConformalMapInv z := rfl

private lemma bijOn_neg_I_mul_horizontalStripZeroOne :
    Set.BijOn (fun s : ℂ ↦ -Complex.I * s) horizontalStripZeroOne verticalStripZeroOne := by
  refine ⟨fun s hs ↦ ?_, fun s₁ _ s₂ _ h ↦ mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) h,
    fun w hw ↦ ⟨Complex.I * w, ?_, ?_⟩⟩
  · rw [mem_verticalStripZeroOne_iff]; simpa using hs
  · rw [mem_horizontalStripZeroOne_iff]; simpa using hw
  · calc -Complex.I * (Complex.I * w) = -(Complex.I * Complex.I) * w := by ring
      _ = w := by rw [Complex.I_mul_I]; ring

/-- `upperStripConformalMap` is complex differentiable on `horizontalStripZeroOne`. -/
theorem differentiableOn_upperStripConformalMap :
    DifferentiableOn ℂ upperStripConformalMap horizontalStripZeroOne := by
  rw [funext upperStripConformalMap_eq_stripConformalMap]
  exact differentiableOn_stripConformalMap.comp (by fun_prop)
    bijOn_neg_I_mul_horizontalStripZeroOne.mapsTo

/-- `upperStripConformalMap` maps `horizontalStripZeroOne` bijectively onto
`Metric.ball (0 : ℂ) 1`. -/
theorem bijOn_upperStripConformalMap :
    Set.BijOn upperStripConformalMap horizontalStripZeroOne (Metric.ball (0 : ℂ) 1) := by
  have hcomp : stripConformalMap ∘ (fun s : ℂ ↦ -Complex.I * s) = upperStripConformalMap :=
    funext fun s ↦ (upperStripConformalMap_eq_stripConformalMap s).symm
  rw [← hcomp]
  exact bijOn_stripConformalMap.comp bijOn_neg_I_mul_horizontalStripZeroOne

/-- On `ℝ`, `upperStripConformalMap` has unit modulus everywhere. -/
theorem norm_upperStripConformalMap_real_eq_one (x : ℝ) :
    ‖upperStripConformalMap (x : ℂ)‖ = 1 := by
  rw [upperStripConformalMap_eq_stripConformalMap,
    show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact norm_stripConformalMap_imag_eq_one (-x)

/-- On `i + ℝ`, `upperStripConformalMap` has unit modulus everywhere. -/
theorem norm_upperStripConformalMap_I_add_real_eq_one (x : ℝ) :
    ‖upperStripConformalMap (Complex.I + (x : ℂ))‖ = 1 := by
  have hrot : -Complex.I * (Complex.I + (x : ℂ)) = 1 + ((-x : ℝ) : ℂ) * Complex.I := by
    calc -Complex.I * (Complex.I + (x : ℂ))
        = -(Complex.I * Complex.I) + ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = 1 + ((-x : ℝ) : ℂ) * Complex.I := by rw [Complex.I_mul_I]; ring
  rw [upperStripConformalMap_eq_stripConformalMap, hrot]
  exact norm_stripConformalMap_one_add_imag_eq_one (-x)

/-- Each point `i(1/2 + 2n)` is a zero of `upperStripConformalMap` in `ℂ^+`. -/
theorem upperStripConformalMap_apply_zeroSeq (n : ℕ) :
    upperStripConformalMap (stripUpperZeroSeq n) = 0 := by
  have hrot : -Complex.I * stripUpperZeroSeq n = stripConformalMapZeroSeq n := by
    rw [stripUpperZeroSeq_apply, stripConformalMapZeroSeq_apply]
    calc -Complex.I * (((1 / 2 + 2 * (n : ℝ) : ℝ) : ℂ) * Complex.I)
        = -(Complex.I * Complex.I) * ((1 / 2 + 2 * (n : ℝ) : ℝ) : ℂ) := by ring
      _ = ((1 / 2 + 2 * (n : ℝ) : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [upperStripConformalMap_eq_stripConformalMap, hrot, stripConformalMap_apply_zeroSeq]

/-- First entire upper-half-plane counterexample `G(s) = exp(π * s) - i` on `ℂ`. -/
def upperStripCounterexampleG (s : ℂ) : ℂ := Complex.exp ((Real.pi : ℂ) * s) - Complex.I

/-- Definitional equation for `upperStripCounterexampleG`. -/
theorem upperStripCounterexampleG_def :
    upperStripCounterexampleG = fun s ↦ Complex.exp ((Real.pi : ℂ) * s) - Complex.I := rfl

/-- Pointwise evaluation of `upperStripCounterexampleG`. -/
@[simp, grind =]
theorem upperStripCounterexampleG_apply (s : ℂ) :
    upperStripCounterexampleG s = Complex.exp ((Real.pi : ℂ) * s) - Complex.I := rfl

/-- Second entire upper-half-plane counterexample `H(s) = exp(π * s) + i` on `ℂ`. -/
def upperStripCounterexampleH (s : ℂ) : ℂ := Complex.exp ((Real.pi : ℂ) * s) + Complex.I

/-- Definitional equation for `upperStripCounterexampleH`. -/
theorem upperStripCounterexampleH_def :
    upperStripCounterexampleH = fun s ↦ Complex.exp ((Real.pi : ℂ) * s) + Complex.I := rfl

/-- Pointwise evaluation of `upperStripCounterexampleH`. -/
@[simp, grind =]
theorem upperStripCounterexampleH_apply (s : ℂ) :
    upperStripCounterexampleH s = Complex.exp ((Real.pi : ℂ) * s) + Complex.I := rfl

private lemma upperStripCounterexampleG_eq_rot (s : ℂ) :
    upperStripCounterexampleG s = stripCounterexampleG (-Complex.I * s) := by
  have harg : Complex.I * (Real.pi : ℂ) * (-Complex.I * s) = (Real.pi : ℂ) * s := by
    calc Complex.I * (Real.pi : ℂ) * (-Complex.I * s)
        = -(Complex.I * Complex.I) * ((Real.pi : ℂ) * s) := by ring
      _ = (Real.pi : ℂ) * s := by rw [Complex.I_mul_I]; ring
  rw [upperStripCounterexampleG_apply, stripCounterexampleG_apply, harg]

private lemma upperStripCounterexampleH_eq_rot (s : ℂ) :
    upperStripCounterexampleH s = stripCounterexampleH (-Complex.I * s) := by
  have harg : Complex.I * (Real.pi : ℂ) * (-Complex.I * s) = (Real.pi : ℂ) * s := by
    calc Complex.I * (Real.pi : ℂ) * (-Complex.I * s)
        = -(Complex.I * Complex.I) * ((Real.pi : ℂ) * s) := by ring
      _ = (Real.pi : ℂ) * s := by rw [Complex.I_mul_I]; ring
  rw [upperStripCounterexampleH_apply, stripCounterexampleH_apply, harg]

/-- `upperStripCounterexampleG` is entire on `ℂ`. -/
theorem differentiable_upperStripCounterexampleG : Differentiable ℂ upperStripCounterexampleG := by
  rw [upperStripCounterexampleG_def]; fun_prop

/-- `upperStripCounterexampleH` is entire on `ℂ`. -/
theorem differentiable_upperStripCounterexampleH : Differentiable ℂ upperStripCounterexampleH := by
  rw [upperStripCounterexampleH_def]; fun_prop

/-- `upperStripCounterexampleG` and `upperStripCounterexampleH` have equal modulus on `ℝ`. -/
theorem norm_upperStripCounterexampleG_eq_H_real (x : ℝ) :
    ‖upperStripCounterexampleG (x : ℂ)‖ = ‖upperStripCounterexampleH (x : ℂ)‖ := by
  rw [upperStripCounterexampleG_eq_rot, upperStripCounterexampleH_eq_rot,
    show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact norm_stripCounterexampleG_eq_H_imag (-x)

/-- `upperStripCounterexampleG` and `upperStripCounterexampleH` have equal modulus on `i + ℝ`. -/
theorem norm_upperStripCounterexampleG_eq_H_I_add_real (x : ℝ) :
    ‖upperStripCounterexampleG (Complex.I + (x : ℂ))‖ =
      ‖upperStripCounterexampleH (Complex.I + (x : ℂ))‖ := by
  have hrot : -Complex.I * (Complex.I + (x : ℂ)) = 1 + ((-x : ℝ) : ℂ) * Complex.I := by
    calc -Complex.I * (Complex.I + (x : ℂ))
        = -(Complex.I * Complex.I) + ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = 1 + ((-x : ℝ) : ℂ) * Complex.I := by rw [Complex.I_mul_I]; ring
  rw [upperStripCounterexampleG_eq_rot, upperStripCounterexampleH_eq_rot, hrot]
  exact norm_stripCounterexampleG_eq_H_one_add_imag (-x)

/-- `upperStripCounterexampleG` is not a constant multiple of `upperStripCounterexampleH` on
`{s : ℂ | 0 < s.im}`. -/
theorem upperStripCounterexampleG_ne_const_mul_H (c : ℂ) :
    ∃ s : ℂ, 0 < s.im ∧ upperStripCounterexampleG s ≠ c * upperStripCounterexampleH s := by
  obtain ⟨w, hw_re, hw_ne⟩ := stripCounterexampleG_ne_const_mul_H_on_rightHalfPlane c
  refine ⟨Complex.I * w, by simpa using hw_re, ?_⟩
  have hrot : -Complex.I * (Complex.I * w) = w := by
    calc -Complex.I * (Complex.I * w) = -(Complex.I * Complex.I) * w := by ring
      _ = w := by rw [Complex.I_mul_I]; ring
  rwa [upperStripCounterexampleG_eq_rot, upperStripCounterexampleH_eq_rot, hrot]

end StripConformalMap

end Papers.arxiv_2403_16255
