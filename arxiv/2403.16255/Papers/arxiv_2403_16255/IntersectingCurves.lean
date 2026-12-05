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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Sequences

/-!
# Phase Retrieval on Intersecting Curves in the Open Unit Disc

Formalization of Subsection 2.1 (`\label{sec:2.1}`, lines 215–312) of Isabelle Chalendar and
Jonathan R. Partington, *Phase retrieval on circles and lines* (`arXiv:2403.16255`,
`phase_mar27.tex`), proved under standard Lean axioms.

## Main declarations

- `AreLineSegmentsIntersectingAtAngle`, `areLineSegmentsIntersectingAtAngle_def`,
  `areLineSegmentsIntersectingAtAngle_iff`, `AreLineSegmentsIntersectingAtAngle.symm`: symmetric
  geometric predicate asserting that two non-degenerate closed line segments in `ℂ` intersect at
  a point `p` at unoriented angle `θ` via the Euclidean unit-tangent cosine law.
- `AreC1CurvesIntersectingAtAngle`, `areC1CurvesIntersectingAtAngle_def`,
  `areC1CurvesIntersectingAtAngle_iff`, `AreC1CurvesIntersectingAtAngle.symm`: symmetric
  regularity and unit-tangent-angle predicate for two `C¹` curves in `ℂ` intersecting at `t = 0`
  at unoriented angle `θ`.
- `iteratedDeriv_comp_exp_mul_I_im_eq_zero`: real-valuedness of all derivatives at `0` of
  `z ↦ h (z * exp (θ * I))` when `h` is analytic at `0` and real-valued along a nonzero real
  sequence tending to `0` on the ray of angle `θ`.
- `eq_const_mul_of_eqOn_norm_c1Curves`: unimodular rigidity (`f = β * g` on the open unit disc
  for some `β : Circle`) for analytic functions whose moduli agree near the intersection of two
  `C¹` curves meeting at an angle `θ ∈ (0, π / 2]` not in `π * ℚ`.
- `eq_const_mul_of_eqOn_norm_lineSegments`: unimodular rigidity for analytic functions whose
  moduli agree on two line segments in the open unit disc meeting at an angle
  `θ ∈ (0, π / 2)` not in `π * ℚ`.
- `rationalAngleCounterexample_pi_div_two`, `rationalAngleCounterexample`: explicit unimodular
  rational counterexamples showing that irrationality of `θ / π` is sharp for every rational
  angle `(p / q) * π ∈ (0, π / 2]`.
- `eq_const_mul_of_seq_eqOn_norm_lineSegments`, `eq_const_mul_of_seq_eqOn_norm_c1Curves`:
  sequential unimodular rigidity when `‖f‖ = ‖g‖` holds along sequences in two intersecting line
  segments or `C¹` curves converging to their intersection point.
- `intersectingCurves_irrational_nonvacuous`: unconditional non-degenerate joint-hypothesis
  witness for the irrational-angle segment and `C¹` rigidity theorems.

## Source correspondence

- Theorem 2.1 (`\label{thm:first}`, ll. 220–252): `eq_const_mul_of_eqOn_norm_lineSegments`.
- Example 2.2 (`\label{ex:22}`, ll. 254–260): `rationalAngleCounterexample_pi_div_two`,
  `rationalAngleCounterexample`.
- Corollary 2.3 (`\label{cor:c1curves}`, ll. 262–268): `eq_const_mul_of_eqOn_norm_c1Curves`.
- Lemma 2.4 (`\label{lem:little}`, ll. 274–286): `iteratedDeriv_comp_exp_mul_I_im_eq_zero`.
- Corollary 2.5 (unlabelled `\begin{cor}`, ll. 288–309) and sequential `C¹` note (l. 311):
  `eq_const_mul_of_seq_eqOn_norm_lineSegments`, `eq_const_mul_of_seq_eqOn_norm_c1Curves`.
-/

public section

namespace Papers.arxiv_2403_16255

open Filter Function Set Topology
open scoped ComplexConjugate

/-- Two subsets `L₁, L₂ ⊆ ℂ` are non-degenerate closed line segments intersecting at a point `p`
at unoriented angle `θ` if there exist distinct endpoints `x₁ ≠ y₁` and `x₂ ≠ y₂` with
`L₁ = segment ℝ x₁ y₁`, `L₂ = segment ℝ x₂ y₂`, `p ∈ segment ℝ x₁ y₁ ∩ segment ℝ x₂ y₂`,
and `Real.cos θ` equals the absolute Euclidean inner product of their unit direction vectors. -/
def AreLineSegmentsIntersectingAtAngle (L₁ L₂ : Set ℂ) (p : ℂ) (θ : ℝ) : Prop :=
  ∃ x₁ y₁ x₂ y₂ : ℂ,
    x₁ ≠ y₁ ∧ x₂ ≠ y₂ ∧
    L₁ = segment ℝ x₁ y₁ ∧ L₂ = segment ℝ x₂ y₂ ∧
    p ∈ segment ℝ x₁ y₁ ∩ segment ℝ x₂ y₂ ∧
    Real.cos θ =
      |(((y₁ - x₁) / (‖y₁ - x₁‖ : ℂ)) *
        starRingEnd ℂ ((y₂ - x₂) / (‖y₂ - x₂‖ : ℂ))).re|

/-- Unapplied definitional equation for `AreLineSegmentsIntersectingAtAngle`. -/
theorem areLineSegmentsIntersectingAtAngle_def :
    AreLineSegmentsIntersectingAtAngle = fun L₁ L₂ p θ ↦
      ∃ x₁ y₁ x₂ y₂ : ℂ,
        x₁ ≠ y₁ ∧ x₂ ≠ y₂ ∧
        L₁ = segment ℝ x₁ y₁ ∧ L₂ = segment ℝ x₂ y₂ ∧
        p ∈ segment ℝ x₁ y₁ ∩ segment ℝ x₂ y₂ ∧
        Real.cos θ =
          |(((y₁ - x₁) / (‖y₁ - x₁‖ : ℂ)) *
            starRingEnd ℂ ((y₂ - x₂) / (‖y₂ - x₂‖ : ℂ))).re| := by
  ext L₁ L₂ p θ
  rfl

/-- Applied characterization of `AreLineSegmentsIntersectingAtAngle`. -/
@[simp, grind =]
theorem areLineSegmentsIntersectingAtAngle_iff (L₁ L₂ : Set ℂ) (p : ℂ) (θ : ℝ) :
    AreLineSegmentsIntersectingAtAngle L₁ L₂ p θ ↔
      ∃ x₁ y₁ x₂ y₂ : ℂ,
        x₁ ≠ y₁ ∧ x₂ ≠ y₂ ∧
        L₁ = segment ℝ x₁ y₁ ∧ L₂ = segment ℝ x₂ y₂ ∧
        p ∈ segment ℝ x₁ y₁ ∩ segment ℝ x₂ y₂ ∧
        Real.cos θ =
          |(((y₁ - x₁) / (‖y₁ - x₁‖ : ℂ)) *
            starRingEnd ℂ ((y₂ - x₂) / (‖y₂ - x₂‖ : ℂ))).re| :=
  Iff.rfl

/-- Symmetry of `AreLineSegmentsIntersectingAtAngle` in the two line segments. -/
theorem AreLineSegmentsIntersectingAtAngle.symm {L₁ L₂ : Set ℂ} {p : ℂ} {θ : ℝ}
    (h : AreLineSegmentsIntersectingAtAngle L₁ L₂ p θ) :
    AreLineSegmentsIntersectingAtAngle L₂ L₁ p θ := by
  obtain ⟨x₁, y₁, x₂, y₂, hxy₁, hxy₂, hL₁, hL₂, ⟨hp₁, hp₂⟩, hcos⟩ := h
  refine ⟨x₂, y₂, x₁, y₁, hxy₂, hxy₁, hL₂, hL₁, ⟨hp₂, hp₁⟩, ?_⟩
  rw [hcos]
  congr 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Two curves `γ₁, γ₂ : ℝ → ℂ` are `C¹` at `0`, pass through `p` at `0` with nonvanishing
derivatives, and intersect at `p` at unoriented angle `θ` if `ContDiffAt ℝ 1 γ₁ 0`,
`ContDiffAt ℝ 1 γ₂ 0`, `γ₁ 0 = p`, `γ₂ 0 = p`, `deriv γ₁ 0 ≠ 0`, `deriv γ₂ 0 ≠ 0`, and
`Real.cos θ` equals the absolute Euclidean inner product of their unit tangent vectors at `0`. -/
def AreC1CurvesIntersectingAtAngle (γ₁ γ₂ : ℝ → ℂ) (p : ℂ) (θ : ℝ) : Prop :=
  ContDiffAt ℝ 1 γ₁ 0 ∧ ContDiffAt ℝ 1 γ₂ 0 ∧
  γ₁ 0 = p ∧ γ₂ 0 = p ∧
  deriv γ₁ 0 ≠ 0 ∧ deriv γ₂ 0 ≠ 0 ∧
  Real.cos θ =
    |((deriv γ₁ 0 / (‖deriv γ₁ 0‖ : ℂ)) *
      starRingEnd ℂ (deriv γ₂ 0 / (‖deriv γ₂ 0‖ : ℂ))).re|

/-- Unapplied definitional equation for `AreC1CurvesIntersectingAtAngle`. -/
theorem areC1CurvesIntersectingAtAngle_def :
    AreC1CurvesIntersectingAtAngle = fun γ₁ γ₂ p θ ↦
      ContDiffAt ℝ 1 γ₁ 0 ∧ ContDiffAt ℝ 1 γ₂ 0 ∧
      γ₁ 0 = p ∧ γ₂ 0 = p ∧
      deriv γ₁ 0 ≠ 0 ∧ deriv γ₂ 0 ≠ 0 ∧
      Real.cos θ =
        |((deriv γ₁ 0 / (‖deriv γ₁ 0‖ : ℂ)) *
          starRingEnd ℂ (deriv γ₂ 0 / (‖deriv γ₂ 0‖ : ℂ))).re| := by
  ext γ₁ γ₂ p θ
  rfl

/-- Applied characterization of `AreC1CurvesIntersectingAtAngle`. -/
@[simp, grind =]
theorem areC1CurvesIntersectingAtAngle_iff (γ₁ γ₂ : ℝ → ℂ) (p : ℂ) (θ : ℝ) :
    AreC1CurvesIntersectingAtAngle γ₁ γ₂ p θ ↔
      ContDiffAt ℝ 1 γ₁ 0 ∧ ContDiffAt ℝ 1 γ₂ 0 ∧
      γ₁ 0 = p ∧ γ₂ 0 = p ∧
      deriv γ₁ 0 ≠ 0 ∧ deriv γ₂ 0 ≠ 0 ∧
      Real.cos θ =
        |((deriv γ₁ 0 / (‖deriv γ₁ 0‖ : ℂ)) *
          starRingEnd ℂ (deriv γ₂ 0 / (‖deriv γ₂ 0‖ : ℂ))).re| :=
  Iff.rfl

/-- Symmetry of `AreC1CurvesIntersectingAtAngle` in the two curves. -/
theorem AreC1CurvesIntersectingAtAngle.symm {γ₁ γ₂ : ℝ → ℂ} {p : ℂ} {θ : ℝ}
    (h : AreC1CurvesIntersectingAtAngle γ₁ γ₂ p θ) :
    AreC1CurvesIntersectingAtAngle γ₂ γ₁ p θ := by
  obtain ⟨h₁, h₂, hp₁, hp₂, hd₁, hd₂, hcos⟩ := h
  refine ⟨h₂, h₁, hp₂, hp₁, hd₂, hd₁, ?_⟩
  rw [hcos]
  congr 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-! ### Helper lemmas for derivatives along rays and unimodular rigidity -/

private lemma iteratedDeriv_im_eq_zero_of_tendsto_real {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0)
    {a : ℕ → ℝ} (ha₀ : ∀ n, a n ≠ 0) (ha_lim : Tendsto a atTop (nhds 0))
    (ha_im : ∀ n, (H (a n)).im = 0) (k : ℕ) :
    (iteratedDeriv k H 0).im = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨F, hF, hTaylor⟩ := hH.exists_eq_sum_add_pow_mul k
    obtain ⟨G, hG, hFTaylor⟩ := hF.exists_eq_sum_add_pow_mul 1
    have hF0_im : (F 0).im = 0 := by
      have hFn_im : ∀ n, (F (a n)).im = 0 := by
        intro n
        have h1 : H (a n) =
            (∑ i ∈ Finset.range k, ((a n : ℂ) ^ i / (i.factorial : ℂ)) * iteratedDeriv i H 0) +
              (a n : ℂ) ^ k * F (a n) := by
          simpa [smul_eq_mul] using hTaylor (a n)
        have hsum_im :
            (∑ i ∈ Finset.range k,
              ((a n : ℂ) ^ i / (i.factorial : ℂ)) * iteratedDeriv i H 0).im = 0 := by
          rw [Complex.im_sum]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hik : i < k := Finset.mem_range.mp hi
          have hcoeff : ((a n : ℂ) ^ i / (i.factorial : ℂ)) =
              (((a n) ^ i / (i.factorial : ℝ) : ℝ) : ℂ) := by push_cast; rfl
          rw [hcoeff, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ih i hik]
          ring
        have h2 : ((a n : ℂ) ^ k * F (a n)).im = 0 := by
          have := congrArg Complex.im h1
          rw [ha_im n, Complex.add_im, hsum_im, zero_add] at this
          exact this.symm
        have hpow : ((a n : ℂ) ^ k) = (((a n) ^ k : ℝ) : ℂ) := by push_cast; rfl
        rw [hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h2
        exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero k (ha₀ n))
      have h1_lim : Tendsto (fun n ↦ (a n : ℂ)) atTop (nhds 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp ha_lim
      have hcont : Tendsto (fun n ↦ (F (a n)).im) atTop (nhds (F 0).im) :=
        (Complex.continuous_im.tendsto (F 0)).comp (hF.continuousAt.tendsto.comp h1_lim)
      simp only [hFn_im] at hcont
      exact (tendsto_const_nhds_iff.mp hcont).symm
    let P : ℂ → ℂ := fun z ↦
      (∑ i ∈ Finset.range k, (z ^ i / (i.factorial : ℂ)) * iteratedDeriv i H 0) + z ^ k * F 0
    have hP_an : AnalyticAt ℂ P 0 := by
      dsimp [P]
      fun_prop
    have hdiff_eq : ∀ z, H z - P z = z ^ (k + 1) * G z := by
      intro z
      have hz1 := hTaylor z
      have hz2 := hFTaylor z
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, smul_eq_mul, iteratedDeriv_zero] at hz1 hz2
      dsimp [P]
      rw [hz1, hz2]
      ring
    have hord : ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ H z - P z) 0 := by
      rw [natCast_le_analyticOrderAt (hH.fun_sub hP_an)]
      exact ⟨G, hG, Filter.Eventually.of_forall fun z ↦ by simpa [smul_eq_mul] using hdiff_eq z⟩
    have hderiv_diff : iteratedDeriv k (fun z ↦ H z - P z) 0 = 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hH.fun_sub hP_an)).mp hord k
        (Nat.lt_succ_self k)
    have hderiv_sub :
        iteratedDeriv k (fun z ↦ H z - P z) 0 = iteratedDeriv k H 0 - iteratedDeriv k P 0 :=
      iteratedDeriv_fun_sub hH.contDiffAt hP_an.contDiffAt
    have hderiv_P : iteratedDeriv k P 0 = (k.factorial : ℂ) * F 0 := by
      dsimp [P]
      have h1 : AnalyticAt ℂ
          (fun z : ℂ ↦
            ∑ i ∈ Finset.range k, (z ^ i / (i.factorial : ℂ)) * iteratedDeriv i H 0) 0 := by
        fun_prop
      have h2 : AnalyticAt ℂ (fun z : ℂ ↦ z ^ k * F 0) 0 := by fun_prop
      rw [iteratedDeriv_fun_add h1.contDiffAt h2.contDiffAt]
      have hsum0 :
          iteratedDeriv k
            (fun z : ℂ ↦
              ∑ i ∈ Finset.range k, (z ^ i / (i.factorial : ℂ)) * iteratedDeriv i H 0) 0 = 0 := by
        have hterm_an : ∀ i : ℕ, AnalyticAt ℂ
            (fun z : ℂ ↦ (z ^ i / (i.factorial : ℂ)) * iteratedDeriv i H 0) 0 := fun i ↦ by
          fun_prop
        rw [iteratedDeriv_fun_sum (fun i _ ↦ (hterm_an i).contDiffAt)]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hterm :
            (fun z : ℂ ↦ (z ^ i / (i.factorial : ℂ)) * iteratedDeriv i H 0) =
              ((iteratedDeriv i H 0) / (i.factorial : ℂ)) • fun z : ℂ ↦ z ^ i := by
          ext z; simp [smul_eq_mul]; ring
        have hpow_i : ContDiffAt ℂ k (fun z : ℂ ↦ z ^ i) 0 :=
          (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ z ^ i) 0).contDiffAt
        rw [hterm, iteratedDeriv_const_smul hpow_i, iteratedDeriv_fun_pow_zero,
          ite_eq_right (Nat.ne_of_gt hik), Nat.cast_zero, smul_zero]
      have hlast :
          (fun z : ℂ ↦ z ^ k * F 0) = F 0 • fun z : ℂ ↦ z ^ k := by
        ext z; simp [smul_eq_mul, mul_comm]
      have hpow_k : ContDiffAt ℂ k (fun z : ℂ ↦ z ^ k) 0 :=
        (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ z ^ k) 0).contDiffAt
      rw [hsum0, zero_add, hlast, iteratedDeriv_const_smul hpow_k,
        iteratedDeriv_fun_pow_zero, ite_eq_left rfl, smul_eq_mul, mul_comm]
    have hHk : iteratedDeriv k H 0 = (k.factorial : ℂ) * F 0 := by
      rw [hderiv_sub, hderiv_P, sub_eq_zero] at hderiv_diff
      exact hderiv_diff
    rw [hHk, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, hF0_im]
    ring

/-- If `h : ℂ → ℂ` is analytic at `0`, `θ : ℝ`, and `a : ℕ → ℝ` is a sequence of nonzero real
numbers tending to `0` such that `h (a n * exp (θ * I))` is real for every `n`, then every
iterated derivative of `z ↦ h (z * exp (θ * I))` at `0` is real. -/
theorem iteratedDeriv_comp_exp_mul_I_im_eq_zero (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0)
    (θ : ℝ) (a : ℕ → ℝ) (ha₀ : ∀ n, a n ≠ 0) (ha_lim : Tendsto a atTop (nhds 0))
    (ha_im : ∀ n, (h ((a n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im = 0) :
    ∀ k : ℕ, (iteratedDeriv k (fun z ↦ h (z * Complex.exp ((θ : ℂ) * Complex.I))) 0).im = 0 := by
  let H : ℂ → ℂ := fun z ↦ h (z * Complex.exp ((θ : ℂ) * Complex.I))
  have hH : AnalyticAt ℂ H 0 := by
    refine hh.comp_of_eq ?_ (by simp)
    fun_prop
  exact iteratedDeriv_im_eq_zero_of_tendsto_real hH ha₀ ha_lim ha_im

private lemma norm_one_add_eq_one_iff (z : ℂ) :
    ‖1 + z‖ = 1 ↔ 2 * z.re + ‖z‖ ^ 2 = 0 := by
  have hnn : 0 ≤ ‖1 + z‖ := norm_nonneg _
  have hsq : ‖1 + z‖ = 1 ↔ ‖1 + z‖ ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith⟩
  rw [hsq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  constructor <;> intro h <;> linarith

private lemma re_exp_mul_eq_zero_of_norm_one_add_eventually
    {Φ : ℂ → ℂ} (hΦ : AnalyticAt ℂ Φ 0) {k : ℕ} (hk : 1 ≤ k)
    {u : ℕ → ℂ} (hu₀ : ∀ n, u n ≠ 0) (hu_lim : Tendsto u atTop (nhds 0))
    {α : ℝ}
    (hu_dir : Tendsto (fun n ↦ u n / (‖u n‖ : ℂ)) atTop
      (nhds (Complex.exp ((α : ℂ) * Complex.I))))
    (hnorm : ∀ᶠ n in atTop, ‖1 + u n ^ k * Φ (u n)‖ = 1) :
    (Complex.exp ((k : ℂ) * ((α : ℂ) * Complex.I)) * Φ 0).re = 0 := by
  have hseq_lim :
      Tendsto
        (fun n ↦ 2 * ((u n / (‖u n‖ : ℂ)) ^ k * Φ (u n)).re + ‖u n‖ ^ k * ‖Φ (u n)‖ ^ 2)
        atTop
        (nhds (2 * (Complex.exp ((α : ℂ) * Complex.I) ^ k * Φ 0).re + 0 ^ k * ‖Φ 0‖ ^ 2)) := by
    have h1 : Tendsto (fun n ↦ u n / (‖u n‖ : ℂ)) atTop
        (nhds (Complex.exp ((α : ℂ) * Complex.I))) := hu_dir
    have h2 : Tendsto (fun n ↦ Φ (u n)) atTop (nhds (Φ 0)) :=
      hΦ.continuousAt.tendsto.comp hu_lim
    have h3 : Tendsto (fun n ↦ ‖u n‖) atTop (nhds 0) := by
      simpa using hu_lim.norm
    have h4 : Tendsto (fun n ↦ ((u n / (‖u n‖ : ℂ)) ^ k * Φ (u n)).re) atTop
        (nhds (Complex.exp ((α : ℂ) * Complex.I) ^ k * Φ 0).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp ((h1.pow k).mul h2)
    exact (tendsto_const_nhds.mul h4).add ((h3.pow k).mul ((h2.norm).pow 2))
  have hev_zero :
      ∀ᶠ n in atTop,
        2 * ((u n / (‖u n‖ : ℂ)) ^ k * Φ (u n)).re + ‖u n‖ ^ k * ‖Φ (u n)‖ ^ 2 = 0 := by
    filter_upwards [hnorm] with n hn
    have h0 := (norm_one_add_eq_one_iff _).mp hn
    have hnorm_un : ‖u n‖ ≠ 0 := norm_ne_zero_iff.mpr (hu₀ n)
    have hnorm_un_c : (‖u n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_un
    have hu_split : u n ^ k = ((‖u n‖ ^ k : ℝ) : ℂ) * (u n / (‖u n‖ : ℂ)) ^ k := by
      rw [div_pow, Complex.ofReal_pow, mul_div_cancel₀ _ (pow_ne_zero k hnorm_un_c)]
    have hre_split :
        (u n ^ k * Φ (u n)).re = ‖u n‖ ^ k * ((u n / (‖u n‖ : ℂ)) ^ k * Φ (u n)).re := by
      rw [hu_split, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    have hnorm_split : ‖u n ^ k * Φ (u n)‖ ^ 2 = ‖u n‖ ^ k * (‖u n‖ ^ k * ‖Φ (u n)‖ ^ 2) := by
      rw [norm_mul, norm_pow, mul_pow]
      ring
    rw [hre_split, hnorm_split] at h0
    have hfactor :
        ‖u n‖ ^ k * (2 * ((u n / (‖u n‖ : ℂ)) ^ k * Φ (u n)).re + ‖u n‖ ^ k * ‖Φ (u n)‖ ^ 2) =
          0 := by
      linarith
    exact (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero k hnorm_un)
  have hlim_eq := tendsto_nhds_unique hseq_lim
    (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
  have hzero_pow : (0 : ℝ) ^ k = 0 := zero_pow (by omega)
  rw [hzero_pow, zero_mul, add_zero] at hlim_eq
  have hexp_pow :
      Complex.exp ((α : ℂ) * Complex.I) ^ k = Complex.exp ((k : ℂ) * ((α : ℂ) * Complex.I)) := by
    rw [← Complex.exp_nat_mul]
  rw [hexp_pow] at hlim_eq
  linarith

private lemma exp_two_mul_sub_eq_one_of_re_mul_eq_zero {α₁ α₂ : ℝ} {k : ℕ} {c : ℂ} (hc : c ≠ 0)
    (h1 : (Complex.exp ((k : ℂ) * ((α₁ : ℂ) * Complex.I)) * c).re = 0)
    (h2 : (Complex.exp ((k : ℂ) * ((α₂ : ℂ) * Complex.I)) * c).re = 0) :
    Complex.exp (((2 * k : ℕ) : ℂ) * (((α₂ - α₁ : ℝ) : ℂ) * Complex.I)) = 1 := by
  set w₁ : ℂ := Complex.exp ((k : ℂ) * ((α₁ : ℂ) * Complex.I)) * c
  set w₂ : ℂ := Complex.exp ((k : ℂ) * ((α₂ : ℂ) * Complex.I)) * c
  have hw1_norm : ‖w₁‖ = ‖c‖ := by
    dsimp [w₁]
    have hexp1 : ((k : ℂ) * ((α₁ : ℂ) * Complex.I)) = (((k : ℝ) * α₁ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, hexp1, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hw2_norm : ‖w₂‖ = ‖c‖ := by
    dsimp [w₂]
    have hexp2 : ((k : ℂ) * ((α₂ : ℂ) * Complex.I)) = (((k : ℝ) * α₂ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, hexp2, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hw1_eq : w₁ = (w₁.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [h1]
  have hw2_eq : w₂ = (w₂.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [h2]
  have him_sq : w₂.im ^ 2 = w₁.im ^ 2 := by
    have hn1 : ‖w₁‖ ^ 2 = w₁.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h1]
      ring
    have hn2 : ‖w₂‖ ^ 2 = w₂.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h2]
      ring
    rw [← hn2, ← hn1, hw1_norm, hw2_norm]
  have hw_pm : w₂ = w₁ ∨ w₂ = -w₁ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
    · left; rw [hw2_eq, hw1_eq, him]
    · right; rw [hw2_eq, hw1_eq, him]; push_cast; ring
  have hexp_pm :
      Complex.exp ((k : ℂ) * ((α₂ : ℂ) * Complex.I)) =
        Complex.exp ((k : ℂ) * ((α₁ : ℂ) * Complex.I)) ∨
      Complex.exp ((k : ℂ) * ((α₂ : ℂ) * Complex.I)) =
        -Complex.exp ((k : ℂ) * ((α₁ : ℂ) * Complex.I)) := by
    rcases hw_pm with h | h
    · left; exact mul_right_cancel₀ hc h
    · right
      apply mul_right_cancel₀ hc
      simpa [w₁, w₂, neg_mul] using h
  have hexp_sq :
      Complex.exp ((k : ℂ) * ((α₂ : ℂ) * Complex.I)) ^ 2 =
        Complex.exp ((k : ℂ) * ((α₁ : ℂ) * Complex.I)) ^ 2 := by
    rcases hexp_pm with h | h
    · rw [h]
    · rw [h]; ring
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at hexp_sq
  have hdiv :=
    congrArg (· / Complex.exp (((2 : ℕ) : ℂ) * ((k : ℂ) * ((α₁ : ℂ) * Complex.I)))) hexp_sq
  rw [div_self (Complex.exp_ne_zero _), ← Complex.exp_sub] at hdiv
  have hexp_eq :
      ((2 * k : ℕ) : ℂ) * (((α₂ - α₁ : ℝ) : ℂ) * Complex.I) =
        ((2 : ℕ) : ℂ) * ((k : ℂ) * ((α₂ : ℂ) * Complex.I)) -
          ((2 : ℕ) : ℂ) * ((k : ℂ) * ((α₁ : ℂ) * Complex.I)) := by
    push_cast
    ring
  rwa [hexp_eq]

private lemma exp_nat_mul_ne_one_of_irrational_pi {θ : ℝ}
    (hθ_irrat : ∀ q : ℚ, θ ≠ (q : ℝ) * Real.pi) (s : ℤ) {n : ℕ} (hn : 0 < n) :
    Complex.exp ((n : ℂ) * (((θ + (s : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I)) ≠ 1 := by
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hm' :
      ((n : ℂ) * (((θ + (s : ℝ) * Real.pi : ℝ) : ℂ))) * Complex.I =
        ((m : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by
    calc
      ((n : ℂ) * (((θ + (s : ℝ) * Real.pi : ℝ) : ℂ))) * Complex.I =
          (n : ℂ) * (((θ + (s : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) := by ring
      _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
      _ = ((m : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by ring
  have hm_real_c := mul_right_cancel₀ hI hm'
  have hm_real : (n : ℝ) * (θ + (s : ℝ) * Real.pi) = (m : ℝ) * (2 * Real.pi) := by
    exact_mod_cast hm_real_c
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hq : θ = (((2 * m - (n : ℤ) * s : ℤ) / (n : ℤ) : ℚ) : ℝ) * Real.pi := by
    push_cast
    field_simp [hn_ne]
    linarith
  exact hθ_irrat (((2 * m - (n : ℤ) * s : ℤ) : ℚ) / (n : ℚ)) hq

private lemma exp_nat_mul_ne_one_of_pm_irrational_pi {θ δ : ℝ}
    (hθ_irrat : ∀ q : ℚ, θ ≠ (q : ℝ) * Real.pi) {k : ℤ}
    (hδ : δ = θ + (k : ℝ) * Real.pi ∨ δ = -θ + (k : ℝ) * Real.pi)
    {n : ℕ} (hn : 0 < n) :
    Complex.exp ((n : ℂ) * ((δ : ℂ) * Complex.I)) ≠ 1 := by
  rcases hδ with rfl | rfl
  · exact exp_nat_mul_ne_one_of_irrational_pi hθ_irrat k hn
  · refine exp_nat_mul_ne_one_of_irrational_pi (fun q hq ↦ ?_) k hn
    refine hθ_irrat (-q) ?_
    push_cast
    linarith

private lemma exists_unitDir_angles_of_cos_eq_abs_re {w₁ w₂ : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hcos : Real.cos θ =
      |((w₁ / (‖w₁‖ : ℂ)) * starRingEnd ℂ (w₂ / (‖w₂‖ : ℂ))).re|) :
    ∃ (α₁ α₂ : ℝ) (k : ℤ),
      w₁ / (‖w₁‖ : ℂ) = Complex.exp ((α₁ : ℂ) * Complex.I) ∧
      w₂ / (‖w₂‖ : ℂ) = Complex.exp ((α₂ : ℂ) * Complex.I) ∧
      (α₂ - α₁ = θ + (k : ℝ) * Real.pi ∨ α₂ - α₁ = -θ + (k : ℝ) * Real.pi) := by
  set u₁ : ℂ := w₁ / (‖w₁‖ : ℂ)
  set u₂ : ℂ := w₂ / (‖w₂‖ : ℂ)
  have hu₁_norm : ‖u₁‖ = 1 := by
    dsimp [u₁]
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg w₁), div_self (norm_ne_zero_iff.mpr hw₁)]
  have hu₂_norm : ‖u₂‖ = 1 := by
    dsimp [u₂]
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg w₂), div_self (norm_ne_zero_iff.mpr hw₂)]
  let α₁ : ℝ := u₁.arg
  let α₂ : ℝ := u₂.arg
  have hu₁_exp : u₁ = Complex.exp ((α₁ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I u₁
    rwa [hu₁_norm, Complex.ofReal_one, one_mul, eq_comm] at h
  have hu₂_exp : u₂ = Complex.exp ((α₂ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I u₂
    rwa [hu₂_norm, Complex.ofReal_one, one_mul, eq_comm] at h
  have hre_eq : (u₁ * starRingEnd ℂ u₂).re = Real.cos (α₂ - α₁) := by
    rw [hu₁_exp, hu₂_exp, Complex.exp_mul_I, Complex.exp_mul_I, Real.cos_sub]
    simp only [map_add, map_mul, Complex.conj_I, mul_neg, Complex.mul_re, Complex.add_re,
      Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.conj_re, Complex.neg_re, Complex.conj_im, neg_zero, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.neg_im, sub_neg_eq_add,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    ring
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have habs : |Real.cos (α₂ - α₁)| = Real.cos θ := by
    rw [← hre_eq]
    exact hcos.symm
  rcases (abs_eq hcos_nonneg).mp habs with hpos | hneg
  · rw [Real.cos_eq_cos_iff] at hpos
    obtain ⟨m, hm | hm⟩ := hpos
    · refine ⟨α₁, α₂, -2 * m, hu₁_exp, hu₂_exp, Or.inl ?_⟩
      push_cast; linarith
    · refine ⟨α₁, α₂, 2 * m, hu₁_exp, hu₂_exp, Or.inr ?_⟩
      push_cast; linarith
  · rw [← Real.cos_pi_sub, Real.cos_eq_cos_iff] at hneg
    obtain ⟨m, hm | hm⟩ := hneg
    · refine ⟨α₁, α₂, 1 - 2 * m, hu₁_exp, hu₂_exp, Or.inr ?_⟩
      push_cast; linarith
    · refine ⟨α₁, α₂, 2 * m - 1, hu₁_exp, hu₂_exp, Or.inl ?_⟩
      push_cast; linarith

private lemma eq_const_mul_of_tendsto_unitSecant_eqOn_norm
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    {p : ℂ} (hp : p ∈ Metric.ball (0 : ℂ) 1)
    {α₁ α₂ : ℝ}
    (hα_irrat : ∀ n : ℕ, 0 < n →
      Complex.exp ((n : ℂ) * (((α₂ - α₁ : ℝ) : ℂ) * Complex.I)) ≠ 1)
    {a b : ℕ → ℂ}
    (ha_ball : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1)
    (hb_ball : ∀ n, b n ∈ Metric.ball (0 : ℂ) 1)
    (ha_ne : ∀ n, a n ≠ p)
    (hb_ne : ∀ n, b n ≠ p)
    (ha_lim : Tendsto a atTop (nhds p))
    (hb_lim : Tendsto b atTop (nhds p))
    (ha_dir : Tendsto (fun n ↦ (a n - p) / (‖a n - p‖ : ℂ)) atTop
      (nhds (Complex.exp ((α₁ : ℂ) * Complex.I))))
    (hb_dir : Tendsto (fun n ↦ (b n - p) / (‖b n - p‖ : ℂ)) atTop
      (nhds (Complex.exp ((α₂ : ℂ) * Complex.I))))
    (hnorm : ∀ n, ‖f (a n)‖ = ‖g (a n)‖ ∧ ‖f (b n)‖ = ‖g (b n)‖) :
    ∃ β : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (β : ℂ) * g z := by
  have hball_conn : IsPreconnected (Metric.ball (0 : ℂ) 1) := (convex_ball (0 : ℂ) 1).isPreconnected
  have ha_freq : ∃ᶠ z in 𝓝[≠] p, z ∈ range a := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro U hU
    obtain ⟨n, hn⟩ := (ha_lim.eventually hU).exists
    exact ⟨a n, hn, ⟨n, rfl⟩, ha_ne n⟩
  have hb_freq : ∃ᶠ z in 𝓝[≠] p, z ∈ range b := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro U hU
    obtain ⟨n, hn⟩ := (hb_lim.eventually hU).exists
    exact ⟨b n, hn, ⟨n, rfl⟩, hb_ne n⟩
  by_cases hg_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = 0
  · have hf_freq : ∃ᶠ z in 𝓝[≠] p, f z = 0 := by
      refine ha_freq.mp (Filter.Eventually.of_forall fun z hz ↦ ?_)
      obtain ⟨n, rfl⟩ := hz
      have hgn : g (a n) = 0 := hg_zero (a n) (ha_ball n)
      have hfn : ‖f (a n)‖ = 0 := by rw [(hnorm n).1, hgn, norm_zero]
      exact norm_eq_zero.mp hfn
    have hf_zero : EqOn f 0 (Metric.ball (0 : ℂ) 1) :=
      hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hball_conn hp hf_freq
    refine ⟨1, fun z hz ↦ ?_⟩
    simp [hf_zero hz, hg_zero z hz]
  by_cases hf_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0
  · have hg_freq : ∃ᶠ z in 𝓝[≠] p, g z = 0 := by
      refine hb_freq.mp (Filter.Eventually.of_forall fun z hz ↦ ?_)
      obtain ⟨n, rfl⟩ := hz
      have hfn : f (b n) = 0 := hf_zero (b n) (hb_ball n)
      have hgn : ‖g (b n)‖ = 0 := by rw [← (hnorm n).2, hfn, norm_zero]
      exact norm_eq_zero.mp hgn
    have hg_zero' : EqOn g 0 (Metric.ball (0 : ℂ) 1) :=
      hg.eqOn_zero_of_preconnected_of_frequently_eq_zero hball_conn hp hg_freq
    refine ⟨1, fun z hz ↦ ?_⟩
    simp [hf_zero z hz, hg_zero' hz]
  have hf_ord_ne_top : analyticOrderAt f p ≠ ⊤ := by
    intro htop
    have hev := analyticOrderAt_eq_top.mp htop
    exact hf_zero (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hball_conn hp hev)
  have hg_ord_ne_top : analyticOrderAt g p ≠ ⊤ := by
    intro htop
    have hev := analyticOrderAt_eq_top.mp htop
    exact hg_zero (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hball_conn hp hev)
  obtain ⟨f₁, hf₁_an, hf₁_ne, hf₁_eq⟩ := (hf p hp).analyticOrderAt_ne_top.mp hf_ord_ne_top
  obtain ⟨g₁, hg₁_an, hg₁_ne, hg₁_eq⟩ := (hg p hp).analyticOrderAt_ne_top.mp hg_ord_ne_top
  set N₁ : ℕ := analyticOrderNatAt f p
  set N₂ : ℕ := analyticOrderNatAt g p
  have hN_eq : N₁ = N₂ := by
    by_contra hne
    have hev_eq : ∀ᶠ n in atTop,
        ‖a n - p‖ ^ N₁ * ‖f₁ (a n)‖ = ‖a n - p‖ ^ N₂ * ‖g₁ (a n)‖ := by
      filter_upwards [ha_lim.eventually hf₁_eq, ha_lim.eventually hg₁_eq] with n hfn hgn
      have h1 : ‖f (a n)‖ = ‖a n - p‖ ^ N₁ * ‖f₁ (a n)‖ := by
        rw [hfn, smul_eq_mul, norm_mul, norm_pow]
      have h2 : ‖g (a n)‖ = ‖a n - p‖ ^ N₂ * ‖g₁ (a n)‖ := by
        rw [hgn, smul_eq_mul, norm_mul, norm_pow]
      rw [← h1, ← h2, (hnorm n).1]
    rcases lt_trichotomy N₁ N₂ with hlt | heq | hgt
    · have hlim_lhs : Tendsto (fun n ↦ ‖f₁ (a n)‖) atTop (nhds ‖f₁ p‖) :=
        (hf₁_an.continuousAt.norm.tendsto).comp ha_lim
      have hlim_rhs : Tendsto (fun n ↦ ‖a n - p‖ ^ (N₂ - N₁) * ‖g₁ (a n)‖) atTop (nhds 0) := by
        have hsub0 : Tendsto (fun n ↦ ‖a n - p‖) atTop (nhds 0) := by
          simpa using (ha_lim.sub_const p).norm
        simpa [zero_pow (Nat.sub_ne_zero_of_lt hlt)] using
          (hsub0.pow (N₂ - N₁)).mul ((hg₁_an.continuousAt.norm.tendsto).comp ha_lim)
      have hev_div : ∀ᶠ n in atTop, ‖f₁ (a n)‖ = ‖a n - p‖ ^ (N₂ - N₁) * ‖g₁ (a n)‖ := by
        filter_upwards [hev_eq] with n hn
        have hpos : 0 < ‖a n - p‖ ^ N₁ := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ha_ne n))) _
        have hpow : ‖a n - p‖ ^ N₂ = ‖a n - p‖ ^ N₁ * ‖a n - p‖ ^ (N₂ - N₁) := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le]
        rw [hpow, mul_assoc] at hn
        exact mul_left_cancel₀ hpos.ne' hn
      have hcontra := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (hev_div.mono fun _ h ↦ h.symm))
      exact hf₁_ne (norm_eq_zero.mp hcontra)
    · exact absurd heq hne
    · have hlim_rhs : Tendsto (fun n ↦ ‖g₁ (a n)‖) atTop (nhds ‖g₁ p‖) :=
        (hg₁_an.continuousAt.norm.tendsto).comp ha_lim
      have hlim_lhs : Tendsto (fun n ↦ ‖a n - p‖ ^ (N₁ - N₂) * ‖f₁ (a n)‖) atTop (nhds 0) := by
        have hsub0 : Tendsto (fun n ↦ ‖a n - p‖) atTop (nhds 0) := by
          simpa using (ha_lim.sub_const p).norm
        simpa [zero_pow (Nat.sub_ne_zero_of_lt hgt)] using
          (hsub0.pow (N₁ - N₂)).mul ((hf₁_an.continuousAt.norm.tendsto).comp ha_lim)
      have hev_div : ∀ᶠ n in atTop, ‖a n - p‖ ^ (N₁ - N₂) * ‖f₁ (a n)‖ = ‖g₁ (a n)‖ := by
        filter_upwards [hev_eq] with n hn
        have hpos : 0 < ‖a n - p‖ ^ N₂ := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ha_ne n))) _
        have hpow : ‖a n - p‖ ^ N₁ = ‖a n - p‖ ^ N₂ * ‖a n - p‖ ^ (N₁ - N₂) := by
          rw [← pow_add, Nat.add_sub_of_le hgt.le]
        rw [hpow, mul_assoc] at hn
        exact mul_left_cancel₀ hpos.ne' hn
      have hcontra := tendsto_nhds_unique hlim_rhs (hlim_lhs.congr' hev_div)
      exact hg₁_ne (norm_eq_zero.mp hcontra)
  let h : ℂ → ℂ := fun z ↦ f₁ z / g₁ z
  have hh_an : AnalyticAt ℂ h p := hf₁_an.div hg₁_an hg₁_ne
  have hhp_ne : h p ≠ 0 := div_ne_zero hf₁_ne hg₁_ne
  have ha_h_norm : ∀ᶠ n in atTop, ‖h (a n)‖ = 1 := by
    filter_upwards [ha_lim.eventually hf₁_eq, ha_lim.eventually hg₁_eq,
      ha_lim.eventually (hg₁_an.continuousAt.eventually_ne hg₁_ne)] with n hfn hgn hg1n
    have h1 : ‖a n - p‖ ^ N₁ * ‖f₁ (a n)‖ = ‖a n - p‖ ^ N₁ * ‖g₁ (a n)‖ := by
      have hfa : ‖f (a n)‖ = ‖a n - p‖ ^ N₁ * ‖f₁ (a n)‖ := by
        rw [hfn, smul_eq_mul, norm_mul, norm_pow]
      have hga : ‖g (a n)‖ = ‖a n - p‖ ^ N₁ * ‖g₁ (a n)‖ := by
        rw [hgn, hN_eq, smul_eq_mul, norm_mul, norm_pow]
      rw [← hfa, ← hga, (hnorm n).1]
    have hpos : ‖a n - p‖ ^ N₁ ≠ 0 :=
      pow_ne_zero N₁ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ha_ne n)))
    have hfg1 : ‖f₁ (a n)‖ = ‖g₁ (a n)‖ := mul_left_cancel₀ hpos h1
    dsimp [h]
    rw [norm_div, hfg1, div_self (norm_ne_zero_iff.mpr hg1n)]
  have hb_h_norm : ∀ᶠ n in atTop, ‖h (b n)‖ = 1 := by
    filter_upwards [hb_lim.eventually hf₁_eq, hb_lim.eventually hg₁_eq,
      hb_lim.eventually (hg₁_an.continuousAt.eventually_ne hg₁_ne)] with n hfn hgn hg1n
    have h1 : ‖b n - p‖ ^ N₁ * ‖f₁ (b n)‖ = ‖b n - p‖ ^ N₁ * ‖g₁ (b n)‖ := by
      have hfb : ‖f (b n)‖ = ‖b n - p‖ ^ N₁ * ‖f₁ (b n)‖ := by
        rw [hfn, smul_eq_mul, norm_mul, norm_pow]
      have hgb : ‖g (b n)‖ = ‖b n - p‖ ^ N₁ * ‖g₁ (b n)‖ := by
        rw [hgn, hN_eq, smul_eq_mul, norm_mul, norm_pow]
      rw [← hfb, ← hgb, (hnorm n).2]
    have hpos : ‖b n - p‖ ^ N₁ ≠ 0 :=
      pow_ne_zero N₁ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hb_ne n)))
    have hfg1 : ‖f₁ (b n)‖ = ‖g₁ (b n)‖ := mul_left_cancel₀ hpos h1
    dsimp [h]
    rw [norm_div, hfg1, div_self (norm_ne_zero_iff.mpr hg1n)]
  have hhp_norm : ‖h p‖ = 1 := by
    have hlim := (hh_an.continuousAt.norm.tendsto).comp ha_lim
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (ha_h_norm.mono fun _ h ↦ h.symm))
  let H : ℂ → ℂ := fun w ↦ h (p + w) / h p
  have hH_an : AnalyticAt ℂ H 0 := by
    have hcomp : AnalyticAt ℂ (fun w ↦ h (p + w)) 0 :=
      hh_an.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero p)
    exact hcomp.div analyticAt_const hhp_ne
  have hH0 : H 0 = 1 := by
    dsimp [H]
    rw [add_zero, div_self hhp_ne]
  have hH_ev_one : ∀ᶠ w in 𝓝 0, H w - 1 = 0 := by
    by_contra hnot
    have hord_ne_top : analyticOrderAt (H - fun _ ↦ 1) 0 ≠ ⊤ := by
      rwa [ne_eq, analyticOrderAt_eq_top]
    obtain ⟨Φ, hΦ_an, hΦ0, hΦ_eq⟩ :=
      (hH_an.sub analyticAt_const).analyticOrderAt_ne_top.mp hord_ne_top
    set k : ℕ := analyticOrderNatAt (H - fun _ ↦ 1) 0
    have hk_pos : 1 ≤ k := by
      have h0 : (H - fun _ : ℂ ↦ (1 : ℂ)) 0 = 0 := sub_eq_zero.mpr hH0
      have hne0 : analyticOrderAt (H - fun _ : ℂ ↦ (1 : ℂ)) 0 ≠ 0 :=
        (hH_an.sub analyticAt_const).analyticOrderAt_ne_zero.mpr h0
      have hcast : (k : ℕ∞) = analyticOrderAt (H - fun _ : ℂ ↦ (1 : ℂ)) 0 :=
        Nat.cast_analyticOrderNatAt hord_ne_top
      have hk0 : k ≠ 0 := by
        intro hk0
        rw [hk0, Nat.cast_zero] at hcast
        exact hne0 hcast.symm
      omega
    have hH_expand : ∀ᶠ w in 𝓝 0, H w = 1 + w ^ k * Φ w := by
      filter_upwards [hΦ_eq] with w hw
      have hw' : H w - 1 = w ^ k * Φ w := by
        simpa [k, smul_eq_mul] using hw
      linear_combination hw'
    let u : ℕ → ℂ := fun n ↦ a n - p
    let v : ℕ → ℂ := fun n ↦ b n - p
    have hu_lim : Tendsto u atTop (nhds 0) := by
      simpa [u] using ha_lim.sub_const p
    have hv_lim : Tendsto v atTop (nhds 0) := by
      simpa [v] using hb_lim.sub_const p
    have hu_norm : ∀ᶠ n in atTop, ‖1 + u n ^ k * Φ (u n)‖ = 1 := by
      filter_upwards [hu_lim.eventually hH_expand, ha_h_norm] with n hHn han
      rw [← hHn]
      dsimp [H, u]
      rw [add_sub_cancel, norm_div, han, hhp_norm, div_one]
    have hv_norm : ∀ᶠ n in atTop, ‖1 + v n ^ k * Φ (v n)‖ = 1 := by
      filter_upwards [hv_lim.eventually hH_expand, hb_h_norm] with n hHn hbn
      rw [← hHn]
      dsimp [H, v]
      rw [add_sub_cancel, norm_div, hbn, hhp_norm, div_one]
    have hre1 := re_exp_mul_eq_zero_of_norm_one_add_eventually hΦ_an hk_pos
      (fun n ↦ sub_ne_zero.mpr (ha_ne n)) hu_lim ha_dir hu_norm
    have hre2 := re_exp_mul_eq_zero_of_norm_one_add_eventually hΦ_an hk_pos
      (fun n ↦ sub_ne_zero.mpr (hb_ne n)) hv_lim hb_dir hv_norm
    have hexp1 := exp_two_mul_sub_eq_one_of_re_mul_eq_zero hΦ0 hre1 hre2
    exact hα_irrat (2 * k) (by omega) hexp1
  have hfg_ev : ∀ᶠ z in 𝓝 p, f z = h p * g z := by
    have hh_ev : ∀ᶠ z in 𝓝 p, h z = h p := by
      have hmap : Tendsto (fun z : ℂ ↦ z - p) (𝓝 p) (nhds 0) := by
        have h0 : Tendsto (fun z : ℂ ↦ z - p) (𝓝 p) (nhds (p - p)) := tendsto_id.sub_const p
        rwa [sub_self] at h0
      filter_upwards [hmap.eventually hH_ev_one] with z hz
      dsimp [H] at hz
      rw [add_sub_cancel, sub_eq_zero, div_eq_iff hhp_ne, one_mul] at hz
      exact hz
    filter_upwards [hh_ev, hf₁_eq, hg₁_eq,
      hg₁_an.continuousAt.eventually_ne hg₁_ne] with z hhz hfz hgz hg1z
    dsimp [h] at hhz
    rw [div_eq_iff hg1z] at hhz
    rw [hfz, hgz, smul_eq_mul, smul_eq_mul, hN_eq, hhz]
    ring
  have hfg_ball : EqOn f (fun z ↦ h p * g z) (Metric.ball (0 : ℂ) 1) :=
    hf.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const.mul hg) hball_conn hp hfg_ev
  refine ⟨⟨h p, mem_sphere_zero_iff_norm.2 hhp_norm⟩, fun z hz ↦ hfg_ball hz⟩

/-! ### Intersecting C¹ curves -/

private lemma tendsto_unitSecant_of_contDiffAt {γ : ℝ → ℂ} {p : ℂ} {α : ℝ}
    (hγ_c1 : ContDiffAt ℝ 1 γ 0) (hγ0 : γ 0 = p)
    (hγ_dir : deriv γ 0 / (‖deriv γ 0‖ : ℂ) = Complex.exp ((α : ℂ) * Complex.I))
    {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n) (ht_lim : Tendsto t atTop (nhds 0)) :
    (∀ᶠ n in atTop, γ (t n) ≠ p) ∧
      Tendsto (fun n ↦ (γ (t n) - p) / (‖γ (t n) - p‖ : ℂ)) atTop
        (nhds (Complex.exp ((α : ℂ) * Complex.I))) := by
  have hderiv : HasDerivAt γ (deriv γ 0) 0 :=
    (hγ_c1.differentiableAt one_ne_zero).hasDerivAt
  have hderiv_ne : deriv γ 0 ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hγ_dir
    exact Complex.exp_ne_zero _ hγ_dir.symm
  have hslope : Tendsto (fun n ↦ (t n : ℂ)⁻¹ * (γ (t n) - p)) atTop (nhds (deriv γ 0)) := by
    have h0 := hderiv.tendsto_slope_zero
    have hcomp := h0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
      (Filter.Eventually.of_forall fun n ↦ (ht_pos n).ne'))
    refine hcomp.congr fun n ↦ ?_
    simp [hγ0, Complex.real_smul, mul_comm]
  have hev_ne : ∀ᶠ n in atTop, γ (t n) ≠ p := by
    filter_upwards [hslope.eventually_ne hderiv_ne] with n hn
    intro hnp
    apply hn
    simp [hnp]
  have hunit : Tendsto (fun n ↦ (γ (t n) - p) / (‖γ (t n) - p‖ : ℂ)) atTop
      (nhds (Complex.exp ((α : ℂ) * Complex.I))) := by
    have hnorm_lim : Tendsto (fun n ↦ ‖(t n : ℂ)⁻¹ * (γ (t n) - p)‖) atTop (nhds ‖deriv γ 0‖) :=
      hslope.norm
    have hdiv : Tendsto
        (fun n ↦ ((t n : ℂ)⁻¹ * (γ (t n) - p)) / (‖(t n : ℂ)⁻¹ * (γ (t n) - p)‖ : ℂ))
        atTop (nhds (deriv γ 0 / (‖deriv γ 0‖ : ℂ))) :=
      hslope.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hnorm_lim)
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hderiv_ne))
    rw [hγ_dir] at hdiv
    refine hdiv.congr fun n ↦ ?_
    have htn : (t n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos n).ne'
    have htn_norm : ‖(t n : ℂ)‖ = t n := by
      rw [Complex.norm_real, Real.norm_of_nonneg (ht_pos n).le]
    rw [norm_mul, norm_inv, htn_norm, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp [htn]
  exact ⟨hev_ne, hunit⟩

private lemma exists_subseq_tendsto_unitSecant_of_contDiffAt {γ : ℝ → ℂ} {p : ℂ} {α : ℝ}
    (hγ_c1 : ContDiffAt ℝ 1 γ 0) (hγ0 : γ 0 = p)
    (hγ_dir : deriv γ 0 / (‖deriv γ 0‖ : ℂ) = Complex.exp ((α : ℂ) * Complex.I))
    {t : ℕ → ℝ} (ht_ne : ∀ n, t n ≠ 0) (ht_lim : Tendsto t atTop (nhds 0)) :
    ∃ (φ : ℕ → ℕ) (s : ℤ),
      StrictMono φ ∧ (s = 0 ∨ s = 1) ∧
      (∀ n, γ (t (φ n)) ≠ p) ∧
      Tendsto (fun n ↦ (γ (t (φ n)) - p) / (‖γ (t (φ n)) - p‖ : ℂ)) atTop
        (nhds (Complex.exp (((α + (s : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I))) := by
  by_cases hfreq : ∃ᶠ n in atTop, 0 < t n
  · obtain ⟨φ, hφ_mono, hφ_pos⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨hev, hunit⟩ :=
      tendsto_unitSecant_of_contDiffAt hγ_c1 hγ0 hγ_dir hφ_pos (ht_lim.comp hφ_mono.tendsto_atTop)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨fun n ↦ φ (n + N), 0, fun a b hab ↦ hφ_mono (Nat.add_lt_add_right hab N),
      Or.inl rfl, fun n ↦ hN (n + N) (Nat.le_add_left N n), ?_⟩
    rw [Int.cast_zero, zero_mul, add_zero]
    exact hunit.comp (tendsto_add_atTop_nat N)
  · have hev_neg : ∀ᶠ n in atTop, t n < 0 := by
      rw [Filter.not_frequently] at hfreq
      filter_upwards [hfreq] with n hn
      exact (lt_or_gt_of_ne (ht_ne n)).resolve_right hn
    obtain ⟨φ, hφ_mono, hφ_neg⟩ := extraction_of_frequently_atTop hev_neg.frequently
    let γ_neg : ℝ → ℂ := γ ∘ Neg.neg
    let u : ℕ → ℝ := fun n ↦ -t (φ n)
    have hu_pos : ∀ n, 0 < u n := fun n ↦ neg_pos.mpr (hφ_neg n)
    have hu_lim : Tendsto u atTop (nhds 0) := by
      simpa [u] using (ht_lim.comp hφ_mono.tendsto_atTop).neg
    have hγ_neg_c1 : ContDiffAt ℝ 1 γ_neg 0 := by
      have h0 : ContDiffAt ℝ 1 γ (-0) := by simpa only [neg_zero] using hγ_c1
      exact h0.comp (0 : ℝ) contDiff_neg.contDiffAt
    have hγ_neg_deriv : deriv γ_neg 0 = -deriv γ 0 := by
      have hd0 : HasDerivAt γ (deriv γ 0) (-0) := by
        simpa only [neg_zero] using (hγ_c1.differentiableAt one_ne_zero).hasDerivAt
      have hd : HasDerivAt γ_neg (-deriv γ 0) 0 := by
        have h1 := hd0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        rwa [neg_one_smul] at h1
      exact hd.deriv
    have hγ_neg_dir :
        deriv γ_neg 0 / (‖deriv γ_neg 0‖ : ℂ) =
          Complex.exp (((α + Real.pi : ℝ) : ℂ) * Complex.I) := by
      rw [hγ_neg_deriv, norm_neg, neg_div, hγ_dir, Complex.ofReal_add, add_mul, Complex.exp_add,
        Complex.exp_pi_mul_I, mul_neg_one]
    have hγ_neg0 : γ_neg 0 = p := by simp [γ_neg, hγ0]
    obtain ⟨hev, hunit⟩ :=
      tendsto_unitSecant_of_contDiffAt hγ_neg_c1 hγ_neg0 hγ_neg_dir hu_pos hu_lim
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨fun n ↦ φ (n + N), 1, fun a b hab ↦ hφ_mono (Nat.add_lt_add_right hab N),
      Or.inr rfl, fun n ↦ ?_, ?_⟩
    · simpa [γ_neg, u] using hN (n + N) (Nat.le_add_left N n)
    · rw [Int.cast_one, one_mul]
      refine (hunit.comp (tendsto_add_atTop_nat N)).congr fun n ↦ ?_
      simp [γ_neg, u]

/-- If `f, g : ℂ → ℂ` are analytic on the open unit disc `Metric.ball 0 1`, `γ₁, γ₂ : ℝ → ℂ` are
`C¹` curves intersecting at `p ∈ Metric.ball 0 1` at an angle `θ ∈ (0, π / 2]` not in `π * ℚ`,
and `‖f (γ₁ t)‖ = ‖g (γ₁ t)‖` and `‖f (γ₂ t)‖ = ‖g (γ₂ t)‖` for all `t ∈ (-δ, δ)` for some
`δ > 0`, then `f = β * g` on `Metric.ball 0 1` for some unimodular constant `β : Circle`. -/
theorem eq_const_mul_of_eqOn_norm_c1Curves (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (γ₁ γ₂ : ℝ → ℂ) (p : ℂ) (θ : ℝ)
    (hp : p ∈ Metric.ball (0 : ℂ) 1)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2))
    (hθ_irrat : ∀ q : ℚ, θ ≠ (q : ℝ) * Real.pi)
    (hγ : AreC1CurvesIntersectingAtAngle γ₁ γ₂ p θ)
    (hnorm : ∃ δ > 0, ∀ t ∈ Set.Ioo (-δ) δ,
      γ₁ t ∈ Metric.ball (0 : ℂ) 1 ∧ γ₂ t ∈ Metric.ball (0 : ℂ) 1 ∧
      ‖f (γ₁ t)‖ = ‖g (γ₁ t)‖ ∧ ‖f (γ₂ t)‖ = ‖g (γ₂ t)‖) :
    ∃ β : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (β : ℂ) * g z := by
  obtain ⟨hγ₁_c1, hγ₂_c1, hγ₁0, hγ₂0, hd₁, hd₂, hcos⟩ := hγ
  obtain ⟨α₁, α₂, k, hdir₁, hdir₂, hα_sub⟩ :=
    exists_unitDir_angles_of_cos_eq_abs_re hd₁ hd₂ ⟨hθ.1.le, hθ.2⟩ hcos
  obtain ⟨δ, hδ_pos, hδ⟩ := hnorm
  let t : ℕ → ℝ := fun n ↦ δ / ((n + 2 : ℕ) : ℝ)
  have ht_pos : ∀ n, 0 < t n := fun n ↦ div_pos hδ_pos (by positivity)
  have ht_lt : ∀ n, t n < δ := fun n ↦ by
    dsimp [t]
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    nlinarith
  have ht_lim : Tendsto t atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  obtain ⟨hev₁, hunit₁⟩ := tendsto_unitSecant_of_contDiffAt hγ₁_c1 hγ₁0 hdir₁ ht_pos ht_lim
  obtain ⟨hev₂, hunit₂⟩ := tendsto_unitSecant_of_contDiffAt hγ₂_c1 hγ₂0 hdir₂ ht_pos ht_lim
  rw [Filter.eventually_atTop] at hev₁ hev₂
  obtain ⟨N₁, hN₁⟩ := hev₁
  obtain ⟨N₂, hN₂⟩ := hev₂
  let N : ℕ := max N₁ N₂
  have hshift : Tendsto (fun n ↦ n + N) atTop atTop := tendsto_add_atTop_nat N
  have ht_mem : ∀ n, t (n + N) ∈ Set.Ioo (-δ) δ := fun n ↦
    ⟨by linarith [ht_pos (n + N)], ht_lt (n + N)⟩
  have hα_irrat : ∀ n : ℕ, 0 < n →
      Complex.exp ((n : ℂ) * (((α₂ - α₁ : ℝ) : ℂ) * Complex.I)) ≠ 1 :=
    fun _ hn ↦ exp_nat_mul_ne_one_of_pm_irrational_pi hθ_irrat hα_sub hn
  have ha_lim : Tendsto (fun n ↦ γ₁ (t (n + N))) atTop (nhds p) := by
    have h1 := hγ₁_c1.continuousAt.tendsto.comp (ht_lim.comp hshift)
    rwa [hγ₁0] at h1
  have hb_lim : Tendsto (fun n ↦ γ₂ (t (n + N))) atTop (nhds p) := by
    have h2 := hγ₂_c1.continuousAt.tendsto.comp (ht_lim.comp hshift)
    rwa [hγ₂0] at h2
  exact eq_const_mul_of_tendsto_unitSecant_eqOn_norm hf hg hp hα_irrat
    (fun n ↦ (hδ _ (ht_mem n)).1)
    (fun n ↦ (hδ _ (ht_mem n)).2.1)
    (fun n ↦ hN₁ (n + N) (le_trans (le_max_left _ _) (Nat.le_add_left _ _)))
    (fun n ↦ hN₂ (n + N) (le_trans (le_max_right _ _) (Nat.le_add_left _ _)))
    ha_lim
    hb_lim
    (hunit₁.comp hshift)
    (hunit₂.comp hshift)
    (fun n ↦ ⟨(hδ _ (ht_mem n)).2.2.1, (hδ _ (ht_mem n)).2.2.2⟩)

/-! ### Sharpness counterexamples for rational multiples of `π` -/

private lemma analyticOnNhd_rational_mobius (q : ℕ) (c : ℝ) (hc : 1 < |c|) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ (z ^ (2 * q) - (c : ℂ) * Complex.I) /
      (z ^ (2 * q) + (c : ℂ) * Complex.I)) (Metric.ball 0 1) := by
  intro z hz
  have hden : z ^ (2 * q) + (c : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have heq : z ^ (2 * q) = -((c : ℂ) * Complex.I) := eq_neg_of_add_eq_zero_left h0
    have hnorm := congrArg norm heq
    rw [norm_pow, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one] at hnorm
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hpow_le : ‖z‖ ^ (2 * q) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_lt.le
    linarith
  fun_prop (disch := assumption)

private lemma norm_rational_mobius_of_pow_im_eq_zero (q : ℕ) (c : ℝ) (hc : c ≠ 0) (z : ℂ)
    (hz_im : (z ^ (2 * q)).im = 0) :
    ‖(z ^ (2 * q) - (c : ℂ) * Complex.I) / (z ^ (2 * q) + (c : ℂ) * Complex.I)‖ = 1 := by
  set w : ℂ := z ^ (2 * q)
  have hden : w + (c : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [hz_im, hc] at him
  have hconj : starRingEnd ℂ (w + (c : ℂ) * Complex.I) = w - (c : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hz_im, sub_eq_add_neg]
  rw [norm_div, ← hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hden)]

private lemma not_exists_circle_mul_rational_mobius (q : ℕ) (hq : 1 ≤ q) :
    ∀ β : Circle, ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (z ^ (2 * q) - 2 * Complex.I) / (z ^ (2 * q) + 2 * Complex.I) =
        (β : ℂ) * ((z ^ (2 * q) - 3 * Complex.I) / (z ^ (2 * q) + 3 * Complex.I)) := by
  intro β hβ
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have h0 := hβ 0 h0_mem
  have h0_pow : (0 : ℂ) ^ (2 * q) = 0 := zero_pow (by omega)
  rw [h0_pow, zero_sub, zero_add, zero_sub, zero_add] at h0
  have hd20 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hd30 : (3 : ℂ) * Complex.I ≠ 0 := mul_ne_zero three_ne_zero Complex.I_ne_zero
  have hL : (-((2 : ℂ) * Complex.I)) / ((2 : ℂ) * Complex.I) = -1 := neg_div_self hd20
  have hR : (-((3 : ℂ) * Complex.I)) / ((3 : ℂ) * Complex.I) = -1 := neg_div_self hd30
  have h0' : (-1 : ℂ) = (β : ℂ) * (-1) := by simpa [hL, hR] using h0
  have hβ1 : (β : ℂ) = 1 := by
    calc
      (β : ℂ) = -((β : ℂ) * (-1)) := by ring
      _ = -(-1) := by rw [← h0']
      _ = 1 := neg_neg 1
  have hhalf_mem : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hhalf := hβ (1 / 2 : ℂ) hhalf_mem
  rw [hβ1, one_mul] at hhalf
  set r : ℂ := (1 / 2 : ℂ) ^ (2 * q)
  have hr_ne : r ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdr2 : r + 2 * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have hr_re : r.re = (1 / 2 : ℝ) ^ (2 * q) := by
      have : r = (((1 / 2 : ℝ) ^ (2 * q) : ℝ) : ℂ) := by dsimp [r]; push_cast; rfl
      rw [this, Complex.ofReal_re]
    simp [hr_re] at hre
  have hdr3 : r + 3 * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have hr_re : r.re = (1 / 2 : ℝ) ^ (2 * q) := by
      have : r = (((1 / 2 : ℝ) ^ (2 * q) : ℝ) : ℂ) := by dsimp [r]; push_cast; rfl
      rw [this, Complex.ofReal_re]
    simp [hr_re] at hre
  rw [div_eq_div_iff hdr2 hdr3] at hhalf
  have hdiff : 2 * r * Complex.I = 0 := by linear_combination hhalf
  exact mul_ne_zero (mul_ne_zero two_ne_zero hr_ne) Complex.I_ne_zero hdiff

/-- The rational functions `f(z) = (z^2 - 2i)/(z^2 + 2i)` and `g(z) = (z^2 - 3i)/(z^2 + 3i)` are
analytic on the open unit disc `Metric.ball 0 1`, have modulus `1` everywhere on the orthogonal
segments `segment ℝ (-1) 1 ∪ segment ℝ (-I) I`, yet differ by no unimodular constant `β : Circle`
on `Metric.ball 0 1`. -/
theorem rationalAngleCounterexample_pi_div_two :
    let f : ℂ → ℂ := fun z ↦ (z ^ 2 - 2 * Complex.I) / (z ^ 2 + 2 * Complex.I)
    let g : ℂ → ℂ := fun z ↦ (z ^ 2 - 3 * Complex.I) / (z ^ 2 + 3 * Complex.I)
    AnalyticOnNhd ℂ f (Metric.ball 0 1) ∧
    AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧
    (∀ z ∈ segment ℝ (-1 : ℂ) 1 ∪ segment ℝ (-Complex.I) Complex.I,
      ‖f z‖ = 1 ∧ ‖g z‖ = 1) ∧
    ∀ β : Circle, ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (β : ℂ) * g z := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using analyticOnNhd_rational_mobius 1 2 (by norm_num)
  · simpa using analyticOnNhd_rational_mobius 1 3 (by norm_num)
  · intro z hz
    have hz_im : (z ^ 2).im = 0 := by
      rcases hz with ⟨a, b, _, _, _, rfl⟩ | ⟨a, b, _, _, _, rfl⟩
      · have hz_real : a • (-1 : ℂ) + b • (1 : ℂ) = ((b - a : ℝ) : ℂ) := by
          simp only [Complex.real_smul]; push_cast; ring
        rw [hz_real, ← Complex.ofReal_pow, Complex.ofReal_im]
      · have hz_imag : a • (-Complex.I) + b • Complex.I = ((b - a : ℝ) : ℂ) * Complex.I := by
          simp only [Complex.real_smul]; push_cast; ring
        rw [hz_imag, mul_pow, Complex.I_sq, mul_neg_one, ← Complex.ofReal_pow,
          Complex.neg_im, Complex.ofReal_im, neg_zero]
    exact ⟨by simpa using norm_rational_mobius_of_pow_im_eq_zero 1 2 two_ne_zero z hz_im,
      by simpa using norm_rational_mobius_of_pow_im_eq_zero 1 3 three_ne_zero z hz_im⟩
  · simpa using not_exists_circle_mul_rational_mobius 1 le_rfl

/-- For any positive integers `p, q` with `0 < p` and `2 * p ≤ q`, setting `θ = (p / q) * π`, the
functions `f(z) = (z^{2q} - 2i)/(z^{2q} + 2i)` and `g(z) = (z^{2q} - 3i)/(z^{2q} + 3i)` are
analytic on `Metric.ball 0 1`, have modulus `1` on the intersecting segments `L₁ = [-1/2, 1/2]`
and `L₂ = e^{iθ}[-1/2, 1/2]` inside `Metric.ball 0 1` meeting at `0` at angle `θ ∈ (0, π / 2]`,
yet differ by no unimodular constant `β : Circle` on `Metric.ball 0 1`. -/
theorem rationalAngleCounterexample (p q : ℕ) (hp : 0 < p) (hpq : 2 * p ≤ q) :
    let θ : ℝ := (p : ℝ) / (q : ℝ) * Real.pi
    let f : ℂ → ℂ := fun z ↦ (z ^ (2 * q) - 2 * Complex.I) / (z ^ (2 * q) + 2 * Complex.I)
    let g : ℂ → ℂ := fun z ↦ (z ^ (2 * q) - 3 * Complex.I) / (z ^ (2 * q) + 3 * Complex.I)
    let L₁ : Set ℂ := segment ℝ (-(1 / 2 : ℂ)) (1 / 2)
    let L₂ : Set ℂ :=
      segment ℝ (-(1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    AnalyticOnNhd ℂ f (Metric.ball 0 1) ∧
    AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧
    L₁ ⊆ Metric.ball (0 : ℂ) 1 ∧
    L₂ ⊆ Metric.ball (0 : ℂ) 1 ∧
    θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ∧
    AreLineSegmentsIntersectingAtAngle L₁ L₂ 0 θ ∧
    (∀ z ∈ L₁ ∪ L₂, ‖f z‖ = 1 ∧ ‖g z‖ = 1) ∧
    ∀ β : Circle, ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (β : ℂ) * g z := by
  dsimp only
  set θ : ℝ := (p : ℝ) / (q : ℝ) * Real.pi
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hθ_pos : 0 < θ := mul_pos (div_pos (Nat.cast_pos.mpr hp) hq_pos) Real.pi_pos
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp [θ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hq_pos zero_lt_two]
    have hpq_r : (2 : ℝ) * (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
    nlinarith [Real.pi_pos]
  have hL₁_sub : segment ℝ (-(1 / 2 : ℂ)) (1 / 2) ⊆ Metric.ball (0 : ℂ) 1 := by
    refine (convex_ball (0 : ℂ) 1).segment_subset ?_ ?_ <;>
      · rw [mem_ball_zero_iff]; norm_num
  have hL₂_sub :
      segment ℝ (-(1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ⊆ Metric.ball (0 : ℂ) 1 := by
    refine (convex_ball (0 : ℂ) 1).segment_subset ?_ ?_ <;>
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num
  have hseg :
      AreLineSegmentsIntersectingAtAngle
        (segment ℝ (-(1 / 2 : ℂ)) (1 / 2))
        (segment ℝ (-(1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) 0 θ := by
    refine ⟨-(1 / 2 : ℂ), 1 / 2,
      -(1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I),
      (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I),
      ?_, ?_, rfl, rfl, ⟨?_, ?_⟩, ?_⟩
    · norm_num
    · intro h
      have h1 := congrArg (· / Complex.exp ((θ : ℂ) * Complex.I)) h
      simp only [mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)] at h1
      norm_num at h1
    · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      simp only [Complex.real_smul]; push_cast; ring
    · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      simp only [Complex.real_smul]; push_cast; ring
    · have hdiff1 : (1 / 2 : ℂ) - -(1 / 2 : ℂ) = 1 := by norm_num
      have hdiff2 :
          (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
            -(1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) := by ring
      rw [hdiff1, hdiff2, norm_one, Complex.ofReal_one, div_one,
        Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one, one_mul,
        Complex.exp_mul_I]
      simp only [map_add, map_mul, Complex.conj_I, mul_neg, Complex.add_re, Complex.conj_re,
        Complex.neg_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.conj_im,
        Complex.sin_ofReal_im, neg_zero, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.cos_ofReal_re]
      exact (abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ_le⟩)).symm
  refine ⟨analyticOnNhd_rational_mobius q 2 (by norm_num),
    analyticOnNhd_rational_mobius q 3 (by norm_num),
    hL₁_sub, hL₂_sub, ⟨hθ_pos, hθ_le⟩, hseg, ?_,
    not_exists_circle_mul_rational_mobius q (by omega)⟩
  intro z hz
  have hz_im : (z ^ (2 * q)).im = 0 := by
    rcases hz with ⟨a, b, _, _, _, rfl⟩ | ⟨a, b, _, _, _, rfl⟩
    · have hz_real : a • (-(1 / 2 : ℂ)) + b • (1 / 2 : ℂ) = (((b - a) / 2 : ℝ) : ℂ) := by
        simp only [Complex.real_smul]; push_cast; ring
      rw [hz_real, ← Complex.ofReal_pow, Complex.ofReal_im]
    · have hz_rot :
          a • (-(1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            b • ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
            (((b - a) / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp only [Complex.real_smul]; push_cast; ring
      rw [hz_rot, mul_pow, ← Complex.exp_nat_mul]
      have h2qθ : ((2 * q : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
          ((p : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp [θ]
        push_cast
        have hq_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hq_c]
      rw [h2qθ, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← Complex.ofReal_pow,
        Complex.ofReal_im]
  exact ⟨norm_rational_mobius_of_pow_im_eq_zero q 2 two_ne_zero z hz_im,
    norm_rational_mobius_of_pow_im_eq_zero q 3 three_ne_zero z hz_im⟩

/-! ### Sequential and full-segment rigidity on intersecting line segments and C¹ curves -/

private lemma unitSecant_mem_pair_of_mem_segment {x y p z : ℂ} {α : ℝ}
    (hp : p ∈ segment ℝ x y) (hz : z ∈ segment ℝ x y) (hzp : z ≠ p)
    (hdir : (y - x) / (‖y - x‖ : ℂ) = Complex.exp ((α : ℂ) * Complex.I)) :
    (z - p) / (‖z - p‖ : ℂ) = Complex.exp ((α : ℂ) * Complex.I) ∨
      (z - p) / (‖z - p‖ : ℂ) = Complex.exp (((α + Real.pi : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨ap, bp, _, _, habp, hp_eq⟩ := hp
  obtain ⟨az, bz, _, _, habz, hz_eq⟩ := hz
  have hdiff : z - p = ((bz - bp : ℝ) : ℂ) * (y - x) := by
    rw [← hz_eq, ← hp_eq, Complex.real_smul, Complex.real_smul, Complex.real_smul,
      Complex.real_smul]
    have ha_diff : az - ap = -(bz - bp) := by linarith
    calc
      (az : ℂ) * x + (bz : ℂ) * y - ((ap : ℂ) * x + (bp : ℂ) * y) =
          (((az - ap : ℝ) : ℂ)) * x + (((bz - bp : ℝ) : ℂ)) * y := by push_cast; ring
      _ = (((-(bz - bp) : ℝ) : ℂ)) * x + (((bz - bp : ℝ) : ℂ)) * y := by rw [ha_diff]
      _ = ((bz - bp : ℝ) : ℂ) * (y - x) := by push_cast; ring
  have ht_ne : bz - bp ≠ 0 := by
    intro ht0
    apply hzp
    rw [← sub_eq_zero, hdiff, ht0, Complex.ofReal_zero, zero_mul]
  rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
  · right
    have hnorm : ‖z - p‖ = -(bz - bp) * ‖y - x‖ := by
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonpos ht_neg.le]
    have hexp_pi : Complex.exp (((α + Real.pi : ℝ) : ℂ) * Complex.I) =
        -Complex.exp ((α : ℂ) * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    rw [hnorm, hdiff, hexp_pi, ← hdir]
    have h1 : ((-(bz - bp) * ‖y - x‖ : ℝ) : ℂ) = -(((bz - bp : ℝ) : ℂ) * (‖y - x‖ : ℂ)) := by
      push_cast; ring
    rw [h1, div_neg, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ht_ne)]
  · left
    have hnorm : ‖z - p‖ = (bz - bp) * ‖y - x‖ := by
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    rw [hnorm, hdiff, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ht_ne), hdir]

private lemma exists_subseq_unitSecant_eq_exp {x y p : ℂ} {α : ℝ}
    (hp : p ∈ segment ℝ x y)
    (hdir : (y - x) / (‖y - x‖ : ℂ) = Complex.exp ((α : ℂ) * Complex.I))
    {a : ℕ → ℂ} (ha : ∀ n, a n ∈ segment ℝ x y ∧ a n ≠ p) :
    ∃ (φ : ℕ → ℕ) (s : ℤ),
      StrictMono φ ∧ (s = 0 ∨ s = 1) ∧
      ∀ n, (a (φ n) - p) / (‖a (φ n) - p‖ : ℂ) =
        Complex.exp (((α + (s : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) := by
  let P₀ : ℕ → Prop := fun n ↦
    (a n - p) / (‖a n - p‖ : ℂ) = Complex.exp ((α : ℂ) * Complex.I)
  let P₁ : ℕ → Prop := fun n ↦
    (a n - p) / (‖a n - p‖ : ℂ) = Complex.exp (((α + Real.pi : ℝ) : ℂ) * Complex.I)
  have hor : ∀ n, P₀ n ∨ P₁ n := fun n ↦
    unitSecant_mem_pair_of_mem_segment hp (ha n).1 (ha n).2 hdir
  by_cases hfreq₀ : ∃ᶠ n in atTop, P₀ n
  · obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop hfreq₀
    refine ⟨φ, 0, hφ_mono, Or.inl rfl, fun n ↦ ?_⟩
    simpa [P₀] using hφ n
  · have hev₁ : ∀ᶠ n in atTop, P₁ n := by
      rw [Filter.not_frequently] at hfreq₀
      filter_upwards [hfreq₀] with n hn
      exact (hor n).resolve_left hn
    obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop hev₁.frequently
    refine ⟨φ, 1, hφ_mono, Or.inr rfl, fun n ↦ ?_⟩
    simpa [P₁] using hφ n

/-- If `f, g : ℂ → ℂ` are analytic on the open unit disc `Metric.ball 0 1`,
`L₁, L₂ ⊆ Metric.ball 0 1` are line segments intersecting at a point `p` at an angle
`θ ∈ (0, π / 2)` not in `π * ℚ`, and `(a n) ⊂ L₁ \ {p}` and `(b n) ⊂ L₂ \ {p}` converge to `p`
with `‖f (a n)‖ = ‖g (a n)‖` and `‖f (b n)‖ = ‖g (b n)‖` for all `n`, then `f = β * g` on
`Metric.ball 0 1` for some unimodular constant `β : Circle`. -/
theorem eq_const_mul_of_seq_eqOn_norm_lineSegments (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (L₁ L₂ : Set ℂ) (p : ℂ) (θ : ℝ)
    (hL₁ : L₁ ⊆ Metric.ball (0 : ℂ) 1) (hL₂ : L₂ ⊆ Metric.ball (0 : ℂ) 1)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hθ_irrat : ∀ q : ℚ, θ ≠ (q : ℝ) * Real.pi)
    (hL : AreLineSegmentsIntersectingAtAngle L₁ L₂ p θ)
    (a b : ℕ → ℂ)
    (ha_mem : ∀ n, a n ∈ L₁ ∧ a n ≠ p) (hb_mem : ∀ n, b n ∈ L₂ ∧ b n ≠ p)
    (ha_lim : Tendsto a atTop (nhds p)) (hb_lim : Tendsto b atTop (nhds p))
    (hnorm : ∀ n, ‖f (a n)‖ = ‖g (a n)‖ ∧ ‖f (b n)‖ = ‖g (b n)‖) :
    ∃ β : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (β : ℂ) * g z := by
  obtain ⟨x₁, y₁, x₂, y₂, hxy₁, hxy₂, rfl, rfl, ⟨hp₁, hp₂⟩, hcos⟩ := hL
  obtain ⟨α₁, α₂, k, hdir₁, hdir₂, hα_sub⟩ :=
    exists_unitDir_angles_of_cos_eq_abs_re (sub_ne_zero.mpr hxy₁.symm)
      (sub_ne_zero.mpr hxy₂.symm) ⟨hθ.1.le, hθ.2.le⟩ hcos
  have hp_ball : p ∈ Metric.ball (0 : ℂ) 1 := hL₁ hp₁
  obtain ⟨φ, s₁, hφ_mono, _, hφ⟩ := exists_subseq_unitSecant_eq_exp hp₁ hdir₁ ha_mem
  obtain ⟨ψ, s₂, hψ_mono, _, hψ⟩ := exists_subseq_unitSecant_eq_exp hp₂ hdir₂ hb_mem
  let α₁' : ℝ := α₁ + (s₁ : ℝ) * Real.pi
  let α₂' : ℝ := α₂ + (s₂ : ℝ) * Real.pi
  have hα'_sub :
      α₂' - α₁' = θ + ((k + s₂ - s₁ : ℤ) : ℝ) * Real.pi ∨
        α₂' - α₁' = -θ + ((k + s₂ - s₁ : ℤ) : ℝ) * Real.pi := by
    rcases hα_sub with h | h
    · left; dsimp [α₁', α₂']; push_cast; linarith
    · right; dsimp [α₁', α₂']; push_cast; linarith
  have hα'_irrat : ∀ n : ℕ, 0 < n →
      Complex.exp ((n : ℂ) * (((α₂' - α₁' : ℝ) : ℂ) * Complex.I)) ≠ 1 :=
    fun _ hn ↦ exp_nat_mul_ne_one_of_pm_irrational_pi hθ_irrat hα'_sub hn
  exact eq_const_mul_of_tendsto_unitSecant_eqOn_norm hf hg hp_ball hα'_irrat
    (fun n ↦ hL₁ (ha_mem (φ n)).1)
    (fun n ↦ hL₂ (hb_mem (ψ n)).1)
    (fun n ↦ (ha_mem (φ n)).2)
    (fun n ↦ (hb_mem (ψ n)).2)
    (ha_lim.comp hφ_mono.tendsto_atTop)
    (hb_lim.comp hψ_mono.tendsto_atTop)
    (tendsto_const_nhds.congr fun n ↦ (hφ n).symm)
    (tendsto_const_nhds.congr fun n ↦ (hψ n).symm)
    (fun n ↦ ⟨(hnorm (φ n)).1, (hnorm (ψ n)).2⟩)

private lemma exists_seq_mem_segment_ne_tendsto {x y p : ℂ} (hxy : x ≠ y)
    (hp : p ∈ segment ℝ x y) :
    ∃ a : ℕ → ℂ, (∀ n, a n ∈ segment ℝ x y ∧ a n ≠ p) ∧ Tendsto a atTop (nhds p) := by
  let q : ℂ := if p = y then x else y
  have hq_mem : q ∈ segment ℝ x y := by
    dsimp [q]
    split_ifs
    · exact left_mem_segment ℝ x y
    · exact right_mem_segment ℝ x y
  have hq_ne : q ≠ p := by
    dsimp [q]
    split_ifs with h
    · exact h ▸ hxy
    · exact Ne.symm h
  let t : ℕ → ℝ := fun n ↦ ((n + 2 : ℕ) : ℝ)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n ↦ inv_pos.mpr (by positivity)
  have ht_lt : ∀ n, t n < 1 := fun n ↦
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n + 2))
  have ht_lim : Tendsto t atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  refine ⟨fun n ↦ (1 - t n) • p + t n • q, fun n ↦ ⟨?_, ?_⟩, ?_⟩
  · exact (convex_segment x y) hp hq_mem
      (sub_nonneg.mpr (ht_lt n).le) (ht_pos n).le (sub_add_cancel 1 (t n))
  · intro heq
    have hdiff : t n • (q - p) = 0 := by
      have h1 : (1 - t n) • p + t n • q - p = 0 := sub_eq_zero.mpr heq
      have h2 : (1 - t n) • p + t n • q - p = t n • (q - p) := by module
      rwa [h2] at h1
    rcases smul_eq_zero.mp hdiff with ht0 | hqp0
    · exact (ht_pos n).ne' ht0
    · exact hq_ne (sub_eq_zero.mp hqp0)
  · have hlim : Tendsto (fun n ↦ (1 - t n) • p + t n • q) atTop
        (nhds ((1 - (0 : ℝ)) • p + (0 : ℝ) • q)) :=
      ((tendsto_const_nhds.sub ht_lim).smul_const p).add (ht_lim.smul_const q)
    simpa using hlim

/-- If `f, g : ℂ → ℂ` are analytic on the open unit disc `Metric.ball 0 1`,
`L₁, L₂ ⊆ Metric.ball 0 1` are line segments intersecting at a point `p` at an angle
`θ ∈ (0, π / 2)` not in `π * ℚ`, and `‖f z‖ = ‖g z‖` for all `z ∈ L₁ ∪ L₂`, then `f = β * g` on
`Metric.ball 0 1` for some unimodular constant `β : Circle`. -/
theorem eq_const_mul_of_eqOn_norm_lineSegments (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (L₁ L₂ : Set ℂ) (p : ℂ) (θ : ℝ)
    (hL₁ : L₁ ⊆ Metric.ball (0 : ℂ) 1) (hL₂ : L₂ ⊆ Metric.ball (0 : ℂ) 1)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hθ_irrat : ∀ q : ℚ, θ ≠ (q : ℝ) * Real.pi)
    (hL : AreLineSegmentsIntersectingAtAngle L₁ L₂ p θ)
    (hnorm : ∀ z ∈ L₁ ∪ L₂, ‖f z‖ = ‖g z‖) :
    ∃ β : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (β : ℂ) * g z := by
  obtain ⟨x₁, y₁, x₂, y₂, hxy₁, hxy₂, rfl, rfl, ⟨hp₁, hp₂⟩, hcos⟩ := hL
  obtain ⟨a, ha_mem, ha_lim⟩ := exists_seq_mem_segment_ne_tendsto hxy₁ hp₁
  obtain ⟨b, hb_mem, hb_lim⟩ := exists_seq_mem_segment_ne_tendsto hxy₂ hp₂
  exact eq_const_mul_of_seq_eqOn_norm_lineSegments f g hf hg
    (segment ℝ x₁ y₁) (segment ℝ x₂ y₂) p θ hL₁ hL₂ hθ hθ_irrat
    ⟨x₁, y₁, x₂, y₂, hxy₁, hxy₂, rfl, rfl, ⟨hp₁, hp₂⟩, hcos⟩
    a b ha_mem hb_mem ha_lim hb_lim
    (fun n ↦ ⟨hnorm (a n) (Or.inl (ha_mem n).1), hnorm (b n) (Or.inr (hb_mem n).1)⟩)

/-- If `f, g : ℂ → ℂ` are analytic on the open unit disc `Metric.ball 0 1`, `γ₁, γ₂ : ℝ → ℂ` are
`C¹` curves intersecting at `p ∈ Metric.ball 0 1` at an angle `θ ∈ (0, π / 2]` not in `π * ℚ`,
and `(t n), (s n)` are sequences of nonzero real parameters tending to `0` such that `γ₁ (t n)`
and `γ₂ (s n)` lie in `Metric.ball 0 1` with `‖f (γ₁ (t n))‖ = ‖g (γ₁ (t n))‖` and
`‖f (γ₂ (s n))‖ = ‖g (γ₂ (s n))‖` for all `n`, then `f = β * g` on `Metric.ball 0 1` for some
unimodular constant `β : Circle`. -/
theorem eq_const_mul_of_seq_eqOn_norm_c1Curves (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (γ₁ γ₂ : ℝ → ℂ) (p : ℂ) (θ : ℝ)
    (hp : p ∈ Metric.ball (0 : ℂ) 1)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2))
    (hθ_irrat : ∀ q : ℚ, θ ≠ (q : ℝ) * Real.pi)
    (hγ : AreC1CurvesIntersectingAtAngle γ₁ γ₂ p θ)
    (t s : ℕ → ℝ)
    (ht_ne : ∀ n, t n ≠ 0) (hs_ne : ∀ n, s n ≠ 0)
    (ht_lim : Tendsto t atTop (nhds 0)) (hs_lim : Tendsto s atTop (nhds 0))
    (hmem : ∀ n, γ₁ (t n) ∈ Metric.ball (0 : ℂ) 1 ∧ γ₂ (s n) ∈ Metric.ball (0 : ℂ) 1)
    (hnorm : ∀ n, ‖f (γ₁ (t n))‖ = ‖g (γ₁ (t n))‖ ∧ ‖f (γ₂ (s n))‖ = ‖g (γ₂ (s n))‖) :
    ∃ β : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (β : ℂ) * g z := by
  obtain ⟨hγ₁_c1, hγ₂_c1, hγ₁0, hγ₂0, hd₁, hd₂, hcos⟩ := hγ
  obtain ⟨α₁, α₂, k, hdir₁, hdir₂, hα_sub⟩ :=
    exists_unitDir_angles_of_cos_eq_abs_re hd₁ hd₂ ⟨hθ.1.le, hθ.2⟩ hcos
  obtain ⟨φ, s₁, hφ_mono, _, hφ_ne, hφ_unit⟩ :=
    exists_subseq_tendsto_unitSecant_of_contDiffAt hγ₁_c1 hγ₁0 hdir₁ ht_ne ht_lim
  obtain ⟨ψ, s₂, hψ_mono, _, hψ_ne, hψ_unit⟩ :=
    exists_subseq_tendsto_unitSecant_of_contDiffAt hγ₂_c1 hγ₂0 hdir₂ hs_ne hs_lim
  let α₁' : ℝ := α₁ + (s₁ : ℝ) * Real.pi
  let α₂' : ℝ := α₂ + (s₂ : ℝ) * Real.pi
  have hα'_sub :
      α₂' - α₁' = θ + ((k + s₂ - s₁ : ℤ) : ℝ) * Real.pi ∨
        α₂' - α₁' = -θ + ((k + s₂ - s₁ : ℤ) : ℝ) * Real.pi := by
    rcases hα_sub with h | h
    · left; dsimp [α₁', α₂']; push_cast; linarith
    · right; dsimp [α₁', α₂']; push_cast; linarith
  have hα'_irrat : ∀ n : ℕ, 0 < n →
      Complex.exp ((n : ℂ) * (((α₂' - α₁' : ℝ) : ℂ) * Complex.I)) ≠ 1 :=
    fun _ hn ↦ exp_nat_mul_ne_one_of_pm_irrational_pi hθ_irrat hα'_sub hn
  have ha_lim : Tendsto (fun n ↦ γ₁ (t (φ n))) atTop (nhds p) := by
    have h1 := hγ₁_c1.continuousAt.tendsto.comp (ht_lim.comp hφ_mono.tendsto_atTop)
    rwa [hγ₁0] at h1
  have hb_lim : Tendsto (fun n ↦ γ₂ (s (ψ n))) atTop (nhds p) := by
    have h2 := hγ₂_c1.continuousAt.tendsto.comp (hs_lim.comp hψ_mono.tendsto_atTop)
    rwa [hγ₂0] at h2
  exact eq_const_mul_of_tendsto_unitSecant_eqOn_norm hf hg hp hα'_irrat
    (fun n ↦ (hmem (φ n)).1)
    (fun n ↦ (hmem (ψ n)).2)
    hφ_ne
    hψ_ne
    ha_lim
    hb_lim
    hφ_unit
    hψ_unit
    (fun n ↦ ⟨(hnorm (φ n)).1, (hnorm (ψ n)).2⟩)

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

/-- Unconditional non-degenerate joint-hypothesis witness for the irrational-angle rigidity
theorems (`eq_const_mul_of_eqOn_norm_lineSegments`, `eq_const_mul_of_eqOn_norm_c1Curves`,
`eq_const_mul_of_seq_eqOn_norm_lineSegments`, and `eq_const_mul_of_seq_eqOn_norm_c1Curves`),
instantiated at `p = 0`, `θ = 1 ∉ π * ℚ`, `f = Complex.exp`, `g z = exp i * exp z`,
the segments `[-1/2, 1/2]` and `e^i [-1/2, 1/2]`, the lines `r ↦ r` and `r ↦ r e^i`, and the
sequences `a n = (n + 3)⁻¹` and `b n = (n + 3)⁻¹ e^i`. -/
theorem intersectingCurves_irrational_nonvacuous :
    let f : ℂ → ℂ := Complex.exp
    let g : ℂ → ℂ := fun z ↦ Complex.exp Complex.I * Complex.exp z
    let p : ℂ := 0
    let θ : ℝ := 1
    let L₁ : Set ℂ := segment ℝ (-(1 / 2 : ℂ)) (1 / 2)
    let L₂ : Set ℂ :=
      segment ℝ (-(1 / 2 : ℂ) * Complex.exp Complex.I) ((1 / 2 : ℂ) * Complex.exp Complex.I)
    let γ₁ : ℝ → ℂ := fun r ↦ (r : ℂ)
    let γ₂ : ℝ → ℂ := fun r ↦ (r : ℂ) * Complex.exp Complex.I
    let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 3)⁻¹
    let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + 3)⁻¹
    let a : ℕ → ℂ := fun n ↦ γ₁ (t n)
    let b : ℕ → ℂ := fun n ↦ γ₂ (s n)
    AnalyticOnNhd ℂ f (Metric.ball 0 1) ∧
    AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧
    p ∈ Metric.ball (0 : ℂ) 1 ∧
    L₁ ⊆ Metric.ball (0 : ℂ) 1 ∧
    L₂ ⊆ Metric.ball (0 : ℂ) 1 ∧
    θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧
    θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ∧
    (∀ q : ℚ, θ ≠ (q : ℝ) * Real.pi) ∧
    AreLineSegmentsIntersectingAtAngle L₁ L₂ p θ ∧
    AreC1CurvesIntersectingAtAngle γ₁ γ₂ p θ ∧
    (∀ z ∈ L₁ ∪ L₂, ‖f z‖ = ‖g z‖) ∧
    (∃ δ > 0, ∀ r ∈ Set.Ioo (-δ) δ,
      γ₁ r ∈ Metric.ball (0 : ℂ) 1 ∧ γ₂ r ∈ Metric.ball (0 : ℂ) 1 ∧
      ‖f (γ₁ r)‖ = ‖g (γ₁ r)‖ ∧ ‖f (γ₂ r)‖ = ‖g (γ₂ r)‖) ∧
    (∀ n, a n ∈ L₁ ∧ a n ≠ p) ∧
    (∀ n, b n ∈ L₂ ∧ b n ≠ p) ∧
    Tendsto a atTop (nhds p) ∧
    Tendsto b atTop (nhds p) ∧
    (∀ n, ‖f (a n)‖ = ‖g (a n)‖ ∧ ‖f (b n)‖ = ‖g (b n)‖) ∧
    (∀ n, t n ≠ 0) ∧
    (∀ n, s n ≠ 0) ∧
    Tendsto t atTop (nhds 0) ∧
    Tendsto s atTop (nhds 0) ∧
    (∀ n, γ₁ (t n) ∈ Metric.ball (0 : ℂ) 1 ∧ γ₂ (s n) ∈ Metric.ball (0 : ℂ) 1) ∧
    (∀ n, ‖f (γ₁ (t n))‖ = ‖g (γ₁ (t n))‖ ∧ ‖f (γ₂ (s n))‖ = ‖g (γ₂ (s n))‖) ∧
    f 0 ≠ f (1 / 2) := by
  dsimp only
  have hexpI_norm : ‖Complex.exp Complex.I‖ = 1 := by
    simpa using Complex.norm_exp_ofReal_mul_I 1
  have hθ_ioo : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨zero_lt_one, by linarith [Real.pi_gt_three]⟩
  have hθ_irrat : ∀ q : ℚ, (1 : ℝ) ≠ (q : ℝ) * Real.pi := by
    intro q hq
    by_cases hq0 : q = 0
    · simp [hq0] at hq
    · apply irrational_pi
      refine ⟨q⁻¹, ?_⟩
      rw [Rat.cast_inv]
      have hqc : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq0
      field_simp [hqc]
      linarith
  have hre_expI : (starRingEnd ℂ (Complex.exp Complex.I)).re = Real.cos 1 := by
    have hexp1 : Complex.exp Complex.I = Complex.exp (((1 : ℝ) : ℂ) * Complex.I) := by
      simp
    rw [hexp1, Complex.conj_re, Complex.exp_ofReal_mul_I_re]
  have hcos1 :
      Real.cos 1 =
        |((((1 / 2 : ℂ) - -(1 / 2 : ℂ)) / ‖(1 / 2 : ℂ) - -(1 / 2 : ℂ)‖) *
          starRingEnd ℂ
            ((((1 / 2 : ℂ) * Complex.exp Complex.I -
              -(1 / 2 : ℂ) * Complex.exp Complex.I)) /
              ‖(1 / 2 : ℂ) * Complex.exp Complex.I -
                -(1 / 2 : ℂ) * Complex.exp Complex.I‖)).re| := by
    have hdiff1 : (1 / 2 : ℂ) - -(1 / 2 : ℂ) = 1 := by norm_num
    have hdiff2 :
        (1 / 2 : ℂ) * Complex.exp Complex.I - -(1 / 2 : ℂ) * Complex.exp Complex.I =
          Complex.exp Complex.I := by ring
    rw [hdiff1, hdiff2, norm_one, Complex.ofReal_one, div_one, hexpI_norm,
      Complex.ofReal_one, div_one, one_mul, hre_expI]
    exact (abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ_ioo.1, hθ_ioo.2], hθ_ioo.2.le⟩)).symm
  have hseg :
      AreLineSegmentsIntersectingAtAngle
        (segment ℝ (-(1 / 2 : ℂ)) (1 / 2))
        (segment ℝ (-(1 / 2 : ℂ) * Complex.exp Complex.I)
          ((1 / 2 : ℂ) * Complex.exp Complex.I)) 0 1 := by
    refine ⟨-(1 / 2 : ℂ), 1 / 2,
      -(1 / 2 : ℂ) * Complex.exp Complex.I, (1 / 2 : ℂ) * Complex.exp Complex.I,
      by norm_num, ?_, rfl, rfl, ⟨?_, ?_⟩, hcos1⟩
    · intro h
      have h1 := congrArg (· / Complex.exp Complex.I) h
      simp only [mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)] at h1
      norm_num at h1
    · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      simp only [Complex.real_smul]; push_cast; ring
    · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      simp only [Complex.real_smul]; push_cast; ring
  have hc1 :
      AreC1CurvesIntersectingAtAngle (fun r : ℝ ↦ (r : ℂ))
        (fun r : ℝ ↦ (r : ℂ) * Complex.exp Complex.I) 0 1 := by
    have hd1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have hd2 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * Complex.exp Complex.I)
      (Complex.exp Complex.I) 0 := by
      simpa using hd1.mul_const (Complex.exp Complex.I)
    have hc1_1 : ContDiffAt ℝ 1 (fun r : ℝ ↦ (r : ℂ)) 0 :=
      Complex.ofRealCLM.contDiff.contDiffAt
    have hc1_2 : ContDiffAt ℝ 1 (fun r : ℝ ↦ (r : ℂ) * Complex.exp Complex.I) 0 :=
      hc1_1.mul contDiffAt_const
    refine ⟨hc1_1, hc1_2, by simp, by simp, ?_, ?_, ?_⟩
    · rw [hd1.deriv]; exact one_ne_zero
    · rw [hd2.deriv]; exact Complex.exp_ne_zero _
    · rw [hd1.deriv, hd2.deriv, norm_one, hexpI_norm, Complex.ofReal_one, div_one, div_one,
        one_mul, hre_expI]
      exact (abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hθ_ioo.1, hθ_ioo.2], hθ_ioo.2.le⟩)).symm
  have hnorm_all : ∀ z : ℂ, ‖Complex.exp z‖ = ‖Complex.exp Complex.I * Complex.exp z‖ := by
    intro z
    rw [norm_mul, hexpI_norm, one_mul]
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 3)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n ↦ inv_pos.mpr (by positivity)
  have ht_lt_half : ∀ n, t n < 1 / 2 := fun n ↦ by
    dsimp [t]
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht_lim : Tendsto t atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop)
  have ha_lim : Tendsto (fun n ↦ (t n : ℂ)) atTop (nhds 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp ht_lim
  have hb_lim : Tendsto (fun n ↦ (t n : ℂ) * Complex.exp Complex.I) atTop (nhds 0) := by
    simpa using ha_lim.mul_const (Complex.exp Complex.I)
  refine ⟨fun z _ ↦ Complex.differentiable_exp.analyticAt z,
    fun z _ ↦ analyticAt_const.mul (Complex.differentiable_exp.analyticAt z),
    Metric.mem_ball_self zero_lt_one,
    ?_, ?_,
    hθ_ioo, ⟨hθ_ioo.1, hθ_ioo.2.le⟩, hθ_irrat,
    hseg, hc1,
    fun z _ ↦ hnorm_all z,
    ⟨1 / 2, by norm_num, fun r hr ↦ ?_⟩,
    fun n ↦ ⟨?_, ?_⟩,
    fun n ↦ ⟨?_, ?_⟩,
    ha_lim, hb_lim,
    fun n ↦ ⟨hnorm_all _, hnorm_all _⟩,
    fun n ↦ (ht_pos n).ne',
    fun n ↦ (ht_pos n).ne',
    ht_lim, ht_lim,
    fun n ↦ ⟨?_, ?_⟩,
    fun n ↦ ⟨hnorm_all _, hnorm_all _⟩,
    ?_⟩
  · refine (convex_ball (0 : ℂ) 1).segment_subset ?_ ?_ <;>
      · rw [mem_ball_zero_iff]; norm_num
  · refine (convex_ball (0 : ℂ) 1).segment_subset ?_ ?_ <;>
      · rw [mem_ball_zero_iff, norm_mul, hexpI_norm, mul_one]; norm_num
  · have hr_abs : |r| < 1 / 2 := abs_lt.mpr hr
    refine ⟨?_, ?_, hnorm_all _, hnorm_all _⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexpI_norm, mul_one]
      linarith
  · refine ⟨1 / 2 - t n, 1 / 2 + t n, by linarith [ht_lt_half n], by linarith [ht_pos n],
      by ring, ?_⟩
    rw [Complex.real_smul, Complex.real_smul]; dsimp [t]; push_cast; ring
  · exact Complex.ofReal_ne_zero.mpr (ht_pos n).ne'
  · refine ⟨1 / 2 - t n, 1 / 2 + t n, by linarith [ht_lt_half n], by linarith [ht_pos n],
      by ring, ?_⟩
    rw [Complex.real_smul, Complex.real_smul]; dsimp [t]; push_cast; ring
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ht_pos n).ne') (Complex.exp_ne_zero _)
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ht_pos n)]
    linarith [ht_lt_half n]
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (ht_pos n), hexpI_norm, mul_one]
    linarith [ht_lt_half n]
  · intro heq
    have hnorm := congrArg norm heq
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.exp_zero, norm_one, hhalf, Complex.norm_exp_ofReal] at hnorm
    have hgt : 1 < Real.exp (1 / 2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith

end Papers.arxiv_2403_16255
