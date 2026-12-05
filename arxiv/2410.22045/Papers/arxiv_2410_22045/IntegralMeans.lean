module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tseganesh Getachew Gebrehana and Hunduma Legesse
Geleta, "Hilbert Space of Complex-Valued Harmonic Functions in the Unit Disc", arXiv:2410.22045
(v1), https://arxiv.org/abs/2410.22045v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2410_22045/README.md.
-/

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Papers.arxiv_2410_22045.HilbertSpace

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Radial $L^2$ Integral Means on $H_h^2(\mathbb{D})$

This module formalizes the radial integral-mean characterization from Section 3 of Tseganesh
Getachew Gebrehana and Hunduma Legesse Geleta, *"Hilbert Space of Complex-Valued Harmonic
Functions in the Unit Disc"* (`arXiv:2410.22045v1`), establishing the $L^2$ radial integral-mean
representation on $H_h^2(\mathbb{D})$, the radial limit
$\lim_{r \to 1^-} M_2(f, r) = \|f\|_{H_h^2}$, and the converse characterization of
$H_h^2(\mathbb{D})$ among harmonic functions on the open unit disc via bounded integral means.

## Main declarations

* `Papers.arxiv_2410_22045.harmonicIntegralMeanSq`,
  `Papers.arxiv_2410_22045.harmonicIntegralMean`: the squared and unsquared radial $L^2$
  integral means $M_2^2(f, r) = \frac{1}{2\pi} \int_{-\pi}^{\pi} |f(r e^{i\theta})|^2 \, d\theta$
  and $M_2(f, r) = \sqrt{M_2^2(f, r)}$, together with the bridge
  `harmonicIntegralMeanSq_eq_circleAverage` to Mathlib's `Real.circleAverage` and the uniform
  upper bound `harmonicIntegralMean_le_of_bdd_unitDisc`.
* `Papers.arxiv_2410_22045.hasSum_harmonicIntegralMeanSq_add_conj`,
  `HarmonicHardySpace.hasSum_harmonicIntegralMeanSq_diskFunction`,
  `HarmonicHardySpace.harmonicIntegralMeanSq_diskFunction_eq_tsum`,
  `HarmonicHardySpace.tendsto_harmonicIntegralMean_diskFunction`,
  `HarmonicHardySpace.sSup_harmonicIntegralMean_diskFunction`,
  `memHarmonicHardySpace_domRestrict_iff_bdd_harmonicIntegralMean`,
  `norm_mk_domRestrict_le_of_harmonicIntegralMean_le`,
  `memHarmonicHardySpace_domRestrict_of_tendsto_harmonicIntegralMean`,
  `norm_mk_domRestrict_eq_of_tendsto_harmonicIntegralMean`: Parseval expansion, monotonicity,
  radial limit to $\|f\|_{H_h^2}$, and converse characterization of $H_h^2(\mathbb{D})$ via
  bounded $L^2$ integral means.
* `Papers.arxiv_2410_22045.exists_unnormalized_harmonicIntegralMeanSq_ne_tsum`: counterexample
  showing that omitting the normalization $b_0 = 0$ invalidates the Parseval series identity
  $M_2^2(f, r) = \sum_{n=0}^\infty (|a_n|^2 + |b_n|^2) r^{2n}$.

## Source correspondence

Corresponds to `arXiv:2410.22045v1`, Section 3 (`main.tex`, lines 156–203):

* Section 3, integral means definition (`main.tex`, lines 159–163): `harmonicIntegralMeanSq`,
  `harmonicIntegralMean`, `harmonicIntegralMeanSq_eq_circleAverage`.
* Section 3, first theorem (`main.tex`, lines 158–203): `hasSum_harmonicIntegralMeanSq_add_conj`,
  `HarmonicHardySpace.hasSum_harmonicIntegralMeanSq_diskFunction`,
  `HarmonicHardySpace.harmonicIntegralMeanSq_diskFunction_eq_tsum`,
  `HarmonicHardySpace.harmonicIntegralMean_diskFunction_mono`,
  `HarmonicHardySpace.harmonicIntegralMean_diskFunction_le_norm`,
  `HarmonicHardySpace.tendsto_harmonicIntegralMeanSq_diskFunction`,
  `HarmonicHardySpace.tendsto_harmonicIntegralMean_diskFunction`,
  `HarmonicHardySpace.sSup_harmonicIntegralMean_diskFunction`,
  `memHarmonicHardySpace_domRestrict_iff_bdd_harmonicIntegralMean`,
  `norm_mk_domRestrict_le_of_harmonicIntegralMean_le`,
  `memHarmonicHardySpace_domRestrict_of_tendsto_harmonicIntegralMean`,
  `norm_mk_domRestrict_eq_of_tendsto_harmonicIntegralMean`.

## Formalization Notes

* **Canonical normalization $b_0 = 0$ in the radial Parseval formula (`main.tex`, lines 163–187)**:
  In `arXiv:2410.22045v1`, the radial Parseval identity
  $M_2^2(f, r) = \sum_{n=0}^\infty (|a_n|^2 + |b_n|^2) r^{2n}$ is stated without assuming
  $b_0 = 0$. The cross-terms $2 \Re(a_n b_m r^{n+m} e^{i(n+m)\theta})$ vanish after angular
  integration only when $n + m \ge 1$; for $n = m = 0$, the cross-term $2 \Re(a_0 b_0)$ survives.
  Taking $a = (1, 0, \dots)$ and $b = (1, 0, \dots)$ gives $F(z) = 2$ with $M_2^2(F, r) = 4$
  for all $r \in [0, 1)$, whereas $\sum_{n=0}^\infty (|a_n|^2 + |b_n|^2) r^{2n} = 2$
  (`exists_unnormalized_harmonicIntegralMeanSq_ne_tsum`). The formula holds under the canonical
  normalization $b_0 = 0$ (`hasSum_harmonicIntegralMeanSq_add_conj`).
-/

public section

namespace Papers.arxiv_2410_22045

open Complex (I conjCLE exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball)
open Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Interval Topology

/-! ### Radial $L^2$ integral means and `Real.circleAverage` bridge -/

/-- Squared radial $L^2$ integral mean
`M₂²(f, r) = (2 * π)⁻¹ * ∫ θ in -π..π, ‖f (r * exp (θ * I))‖ ^ 2`. -/
noncomputable def harmonicIntegralMeanSq (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2

/-- Definitional unfolding of `harmonicIntegralMeanSq`. -/
lemma harmonicIntegralMeanSq_def (f : ℂ → ℂ) (r : ℝ) :
    harmonicIntegralMeanSq f r =
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
        ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2 := by rfl

/-- Nonnegativity of `harmonicIntegralMeanSq`. -/
@[simp]
theorem harmonicIntegralMeanSq_nonneg (f : ℂ → ℂ) (r : ℝ) :
    0 ≤ harmonicIntegralMeanSq f r := by
  rw [harmonicIntegralMeanSq_def]
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ sq_nonneg _

/-- Radial $L^2$ integral mean `M₂(f, r) = √(M₂²(f, r))`. -/
noncomputable def harmonicIntegralMean (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  Real.sqrt (harmonicIntegralMeanSq f r)

/-- Definitional unfolding of `harmonicIntegralMean`. -/
lemma harmonicIntegralMean_def (f : ℂ → ℂ) (r : ℝ) :
    harmonicIntegralMean f r = Real.sqrt (harmonicIntegralMeanSq f r) := by rfl

/-- Nonnegativity of `harmonicIntegralMean`. -/
@[simp]
theorem harmonicIntegralMean_nonneg (f : ℂ → ℂ) (r : ℝ) :
    0 ≤ harmonicIntegralMean f r := Real.sqrt_nonneg _

/-- Squaring `harmonicIntegralMean` recovers `harmonicIntegralMeanSq`. -/
@[simp]
theorem harmonicIntegralMean_sq (f : ℂ → ℂ) (r : ℝ) :
    harmonicIntegralMean f r ^ 2 = harmonicIntegralMeanSq f r :=
  Real.sq_sqrt (harmonicIntegralMeanSq_nonneg f r)

private lemma mem_ball_circle {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr.2

/-- `harmonicIntegralMeanSq` depends only on the values of `f` on `Metric.ball 0 1` when
`r ∈ Set.Ico 0 1`. -/
theorem harmonicIntegralMeanSq_congr_unitDisc {f₁ f₂ : ℂ → ℂ} {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (h : ∀ z ∈ ball (0 : ℂ) 1, f₁ z = f₂ z) :
    harmonicIntegralMeanSq f₁ r = harmonicIntegralMeanSq f₂ r := by
  rw [harmonicIntegralMeanSq_def, harmonicIntegralMeanSq_def]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦
    congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (h _ (mem_ball_circle hr θ))

/-- `harmonicIntegralMean` depends only on the values of `f` on `Metric.ball 0 1` when
`r ∈ Set.Ico 0 1`. -/
theorem harmonicIntegralMean_congr_unitDisc {f₁ f₂ : ℂ → ℂ} {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (h : ∀ z ∈ ball (0 : ℂ) 1, f₁ z = f₂ z) :
    harmonicIntegralMean f₁ r = harmonicIntegralMean f₂ r := by
  rw [harmonicIntegralMean_def, harmonicIntegralMean_def,
    harmonicIntegralMeanSq_congr_unitDisc hr h]

/-- Bridge between `harmonicIntegralMeanSq` (integrated over `-π..π`) and Mathlib's
`Real.circleAverage` (integrated over `0..2*π`). -/
theorem harmonicIntegralMeanSq_eq_circleAverage (f : ℂ → ℂ) (r : ℝ) :
    harmonicIntegralMeanSq f r = Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r := by
  rw [harmonicIntegralMeanSq_def, Real.circleAverage_def, smul_eq_mul]
  congr 1
  let g : ℝ → ℝ := fun θ ↦ ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp [g]
    have hper : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hper]
  have hper_eq := hg_per.intervalIntegral_add_eq (-Real.pi) 0
  have hneg : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hneg, zero_add] at hper_eq
  refine hper_eq.trans ?_
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [g, circleMap]

/-- Uniform bound on `harmonicIntegralMean F r` for any harmonic function bounded by `M ≥ 0` on
`Metric.ball (0 : ℂ) 1`. -/
theorem harmonicIntegralMean_le_of_bdd_unitDisc {F : ℂ → ℂ}
    (hF_harm : HarmonicOnNhd F (ball (0 : ℂ) 1)) {M : ℝ} (hM : 0 ≤ M)
    (hFbdd : ∀ z : ball (0 : ℂ) 1, ‖F z‖ ≤ M) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    harmonicIntegralMean F r ≤ M := by
  rw [harmonicIntegralMean_def]
  have hsq : harmonicIntegralMeanSq F r ≤ M ^ 2 := by
    rw [harmonicIntegralMeanSq_def]
    have hcont : ContinuousOn (fun θ : ℝ ↦ ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2)
        [[-Real.pi, Real.pi]] := by
      have hmap : Continuous (fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by fun_prop
      exact ((hF_harm.continuousOn.comp hmap.continuousOn fun θ _ ↦
        mem_ball_circle hr θ).norm.pow 2)
    have hint_le :
        ∫ θ in -Real.pi..Real.pi, ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2 ≤
          ∫ _ in -Real.pi..Real.pi, M ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hcont.intervalIntegrable
        intervalIntegrable_const fun θ _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hFbdd ⟨_, mem_ball_circle hr θ⟩) 2
    have hconst : ∫ _ in -Real.pi..Real.pi, M ^ 2 = (2 * Real.pi) * M ^ 2 := by
      simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]; ring
    calc
      (2 * Real.pi)⁻¹ *
          ∫ θ in -Real.pi..Real.pi, ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2
          ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * M ^ 2) :=
            mul_le_mul_of_nonneg_left (hint_le.trans_eq hconst) (by positivity)
      _ = M ^ 2 := by
            rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hM)

/-! ### Trigonometric orthogonality and radial Parseval formula -/

private lemma intervalIntegral_exp_int_mul_I (k : ℤ) :
    ∫ θ in -Real.pi..Real.pi, Complex.exp ((k : ℂ) * (θ : ℂ) * I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, ↓reduceIte]
    rw [Complex.real_smul, mul_one, ← two_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  · have hne : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have heq : (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * I)) =
        fun θ : ℝ ↦ Complex.exp (((k : ℂ) * I) * (θ : ℂ)) := by
      ext θ; ring_nf
    rw [heq, integral_exp_mul_complex hne, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hk]
    have hpos : ((k : ℂ) * I) * (Real.pi : ℂ) = ((k : ℂ) * (Real.pi * I)) := by ring
    have hneg : ((k : ℂ) * I) * ((-Real.pi : ℝ) : ℂ) = ((k : ℂ) * -(Real.pi * I)) := by
      push_cast; ring
    have hexp_pos : Complex.exp ((k : ℂ) * (Real.pi * I)) = (-1 : ℂ) ^ k := by
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hexp_neg : Complex.exp ((k : ℂ) * -(Real.pi * I)) = (-1 : ℂ) ^ k := by
      rw [Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    rw [hpos, hneg, hexp_pos, hexp_neg, sub_self, zero_div]

private lemma intervalIntegral_mode_doubleSum (N : ℕ) (u v : ℕ → ℂ) (k_fn : ℕ → ℕ → ℤ) :
    ∫ θ in -Real.pi..Real.pi,
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (u n * v m) * Complex.exp ((k_fn n m : ℂ) * (θ : ℂ) * I) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (u n * v m) * (if k_fn n m = 0 then (2 * Real.pi : ℂ) else 0) := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_int_mul_I]
    · exact fun m _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  · exact fun n _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _

private lemma partialHarmonic_mul_conj_eq (a b : ℕ → ℂ) (r : ℝ) (N : ℕ) (θ : ℝ) :
    let S : ℂ := ∑ n ∈ Finset.range N,
      (a n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n +
        conj (b n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n))
    let uA : ℕ → ℂ := fun n ↦ a n * ((r ^ n : ℝ) : ℂ)
    let vA : ℕ → ℂ := fun m ↦ conj (a m) * ((r ^ m : ℝ) : ℂ)
    let uB : ℕ → ℂ := fun n ↦ conj (b n) * ((r ^ n : ℝ) : ℂ)
    let vB : ℕ → ℂ := fun m ↦ b m * ((r ^ m : ℝ) : ℂ)
    S * conj S =
      (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (uA n * vA m) * Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I)) +
      (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (uA n * vB m) * Complex.exp ((((n : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I)) +
      (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (uB n * vA m) * Complex.exp (((-(n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I)) +
      (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (uB n * vB m) * Complex.exp (((-(n : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I)) := by
  intro S uA vA uB vB
  have hexp_term (n : ℕ) :
      ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n =
        ((r ^ n : ℝ) : ℂ) * Complex.exp (((n : ℤ) : ℂ) * (θ : ℂ) * I) := by
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
    congr 2; push_cast; ring
  have hconj_exp_pos (k : ℕ) :
      conj (Complex.exp (((k : ℤ) : ℂ) * (θ : ℂ) * I)) =
        Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast,
      Int.cast_neg, Int.cast_natCast]; ring
  have hconj_exp_neg (k : ℕ) :
      conj (Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I)) =
        Complex.exp (((k : ℤ) : ℂ) * (θ : ℂ) * I) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_neg, Complex.conj_natCast,
      Int.cast_neg, Int.cast_natCast]; ring
  have hS_split :
      S = (∑ n ∈ Finset.range N, uA n * Complex.exp (((n : ℤ) : ℂ) * (θ : ℂ) * I)) +
        (∑ n ∈ Finset.range N, uB n * Complex.exp (((-(n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I)) := by
    dsimp [S, uA, uB]
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [hexp_term]; ring
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, hexp_term, map_mul, Complex.conj_ofReal, hconj_exp_pos]; ring
  have hS_conj :
      conj S = (∑ m ∈ Finset.range N, vA m * Complex.exp (((-(m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I)) +
        (∑ m ∈ Finset.range N, vB m * Complex.exp (((m : ℤ) : ℂ) * (θ : ℂ) * I)) := by
    rw [hS_split, map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [uA, vA]; rw [map_mul, map_mul, Complex.conj_ofReal, hconj_exp_pos]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [uB, vB]
      rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal, hconj_exp_neg]
  have hsplit_sum (f₁ f₂ : ℕ → ℂ) (k₁ k₂ : ℕ → ℤ) :
      (∑ n ∈ Finset.range N, f₁ n * Complex.exp ((k₁ n : ℂ) * (θ : ℂ) * I)) *
        (∑ m ∈ Finset.range N, f₂ m * Complex.exp ((k₂ m : ℂ) * (θ : ℂ) * I)) =
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (f₁ n * f₂ m) * Complex.exp (((k₁ n + k₂ m : ℤ) : ℂ) * (θ : ℂ) * I) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast; rw [add_mul, add_mul, Complex.exp_add]; ring
  have h1 := hsplit_sum uA vA (fun n ↦ (n : ℤ)) (fun m ↦ -(m : ℤ))
  have h2 := hsplit_sum uA vB (fun n ↦ (n : ℤ)) (fun m ↦ (m : ℤ))
  have h3 := hsplit_sum uB vA (fun n ↦ -(n : ℤ)) (fun m ↦ -(m : ℤ))
  have h4 := hsplit_sum uB vB (fun n ↦ -(n : ℤ)) (fun m ↦ (m : ℤ))
  rw [hS_conj, hS_split]
  have hexpand : ∀ x y z w : ℂ, (x + y) * (z + w) = x * z + x * w + y * z + y * w := by
    intros; ring
  rw [hexpand, h2, h4]
  simp only [sub_eq_add_neg] at h1 h3 ⊢
  rw [h1, h3]

private lemma intervalIntegral_partialHarmonic_norm_sq (a b : ℕ → ℂ) (hb0 : b 0 = 0)
    (r : ℝ) (N : ℕ) :
    (2 * Real.pi)⁻¹ *
      ∫ θ in -Real.pi..Real.pi,
        ‖∑ n ∈ Finset.range N,
          (a n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n +
            conj (b n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n))‖ ^ 2 =
      ∑ n ∈ Finset.range N, (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * r ^ (2 * n) := by
  let S : ℝ → ℂ := fun θ ↦
    ∑ n ∈ Finset.range N,
      (a n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n +
        conj (b n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n))
  have hS_cont : Continuous S := by dsimp [S]; fun_prop
  have h_re_int :
      ∫ θ in -Real.pi..Real.pi, ‖S θ‖ ^ 2 =
        Complex.re (∫ θ in -Real.pi..Real.pi, S θ * conj (S θ)) := by
    have hnorm : (fun θ : ℝ ↦ ‖S θ‖ ^ 2) = fun θ : ℝ ↦ Complex.re (S θ * conj (S θ)) := by
      ext θ
      have hmul : S θ * conj (S θ) = ((‖S θ‖ ^ 2 : ℝ) : ℂ) := by
        simpa using (Complex.mul_conj' (S θ))
      rw [hmul, Complex.ofReal_re]
    have hint : IntervalIntegrable (fun θ : ℝ ↦ S θ * conj (S θ)) volume (-Real.pi) Real.pi :=
      (hS_cont.mul (Complex.continuous_conj.comp hS_cont)).intervalIntegrable _ _
    rw [hnorm]
    exact intervalIntegral.intervalIntegral_re hint
  let uA : ℕ → ℂ := fun n ↦ a n * ((r ^ n : ℝ) : ℂ)
  let vA : ℕ → ℂ := fun m ↦ conj (a m) * ((r ^ m : ℝ) : ℂ)
  let uB : ℕ → ℂ := fun n ↦ conj (b n) * ((r ^ n : ℝ) : ℂ)
  let vB : ℕ → ℂ := fun m ↦ b m * ((r ^ m : ℝ) : ℂ)
  have h_int_AA :
      ∫ θ in -Real.pi..Real.pi,
          ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
            (uA n * vA m) * Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) =
        ∑ n ∈ Finset.range N, ((‖a n‖ ^ 2 * r ^ (2 * n) : ℝ) : ℂ) * (2 * Real.pi : ℂ) := by
    rw [intervalIntegral_mode_doubleSum N uA vA (fun n m ↦ (n : ℤ) - (m : ℤ))]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hsub : ∀ m ∈ Finset.range N,
        (uA n * vA m) * (if (n : ℤ) - (m : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
          if m = n then ((‖a n‖ ^ 2 * r ^ (2 * n) : ℝ) : ℂ) * (2 * Real.pi : ℂ) else 0 := by
      intro m _
      by_cases hmn : m = n
      · subst hmn
        simp only [sub_self, ↓reduceIte, uA, vA]
        have ha : a m * conj (a m) = ((‖a m‖ ^ 2 : ℝ) : ℂ) := by
          simpa using Complex.mul_conj' (a m)
        calc
          a m * ((r ^ m : ℝ) : ℂ) * (conj (a m) * ((r ^ m : ℝ) : ℂ)) * (2 * Real.pi : ℂ) =
              (a m * conj (a m)) * (((r ^ m : ℝ) : ℂ) * ((r ^ m : ℝ) : ℂ)) *
                (2 * Real.pi : ℂ) := by ring
          _ = ((‖a m‖ ^ 2 : ℝ) : ℂ) * ((r ^ (2 * m) : ℝ) : ℂ) * (2 * Real.pi : ℂ) := by
                rw [ha, ← Complex.ofReal_mul, ← pow_add]; congr 3; ring
          _ = ((‖a m‖ ^ 2 * r ^ (2 * m) : ℝ) : ℂ) * (2 * Real.pi : ℂ) := by push_cast; rfl
      · have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
        simp [hne, hmn]
    rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq', ite_eq_left_iff]
    exact fun hnot ↦ absurd hn hnot
  have h_int_AB :
      ∫ θ in -Real.pi..Real.pi,
          ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
            (uA n * vB m) * Complex.exp ((((n : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) = 0 := by
    rw [intervalIntegral_mode_doubleSum N uA vB (fun n m ↦ (n : ℤ) + (m : ℤ))]
    refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm0 : m = 0
    · subst hm0; simp [vB, hb0]
    · have hne : (n : ℤ) + (m : ℤ) ≠ 0 := by omega
      simp [hne]
  have h_int_BA :
      ∫ θ in -Real.pi..Real.pi,
          ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
            (uB n * vA m) * Complex.exp (((-(n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) = 0 := by
    rw [intervalIntegral_mode_doubleSum N uB vA (fun n m ↦ -(n : ℤ) - (m : ℤ))]
    refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [uB, hb0]
    · have hne : -(n : ℤ) - (m : ℤ) ≠ 0 := by omega
      simp [hne]
  have h_int_BB :
      ∫ θ in -Real.pi..Real.pi,
          ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
            (uB n * vB m) * Complex.exp (((-(n : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) =
        ∑ n ∈ Finset.range N, ((‖b n‖ ^ 2 * r ^ (2 * n) : ℝ) : ℂ) * (2 * Real.pi : ℂ) := by
    rw [intervalIntegral_mode_doubleSum N uB vB (fun n m ↦ -(n : ℤ) + (m : ℤ))]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hsub : ∀ m ∈ Finset.range N,
        (uB n * vB m) * (if -(n : ℤ) + (m : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
          if m = n then ((‖b n‖ ^ 2 * r ^ (2 * n) : ℝ) : ℂ) * (2 * Real.pi : ℂ) else 0 := by
      intro m _
      by_cases hmn : m = n
      · subst hmn
        simp only [neg_add_cancel, ↓reduceIte, uB, vB]
        have hb : conj (b m) * b m = ((‖b m‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm]; simpa using Complex.mul_conj' (b m)
        calc
          conj (b m) * ((r ^ m : ℝ) : ℂ) * (b m * ((r ^ m : ℝ) : ℂ)) * (2 * Real.pi : ℂ) =
              (conj (b m) * b m) * (((r ^ m : ℝ) : ℂ) * ((r ^ m : ℝ) : ℂ)) *
                (2 * Real.pi : ℂ) := by ring
          _ = ((‖b m‖ ^ 2 : ℝ) : ℂ) * ((r ^ (2 * m) : ℝ) : ℂ) * (2 * Real.pi : ℂ) := by
                rw [hb, ← Complex.ofReal_mul, ← pow_add]; congr 3; ring
          _ = ((‖b m‖ ^ 2 * r ^ (2 * m) : ℝ) : ℂ) * (2 * Real.pi : ℂ) := by push_cast; rfl
      · have hne : -(n : ℤ) + (m : ℤ) ≠ 0 := by omega
        simp [hne, hmn]
    rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq', ite_eq_left_iff]
    exact fun hnot ↦ absurd hn hnot
  have hint_block (u v : ℕ → ℂ) (k_fn : ℕ → ℕ → ℤ) :
      IntervalIntegrable
        (fun θ : ℝ ↦ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (u n * v m) * Complex.exp ((k_fn n m : ℂ) * (θ : ℂ) * I))
        volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h_prod_int :
      ∫ θ in -Real.pi..Real.pi, S θ * conj (S θ) =
        (∑ n ∈ Finset.range N, ((‖a n‖ ^ 2 * r ^ (2 * n) : ℝ) : ℂ) * (2 * Real.pi : ℂ)) +
          (∑ n ∈ Finset.range N, ((‖b n‖ ^ 2 * r ^ (2 * n) : ℝ) : ℂ) * (2 * Real.pi : ℂ)) := by
    have hfun : (fun θ : ℝ ↦ S θ * conj (S θ)) = _ :=
      funext fun θ ↦ partialHarmonic_mul_conj_eq a b r N θ
    rw [hfun, intervalIntegral.integral_add
        (((hint_block uA vA _).add (hint_block uA vB _)).add (hint_block uB vA _))
        (hint_block uB vB _),
      intervalIntegral.integral_add
        ((hint_block uA vA _).add (hint_block uA vB _)) (hint_block uB vA _),
      intervalIntegral.integral_add (hint_block uA vA _) (hint_block uA vB _),
      h_int_AA, h_int_AB, h_int_BA, h_int_BB, add_zero, add_zero]
  change (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖S θ‖ ^ 2 = _
  rw [h_re_int, h_prod_int, Complex.add_re, Complex.re_sum, Complex.re_sum]
  have hre_term (c : ℕ → ℝ) (n : ℕ) :
      (((c n * r ^ (2 * n) : ℝ) : ℂ) * (2 * Real.pi : ℂ)).re =
        c n * r ^ (2 * n) * (2 * Real.pi) := by
    have h2pi : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [h2pi, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsum_re :
      (∑ i ∈ Finset.range N,
          (((‖a i‖ ^ 2 * r ^ (2 * i) : ℝ) : ℂ) * (2 * Real.pi : ℂ)).re) +
        (∑ i ∈ Finset.range N,
          (((‖b i‖ ^ 2 * r ^ (2 * i) : ℝ) : ℂ) * (2 * Real.pi : ℂ)).re) =
        (∑ n ∈ Finset.range N, (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * r ^ (2 * n)) * (2 * Real.pi) := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hre_term (fun k ↦ ‖a k‖ ^ 2) n, hre_term (fun k ↦ ‖b k‖ ^ 2) n]
    ring
  rw [hsum_re]
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [mul_comm ((2 * Real.pi)⁻¹), mul_assoc, mul_inv_cancel₀ hpi_ne, mul_one]

private lemma summable_norm_coeff_mul_pow_of_hasSum_ball {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) :
    Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n) := by
  obtain ⟨ρ, hrρ, hρ1⟩ := exists_between hr1
  have hρ_pos : 0 < ρ := lt_of_le_of_lt hr0 hrρ
  have hρ_ball : (ρ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hρ_pos.le]
    exact hρ1
  have htend : Tendsto (fun n : ℕ ↦ ‖c n * (ρ : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using (hf (ρ : ℂ) hρ_ball).summable.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 one_pos
  have hratio_lt : r / ρ < 1 := (div_lt_one hρ_pos).mpr hrρ
  have hgeom : Summable (fun n : ℕ ↦ (r / ρ) ^ n) :=
    summable_geometric_of_lt_one (div_nonneg hr0 hρ_pos.le) hratio_lt
  refine (summable_nat_add_iff N).mp ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (hgeom.comp_injective (add_left_injective N))
  have hmN : N ≤ m + N := Nat.le_add_left N m
  have hbound : ‖c (m + N)‖ * ρ ^ (m + N) ≤ 1 := by
    have hm1 := hN (m + N) hmN
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
      Complex.norm_of_nonneg hρ_pos.le] at hm1
    exact hm1.le
  calc
    ‖c (m + N)‖ * r ^ (m + N)
        = (‖c (m + N)‖ * ρ ^ (m + N)) * (r / ρ) ^ (m + N) := by
          rw [div_pow]; field_simp [hρ_pos.ne']
    _ ≤ 1 * (r / ρ) ^ (m + N) :=
          mul_le_mul_of_nonneg_right hbound (pow_nonneg (div_nonneg hr0 hρ_pos.le) _)
    _ = (r / ρ) ^ (m + N) := one_mul _

/-- General Parseval formula on circles `|z| = r < 1` for harmonic decompositions
`h z + conj (g z)` with `g 0 = 0` (`b 0 = 0`). -/
theorem hasSum_harmonicIntegralMeanSq_add_conj {h g : ℂ → ℂ} {a b : ℕ → ℂ} (hb0 : b 0 = 0)
    (hh : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (h z))
    (hg : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b n * z ^ n) (g z))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * r ^ (2 * n))
      (harmonicIntegralMeanSq (fun z ↦ h z + conj (g z)) r) := by
  have hua : Summable (fun n : ℕ ↦ ‖a n‖ * r ^ n) :=
    summable_norm_coeff_mul_pow_of_hasSum_ball hr.1 hr.2 hh
  have hub : Summable (fun n : ℕ ↦ ‖b n‖ * r ^ n) :=
    summable_norm_coeff_mul_pow_of_hasSum_ball hr.1 hr.2 hg
  let term : ℕ → ℝ → ℂ := fun n θ ↦
    a n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n +
      conj (b n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n)
  let S : ℕ → ℝ → ℂ := fun N θ ↦ ∑ n ∈ Finset.range N, term n θ
  let F_lim : ℝ → ℂ := fun θ ↦
    h ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) + conj (g ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))
  have hterm_norm (n : ℕ) (θ : ℝ) : ‖term n θ‖ ≤ ‖a n‖ * r ^ n + ‖b n‖ * r ^ n := by
    have hz_norm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = r := by
      rw [norm_mul, Complex.norm_of_nonneg hr.1, Complex.norm_exp_ofReal_mul_I, mul_one]
    dsimp [term]
    calc
      ‖a n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n +
          conj (b n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n)‖
          ≤ ‖a n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n‖ +
              ‖conj (b n * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ n)‖ := norm_add_le _ _
      _ = ‖a n‖ * ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ ^ n +
            ‖b n‖ * ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ ^ n := by
            rw [Complex.norm_conj, norm_mul, norm_mul, norm_pow]
      _ = ‖a n‖ * r ^ n + ‖b n‖ * r ^ n := by rw [hz_norm]
  have hF_eq (θ : ℝ) : F_lim θ = ∑' n : ℕ, term n θ := by
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr.2
    have hha := hh z hz_ball
    have hhb : HasSum (fun n : ℕ ↦ conj (b n * z ^ n)) (conj (g z)) :=
      (conjCLE : ℂ →L[ℝ] ℂ).hasSum (hg z hz_ball)
    exact (hha.add hhb).tsum_eq.symm
  have hS_cont : ∀ N, Continuous (S N) := fun N ↦ by
    dsimp [S, term]
    fun_prop
  have h_unif : TendstoUniformlyOn S F_lim atTop [[-Real.pi, Real.pi]] := by
    have ht := tendstoUniformlyOn_tsum_nat (hua.add hub)
      (s := [[-Real.pi, Real.pi]]) (f := term) fun n θ _ ↦ hterm_norm n θ
    exact ht.congr_right fun θ _ ↦ (hF_eq θ).symm
  have h_unif_sq :
      TendstoUniformlyOn (fun N θ ↦ ‖S N θ‖ ^ 2) (fun θ ↦ ‖F_lim θ‖ ^ 2) atTop
        [[-Real.pi, Real.pi]] := by
    have hunif_norm := uniformContinuous_norm.comp_tendstoUniformlyOn h_unif
    have hcont_S : ∀ N, ContinuousOn (fun θ ↦ ‖S N θ‖) [[-Real.pi, Real.pi]] := fun N ↦
      (hS_cont N).norm.continuousOn
    have hcont_lim : ContinuousOn (fun θ ↦ ‖F_lim θ‖) [[-Real.pi, Real.pi]] :=
      hunif_norm.continuousOn (Frequently.of_forall hcont_S)
    obtain ⟨B, hB⟩ := isCompact_uIcc.bddAbove_image hcont_lim
    have hB_nonneg : 0 ≤ B :=
      (norm_nonneg (F_lim 0)).trans (hB ⟨0, mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos],
        Real.pi_nonneg⟩), rfl⟩)
    have h_bdd_N : ∀ᶠ N in atTop, ∀ θ ∈ [[-Real.pi, Real.pi]], ‖S N θ‖ ≤ B + 1 := by
      have hev := (Metric.tendstoUniformlyOn_iff.mp hunif_norm) 1 one_pos
      filter_upwards [hev] with N hN θ hθ
      have hle : ‖F_lim θ‖ ≤ B := hB ⟨θ, hθ, rfl⟩
      have hdist : |‖F_lim θ‖ - ‖S N θ‖| < 1 := by
        simpa only [Function.comp_apply, Real.dist_eq] using hN θ hθ
      linarith [abs_lt.mp hdist]
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hev := (Metric.tendstoUniformlyOn_iff.mp hunif_norm)
      (ε / (2 * (B + 1) + 1)) (by positivity)
    filter_upwards [hev, h_bdd_N] with N hN hBN θ hθ
    have hleF : ‖F_lim θ‖ ≤ B := hB ⟨θ, hθ, rfl⟩
    have hleS : ‖S N θ‖ ≤ B + 1 := hBN θ hθ
    have hdiff : |‖F_lim θ‖ - ‖S N θ‖| < ε / (2 * (B + 1) + 1) := by
      simpa only [Function.comp_apply, Real.dist_eq] using hN θ hθ
    have hsum_le : ‖F_lim θ‖ + ‖S N θ‖ ≤ 2 * (B + 1) := by linarith
    have hsum_nonneg : 0 ≤ ‖F_lim θ‖ + ‖S N θ‖ := by positivity
    rw [Real.dist_eq]
    calc
      |‖F_lim θ‖ ^ 2 - ‖S N θ‖ ^ 2|
          = |‖F_lim θ‖ - ‖S N θ‖| * (‖F_lim θ‖ + ‖S N θ‖) := by
            rw [sq_sub_sq, abs_mul, abs_of_nonneg hsum_nonneg, mul_comm]
      _ ≤ |‖F_lim θ‖ - ‖S N θ‖| * (2 * (B + 1)) :=
            mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ < (ε / (2 * (B + 1) + 1)) * (2 * (B + 1) + 1) := by
            have h1 : |‖F_lim θ‖ - ‖S N θ‖| * (2 * (B + 1)) ≤
                |‖F_lim θ‖ - ‖S N θ‖| * (2 * (B + 1) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            have h2 : |‖F_lim θ‖ - ‖S N θ‖| * (2 * (B + 1) + 1) <
                (ε / (2 * (B + 1) + 1)) * (2 * (B + 1) + 1) :=
              mul_lt_mul_of_pos_right hdiff (by positivity)
            exact lt_of_le_of_lt h1 h2
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have hcont_sq : ∀ᶠ N in atTop, ContinuousOn (fun θ ↦ ‖S N θ‖ ^ 2) [[-Real.pi, Real.pi]] :=
    Eventually.of_forall fun N ↦ ((hS_cont N).norm.pow 2).continuousOn
  have htend_int : Tendsto (fun N : ℕ ↦ ∫ θ in -Real.pi..Real.pi, ‖S N θ‖ ^ 2) atTop
      (𝓝 (∫ θ in -Real.pi..Real.pi, ‖F_lim θ‖ ^ 2)) :=
    h_unif_sq.tendsto_intervalIntegral_of_continuousOn (μ := volume) hcont_sq
  have htend_mean :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * r ^ (2 * n)) atTop
        (𝓝 (harmonicIntegralMeanSq (fun z ↦ h z + conj (g z)) r)) := by
    have hmul := htend_int.const_mul ((2 * Real.pi)⁻¹)
    refine hmul.congr fun N ↦ ?_
    exact intervalIntegral_partialHarmonic_norm_sq a b hb0 r N
  exact (hasSum_iff_tendsto_nat_of_nonneg
    (fun n ↦ mul_nonneg (by positivity) (pow_nonneg hr.1 _)) _).mpr htend_mean

/-! ### Forward integral-mean formulas on `HarmonicHardySpace` -/

namespace HarmonicHardySpace

/-- Radial Parseval `HasSum` formula for `f.diskFunction` on `|z| = r` (`0 ≤ r < 1`). -/
theorem hasSum_harmonicIntegralMeanSq_diskFunction (f : HarmonicHardySpace)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2) * r ^ (2 * n))
      (harmonicIntegralMeanSq f.diskFunction r) := by
  have h := hasSum_harmonicIntegralMeanSq_add_conj f.antiAnalyticCoeff_zero
    (fun _ hz ↦ f.hasSum_analyticPart hz) (fun _ hz ↦ f.hasSum_antiAnalyticPart hz) hr
  rwa [← f.diskFunction_def] at h

/-- Radial Parseval series formula
`M₂²(f.diskFunction, r) = ∑' n, (‖a_n‖^2 + ‖b_n‖^2) * r^(2n)` for `0 ≤ r < 1`. -/
theorem harmonicIntegralMeanSq_diskFunction_eq_tsum (f : HarmonicHardySpace)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    harmonicIntegralMeanSq f.diskFunction r =
      ∑' n : ℕ, (‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2) * r ^ (2 * n) :=
  (f.hasSum_harmonicIntegralMeanSq_diskFunction hr).tsum_eq.symm

/-- Radial Parseval `HasSum` formula for any ambient function `F : ℂ → ℂ` agreeing with
`f : HarmonicHardySpace` on `Metric.ball 0 1`. -/
theorem hasSum_harmonicIntegralMeanSq_of_eqOn_unitDisc (f : HarmonicHardySpace) {F : ℂ → ℂ}
    (hF : ∀ z : ball (0 : ℂ) 1, F z = f z) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2) * r ^ (2 * n))
      (harmonicIntegralMeanSq F r) := by
  have hcongr : harmonicIntegralMeanSq F r = harmonicIntegralMeanSq f.diskFunction r :=
    harmonicIntegralMeanSq_congr_unitDisc hr fun z hz ↦
      (hF ⟨z, hz⟩).trans (f.diskFunction_coe ⟨z, hz⟩).symm
  exact hcongr ▸ f.hasSum_harmonicIntegralMeanSq_diskFunction hr

/-- Radial Parseval `tsum` formula for any ambient function `F : ℂ → ℂ` agreeing with
`f : HarmonicHardySpace` on `Metric.ball 0 1`. -/
theorem harmonicIntegralMeanSq_eq_tsum_of_eqOn_unitDisc (f : HarmonicHardySpace) {F : ℂ → ℂ}
    (hF : ∀ z : ball (0 : ℂ) 1, F z = f z) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    harmonicIntegralMeanSq F r =
      ∑' n : ℕ, (‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2) * r ^ (2 * n) :=
  (f.hasSum_harmonicIntegralMeanSq_of_eqOn_unitDisc hF hr).tsum_eq.symm

/-- Monotonicity of `r ↦ harmonicIntegralMeanSq f.diskFunction r` for `0 ≤ r₁ ≤ r₂ < 1`. -/
theorem harmonicIntegralMeanSq_diskFunction_mono (f : HarmonicHardySpace) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    harmonicIntegralMeanSq f.diskFunction r₁ ≤ harmonicIntegralMeanSq f.diskFunction r₂ := by
  have hm₁ : r₁ ∈ Ico (0 : ℝ) 1 := ⟨hr₁, lt_of_le_of_lt hle hr₂⟩
  have hm₂ : r₂ ∈ Ico (0 : ℝ) 1 := ⟨hr₁.trans hle, hr₂⟩
  rw [f.harmonicIntegralMeanSq_diskFunction_eq_tsum hm₁,
    f.harmonicIntegralMeanSq_diskFunction_eq_tsum hm₂]
  refine (f.hasSum_harmonicIntegralMeanSq_diskFunction hm₁).summable.tsum_le_tsum (fun n ↦ ?_)
    (f.hasSum_harmonicIntegralMeanSq_diskFunction hm₂).summable
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hle (2 * n)) (by positivity)

/-- Monotonicity of `r ↦ harmonicIntegralMean f.diskFunction r` for `0 ≤ r₁ ≤ r₂ < 1`. -/
theorem harmonicIntegralMean_diskFunction_mono (f : HarmonicHardySpace) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    harmonicIntegralMean f.diskFunction r₁ ≤ harmonicIntegralMean f.diskFunction r₂ :=
  Real.sqrt_le_sqrt (f.harmonicIntegralMeanSq_diskFunction_mono hr₁ hle hr₂)

/-- `harmonicIntegralMean f.diskFunction` is `MonotoneOn` on `Set.Ico 0 1`. -/
theorem monotoneOn_harmonicIntegralMean_diskFunction (f : HarmonicHardySpace) :
    MonotoneOn (harmonicIntegralMean f.diskFunction) (Ico (0 : ℝ) 1) :=
  fun _ hr₁ _ hr₂ hle ↦ f.harmonicIntegralMean_diskFunction_mono hr₁.1 hle hr₂.2

/-- Upper bound `harmonicIntegralMeanSq f.diskFunction r ≤ ‖f‖ ^ 2` for `r ∈ Set.Ico 0 1`. -/
theorem harmonicIntegralMeanSq_diskFunction_le_norm_sq (f : HarmonicHardySpace)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    harmonicIntegralMeanSq f.diskFunction r ≤ ‖f‖ ^ 2 := by
  rw [f.harmonicIntegralMeanSq_diskFunction_eq_tsum hr, f.norm_sq_eq_tsum]
  refine (f.hasSum_harmonicIntegralMeanSq_diskFunction hr).summable.tsum_le_tsum (fun n ↦ ?_)
    f.summable_coeff_norm_sq
  have hpow : r ^ (2 * n) ≤ 1 := pow_le_one₀ hr.1 hr.2.le
  calc
    (‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2) * r ^ (2 * n)
        ≤ (‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2 := mul_one _

/-- Upper bound `harmonicIntegralMean f.diskFunction r ≤ ‖f‖` for `r ∈ Set.Ico 0 1`. -/
theorem harmonicIntegralMean_diskFunction_le_norm (f : HarmonicHardySpace)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    harmonicIntegralMean f.diskFunction r ≤ ‖f‖ := by
  rw [harmonicIntegralMean_def, ← Real.sqrt_sq (norm_nonneg f)]
  exact Real.sqrt_le_sqrt (f.harmonicIntegralMeanSq_diskFunction_le_norm_sq hr)

/-- Radial limit `M₂²(f.diskFunction, r) → ‖f‖ ^ 2` as `r → 1⁻`. -/
theorem tendsto_harmonicIntegralMeanSq_diskFunction (f : HarmonicHardySpace) :
    Tendsto (harmonicIntegralMeanSq f.diskFunction) (𝓝[<] 1) (𝓝 (‖f‖ ^ 2)) := by
  have htend_tsum :
      Tendsto (fun r : ℝ ↦
          ∑' n : ℕ, (‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2) * r ^ (2 * n))
        (𝓝[<] 1) (𝓝 (∑' n : ℕ, (‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2))) := by
    refine tendsto_tsum_of_dominated_convergence f.summable_coeff_norm_sq (fun n ↦ ?_) ?_
    · have hcont : Continuous (fun r : ℝ ↦
          (‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2) * r ^ (2 * n)) := by fun_prop
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr n
      have hpow_nonneg : 0 ≤ r ^ (2 * n) := pow_nonneg hr.1.le _
      have hpow_le : r ^ (2 * n) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hpow_nonneg)]
      calc
        (‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2) * r ^ (2 * n)
            ≤ (‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = ‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2 := mul_one _
  rw [f.norm_sq_eq_tsum]
  refine htend_tsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (f.harmonicIntegralMeanSq_diskFunction_eq_tsum ⟨hr.1.le, hr.2⟩).symm

/-- Radial limit `M₂(f.diskFunction, r) → ‖f‖` as `r → 1⁻`. -/
theorem tendsto_harmonicIntegralMean_diskFunction (f : HarmonicHardySpace) :
    Tendsto (harmonicIntegralMean f.diskFunction) (𝓝[<] 1) (𝓝 ‖f‖) := by
  have hsqrt :=
    (Real.continuous_sqrt.tendsto (‖f‖ ^ 2)).comp f.tendsto_harmonicIntegralMeanSq_diskFunction
  simpa only [Function.comp_def, ← harmonicIntegralMean_def, Real.sqrt_sq (norm_nonneg f)]
    using hsqrt

/-- Supremum formula `sSup (harmonicIntegralMean f.diskFunction '' Set.Ico 0 1) = ‖f‖`. -/
theorem sSup_harmonicIntegralMean_diskFunction (f : HarmonicHardySpace) :
    sSup (harmonicIntegralMean f.diskFunction '' Ico (0 : ℝ) 1) = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨harmonicIntegralMean f.diskFunction 0, 0, left_mem_Ico.mpr zero_lt_one, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    exact f.harmonicIntegralMean_diskFunction_le_norm hr
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hIoo : ∀ᶠ r in 𝓝[<] 1, r ∈ Ico (0 : ℝ) 1 :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun _ hr ↦ ⟨hr.1.le, hr.2⟩
    have hmem : ∀ᶠ r in 𝓝[<] 1,
        r ∈ Ico (0 : ℝ) 1 ∧ ‖f‖ - ε < harmonicIntegralMean f.diskFunction r :=
      hIoo.and
        (f.tendsto_harmonicIntegralMean_diskFunction.eventually (Ioi_mem_nhds (sub_lt_self _ hε)))
    obtain ⟨r, hr_mem, hr_lt⟩ := hmem.exists
    have hbdd : BddAbove (harmonicIntegralMean f.diskFunction '' Ico (0 : ℝ) 1) :=
      ⟨‖f‖, by rintro _ ⟨t, ht, rfl⟩; exact f.harmonicIntegralMean_diskFunction_le_norm ht⟩
    have hle_sup : harmonicIntegralMean f.diskFunction r ≤
        sSup (harmonicIntegralMean f.diskFunction '' Ico (0 : ℝ) 1) :=
      le_csSup hbdd ⟨r, hr_mem, rfl⟩
    linarith

end HarmonicHardySpace

/-! ### Converse characterization and unnormalized counterexample -/

private lemma memHarmonicHardySpace_and_norm_le_of_eventually_harmonicIntegralMean_le
    {F : ℂ → ℂ} (hF_harm : HarmonicOnNhd F (ball (0 : ℂ) 1)) {M : ℝ} (hM : 0 ≤ M)
    (hF_ev : ∀ᶠ r in 𝓝[<] 1, harmonicIntegralMean F r ≤ M) :
    ∃ h : MemHarmonicHardySpace ((ball (0 : ℂ) 1).domRestrict F),
      ‖(⟨(ball (0 : ℂ) 1).domRestrict F, h⟩ : HarmonicHardySpace)‖ ≤ M := by
  obtain ⟨h, g, hh_an, hg_an, hg0, hFeq⟩ :=
    exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hF_harm
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n h 0 / (n.factorial : ℂ)
  let b : ℕ → ℂ := fun n ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)
  have hb0 : b 0 = 0 := by simp [b, hg0]
  have hh_sum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (h z) :=
    fun _ hz ↦ HarmonicHardySpace.hasSum_taylor_unitDisc hh_an hz
  have hg_sum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b n * z ^ n) (g z) :=
    fun _ hz ↦ HarmonicHardySpace.hasSum_taylor_unitDisc hg_an hz
  have hparseval : ∀ r ∈ Ico (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * r ^ (2 * n)) (harmonicIntegralMeanSq F r) := by
    intro r hr
    have hcongr : harmonicIntegralMeanSq F r =
        harmonicIntegralMeanSq (fun z ↦ h z + conj (g z)) r :=
      harmonicIntegralMeanSq_congr_unitDisc hr hFeq
    exact hcongr ▸ hasSum_harmonicIntegralMeanSq_add_conj hb0 hh_sum hg_sum hr
  have hsum_range_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, (‖a n‖ ^ 2 + ‖b n‖ ^ 2) ≤ M ^ 2 := by
    intro N
    have htend_poly :
        Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * r ^ (2 * n))
          (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.range N, (‖a n‖ ^ 2 + ‖b n‖ ^ 2))) := by
      have hcont : Continuous
          (fun r : ℝ ↦ ∑ n ∈ Finset.range N, (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * r ^ (2 * n)) := by
        fun_prop
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend_poly ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hF_ev] with r hr hMr
    have hhr : HasSum (fun n : ℕ ↦ (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * r ^ (2 * n))
        (harmonicIntegralMeanSq F r) := hparseval r ⟨hr.1.le, hr.2⟩
    have hle_mean :
        ∑ n ∈ Finset.range N, (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * r ^ (2 * n) ≤
          harmonicIntegralMeanSq F r :=
      (hhr.summable.sum_le_tsum (Finset.range N) fun _ _ ↦
        mul_nonneg (by positivity) (pow_nonneg hr.1.le _)).trans_eq hhr.tsum_eq
    have hsq_le : harmonicIntegralMeanSq F r ≤ M ^ 2 := by
      rw [← harmonicIntegralMean_sq F r]
      exact pow_le_pow_left₀ (harmonicIntegralMean_nonneg F r) hMr 2
    exact hle_mean.trans hsq_le
  have hsum_coeff : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hsum_range_le
  have htsum_le : ∑' n : ℕ, (‖a n‖ ^ 2 + ‖b n‖ ^ 2) ≤ M ^ 2 :=
    hsum_coeff.tsum_le_of_sum_range_le hsum_range_le
  have hmem : MemHarmonicHardySpace ((ball (0 : ℂ) 1).domRestrict F) := by
    rw [memHarmonicHardySpace_iff]
    refine ⟨a, b, hb0, hsum_coeff, fun z ↦ ?_⟩
    refine ⟨h z, conj (g z), hh_sum z z.2,
      (conjCLE : ℂ →L[ℝ] ℂ).hasSum (hg_sum z z.2), ?_⟩
    exact hFeq z z.2
  refine ⟨hmem, ?_⟩
  let f : HarmonicHardySpace := ⟨(ball (0 : ℂ) 1).domRestrict F, hmem⟩
  have hcoeff : f.analyticCoeff = a ∧ f.antiAnalyticCoeff = b :=
    f.coeff_eq_of_hasSum_toFun hb0 fun z ↦
      ⟨h z, conj (g z), hh_sum z z.2, (conjCLE : ℂ →L[ℝ] ℂ).hasSum (hg_sum z z.2),
        hFeq z z.2⟩
  have hnorm_sq : ‖f‖ ^ 2 ≤ M ^ 2 := by
    rw [f.norm_sq_eq_tsum, hcoeff.1, hcoeff.2]
    exact htsum_le
  refine nonneg_le_nonneg_of_sq_le_sq hM ?_
  simpa only [pow_two] using hnorm_sq

/-- Converse and direct integral-mean characterization of $H_h^2(\mathbb{D})$: the restriction of
`F : ℂ → ℂ` to `Metric.ball 0 1` belongs to `MemHarmonicHardySpace` if and only if `F` is harmonic
on `Metric.ball 0 1` and its radial $L^2$ integral means `harmonicIntegralMean F r` are uniformly
bounded for `r ∈ Set.Ico 0 1`. -/
theorem memHarmonicHardySpace_domRestrict_iff_bdd_harmonicIntegralMean {F : ℂ → ℂ} :
    MemHarmonicHardySpace ((ball (0 : ℂ) 1).domRestrict F) ↔
      HarmonicOnNhd F (ball (0 : ℂ) 1) ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ico (0 : ℝ) 1, harmonicIntegralMean F r ≤ M := by
  constructor
  · intro hf
    let f : HarmonicHardySpace := ⟨(ball (0 : ℂ) 1).domRestrict F, hf⟩
    have hF_harm : HarmonicOnNhd F (ball (0 : ℂ) 1) :=
      (memHarmonicHardySpace_restrict_iff_harmonicOnNhd.mp hf).1
    refine ⟨hF_harm, ‖f‖, norm_nonneg f, fun r hr ↦ ?_⟩
    have hcongr : harmonicIntegralMean F r = harmonicIntegralMean f.diskFunction r :=
      harmonicIntegralMean_congr_unitDisc hr fun z hz ↦ by
        let wz : ball (0 : ℂ) 1 := ⟨z, hz⟩
        have h1 : f.diskFunction wz = f wz := f.diskFunction_coe wz
        have h2 : f wz = F z := by
          rw [← f.toFun_eq_coe]
          rfl
        exact (h1.trans h2).symm
    rw [hcongr]
    exact f.harmonicIntegralMean_diskFunction_le_norm hr
  · rintro ⟨hF_harm, M, hM, hFbdd⟩
    have hev : ∀ᶠ r in 𝓝[<] 1, harmonicIntegralMean F r ≤ M :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ hFbdd r ⟨hr.1.le, hr.2⟩
    exact (memHarmonicHardySpace_and_norm_le_of_eventually_harmonicIntegralMean_le
      hF_harm hM hev).1

/-- Norm bound from uniform radial $L^2$ integral-mean boundedness on `Metric.ball 0 1`. -/
theorem norm_mk_domRestrict_le_of_harmonicIntegralMean_le {F : ℂ → ℂ}
    (hF_harm : HarmonicOnNhd F (ball (0 : ℂ) 1)) {M : ℝ} (hM : 0 ≤ M)
    (hFbdd : ∀ r ∈ Ico (0 : ℝ) 1, harmonicIntegralMean F r ≤ M)
    (hmem : MemHarmonicHardySpace ((ball (0 : ℂ) 1).domRestrict F)) :
    ‖(⟨(ball (0 : ℂ) 1).domRestrict F, hmem⟩ : HarmonicHardySpace)‖ ≤ M := by
  have hev : ∀ᶠ r in 𝓝[<] 1, harmonicIntegralMean F r ≤ M :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ hFbdd r ⟨hr.1.le, hr.2⟩
  obtain ⟨_, hle⟩ :=
    memHarmonicHardySpace_and_norm_le_of_eventually_harmonicIntegralMean_le hF_harm hM hev
  exact hle

/-- Radial-limit version of the converse characterization: if `F : ℂ → ℂ` is harmonic on
`Metric.ball 0 1` and `harmonicIntegralMean F r → M` as `r → 1⁻`, then `(ball 0 1).domRestrict F`
belongs to `MemHarmonicHardySpace`. -/
theorem memHarmonicHardySpace_domRestrict_of_tendsto_harmonicIntegralMean {F : ℂ → ℂ}
    (hF_harm : HarmonicOnNhd F (ball (0 : ℂ) 1)) {M : ℝ}
    (hF_lim : Tendsto (harmonicIntegralMean F) (𝓝[<] 1) (𝓝 M)) :
    MemHarmonicHardySpace ((ball (0 : ℂ) 1).domRestrict F) := by
  have hM : 0 ≤ M :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hF_lim
      (Eventually.of_forall fun r ↦ harmonicIntegralMean_nonneg F r)
  have hev : ∀ᶠ r in 𝓝[<] 1, harmonicIntegralMean F r ≤ M + 1 :=
    (hF_lim.eventually (Iio_mem_nhds (lt_add_one M))).mono fun _ hr ↦ hr.le
  exact (memHarmonicHardySpace_and_norm_le_of_eventually_harmonicIntegralMean_le
    hF_harm (by linarith) hev).1

/-- In the radial-limit converse characterization, the resulting `HarmonicHardySpace` norm equals
the limit `M`. -/
theorem norm_mk_domRestrict_eq_of_tendsto_harmonicIntegralMean {F : ℂ → ℂ} {M : ℝ}
    (hF_lim : Tendsto (harmonicIntegralMean F) (𝓝[<] 1) (𝓝 M))
    (hmem : MemHarmonicHardySpace ((ball (0 : ℂ) 1).domRestrict F)) :
    ‖(⟨(ball (0 : ℂ) 1).domRestrict F, hmem⟩ : HarmonicHardySpace)‖ = M := by
  let f : HarmonicHardySpace := ⟨(ball (0 : ℂ) 1).domRestrict F, hmem⟩
  have hcongr : harmonicIntegralMean F =ᶠ[𝓝[<] 1] harmonicIntegralMean f.diskFunction := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    refine harmonicIntegralMean_congr_unitDisc ⟨hr.1.le, hr.2⟩ fun z hz ↦ ?_
    let wz : ball (0 : ℂ) 1 := ⟨z, hz⟩
    have h1 : f.diskFunction wz = f wz := f.diskFunction_coe wz
    have h2 : f wz = F z := by
      rw [← f.toFun_eq_coe]
      rfl
    exact (h1.trans h2).symm
  exact tendsto_nhds_unique (f.tendsto_harmonicIntegralMean_diskFunction.congr' hcongr.symm) hF_lim

/-- Counterexample showing that omitting the canonical normalization `b 0 = 0` invalidates the
radial Parseval formula: for `a = (1, 0, …)` and `b = (1, 0, …)` and
`F z = (∑' n, a n * z^n) + (∑' n, conj (b n * z^n))`, every circle `r ∈ [0, 1)` satisfies
`harmonicIntegralMeanSq F r = 4` while `∑' n, (‖a n‖^2 + ‖b n‖^2) * r^(2n) = 2`. -/
theorem exists_unnormalized_harmonicIntegralMeanSq_ne_tsum :
    ∃ a b : ℕ → ℂ,
      Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2) ∧
      ∀ r ∈ Ico (0 : ℝ) 1,
        let F : ℂ → ℂ := fun z ↦ (∑' n : ℕ, a n * z ^ n) + ∑' n : ℕ, conj (b n * z ^ n)
        harmonicIntegralMeanSq F r = 4 ∧
        (∑' n : ℕ, (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * r ^ (2 * n)) = 2 ∧
        harmonicIntegralMeanSq F r ≠ ∑' n : ℕ, (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * r ^ (2 * n) ∧
        harmonicIntegralMean F r = 2 ∧
        harmonicIntegralMean F r ≠ Real.sqrt 2 := by
  let a : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
  let b : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
  have hsum_ab : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2) := by
    have hfun : (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2) = fun n : ℕ ↦ if n = 0 then (2 : ℝ) else 0 := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [a, b]; norm_num
      · simp [a, b, hn]
    exact hfun ▸ (hasSum_ite_eq 0 (2 : ℝ)).summable
  refine ⟨a, b, hsum_ab, fun r _ ↦ ?_⟩
  let F : ℂ → ℂ := fun z ↦ (∑' n : ℕ, a n * z ^ n) + ∑' n : ℕ, conj (b n * z ^ n)
  have hF_const : ∀ z : ℂ, F z = 2 := fun z ↦ by
    have ha : (∑' n : ℕ, a n * z ^ n) = 1 := by
      have hfun : (fun n : ℕ ↦ a n * z ^ n) = fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0 := by
        ext n; rcases eq_or_ne n 0 with rfl | hn <;> simp [a, *]
      rw [hfun, tsum_ite_eq]
    have hb : (∑' n : ℕ, conj (b n * z ^ n)) = 1 := by
      have hfun : (fun n : ℕ ↦ conj (b n * z ^ n)) =
          fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0 := by
        ext n; rcases eq_or_ne n 0 with rfl | hn <;> simp [b, *]
      rw [hfun, tsum_ite_eq]
    change (∑' n : ℕ, a n * z ^ n) + ∑' n : ℕ, conj (b n * z ^ n) = 2
    rw [ha, hb]
    norm_num
  have hM2_sq : harmonicIntegralMeanSq F r = 4 := by
    rw [harmonicIntegralMeanSq_def]
    simp_rw [hF_const]
    have hnorm2 : ‖(2 : ℂ)‖ ^ 2 = (4 : ℝ) := by norm_num
    simp_rw [hnorm2, intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]
    have hpi : (2 * Real.pi)⁻¹ * ((Real.pi + Real.pi) * 4) = 4 := by
      have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
      rw [h2pi, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]
    exact hpi
  have htsum : (∑' n : ℕ, (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * r ^ (2 * n)) = 2 := by
    have hfun : (fun n : ℕ ↦ (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * r ^ (2 * n)) =
        fun n : ℕ ↦ if n = 0 then (2 : ℝ) else 0 := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [a, b]; norm_num
      · simp [a, b, hn]
    rw [hfun, tsum_ite_eq]
  have hM2 : harmonicIntegralMean F r = 2 := by
    rw [harmonicIntegralMean_def, hM2_sq, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hne_sqrt : (2 : ℝ) ≠ Real.sqrt 2 := by
    intro h
    have hsq : (2 : ℝ) ^ 2 = Real.sqrt 2 ^ 2 := congrArg (· ^ 2) h
    norm_num at hsq
  refine ⟨hM2_sq, htsum, by rw [hM2_sq, htsum]; norm_num, hM2, ?_⟩
  rw [hM2]
  exact hne_sqrt

end Papers.arxiv_2410_22045
