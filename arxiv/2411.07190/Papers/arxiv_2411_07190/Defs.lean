module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Application of Meyer's
   theorem on quasicrystals to exponential polynomials and Dirichlet series", arXiv:2411.07190,
   https://arxiv.org/abs/2411.07190, DOI: https://doi.org/10.1007/s00013-025-02140-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07190/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Definitions and Analytic Infrastructure for Exponential Polynomials and Dirichlet Series

Core definitions and basic analytic properties for S. Yu. Favorov,
*Application of Meyer's theorem on quasicrystals to exponential polynomials and Dirichlet series*
(`arXiv:2411.07190`):

1. **Finite exponential polynomials** `ExpPoly`: finite linear combinations
   `P(z) = ∑ j, q_j * exp (2 * π * i * ω_j * z)` with complex coefficients `q_j` and real
   frequencies `ω_j`.
2. **Absolutely convergent Dirichlet series** `DirichletSeries`: series
   `Q(z) = ∑' ω, q_ω * exp (2 * π * i * ω * z)` with `supp(q) ⊆ Ω` for a bounded set `Ω ⊆ ℝ`
   and `∑' ω, ‖q_ω‖ < ∞`, together with entirety, term-by-term differentiation, and uniform strip
   bounds.
3. **Real-rootedness and finite products of sines**: `HasOnlyRealZeros` and
   `IsFiniteProductOfSines`, plus normal-form reduction to nonzero leading constant and strictly
   positive frequencies.
4. **Logarithmic-derivative half-plane expansions and linear growth**:
   `HasLogDerivHalfPlaneExpansion` and `HasLinearCoeffGrowth`.
5. **Bohr almost periodicity on horizontal strips**: `IsAlmostPeriodicOnStrip`.

## Main declarations

* `Papers.arxiv_2411_07190.ExpPoly`, `Papers.arxiv_2411_07190.ExpPoly.eval`,
  `Papers.arxiv_2411_07190.ExpPoly.differentiable`,
  `Papers.arxiv_2411_07190.ExpPoly.deriv_apply`
* `Papers.arxiv_2411_07190.DirichletSeries`,
  `Papers.arxiv_2411_07190.DirichletSeries.ofExpPoly`,
  `Papers.arxiv_2411_07190.DirichletSeries.differentiable`,
  `Papers.arxiv_2411_07190.DirichletSeries.deriv_apply`,
  `Papers.arxiv_2411_07190.DirichletSeries.norm_le_on_strip`,
  `Papers.arxiv_2411_07190.DirichletSeries.norm_deriv_le_on_strip`
* `Papers.arxiv_2411_07190.HasOnlyRealZeros`,
  `Papers.arxiv_2411_07190.IsFiniteProductOfSines`,
  `Papers.arxiv_2411_07190.isFiniteProductOfSines_iff_pos_freq`
* `Papers.arxiv_2411_07190.HasLogDerivHalfPlaneExpansion`,
  `Papers.arxiv_2411_07190.HasLinearCoeffGrowth`,
  `Papers.arxiv_2411_07190.IsAlmostPeriodicOnStrip`

## Source correspondence

From `main.tex` (`arXiv:2411.07190`):
* `\label{s}`: `ExpPoly`, `ExpPoly.eval`
* `\label{S}`: `DirichletSeries`, `DirichletSeries.ofExpPoly`, `DirichletSeries.differentiable`,
  `DirichletSeries.deriv_apply`
* `\label{sin}`: `IsFiniteProductOfSines`, `isFiniteProductOfSines_iff_pos_freq`
* `\label{Q}`: `HasLogDerivHalfPlaneExpansion`
* `\label{Qr}`: `HasLinearCoeffGrowth`
* Strip almost periodicity (lines 145–152): `IsAlmostPeriodicOnStrip`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2411_07190

/-! ### 1. Finite Exponential Polynomials -/

/-- A finite exponential polynomial `P(z) = ∑ j : Fin N, coeff j * exp (2 * π * i * freq j * z)`
with complex coefficients `coeff j` and real frequencies `freq j`. -/
@[ext]
structure ExpPoly where
  /-- Number of exponential terms. -/
  numTerms : ℕ
  /-- Complex coefficients `q_j`. -/
  coeff : Fin numTerms → ℂ
  /-- Real frequencies `ω_j`. -/
  freq : Fin numTerms → ℝ

namespace ExpPoly

/-- Evaluation of a finite exponential polynomial `P` at `z : ℂ`. -/
def eval (P : ExpPoly) (z : ℂ) : ℂ :=
  ∑ j : Fin P.numTerms, P.coeff j * Complex.exp (2 * Real.pi * Complex.I * (P.freq j : ℂ) * z)

instance : CoeFun ExpPoly (fun _ ↦ ℂ → ℂ) where
  coe := eval

/-- Unfolding lemma for evaluating an exponential polynomial. -/
theorem eval_def (P : ExpPoly) (z : ℂ) :
    P z = ∑ j : Fin P.numTerms,
      P.coeff j * Complex.exp (2 * Real.pi * Complex.I * (P.freq j : ℂ) * z) :=
  rfl

/-- Every finite exponential polynomial is entire on `ℂ`. -/
theorem differentiable (P : ExpPoly) : Differentiable ℂ (P : ℂ → ℂ) := by
  unfold eval
  fun_prop

/-- Exact derivative of a finite exponential polynomial at `z : ℂ`. -/
theorem deriv_apply (P : ExpPoly) (z : ℂ) :
    deriv (P : ℂ → ℂ) z =
      ∑ j : Fin P.numTerms,
        (2 * Real.pi * Complex.I * (P.freq j : ℂ) * P.coeff j) *
          Complex.exp (2 * Real.pi * Complex.I * (P.freq j : ℂ) * z) := by
  have hterm : ∀ j : Fin P.numTerms,
      HasDerivAt
        (fun w : ℂ ↦ P.coeff j * Complex.exp (2 * Real.pi * Complex.I * (P.freq j : ℂ) * w))
        ((2 * Real.pi * Complex.I * (P.freq j : ℂ) * P.coeff j) *
          Complex.exp (2 * Real.pi * Complex.I * (P.freq j : ℂ) * z)) z := by
    intro j
    have hlin : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * (P.freq j : ℂ) * w)
        (2 * Real.pi * Complex.I * (P.freq j : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * (P.freq j : ℂ))
    have hexp : HasDerivAt
        (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * (P.freq j : ℂ) * w))
        (Complex.exp (2 * Real.pi * Complex.I * (P.freq j : ℂ) * z) *
          (2 * Real.pi * Complex.I * (P.freq j : ℂ))) z :=
      (Complex.hasDerivAt_exp _).comp z hlin
    convert hexp.const_mul (P.coeff j) using 1
    ring
  have hsum : HasDerivAt (P : ℂ → ℂ)
      (∑ j : Fin P.numTerms,
        (2 * Real.pi * Complex.I * (P.freq j : ℂ) * P.coeff j) *
          Complex.exp (2 * Real.pi * Complex.I * (P.freq j : ℂ) * z)) z :=
    HasDerivAt.fun_sum fun j _ ↦ hterm j
  exact hsum.deriv

end ExpPoly

/-! ### 2. Absolutely Convergent Dirichlet Series with Imaginary Exponents -/

/-- An absolutely convergent Dirichlet series `Q(z) = ∑' ω : ℝ, coeff ω * exp (2 * π * i * ω * z)`
whose frequency support is contained in a bounded set `freqSet ⊆ ℝ`. -/
@[ext]
structure DirichletSeries where
  /-- Ambient bounded set of real frequencies `Ω ⊆ ℝ`. -/
  freqSet : Set ℝ
  /-- Complex coefficients `q_ω` indexed by `ω : ℝ`. -/
  coeff : ℝ → ℂ
  /-- Boundedness of the frequency set `Ω`. -/
  isBounded_freqSet : Bornology.IsBounded freqSet
  /-- Support of `coeff` is contained in `freqSet`. -/
  support_coeff_subset : Function.support coeff ⊆ freqSet
  /-- Absolute summability of the coefficients (`∑' ω, ‖coeff ω‖ < ∞`). -/
  summable_norm_coeff : Summable fun ω : ℝ ↦ ‖coeff ω‖

namespace DirichletSeries

/-- Evaluation of an absolutely convergent Dirichlet series `Q` at `z : ℂ`. -/
def eval (Q : DirichletSeries) (z : ℂ) : ℂ :=
  ∑' ω : ℝ, Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z)

instance : CoeFun DirichletSeries (fun _ ↦ ℂ → ℂ) where
  coe := eval

/-- Unfolding lemma for evaluating a Dirichlet series. -/
theorem eval_def (Q : DirichletSeries) (z : ℂ) :
    Q z = ∑' ω : ℝ, Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z) :=
  rfl

/-- Every Dirichlet series admits a finite radius `M ≥ 0` bounding `|ω|` on
`Function.support coeff`. -/
theorem exists_freq_bound (Q : DirichletSeries) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω : ℝ, Q.coeff ω ≠ 0 → |ω| ≤ M := by
  obtain ⟨R, hR⟩ := Q.isBounded_freqSet.subset_closedBall (0 : ℝ)
  refine ⟨max R 0, le_max_right R 0, fun ω hω ↦ ?_⟩
  have hmem : ω ∈ Metric.closedBall (0 : ℝ) R := hR (Q.support_coeff_subset hω)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  exact hmem.trans (le_max_left R 0)

/-- The exponential summand of `Q` at `z : ℂ` is norm-summable. -/
theorem summable_norm_term (Q : DirichletSeries) (z : ℂ) :
    Summable fun ω : ℝ ↦ ‖Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z)‖ := by
  obtain ⟨M, _, hM⟩ := Q.exists_freq_bound
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ω ↦ ?_)
    (Q.summable_norm_coeff.mul_right (Real.exp (2 * Real.pi * M * |z.im|)))
  by_cases hω : Q.coeff ω = 0
  · simp [hω]
  · have hre : (2 * Real.pi * Complex.I * (ω : ℂ) * z).re = -2 * Real.pi * ω * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, Complex.norm_exp, hre]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hωM : |ω| ≤ M := hM ω hω
    have hprod : -ω * z.im ≤ M * |z.im| := by
      calc -ω * z.im ≤ |-ω * z.im| := le_abs_self _
        _ = |ω| * |z.im| := by rw [abs_mul, abs_neg]
        _ ≤ M * |z.im| := mul_le_mul_of_nonneg_right hωM (abs_nonneg z.im)
    nlinarith [Real.pi_pos]

/-- The exponential summand of `Q` at `z : ℂ` is summable. -/
theorem summable_term (Q : DirichletSeries) (z : ℂ) :
    Summable fun ω : ℝ ↦ Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z) :=
  (Q.summable_norm_term z).of_norm

/-- Uniform norm bound for `Q z` on any horizontal strip `|z.im| ≤ Y`. -/
theorem norm_le_on_strip (Q : DirichletSeries) (Y : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.im| ≤ Y → ‖Q z‖ ≤ C := by
  obtain ⟨M, hM0, hM⟩ := Q.exists_freq_bound
  refine ⟨(∑' ω : ℝ, ‖Q.coeff ω‖) * Real.exp (2 * Real.pi * M * Y),
    mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (Real.exp_pos _).le, fun z hz ↦ ?_⟩
  rw [eval_def]
  calc ‖∑' ω : ℝ, Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z)‖
      ≤ ∑' ω : ℝ, ‖Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z)‖ :=
        norm_tsum_le_tsum_norm (Q.summable_norm_term z)
    _ ≤ ∑' ω : ℝ, ‖Q.coeff ω‖ * Real.exp (2 * Real.pi * M * Y) := by
        refine (Q.summable_norm_term z).tsum_le_tsum (fun ω ↦ ?_)
          (Q.summable_norm_coeff.mul_right _)
        by_cases hω : Q.coeff ω = 0
        · simp [hω]
        · have hre : (2 * Real.pi * Complex.I * (ω : ℂ) * z).re = -2 * Real.pi * ω * z.im := by
            simp [Complex.mul_re, Complex.mul_im]
          rw [norm_mul, Complex.norm_exp, hre]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          have hprod : -ω * z.im ≤ M * Y := by
            calc -ω * z.im ≤ |-ω * z.im| := le_abs_self _
              _ = |ω| * |z.im| := by rw [abs_mul, abs_neg]
              _ ≤ M * Y := mul_le_mul (hM ω hω) hz (abs_nonneg z.im) hM0
          nlinarith [Real.pi_pos]
    _ = (∑' ω : ℝ, ‖Q.coeff ω‖) * Real.exp (2 * Real.pi * M * Y) := tsum_mul_right

/-- Every Dirichlet series `Q` is entire on `ℂ`. -/
theorem differentiable (Q : DirichletSeries) : Differentiable ℂ (Q : ℂ → ℂ) := by
  rw [← differentiableOn_univ]
  obtain ⟨M, hM0, hM⟩ := Q.exists_freq_bound
  have hunif : ∀ K : Set ℂ, K ⊆ Set.univ → IsCompact K →
      TendstoUniformlyOn
        (fun s : Finset ℝ ↦ fun z : ℂ ↦
          ∑ ω ∈ s, Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z))
        (Q : ℂ → ℂ) atTop K := by
    intro K _ hK
    by_cases hKne : K.Nonempty
    · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      let Y : ℝ := max R 0
      refine tendstoUniformlyOn_tsum
        (Q.summable_norm_coeff.mul_right (Real.exp (2 * Real.pi * M * Y))) fun ω z hz ↦ ?_
      by_cases hω : Q.coeff ω = 0
      · simp [hω]
      · have hre : (2 * Real.pi * Complex.I * (ω : ℂ) * z).re = -2 * Real.pi * ω * z.im := by
          simp [Complex.mul_re, Complex.mul_im]
        have hzim : |z.im| ≤ Y := by
          have hwR : ‖z‖ ≤ R := by simpa using hR hz
          exact (Complex.abs_im_le_norm z).trans (hwR.trans (le_max_left R 0))
        rw [norm_mul, Complex.norm_exp, hre]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        have hprod : -ω * z.im ≤ M * Y := by
          calc -ω * z.im ≤ |-ω * z.im| := le_abs_self _
            _ = |ω| * |z.im| := by rw [abs_mul, abs_neg]
            _ ≤ M * Y := mul_le_mul (hM ω hω) hzim (abs_nonneg z.im) hM0
        nlinarith [Real.pi_pos]
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      simp [TendstoUniformlyOn]
  have hloc : TendstoLocallyUniformlyOn
      (fun s : Finset ℝ ↦ fun z : ℂ ↦
        ∑ ω ∈ s, Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z))
      (Q : ℂ → ℂ) atTop Set.univ :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr hunif
  refine hloc.differentiableOn (Eventually.of_forall fun s ↦ ?_) isOpen_univ
  exact (Differentiable.fun_sum fun ω _ ↦ by fun_prop).differentiableOn

/-- The term-by-term differentiated Dirichlet series `Q'`. -/
def derivSeries (Q : DirichletSeries) : DirichletSeries where
  freqSet := Q.freqSet
  coeff ω := 2 * Real.pi * Complex.I * (ω : ℂ) * Q.coeff ω
  isBounded_freqSet := Q.isBounded_freqSet
  support_coeff_subset ω hω := Q.support_coeff_subset fun h0 ↦ hω (by simp [h0])
  summable_norm_coeff := by
    obtain ⟨M, _, hM⟩ := Q.exists_freq_bound
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ω ↦ ?_)
      (Q.summable_norm_coeff.mul_left (2 * Real.pi * M))
    by_cases hω : Q.coeff ω = 0
    · simp [hω]
    · have hnorm : ‖2 * Real.pi * Complex.I * (ω : ℂ) * Q.coeff ω‖ =
          2 * Real.pi * |ω| * ‖Q.coeff ω‖ := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs]
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM ω hω) (by positivity)) (norm_nonneg _)

/-- Frequency set of `Q.derivSeries`. -/
@[simp]
theorem derivSeries_freqSet (Q : DirichletSeries) :
    Q.derivSeries.freqSet = Q.freqSet :=
  rfl

/-- Coefficient formula for `Q.derivSeries` at frequency `ω : ℝ`. -/
@[simp]
theorem derivSeries_coeff (Q : DirichletSeries) (ω : ℝ) :
    Q.derivSeries.coeff ω = 2 * Real.pi * Complex.I * (ω : ℂ) * Q.coeff ω :=
  rfl

/-- Exact derivative formula `deriv Q z = Q.derivSeries z`. -/
theorem deriv_apply (Q : DirichletSeries) (z : ℂ) :
    deriv (Q : ℂ → ℂ) z = Q.derivSeries z := by
  obtain ⟨M, hM0, hM⟩ := Q.exists_freq_bound
  let F : Finset ℝ → ℂ → ℂ := fun s w ↦
    ∑ ω ∈ s, Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w)
  have hF_diff : ∀ s : Finset ℝ, DifferentiableOn ℂ (F s) Set.univ := fun s ↦
    (Differentiable.fun_sum fun ω _ ↦ by fun_prop).differentiableOn
  have hF_unif : TendstoLocallyUniformlyOn F (Q : ℂ → ℂ) atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    by_cases hKne : K.Nonempty
    · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      let Y : ℝ := max R 0
      refine tendstoUniformlyOn_tsum
        (Q.summable_norm_coeff.mul_right (Real.exp (2 * Real.pi * M * Y))) fun ω w hw ↦ ?_
      by_cases hω : Q.coeff ω = 0
      · simp [hω]
      · have hre : (2 * Real.pi * Complex.I * (ω : ℂ) * w).re = -2 * Real.pi * ω * w.im := by
          simp [Complex.mul_re, Complex.mul_im]
        have hwim : |w.im| ≤ Y := by
          have hwR : ‖w‖ ≤ R := by simpa using hR hw
          exact (Complex.abs_im_le_norm w).trans (hwR.trans (le_max_left R 0))
        rw [norm_mul, Complex.norm_exp, hre]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        have hprod : -ω * w.im ≤ M * Y := by
          calc -ω * w.im ≤ |-ω * w.im| := le_abs_self _
            _ = |ω| * |w.im| := by rw [abs_mul, abs_neg]
            _ ≤ M * Y := mul_le_mul (hM ω hω) hwim (abs_nonneg w.im) hM0
        nlinarith [Real.pi_pos]
    · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne; simp [TendstoUniformlyOn]
  have hderiv_lim :
      Tendsto (fun s : Finset ℝ ↦ deriv (F s) z) atTop (𝓝 (deriv (Q : ℂ → ℂ) z)) :=
    (hF_unif.deriv (Eventually.of_forall hF_diff) isOpen_univ).tendsto_at (Set.mem_univ z)
  have hderiv_eq : ∀ s : Finset ℝ, deriv (F s) z =
      ∑ ω ∈ s,
        Q.derivSeries.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z) := by
    intro s
    have hsum : HasDerivAt (F s)
        (∑ ω ∈ s,
          Q.derivSeries.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z)) z := by
      refine HasDerivAt.fun_sum fun ω _ ↦ ?_
      have hlin : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * (ω : ℂ) * w)
          (2 * Real.pi * Complex.I * (ω : ℂ)) z := by
        simpa using (hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * (ω : ℂ))
      have hexp : HasDerivAt
          (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w))
          (Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z) *
            (2 * Real.pi * Complex.I * (ω : ℂ))) z :=
        (Complex.hasDerivAt_exp _).comp z hlin
      convert hexp.const_mul (Q.coeff ω) using 1
      simp only [derivSeries]; ring
    exact hsum.deriv
  simp_rw [hderiv_eq] at hderiv_lim
  exact tendsto_nhds_unique hderiv_lim (Q.derivSeries.summable_term z).hasSum

/-- Uniform norm bound for `deriv Q z` on any horizontal strip `|z.im| ≤ Y`. -/
theorem norm_deriv_le_on_strip (Q : DirichletSeries) (Y : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.im| ≤ Y → ‖deriv (Q : ℂ → ℂ) z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := Q.derivSeries.norm_le_on_strip Y
  refine ⟨C, hC0, fun z hz ↦ ?_⟩
  rw [Q.deriv_apply z]
  exact hC z hz

/-- Embedding a finite exponential polynomial `P` as a `DirichletSeries`. -/
def ofExpPoly (P : ExpPoly) : DirichletSeries where
  freqSet := Finset.univ.image P.freq
  coeff ω := ∑ j : Fin P.numTerms, if P.freq j = ω then P.coeff j else 0
  isBounded_freqSet := (Finset.finite_toSet _).isBounded
  support_coeff_subset ω hω := by
    simp only [Function.mem_support, ne_eq] at hω
    by_contra hnot
    apply hω
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hj
    exfalso
    apply hnot
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨j, hj⟩
  summable_norm_coeff := by
    refine summable_of_ne_finset_zero (s := Finset.univ.image P.freq) fun ω hω ↦ ?_
    rw [norm_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hj
    exfalso
    apply hω
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩

/-- Evaluation of `DirichletSeries.ofExpPoly P` agrees pointwise with `P`. -/
@[simp]
theorem ofExpPoly_apply (P : ExpPoly) (z : ℂ) :
    (ofExpPoly P : DirichletSeries) z = P z := by
  rw [eval_def, ExpPoly.eval_def]
  have hsupp : ∀ ω ∉ Finset.univ.image P.freq,
      (ofExpPoly P).coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z) = 0 := by
    intro ω hω
    have hc0 : (ofExpPoly P).coeff ω = 0 := by
      dsimp only [ofExpPoly]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [ite_eq_right_iff]
      intro hj
      exact False.elim (hω (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩))
    simp [hc0]
  rw [tsum_eq_sum hsupp]
  simp only [ofExpPoly, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm (β := ℂ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (P.freq j)]
  · simp
  · intro ω _ hne
    rw [ite_eq_right_iff]
    intro h
    exact (hne h.symm).elim
  · intro hnot
    exact False.elim (hnot (Finset.mem_image_of_mem P.freq (Finset.mem_univ j)))

end DirichletSeries

/-! ### 3. Real-Rootedness, Finite Products of Sines, and Half-Plane Expansions -/

/-- A function `f : ℂ → ℂ` has *only real zeros* if every zero `z` of `f` satisfies `z.im = 0`. -/
def HasOnlyRealZeros (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, f z = 0 → z.im = 0

/-- Unfolding lemma for `HasOnlyRealZeros`. -/
theorem hasOnlyRealZeros_def (f : ℂ → ℂ) :
    HasOnlyRealZeros f ↔ ∀ z : ℂ, f z = 0 → z.im = 0 :=
  Iff.rfl

/-- Any function with only real zeros is nonzero at `Complex.I`, hence not identically zero. -/
theorem HasOnlyRealZeros.apply_I_ne_zero {f : ℂ → ℂ} (hf : HasOnlyRealZeros f) :
    f Complex.I ≠ 0 := by
  intro h0
  have him := hf Complex.I h0
  simp at him

/-- Representation `\eqref{sin}` of Favorov: `f(z) = C * exp (i * a * z) * ∏ j, sin (α_j z + β_j)`
with `C : ℂ` and `a, α_j, β_j : ℝ`. -/
def IsFiniteProductOfSines (f : ℂ → ℂ) : Prop :=
  ∃ (C : ℂ) (a : ℝ) (J : ℕ) (α β : Fin J → ℝ),
    ∀ z : ℂ,
      f z = C * Complex.exp (Complex.I * (a : ℂ) * z) *
        ∏ j : Fin J, Complex.sin ((α j : ℂ) * z + (β j : ℂ))

/-- Unfolding lemma for `IsFiniteProductOfSines`. -/
theorem isFiniteProductOfSines_def (f : ℂ → ℂ) :
    IsFiniteProductOfSines f ↔
      ∃ (C : ℂ) (a : ℝ) (J : ℕ) (α β : Fin J → ℝ),
        ∀ z : ℂ,
          f z = C * Complex.exp (Complex.I * (a : ℂ) * z) *
            ∏ j : Fin J, Complex.sin ((α j : ℂ) * z + (β j : ℂ)) :=
  Iff.rfl

/-- Normal-form characterization of `IsFiniteProductOfSines` for functions with only real zeros:
one can take `C ≠ 0` and strictly positive frequencies `0 < α j` for every `j`. -/
theorem isFiniteProductOfSines_iff_pos_freq {f : ℂ → ℂ} (hf : HasOnlyRealZeros f) :
    IsFiniteProductOfSines f ↔
      ∃ (C : ℂ) (a : ℝ) (J : ℕ) (α β : Fin J → ℝ),
        C ≠ 0 ∧ (∀ j : Fin J, 0 < α j) ∧
        ∀ z : ℂ,
          f z = C * Complex.exp (Complex.I * (a : ℂ) * z) *
            ∏ j : Fin J, Complex.sin ((α j : ℂ) * z + (β j : ℂ)) := by
  refine ⟨?_, fun ⟨C, a, J, α, β, _, _, hrepr⟩ ↦ ⟨C, a, J, α, β, hrepr⟩⟩
  rintro ⟨C, a, J, α, β, hrepr⟩
  have hC : C ≠ 0 := by
    intro hC0
    apply hf.apply_I_ne_zero
    simp [hrepr Complex.I, hC0]
  have h_ind : ∀ (J : ℕ) (C : ℂ) (α β : Fin J → ℝ),
      C ≠ 0 → (∀ j : Fin J, α j = 0 → Complex.sin (β j : ℂ) ≠ 0) →
      ∃ (C' : ℂ) (J' : ℕ) (α' β' : Fin J' → ℝ),
        C' ≠ 0 ∧ (∀ j : Fin J', 0 < α' j) ∧
        ∀ z : ℂ,
          C * ∏ j : Fin J, Complex.sin ((α j : ℂ) * z + (β j : ℂ)) =
            C' * ∏ j : Fin J', Complex.sin ((α' j : ℂ) * z + (β' j : ℂ)) := by
    intro J
    induction J with
    | zero =>
      intro C α β hC _
      exact ⟨C, 0, Fin.elim0, Fin.elim0, hC, fun j ↦ j.elim0, fun _ ↦ by simp⟩
    | succ J ih =>
      intro C α β hC hnz
      obtain ⟨C₁, J₁, α₁, β₁, hC₁, hα₁, hprod₁⟩ :=
        ih C (fun j ↦ α j.succ) (fun j ↦ β j.succ) hC fun j hj ↦ hnz j.succ hj
      rcases lt_trichotomy (α 0) 0 with hneg | hzero | hpos
      · refine ⟨-C₁, J₁ + 1, Fin.cons (-α 0) α₁, Fin.cons (-β 0) β₁, neg_ne_zero.mpr hC₁,
          Fin.cases (neg_pos.mpr hneg) hα₁, fun z ↦ ?_⟩
        rw [Fin.prod_univ_succ, ← mul_assoc, mul_comm C (Complex.sin _), mul_assoc, hprod₁ z,
          Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Complex.ofReal_neg]
        have hsin_neg : Complex.sin ((α 0 : ℂ) * z + (β 0 : ℂ)) =
            -Complex.sin (-(α 0 : ℂ) * z + -(β 0 : ℂ)) := by
          rw [← Complex.sin_neg]
          congr 1
          ring
        rw [hsin_neg]
        ring
      · refine ⟨C₁ * Complex.sin (β 0 : ℂ), J₁, α₁, β₁,
          mul_ne_zero hC₁ (hnz 0 hzero), hα₁, fun z ↦ ?_⟩
        rw [Fin.prod_univ_succ, ← mul_assoc, mul_comm C (Complex.sin _), mul_assoc, hprod₁ z]
        simp [hzero]
        ring
      · refine ⟨C₁, J₁ + 1, Fin.cons (α 0) α₁, Fin.cons (β 0) β₁, hC₁,
          Fin.cases hpos hα₁, fun z ↦ ?_⟩
        rw [Fin.prod_univ_succ, ← mul_assoc, mul_comm C (Complex.sin _), mul_assoc, hprod₁ z,
          Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
  have hnz : ∀ j : Fin J, α j = 0 → Complex.sin (β j : ℂ) ≠ 0 := by
    intro j hα0 hsin0
    apply hf.apply_I_ne_zero
    rw [hrepr Complex.I]
    have hprod0 : (∏ k : Fin J, Complex.sin ((α k : ℂ) * Complex.I + (β k : ℂ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hα0, hsin0])
    simp [hprod0]
  obtain ⟨C', J', α', β', hC', hα', hprod'⟩ := h_ind J C α β hC hnz
  refine ⟨C', a, J', α', β', hC', hα', fun z ↦ ?_⟩
  rw [hrepr z]
  calc C * Complex.exp (Complex.I * (a : ℂ) * z) *
        ∏ j : Fin J, Complex.sin ((α j : ℂ) * z + (β j : ℂ))
      = Complex.exp (Complex.I * (a : ℂ) * z) *
          (C * ∏ j : Fin J, Complex.sin ((α j : ℂ) * z + (β j : ℂ))) := by ring
    _ = Complex.exp (Complex.I * (a : ℂ) * z) *
          (C' * ∏ j : Fin J', Complex.sin ((α' j : ℂ) * z + (β' j : ℂ))) := by rw [hprod' z]
    _ = C' * Complex.exp (Complex.I * (a : ℂ) * z) *
          ∏ j : Fin J', Complex.sin ((α' j : ℂ) * z + (β' j : ℂ)) := by ring

/-- Half-plane Dirichlet series expansion `\eqref{Q}` of `Q'(z)/Q(z)` in `Im z > 0` (with positive
frequencies `γ > 0`) and `Im z < 0` (with negative frequencies `γ < 0`). -/
def HasLogDerivHalfPlaneExpansion (Q : DirichletSeries) (h : ℝ → ℂ) (h₀Pos h₀Neg : ℂ) : Prop :=
  (∀ z : ℂ, 0 < z.im →
    Summable (fun γ : Set.Ioi (0 : ℝ) ↦
      h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)) ∧
    deriv (Q : ℂ → ℂ) z / Q z =
      (∑' γ : Set.Ioi (0 : ℝ),
        h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)) + h₀Pos) ∧
  (∀ z : ℂ, z.im < 0 →
    Summable (fun γ : Set.Iio (0 : ℝ) ↦
      h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)) ∧
    deriv (Q : ℂ → ℂ) z / Q z =
      (∑' γ : Set.Iio (0 : ℝ),
        h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)) + h₀Neg)

/-- Unfolding lemma for `HasLogDerivHalfPlaneExpansion`. -/
theorem hasLogDerivHalfPlaneExpansion_def
    (Q : DirichletSeries) (h : ℝ → ℂ) (h₀Pos h₀Neg : ℂ) :
    HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg ↔
      (∀ z : ℂ, 0 < z.im →
        Summable (fun γ : Set.Ioi (0 : ℝ) ↦
          h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)) ∧
        deriv (Q : ℂ → ℂ) z / Q z =
          (∑' γ : Set.Ioi (0 : ℝ),
            h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)) + h₀Pos) ∧
      (∀ z : ℂ, z.im < 0 →
        Summable (fun γ : Set.Iio (0 : ℝ) ↦
          h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)) ∧
        deriv (Q : ℂ → ℂ) z / Q z =
          (∑' γ : Set.Iio (0 : ℝ),
            h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)) + h₀Neg) :=
  Iff.rfl

/-- Linear growth condition `\eqref{Qr}`: `∑_{0 < |γ| < r} ‖h_γ‖ = O(r)` as `r → ∞`. -/
def HasLinearCoeffGrowth (h : ℝ → ℂ) : Prop :=
  (∀ r : ℝ, 0 < r → Summable fun γ : {γ : ℝ // |γ| < r ∧ γ ≠ 0} ↦ ‖h γ‖) ∧
  ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r : ℝ, r₀ ≤ r → (∑' γ : {γ : ℝ // |γ| < r ∧ γ ≠ 0}, ‖h γ‖) ≤ C * r

/-- Unfolding lemma for `HasLinearCoeffGrowth`. -/
theorem hasLinearCoeffGrowth_def (h : ℝ → ℂ) :
    HasLinearCoeffGrowth h ↔
      (∀ r : ℝ, 0 < r → Summable fun γ : {γ : ℝ // |γ| < r ∧ γ ≠ 0} ↦ ‖h γ‖) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ r : ℝ, r₀ ≤ r → (∑' γ : {γ : ℝ // |γ| < r ∧ γ ≠ 0}, ‖h γ‖) ≤ C * r :=
  Iff.rfl

/-- Bohr almost periodicity of `g : ℂ → ℂ` on the open horizontal strip `{z : ℂ | α < z.im < β}`
(`α, β : EReal`, lines 145–152 of `main.tex`). -/
def IsAlmostPeriodicOnStrip (g : ℂ → ℂ) (α β : EReal) : Prop :=
  ContinuousOn g {z : ℂ | α < (z.im : EReal) ∧ (z.im : EReal) < β} ∧
  ∀ (α' β' ε : ℝ), α < (α' : EReal) → (α' : EReal) < (β' : EReal) → (β' : EReal) < β →
    0 < ε →
    ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ, ∃ τ ∈ Set.Ioo x (x + L),
      ∀ (u y : ℝ), α' ≤ y → y ≤ β' →
        ‖g ((u + τ : ℝ) + (y : ℂ) * Complex.I) - g ((u : ℂ) + (y : ℂ) * Complex.I)‖ < ε

/-- Unfolding lemma for `IsAlmostPeriodicOnStrip`. -/
theorem isAlmostPeriodicOnStrip_def (g : ℂ → ℂ) (α β : EReal) :
    IsAlmostPeriodicOnStrip g α β ↔
      ContinuousOn g {z : ℂ | α < (z.im : EReal) ∧ (z.im : EReal) < β} ∧
      ∀ (α' β' ε : ℝ), α < (α' : EReal) → (α' : EReal) < (β' : EReal) → (β' : EReal) < β →
        0 < ε →
        ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ, ∃ τ ∈ Set.Ioo x (x + L),
          ∀ (u y : ℝ), α' ≤ y → y ≤ β' →
            ‖g ((u + τ : ℝ) + (y : ℂ) * Complex.I) - g ((u : ℂ) + (y : ℂ) * Complex.I)‖ < ε :=
  Iff.rfl

/-- Equivalence of `IsAlmostPeriodicOnStrip` with the strict-supremum formulation
`sup_{u ∈ ℝ, α' ≤ y ≤ β'} ‖g(u + τ + i y) - g(u + i y)‖ < ε` on closed substrips
(lines 149–152 of `main.tex`). -/
theorem isAlmostPeriodicOnStrip_iff_sSup_lt (g : ℂ → ℂ) (α β : EReal) :
    IsAlmostPeriodicOnStrip g α β ↔
      ContinuousOn g {z : ℂ | α < (z.im : EReal) ∧ (z.im : EReal) < β} ∧
      ∀ (α' β' ε : ℝ), α < (α' : EReal) → (α' : EReal) < (β' : EReal) → (β' : EReal) < β →
        0 < ε →
        ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ, ∃ τ ∈ Set.Ioo x (x + L),
          BddAbove
            ((fun p : ℝ × ℝ ↦
              ‖g ((p.1 + τ : ℝ) + (p.2 : ℂ) * Complex.I) -
                g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖) ''
              (Set.univ ×ˢ Set.Icc α' β')) ∧
          sSup
            ((fun p : ℝ × ℝ ↦
              ‖g ((p.1 + τ : ℝ) + (p.2 : ℂ) * Complex.I) -
                g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖) ''
              (Set.univ ×ˢ Set.Icc α' β')) < ε := by
  refine and_congr_right fun _ ↦ ⟨fun h α' β' ε hα hαβ hβ hε ↦ ?_,
    fun h α' β' ε hα hαβ hβ hε ↦ ?_⟩
  · obtain ⟨L, hL, hrel⟩ := h α' β' (ε / 2) hα hαβ hβ (half_pos hε)
    refine ⟨L, hL, fun x ↦ ?_⟩
    obtain ⟨τ, hτ, hpt⟩ := hrel x
    have hbdd : BddAbove
        ((fun p : ℝ × ℝ ↦
          ‖g ((p.1 + τ : ℝ) + (p.2 : ℂ) * Complex.I) -
            g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖) ''
          (Set.univ ×ˢ Set.Icc α' β')) := by
      refine ⟨ε / 2, ?_⟩
      rintro _ ⟨⟨u, y⟩, ⟨-, hy1, hy2⟩, rfl⟩
      exact (hpt u y hy1 hy2).le
    have hne :
        (((fun p : ℝ × ℝ ↦
          ‖g ((p.1 + τ : ℝ) + (p.2 : ℂ) * Complex.I) -
            g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖) ''
          (Set.univ ×ˢ Set.Icc α' β'))).Nonempty := by
      have hlt : α' < β' := EReal.coe_lt_coe_iff.mp hαβ
      exact ⟨_, ⟨(0, α'), ⟨Set.mem_univ 0, le_rfl, hlt.le⟩, rfl⟩⟩
    refine ⟨τ, hτ, hbdd, (csSup_le hne ?_).trans_lt (half_lt_self hε)⟩
    rintro _ ⟨⟨u, y⟩, ⟨-, hy1, hy2⟩, rfl⟩
    exact (hpt u y hy1 hy2).le
  · obtain ⟨L, hL, hrel⟩ := h α' β' ε hα hαβ hβ hε
    refine ⟨L, hL, fun x ↦ ?_⟩
    obtain ⟨τ, hτ, hbdd, hsup⟩ := hrel x
    refine ⟨τ, hτ, fun u y hy1 hy2 ↦ (le_csSup hbdd ?_).trans_lt hsup⟩
    exact ⟨(u, y), ⟨Set.mem_univ u, hy1, hy2⟩, rfl⟩

/-! ### 4. Concrete Non-Degenerate Examples -/

/-- Non-degenerate two-frequency real-rooted exponential polynomial
`P(z) = exp (2 * π * i * z) + exp (2 * π * i * √2 * z)`. -/
def twoFreqExpPoly : ExpPoly where
  numTerms := 2
  coeff := ![1, 1]
  freq := ![1, Real.sqrt 2]

/-- The two-frequency Dirichlet series `DirichletSeries.ofExpPoly twoFreqExpPoly` evaluates to
`exp (2 * π * i * z) + exp (2 * π * i * √2 * z)`. -/
theorem twoFreqDirichlet_apply (z : ℂ) :
    (DirichletSeries.ofExpPoly twoFreqExpPoly : DirichletSeries) z =
      Complex.exp (2 * Real.pi * Complex.I * z) +
        Complex.exp (2 * Real.pi * Complex.I * (Real.sqrt 2 : ℂ) * z) := by
  rw [DirichletSeries.ofExpPoly_apply, ExpPoly.eval_def, twoFreqExpPoly, Fin.sum_univ_two]
  simp

end Papers.arxiv_2411_07190
